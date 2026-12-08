import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
def t12105 := AffineClosure.positive t12104 l12104
def l12105 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12106 := AffineClosure.positive t12105 l12105
def l12106 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t12107 := AffineClosure.positive t12106 l12106
def l12107 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t12108 := AffineClosure.positive t12107 l12107
def l12108 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t12109 := AffineClosure.positive t12108 l12108
def l12109 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t12110 := AffineClosure.positive t12109 l12109
def l12110 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,-1,-1]
def t12472 := AffineClosure.negative t12110 l12110
def l12472 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t12473 := AffineClosure.positive t12472 l12472
def l12473 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t12474 := AffineClosure.positive t12473 l12473
def l12474 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,1,1]
def t12475 := AffineClosure.positive t12474 l12474
def l12475 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t12476 := AffineClosure.positive t12475 l12475
def l12476 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12477 := AffineClosure.positive t12476 l12476
def t12478 := AffineClosure.negative t12476 l12476
def t12479 := AffineClosure.negative t12475 l12475
def l12479 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,-1,-1,1,1,1]
def t12480 := AffineClosure.positive t12479 l12479
def l12480 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t12481 := AffineClosure.positive t12480 l12480
def t12482 := AffineClosure.negative t12480 l12480
def l12482 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t12483 := AffineClosure.positive t12482 l12482
def l12483 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12484 := AffineClosure.positive t12483 l12483
def l12484 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t12485 := AffineClosure.positive t12484 l12484
def t12486 := AffineClosure.negative t12484 l12484
def t12487 := AffineClosure.negative t12483 l12483
def t12488 := AffineClosure.negative t12482 l12482
def l12488 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t12489 := AffineClosure.positive t12488 l12488
def t12490 := AffineClosure.negative t12488 l12488
def l12490 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t12491 := AffineClosure.positive t12490 l12490
def t12492 := AffineClosure.negative t12490 l12490
def t12493 := AffineClosure.negative t12479 l12479
def t12494 := AffineClosure.negative t12474 l12474
def l12494 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t12495 := AffineClosure.positive t12494 l12494
def l12495 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t12496 := AffineClosure.positive t12495 l12495
def t12497 := AffineClosure.negative t12495 l12495
def l12497 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t12498 := AffineClosure.positive t12497 l12497
def l12498 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t12499 := AffineClosure.positive t12498 l12498
def t12500 := AffineClosure.negative t12498 l12498
def t12501 := AffineClosure.negative t12497 l12497
def t12502 := AffineClosure.negative t12494 l12494
def l12502 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t12503 := AffineClosure.positive t12502 l12502
def l12503 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t12504 := AffineClosure.positive t12503 l12503
def l12504 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12505 := AffineClosure.positive t12504 l12504
def l12505 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t12506 := AffineClosure.positive t12505 l12505
def l12506 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12507 := AffineClosure.positive t12506 l12506
def t12508 := AffineClosure.negative t12506 l12506
def l12508 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t12509 := AffineClosure.positive t12508 l12508
def t12510 := AffineClosure.negative t12508 l12508
def t12511 := AffineClosure.negative t12505 l12505
def t12512 := AffineClosure.negative t12504 l12504
def t12513 := AffineClosure.negative t12503 l12503
def l12513 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t12514 := AffineClosure.positive t12513 l12513
def l12514 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t12515 := AffineClosure.positive t12514 l12514
def l12515 : Linear 13 := ![-1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t12516 := AffineClosure.positive t12515 l12515
def t12517 := AffineClosure.negative t12515 l12515
def t12518 := AffineClosure.negative t12514 l12514
def t12519 := AffineClosure.negative t12513 l12513
def t12520 := AffineClosure.negative t12502 l12502
def l12520 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t12521 := AffineClosure.positive t12520 l12520
def l12521 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12522 := AffineClosure.positive t12521 l12521
def t12523 := AffineClosure.negative t12521 l12521
def t12524 := AffineClosure.negative t12520 l12520
def l12524 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t12525 := AffineClosure.positive t12524 l12524
def l12525 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t12526 := AffineClosure.positive t12525 l12525
def t12527 := AffineClosure.negative t12525 l12525
def l12527 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12528 := AffineClosure.positive t12527 l12527
def t12529 := AffineClosure.negative t12527 l12527
def t12530 := AffineClosure.negative t12524 l12524
def t12531 := AffineClosure.negative t12473 l12473
def l12531 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t12532 := AffineClosure.positive t12531 l12531
def l12532 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12533 := AffineClosure.positive t12532 l12532
def l12533 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12534 := AffineClosure.positive t12533 l12533
def l12534 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12535 := AffineClosure.positive t12534 l12534
def t12536 := AffineClosure.negative t12534 l12534
def t12537 := AffineClosure.negative t12533 l12533
def l12537 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,-1,1,-1,1]
def t12538 := AffineClosure.positive t12537 l12537
def l12538 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t12539 := AffineClosure.positive t12538 l12538
def l12539 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t12540 := AffineClosure.positive t12539 l12539
def t12541 := AffineClosure.negative t12539 l12539
def t12542 := AffineClosure.negative t12538 l12538
def t12543 := AffineClosure.negative t12537 l12537
def l12543 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12544 := AffineClosure.positive t12543 l12543
def l12544 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t12545 := AffineClosure.positive t12544 l12544
def l12545 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t12546 := AffineClosure.positive t12545 l12545
def t12547 := AffineClosure.negative t12545 l12545
def t12548 := AffineClosure.negative t12544 l12544
def t12549 := AffineClosure.negative t12543 l12543
def t12550 := AffineClosure.negative t12532 l12532
def t12551 := AffineClosure.negative t12531 l12531
def l12551 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12552 := AffineClosure.positive t12551 l12551
def l12552 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12553 := AffineClosure.positive t12552 l12552
def l12553 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t12554 := AffineClosure.positive t12553 l12553
def t12555 := AffineClosure.negative t12553 l12553
def t12556 := AffineClosure.negative t12552 l12552
def l12556 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t12557 := AffineClosure.positive t12556 l12556
def t12558 := AffineClosure.negative t12556 l12556
def t12559 := AffineClosure.negative t12551 l12551
end W113Vega13.C00

namespace W113Vega13.C00.N12477
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12477
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12477.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7cfa5d7cb9e1c95748e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0xac67fec8d0ee0347b71c,0x1001010110021,[.raw 2 0x1f775fd 23 0xa390a37053305320530052b0a22081902181413013802]⟩,⟨2,0x48b38c1c6056e9f91a7e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x6f6f499167aa2db7edfc,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x7a6bc68238afbc6061a6,0x110101001120,[.raw 2 0x35ddf5f 23 0x138020a390a37053305320530052b0a22081902181413]⟩,⟨2,0x27120a0eaeb1b7378ad4,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1bc7d509ff452fc011f2,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x8338dc583d285f27721a,0x2000100111100,[.raw 2 0x3fdf55f 33 0x1320232397d371936192e322d01962b01280427141f0a190a0e140d320301fa1b]⟩,⟨2,0x1f67e4ab8cbc184a001a,0x120100111100,[.raw 2 0x37df55f 23 0xa390a370533053205300a22082002180a0a1913012b02]⟩,⟨2,0x314d7664c47805378192,0x110210001110,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩,⟨2,0xedce6e98586d51741d2,0x1010010101120,[.raw 2 0x1df775f 12 0x1390132012b022308013602]⟩,⟨2,0xa24761e81d982690e6,0x101101010021,[.raw 2 0x375ddfd 12 0x1360201390132012b022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12477.length) := [(0x1c590638a6efebf59b22c,13,35),(0x18c3c95fbeb66751d6488,13,43),(0x2578ddded1cb4cb9e47c,13,50),(0xe2929ad1fbcc0780c5d0,13,55),(0x3a6b640066b5476a44b6,14,43),(0x4c07921dc80a148e6252,14,55),(0x13d64c0abad89ee836c08,14,56),(0x705fbf7972b6e5cfa7ac,15,55),(0x119c3b589657d3f7b446,16,51),(0x178217ada855debbae5a,17,55),(0x6a1df780ec6e140753b8,18,46),(0xfe7f13d5d640974285e,18,53),(0x3b7f2f3a282b259535ac,19,43),(0x74fde53699c028510020,20,35),(0x69bc90cce699c100fa30,21,55),(0xf435a587486531d17500,22,35),(0x5331b25832c4c0931538,22,51),(0x95f928c2cce6f27c7650,22,56),(0x85e47eda5543c6fb2fd4,22,57),(0x34f654ab405f84fb0e24,23,24),(0x2259ce2cbc9bf5afb828,23,29),(0x7256a32cf74e7f67c92a,23,48),(0x2bb219935bbe4e45dd80,24,24),(0x169b5dac59872528802fc,24,34),(0x1146486fe59dcc3e0e02,24,39),(0x217fdebe0c784636036,24,42),(0x7712edb8035aa48bf7ae,24,47),(0x2b87afc61b986baf8,24,49),(0x2a9c5c6d1ad0f7e73998,24,52),(0x30cc1250674420c03b4c,25,29),(0x681ef621888b3eeb607c,25,32),(0x271bb75abbea8f26cd54,25,34),(0x8465f8c488d1a3d08be4,25,35),(0x4a27d5d90db0798ea2f8,25,43),(0x838a615526d3ec2966ce,25,51),(0x3d3d28d83bd856c9e9ca,25,55),(0x8386facfe91fc25ac4b8,26,34),(0xc3fdd9d7de91823365a6,26,43),(0x62befb8174a03d7fa2f6,26,48),(0x14a3e70931679996e6d4,26,50),(0x1bcb5503331d047dcb50a,26,55),(0x684a32362758bc25b7d0,27,43),(0x48cf524e6b9830ac8612,27,48),(0x3c5f4755a2fb90397f4e,27,50),(0x8c422b98e3cda5333be8,28,46),(0x7120e076d2e91806c698,29,29),(0x35ad61675fead1ea109c,29,32),(0xd596ed0767f0e40b3f58,31,43),(0xd284f39656ed9fb8afe,31,48),(0xaaedac4abfb21702918a,31,53),(0xa0cdb92914833565ae,32,40),(0x105e231f5d69357eaf7dc,32,47),(0x32b193531224585ae908,33,43),(0x23f8e1105de09cac0010,33,46),(0xab9d977782271f5ef30a,33,48),(0x2282e2bbab295222f451a,33,55),(0x1d6ea32d9ae73d9051782,33,57),(0x41910686ea7c3c285b92,35,38),(0x5dd55a8f6456d886362e,35,41),(0x1fbad515abe6c6e64704,36,38),(0x6936eae663f407291dc,38,47),(0x21a273ec65ec4f7f3530,38,48),(0xe1d9fec77bd15a2fd26,38,55),(0x105faabd46a091b79585,39,51),(0x868b7f8829dd4be8316,39,53),(0xbf7ab1c1eec65539932,39,55),(0x18098e2b2e6560501148,39,56),(0x73943deb1bce5156e5c,39,57),(0x12e48737542bf140ce97,40,50),(0x1d8bc909adf4d94e866,42,45),(0x1625024df801593a243c5,44,52),(0xad88a2d4d62a647a0ea5,46,46),(0x788c54896d805f5f52d7,46,53),(0x36b29da4daab4bbfd36a,46,55),(0xce7a808228bd3a1f6519,46,56),(0x8e86bed065e46db3d0ec,47,51),(0x14efbea09b388a3295125,50,54),(0x7f1629bdcd651e976e9,53,53),(0x292c7e5b4c1ef20d261d,53,54),(0x12876344334b2bc8543d1,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12477 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12477

namespace W113Vega13.C00.N12478
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12478
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12478.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2186f07913c7e89440,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x17ea3d182afaa940f8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0xe9bd5af1274973208,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x71fc1a1488d07584b0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x239f9e9a0d559d9e60,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x784f9d139ada69c740,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x72ac9d02cf2e7b6af8,0x1001010110201,[.raw 2 0x1f775fd 23 0x2390237013301320130042d012b022202180413013802]⟩,⟨2,0x64530e0dc570857e70,0x1001012110001,[.raw 2 0x1f775fd 8 0x139020704013802]⟩,⟨2,0x2be071eceebc2a8620,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x2f1d13d8b1ddfd2498,0x110101001210,[.raw 2 0x35ddf77 23 0x1380202390237013301320130042d012b022202180413]⟩,⟨2,0x2aac7dfab56a0de480,0x110102001110,[.raw 2 0x35dff57 8 0x138020139020704]⟩,⟨2,0x2cb397cd4861d81410,0x110112001110,[.raw 2 0x35d7f57 8 0x138020704013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12478.length) := [(0x696c2095e8ab94cd00,3,32),(0x28dfabb7c4b9c6a888,3,38),(0x4e4170de3e2fdcee10,7,57),(0x41429b671019e7f40a0,13,35),(0x2219d6d552514991120,13,43),(0xb5b16508670c4d4e30,13,48),(0x1c18efa83543195128,13,53),(0x21f20e3eead1d6b597a,13,55),(0x1f6137e45b1fc8f278,14,48),(0x411c35e06936e4473e,14,55),(0x10d28ce91edb1b4bd52,15,55),(0x766c6473ffa4ce3240,20,35),(0x9c6a0cd4215a759aa0,23,24),(0x33e37d628180c5acd0,23,55),(0x1a406c8a01131bccd0,24,39),(0x22e2848e33266b41280,24,48),(0x1b855dd4cbee180fa0,24,49),(0xe21a3a891e5410d28,24,52),(0x9582f139a002754c30,24,54),(0x16987474f0d3c04aa0c,24,55),(0x2664ae6556d6d53d08,24,57),(0x47a77368ad84e2d590,25,29),(0x46ce7ae91446fbe3b0,25,32),(0xc232e4e41456c808,25,38),(0x43dd68f9d0012d4e8,25,40),(0x8992d7bc1e255f27f8,25,43),(0x96fd7bad4f7ec1ef18,25,51),(0x87fe85f20c98a30e32,25,55),(0xbabc1e607183c74378,26,43),(0x93ff8b66f0b5ccfdb8,26,48),(0x170f347d443e54971e0,26,55),(0x9f2fbcc50cc7f070d8,27,43),(0x23dc4e231113e4d898,28,43),(0x3b13aaa62544c75890,29,29),(0x561de9455c96aaaba0,29,34),(0xffb1c1704576fe70,29,40),(0x3d8306a4e55bb3f630,29,46),(0x17e264f1f2168ff7d8,29,52),(0x765d5cfa3b6d9098d0,30,43),(0x32f3763fa909bd92d0,31,43),(0x4978e7191c4b1cc08,31,46),(0xe099ddb788c9d57c28,31,48),(0x22fad2373998277469c,31,55),(0xa5fe052eb4b62e5070,32,34),(0x3efcece47b677cd978,32,52),(0x179b2608515401bf40,33,48),(0x7627fccd4f1902a01e,33,55),(0x2c0e609a00438aaa660,34,51),(0x5908d162a652702b58,35,39),(0x3860770b0f2909c790,35,41),(0xa8fc3a03f69bafeef0,35,46),(0x1815741d6ef0f971a80,35,51),(0x349578929ac357df68,36,38),(0xb8648f180fbfaab20,36,40),(0x16b9ff9473616614fb0,36,51),(0xaab4fa50bbab3237c,38,48),(0x8990a4b1c3e9c2d08,38,55),(0x2150cf710690e89588,39,45),(0x4ad4e83a0a4802b4,40,40),(0x67b37aed41f985ad4,40,46),(0x235304b850f59c7588,40,48),(0x94a90517915a99c00,40,57),(0x2ce93fd2dfb03a132c,43,45),(0x3cf3e17c6e16d62a0,43,51),(0x113c4e91ef75ab46968,43,54),(0x113c4e91ef75ab46968,44,52),(0x357bd005204babb7208,45,48),(0xbb8ce532b5e355d530,45,50),(0x5f7bb41b1ade407a3d,45,55),(0x37599f8f96c949cdf50,45,56),(0xcbbb55093e00641468,46,46),(0x36c2c34b67cc6d7d38,46,51),(0xce973f109a075b9314,46,53),(0x146adfe46810885e4f4,46,56),(0x229f986c9d49717b678,47,51),(0x238cc1f6fb872c984ff,50,55),(0x307e707f6ec5b9c06e8,51,56),(0x22320176fba5a2be9b4,52,57),(0x378bb0e4253cbb9b3a0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12478 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12478

namespace W113Vega13.C00.N12481
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12481
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12481.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x6aa9dd2b6a14262f18,0x1001010110002,[.raw 2 0x1f775ff 8 0x138020135020104]⟩,⟨2,0x102b5ecd5f30325c88,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104013802]⟩,⟨2,0x519a3faa93de40f450,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xa28577b84ec2459d8,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0xfb49021b4282afcb8,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x277901462547ec718,0x1010010001211,[.raw 2 0x1df7f75 12 0x13a0139013006012c020904]⟩,⟨2,0x18ae621c280fb13860,0x2001001011011,[.raw 2 0x3f7dd75 20 0x13a02643932343230032a022664240a0f01af0f]⟩,⟨2,0xb8c910a91a587c3f8,0x2010010001111,[.raw 2 0x3df7f55 31 0x13a0139013006193a019634192e7d2c4b2b032702260a1d14191e12029315]⟩,⟨2,0xecfbffdc96b1ecc60,0x1010010101102,[.raw 2 0x1df775f 21 0x1390138013501320130012b022302030211013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12481.length) := [(0xa8afcb6e062260710,1,39),(0x15b7b0b1cc7ccdbdba0,1,43),(0x488f430cbbcf583ee8,1,53),(0xe72ac486870ab01ff0,3,46),(0x1c2830582bce407e98,7,53),(0xa748ee759ac6417160,13,35),(0x58a50513d9858a9038,13,53),(0x2dadf63f5559cf10d8,13,55),(0x19b6730078d6b6e080,14,48),(0x93f576c594df837bc6,14,58),(0x88e2be9f41008e6b0,15,34),(0x4c97a0b463c1c90050,15,35),(0xd399f8fbd8876c0a8,16,48),(0x2633e2296f8e12e388,16,55),(0x2677e432ec50b88f20,16,57),(0xf5fb0d736e8b92146,16,58),(0x132c41a20117313c20,17,52),(0xb2992f5f3f701a8260,20,35),(0x1bd97cbf1388096fd8,22,48),(0xac01ed09790d1319d0,24,34),(0x43817534012d355c90,24,35),(0xee72abc2bc27432480,24,36),(0x142552b9a4d5147b10,24,39),(0x8d9b91c84d4cd3f550,24,43),(0xabab09ebc0cd281150,24,47),(0x1c8c750c426a5c4cd0,24,50),(0x20220fbea1a1c78500,24,52),(0x11446a3201bdcbda940,24,53),(0x18b1a81f4287aa3f0,25,25),(0x10ff7deed53f46d1ab0,25,35),(0x1268510538b126a038,25,43),(0x5c7dea7dee91cb4d10,25,52),(0x79437cf5be477a6590,25,56),(0x23b2b2c28b712c6ff8,26,52),(0x2741ab2621e3c39b00,29,29),(0x29e5e253adcf526698,29,46),(0x6da12c684eb45ff720,29,50),(0x9bbc43417344d04c8,29,52),(0x34380b0261e1c0578,29,58),(0x4a7979f104287752a8,30,43),(0x4fd68d693f3bd19588,30,52),(0x20955b166c45549d8,31,48),(0x1984dfd60c16b0d2ce,32,58),(0x684c84154a44bd4b88,33,48),(0x7d4f453eeeaf0f52a0,33,52),(0x4e7ddf63f719710eba,33,58),(0x13537076f0ff9b1f30,34,38),(0x1622444a7c7f81e5580,34,51),(0xd3302d32df022d4a8,35,38),(0x9c00791dd59fb9190,35,40),(0xc6ae19df8ac106fd00,35,46),(0x2ce94393389dfd910,38,52),(0x260857f9218d5725c8,39,45),(0x47d8519f162bf74ac,39,46),(0x807fa19ec83330b8,39,48),(0x1eaaeae7d2ab33e90,39,50),(0x97d3d34a03c90c368,39,51),(0x19a4bf8a3db544840,39,52),(0x9b96a22f7391dc290,39,57),(0x4093029254f680ff5,39,58),(0x1466e5b1fe1d443c4,40,58),(0x8ecebff4b0532c7c,42,58),(0x93170d0809c86f0720,43,45),(0x151889eedd5fa191648,43,51),(0x15e314e240042520a4,44,44),(0x10199a8400ab6cd45c,44,49),(0x3918c862fc20b9fcc8,44,50),(0x1af8fecc8a152988e30,45,53),(0x1412f26da0d2902ce4,45,55),(0x50787141055d3c92e4,45,57),(0x336fcdcc62843950fc,46,46),(0xad4b554129740083cc,46,53),(0x73358bd7d8bf1282d0,46,58),(0x6534c2e0e169fb5bd4,48,53),(0x158ce2e941065a767e0,48,57),(0x2ddafe052dd287e6d0,49,49),(0x3d8264e9b8743ff648,49,54),(0xe2451240dd44f5540,50,54),(0x5e909c84d33c935d1c,51,53),(0x6393eea4a90ce4e5b8,51,55),(0x4eba42f2902e9430c,52,54),(0x19eb83f7d6e4c586770,55,57),(0x5e93c7cd364ecce311,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t12481 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12481

namespace W113Vega13.C00.N12485
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12485
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12485.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3d74a,0x1001010110002,[.raw 2 0x1f775ff 8 0x138020135020104]⟩,⟨2,0x36a2d,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104013802]⟩,⟨2,0x35282,0x1001010121100,[.raw 2 0x1f7775f 8 0x13c020133022404]⟩,⟨2,0x220c0,0x110101011002,[.raw 2 0x35ddd7f 8 0x13d022404013102]⟩,⟨2,8571,0x110110201100,[.raw 2 0x35d7f5f 14 0x13a02030401360132012b022308]⟩,⟨2,17360,0x1000200111100,[.raw 2 0x1fff55f 12 0x13202013a0136012b020308]⟩,⟨2,35511,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x1360132012b022308013a020304]⟩,⟨2,22450,0x1020110101100,[.raw 2 0x1fd775f 12 0x13a0132012b020308013302]⟩,⟨2,72678,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,10734,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12485.length) := [(15598,0,0),(30114,0,1),(30210,0,2),(30010,0,3),(30174,0,4),(30029,0,5),(29727,0,6),(30461,0,7),(30007,0,8),(29941,0,9),(29849,0,10),(29892,0,11),(29947,0,12),(0x160f5b,1,1),(28546,1,2),(29966,1,3),(31096,1,4),(31151,1,5),(31119,1,6),(29923,1,7),(30881,1,8),(30301,1,9),(30427,1,10),(29480,1,11),(29295,1,12),(0x9bae3,1,45),(0x251bdb,1,50),(0x1640e2,1,53),(0x113ad9,1,55),(14631,2,2),(30188,2,3),(29576,2,4),(31423,2,5),(30731,2,6),(31729,2,7),(31063,2,8),(30063,2,9),(30431,2,10),(29410,2,11),(29261,2,12),(15154,3,3),(30062,3,4),(30385,3,5),(30343,3,6),(30465,3,7),(30363,3,8),(30221,3,9),(30321,3,10),(30212,3,11),(30195,3,12),(0x14bf34,3,45),(0x3e565e,3,46),(0x38c6df,3,48),(0x13e370,3,51),(0x25be41,3,57),(0xb4e9f,3,58),(0x3898a1,3,60),(15182,4,4),(30449,4,5),(30485,4,6),(29565,4,7),(30339,4,8),(30393,4,9),(30143,4,10),(29972,4,11),(30007,4,12),(14613,5,5),(29686,5,6),(29452,5,7),(29512,5,8),(30328,5,9),(30116,5,10),(31049,5,11),(31232,5,12),(15098,6,6),(29372,6,7),(29880,6,8),(30440,6,9),(30290,6,10),(30797,6,11),(30842,6,12),(15406,7,7),(29678,7,8),(30020,7,9),(30046,7,10),(30803,7,11),(30926,7,12),(0x7b668,7,55),(14871,8,8),(30310,8,9),(30174,8,10),(30837,8,11),(30946,8,12),(15154,9,9),(30338,9,10),(30261,9,11),(30224,9,12),(15154,10,10),(30453,10,11),(30470,10,12),(14877,11,11),(29639,11,12),(0x151b2f,11,59),(14753,12,12),(22698,13,39),(0x3e42e,14,48),(0x36154,14,59),(74876,15,59),(4397,16,39),(0x1910b,16,59),(47099,24,39),(0x6de8d,24,59),(0x8c96e,25,35),(0x97511,25,43),(7833,25,46),(0x2c54a,25,52),(12133,29,39),(7485,30,39),(0x8024c,30,55),(21353,31,39),(45088,31,59),(0x191ef5,35,43),(0x7e7ef,35,46),(0x403c73,35,52),(0xde704,35,57),(0x3058f4,35,60),(0x43a16,36,57),(0x179c71,36,61),(1593,38,39),(42,39,39),(94250,39,45),(35778,39,46),(48829,39,48),(33537,39,58),(8233,39,60),(873,41,59),(0x2aa39,43,43),(0x1b548,43,44),(0x1fa57,43,46),(0xe379d,43,51),(0x115bf8,43,52),(0x37daa,43,55),(0x129831,43,57),(0x2e17e,43,61),(0x7c035,45,50),(0x1a38f7,45,55),(0xa3de8,46,47),(0xd9368,46,50),(0x13cfd8,46,53),(0xe6529,46,54),(0x4c868,46,55),(0xe8d37,47,52),(73431,47,61),(61047,48,48),(0xa2c2e,48,50),(0x39a25,48,53),(0x3178e,48,55),(0x52a87,48,57),(0x147d47,48,61),(0x9f468,50,58),(0xcfa0c,51,53),(0x7b6e3,51,55),(0x12d49e,52,52),(0x1bd4cd,52,61),(0x27096,53,57),(0x50e6c,53,60),(0x27315,54,61),(0x18db35,55,60),(0x5328e,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(818,![2,30,40,4,4,-35,-21,-22,-25,1,-6,25,30]),(1647,![21,-34,26,3,-25,-7,-22,40,-5,-12,-6,0,1])]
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
theorem conclusion : AffineWireTree.Solves t12485 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12485

namespace W113Vega13.C00.N12486
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12486
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12486.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x10246d61,0x1001010110002,[.raw 2 0x1f775ff 8 0x138020135020104]⟩,⟨2,0xf92269d,0x1001010121100,[.raw 2 0x1f7775f 8 0x13c020133022404]⟩,⟨2,0x5317ba1,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13b02012d0209020306]⟩,⟨2,0xd682677,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104013802]⟩,⟨2,0x665ddc2,0x121001010011,[.raw 2 0x377ddf5 12 0x13302013a0132012b020308]⟩,⟨2,0x20ba9c8,0x121001011011,[.raw 2 0x377dd75 12 0x133020304013a0132012b06]⟩,⟨2,0x993b69,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x3fd0f8,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12486.length) := [(0x49a9d,0,0),(0x93909,0,1),(0x93ae2,0,2),(0x93a9a,0,3),(0x9334c,0,4),(0x93a8b,0,5),(0x939d6,0,6),(0x93ca0,0,7),(0x93ab9,0,8),(0x93a95,0,9),(0x93a2b,0,10),(0x939d9,0,11),(0x939ea,0,12),(0x49acd,1,1),(0x935ef,1,2),(0x938a3,1,3),(0x93c4b,1,4),(0x93a4e,1,5),(0x93c95,1,6),(0x937d9,1,7),(0x93a4c,1,8),(0x93bc6,1,9),(0x939b2,1,10),(0x9366c,1,11),(0x93683,1,12),(0x45cc57ff,1,43),(0x1e03db63,1,53),(0x49c1e,2,2),(0x938a0,2,3),(0x93a16,2,4),(0x93965,2,5),(0x938e4,2,6),(0x93a76,2,7),(0x9395d,2,8),(0x939f5,2,9),(0x9383b,2,10),(0x937a1,2,11),(0x93798,2,12),(0x49c52,3,3),(0x93aa8,3,4),(0x938c1,3,5),(0x938b8,3,6),(0x938a4,3,7),(0x938b3,3,8),(0x938d7,3,9),(0x9389b,3,10),(0x938bd,3,11),(0x938bc,3,12),(0xc41f54a,3,17),(0x1e01f334,3,22),(0x22f20c28,3,32),(0x82b8a8,3,39),(0x450769c2,3,45),(0xb6a7a8df,3,46),(0xfa463ee,3,50),(0x221798c3,3,53),(0x92af4658,3,57),(0x597908fc,3,60),(0x49ab0,4,4),(0x93a55,4,5),(0x93bde,4,6),(0x93874,4,7),(0x93a81,4,8),(0x93a23,4,9),(0x93b6b,4,10),(0x93acd,4,11),(0x93aca,4,12),(0x49c29,5,5),(0x937e7,5,6),(0x93837,5,7),(0x93838,5,8),(0x937e0,5,9),(0x938a4,5,10),(0x939ae,5,11),(0x939b3,5,12),(0x49c93,6,6),(0x9358c,6,7),(0x937db,6,8),(0x9377b,6,9),(0x93985,6,10),(0x93a45,6,11),(0x93a44,6,12),(0x49de2,7,7),(0x9383b,7,8),(0x937bd,7,9),(0x93751,7,10),(0x93931,7,11),(0x9392c,7,12),(0x7797ed20,7,35),(0xa930502,7,39),(0x97a97ca1,7,43),(0x39393fc1,7,55),(0x49c15,8,8),(0x937d4,8,9),(0x9389a,8,10),(0x939a6,8,11),(0x93997,8,12),(0x49ba7,9,9),(0x938ae,9,10),(0x93a60,9,11),(0x93a69,9,12),(0x49c9d,10,10),(0x938e8,10,11),(0x938e7,10,12),(0x49bc2,11,11),(0x9377b,11,12),(0x40fddaf3,11,53),(0x49bbd,12,12),(0x16fa1d87,13,53),(0xe6dd9cb,14,53),(0x3d6f02,17,48),(0x190893b,20,54),(0x1dc3e09,24,39),(0x29245568,24,55),(0xc317724,24,59),(0xfafba7,25,43),(0x26eea1e1,25,55),(0x1445f5ad,29,46),(0x125588,30,39),(0x54ed7ca,30,43),(0x2aec6953,30,55),(0x135276fe,31,35),(0x9c3cdf,31,39),(0x21d882e7,31,50),(0xc17e2a2,31,59),(0x25eb20ea,34,54),(0x1612f687,34,55),(0xc3639495,35,43),(0x1b8d4128,35,48),(0xa96bc293,35,52),(0x142280fc,35,54),(0x22513236,35,56),(0xa8462940,35,57),(0x68f4a350,35,60),(0x7373c9a8,35,61),(0xaf7de,39,39),(0x4457ac1,39,45),(0x23a9aa7,39,46),(0x2bd335d,39,48),(0x343f752,39,54),(0x245f05a,39,58),(0x1b7a155,39,61),(0x3f2b7008,43,43),(0x1d1136b0,43,45),(0x740e6602,43,52),(0x145d981c,43,57),(0x127fa5af,43,61),(0x50462f8,46,47),(0x110646e1,46,50),(0x35ca0a90,46,53),(0x3a8a560,46,54),(0x527b72cf,46,55),(0x2ed13c5c,46,61),(0x426a678c,48,53),(0x77839b4,48,55),(0x5692b253,50,57),(0x5303e30,50,60),(0x8f41e669,51,55),(0x20b790d3,51,61),(0x1bca3336,52,53),(0x969c27a,52,54),(0x2086159d,52,55),(0x32896cd3,52,59),(0x667997b,53,57),(0x995c8c6,53,60),(0x1b7cadc1,53,61),(0x123525a,54,57),(0x1388fc73,55,58),(0xe1e6db8,59,61),(0x3f8bd784,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3bc2350,![0,3,4,0,0,-3,-2,-2,-2,0,0,2,3]),(0x45214,![13,40,24,0,-10,-17,-33,-3,-17,-30,-6,25,25]),(0xaeb37,![7,40,29,0,-1,-11,-20,-26,-11,4,1,7,7]),(0x29805f,![22,-14,21,0,-27,-5,-37,40,-5,-10,-17,4,4])]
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
theorem conclusion : AffineWireTree.Solves t12486 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12486

namespace W113Vega13.C00.N12487
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12487.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1084660f214357c62482732,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x35c5d54e139806c6308942,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13b02012d0209020306]⟩,⟨2,0x36abb68f34e10aeda0a846,0x1000200110100,[.raw 2 0x1fff5df 12 0x13b02013c02090207020308]⟩,⟨2,0xc3c67d80e097e0859aace,0x1001210110100,[.raw 2 0x1f775df 26 0x3c3b2339012901260e1d181b0a1a0e193418019b13013c020304]⟩,⟨2,0x1a5148911b048fc5ec21e,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x254ece9ffde5fb003081c4,0x110101000112,[.raw 2 0x35ddfd7 30 0x643c5f3b0f364b3537333c310f30372d03271a210a1b01eb170138020304]⟩,⟨2,0xa94cde5632366ebc08fa8,0x110101001112,[.raw 2 0x35ddf57 27 0x193c053619350a330f3205300a2d01270421081a14033217013802]⟩,⟨2,0xa996b3245e5a866fba40dc,0x1001010110002,[.raw 2 0x1f775ff 27 0x13802193c053619350a330f3205300a2d01270421081a14033217]⟩,⟨2,0xc4f1814116d6b29ce0d84,0x1001010210001,[.raw 2 0x1f77dfd 23 0x138020f3c0536053205300127142302210620041a1913]⟩,⟨2,0x5333f420937ec9899ff568,0x1001010211001,[.raw 2 0x1f77d7d 25 0x138020304143c143b14330530142c01270a23061e06162813]⟩,⟨2,0xc462a380b3a2b7f8c231e,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x33fdb8b192f19fd998581e,0x110101001012,[.raw 2 0x35ddf77 27 0x13c020304053b0f3805350533052d052c021a04180216020e1415]⟩,⟨2,0x4b651815b159bed891cba4,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x2afc9894d7d605334eac96,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013a01330132020308]⟩,⟨2,0x2902ae157697051829493e,0x120100110100,[.raw 2 0x37df5df 12 0x13a0133013206012b020304]⟩,⟨2,0x91f9430c914eb5ebf3aff0,0x121001010011,[.raw 2 0x377ddf5 12 0x13302013a0132012b020308]⟩,⟨2,0x532380affbb46635b26576,0x110011001211,[.raw 2 0x35f5f75 10 0x12d020304013b020904]⟩,⟨2,0x3232bdd8a1e0869163efd0,0x110101200110,[.raw 2 0x35ddfd7 25 0x143c143b14330530142c01270a23061e061628130138020304]⟩,⟨2,0x1ab6882f3a3ac6faa5b14e,0x110110200100,[.raw 2 0x35d7fdf 14 0x13a0201360132012b022302030a]⟩,⟨2,0xb17ab3ec03bef65356c78,0x210011000111,[.raw 2 0x3df5fd5 8 0x12d020134020304]⟩,⟨2,0x854fb6dc723e44d71760,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12487.length) := [(0x49a75dee6e509676dbbde8,3,38),(0x14d8e1b0787938183c0d1e4,13,35),(0x14b0b11439b84c5899c1ce,13,43),(0xd79eea3dd7357c8e3d6e2,13,46),(0xa119d4f4619782fd2b3948,13,53),(0x158f0d490d266cc6c8fb07a,13,55),(0x3b06660a02b864550a070c,14,14),(0x42e825b98a59aaad54a2ae,15,46),(0xd5268957471e392c9f8632,15,60),(0xfa03330c17badfee9a9c18,16,50),(0x2c42434911f5b54da24932,16,53),(0x316a1f597ca2fc215b7088,16,57),(0xaa201abd63bdbe17dc124a,17,51),(0x2bcdfd2df1cca343921b10,18,51),(0x67d074ddc8a96180d11f4e,19,59),(0x1bbe5075354e47c79f40354,22,45),(0x1305f35043ed150a82aaa8,22,46),(0x72b01da1b2cc530ebb7a80,24,24),(0x10afa5296fd5c3685f2b420,24,28),(0x1d31116234f878e664a6f8,24,32),(0x218a0d7ba636a02eb45a80,24,39),(0x11281e3f55ac4c51cc85d56,24,58),(0xd3757ee459c9da6b90bf58,24,59),(0xf0c746d4964aff799d672c,24,60),(0x1d3d87f3716ad16e1af22c,25,28),(0x7999cd2b98692caa9f1b90,25,29),(0x55ee1909ce46bfb7d74d56,25,43),(0x5331cc8752a65ee5a8f870,25,51),(0x11325336a4ce9b385350f4,26,39),(0x497305225d5fdcc5a9b832,26,46),(0xe34cb5b804497b21a7c898,26,55),(0x45420e4899f7bbd57249c0,27,60),(0xcfed5e705e38c884adb538,29,29),(0x112d9ea824d937df0397d4,29,44),(0x104b2b7262ba5f764f9aca,29,54),(0x34575ef68eb7098a39fe1c,30,32),(0x1afaf0effac7732804ca294,30,60),(0x4be4f4e27bd2141f1537fc,31,48),(0xfdc295e58a4bf4e63febe6,31,53),(0xbd0bae651ee9aa3ad80cf6,31,60),(0x2c45907331e2d2002fd1c8,32,32),(0x1802da1277639fd9a3eb6,32,46),(0x103257ccacf8e758929d0f6,32,52),(0x441ef2f39e8995358360f8,33,46),(0x139230d8a66f25f39de5c7e,33,51),(0xde2ae39367dbc4c7c8df48,33,55),(0x1aa5e05e186241ad3bbf920,33,60),(0x1beeadb554d5e4c4713744,35,38),(0x2b03637566e623c6c316,35,39),(0x10623efaedca9c02cf069e,35,40),(0x9eccb98164961e56fe2d3c,35,41),(0x4ee7403bda677e997e6ccc,38,60),(0x2b6105e74b52ab66eff0e,39,39),(0x7d35e64e705a1d719407a,39,43),(0x5860384ceea154b4e1a72c,39,45),(0x2bf94a52021628279cd634,39,50),(0x546cf74259b507368d89e2,39,51),(0xa8df8827f3331418cea3b,39,59),(0x5e3f3ea014115e2edae7a,40,48),(0x9805287bf80f726224b85,40,56),(0x83bab4b3c7423187c5a94,42,45),(0x8aaf3dd21b51f0e9198ff,42,59),(0x94590460b3ea274b0721a1,43,43),(0xb966fc99c0102cbd13986,44,44),(0x3ca6755f21a58403ba28da,44,59),(0x1ae591323d348a5ee91dcd3,45,55),(0xfbf108f11cd545e17ee8c9,46,46),(0x306166007031aad8414200,48,53),(0xccab27e0d2d6ee6cf916ab,48,58),(0x159e07bcdbb4eaa8e652373,52,59),(0xa124b1f5035a0d68e2fa,58,58)]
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
theorem conclusion : AffineWireTree.Solves t12487 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12487

namespace W113Vega13.C00.N12489
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12489
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12489.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2c47e,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104013802]⟩,⟨2,0x3a920,0x1001010110002,[.raw 2 0x1f775ff 8 0x138020135020104]⟩,⟨2,0x201d6,0x1000200111100,[.raw 2 0x1fff55f 24 0x13202323b4b3a7d3632304b2b0129022802270a1b01c813]⟩,⟨2,98551,0x1020110101100,[.raw 2 0x1fd775f 12 0x13b013a0232012b08013302]⟩,⟨2,0x24548,0x110101010002,[.raw 2 0x35dddff 12 0x13c022404013b0132013106]⟩,⟨2,89902,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x1360132012b022308013b013a013206]⟩,⟨2,74225,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,35695,0x1001010101112,[.raw 2 0x1f77757 12 0x13b0132013106013c022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12489.length) := [(7094,0,0),(15431,0,1),(15164,0,2),(16059,0,3),(15607,0,4),(16444,0,5),(16441,0,6),(16370,0,7),(15865,0,8),(16162,0,9),(15890,0,10),(15640,0,11),(16351,0,12),(7931,1,1),(15664,1,2),(15747,1,3),(15077,1,4),(15210,1,5),(15926,1,6),(15870,1,7),(17373,1,8),(15724,1,9),(15573,1,10),(15905,1,11),(14875,1,12),(79050,1,14),(0x4ecc3,1,24),(0x103db4,1,49),(0x33d48e,1,50),(0xbee29,1,53),(0x1534b5,1,55),(6805,2,2),(15619,2,3),(16580,2,4),(16634,2,5),(16659,2,6),(16390,2,7),(15712,2,8),(16053,2,9),(15200,2,10),(14610,2,11),(15737,2,12),(0x523f7b,3,3),(15873,3,4),(15603,3,5),(15600,3,6),(15587,3,7),(15617,3,8),(15612,3,9),(15585,3,10),(15581,3,11),(15558,3,12),(0x6589c,3,24),(0x10bb40,3,48),(13185,3,57),(0x10262c,3,60),(7762,4,4),(15259,4,5),(15272,4,6),(15642,4,7),(16371,4,8),(15519,4,9),(16043,4,10),(16361,4,11),(15499,4,12),(7767,5,5),(14425,5,6),(15435,5,7),(15337,5,8),(15654,5,9),(15961,5,10),(16339,5,11),(15182,5,12),(7643,6,6),(15207,6,7),(17076,6,8),(15323,6,9),(15593,6,10),(16271,6,11),(14760,6,12),(7622,7,7),(15023,7,8),(15487,7,9),(15780,7,10),(15884,7,11),(15819,7,12),(0xb7376,7,50),(7188,8,8),(15288,8,9),(15348,8,10),(14812,8,11),(17328,8,12),(7772,9,9),(15854,9,10),(15814,9,11),(15646,9,12),(7770,10,10),(15482,10,11),(15571,10,12),(7465,11,11),(16183,11,12),(7007,12,12),(20782,14,48),(0x1f66f,14,59),(14675,15,39),(991,16,39),(72121,16,50),(0x3ab6d,24,29),(0x172ea1,24,35),(34739,24,39),(0x3c2bd,24,43),(54761,24,48),(0xb5502,24,50),(0x8e4f1,24,53),(0x1121ff,24,55),(0xb7a11,25,35),(0x26540,25,43),(0x3012c,25,52),(0x2b88d,26,59),(20745,29,39),(0x22365,29,54),(0x6e230,29,60),(8762,30,39),(0x3704c,30,50),(44740,30,55),(8753,32,39),(26123,32,50),(0x2f939,33,50),(0x2bdca8,35,43),(0x24500a,35,52),(0x2f52c1,35,55),(0xe489e,35,60),(0x2708da,36,60),(1426,38,39),(20146,39,45),(6402,39,46),(44162,39,48),(25086,39,51),(590,39,58),(33786,39,59),(45611,43,44),(94148,43,46),(0x326d8,43,52),(35371,44,52),(58543,45,48),(0x55c54,45,52),(0x360d1,45,55),(0x114aa2,45,59),(0x84876,46,47),(0x2d3ad,46,48),(0xbff32,46,50),(0x1b456,46,52),(0x9b780,46,53),(0x32e90,46,54),(0x129d6f,46,55),(45134,47,60),(0x23fa0,48,50),(0xf9d85,48,60),(0xe13e7,50,58),(0xe3ae0,50,59),(0x898ba,51,53),(0xfa901,51,54),(0xd3f78,51,59),(0x43a2b,52,53),(52278,54,54),(0x4bd32,54,60),(80794,55,57),(0xa60c4,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(431,![6,21,40,2,-1,-24,-11,-22,-22,6,-6,17,18]),(467,![1,0,0,-2,-1,2,2,2,-4,-3,0,-1,2]),(2122,![16,19,40,0,-11,-12,-4,-21,-32,-17,12,6,26]),(680,![17,-20,32,0,-22,-23,-35,-5,40,-5,7,29,-39]),(973,![0,34,3,0,8,-36,36,-12,40,-14,-15,-10,4])]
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
theorem conclusion : AffineWireTree.Solves t12489 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12489

namespace W113Vega13.C00.N12491
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12491
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12491.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1cfe038ea9420ad78bd1e6,0x1001010110002,[.raw 2 0x1f775ff 10 0x13802013c0135013306]⟩,⟨2,0x166d72cd1d2dfdb39693ac,0x1001010120001,[.raw 2 0x1f777fd 14 0x13802013d01330130012e012c0a]⟩,⟨2,0xcf156b3fe820e8bdcc832,0x1020110101100,[.raw 2 0x1fd775f 12 0x13a0132012b020308013302]⟩,⟨2,0xdb05a01d68cba6240f3aa,0x110101210001,[.raw 2 0x35dddfd 23 0x5390538053514240a230220041d021c02190f13013d02]⟩,⟨2,0x4d1d6c44d16498453c12a,0x2001010101110,[.raw 2 0x3f77757 32 0x13d0205394638283728354632692e412d052c2d2b012a5a241e1d020e01961b]⟩,⟨2,0xc3646f0f0062aa870a2b8,0x1001010101210,[.raw 2 0x1f77777 29 0x13d0205390f38143505331932052e1e2d052c052b02200c1d06182319]⟩,⟨2,0x12806f3a46a3a5061314ac,0x1001010101120,[.raw 2 0x1f7775f 8 0x13d020133022404]⟩,⟨2,0x16fc553ca72174208b6116,0x2000100111100,[.raw 2 0x3fdf55f 27 0x13202053c0a3b0a391e370a36052e282b01270a1f020e0a0d4b17]⟩,⟨2,0x3ca8224cee8efb02b41bc,0x1000200111100,[.raw 2 0x1fff55f 24 0x13202323b4b3a7d3632304b2b0129022802270a1b01c813]⟩,⟨2,0x60ad0bb532d53007a9c64,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0xe55b60be685a8756db82,0x110101001112,[.raw 2 0x35ddf57 10 0x13c0135013306013802]⟩,⟨2,0x287204d9cc5e59ef6940a,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x13202733b3c3a0537032a0196231e220a1e181d081c2019021601c317]⟩,⟨2,0x6370a5e904024e0d4c15c,0x120100111100,[.raw 2 0x37df55f 12 0x13a01330132020308012b02]⟩,⟨2,0xa030d627fa5bae4646e50,0x110101001102,[.raw 2 0x35ddf5f 10 0x13502013c0138013306]⟩,⟨2,0x3ea7ccae827561e0d30fe,0x110110201100,[.raw 2 0x35d7f5f 14 0x13a02030401360132012b022308]⟩,⟨2,0x7ff846a816e878aedb294,0x121001010011,[.raw 2 0x377ddf5 12 0x13302013a0132012b020308]⟩,⟨2,0x4260204391b5e7ec8ec98,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xbdaa999b5794df344dce,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x1360132012b022308013a020304]⟩,⟨2,0xa6d9a4adf3fb4be866bb0,0x210011000111,[.raw 2 0x3df5fd5 8 0x12d020134020304]⟩,⟨2,0x16155049564307f9152ca,0x1201100111000,[.raw 2 0x1f5f57f 8 0x134020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12491.length) := [(0x126bd0385873fadb198e5c,13,43),(0x668fce74a50dac8e766264,13,55),(0x3aac505c29b9ba7dc1580,13,59),(0xf393b2a88d70a3b16ebdc,14,45),(0x1146eb07d4ec807d229c14,14,46),(0x17af3eb9b3e533dc426f40,14,59),(0x6799879c67f64449c6c30,14,60),(0x3e6d0e8ae25cf3846ef98c,15,53),(0x13234791aa47b695cc5b4e,16,45),(0x125898f3233866627ee6d4,16,50),(0x7a9f98ac0d2006cc7729a,16,57),(0x1b7deb869aab7ff4edad80,16,61),(0x48ddac172c4013e47a2b2,17,46),(0x1568ac537cd9842b3cd8b2,17,50),(0x164525f01193d9e110b5fe,18,46),(0x191b5e7bc1d2af81a6f274,19,50),(0x10fc67635b8bfc1885c324,22,45),(0x1be2b2a32468b165071870,22,46),(0x8fe2babcd56c75e44fea8,22,60),(0x28844fa924372e616a370,23,32),(0xf329ee6e794aee633696c,24,28),(0x42ba3f5b41f7c734b697bc,24,34),(0x48b5b1d7b2586f6f7a0960,24,35),(0x48164dd301becbc0509bc,24,39),(0x2b627757477859a1ef5828,24,47),(0x1da1b7b57fb8494c384466,24,52),(0x4c50b4a50b7f18138247c,25,25),(0x2c3e320496e2c99be3e0c,25,56),(0x22707eada95460aaa21bf2,26,55),(0x21b1cab07756851184b824,26,60),(0x1d7d190453066dc2e0bca8,29,29),(0xd82b564b187fcb01ff68,29,39),(0x168e0af5e5a1993337c528,29,44),(0xde8223beba2fcd5b84796,29,54),(0x851b69962fc7db6880fd0,30,43),(0x24e80db6e1c3ea34415d76,30,56),(0xf5fc9287df5f189f310c,31,48),(0x314c85c41fba805c549e2a,31,53),(0x22a996ce33b7fe5342fe,31,57),(0x1f7489620d89bed229602,32,39),(0xd8c9f87ad2df71ef96148,32,47),(0x5b6602e40f855924362418,32,52),(0x26f0e9af3f732f52e420c,33,33),(0x6245b6507a289249b947f4,33,46),(0x1ca7e9fddcf15a6a25bcac,33,53),(0x1626fdc859859013b98b62,35,38),(0xc1eafcb97042398c6401a,35,40),(0x18a5d8769752632c3ccb58,36,38),(0x61d369f5ba1551fc99220,38,43),(0x2993530ef8bd0a8c3ee2f,38,53),(0x4c76d34ce4ac653b1468,38,54),(0x11efd32fd21e74a745bd5,38,55),(0x3f06babe635087b53b24f,38,59),(0x34c84a0625d826776c744,38,60),(0x36af35bc2b655847fc5aa,39,43),(0x24152d86f1665b26b411,39,44),(0xa2c3da1ef2929d3c0f28,39,50),(0x440f8395025bd4eda266b,39,51),(0x3369e02f6a8ecf350476d,39,52),(0xb0a7f0e10d6f305c8b27,39,57),(0x29f6e2dd670765f6cc357,39,61),(0x1cb7065638abc51b6e538,40,43),(0x529c23e4f2524a4d5ae7d,40,56),(0x10cde0b6e7f2c099fc4bd,40,59),(0x18f750ddd85851c29cb39,41,61),(0x1004be8c535ebc20c114a,42,45),(0x33c4a6d0cb38896e31ae,42,48),(0x93a2d34320cbe5db9f4c,42,61),(0x190d6d9dcb8561188686b5,57,60),(0x93d75fd1127d2e6212e6e,58,58)]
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
theorem conclusion : AffineWireTree.Solves t12491 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12491

namespace W113Vega13.C00.N12492
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12492
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12492.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x29d51,0x2000100111100,[.raw 2 0x3fdf55f 27 0x13202053c0a3b0a391e370a36052e282b01270a1f020e0a0d4b17]⟩,⟨2,63618,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,96206,0x110101001112,[.raw 2 0x35ddf57 10 0x13c0135013306013802]⟩,⟨2,0x1b94f,0x1001010110002,[.raw 2 0x1f775ff 10 0x13802013c0135013306]⟩,⟨2,0x1f7bf,0x110101010002,[.raw 2 0x35dddff 8 0x13d020131020304]⟩,⟨2,89265,0x110201010001,[.raw 2 0x35fddfd 8 0x13d02013c020904]⟩,⟨2,0x2a160,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013d02]⟩,⟨2,54748,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,95468,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,15033,0x1001210101110,[.raw 2 0x1f77757 8 0x13c020904013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12492.length) := [(14598,0,0),(28529,0,1),(28494,0,2),(28548,0,3),(29111,0,4),(28390,0,5),(28620,0,6),(28453,0,7),(28514,0,8),(28433,0,9),(28625,0,10),(28667,0,11),(28447,0,12),(14127,1,1),(28429,1,2),(29155,1,3),(28668,1,4),(28737,1,5),(28697,1,6),(28674,1,7),(29045,1,8),(28444,1,9),(28798,1,10),(28692,1,11),(28480,1,12),(14243,2,2),(28746,2,3),(28472,2,4),(28881,2,5),(28678,2,6),(28847,2,7),(28874,2,8),(28700,2,9),(28725,2,10),(28529,2,11),(28559,2,12),(13699,3,3),(28056,3,4),(29077,3,5),(28634,3,6),(29145,3,7),(28202,3,8),(29404,3,9),(28477,3,10),(28189,3,11),(28877,3,12),(0x4a0107,3,50),(0x250bd0,3,53),(0x2d6ac3,3,57),(0x136c26,3,59),(14419,4,4),(28658,4,5),(28633,4,6),(28667,4,7),(28407,4,8),(28756,4,9),(28556,4,10),(28452,4,11),(28509,4,12),(14275,5,5),(28659,5,6),(28510,5,7),(28712,5,8),(28528,5,9),(28682,5,10),(28879,5,11),(28803,5,12),(14316,6,6),(28669,6,7),(28645,6,8),(28705,6,9),(28623,6,10),(28639,6,11),(28715,6,12),(14234,7,7),(28771,7,8),(28447,7,9),(28710,7,10),(28906,7,11),(28740,7,12),(14195,8,8),(28973,8,9),(28556,8,10),(28583,8,11),(28874,8,12),(14163,9,9),(28788,9,10),(28938,9,11),(28633,9,12),(10348,9,39),(14295,10,10),(28598,10,11),(28758,10,12),(14203,11,11),(28666,11,12),(14300,12,12),(9321,13,46),(0xb7f44,14,35),(0x32e4c,14,43),(46011,14,46),(0x58556,14,60),(0x1f4a5,17,35),(66585,17,59),(0x61eaf,17,60),(0x30c12,18,46),(1278,20,39),(0x49a84,21,59),(4083,22,39),(34717,22,59),(30511,23,59),(15229,24,29),(0x1ca871,24,35),(6182,24,39),(22814,24,43),(0xb6c01,24,52),(0x4769f,24,53),(0x26594,24,55),(0x127398,24,60),(0x144701,25,35),(0x4267c,25,46),(5902,26,39),(21583,26,46),(0x6896f,26,59),(0x66642,29,44),(0x293a9,29,46),(44030,31,46),(20343,32,39),(0x1db28,32,55),(30198,32,59),(1887,33,39),(62859,35,44),(0x1f1fa,35,53),(0x254c1c,35,55),(0x16152c,35,57),(0x26b93,35,59),(0x2623cc,35,60),(1415,39,39),(31001,39,48),(14192,39,50),(63327,39,51),(31976,39,57),(0x421a8,43,44),(33486,43,45),(0x82b5e,43,51),(0x1da13,43,55),(0xadb2d,43,57),(9064,44,48),(0x7cc05,44,53),(60446,44,55),(80199,44,60),(0x8fd08,45,53),(0xd20ca,45,55),(0x2082aa,45,60),(55369,46,48),(0x4f725,46,54),(0x367d6,46,55),(52283,46,56),(0x2db46,46,59),(0x72f48,48,50),(0x69258,50,57),(0x101578,50,60),(0xa3995,51,53),(0x1dd8bc,51,55),(0x1a0ba4,51,60),(0x238de,52,52),(0x129d92,53,57),(0x2bff5,53,59),(0x85545,55,57),(0x7365d,57,60),(0x7db2b,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(738,![2,-40,-40,-1,-10,28,4,25,28,3,10,-22,-25]),(388,![2,14,1,-40,-14,11,-1,13,-15,21,-6,-14,5])]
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
theorem conclusion : AffineWireTree.Solves t12492 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12492

namespace W113Vega13.C00.N12493
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12493
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12493.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x51363,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x844ec,0x1001010110002,[.raw 2 0x1f775ff 8 0x138020135020104]⟩,⟨2,970,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,14249,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104013802]⟩,⟨2,0x1ae7e,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12493.length) := [(465,0,0),(693,0,1),(539,0,2),(567,0,3),(801,0,4),(888,0,5),(698,0,6),(817,0,7),(799,0,8),(600,0,9),(759,0,10),(502,0,11),(503,0,12),(247,1,1),(384,1,2),(586,1,3),(960,1,4),(1054,1,5),(757,1,6),(890,1,7),(927,1,8),(661,1,9),(862,1,10),(457,1,11),(468,1,12),(0x107258,1,35),(0x1d5947,1,46),(0x2ed622,1,55),(0x103fe3,1,57),(24,2,2),(462,2,3),(902,2,4),(1402,2,5),(821,2,6),(1134,2,7),(1170,2,8),(632,2,9),(1082,2,10),(205,2,11),(184,2,12),(0x2662f2,3,3),(752,3,4),(1038,3,5),(803,3,6),(922,3,7),(958,3,8),(718,3,9),(922,3,10),(551,3,11),(520,3,12),(0xa70b8,3,36),(42246,3,39),(0x18b286,3,45),(27132,3,53),(0x2b495e,3,55),(239,4,4),(639,4,5),(737,4,6),(714,4,7),(667,4,8),(732,4,9),(708,4,10),(829,4,11),(810,4,12),(58,5,5),(654,5,6),(368,5,7),(334,5,8),(866,5,9),(442,5,10),(1266,5,11),(1292,5,12),(381,6,6),(691,6,7),(713,6,8),(790,6,9),(705,6,10),(846,6,11),(835,6,12),(254,7,7),(492,7,8),(818,7,9),(554,7,10),(1075,7,11),(1074,7,12),(0x1e0972,7,35),(258,8,8),(832,8,9),(563,8,10),(1099,8,11),(1096,8,12),(380,9,9),(835,9,10),(708,9,11),(678,9,12),(292,10,10),(1025,10,11),(1038,10,12),(169,11,11),(337,11,12),(0x66bcc,11,43),(157,12,12),(0x865d8,13,35),(30937,13,39),(0x79cc4,13,43),(0x9bf64,13,53),(0x4a21a,13,57),(6537,14,39),(0x6ba37,14,48),(24902,14,57),(0x2a884,15,57),(11391,17,50),(0x2a975,17,57),(0x4bea1,20,35),(0x38609,20,57),(0x19a93c,24,34),(0x809a6,24,35),(0x19e5bd,24,36),(93756,24,39),(0x9e970,24,43),(0x3be80,24,50),(0x20ddc,24,52),(0xbbd5e,24,53),(0x159f31,24,55),(0xe209a,24,57),(0x72b14,25,35),(79036,25,48),(0x6a8df,26,43),(0x1e103,26,53),(0x1a0ba,26,57),(0x2fb38,29,46),(9647,29,51),(69246,29,57),(0x3b7ba,35,39),(0x89466,35,43),(0x1c6d66,35,46),(0x22e071,35,51),(0x3e1a75,35,52),(0x74c77b,35,56),(0x2f7e7,36,46),(200,38,39),(80197,38,50),(14269,39,43),(0x24982,39,45),(24509,39,46),(14207,39,51),(892,39,56),(0x996bb,43,44),(0x6895b,43,46),(0x9945b,43,51),(0x297ca,43,52),(0x74f23,43,55),(51414,44,50),(8770,44,52),(0x2ee62,44,57),(0xcfc9d,45,50),(48078,45,53),(0x404472,45,55),(0x5f2e0,46,46),(0x63bee,46,48),(37317,46,50),(0x55d0c,46,53),(0x19c016,46,55),(0x46c15,48,55),(0x18a476,50,55),(83175,50,56),(0xb2030,50,57),(0x644a1,51,53),(0x1644d7,51,55),(0xccc1a,51,57),(0x15a565,52,52),(0x13b676,52,56),(0x5a277,52,57),(0xa3a6c,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(340,![13,19,40,17,-5,-39,-6,-24,-25,6,-20,31,32]),(0x22849,![1,-4,1,1,-2,-1,1,3,1,1,-3,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t12493 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12493

namespace W113Vega13.C00.N12496
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12496.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1b9d115c5a67bfb8,0x1001010121100,[.raw 2 0x1f7775f 10 0x1390209040133022404]⟩,⟨2,0x529ce473c961f50,0x1000110121100,[.raw 2 0x1fd775f 17 0x1e39193201290a240a1f0c183c0d013302]⟩,⟨2,0x8721803de755c290,0x1001010101120,[.raw 2 0x1f7775f 8 0x138020133022404]⟩,⟨2,0x15d62cf081da244c6,0x1020110101100,[.raw 2 0x1fd775f 16 0x139013701350134012b02220c013302]⟩,⟨2,0x112800c75c329cc3e,0x1001010101210,[.raw 2 0x1f77777 23 0x1380214390f350a340530052d052c052b081d02150f13]⟩,⟨2,0x49ef18b781a5baba,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x79582fc08b388168,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x67456b708cb6bd84,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404013802]⟩,⟨2,0x8b4ebe5dfd949fe0,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12f0201370134012d06]⟩,⟨2,0x21a2f0bfd039a8f2,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x36d21e978ae8e7d6,0x10110201110,[.raw 2 0x3dd7f57 18 0x1370222040139013601350134012b02230c]⟩,⟨2,0x1b0aa6f19d7506b4,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x3ba585113d165420,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12496.length) := [(0xe9780d5397fd1614,3,14),(0x128a0174681917a82,13,43),(0x6547ab0bd84d9c84,13,46),(0xd96c9307b8e4c6ba,13,57),(0x31bcf84a4b3be2e0c,14,35),(0x1b61d95831c515be4,14,36),(0x2f6af18ec33032ce,15,57),(0x1e9442f07ab490b4,16,48),(0x40ab0e909ad541578,16,53),(0x11ecf84719e79993c,16,56),(0x353201edfa6feb22e,16,57),(0x12ec3c2b07cbb2078,17,36),(0x1bf89261abddfb1c6,18,43),(0x358bb71233ba78f5a,18,53),(0x4e153a8a64d0ebf52,18,57),(0x105cff121a8cd218e,20,52),(0x152f58202cba6d6c,21,36),(0x1324eab2b438a110,21,53),(0x11a41898eeb5e0cf8,22,36),(0xe52719695cce8d4e,22,43),(0x4e4045df9f1c7b9c,22,48),(0x113dd27745f1566f6,22,53),(0x1220f7b8ad9a6f510,22,57),(0x251402e8d0322f504,23,35),(0x1927711de240485c,23,50),(0x27e7a1ce12e1dac5a,23,52),(0xc9e7abc87ff880a4,24,34),(0xbe854d4bfdfaf122c,24,35),(0xac9289d1c50c0548,24,36),(0xc447dd45ff51c258,24,47),(0x10144208ed507f81c,24,52),(0x1b26ddc4b01a492c4,24,55),(0x6cd6c41a986d31e2,25,49),(0x2aca409e424acd180,25,53),(0x7fb3dc1da98ad5a0,25,54),(0x23935bbd53649e0c,26,36),(0x158a9d3b27b2b9152,26,43),(0x2b8cfd66a25777676,26,52),(0x3bc89dc76204d8eda,26,57),(0x2c2b22ca1fb10c,28,40),(0x18febbcd51af09c4,29,29),(0x24de384e87d0833d8,29,48),(0x3de7fcf5e1b1c3b8a,29,52),(0x20248b4c48d2986c0,29,54),(0x1b045c5cb2de414ec,31,35),(0xa3fa89e8e1505e72,31,51),(0x49fa9a0503a79b6c0,32,36),(0x4e3e0a952080560a,32,48),(0xfdd0dbe7a5884ef0,33,36),(0x821ea2848a48f1a,33,48),(0x239cc3948bb3df08c,33,57),(0xc7c1a4d69b539d56,35,39),(0x7211121c61d09160,35,40),(0x5eda9937e29aa998,35,42),(0x174442ee54e68f8f0,36,49),(0x24f6f0a66dcb2f7c4,36,50),(0x842b4363daccce56,39,52),(0xb8160337d5e92f8,40,43),(0x3413d9d6dac47985,40,47),(0x304bc1d20870e857,40,55),(0x73130c3030b8873,40,57),(0xb7ae553e24c5703,41,48),(0xcd8e56385e6d1f7,41,52),(0x1fd3542f8dccb890,41,57),(0x28b50958142faf0d,42,48),(0x1eab2d7b407c459,42,53),(0x10004a9354ad354e,42,56),(0x689cfb0c58f301c9e,43,56),(0x9a381f8c0081bed7,44,50),(0x278e647084722c570,45,45),(0x278e0b2ce0a9c6783,45,46),(0x1216491db7b36384f,46,57),(0x91216f29b1f141a2,47,47),(0x2c3b56b4dcc0e8949,49,56),(0x14e2471fb9a3bd2e4,50,53),(0x100ed82c5f46b226e,53,53),(0x5ded8213dff99d1b,54,54),(0x63c314832f34a2ee1,55,55),(0x32e69007bd93f6bb,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12496 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12496

namespace W113Vega13.C00.N12499
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12499
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12499.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,16922,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0x22ab4,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,10605,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x34248,0x110201000110,[.raw 2 0x35fdfd7 8 0x13b02012f020704]⟩,⟨2,0x27128,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,18385,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404013802]⟩,⟨2,0x2617f,0x1101001010021,[.raw 2 0x177ddfd 8 0x13a020137022204]⟩,⟨2,0x32a90,0x1001010101120,[.raw 2 0x1f7775f 8 0x138020133022404]⟩,⟨2,57880,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,5420,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013b02]⟩,⟨2,11634,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12499.length) := [(1420,0,0),(6302,0,1),(5900,0,2),(5717,0,3),(4413,0,4),(6381,0,5),(6378,0,6),(6382,0,7),(6370,0,8),(5486,0,9),(5902,0,10),(5596,0,11),(5614,0,12),(2645,1,1),(5646,1,2),(6317,1,3),(6279,1,4),(5562,1,5),(5650,1,6),(5106,1,7),(5645,1,8),(6218,1,9),(5610,1,10),(4440,1,11),(5358,1,12),(2563,2,2),(5135,2,3),(4631,2,4),(6031,2,5),(6074,2,6),(6756,2,7),(6053,2,8),(6589,2,9),(6172,2,10),(6476,2,11),(4850,2,12),(2672,3,3),(5952,3,4),(5699,3,5),(5612,3,6),(5688,3,7),(5635,3,8),(5473,3,9),(6190,3,10),(6414,3,11),(5372,3,12),(0x91f4b,3,24),(0x5b5f7,3,32),(37178,3,36),(28214,3,40),(0x4019f7,3,45),(0xa2ae8,3,46),(0x19a32f,3,50),(0x50b97,3,55),(2895,4,4),(6157,4,5),(6103,4,6),(5871,4,7),(6099,4,8),(6146,4,9),(6421,4,10),(5213,4,11),(4843,4,12),(2596,5,5),(5117,5,6),(5810,5,7),(5140,5,8),(5311,5,9),(5478,5,10),(6034,5,11),(6924,5,12),(2566,6,6),(5808,6,7),(5146,6,8),(5272,6,9),(5500,6,10),(6054,6,11),(6902,6,12),(1940,7,7),(5806,7,8),(5115,7,9),(5360,7,10),(5666,7,11),(5146,7,12),(2588,8,8),(5269,8,9),(5513,8,10),(6053,8,11),(6878,8,12),(2134,9,9),(5278,9,10),(6284,9,11),(6771,9,12),(2430,10,10),(4890,10,11),(6292,10,12),(2219,11,11),(5900,11,12),(1353,12,12),(0x1d6b6a,14,35),(0xa2a98,16,35),(0x36cf8,17,35),(0x10cd2a,18,35),(0x42770,20,35),(0x32ca3,23,35),(0x85859,24,35),(0x1634b9,24,36),(31583,24,40),(0x72263,24,43),(0x8e98f,24,47),(258,24,48),(0xe5f9d,24,52),(0x25d25,24,53),(0x64039,24,56),(43896,25,45),(29013,25,46),(0x38d36,25,52),(97549,25,53),(0x1cc786,34,50),(0x13527a,34,53),(0xc2412,34,56),(13238,35,39),(0x19343,35,40),(14668,35,42),(0x2e3117,35,56),(77594,36,38),(0x2484fb,36,45),(0x6fe2a,36,48),(0x24fa43,36,51),(0x199a53,36,53),(23367,39,48),(1394,40,40),(1512,40,45),(8378,40,46),(18996,40,48),(1002,40,50),(32250,40,51),(15405,40,53),(0x187991,43,48),(0x16432a,43,51),(12613,43,56),(0xa1020,44,48),(0x3d93c,44,52),(0x1a569b,45,48),(0xe19fe,45,52),(0x22802,46,54),(0x9afb0,46,56),(0xae2d6,46,58),(95111,47,53),(0x10398e,48,50),(0x1a750c,48,52),(0x1a7256,48,53),(0x1c4d8c,48,56),(43572,49,52),(0x19050,50,52),(0x43ab8,50,53),(0x135ef3,51,52),(0xe0f7c,52,53),(0x116447,52,59),(0x9eec8,53,55),(0x3c28c,53,56),(0x49128,55,56),(0x37f50,56,56),(0x6b3fb,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1203,![21,-13,15,2,8,-21,-21,-9,-21,-5,12,6,40]),(31357,![4,-2,1,2,3,0,0,2,0,-1,-4,3,-2]),(453,![14,25,-35,3,40,-9,-9,-9,-9,0,14,-6,-13]),(179,![37,11,15,0,40,-25,-25,-11,-25,-33,-25,5,40]),(287,![28,-40,18,20,6,8,8,-33,8,15,-20,-38,-18]),(748,![40,7,-34,-11,20,-3,-3,-5,-3,15,19,16,-31]),(883,![10,-12,-17,12,1,-5,-5,40,-5,27,-5,-17,22])]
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
theorem conclusion : AffineWireTree.Solves t12499 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12499

namespace W113Vega13.C00.N12500
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12500
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12500.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x24aca8d351a396bb6e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x6e9e96f889b116e6980,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x19303596f6da89f58230,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1b8c91f7bf1ba559cbc,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x58c612b76473417f4ac,0x1001010111002,[.raw 2 0x1f7757f 10 0x13b0201390132012d06]⟩,⟨2,0x79ab3e249f491f479d6,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404013802]⟩,⟨2,0x1404552e078ab7daba6,0x111211000011,[.raw 2 0x3575ff5 8 0x139020704013202]⟩,⟨2,0x96c7f592ecf7b00c552,0x1001010211001,[.raw 2 0x1f77d7d 16 0x13b020139013701340132012d02230c]⟩,⟨2,0xbc04e9e5e8ff1897022,0x1101001010021,[.raw 2 0x177ddfd 8 0x13a020137022204]⟩,⟨2,0x14d5f1a8b98a107849de,0x1001010101120,[.raw 2 0x1f7775f 8 0x138020133022404]⟩,⟨2,0x7a6c0a0ac9ab12cf1f8,0x110101000112,[.raw 2 0x35ddfd7 10 0x1390132012d06013b02]⟩,⟨2,0x2359e28307d5c9bc1ae,0x110101020110,[.raw 2 0x35ddfd7 14 0x137013401330132012d0a013b02]⟩,⟨2,0x33ac6b836d155cfd360,0x210011000111,[.raw 2 0x3df5fd5 8 0x12d020134020304]⟩,⟨2,0x4cb2903cee4a8a61c8e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x1ecb11c819e8908f6f2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x46edb35713725e2802,0x1101001210001,[.raw 2 0x177ddfd 21 0x13b013a01350134012c012b0223020f0137022204]⟩,⟨2,0x2fb9f519a890476824c,0x110121000110,[.raw 2 0x35ddfd7 10 0x1370134012d06013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12500.length) := [(0x5586ded1687ca9377d8,13,35),(0x58bc0f3d12e0688e97e,13,46),(0x6b9a4b266434b7a79848,14,34),(0x90a472d763c9e226144,14,35),(0x233f6e2fa2bed655cb74,14,43),(0x2db0269e85df21f796c,14,56),(0x1c1f077189aee90a1772,15,53),(0x182a20c98ff1fab40372,16,45),(0xf7682d51ea6303aa548,16,46),(0x732e749317e62a2cee4,16,48),(0x15f28a3be8600b2a9e60,16,50),(0x1e8de6c6c00c4ab40e4,16,53),(0x1694045049eaae574f22,16,56),(0x5d042c87e1d26cc06da,16,58),(0x5a9c0d2ad22e9f361cc,16,59),(0xcd488b921a52fc2cf2c,17,35),(0xad98b2bb8061d513bc,17,52),(0x417d59604f9cbe6fe0,18,50),(0x37c25228312622eca8e,21,52),(0xb50bcdf7e0da01b44e,22,43),(0x31f12466872ab763544,22,56),(0xca365d1747a9e15fdc58,24,36),(0x19319a3e2ded20acc6c,24,39),(0x11166b0d210f6185eafe,24,52),(0x30582e71263d6e7d0b0,24,53),(0x2c9109e732403354f598,24,57),(0x120708815f20508bd09a,25,51),(0x1ca7aca305d5481fba8,25,53),(0xc2a92ec7c5b6de49562,25,59),(0x81ca52d099dd10cb1320,26,35),(0xd9c8b85270c0811de38,26,46),(0xa643ff4f44d42e0d978,28,52),(0x62ab15a1f4b57dd3f8a,28,55),(0x5edac1c4e3fabe4811c,29,29),(0x16276436f0c53c12e81c,29,43),(0x1e1f77a8af87a9214dd0,29,52),(0x30e54f6f01238206f86c,31,35),(0x1c12b87e5f91d1567f98,31,45),(0x425dc89fafba959ac7e,31,48),(0x1811a6ee23de03f2367c,32,36),(0x1a54daa287dd2c892bdc,32,52),(0x2a25a54d37da901d1d04,33,36),(0x16693696ffb1a4292334,33,46),(0x17f982c6c17d6a9173ba,33,52),(0x47f882a4aab8355713c,35,38),(0x1545dc12e8b362e7c300,35,39),(0xc868cd206da7a3a12d8,35,40),(0x388370247b5300b9afe,36,38),(0xe4123e81421567b7e6dc,36,51),(0x1cdc036f86d41997722,38,43),(0x330428b02e502b8881b,38,52),(0x28e868295b92e2b4c0d,38,57),(0x7b1fe17803e2065bd8,39,48),(0x4244b6eee9899702f6b,39,55),(0x1201c9294538a05cae1,40,48),(0x2c9187152582ecd74c7,40,55),(0x2b1d08abf7116830b7,41,53),(0x3deafa72fcd369b7551,42,48),(0x1f303c57848fdb815fa,42,52),(0xb9798b4c30fb635e0ca,43,43),(0x39e1b3bac6693ec41bcd,43,51),(0x48c437c9b60d77d4e439,44,57),(0x3a1de0616349c2acca6b,45,53),(0x3b448b538499748d69bd,45,57),(0x6c7d02fbb34db24ffba0,45,58),(0x45b19ff5fb1aa5e3ea7,46,46),(0x542ac8e43601db0b9b1,46,51),(0x3a9c3da8bce390a3f8c0,46,58),(0x38d52d23011415ddbbb0,46,59),(0xc27172a0ccbac315495,50,56),(0x2279687c60661e9963a7,51,58),(0x4fa67f45a91cc792dd4c,53,55),(0x12a4962b11ebd86d40c7,55,55),(0x167520d3df84071e202c,56,56),(0x836d184bb160f73c3daa,59,59)]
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
theorem conclusion : AffineWireTree.Solves t12500 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12500

namespace W113Vega13.C00.N12501
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12501
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12501.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x53edc489bd78b0,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x346769684b11d6,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x63bb035e4a86f8,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13a0201360131012e022308]⟩,⟨2,0x4544656854a8fc,0x20110101100,[.raw 2 0x3fd775f 10 0x13a0201330131012e06]⟩,⟨2,0xa3b6700118a02,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0xd0f8bf3f9ef02,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xda786f59416c8,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x536c5670e34462,0x1001010101120,[.raw 2 0x1f7775f 8 0x138020133022404]⟩,⟨2,0x26a534313970f4,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404013802]⟩,⟨2,0x14a3719a5c4d2,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x3d6e6244ac852,0x1121001010011,[.raw 2 0x177ddf5 10 0x1330131012e06013a02]⟩,⟨2,0x41b5326079b96,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12f0201370134012d06]⟩,⟨2,0x36bc0493f045e,0x10210101100,[.raw 2 0x3df775f 10 0x13a0201360131012e06]⟩,⟨2,0x2d4832d1f58e98,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x2342a873e3e6fe,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0xdb6ff9485b0f8,0x1201100111000,[.raw 2 0x1f5f57f 8 0x134020304012d02]⟩,⟨2,0x1bb51f1d69e44,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x1360132012b022308013a020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12501.length) := [(0x5e2f858d563da8,3,13),(0x3948f8ba75e394,3,15),(0xa65eebd0207378,3,25),(0x1ff012ee7c8810c,3,26),(0x788655caefb4b4,3,31),(0x1f12152299f588,3,40),(0x3033e7bef9510c,3,41),(0x1478a7668d553c,11,49),(0xb44962d8945992,13,48),(0xb1f92a03a2cbe,15,50),(0xabfcf9ec386708,16,53),(0x8efc7282302336,16,56),(0x170da67d3f20b48,18,35),(0x28e441cf911c48,19,53),(0x7dbcd84b056118,19,56),(0x4d1cc22d83b22a,22,45),(0x2371b4546f8338,22,52),(0x7f351da1b450dc,22,56),(0xd99079df2aecac,23,35),(0x18800781e9deed0,24,34),(0x311f02fe5e6cafc,24,35),(0xbbbbbdc9cb09e0,24,36),(0x117eda5f9378b38,24,46),(0x3ecb2003fe14d8,24,47),(0x7741825f69515a,24,48),(0x5e4c753a01644,24,50),(0xc28cd8f8535a4,24,57),(0x13b3e51ad1a9964,26,36),(0x470b7b440c4d6c,26,52),(0x2de3898a40c20a,29,52),(0x15414ed013df998,29,58),(0x21100917f009e4c,31,35),(0x1b7a735561e1edc,31,50),(0x3f06e0a1bf24e0,31,53),(0xa0dd1f3194f038,32,36),(0x7ee8bdd1a2cae6,32,52),(0x1673ed1b210f90c,32,56),(0x94e4d52820edac,33,53),(0x24c52ec3489d1d8,34,45),(0x51a11fb7358e0e,34,52),(0x6cf17dee3e112c,34,56),(0xf88a8709f0afa,35,40),(0x468508a30394e42,35,45),(0x14a4bcadf8eed7e,35,56),(0x349d78748acae42,36,44),(0x6fd5bc4f4dbce6e,36,51),(0xed2c499b79ae1,39,53),(0x7d3990986010,40,50),(0x27144e6af8298,40,51),(0xb5093a3875ec0d,43,51),(0xb97b0ac8bd3ded,44,50),(0x4f614b4209c5f2,44,57),(0x7f7245c879c85e,45,45),(0x11641e7955339e3,45,46),(0xef8829a6970610,45,48),(0xdb4e84058dd809,46,46),(0xf8132b06b30145,46,48),(0x252399e29acecc5,46,51),(0xae00905e669796,47,58),(0x501a365c84420f,48,48),(0x345f31781c4a43,49,56),(0x15de9749a6866c0,50,50),(0x1926891fba3ede9,50,52),(0xede2e37a68bc88,50,58),(0x1aae425d667e265,51,52),(0x978307711b100f,52,52),(0x12089391f5a0f7,52,56),(0x99b6239129cf4d,53,53),(0x17ac3720d24a45,53,57),(0x1eda647b4dedf19,54,54),(0x18e3a51beb4463f,54,57),(0x5621d210bc1a6f,55,58),(0x154b5f15638130c,56,56),(0x1c46e4d7758f0ae,57,58),(0x2b686ac583b3046,58,58)]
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
theorem conclusion : AffineWireTree.Solves t12501 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12501

namespace W113Vega13.C00.N12507
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12507
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12507.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6edd263,0x110101000112,[.raw 2 0x35ddfd7 16 0x13d013901360135012b02230c013b02]⟩,⟨2,0x7add72a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x1992064,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xafbe2c7,0x1001020111001,[.raw 2 0x1f7f57d 10 0x13b0201370134012d06]⟩,⟨2,0x94f0219,0x1020110101100,[.raw 2 0x1fd775f 20 0x13d013b0139013701350134012b022310013302]⟩,⟨2,0x280226a,0x110101011002,[.raw 2 0x35ddd7f 8 0x138020304013102]⟩,⟨2,0x36213e3,0x120101010001,[.raw 2 0x37dddfd 16 0x13802013a013701340132012b02230c]⟩,⟨2,0xd6d754,0x100101111200,[.raw 2 0x37dd57f 12 0x12c020304013a0139012b06]⟩,⟨2,0x3d07174,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013802]⟩,⟨2,0x4b2dac1,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x44d7790,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x39149c9,0x1011010000211,[.raw 2 0x1d77ff5 12 0x13a0139012b06012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12507.length) := [(0x41157,0,0),(0x8230c,0,1),(0x82248,0,2),(0x8224c,0,3),(0x8229e,0,4),(0x82132,0,5),(0x82042,0,6),(0x822b2,0,7),(0x82131,0,8),(0x8222b,0,9),(0x820ef,0,10),(0x820b4,0,11),(0x82224,0,12),(0x41028,1,1),(0x820d3,1,2),(0x822e3,1,3),(0x82425,1,4),(0x821a7,1,5),(0x82110,1,6),(0x82083,1,7),(0x8219e,1,8),(0x820c6,1,9),(0x82301,1,10),(0x8225e,1,11),(0x81fd7,1,12),(0x313ea727,1,24),(0x4106b,2,2),(0x82280,2,3),(0x82352,2,4),(0x821c8,2,5),(0x820e8,2,6),(0x8214c,2,7),(0x821e9,2,8),(0x821a7,2,9),(0x822a1,2,10),(0x821d8,2,11),(0x8206e,2,12),(0x41092,3,3),(0x8221e,3,4),(0x82183,3,5),(0x82194,3,6),(0x82172,3,7),(0x82199,3,8),(0x821d7,3,9),(0x820f2,3,10),(0x822b5,3,11),(0x821a4,3,12),(0x7dde6a7,3,13),(0xf5785c1,3,25),(0x84db59b9,3,44),(0xc38ec1eb,3,46),(0x4d5dfa58,3,51),(0x8810599a,3,52),(0xebf77113,3,57),(0x29b0bbc4,3,59),(0xb41f0e70,3,60),(0xa9afaa03,3,61),(0x41093,4,4),(0x820ec,4,5),(0x81ff4,4,6),(0x8244e,4,7),(0x820dd,4,8),(0x822b3,4,9),(0x81fe1,4,10),(0x81f50,4,11),(0x823e6,4,12),(0x410f7,5,5),(0x82307,5,6),(0x821b3,5,7),(0x8220b,5,8),(0x82169,5,9),(0x821e8,5,10),(0x82279,5,11),(0x822cc,5,12),(0x41063,6,6),(0x823b8,6,7),(0x822e6,6,8),(0x82463,6,9),(0x82263,6,10),(0x82002,6,11),(0x8215c,6,12),(0x40edf,7,7),(0x821ac,7,8),(0x81f29,7,9),(0x8231b,7,10),(0x825d0,7,11),(0x81f78,7,12),(0x410fc,8,8),(0x82166,8,9),(0x821d7,8,10),(0x82250,8,11),(0x822bd,8,12),(0x40f75,9,9),(0x822ec,9,10),(0x824db,9,11),(0x821dd,9,12),(0x4107b,10,10),(0x82117,10,11),(0x82369,10,12),(0x40e87,11,11),(0x8232c,11,12),(0x40eb8,12,12),(0x153f814be,12,35),(0x6cc2333,15,35),(0x2d9ad1db,16,35),(0x1a834ce3,17,35),(0x20565e68,17,43),(0x67340ae,17,57),(0x131bc333,17,61),(0x7c5b026,18,35),(0x89845c6,18,61),(0x371d8f9,19,57),(0x4946787,19,61),(0x26084ac3,20,35),(0x6bc1ab0,22,61),(0x324be28a,24,35),(0x198534fa,24,43),(0x9a38072,24,47),(0x242a5a0e,24,50),(0x3e2a9862,24,52),(0x1bf4d5a,28,61),(0x821e10f,29,57),(0x5020c25,35,39),(0x846a6f25,35,50),(0x3f30c1a1,35,53),(0x5b4cbb1,35,58),(0x5069f0a0,35,59),(0x88d0d7c9,35,60),(0x159de9a,36,39),(0x2058ae25,36,46),(0x770acb,36,51),(0x9ff92,39,43),(0xb86470,39,48),(0x21b2157,39,57),(0x3043793,39,61),(0x4c538dcf,44,50),(0x1d2c64f6,44,52),(0x1916309,44,61),(0x25a77df0,46,47),(0xcfff9d6,46,48),(0x1345ba3f,46,54),(0x33a09f3,47,51),(0x23b7e9a1,47,57),(0x2eb92cdf,48,55),(0x388a77e,48,57),(0xf8b0b1f,49,51),(0x2586edb9,49,61),(0x9d362d3,50,57),(0x4eb7a365,50,61),(0x42a49026,51,52),(0x2811633,51,53),(0x27547219,51,54),(0x153e760e,52,53),(0x25407342,52,55),(0x3a5e858,52,58),(0x1117a3c8,53,55),(0x299951cd,53,57),(0xc4d0f0c,53,60),(0x47e17f61,53,61),(0x24592aab,54,57),(0x128ba475,55,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xc35b9,![10,-3,-23,29,40,-11,-32,9,-11,-10,1,-2,6]),(73027,![4,-19,-8,0,20,1,25,-40,1,-30,17,39,-19]),(0x49c9a,![8,-29,-20,13,19,9,-33,4,9,13,20,-20,-40]),(0x150da2,![27,16,17,-29,-3,-20,-40,14,-20,12,4,-16,13]),(0xc9dae,![6,-5,-1,40,1,-8,5,20,-8,-18,0,-38,26]),(0x183e66,![13,-1,12,-11,-13,-17,2,8,-17,-19,1,13,40]),(0x8a159,![27,14,0,29,35,-17,-40,16,-17,-4,-14,-24,3]),(0x20a227c,![1,3,4,-3,-3,-2,0,0,-2,1,-1,1,4]),(0x3a62a,![7,10,-7,28,14,-10,-40,25,-10,16,-7,-31,21])]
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
theorem conclusion : AffineWireTree.Solves t12507 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12507

namespace W113Vega13.C00.N12509
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12509
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12509.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x8267b1becfe3f178ec2,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x4a3b0799b0a49d91fe8,0x110101000112,[.raw 2 0x35ddfd7 10 0x13e0138013106013b02]⟩,⟨2,0x17f3a8f7c4289631fde8,0x110101002110,[.raw 2 0x35ddfd7 6 0x13e02013b02]⟩,⟨2,0xee04a77e7566129578,0x110101001210,[.raw 2 0x35ddf77 25 0x13e020a3d143b0a3a143905340533142d021b061802151e15]⟩,⟨2,0x18de39786d2bd80266a8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x6bfc8fb235a4233b370,0x1001010111002,[.raw 2 0x1f7757f 10 0x13b02013e0138013106]⟩,⟨2,0xd5986ab86991bf923a4,0x1001012110001,[.raw 2 0x1f775fd 10 0x13b012c012b06013e02]⟩,⟨2,0x1538d353ba7722ff84,0x110101020110,[.raw 2 0x35ddfd7 19 0x13e0139013701340133012d0204020f013b02]⟩,⟨2,0x708003c1b589b2f32d6,0x1001010110201,[.raw 2 0x1f775fd 25 0xa3d143b0a3a143905340533142d021b061802151e15013e02]⟩,⟨2,0x20e777c11af5d848820,0x110101020001,[.raw 2 0x35ddffd 16 0x13802013c013a01390137013402230c]⟩,⟨2,0xf3cd7d2e32c1830d85e,0x120101010001,[.raw 2 0x37dddfd 16 0x13802013a013701340132012b02230c]⟩,⟨2,0x5381fa75871f29f692c,0x110110201110,[.raw 2 0x35d7f57 10 0x1370222020b06013d02]⟩,⟨2,0x4272ef4b6a037f24e18,0x110112001110,[.raw 2 0x35d7f57 8 0x137020b04013d02]⟩,⟨2,0x3180547dbf33813a19e,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013802]⟩,⟨2,0x2708486ec59c569e6cc,0x1001010121110,[.raw 2 0x1f77757 16 0x13c013a01390137013402230c013802]⟩,⟨2,0x9ec664403ed717c9c2,0x110201010001,[.raw 2 0x35fddfd 12 0x13802013701340131020308]⟩,⟨2,0x1a145c80872deaa3990,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0xbfd1802db6f3d1e39b4,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13d01370134020308012d02]⟩,⟨2,0x5c97b7d983b9526d44,0x110100120100,[.raw 2 0x35df7df 16 0x13a013901380137013402230c013c02]⟩,⟨2,0x4dd137ec30f4d849c40,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013d01370134020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12509.length) := [(0x9f45a1402ca4f334e7a8,13,35),(0x247de9ea59ab72cf743c,13,43),(0x13c89e3e45991e4cbce6,13,62),(0x1ae13adb2ccb539e66a2,14,43),(0x2fcdf1aefab72f617fb8,14,58),(0x151a039f11c369c2b388,16,46),(0x21fb02228fd842750bde,16,51),(0x2b9c141f9edbcf0f1c08,16,57),(0x49c7d3da499e73543b14,16,58),(0x43177669f71ff2c4ab5a,17,52),(0x3e2ef4027e3baae11fc8,18,35),(0x1c7e9de6ac29aa54d3a6,18,46),(0x212a00a9ca9eb5960b0e,18,57),(0x1d565a1d3fd9206783dc,18,58),(0x4120569d0a10a8629b6c,19,35),(0x83276837e362000ff9c,19,46),(0x1a5f8cf8d4956199e95c,19,57),(0x11b9a320a028485bf74e,19,58),(0x78e8b750eb9d15080018,20,35),(0x1f8e96f5852208b2bee,21,52),(0x6ca19d7382618124098,23,52),(0x9571da68676b2e70d320,24,34),(0x2075c82c86d8dff921e8,24,43),(0x35e7d2c010ef88732c04,24,48),(0x364da90c28776a900162,24,53),(0x9536019dc763c86f726,24,61),(0x2f1040db63b12e2c7fb0,25,52),(0x13e2c1047e43c5ab9706,26,52),(0x1262fdcd7cf3f6554388,27,52),(0xfa8f62786baafda07a2,28,52),(0x21a14d9de9000f1251a,28,55),(0x3ab701d32bd489a7bbb0,29,56),(0x1f1d7f0c4d0dfd9883a,30,55),(0x60baa7cce9f1380cdca,31,57),(0x3bde2fe88833bd066c0,31,58),(0xe183d342c5492d87dfe,32,48),(0x1aed8523c94f51683a92,32,62),(0x313dbf48486cc0382ea8,33,35),(0xa7a7360cae60617e9bc,33,46),(0x370a407c52a10994296,34,38),(0xc237b9e5b509b9d2a54,35,39),(0xa35258c6d391352d940,35,40),(0x77b557fd36694adb864,36,38),(0x32add3f2256106f791c,38,43),(0x2ea8aee17d15a2e7a5d,38,48),(0x9e7a7eb16e1ac879943,38,52),(0x1e656ca65fcd04240e1,38,53),(0x3b7f7cd9171ab66802a,38,59),(0x3e30255271bac7460c,38,61),(0x179e377c58b6c2c080b,39,44),(0x1d63410e973e648fe61,39,52),(0xcd8aada4a600f27928d,39,55),(0x1eb8bf6811fa9dde074,39,61),(0x3a3966e3d771d50c75e,40,55),(0x33a602f73684e94b19a,40,56),(0x6fea96685923142ae75,40,59),(0x651d1db9152b1e0f03e,43,44),(0x13c6d3a9cd697c3c8fd3,43,57),(0x3c61242f6feac3545907,44,55),(0x35944d82067ac9d9a871,46,47),(0x2efaff7df8f7f1d06ea5,46,60),(0x469905986fb10f2ca035,46,62),(0x1eecf980dc0c12649a03,48,56),(0x2598fa997a854b2c38d5,49,58),(0x5a7e341bdc31fed1bbb,51,51),(0x63009cbabfe14d98760b,51,54),(0x16f9004fa3e894c5e1eb,53,55),(0x1a9eefe82a922b460108,53,58),(0x60196a678bc5185a7549,54,55),(0x1162c8c013756e89c4cc,55,61),(0x2f75b9ee8764ae518af,58,58),(0x5ecfdbb8000b0a457dfb,59,59)]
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
theorem conclusion : AffineWireTree.Solves t12509 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12509

namespace W113Vega13.C00.N12510
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12510.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,27332,0x1001010110002,[.raw 2 0x1f775ff 8 0x13e020135020104]⟩,⟨2,60552,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x451f3,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13e020137020b04]⟩,⟨2,65783,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104013e02]⟩,⟨2,8032,0x120101010001,[.raw 2 0x37dddfd 16 0x13802013a013701340132012b02230c]⟩,⟨2,50069,0x110101020001,[.raw 2 0x35ddffd 16 0x13802013c013a01390137013402230c]⟩,⟨2,0x1ca45,0x110101010002,[.raw 2 0x35dddff 8 0x138020131020304]⟩,⟨2,32012,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013802]⟩,⟨2,0x22291,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,3203,0x110210001111,[.raw 2 0x35f7f55 12 0x13a022404013d0137013406]⟩,⟨2,98443,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13d01370134020308012d02]⟩,⟨2,0x1be27,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013d01370134020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12510.length) := [(6387,0,0),(13731,0,1),(13725,0,2),(13556,0,3),(12473,0,4),(13226,0,5),(13395,0,6),(13528,0,7),(13240,0,8),(13634,0,9),(13501,0,10),(13979,0,11),(13814,0,12),(6825,1,1),(13876,1,2),(13293,1,3),(13376,1,4),(12857,1,5),(13136,1,6),(13075,1,7),(12877,1,8),(13273,1,9),(13014,1,10),(14030,1,11),(13861,1,12),(0xd5f34,1,24),(52640,1,57),(0x18d217,1,58),(7284,2,2),(13181,2,3),(13532,2,4),(12655,2,5),(13284,2,6),(12683,2,7),(12619,2,8),(12725,2,9),(12582,2,10),(14262,2,11),(14703,2,12),(6904,3,3),(13725,3,4),(13338,3,5),(13229,3,6),(13154,3,7),(13314,3,8),(13320,3,9),(13043,3,10),(13251,3,11),(13150,3,12),(0x11d420,3,44),(0x36e906,3,46),(0x1167b4,3,51),(0x26a5ec,3,55),(0x171ac4,3,57),(0x119c5e,3,60),(0x93569,3,61),(6481,4,4),(13684,4,5),(13760,4,6),(13271,4,7),(13680,4,8),(13053,4,9),(13302,4,10),(13016,4,11),(13631,4,12),(6878,5,5),(13396,5,6),(13452,5,7),(13716,5,8),(13255,5,9),(13436,5,10),(12428,5,11),(12534,5,12),(6735,6,6),(13093,6,7),(13390,6,8),(12861,6,9),(13122,6,10),(12822,6,11),(13267,6,12),(0x51b50,6,52),(6846,7,7),(13436,7,8),(13716,7,9),(13693,7,10),(13023,7,11),(12554,7,12),(6862,8,8),(13259,8,9),(13448,8,10),(12416,8,11),(12550,8,12),(7115,9,9),(13727,9,10),(13743,9,11),(12620,9,12),(6865,10,10),(13002,10,11),(12553,10,12),(7545,11,11),(14351,11,12),(7487,12,12),(0xa275d,13,35),(0x9c7d9,17,35),(0x1cc21,17,52),(0x255e7,18,35),(0x2445e,19,35),(0x192182,20,35),(0x2d09e,20,52),(72068,22,52),(0x6f2b9,23,52),(12334,24,36),(0x262e4,24,43),(0x6ffb9,24,48),(19775,24,54),(50702,25,57),(0x2e11d,28,35),(0x1adbd,28,52),(0x454a2,29,35),(0x397d5,29,52),(0xa7271,33,52),(0x19d373,34,46),(51507,34,51),(0xdca8a,34,55),(0x9dad7,34,60),(73528,35,37),(33513,35,39),(0x67964,35,46),(0x2f459,35,58),(0x15cec1,35,60),(0x2352e8,36,51),(0x31cc0d,36,55),(31950,38,52),(1286,39,39),(10297,39,52),(50658,39,55),(55821,39,57),(26660,39,58),(0x8a2a0,43,44),(0x12db56,43,46),(0x14ebb2,43,51),(0x153e69,43,55),(0xac6f7,43,58),(0x118fb6,43,60),(80138,44,48),(62243,45,58),(0xa4166,46,47),(0xca858,46,49),(0xc491a,46,52),(0x1322a7,46,53),(0x4d889,46,54),(0x2ae53,47,57),(0x1a121,49,51),(57239,49,57),(0x103f90,49,58),(0x40cea,50,57),(0x30f61,50,61),(82387,51,53),(0xbb7aa,51,54),(0x66410,52,55),(22415,52,60),(0x23695c,53,55),(0x17bc4a,53,58),(0xbb7cd,54,55),(0x92b43,54,57),(0x32110,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(630,![9,18,35,-1,-2,-20,-3,-15,-20,-8,-16,35,40]),(228,![40,-24,-32,9,35,-26,-30,13,-26,-4,17,-22,34]),(577,![10,7,-12,-3,-23,-9,-19,17,-9,40,17,33,-14]),(3134,![3,5,-2,40,11,3,-3,-7,3,7,-12,6,-8])]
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
theorem conclusion : AffineWireTree.Solves t12510 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12510

namespace W113Vega13.C00.N12511
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12511
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12511.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x22c973671b3fac66a4e5d4,0x110101000112,[.raw 2 0x35ddfd7 19 0x13c013901360235012d012b0401030f013b02]⟩,⟨2,0xbb53fea89d86078f5313e,0x110121000110,[.raw 2 0x35ddfd7 10 0x1370134012d06013b02]⟩,⟨2,0x1c1a16f8d5070b6e0262c8,0x1000100110200,[.raw 2 0x1fdf5ff 8 0x13902013a020604]⟩,⟨2,0x210017e6f168ebb98eee46,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x57b6ecce2b0e4d2356d6e,0x2100100110100,[.raw 2 0x37df5df 12 0x1340132012d06012b020304]⟩,⟨2,0x165d94e2a98bd6215b72ea,0x1000200111100,[.raw 2 0x1fff55f 14 0x13202013c0136012b020702030a]⟩,⟨2,0xb943685958452f5cabb3a,0x1001010111002,[.raw 2 0x1f7757f 19 0x13b02013c013901360235012d012b0401030f]⟩,⟨2,0xb235dfc55147af66dc80c,0x110101200100,[.raw 2 0x35ddfdf 10 0x13c020604013b020104]⟩,⟨2,0x23b874e2593887320565f2,0x1001010211001,[.raw 2 0x1f77d7d 33 0x13b0201af3c19391e37283614350f2e0a2d0a2b06275a2330213619460101c31b]⟩,⟨2,0x437da0adcd5351bd49d36,0x120100101100,[.raw 2 0x37df75f 31 0x13c020304053b0a390a380f370f33052e0f2b02210619061806160a0d2d19]⟩,⟨2,0x134cd110fcfb676c7035f0,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13c013b01370601360131012e022308]⟩,⟨2,0xd4b3c6ef3b665dfbc56dc,0x20110101100,[.raw 2 0x3fd775f 14 0x13c013b01370601330131012e06]⟩,⟨2,0x5754af3b210bbe5c0c050,0x110110200100,[.raw 2 0x35d7fdf 16 0x13c02070401360132012b022302030a]⟩,⟨2,0x1560c85f17248f3fa897d8,0x1020110101100,[.raw 2 0x1fd775f 29 0x3c3c5a3b1e393c3719351932052e322b01270c10080f020e6e19013302]⟩,⟨2,0x16ddda3dab931cc8e81e8,0x120100110100,[.raw 2 0x37df5df 10 0x13c020404012b020304]⟩,⟨2,0x79d353b59e6b867b23826,0x1001020111001,[.raw 2 0x1f7f57d 10 0x13b0201370134012d06]⟩,⟨2,0x952005872cddd1f852014,0x120101010001,[.raw 2 0x37dddfd 16 0x13802013a013701340132012b02230c]⟩,⟨2,0x192cf652bbf3c219fc0e94,0x110101010002,[.raw 2 0x35dddff 8 0x138020131020304]⟩,⟨2,0x200156dbbe095f6d5ce28,0x110101011002,[.raw 2 0x35ddd7f 8 0x138020304013102]⟩,⟨2,0x2b395025b6e213ac84748,0x2101100110000,[.raw 2 0x375f5ff 12 0x134020132012d012b020308]⟩,⟨2,0xa70157e2fcc46c282127e,0x110011001211,[.raw 2 0x35f5f75 10 0x12d0203040139020904]⟩,⟨2,0xefe844759e43374048688,0x210011000111,[.raw 2 0x3df5fd5 8 0x12d020134020304]⟩,⟨2,0x50b4652dd970d4cd22668,0x2010011001111,[.raw 2 0x3df5f55 12 0x132012d012b020308013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12511.length) := [(0xba44724726967f74c60854,1,17),(0x13ef768de52342bf3e14a,1,39),(0x10fa8c5cde9bf7bb608e80,3,15),(0x648f242055af21021ca3d8,3,38),(0x1767514cad5f6e16e858a4,14,14),(0xb4350fe7421ae1da5239c,14,45),(0x2755084788302dbca99a34,14,46),(0x13284dd6a198cd4a64445a,14,58),(0x66240d10060bf90799f7dc,16,35),(0xc4a57680c223a8397f58e,16,45),(0x889405aebde4e3f78222de,16,50),(0x5dc4acaf64970a5bd5284,16,51),(0x283c13fa032df90fda646,16,53),(0x43e0633b0108e566376384,16,58),(0xa9792a22304a34c823de12,17,52),(0x2155a201e4f8a6f8c947f2,17,54),(0x11125538e48a8ade35376e,19,51),(0x1f9bcb72e276d21363569a,20,57),(0x1b414d11edc4fc4802c8d2,23,55),(0x10a017efb7166e4b66fd5c,23,60),(0x3172379aacd38a6d87a7a6,24,43),(0xb081a0e65e2c13a1e0986,24,50),(0x58e942418dec4bc281ee,24,55),(0xb08f9c8f3e2083f19a43dc,24,60),(0xbd078827f3d5ba8ee3b64,25,25),(0xa81217340c085079cb730,25,35),(0x49f9c60694f5b3cf45ccca,25,59),(0x161d9ad3add28732496e8a,27,54),(0xb8835d2d391be96de26ebe,27,60),(0x3d07832647011ef099292a,28,55),(0x5f0e27ce54c0a1d6c88624,29,54),(0x578c24959be6fa606d5ba2,29,55),(0x5c8cd22dbcec0a756b48e4,29,60),(0x2870b2fc4bed2799d60280,31,51),(0x100a138d5d3b5b80d5b21c4,32,36),(0x3e3840ef9ab92235b09f8,32,50),(0x46287822aa9afe1e17bbda,32,52),(0x9a4ce2393e170cc456800,32,54),(0x193831bb91a2ad33c585fc,33,50),(0x14678ef4f92279a7b179b6,33,57),(0x24d0d94f8a778c77c1e842,35,39),(0xe6918a68866108db9ec08,35,40),(0x19170cada22bb3146ac9e2,38,43),(0x527cb00d84a75d2e7c6ae,38,50),(0xd59d50a83306e255f9eea,38,54),(0x188212cac01ea1e261acd3,38,60),(0x2087852ba618e868bdfd,39,39),(0x145e2472d028c65ef6affa,39,45),(0x3d9a27511bac00415a3a2,39,50),(0x2d18b9f4286ff0eea444d,39,54),(0x16b6de22a6e1227187e684,39,55),(0xea170627dbce19c845e9f,39,57),(0x3dc4ff6c71377d08c0b3d,39,58),(0x1a890fb301b9a7af5326b,40,60),(0xb60e602f793eb3eeb8985,43,44),(0x248826881a54febc5151c3,43,58),(0x4e361b3c9dbef250c24b2b,45,53),(0x38a80a3c463089da0a0b7,46,46),(0x4064725de884732f877074,46,53),(0x35737ac33f7fb6024e0fcb,47,55),(0x8419aa1d4051aef4cb3870,48,51),(0x2fb457474b4a55b24dc766,48,53),(0x182c9bc9fb8c717292dfae,48,60),(0xb1c711158cd8b34419a9f9,49,58),(0x83276b0c6672b8104fdbe3,51,52),(0x590b445888e8bb75448056,54,55),(0xaa663e6b72f38664f8226,56,56),(0x5d394b572d5ba13b8371f8,57,57),(0x35749574c07ed1e1dc2aed,59,59)]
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
theorem conclusion : AffineWireTree.Solves t12511 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12511

namespace W113Vega13.C00.N12512
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12512.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x5b794,0x110201000110,[.raw 2 0x35fdfd7 8 0x13b02012f020704]⟩,⟨2,69446,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013b02]⟩,⟨2,71020,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x3ba34,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x255f4,0x120101010001,[.raw 2 0x37dddfd 16 0x13802013a013701340132012b02230c]⟩,⟨2,79097,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,8408,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12512.length) := [(6877,0,0),(15561,0,1),(16477,0,2),(15047,0,3),(13982,0,4),(14958,0,5),(14622,0,6),(15831,0,7),(15029,0,8),(14833,0,9),(14126,0,10),(14901,0,11),(16219,0,12),(6884,1,1),(13920,1,2),(15302,1,3),(14999,1,4),(15333,1,5),(14995,1,6),(15364,1,7),(15300,1,8),(15900,1,9),(15531,1,10),(15390,1,11),(15000,1,12),(0x125dbb,1,59),(6887,2,2),(15224,2,3),(15739,2,4),(14924,2,5),(14883,2,6),(14774,2,7),(14857,2,8),(15486,2,9),(15627,2,10),(15868,2,11),(15212,2,12),(7461,3,3),(14995,3,4),(14904,3,5),(14903,3,6),(14872,3,7),(14911,3,8),(14940,3,9),(14981,3,10),(14950,3,11),(14876,3,12),(80482,3,14),(0x172e68,3,24),(0x189e5,3,38),(0x3ec201,3,45),(0x4a7d46,3,46),(0x4b615d,3,51),(0x31719a,3,53),(0x210523,3,56),(0x3194e3,3,57),(0x3c7bb9,3,58),(7286,4,4),(15170,4,5),(15396,4,6),(15539,4,7),(15173,4,8),(14409,4,9),(14432,4,10),(14321,4,11),(15773,4,12),(7516,5,5),(15194,5,6),(14776,5,7),(15037,5,8),(14854,5,9),(15095,5,10),(14761,5,11),(14501,5,12),(7840,6,6),(14813,6,7),(15201,6,8),(14359,6,9),(14932,6,10),(14307,6,11),(14619,6,12),(7122,7,7),(14753,7,8),(15086,7,9),(15381,7,10),(15170,7,11),(14128,7,12),(0x19b1aa,7,53),(7521,8,8),(14853,8,9),(15090,8,10),(14758,8,11),(14500,8,12),(7863,9,9),(15049,9,10),(15518,9,11),(14682,9,12),(7305,10,10),(14867,10,11),(15259,10,12),(7629,11,11),(15196,11,12),(0xbe5f7,11,46),(7406,12,12),(0x8be47,13,35),(0xe1360,14,35),(0x60e82,15,35),(0x1058aa,16,35),(0x5581a,18,35),(0xf587b,19,35),(0x25f02,20,35),(0x129140,24,34),(0x69a54,24,36),(19316,24,40),(87763,24,43),(0x4b410,24,47),(0x4e340,24,48),(0x1d2c29,24,52),(0x33bb5,24,53),(3735,25,39),(19652,25,40),(0x60cee,25,46),(81075,25,56),(0x33fab,29,35),(80315,33,35),(19686,34,38),(0x99b96,34,45),(0x29baa5,34,53),(0x4f28b,34,56),(0x1ebc5c,34,59),(0x1b255a,35,47),(0x1244db,35,58),(13194,36,38),(0x1db126,36,46),(0x198660,36,51),(77483,36,55),(0x2ef942,36,58),(3578,38,43),(19369,38,48),(1335,39,55),(1960,40,40),(368,40,56),(0x40aad,43,43),(0x43134,43,46),(37641,43,51),(0x45948,43,55),(0xf1f8d,43,56),(0x20423e,43,58),(0x1338ee,44,48),(4472,44,52),(0x11ac6e,45,48),(0x2a79e3,45,52),(0x6a839,46,49),(0xb1475,46,52),(0xf5f23,46,59),(0x6d5c8,47,58),(0x4a911,48,58),(0x2ad292,51,52),(0x13682d,52,53),(0xa6c87,52,56),(82684,52,57),(0x4bdc5,52,59),(0x7faa4,53,55),(0x7351a,54,56),(65530,54,58),(0x10a712,56,56),(0x54685,56,58),(0xc1eb5,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(901,![26,-12,29,0,10,-19,-19,-9,-19,-18,-10,11,40]),(70,![9,-40,4,0,-11,3,-1,6,3,13,8,-21,-1]),(29466,![1,-1,1,0,2,1,1,2,1,-2,-4,-1,-2]),(164,![40,-6,-23,-3,31,-7,1,-30,-7,-4,19,4,-29]),(0x2b006,![2,-4,3,0,0,-1,-2,0,-1,0,0,-2,2]),(93757,![0,2,1,0,1,0,-2,-4,0,-1,1,-1,-1]),(1093,![0,24,23,1,-34,-9,-38,11,-9,40,1,31,3])]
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
theorem conclusion : AffineWireTree.Solves t12512 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12512

namespace W113Vega13.C00.N12516
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12516
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12516.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x19f6d842f817c8dcf248dd6,0x120100101100,[.raw 2 0x37df75f 25 0x13d022204053a053805370533052b021a02180216040d0f13]⟩,⟨2,0x3a1a983b625d31274a44fe,0x1000100120100,[.raw 2 0x1fdf7df 10 0x1390201330207020306]⟩,⟨2,0x28106a6d2457838b0c6cb14,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13902012d0209020306]⟩,⟨2,0x883968ee63698cf9f74a812,0x120101001100,[.raw 2 0x37ddf5f 23 0x13d02053a053305301422021902180216040d0a0a0f13]⟩,⟨2,0x78e55296b0ef4dcfba3e0b6,0x110100201100,[.raw 2 0x35dff5f 24 0x13d022204012a01290128012701261421141a461901af11]⟩,⟨2,0x1bda9610b5555681f4aa23e,0x110102001100,[.raw 2 0x35dff5f 22 0x13d02012a01290128012701261421141a461901af11]⟩,⟨2,0x29134e01bb87776eb7c41a,0x110110201100,[.raw 2 0x35d7f5f 16 0x13d0222020706013a01330131020308]⟩,⟨2,0x4f21b774d80ab8a13196702,0x110101010002,[.raw 2 0x35dddff 8 0x138020131020304]⟩,⟨2,0x2ed118254818557ff16f50e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xfd2afce6b5ca48074d7282,0x1000200110100,[.raw 2 0x1fff5df 16 0x13902013d0136012b0222020702030c]⟩,⟨2,0x31e160b930539ed86ee1d2,0x1000200111100,[.raw 2 0x1fff55f 14 0x13202013d0136012b022202070a]⟩,⟨2,0xd5128609fbbe83ed68cd08,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x13a01330131020308013d0222020706]⟩,⟨2,0x141b29e11f3470080cde1e,0x1001201010011,[.raw 2 0x1f7ddf5 14 0x1360132012b06013d0222020706]⟩,⟨2,0x17c6e29c2dadd1456f3f02,0x110211000110,[.raw 2 0x35f5fd7 10 0x1370134012d06012f02]⟩,⟨2,0x5005e70040fe2fffb9c78c,0x110101210000,[.raw 2 0x35dddff 14 0x138013701340223080131020304]⟩,⟨2,0x57ca68e165a13ebc047838,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x2753608ebec7152f44521c,0x1001102111000,[.raw 2 0x1f5f57f 23 0xf3d053a05340533052f06190218021414030f13012d02]⟩,⟨2,0x275a3907271bf92b398a54,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af11013d022204]⟩,⟨2,0x566b71ab506b760817a49e,0x121001010011,[.raw 2 0x377ddf5 14 0x13302013d0132012b022202070a]⟩,⟨2,0x13fda6aa332e6463f44e7fc,0x1001211010011,[.raw 2 0x1f75df5 23 0x53a0a360a2b0a24021f021a0418020d0f11013d022204]⟩,⟨2,0x168eaa4d9d02d8e5bf3e214,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013802]⟩,⟨2,0x31c68197737210df10db96,0x110012000111,[.raw 2 0x35f7fd5 23 0x12d020f3d053a05340533052f06190218021414030f13]⟩,⟨2,0x127f195076755e245fef984,0x110200101100,[.raw 2 0x35ff75f 23 0x13d022204053a0a360a2b0a24021f021a0418020d0f11]⟩,⟨2,0x952ef31816f8ec07dc3386,0x110011000211,[.raw 2 0x35f5ff5 23 0x12d020a3d053a0536053405330532021a041804160f13]⟩,⟨2,0x71ac8987ec80499bd5ad0,0x1001011010211,[.raw 2 0x1f75df5 25 0xa3d05390536052d052b041a02190218020d0a13013d022204]⟩,⟨2,0xe9f7c3289e7f6b2357f376,0x10011200111,[.raw 2 0x3df5fd5 29 0x53d053a0539053805370f30052d3223041b0419021519170134020304]⟩,⟨2,0x2853b5e88eecb21d34db012,0x20110001111,[.raw 2 0x3fd7f55 31 0x13002233d0f3b1e3a143964346433322e462b0426028e230c16060e01c819]⟩,⟨2,0xa5323eb610b382e45daa8c,0x101102010011,[.raw 2 0x375fdf5 14 0x13602013d0132012b022302070a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12516.length) := [(0x1fa97425b685ff4ee75b53e,3,38),(0x9175a4c546f8b0cbf65bf8,3,40),(0xee97f2dd42cb0c462ba1d0,13,13),(0x4f82e3e8a64637be6c10610,13,14),(0x5a5f7dd35be53fcf4f30d6,13,40),(0x24fe32a0eceabc48bfdf308,14,16),(0x2ae8562c4490d8ddfac2120,14,22),(0x11b395580f64f6e4236ccbc,14,26),(0x2254d41c4d0fbb2a3f4e064,15,16),(0x1d9da5d762dcfc4c64fddac,15,18),(0x27356cf1278ccb9ed9ca50,15,31),(0x57d78f3c5b4e904251c1228,16,26),(0x4ada8095bb13df335c0b8,18,24),(0x929c145d9f5bc241017793e,18,51),(0x481780333bbf1f27f5e908,19,29),(0x4830bb5eebe72c371a7d86e,19,52),(0x269c1aad7d9df2680e2c4a2,19,57),(0x5ead724f0d0ee7f9ff6c0,22,22),(0xbe48abb31041ffd2829af8,22,26),(0x7828bbf65c7d9b865282d10,24,25),(0x16f167a3308a0a17883cd1c,24,28),(0x142a2368901dd4e85167f30,24,30),(0x40a8105627dc947bf5394e,24,39),(0x20688c7617651c3485d680,24,40),(0xd556fc8889ade2151a324b0,25,25),(0x21bb865b3ac024af50b2600,25,27),(0x56fb13209f5128c0eb510a4,25,29),(0x40c845e0f3b2737b68d74c,25,39),(0x4f835ef896b6a4c23e2d7c,25,40),(0x7ee5214ef45aa17232ae8da,25,58),(0x2cf0688662fed40d121442c,26,26),(0x6fcce85b56454ab23fc514a,26,52),(0x6b44d76eab6a1e2af2e52d0,28,48),(0xf7d3e13d853fc6a83c8a74,29,31),(0xa6b9cb81a46cf4b6062d12,29,54),(0x382232a2511473d77ec8650,31,51),(0x3a2796d0d99e1cfa36b84c8,32,61),(0x54bb2781237b96535c3fc62,33,48),(0x8f44090cd8589a5b36d04da,33,52),(0xf4593b39ff3442c7b040ae,34,42),(0x2b5fbd6f43422984118d10c,35,39),(0x2f88ed46ff7ac32926ec3b4,35,40),(0x1bf444673a96526aa459f5e,35,42),(0x38ae86b1719499bc63fa1b6,38,48),(0x4b6e3a10e45e94c5a201001,38,52),(0x8105c13427c81d7adeaae,38,58),(0x18ba7a2e3834e9daff636f8,38,61),(0x291f0d0290e95eedbcd699,39,43),(0x38e5ef39b60a9c3e82987a,39,45),(0x777e452e9151ef1c4b1d8a,39,48),(0x842347d23c83570fc598f0,39,49),(0x140078603aab41455169ca3,39,51),(0xb04067ff008156de31425,39,55),(0x4297792702efe20f449ca2,39,57),(0x1a539d58f5f92e1845e29f3,39,61),(0x8efcace5a31688361bc,40,40),(0x201a68b11d43bee0c4e8d73,41,48),(0xa749d987ea384666038c35,41,52),(0x145fe0ace015ad62dccb6ef,41,54),(0xf13a09cb7d56b4200fc234,41,58),(0x3fbd57431e3a298a0e11b41,41,61),(0x93c61cecd9e38f57ccbb06,42,51),(0xb2c272a9e509396b5c4098,42,55),(0x3fa664759f47f890a0fbcb3,58,58)]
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
theorem conclusion : AffineWireTree.Solves t12516 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12516

namespace W113Vega13.C00.N12517
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12517
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12517.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,85277,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,66995,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13902012d0209020306]⟩,⟨2,86065,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,54442,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x33db9,0x110101001120,[.raw 2 0x35ddf5f 6 0x13c02013d02]⟩,⟨2,34110,0x110101010002,[.raw 2 0x35dddff 8 0x138020131020304]⟩,⟨2,70323,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,34374,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13a0209020306012d02]⟩,⟨2,92764,0x1001010110021,[.raw 2 0x1f775fd 6 0x13d02013c02]⟩,⟨2,51816,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,44327,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,76960,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,5723,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12f0201370134012d06]⟩,⟨2,84413,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12517.length) := [(1898,0,0),(5594,0,1),(5763,0,2),(5574,0,3),(3653,0,4),(5299,0,5),(5370,0,6),(5509,0,7),(5352,0,8),(5438,0,9),(5584,0,10),(5661,0,11),(5882,0,12),(0x7cac1,0,35),(2490,1,1),(4969,1,2),(4969,1,3),(5601,1,4),(5029,1,5),(4984,1,6),(4969,1,7),(4964,1,8),(5034,1,9),(4966,1,10),(4983,1,11),(5008,1,12),(2517,2,2),(4910,2,3),(5696,2,4),(4820,2,5),(4807,2,6),(4952,2,7),(4775,2,8),(5005,2,9),(5023,2,10),(5122,2,11),(5341,2,12),(2482,3,3),(5614,3,4),(4987,3,5),(5008,3,6),(5005,3,7),(5009,3,8),(5048,3,9),(5004,3,10),(5008,3,11),(5008,3,12),(0x854f5,3,15),(0x3b6a5,3,22),(0xd44c0,3,24),(0x24d63,3,28),(0x8afeb,3,32),(0x1f6d3d,3,46),(0x23c220,3,50),(0x1a4ffa,3,51),(0x1661d0,3,53),(0xd98e4,3,56),(1763,4,4),(5420,4,5),(5529,4,6),(5580,4,7),(5509,4,8),(5465,4,9),(5619,4,10),(5648,4,11),(5619,4,12),(0x89846,4,34),(0x40224,4,52),(2618,5,5),(5293,5,6),(5051,5,7),(5279,5,8),(5072,5,9),(4990,5,10),(4874,5,11),(4506,5,12),(2614,6,6),(5043,6,7),(5238,6,8),(5096,6,9),(4932,6,10),(4821,6,11),(4536,6,12),(2499,7,7),(5042,7,8),(5019,7,9),(4963,7,10),(4964,7,11),(4929,7,12),(43504,7,40),(0x102c69,7,43),(2623,8,8),(5111,8,9),(4941,8,10),(4831,8,11),(4589,8,12),(2506,9,9),(5000,9,10),(4951,9,11),(4826,9,12),(2498,10,10),(5019,10,11),(5122,10,12),(2543,11,11),(5317,11,12),(2914,11,40),(2956,12,12),(0x78f8fa,12,35),(79079,13,43),(0x27302,13,52),(0x2520d,21,35),(93595,23,35),(0x3d76b,23,52),(0xdb314,24,34),(69978,24,43),(0x4231a,24,47),(0x2b05e,24,48),(0x6af08,24,49),(3938,24,50),(0x55381,24,52),(0xa28c1,24,58),(0x2cc71,25,46),(0x3a696,25,51),(0xcb77d,26,35),(11984,27,48),(88178,28,34),(0x1fdd3,28,48),(4588,31,39),(0x66691,31,48),(0x2bb73,31,52),(66490,31,56),(63673,31,60),(0x3471b,32,48),(0xafa23,32,52),(0x27034,33,52),(28865,34,38),(0x19de78,34,51),(34531,35,40),(78070,35,41),(34131,35,42),(0x2bb45,35,49),(773,39,39),(11958,39,53),(1624,40,46),(23166,40,55),(18164,40,56),(0x445b6,43,45),(0x16d4c1,43,51),(28535,45,45),(0x421dc,45,48),(0x90d58,45,52),(67000,46,54),(0x75e59,48,51),(0x1b206,48,53),(0x478c8,48,54),(0x90864,48,59),(0x16e527,51,52),(0xe4db2,51,58),(0x37dc3,52,54),(23250,52,56),(0x3ffa3,53,60),(0x3974c,54,56),(0x1a299,55,58),(0x23fe3,56,56),(0xc429f,56,58),(0x5408b,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1796,![16,0,15,0,6,-21,-21,-4,-21,-7,4,13,40]),(12394,![1,3,-1,0,4,-1,-1,2,-1,0,-3,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t12517 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12517

namespace W113Vega13.C00.N12518
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12518
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12518.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x22598770e8f3406a8,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13902012d0209020306]⟩,⟨2,0x2aeec7918a017907fc,0x110101010002,[.raw 2 0x35dddff 8 0x138020131020304]⟩,⟨2,0x254e1bce0006c2afd2,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13c020137020b04]⟩,⟨2,0x14ab7236d57ac191ba,0x1001020111001,[.raw 2 0x1f7f57d 12 0x13c02030401370134012d06]⟩,⟨2,0xa0832ebe07bb94bc8,0x1001010110002,[.raw 2 0x1f775ff 8 0x13c020135020104]⟩,⟨2,0x2ec8a8c188021ca450,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1449e4f976a615a9a6,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104013c02]⟩,⟨2,0xe8c694416d3c7fe0e,0x110121001110,[.raw 2 0x35ddf57 8 0x137020b04013c02]⟩,⟨2,0xf8a7db8db4f5a904,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x139020904012d020304]⟩,⟨2,0x101c1d61db8ac0fe4a,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020904012d020304]⟩,⟨2,0xd4957424faa07d0e,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12518.length) := [(0x6d2cf54458642a5f04,1,50),(0x2fb0e11d58dbff9a5c,3,13),(0xada0785f5d8ea9fdb4,3,14),(0xee4eae5cf3055cf80,3,22),(0x195614a3f358af75d8c,3,33),(0x1f5f912a660c0efdf0,3,38),(0x515b8b5fa8449e2ea,3,40),(0xadc00aafed681533c,3,42),(0x534ba0c70f57651ebe,7,58),(0xa6e13d17cdae639530,13,35),(0x26a698677f6123e9b8,13,43),(0x92fef28d6f59418a4,13,58),(0x19447a72b322562a78,14,14),(0xbaf934b5c5f15acb6,14,49),(0x6447ff1a784055644,15,58),(0x9d02bf0295eb5aa,16,39),(0x198eb201569459bff0,16,51),(0x1cde5a40b5b8322464,16,53),(0x525781a09b3eadcfa,16,54),(0x2206348b4b34ef71f0,17,35),(0x5d7677c103e4ffe444,17,52),(0x164849a550361d37aa,18,51),(0x3200924a0acb67658a,19,51),(0x8a453c858032f1888c,20,35),(0x1049bfa8d0836338bc,21,52),(0x2f1371edadea39eda8,23,52),(0x8d36b57e9ad7ae4bdc,24,34),(0xf4e03336faa1e204,24,39),(0x279e9f10aeccfdb402,24,43),(0xbc8971cd78d18f26c,24,48),(0x1f01fcd53e85d2d000,24,58),(0x8e978dd3bc958c2894,25,35),(0x6c9a01890a20d02c6,25,52),(0x11cc5d7412ef3380fe,28,52),(0x283c3d8cd5ba69c1ac,28,55),(0x1d9e143d125abb97c4,29,35),(0x301b9b5e8c286ffb5e,29,60),(0xca4d01e02dd2965b0,30,58),(0x4b813ca3759da4d6b0,32,52),(0x70f8edae68e704b432,33,52),(0xe1c85111ba7fd4038,34,39),(0x2ebf596a32dbc4f1c,34,51),(0x6a1458e5bca7e797a0,34,55),(0x268548fa2540c19b72e,34,59),(0xbced29cb15bb97224,35,39),(0x5be5dbe3b9deefae7c,35,43),(0x4db5e737eb94b62360,35,58),(0x251b0604b372532bb,38,52),(0x917ded384d72d56f,39,39),(0xae85d3a69c7f60ffc,39,45),(0x833319f5d5aa13365,39,48),(0x80d4d04414bdcc2b8,39,55),(0x1b9b28ed7f6a6a5cf,39,57),(0xa3228512780914d9b,39,59),(0x620af24bffb7d48ce,41,52),(0x566a3b679205b53bb9,43,51),(0xec8f9470f13414696c,43,59),(0x2aef19cb996133fdb1,45,53),(0x4c703941a9c591ac2a,45,54),(0x4a3a5546153edf632b,46,47),(0x4d6bcdac0bfb4090c7,46,49),(0x5f6dcd50cd0abce8c4,46,58),(0x342a463c2212d8071f,48,53),(0x3a559a468bc263fbc8,48,55),(0x84fc5cf9f0124cc739,48,59),(0x5401f1a4e8d202c5c7,49,50),(0xaa5cb23f1c0cf2e5dd,49,51),(0x5a29afb171faf20a0c,49,57),(0xf1bf519293327e37d,49,59),(0x3edf9005ba2bf73840,51,58),(0x6a69144ec34ee587fe,52,58),(0x12a9adf58edc23db8e7,53,55),(0x183e5e2bd6c37ddd7fa,53,59),(0xfb4566830c366ba89c,54,55),(0x1275e1ff837097563b6,54,59),(0x141f6a0b62f08379246,55,58),(0x5d2dd04f3edc318baa,55,60),(0x1c88ec1d3b0bd8801b,58,58),(0x9227f342c357a43854,58,59),(0x41074e76a1f3d492c3,58,60),(0x5a4e2df11a56b91c1,60,60)]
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
theorem conclusion : AffineWireTree.Solves t12518 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12518

namespace W113Vega13.C00.N12519
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12519
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12519.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xb843c29d49fc1f6ce6ecee,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x358c81fc29d611947496a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x3a8bc811794dbd56b6d8be,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x79da25c92cb2b361d25be,0x1000200110100,[.raw 2 0x1fff5df 14 0x13902013b01380137020b02090a]⟩,⟨2,0x42a79f7c4fb11f0379c4c,0x1000210110100,[.raw 2 0x1ff75df 16 0x139020704013b01370135013401330a]⟩,⟨2,0xd72502ee38516cb424eb2,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x1f5c4e51baddae12728c50,0x110101010002,[.raw 2 0x35dddff 8 0x138020131020304]⟩,⟨2,0xad8bb8418acf1ec1996d4,0x110101011002,[.raw 2 0x35ddd7f 8 0x138020304013102]⟩,⟨2,0x3cbdc273d3ebaa8cc1d05a,0x110201010001,[.raw 2 0x35fddfd 21 0x13802233b233923362d300527121a121804137d11]⟩,⟨2,0x4880ddc182885242f37c,0x110201011001,[.raw 2 0x35fdd7d 12 0x13802030401370134013106]⟩,⟨2,0x246e541115ca78b5276932,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013802]⟩,⟨2,0x13ebb8b25867f808d6a1ca,0x1001010100112,[.raw 2 0x1f777d7 8 0x131020138020304]⟩,⟨2,0x3032cc558c374a5096b9c2,0x1001010210011,[.raw 2 0x1f77df5 18 0x13b01390133020708013701350134022308]⟩,⟨2,0x1a387e6aeacfb954404c38,0x1001200110001,[.raw 2 0x1f7f5fd 14 0x13b013901380209080137020b04]⟩,⟨2,0x163a100c68df2c6ecd7e8c,0x210011000111,[.raw 2 0x3df5fd5 8 0x12d020134020304]⟩,⟨2,0xcd5ce5e9f730a9f01fd44,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x5b14df301242f0aae1ce8,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13a020904012d020304]⟩,⟨2,0xc50e3dcfbf47a8e3b47ac,0x1001210100110,[.raw 2 0x1f777d7 12 0x13701340131060138020304]⟩,⟨2,0x64c2c6a2ec52fba74bfc8,0x110101001102,[.raw 2 0x35ddf5f 12 0x13502013b01390133020708]⟩,⟨2,0xd033fd553a58228c96e2c,0x1001000110021,[.raw 2 0x1f7f5fd 12 0x13b01390133060137020b04]⟩,⟨2,0x94ef7f054f2061aaaf7b0,0x1001000111021,[.raw 2 0x1f7f57d 14 0x13b013301320601370134012d06]⟩,⟨2,0x4128ab5f847ceb2c36780,0x10211001110,[.raw 2 0x3df5f57 19 0x137021e3b3c381e355a340531012a161a5a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12519.length) := [(0x7e26b452e533d0b315542,3,40),(0xd6ff83140c5cb6b3ceeff0,11,33),(0x439a81b19823f9f1382b84,13,45),(0x5304efe5b43db220746b9c,13,46),(0x61ac702a1e91f8500ac2,13,51),(0xb4fdda58705c2e8319574e,13,59),(0x5704f2713f2b451cd9b7d8,14,14),(0x29ed4015a4445cd926eaf90,14,35),(0x22d8b2ac4ff907e0a2a090,14,46),(0x4afb134663548a23db3e4,14,51),(0xbcc15a2d2804cc097618,17,17),(0x335d85e9dab8e29c8605c,17,46),(0xa3e9236259be63da9d0ae4,18,50),(0xa72964d8858a732115b564,18,51),(0x40c6d24b5cf924a060c8dc,19,57),(0x20020901f72cbb33a35d1a,20,44),(0x3b5e83dc1de8ac9033029c,21,59),(0x6da4382bd95fa903e405c4,22,45),(0x25ef580716d1a9b8e7cc6e,22,59),(0x3c1cd9be58de81cd266084,24,24),(0x27c3c71d56b6a526732f64,24,28),(0x2882635366593f65733708,24,30),(0x6c3694c93c886bbc5f754,24,39),(0x2fa0376b0e5ab6edae484,24,42),(0x2941e42bf791d0327a51c8,24,44),(0x8ad3966665e65434453b72,24,48),(0x4583704b949b927e35cd0,24,52),(0x6ac001121093c54aef050,24,53),(0x5174ca773b4186d875ccc0,24,57),(0xbbb0d071624d98f1d09f74,24,58),(0xf785a145c64314e4f734f8,25,51),(0xbf246e9d30a5d205ad7e4,26,45),(0x202eb3edf7d929eaabd47c,26,46),(0xaec9266bbbd28347c94d1c,26,52),(0x4817e8deb4fab078b8c4dc,26,58),(0x1d8613570ee896b7a0dbf9e,26,59),(0x402d07d91d3f351b09f254,27,55),(0xbfc9e3961144eaed61b66,28,55),(0x244731e98b878bfb06827e,28,58),(0x1904b2215565c4a38e9f4,29,29),(0x5b4703ba0d0ed7012003ce,29,54),(0x10f5088f6af429d9ac508,30,48),(0x2548de942d45c8dee14b50,31,32),(0x6dc9f01d9a5989bbc2668,32,39),(0x3043d022ec9bdaa9dc9de4,32,52),(0x3a174211a0e8b4d1fbdb96,33,45),(0x2fa5aa7365bfad7f9dd236,33,46),(0x8ac98ef4f997fbbf1dde70,33,59),(0x26785d8bc8c139de95da24,35,39),(0x35c4cb51d686ec8a840f94,35,40),(0x116a883565693c0c4b049c,35,42),(0x7923a248fd988db2fc36a,38,52),(0xa839401eabe071be6f9bc,38,53),(0x333aca797e7af6e19c34dd,38,59),(0xc49a9989a3befb2bb507,39,39),(0x49caa7a0301c73f64633,39,50),(0x1357c4c8591a8bd9e81c39,39,51),(0x810bc6329d1347f7c790a,39,55),(0x95efecc60377cf60d974a,39,57),(0x88728b411a9b8a19643e,40,48),(0x1dc8239e50feb2ae9958b,40,50),(0xfbd97b76235057504771a,40,51),(0x133e237e2d0ea7b84b580,40,55),(0x1af4019d58c1320d2e0abb,40,56),(0x127dffaec77869c73daa9,41,57),(0x200558be87f96e84ac2ff,42,57),(0x2c074d6b7bb6542da38217,44,57),(0x4b695e114fb5b605dd46ab,48,48)]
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
theorem conclusion : AffineWireTree.Solves t12519 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12519

namespace W113Vega13.C00.N12522
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12522
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12522.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,41388,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x2fea5,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,51951,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x44ed3,0x120101010001,[.raw 2 0x37dddfd 23 0x138020a3b0a3a0534053305320f2b1e23061804161413]⟩,⟨2,0x2abe6,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,5661,0x110101010002,[.raw 2 0x35dddff 8 0x138020131020304]⟩,⟨2,9639,0x110101011002,[.raw 2 0x35ddd7f 8 0x138020304013102]⟩,⟨2,24640,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,29309,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013802]⟩,⟨2,0x2cdc5,0x110210001110,[.raw 2 0x35f7f57 10 0x13b02012f012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12522.length) := [(5722,0,0),(12417,0,1),(12450,0,2),(12159,0,3),(11293,0,4),(11851,0,5),(11402,0,6),(12057,0,7),(11839,0,8),(11903,0,9),(11835,0,10),(11873,0,11),(11678,0,12),(5433,1,1),(10979,1,2),(11176,1,3),(12494,1,4),(11882,1,5),(12511,1,6),(11168,1,7),(11870,1,8),(11982,1,9),(11760,1,10),(11822,1,11),(12317,1,12),(0xdf74c,1,53),(5446,2,2),(11425,2,3),(12789,2,4),(11764,2,5),(12428,2,6),(11605,2,7),(11792,2,8),(11519,2,9),(11851,2,10),(11771,2,11),(12034,2,12),(5629,3,3),(11924,3,4),(11910,3,5),(12321,3,6),(11106,3,7),(11984,3,8),(12372,3,9),(11738,3,10),(11878,3,11),(12295,3,12),(0x1ff88a,3,59),(5284,4,4),(12014,4,5),(11395,4,6),(11466,4,7),(11998,4,8),(12724,4,9),(11692,4,10),(11950,4,11),(12011,4,12),(5886,5,5),(11820,5,6),(12076,5,7),(11772,5,8),(11564,5,9),(11891,5,10),(11802,5,11),(11661,5,12),(5667,6,6),(12313,6,7),(11798,6,8),(11703,6,9),(11871,6,10),(11821,6,11),(11476,6,12),(5363,7,7),(12080,7,8),(12868,7,9),(11644,7,10),(11926,7,11),(12521,7,12),(5890,8,8),(11574,8,9),(11887,8,10),(11796,8,11),(11645,8,12),(5305,9,9),(12052,9,10),(11688,9,11),(11197,9,12),(5901,10,10),(11848,10,11),(11943,10,12),(5917,11,11),(11815,11,12),(5713,12,12),(0x644223,12,35),(38567,15,35),(0x30d1a,17,35),(0x142229,18,35),(0x98833,20,35),(0x2a95a,21,35),(0x1f0db,22,35),(51532,23,59),(0xc4332,24,36),(76592,24,43),(0x6285a,24,47),(0x9588f,24,52),(0x969ab,24,58),(0x59d8c,25,56),(13745,25,58),(59870,25,59),(0xd2060,31,35),(0x44ce6,32,52),(0xa5ed3,33,35),(42890,35,39),(61196,35,42),(0x1bc35,35,43),(0xe7f09,35,53),(0x4f0bec,36,51),(0x219dbe,36,59),(17145,38,47),(12143,38,57),(43297,39,43),(81011,39,59),(0x8ddce,43,45),(0x9f9c0,43,46),(0xdf412,43,53),(0x668fa,43,55),(0x4acc2,43,57),(0xfb58a,43,58),(26859,43,59),(0xc5fd8,44,48),(0x159c75,44,50),(0xa026a,44,56),(0x16001f,44,58),(0x3afea,45,48),(0x9a8b1,45,57),(0x1cead3,45,58),(19261,46,46),(0x92dfc,46,47),(0x182ae4,46,50),(53656,46,52),(0xb6b87,46,53),(0xa461c,46,54),(0x24b26,46,56),(0x1bc44,46,58),(0x4669e,47,53),(0x56773,47,55),(0xb72e4,47,59),(35761,48,55),(0xc4cc6,48,59),(0xc11db,50,55),(0xbd821,50,56),(0x1db6bb,50,57),(0x6c892,50,59),(0x203507,51,52),(0x30b55,51,53),(0x25d323,51,57),(60234,52,53),(0x1e561f,52,58),(0x86415,53,53),(0x1955e,53,54),(0x28734,53,56),(0xdabab,53,57),(0x24175,53,58),(0x31628,54,56),(0x791a0,55,57),(0xaa9ac,55,59),(0x2e8e3,56,58),(0x510f5,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(992,![25,26,15,-3,13,-21,-15,-18,-21,-17,-6,27,40]),(1500,![12,-10,-24,7,40,-8,6,24,-8,-38,6,-5,-13]),(39265,![2,-4,0,0,-3,0,-3,4,0,0,2,0,3]),(66,![22,-40,-30,-30,16,5,28,-35,5,19,-5,0,24])]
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
theorem conclusion : AffineWireTree.Solves t12522 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12522

namespace W113Vega13.C00.N12523
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12523
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12523.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x29129,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,53220,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,48057,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,4614,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013b01370134020308]⟩,⟨2,84022,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x1a872,0x110201001110,[.raw 2 0x35fdf57 12 0x13a02013b01340130020708]⟩,⟨2,0x2770b,0x110102001110,[.raw 2 0x35dff57 8 0x13a02013b020704]⟩,⟨2,0x21c26,0x110101010002,[.raw 2 0x35dddff 8 0x138020131020304]⟩,⟨2,12719,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1eecb,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13b01370134020308012d02]⟩,⟨2,13300,0x110201010001,[.raw 2 0x35fddfd 12 0x13802013701340131020308]⟩,⟨2,65331,0x1001012110001,[.raw 2 0x1f775fd 8 0x13b020704013a02]⟩,⟨2,15354,0x1101001210001,[.raw 2 0x177ddfd 10 0x13b020b040137022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12523.length) := [(13510,0,0),(28011,0,1),(28765,0,2),(29203,0,3),(27664,0,4),(28223,0,5),(28245,0,6),(28827,0,7),(28185,0,8),(28273,0,9),(27188,0,10),(28690,0,11),(28351,0,12),(13646,1,1),(28150,1,2),(28142,1,3),(27609,1,4),(28071,1,5),(28032,1,6),(28568,1,7),(28051,1,8),(28318,1,9),(28417,1,10),(27927,1,11),(28834,1,12),(13494,2,2),(27288,2,3),(28625,2,4),(28077,2,5),(28100,2,6),(28564,2,7),(28085,2,8),(27572,2,9),(28605,2,10),(27497,2,11),(28422,2,12),(0xbb884,2,52),(13586,3,3),(28757,3,4),(28053,3,5),(28086,3,6),(27078,3,7),(28067,3,8),(27782,3,9),(29121,3,10),(27611,3,11),(27710,3,12),(13772,4,4),(28129,4,5),(28099,4,6),(28195,4,7),(28149,4,8),(28377,4,9),(28088,4,10),(28360,4,11),(28377,4,12),(0x3b450,4,57),(14053,5,5),(28076,5,6),(27921,5,7),(28116,5,8),(28108,5,9),(28282,5,10),(28054,5,11),(28053,5,12),(14055,6,6),(27916,6,7),(28070,6,8),(28104,6,9),(28207,6,10),(28097,6,11),(28028,6,12),(13358,7,7),(27891,7,8),(28690,7,9),(28487,7,10),(27943,7,11),(27376,7,12),(14067,8,8),(28090,8,9),(28276,8,10),(28058,8,11),(28013,8,12),(13907,9,9),(28029,9,10),(27881,9,11),(28332,9,12),(13560,10,10),(28638,10,11),(27881,10,12),(0x72677,10,57),(13884,11,11),(28169,11,12),(13698,12,12),(0xd1620,13,35),(0x5eddf,13,57),(76264,13,59),(97576,14,35),(0x4fa45,15,52),(0x1fbc3,15,53),(0x44f25,16,35),(0x8a1d0,18,35),(0xc18f6,19,35),(0x92ce0,20,35),(0x5bd3e,23,35),(0x55dfe,23,52),(0x20a6b0,24,36),(0x37381,24,47),(0x81fe1,24,48),(0x5ce9b,24,52),(0x19657,24,53),(0x8e991,24,57),(4452,24,58),(0x6c810,24,59),(79311,25,43),(0x6390e,25,56),(0x3fab4,26,57),(0x2548d,32,52),(0x73862,33,52),(350,34,38),(0x99688,34,46),(47210,35,42),(0x1f66b1,35,48),(0x9cf81,35,57),(0x223977,36,51),(0x139098,36,55),(0x41cdd1,36,56),(1454,38,48),(603,39,46),(4182,39,56),(0x2bd57,43,43),(0x4fa21,43,51),(35268,43,57),(90514,44,48),(0xc478f,45,48),(0x55f41,45,52),(0x417f6,45,58),(0x58f90,46,48),(0x5c99a,46,52),(0x73cd9,46,53),(0x837ed,46,57),(0xc9484,46,59),(0x15e42c,48,53),(0x6d9a1,48,57),(0x6f5b0,48,58),(0xd5979,49,51),(0x5c41b,49,56),(0x1894d0,50,50),(0x2c22a,50,52),(0x18e6e2,50,57),(0x38d7f,51,57),(0x183b4a,51,58),(0x29957,51,59),(78478,52,53),(0x7d673,52,55),(0x3ac5e,52,56),(0x69892,52,59),(0x58205,53,53),(0xb60ba,54,56),(0x20735,55,55),(0x16d2c0,56,57),(0x453f1,56,59),(0xa0392,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a803,![1,2,1,1,1,-2,-2,-1,-2,-2,0,2,4]),(7237,![1,-4,2,0,-3,0,0,-1,0,2,3,0,2]),(35,![5,-40,20,0,-32,-5,-5,-14,-5,23,30,-3,18]),(658,![2,-20,-32,1,2,2,2,40,2,-19,11,-13,31]),(413,![37,5,-24,-40,18,-4,-3,-27,-4,-5,29,-19,-9]),(1382,![2,20,15,-40,-12,-10,-10,29,-10,27,-19,-12,14])]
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
theorem conclusion : AffineWireTree.Solves t12523 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12523

namespace W113Vega13.C00.N12526
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12526.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,80083,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x35c17,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13a020137020b04]⟩,⟨2,1256,0x1001010110002,[.raw 2 0x1f775ff 8 0x13a020135020104]⟩,⟨2,20413,0x110201000111,[.raw 2 0x35fdfd5 16 0x13c0135013106013a01370134020308]⟩,⟨2,16150,0x1001020111001,[.raw 2 0x1f7f57d 12 0x13a02030401370134012d06]⟩,⟨2,21623,0x1000200111100,[.raw 2 0x1fff55f 23 0x13202193c4b3a3239323832363230012a04270a1b7d13]⟩,⟨2,0x2bab9,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,17452,0x110101000112,[.raw 2 0x35ddfd7 12 0x13c0135013106013a020304]⟩,⟨2,41723,0x2111011000011,[.raw 2 0x3575ff5 17 0x13901340131012e012d012b020d013202]⟩,⟨2,99882,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,78904,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104013a02]⟩,⟨2,0x20aef,0x120101010001,[.raw 2 0x37dddfd 8 0x13802013b020904]⟩,⟨2,55753,0x110101010002,[.raw 2 0x35dddff 8 0x138020131020304]⟩,⟨2,30918,0x110101011002,[.raw 2 0x35ddd7f 8 0x138020304013102]⟩,⟨2,2916,0x211011001011,[.raw 2 0x3d75f75 10 0x1390201340132012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12526.length) := [(4583,0,0),(10067,0,1),(10310,0,2),(9616,0,3),(9063,0,4),(9546,0,5),(9071,0,6),(9355,0,7),(9676,0,8),(9784,0,9),(10311,0,10),(10108,0,11),(9810,0,12),(0x19ea94,0,57),(4930,1,1),(9751,1,2),(9577,1,3),(10050,1,4),(9218,1,5),(9408,1,6),(9128,1,7),(9240,1,8),(9733,1,9),(9820,1,10),(9647,1,11),(10089,1,12),(4755,2,2),(9676,2,3),(10439,2,4),(9119,2,5),(9545,2,6),(9129,2,7),(9137,2,8),(9676,2,9),(9587,2,10),(9490,2,11),(10138,2,12),(4828,3,3),(9619,3,4),(9655,3,5),(9601,3,6),(9629,3,7),(9657,3,8),(9646,3,9),(9613,3,10),(9588,3,11),(9600,3,12),(0x20142c,3,34),(4447,4,4),(9700,4,5),(8996,4,6),(9394,4,7),(9662,4,8),(9825,4,9),(10338,4,10),(10129,4,11),(9835,4,12),(4979,5,5),(10148,5,6),(10169,5,7),(9932,5,8),(9458,5,9),(9105,5,10),(9339,5,11),(9168,5,12),(4928,6,6),(10172,6,7),(10144,6,8),(9569,6,9),(9524,6,10),(9665,6,11),(9053,6,12),(5156,7,7),(10169,7,8),(9479,7,9),(9154,7,10),(9307,7,11),(8893,7,12),(4935,8,8),(9474,8,9),(9091,8,10),(9325,8,11),(9200,8,12),(4796,9,9),(9645,9,10),(9742,9,11),(9906,9,12),(4809,10,10),(9611,10,11),(10217,10,12),(4704,11,11),(9856,11,12),(0xd5a00,11,50),(0x189ca6,11,53),(5137,12,12),(0x154922,13,35),(0x2537d,13,52),(97632,16,57),(59899,16,60),(0x90533,17,35),(0x2c33d,17,59),(29590,18,60),(0x62bd9,19,35),(0xa0ad1,20,35),(4746,21,57),(0x1b982,23,57),(0x7f808,23,60),(0x49203,24,43),(0xf279d,24,47),(0x9f586,24,52),(0x1f2c0,24,54),(99450,25,35),(0x2a3b2,25,52),(24147,25,57),(67598,26,52),(14670,27,50),(1925,27,60),(24663,28,50),(0x67a17,29,50),(52720,30,57),(0x5a478,30,60),(0x2e075,31,50),(55529,31,60),(0x7608e,32,50),(0x410c3,32,52),(0x20085,32,57),(0x33852,33,50),(0x3bec4,34,60),(0x215dd,35,43),(0x1bcb8e,35,47),(0x79a0e,35,51),(0x74782,35,59),(840,36,46),(2064,39,39),(10490,39,48),(2669,39,51),(15172,39,53),(298,39,55),(2794,40,60),(5715,42,60),(0x174d2b,43,45),(0x90414,43,46),(0x14e237,43,51),(68577,44,48),(0x628f7,44,52),(90940,44,53),(0x27b84,45,47),(0x8ee02,45,50),(0x6cf84,45,52),(0xf95e0,45,53),(0x188e71,46,47),(50188,46,49),(0x2ddb8,46,54),(0x5e632,48,60),(0x3add9,50,57),(0x1b5b9f,51,52),(0x18b03f,51,54),(0x4ad22,52,55),(0xb18b2,52,60),(25953,53,53),(0xb6f3d,53,57),(0xf5aef,53,60),(0x8dd95,56,57),(0x5fcb8,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(954,![16,16,5,7,13,-20,-4,-2,-20,-19,-12,30,40]),(268,![17,24,23,0,16,-28,-27,-36,-28,7,22,15,40]),(821,![35,-11,-27,0,40,-13,19,-3,-13,-4,-22,-22,3])]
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
theorem conclusion : AffineWireTree.Solves t12526 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12526

namespace W113Vega13.C00.N12528
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12528.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x56cc7,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13a020137020b04]⟩,⟨2,37544,0x110101020001,[.raw 2 0x35ddffd 10 0x13802013d013b013606]⟩,⟨2,0x1eb64,0x2000100111100,[.raw 2 0x3fdf55f 17 0x13202013901340131012e012d012b020d]⟩,⟨2,36899,0x1000200111100,[.raw 2 0x1fff55f 21 0x132020f3a05390a380a360a30052d0127021d1411]⟩,⟨2,20982,0x1001010121110,[.raw 2 0x1f77757 10 0x13d013b013606013802]⟩,⟨2,63971,0x120101010001,[.raw 2 0x37dddfd 8 0x13802013b020904]⟩,⟨2,46690,0x1001010121100,[.raw 2 0x1f7775f 10 0x13d02013b0138013606]⟩,⟨2,0x1d355,0x110101001112,[.raw 2 0x35ddf57 10 0x13b0136013506013a02]⟩,⟨2,5444,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1c6ad,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,71113,0x1001010101112,[.raw 2 0x1f77757 10 0x13c013b013606013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12528.length) := [(12661,0,0),(26773,0,1),(27002,0,2),(26539,0,3),(25269,0,4),(26828,0,5),(26815,0,6),(26755,0,7),(26881,0,8),(26736,0,9),(26508,0,10),(26855,0,11),(26493,0,12),(13165,1,1),(26255,1,2),(26452,1,3),(26768,1,4),(26329,1,5),(26346,1,6),(26366,1,7),(26334,1,8),(26349,1,9),(26459,1,10),(26320,1,11),(26434,1,12),(0xebb7d,1,43),(12931,2,2),(26575,2,3),(27199,2,4),(26143,2,5),(26273,2,6),(26253,2,7),(26124,2,8),(26260,2,9),(26690,2,10),(26165,2,11),(26617,2,12),(13157,3,3),(26420,3,4),(26466,3,5),(26396,3,6),(26428,3,7),(26463,3,8),(26457,3,9),(26315,3,10),(0x2f3e48,3,11),(26310,3,12),(0x245f99,3,45),(0x277d3,3,48),(0x1514c8,3,50),(0xc8d5e,3,51),(0x2b3142,3,52),(0x25f51d,3,53),(0xdd2a2,3,54),(0x243306,3,55),(0x34e268,3,61),(12567,4,4),(26899,4,5),(26834,4,6),(26760,4,7),(26976,4,8),(26779,4,9),(26355,4,10),(26954,4,11),(26360,4,12),(13125,5,5),(26335,5,6),(26327,5,7),(26226,5,8),(26326,5,9),(26533,5,10),(26304,5,11),(26501,5,12),(13157,6,6),(26354,6,7),(26328,6,8),(26345,6,9),(26385,6,10),(26306,6,11),(26418,6,12),(13174,7,7),(26320,7,8),(26343,7,9),(26473,7,10),(26322,7,11),(26452,7,12),(13095,8,8),(26317,8,9),(26542,8,10),(26269,8,11),(26526,8,12),(13185,9,9),(26462,9,10),(26323,9,11),(26463,9,12),(13093,10,10),(26461,10,11),(26267,10,12),(13124,11,11),(26468,11,12),(0x2b09b2,11,50),(13131,12,12),(0x454ce,14,35),(9704,14,59),(0x30895,17,52),(0x1cb54,20,52),(0x295b8,22,52),(0xc8db7,24,52),(0x8666b,25,35),(0x7febc,25,52),(42624,26,52),(0x67394,32,52),(64167,34,39),(0xd07c1,34,46),(0xcf186,34,51),(0x649b5,35,43),(0x33634c,35,46),(0xee505,35,51),(0x20fe81,35,52),(0x1a348d,35,54),(0x25ac16,35,55),(0x21076a,35,59),(0x463359,35,61),(15305,36,39),(0x1404f3,36,46),(0x106a6f,36,51),(0x15c15a,36,61),(3729,39,39),(40638,39,44),(71760,39,45),(59709,39,48),(10086,39,53),(21160,39,55),(6288,39,60),(0x6f7b7,43,45),(0x1b1c67,43,46),(0x104f2b,43,51),(0xec7de,43,54),(0x9f324,43,55),(0x254c5c,43,61),(0x2dae1,44,57),(0xd6608,45,60),(0x8b85b,46,47),(43195,46,50),(0x8661c,46,52),(0x45af5,46,53),(83864,46,54),(0xb1df4,47,51),(0x9db92,47,55),(0x14c644,47,61),(0x99de4,48,50),(0x98285,50,50),(0xbaa80,50,52),(0x5bb84,50,53),(0x27909,50,54),(0x1fb448,50,55),(0x70d20,50,61),(0x1eb78f,51,52),(0x84a8b,51,53),(0x8b84a,51,59),(0x797a7,52,61),(0x2f2f5,53,55),(65614,54,55),(35181,54,59),(0x94c48,54,61),(0x172be1,59,60),(0x6709b,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(79470,![2,2,3,0,0,-2,-1,-2,-2,-1,-1,4,4]),(147,![23,-8,-37,12,40,-17,-6,-9,-21,-9,21,-15,18]),(936,![5,29,11,-40,15,19,-2,-15,-20,0,-8,-28,-5])]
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
theorem conclusion : AffineWireTree.Solves t12528 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12528

namespace W113Vega13.C00.N12529
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12529.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x8651582a82d673e3986,0x2111011000011,[.raw 2 0x3575ff5 23 0x53d053a0a390534052e052b02190210060e1913013202]⟩,⟨2,0x5aede45ee63d15ebfbc6,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x24d5531a6014eb1c608a2,0x2000100111100,[.raw 2 0x3fdf55f 23 0x13202053d053a0a390534052e052b02190210060e1913]⟩,⟨2,0x7fd5bb488041094fbd82,0x1001010210001,[.raw 2 0x1f77dfd 23 0x13a020f3d0536053205300127142302210620041a1913]⟩,⟨2,0xfdab9949624e4f5c2e18,0x1001010110002,[.raw 2 0x1f775ff 27 0x13a02193d143c053605350a330f3205300a2d01270c2114033217]⟩,⟨2,0x118bd0576ff57a98bfac,0x110101010002,[.raw 2 0x35dddff 10 0x13802013c013b013606]⟩,⟨2,0x14c0e029e2f10dab1e610,0x110201010001,[.raw 2 0x35fddfd 14 0x13802013c013b0137013601340a]⟩,⟨2,0x2327be362bea4c02ef6e,0x110101020110,[.raw 2 0x35ddfd7 16 0x137013401330132012d0a013a020304]⟩,⟨2,0x96442ae9fe09df4d72da,0x110201000011,[.raw 2 0x35fdff5 22 0x13d02012a01290128012701261421141a461801af11]⟩,⟨2,0x3e7f594e179c924a037a,0x121001010011,[.raw 2 0x377ddf5 14 0x13302013c013b0138013701340a]⟩,⟨2,0x28e2f603b3a03ab55af4,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x18ee0dec607013343fd4,0x112001010011,[.raw 2 0x35fddf5 10 0x13302013c0137013406]⟩,⟨2,0x5ccb663e570b926e6ff2,0x111011200011,[.raw 2 0x3575ff5 26 0x193d01963a7d39042a012702ac23321e321d0a1b029313013202]⟩,⟨2,0x5436a3ed7614bf4bddfc,0x210011000111,[.raw 2 0x3df5fd5 8 0x12d020134020304]⟩,⟨2,0x55628d1b02333713ae7a,0x110101001112,[.raw 2 0x35ddf57 27 0x193d143c053605350a330f3205300a2d01270c2114033217013a02]⟩,⟨2,0x837c692f2c493bfc1d6c,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13a020137020b04]⟩,⟨2,0x3fdb9c620035ff6ebdc,0x110101201100,[.raw 2 0x35ddf5f 16 0x13701350134022308013b013a013606]⟩,⟨2,0x387bbcb2d9e4b7f87534,0x10011020111,[.raw 2 0x3df5fd5 16 0x13a013701330132012d0a0134020304]⟩,⟨2,0x393b9d5c7331facccb4a,0x110101210000,[.raw 2 0x35dddff 16 0x13801370134022308013c013b013606]⟩,⟨2,0x60f80ba5cc66e25d4892,0x1001010100112,[.raw 2 0x1f777d7 8 0x131020138020304]⟩,⟨2,0xe2667ebc2a6063ec312,0x1001200110001,[.raw 2 0x1f7f5fd 25 0xf3d0a3c0a3a05340f32052b0a23061d041814130137020b04]⟩,⟨2,0x179900f556fe6e81a926,0x10011021111,[.raw 2 0x3df5f55 16 0x13a013701330132012d02030c013402]⟩,⟨2,0x4402fb16a94edf3b225c,0x110101200110,[.raw 2 0x35ddfd7 14 0x13d013b012c020908013a020304]⟩,⟨2,0x1c1602c2fb6dd75b8cd6,0x1001210100110,[.raw 2 0x1f777d7 12 0x13701340131060138020304]⟩,⟨2,0x321a06b1b99f2aeaea72,0x10211000111,[.raw 2 0x3df5fd5 12 0x13801370131060134020304]⟩,⟨2,0x166924359ac36ceacc24,0x10211001110,[.raw 2 0x3df5f57 25 0x13702373d503c693801a034012a0a1d2a1a0a120a1001b913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12529.length) := [(0x9601781f26dc1209b8ce,3,38),(0x5d7918274de1ca85d29c0,13,35),(0xa1fb67daf4396ac1cb0e,13,46),(0x1321cf9038a3b6335ad8e,13,51),(0x516b031bfabe3901640e,13,57),(0xde5fe6637f6c5a5f935c,14,14),(0x27b5dd125e69dde6829b6,14,57),(0x33320ea67012d045b37f6,14,59),(0x112110902cc504a2b70fa,15,53),(0xb5f25f04f9dc13a843b4,15,61),(0x1ccae2005ea72dda92bd0,16,45),(0x9fc8a58ed4a8935c5654,16,50),(0x1876b1d6f6ac244dd5bc,16,53),(0x2218fb1a6d7b9af650f8,17,17),(0x218d2a33270fdd8ee170e,17,52),(0x24f445792aede58006404,18,46),(0x2c5140df75d2adde1703a,18,51),(0x1fae62e503da5fa6ee756,19,51),(0xeb5cf168bcfd43fbde34,20,44),(0xdb38ebd2eba2808947c,20,55),(0x8f98052e642459d5f574,22,45),(0xb77f6f2c4219d04ee298,22,57),(0x1bda41e5749830cc23460,24,24),(0x11ef15c2b5eae599cb048,24,32),(0x51d9d502a9ec32ddfa02,24,39),(0x423ad7aa15fddb705916,24,44),(0x3c0c3242aae9b36e6e50,25,25),(0xafeeaa56d55c274b90c,25,29),(0xbdf2c396625412502ad4,25,51),(0x961e7da6ab48409413c8,25,52),(0x1db555d9a50ee09952,25,58),(0x2b6269b73460e3f3bef8,26,52),(0x255b2e9a1058f9349470c,27,61),(0x3c297328fc13a2acba12,28,55),(0x2497bd0722fe632df1da6,29,55),(0x1972165e6d099b1a84cc,30,50),(0x3c297328fc13a2acba12,30,52),(0x19a537ebb3d7ab6073b8,31,52),(0x7805e946aae97a10a42,32,54),(0x12d5a591a86b22b6a53e6,33,46),(0x1c5cc6bc53f830a11394c,33,57),(0x276b476f4b8508e9c0790,33,61),(0x3b9dd2320c1185a42ff2,35,38),(0x471a289bd36b70a3a802,35,39),(0x2a65fec67c47c625d1c2,35,40),(0xb649728a8effdbf28d4e,35,41),(0x3c079d0010ef57ee580,38,50),(0x3dd7d4bc439b36c2a82d,38,52),(0x5981373b2d55d88235db,38,60),(0xf72c3f7e169ab51e8032,38,61),(0x112c77c523f3899678c,39,39),(0x5e9b33e7013e7675a4f1,39,44),(0x34ad45364ffc2e8024b0,39,50),(0x97ff090291ad0bdce820,39,51),(0x5c29f4c9356dcb8df74d,39,55),(0x225fc6cff8522918c69e,39,57),(0xa43103d3a329759eb55e,39,59),(0x3c18e20bd2cb887c49d4,40,55),(0xd2c19ca3cef01da4652,40,57),(0x61da19f7278649e8b586,40,58),(0x3e21546c62e2c4bbc32,41,50),(0xdd9fcc6b37031a60542,42,44),(0xd36ff9f4b66282c0d9,42,45),(0x53d3f485fae750b4848,42,55),(0x4aa9ff80d6af12ba9f8e,46,46),(0x133183eea3cd0a17bb415,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12529 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12529

namespace W113Vega13.C00.N12530
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12530
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12530.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x55dddd9,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x24e8d64,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x3b3de1,0x1001010110002,[.raw 2 0x1f775ff 8 0x13a020135020104]⟩,⟨2,0xb8389f5,0x110101010002,[.raw 2 0x35dddff 8 0x138020131020304]⟩,⟨2,0x34797d4,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104013a02]⟩,⟨2,0xc6ca351,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13a020137020b04]⟩,⟨2,0x344f089,0x101101210000,[.raw 2 0x375ddff 16 0x13b0137013402230801300223020c06]⟩,⟨2,0x4f7f230,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x66f00da,0x1001102111000,[.raw 2 0x1f5f57f 18 0x13b013701340132012b022302030e012d02]⟩,⟨2,0x7d1767,0x110012000111,[.raw 2 0x35f7fd5 18 0x12d02013b013701340132012b022302030e]⟩,⟨2,0x1042b66,0x1001002110001,[.raw 2 0x1f7f5fd 14 0x13b0132012b0223080137020b04]⟩,⟨2,0x2e58e40,0x1001001210001,[.raw 2 0x1f7ddfd 16 0x13b0132012b02230801370222020b06]⟩,⟨2,0x1c84520,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x1d70175,0x1010010201111,[.raw 2 0x1df7f55 16 0x1300223020c06013b01370134022308]⟩,⟨2,0x176b509,0x110112000110,[.raw 2 0x35d7fd7 18 0x1370134012d06013b0132012b022302030a]⟩,⟨2,0x52ab8a,0x110112001110,[.raw 2 0x35d7f57 14 0x137020b04013b0132012b022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12530.length) := [(0x62bc3,0,0),(0xc54a1,0,1),(0xc538d,0,2),(0xc55f1,0,3),(0xc565f,0,4),(0xc53df,0,5),(0xc5381,0,6),(0xc5590,0,7),(0xc542a,0,8),(0xc54c1,0,9),(0xc551f,0,10),(0xc54dd,0,11),(0xc5613,0,12),(0xe6d0018,0,52),(0x62a6a,1,1),(0xc549d,1,2),(0xc54cb,1,3),(0xc5503,1,4),(0xc5534,1,5),(0xc5532,1,6),(0xc5500,1,7),(0xc5537,1,8),(0xc54e7,1,9),(0xc5542,1,10),(0xc54a8,1,11),(0xc5495,1,12),(0xd8b898d,1,24),(0x35bddfcf,1,35),(0x2c72458,1,45),(0x62ab3,2,2),(0xc5464,2,3),(0xc5444,2,4),(0xc562c,2,5),(0xc55c8,2,6),(0xc54a9,2,7),(0xc5611,2,8),(0xc5442,2,9),(0xc554e,2,10),(0xc559c,2,11),(0xc52f6,2,12),(0x62aac,3,3),(0xc5596,3,4),(0xc54c7,3,5),(0xc5418,3,6),(0xc557d,3,7),(0xc5496,3,8),(0xc5518,3,9),(0xc54ba,3,10),(0xc5480,3,11),(0xc55dc,3,12),(0x1a93303d1,3,35),(0x62ac1,4,4),(0xc5440,4,5),(0xc53fe,4,6),(0xc5595,4,7),(0xc5475,4,8),(0xc555c,4,9),(0xc54fe,4,10),(0xc5468,4,11),(0xc5606,4,12),(0x62ac1,5,5),(0xc55b4,5,6),(0xc5479,5,7),(0xc5583,5,8),(0xc54f4,5,9),(0xc54b2,5,10),(0xc55c8,5,11),(0xc546c,5,12),(0x62aea,6,6),(0xc54e7,6,7),(0xc559d,6,8),(0xc5568,6,9),(0xc54f0,6,10),(0xc54a2,6,11),(0xc53d8,6,12),(0x62a49,7,7),(0xc5474,7,8),(0xc54cb,7,9),(0xc5525,7,10),(0xc5531,7,11),(0xc55e9,7,12),(0x62a96,8,8),(0xc54d7,8,9),(0xc549d,8,10),(0xc55b5,8,11),(0xc5465,8,12),(0x62a69,9,9),(0xc5596,9,10),(0xc545c,9,11),(0xc5552,9,12),(0x62a2e,10,10),(0xc54c4,10,11),(0xc559c,10,12),(0x62af8,11,11),(0xc5328,11,12),(0x62b4a,12,12),(0x9f5a6cc,14,57),(0x327fd0d,15,52),(0x27422b4,18,50),(0x57bd3008,24,35),(0x123ccf7e,24,36),(0x28d8f85e,24,43),(0x2794240b,24,50),(0x1a335fbd,24,54),(0x1b303c8e,24,57),(0x55f12c8,25,35),(0x1459f56,25,52),(0x1af6fe6,25,59),(0x194a9bec,26,50),(0x6bb409f,26,52),(0x314c2b2,28,50),(0x5e22d48,30,52),(0x2ebd7cf,31,52),(0x717bf05,32,52),(0x6515bcc1,34,46),(0x338cd3f5,34,52),(0xa29c6113,34,55),(0x1c88f42,35,39),(0xab5167b8,35,43),(0xc94ea17,35,47),(0xc2fdfa49,35,51),(0x8fffbfc5,35,52),(0x2b0f8233,35,54),(0x12dc41b1,35,57),(0xb79468bb,36,51),(0x2def7a18,36,55),(0x3c964a1,39,46),(0x9577a6,39,51),(0x1b922c1,39,55),(0x4ca2ea,39,57),(0x2286ba06,43,45),(0x1cca5434,43,46),(0x42c73413,43,51),(0x2e103395,44,52),(0x12986f7,44,59),(0x995c5d1,45,48),(0x467ddfe,45,53),(0x2a2036ae,46,47),(0x1cc81e50,46,48),(0x3e7fc6c,46,50),(0x3133f3a7,46,54),(0x59771dcd,46,59),(0x8bd40d9,47,50),(0x16ee3b06,48,52),(0x15c14f6a,48,55),(0x776b570b,49,51),(0x1d45238f,50,51),(0x10fa5798,50,52),(0x11a09c6c,50,57),(0x70fd1f9,50,58),(0x238d7c10,50,59),(0x359cf248,51,54),(0x57293208,51,57),(0x40d6284e,51,59),(0x1b465ee9,52,58),(0x3c667678,53,55),(0x171eed5,55,57),(0x48f3053e,55,59),(0x1996b63d,58,59),(0x2e464288,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x38e45,![3,23,35,1,1,-22,18,-16,-22,18,-32,18,40]),(0x381852d,![1,-1,3,1,-2,0,-3,-2,0,0,2,4,-1]),(0x17011c,![40,-7,-20,15,21,-14,-28,10,-14,-5,-1,0,20]),(0x4d3ac,![10,11,40,4,-17,-16,-12,-29,-16,19,-1,25,30]),(0x108fa3,![5,5,-24,7,13,-16,0,5,-16,18,7,-35,40]),(0x171e22,![5,3,22,-15,-25,9,-31,40,9,34,-33,-28,-8])]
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
theorem conclusion : AffineWireTree.Solves t12530 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12530

namespace W113Vega13.C00.N12535
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12535
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12535.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x33a80ba,0x1001010121100,[.raw 2 0x1f7775f 8 0x13a020133022404]⟩,⟨2,0x11780e1d,0x1001020111001,[.raw 2 0x1f7f57d 10 0x138020139012c012b06]⟩,⟨2,0x12cd0fa,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x1d1ca7b,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x1ba0b38,0x110210001110,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩,⟨2,0x70f491e,0x110121000110,[.raw 2 0x35ddfd7 10 0x139012c012b06013802]⟩,⟨2,0x9af9aaa,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x55f9143,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x7b70ddd,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013a02]⟩,⟨2,0x38b43,0x110101020110,[.raw 2 0x35ddfd7 14 0x13901330132012c012b0a013802]⟩,⟨2,0x9d5769,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x3b92ee8,0x1020010101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12535.length) := [(0x7bc1f,0,0),(0xf7ab2,0,1),(0xf7953,0,2),(0xf76a7,0,3),(0xf767b,0,4),(0xf7998,0,5),(0xf799e,0,6),(0xf79f2,0,7),(0xf7c2c,0,8),(0xf78be,0,9),(0xf7c91,0,10),(0xf7bbf,0,11),(0xf7862,0,12),(0x7bbec,1,1),(0xf78a3,1,2),(0xf79f3,1,3),(0xf7b6b,1,4),(0xf7a04,1,5),(0xf7948,1,6),(0xf79aa,1,7),(0xf78f4,1,8),(0xf7a24,1,9),(0xf7859,1,10),(0xf76b9,1,11),(0xf77de,1,12),(0x7bcad,2,2),(0xf78e5,2,3),(0xf7960,2,4),(0xf7929,2,5),(0xf79a5,2,6),(0xf7961,2,7),(0xf7a11,2,8),(0xf7983,2,9),(0xf7986,2,10),(0xf798a,2,11),(0xf77e3,2,12),(0x7bdd5,3,3),(0xf78cc,3,4),(0xf7a0b,3,5),(0xf7993,3,6),(0xf79cf,3,7),(0xf79fe,3,8),(0xf79f1,3,9),(0xf7a5f,3,10),(0xf7909,3,11),(0xf7973,3,12),(0xe242fe27,3,25),(0xd59c1fe1,3,44),(0x12e44cca5,3,46),(0x7265dcd4,3,50),(0x13cf316de,3,54),(0x18e2a0b91,3,57),(0x5733258e,3,58),(0x7bae4,4,4),(0xf7acd,4,5),(0xf79e9,4,6),(0xf7a9d,4,7),(0xf7bb1,4,8),(0xf79db,4,9),(0xf7c56,4,10),(0xf7a72,4,11),(0xf7a13,4,12),(0x7bc04,5,5),(0xf78c4,5,6),(0xf784c,5,7),(0xf78f0,5,8),(0xf781e,5,9),(0xf7987,5,10),(0xf7ae1,5,11),(0xf79fc,5,12),(0x7bca1,6,6),(0xf78f2,6,7),(0xf790a,6,8),(0xf78ea,6,9),(0xf7907,6,10),(0xf7a1f,6,11),(0xf798c,6,12),(0x5c5ff84,6,52),(0x7bc46,7,7),(0xf78b8,7,8),(0xf7860,7,9),(0xf791b,7,10),(0xf7a53,7,11),(0xf79da,7,12),(0x7bb6a,8,8),(0xf7944,8,9),(0xf76a5,8,10),(0xf7893,8,11),(0xf7b40,8,12),(0x7bc12,9,9),(0xf79d7,9,10),(0xf7b85,9,11),(0xf7a12,9,12),(0x7bb3c,10,10),(0xf76d0,10,11),(0xf7aa1,10,12),(0x7bad4,11,11),(0xf77db,11,12),(0x7bace,12,12),(0xfdedff9,14,43),(0x33c4d9a,14,49),(0x741c270,14,54),(0x112837fa,18,54),(0x1adb5d3c,24,52),(0x135592d5,24,54),(0xfe27696,25,35),(0xa995148,25,51),(0x40d04bc,25,52),(0x81a9370,25,54),(0x5f591d5,28,55),(0xd76e5c,29,39),(0x2540a2c9,29,46),(0xd3dfc3a,30,55),(0xda1bb4,31,54),(0x64d77f8,32,52),(0xa0077fa,35,39),(0x39556e2d,35,44),(0x988809d4,35,45),(0xd0dcd84f,35,46),(0x14956d8d,35,50),(0xd59e07c7,35,51),(0x309c615d,35,55),(0xae51336f,35,57),(0x7ddb61c,35,58),(0x436411c,36,39),(0x335c7628,36,55),(0x9c062,39,39),(0x279bf,39,42),(0x1edbecd,39,43),(0x3df4b77,39,44),(0xfcbd8a,39,45),(0x4ab020,39,48),(0xc71c05,39,49),(0x1b24856,39,57),(0x447c9cd8,43,44),(0x29c55796,43,46),(0x186c19f7,43,51),(0x3b48af07,43,52),(0x233a5289,43,53),(0x42b70fef,43,54),(0x20e0d1d6,43,57),(0x21c98e94,44,47),(0x351d47a4,44,50),(0x462e8c0f,44,52),(0x3556047a,44,53),(0xafcdae0,46,47),(0x3132ff12,46,53),(0xb06c6d7a,47,51),(0x88d6bac,47,55),(0x439cd4a2,47,58),(0xb0dc493,48,52),(0x79497b9,48,55),(0x4718cfe7,49,51),(0x48439d12,49,54),(0x9056c43,49,57),(0x29f8d5a1,50,52),(0x4090757c,50,54),(0x32094d7,50,57),(0x36222f38,51,52),(0x14b5cf19,51,53),(0x296b9bb9,52,57),(0x5a53c485,52,58),(0xfd8d2a1,53,53),(0x2433c9bf,53,55),(0x8e8e5e8d,53,57),(0x32451f2f,54,56),(0x3bbed63c,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x131165,![9,20,12,5,5,-18,-7,-14,-22,-18,-9,29,40]),(0x118e18,![1,8,-28,26,40,-3,-17,-8,-5,-13,13,-19,-5]),(0x18184a,![40,-18,9,-2,15,12,5,5,-28,19,-40,-36,14])]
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
theorem conclusion : AffineWireTree.Solves t12535 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12535

namespace W113Vega13.C00.N12536
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12536.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x87fcb16c4ee79d0414a2e2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1488e19b1b761828640eb0,0x110011001211,[.raw 2 0x35f5f75 10 0x12d0203040137020904]⟩,⟨2,0x9966af2c356aae7e55fca,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x2023fa1e38273410916b9e,0x120101000011,[.raw 2 0x37ddff5 17 0x13a021e36053301260a1d0a1a02181e0d]⟩,⟨2,0xdba20957a6c5d903df3ae,0x110201001011,[.raw 2 0x35fdf75 34 0x13a02030402de374b364b3401af33643101af2d0b290426641b1e1902de1806eb17]⟩,⟨2,0x1d998594e2437b5645290,0x110120001110,[.raw 2 0x35dff57 10 0x139020138012c012b06]⟩,⟨2,0x16a033d483693c07eac56,0x110121000110,[.raw 2 0x35ddfd7 10 0x139012c012b06013802]⟩,⟨2,0x95d66289aebdcde24aed2,0x1000210110100,[.raw 2 0x1ff75df 12 0x137020704013a0209020306]⟩,⟨2,0x9a480132e15509e0c2e7a,0x1001010110102,[.raw 2 0x1f775df 14 0x1380137012d020908013a020304]⟩,⟨2,0x3562d52fc8f16b49ea264c,0x1001010111002,[.raw 2 0x1f7757f 8 0x13802013a020204]⟩,⟨2,0x344249cf38938fc454c414,0x110101001012,[.raw 2 0x35ddf77 14 0x13a02030401380137012d020908]⟩,⟨2,0x994041b75b19e0c550436,0x1001010211001,[.raw 2 0x1f77d7d 23 0x13802143a143714330530142c01270a23061e06162813]⟩,⟨2,0x60da67f534ce267206d36,0x120100110100,[.raw 2 0x37df5df 31 0xa3905380a371436053505340a33052d0f2c1422081d02181919012b020304]⟩,⟨2,0x95f3872f9380c1548f74a,0x110210001110,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩,⟨2,0x1ef8c69992904031c83690,0x110101200110,[.raw 2 0x35ddfd7 23 0x143a143714330530142c01270a23061e06162813013802]⟩,⟨2,0x97c7ba64bbd091da53422,0x210011000111,[.raw 2 0x3df5fd5 8 0x12d020134020304]⟩,⟨2,0x6087475b10cc47d1152e0,0x210011001111,[.raw 2 0x3df5f55 8 0x12d020304013402]⟩,⟨2,0x216e51a6f6d7e087d9e68,0x111001020011,[.raw 2 0x357dff5 27 0x133020a390a380a3705360a32052e052c061f06190618020f2317]⟩,⟨2,0x3f3413035ca69dda30d86,0x2010011000111,[.raw 2 0x3df5fd5 12 0x132012d012b060134020304]⟩,⟨2,0x5971492f39dc962b14080,0x2010011001111,[.raw 2 0x3df5f55 12 0x132012d012b020308013402]⟩,⟨2,0x1c4bf9cdccf5ec92578dcc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x23ad9d624cd5fed217f330,0x110101200100,[.raw 2 0x35ddfdf 14 0x13a0136012c0209080138020104]⟩,⟨2,0x83730623ce44851993d1a,0x1020110100100,[.raw 2 0x1fd77df 27 0x283a1e3746360534052d0129021d0c1b0219101841150133020304]⟩,⟨2,0x5b5e8840cb45e53e34dca,0x120101001011,[.raw 2 0x37ddf75 35 0x13a02030402de3707b6364b34089a33643101af2d0b290426641b1e1902de1806eb17]⟩,⟨2,0xc2c4ee24f4fe7baf54768,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x12f012c012b06013902]⟩,⟨2,0x638555cba9aa4449cc498,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x14f4b9490abd71a6ecb3be,0x121001010011,[.raw 2 0x377ddf5 20 0x13302643764361930042801271e1f1e1401c80f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12536.length) := [(0x70e540bf5c47896dc2704,3,38),(0xe034eaaa1181d34c30acc,3,40),(0xc46dc64483941340247b08,13,35),(0x7d123cb8bdef70ac7b3d2a,13,51),(0x5290ba63c65c319648eff4,14,14),(0xdbf0b14734c4f210539b40,14,35),(0x26d2cf7a5f2815ea23224,14,49),(0x4ecd579f740e3598b55d16,17,52),(0x17aee6388f7a53fb2a74e6,18,51),(0x613258652d94b04cb6ee7c,19,51),(0x15b1cfc3128c41da047efe,20,57),(0x8036327a461cdabf95f0d2,22,45),(0x1554a4b57419757b8477bc,22,57),(0xd68a53517caa012d108aa,23,54),(0x4b481af486e1fcec94f878,24,24),(0x555a505718b2ff3b3fd538,24,28),(0x48acc2799d6a7c8d09938,24,39),(0x33b5c872f48665d029b316,24,52),(0x40746d67bae1f72a5f3730,24,54),(0x97f16b48dda5a1bcc390,25,25),(0x53449f65bbdc2438f4b99c,25,29),(0x5ea47ecaa595c65dd954,25,39),(0x3cdd8a6b8c8f86a6ca6508,25,43),(0x565bf696cfb8dee872b02,25,52),(0x1039f1f957f226b5c71e028,26,35),(0x207a3cb9a19e3a29dc342,26,39),(0xbb2d6d83105b4d6ad6ca8e,26,52),(0xc3577be64d042f9b4375d0,26,54),(0x12ba29d30c02cb9df6156c,27,27),(0x2e2c26f269c87a5469e280,27,29),(0x197c00afa2521137708ab4,28,32),(0x3bc03cad6a7516a825b7d0,29,32),(0x276cf8b498d6f5892660ee,29,44),(0x893e5c3165ca15cf8808dc,31,54),(0x1ca84b91bc0033bc0b529a,31,58),(0x1fc04e8d46ffa7ad8c6b9c,32,32),(0x581625518ce3af00f6054,32,53),(0x540362182c66727eaf89f8,33,51),(0xa220229dfdfedb4b12803a,33,52),(0x44981a1d16dce54a68cc5c,33,54),(0x8c57bfdab94413a509522e,33,57),(0xd1f7bd363fd74c304891c0,33,58),(0x1a8333a04cef03845a200,35,38),(0x1cdd258007cbb80587366c,35,41),(0x4c2475b17e93f98103e15,38,52),(0xfe46e606909d582b2626c,38,54),(0x3162d2f379388b6aeaf7a7,38,58),(0x7c529af70228251f8da4,39,39),(0x17e24157a86b7426fd75d2,39,44),(0x1428a31391e413cb4afdb,39,45),(0x181db8993cbf79e4cd8656,39,51),(0x134a4538d22825b22cc4f7,39,54),(0x29a9ebdc44565b3646074,39,55),(0xa73c980c41938d021db40,39,57),(0x265b9515d66a4a27d3b1,40,51),(0x36e0bc96f06bd9a3fd900,40,53),(0x2dae1055434339a1d26c5,40,56),(0x13596cb7aa7bed92f0c788,41,54),(0x487a9fc519b1227297441,41,58),(0x7490d921a6b85e5edb116,42,44),(0xbe34ebd4c6a3129a8b090,42,55),(0x9613b8b8574b5a025c9d,42,58),(0x4c14ed066fb368507cfe4a,46,46),(0x492c078bc5958acf6f3a66,52,55)]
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
theorem conclusion : AffineWireTree.Solves t12536 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12536

namespace W113Vega13.C00.N12540
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12540
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12540.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1229396d2880e472bde340,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x87036a0f9cd96d25f71798,0x1001000111002,[.raw 2 0x1f7f57f 28 0x13c0202933702932d042a0b29282102841f01961b2819280f088113]⟩,⟨2,0xb57e622e3cd776c251984,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x34f498c43ea1beb921fbb8,0x1001000211001,[.raw 2 0x1f7fd7d 26 0x13c02193a19374b2d642c0429012732233c1e141b1e1401fa15]⟩,⟨2,0xc9d80ce0c12da8cd007c34,0x1000010121100,[.raw 2 0x1ff775f 22 0x13b02012a01290128012701261421461d141a01af11]⟩,⟨2,0x67f7ad9bd4d6803cdc16b0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xe026e01ed234c21f6b5fa0,0x1020110101100,[.raw 2 0x1fd775f 20 0x643764361930042801271e1f1e1401c80f013302]⟩,⟨2,0x3abcadea0d9e905f384494,0x110101020011,[.raw 2 0x35ddff5 10 0x133022404013b020904]⟩,⟨2,0xf2fbc29568bce279898384,0x2001000111001,[.raw 2 0x3f7f57d 29 0x13c020f3b053a0f370a34052e052d052b01270a1f061d0219040e1919]⟩,⟨2,0x8057a4afa8b5826c681e0,0x1020110100100,[.raw 2 0x1fd77df 16 0x13601340130012c012b0a0133020304]⟩,⟨2,0x5e6ea2ecd203b7c6a92b5c,0x2000010111100,[.raw 2 0x3ff755f 12 0x13b0201350134012b020108]⟩,⟨2,0x10d17f4cf713f5e0cc1408,0x110011001112,[.raw 2 0x35f5f57 12 0x12d02030401390134013006]⟩,⟨2,0x62d6710e277f5304da017c,0x110011001211,[.raw 2 0x35f5f75 10 0x12d0203040137020904]⟩,⟨2,0x5e0525a5a008bff10bc27c,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x139020130020b04]⟩,⟨2,0x1610b881ab36cd8511d484,0x2010011000111,[.raw 2 0x3df5fd5 12 0x132012d012b060134020304]⟩,⟨2,0xaa1f8b8ef1cea728aecd0,0x10111001112,[.raw 2 0x3dd5f57 12 0x130020604013c0134012d06]⟩,⟨2,0x5f23583b9e0bc5b1426260,0x1101000110002,[.raw 2 0x177f5ff 12 0x13c0134012d060130020604]⟩,⟨2,0x46a4c05ba854ec62daec6c,0x121001010011,[.raw 2 0x377ddf5 20 0x13302643764361930042801271e1f1e1401c80f]⟩,⟨2,0xad5ccab41421aeff121ac,0x121001011011,[.raw 2 0x377dd75 16 0x133020304013601340130012c012b0a]⟩,⟨2,0x7f89ed41894f4d89179e8,0x10011021111,[.raw 2 0x3df5f55 12 0x13b01330130020608013402]⟩,⟨2,0x53b1ea1f51612066cd080,0x10011201111,[.raw 2 0x3df5f55 10 0x1300223020606013402]⟩,⟨2,0x6e03c414a84d4543c7984,0x1010010201100,[.raw 2 0x1df7f5f 23 0x136020a3c0534052c021f021e021d021b02190a010a13]⟩,⟨2,0x2f4a210544995ba44acaf4,0x2000010111110,[.raw 2 0x3ff7557 12 0x13b02010401350134012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12540.length) := [(0x1d67bafec1fd775680275b4,13,45),(0xaac82fc72b050f820ecb54,13,54),(0x15cc7095e10c725fe1d1734,13,60),(0x5ffbf39a6199db491f7f48,14,14),(0xed73cbfe5a5fdadfc3d598,14,31),(0xcdee6bdd8c39d45ac9734,14,43),(0xca5c429b407a6d643ec114,14,49),(0x40add9167216043d91d17c,14,54),(0x31c04cfb5e28fb207c8f08,14,58),(0x6e5a83b66720e125d69f34,15,60),(0xdcd58ef5a1000e0018880,16,16),(0x74c8a593f3c30419c2e7dc,16,46),(0x41af7923e91c69fcbc7f60,16,50),(0x1b1c06f6c96f05313334298,16,59),(0xa30c36c3dfc3efc6f585bc,18,58),(0xcf8f54c5018e2cb8c287f4,18,59),(0x8e9cba4ddfdc9ede244178,19,52),(0xe94eae7d2ce6a1bbbbf7a4,19,60),(0x1d5e5444891d208f0c606,20,39),(0x8b7493f5d0697ffd67cf3c,20,55),(0x217da1aef9360f0069374,21,39),(0xd5b2fc939763cb2c20312,22,39),(0xe726f79310e89c82503e74,22,58),(0xab285b1095125267f22574,23,51),(0xaa34c73ade0ce4cfa59238,23,54),(0x14367fe9df32fce5e4a00e0,24,35),(0x3d0987259c36b1e5aad54,24,39),(0x99e59bcf4c7307788f118,24,42),(0x6e13a34416876177e876c,24,44),(0x3076f737128a51acf18914,24,54),(0x37f675237e29b567e13440,24,55),(0x28ca5557e689be36fbc188,25,25),(0x34553c7d3ba80716303c4,25,38),(0x98a4759dc0ad0ab07fb74,25,39),(0xbf4f9eb7c2f9b131302b54,25,51),(0x18c15b1505f9e3d77cc716,26,39),(0x178e7614f6c0e89fe21a434,26,55),(0xc48ca666cbd0c53c5480c4,26,59),(0x2aee421fe1dc6d8e557320,26,60),(0x2874641216dedfef0f1450,27,27),(0x101fb0a5fea0c086dd9fe8,28,29),(0xaaed2d95d5783ff0fc3cb0,28,55),(0x17522d1a196cc4c19361fa8,29,29),(0x6cfcf891488e13b68a7e8,29,30),(0xb627cb3b1475d8626f668,29,40),(0x479187edf3499057bda88,30,38),(0x13cc19b298c6391cb5c3e54,30,46),(0x869e3418a01a6b97b6a5ec,31,46),(0x58c6e27a792f21676b11e4,31,54),(0x305b530558ee12bf36a3ec,31,58),(0x285c2a7501c31890ef0e66,32,39),(0x6d80bbc4110e839527701c,32,52),(0x17b8657da7ed90bf1de774c,33,46),(0x8cf390b9b535d59349f088,33,60),(0x30ee30b1ce528a3fa9a9c,35,38),(0x1ff34db5fca73a12c83aa,35,39),(0x45440ebd6b25756ab7cfee,38,60),(0xbccf144d93367b72d3b5,39,39),(0x36536c6b0deebf44725d1,39,41),(0x1bba050408f1d4cbf0a70,39,42),(0xea265e028fd78e87771f2,39,52),(0xe98ff0df1d86b8f78e870,40,43),(0x131fa15279941f67254c10,40,55),(0x3cb78a014d58295d1fc182,40,59),(0x1b795605b3e17a240e8764,41,51),(0x34a131efcf5990ff4c49aa,41,60),(0xcef55cba2e4822a76fefc,42,48),(0x2ff5b0e3957033b5848322,42,55),(0x236f5013f3a7d4f3fae0ba,46,46)]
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
theorem conclusion : AffineWireTree.Solves t12540 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12540

namespace W113Vega13.C00.N12541
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12541.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x37211,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,42790,0x1001010121100,[.raw 2 0x1f7775f 10 0x13b0209040133022404]⟩,⟨2,6159,0x1000100121100,[.raw 2 0x1fdf75f 10 0x13202013c0138013306]⟩,⟨2,64305,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x64938,0x1001020111001,[.raw 2 0x1f7f57d 6 0x13802013c02]⟩,⟨2,7544,0x110112001110,[.raw 2 0x35d7f57 8 0x13c020304013902]⟩,⟨2,13753,0x110121000110,[.raw 2 0x35ddfd7 6 0x13c02013802]⟩,⟨2,44029,0x1020110101100,[.raw 2 0x1fd775f 20 0x643764361930042801271e1f1e1401c80f013302]⟩,⟨2,0x282ee,0x110101020011,[.raw 2 0x35ddff5 10 0x133022404013b020904]⟩,⟨2,19060,0x1020010101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12541.length) := [(24331,0,0),(48639,0,1),(47413,0,2),(48158,0,3),(49686,0,4),(48267,0,5),(48136,0,6),(47865,0,7),(48289,0,8),(47383,0,9),(48656,0,10),(47832,0,11),(48190,0,12),(23829,1,1),(49248,1,2),(48398,1,3),(47515,1,4),(48333,1,5),(48383,1,6),(48710,1,7),(48329,1,8),(49344,1,9),(47737,1,10),(48817,1,11),(48371,1,12),(0x7fa49,1,35),(0x725b1,1,53),(0x1c40d8,1,57),(23726,2,2),(48435,2,3),(48887,2,4),(48563,2,5),(48413,2,6),(48082,2,7),(48549,2,8),(47350,2,9),(49193,2,10),(47927,2,11),(48513,2,12),(24204,3,3),(48144,3,4),(48389,3,5),(48409,3,6),(48422,3,7),(48414,3,8),(48431,3,9),(48422,3,10),(48422,3,11),(48392,3,12),(0x321ad,3,25),(0x6f25be,3,29),(0x113807,3,30),(0x3bf801,3,35),(16570,3,40),(0x405fff,3,46),(0x25214,3,52),(0xc014f,3,58),(0x1545399,3,59),(0x249986,3,60),(24255,4,4),(47980,4,5),(48168,4,6),(48397,4,7),(48058,4,8),(48889,4,9),(47596,4,10),(48500,4,11),(48010,4,12),(24183,5,5),(48437,5,6),(48451,5,7),(48393,5,8),(48604,5,9),(48307,5,10),(48507,5,11),(48386,5,12),(24197,6,6),(48425,6,7),(48377,6,8),(48425,6,9),(48390,6,10),(48388,6,11),(48438,6,12),(24153,7,7),(48469,7,8),(48046,7,9),(48691,7,10),(48269,7,11),(48445,7,12),(24173,8,8),(48548,8,9),(48281,8,10),(48441,8,11),(48402,8,12),(23662,9,9),(49219,9,10),(47923,9,11),(48557,9,12),(23900,10,10),(48754,10,11),(48352,10,12),(24072,11,11),(48472,11,12),(24188,12,12),(0x3b607,13,52),(28329,14,35),(59387,14,53),(0x2212b,14,54),(6535,14,57),(21935,17,54),(0x251af,17,57),(776,18,39),(4113,19,39),(42834,22,52),(85450,23,52),(0x12c876,24,52),(0x44bd1,24,54),(0x19b99,24,55),(0xd35ab,24,57),(13196,25,39),(0x39d6f,25,54),(48103,25,57),(0x4cba5,28,55),(34889,29,29),(0x28371,29,35),(0x23657,29,47),(0xd2c98,29,50),(0x1f4f3,29,54),(74113,29,57),(0x306bf,30,52),(8890,31,39),(0x927d8,31,54),(0x44afc,32,52),(28980,34,39),(0x39d06a,34,51),(0x2bf64,35,39),(0x2a10a5,35,46),(39113,36,39),(9634,38,52),(3412,39,39),(63895,39,48),(5263,39,49),(20997,39,53),(0x9337e,43,43),(15109,43,45),(8629,43,46),(0x23be5e,43,51),(0xcdd9b,43,52),(0x12ef12,43,53),(0xc7446,43,56),(0x26cb8,43,59),(0x2404d,45,53),(0x6b0f3,46,53),(19080,46,54),(0x1b1147,47,59),(0x120552,48,51),(0x8f462,49,51),(0x213f04,49,59),(33952,50,54),(0x2ee9d9,51,52),(0x303119,51,57),(0x65720,52,54),(0x5d7d7,52,59),(80597,53,53),(0x11b979,54,55),(0x12a89b,54,59),(0x8966e,55,56),(0x19d197,57,59),(0xed37c,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1f2f1,![1,2,1,0,0,-1,0,-2,-2,-2,-1,3,4]),(13845,![3,-3,4,0,-3,-1,0,1,-1,4,-3,2,0]),(399,![26,-32,38,0,-29,-6,0,13,-5,40,-29,18,-4])]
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
theorem conclusion : AffineWireTree.Solves t12541 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12541

namespace W113Vega13.C00.N12542
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12542
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12542.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xd06dbb8303c65d1c32,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x94e4683542bded10b6,0x1001010111002,[.raw 2 0x1f7757f 15 0x13802013b01370135012d0201020b]⟩,⟨2,0x58291d87e347bdf36,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x137020904012d020304]⟩,⟨2,0x999723eaf4719f4ea4,0x1001010211001,[.raw 2 0x1f77d7d 12 0x13802013b0136012c020108]⟩,⟨2,0x4efd3f7bd783b3238,0x1001010211011,[.raw 2 0x1f77d75 12 0x138020104013b0136012c06]⟩,⟨2,0x6861d2fc0a09de43be,0x110101000112,[.raw 2 0x35ddfd7 15 0x13b01370135012d0201020b013802]⟩,⟨2,0x21de3095312eba3136,0x110011001211,[.raw 2 0x35f5f75 10 0x12d0203040137020904]⟩,⟨2,0x1a98214520fa178db0,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x278ce7f3bebb7b1840,0x1020110101100,[.raw 2 0x1fd775f 20 0x643764361930042801271e1f1e1401c80f013302]⟩,⟨2,0xda60a18c2b4a9144a,0x1020110100100,[.raw 2 0x1fd77df 14 0x13b013701360207080133020304]⟩,⟨2,0xc829e16dfaea0452e,0x121001010011,[.raw 2 0x377ddf5 20 0x13302643764361930042801271e1f1e1401c80f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12542.length) := [(0x24de9f8eef913dc86a,1,39),(0x94ff259382c544461ac,1,51),(0x2775112543cc58f6834,3,13),(0x2cd6aeb578e648210c0,3,15),(0x4e07027876f897bc468,3,25),(0x33bf2137e6c9f4819c,3,26),(0x24cc1ce910b76dfeebc,3,30),(0x130d0d2916b7e4e582c,13,35),(0xb560f636c7f2a66d5c,13,50),(0x5a4cb8843b4fb18cee,13,54),(0x123215a62b66d7787a8,13,59),(0x626663ec18f3ab5be4,14,14),(0x8360c052d2a15066d8,14,45),(0x34d128e8ff0f372f5a,14,49),(0x9ffb576d807e9cd5a6,14,52),(0xc5f434de6e2da7332,14,55),(0x76d035ca40aa80aa16,14,58),(0x1441122c1c7307baac,15,54),(0xb4b5edffb9f897d35c,16,50),(0x90178c72c38800238,16,54),(0x10b0d26f7b3286a5fa,17,54),(0x14a2a50d3bca669940,18,52),(0x33ce4a6afb34160120,19,52),(0x4d60de14d6fa86160,19,54),(0x132d8b09f76e366772,19,58),(0x308ce25495917de3c4,21,52),(0x6f24855031f7b25dc,24,30),(0x2253a3739b0b96b4f68,24,35),(0x12df8055ff72cae6dac,24,36),(0xe3c6d059063530032,24,39),(0x4df5853eaee5f6b878,24,48),(0x615d096042e379c036,24,54),(0x2b449b3bcf45a2440e0,24,55),(0x4ce94d01262c72db2d8,24,59),(0x26cb16c72b083c3330,25,25),(0x1faf44b75d2fb0f6420,25,35),(0x201dd73cdf14d60b4c,25,52),(0x24f3a46db2b8a92a28,25,56),(0x3b7f63e56541376e64,25,59),(0x15cb0892f760e0b80c4,26,52),(0xf6ef0941f916e496e8,26,54),(0x590aee1e3ea5b7b6e2,27,54),(0x714cd38d67e82b9d72,27,55),(0x10a7525a553149d55dc,29,35),(0x14f750ae48e4cce4ade,29,55),(0x285c7821c9df7936632,29,59),(0x3849a7247009bdf2c,30,39),(0x8a640095cee50bbdb2,30,54),(0x4296c08b87d3eada,31,48),(0x3ef81d3b55fc9cab4e,31,54),(0xd162ae00308242d05c,32,52),(0x11a8bbfcdf6a2df8810,33,50),(0x31bde268e28ae00d90,35,38),(0x58437fa08cb299c2e0,35,39),(0x14c04c337239f9478c,35,40),(0x4df2a9c85ebeb211e,35,41),(0x29032a8832547697064,35,46),(0x1fc9afa014141caf582,35,52),(0x4496a6f5bd6c7bacd60,35,58),(0x2397789e17fcd68ac7,38,59),(0xba4804e844de15d9,39,39),(0x15f3342d5063adf3bd,39,44),(0xfcf2659c3b25ad785,39,48),(0xddd7590e2fb005fe4,39,55),(0xa47e9feed27739331,41,54),(0x1cfb4d3b26f6ee5265,44,48),(0x14c61fdc9e240adbc97,44,50),(0x470438c4f38f6f1edd,44,52),(0x2cf33f7e8668008d8ac,44,59),(0x21aab2cd6454037ca44,45,49),(0x7dcfa775001c9d58b,45,52),(0x5ef4ac34a3b727853cf,45,59),(0x159cb1c2806c8436591,46,46),(0x343f7b7dd5d3f56845,49,49),(0x5d85cdf229a032a1a5,51,51),(0x28ca7e712953a66a44,52,57),(0x7a7c20b2f9c606d6f2,53,58),(0x37344111d990aa2d5a,55,55),(0x31058ed9cd72c81bace,56,56),(0xb8dd501efb805fb0c3,57,58),(0x1d40795b0595b0c0134,58,59)]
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
theorem conclusion : AffineWireTree.Solves t12542 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12542

namespace W113Vega13.C00.N12546
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12546
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12546.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x193c0779f2f6f641d351c68,0x1020110101100,[.raw 2 0x1fd775f 20 0x643764361930042801271e1f1e1401c80f013302]⟩,⟨2,0x338786a8dbaed41add9c18,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x11959c4691eae990c67840,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x376aaabfed8d8c12c62840,0x1001100111200,[.raw 2 0x1f5f57f 21 0x53d053a05330f32021d04180214020e1411012d02]⟩,⟨2,0xfad6a9d8be7e56a3d13180,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x7a232210faf77aba81568,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x14584f48f120e3ccc424dc0,0x1000010121100,[.raw 2 0x1ff775f 22 0x13c02012a01290128012701261421461d141a01af11]⟩,⟨2,0xa4bbafa63bb96601b4e9d0,0x2000010111100,[.raw 2 0x3ff755f 12 0x13c0201350134012b020108]⟩,⟨2,0xc05c8ba5b7da8cdc2c7e60,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013b02]⟩,⟨2,0x180efc469aab9c079b900f8,0x2001000111001,[.raw 2 0x3f7f57d 29 0x13d02143c14370f34052e0a2d0f2b01270c1f061d020e020d0a011e19]⟩,⟨2,0xf6a6d506476791f6cb24a0,0x1001000211001,[.raw 2 0x1f7fd7d 27 0x13d020a37053605340533192d142c0129121e041b021908144117]⟩,⟨2,0xd07e602401c731d81ed060,0x1001000111002,[.raw 2 0x1f7f57f 28 0x13d0202933702932d042a0b29282102841f01961b2819280f088113]⟩,⟨2,0x3a14f438b0c7dc89afd390,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xf671b365919d77a25cd2d8,0x1101000110002,[.raw 2 0x177f5ff 27 0x13d0134012d06053c053a05320a300a2b0220041f021d02190f13]⟩,⟨2,0xcf15f3f467f599b2695b50,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x139020130020b04]⟩,⟨2,0xcbb94fa93f833e386bcdc8,0x121001010011,[.raw 2 0x377ddf5 20 0x13302643764361930042801271e1f1e1401c80f]⟩,⟨2,0x1ebea2a4d19c497ea08430,0x1021010010011,[.raw 2 0x1f77df5 31 0x13c013401330130012b0a0f3a05370f360a35052e0a241423041e061d1e13]⟩,⟨2,0x339302df9e9de3d88a88f0,0x1010010201100,[.raw 2 0x1df7f5f 27 0x13602053d053a0534052c0a22041f021e061d021a041902131417]⟩,⟨2,0x523952bfee0e5c3a785cb8,0x2000010111110,[.raw 2 0x3ff7557 12 0x13c02010401350134012b06]⟩,⟨2,0x2355784a74aecbe6f34628,0x1101210011,[.raw 2 0x3f5ddf5 21 0x53d053a05370530021e041d04190a0f0136020b04]⟩,⟨2,0xd7f19a2455b92feb6fd9e0,0x110011001211,[.raw 2 0x35f5f75 10 0x12d0203040137020904]⟩,⟨2,0xa117272f0c9350f3dacd0,0x10011021111,[.raw 2 0x3df5f55 25 0x143c053a0a330a300a2b02210220021f021d02190f15013402]⟩,⟨2,0x24e606b13db025e02c7020,0x10011201111,[.raw 2 0x3df5f55 25 0x53d053a05390a3605330a30052d0221041e04190f15013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12546.length) := [(0x2c3d77556e164d7bdd0f6e8,13,45),(0x2e155e7278850a3334220c8,13,61),(0xd2413a7d9401adb97d8110,14,14),(0x23de80fcbede1d82050610,14,25),(0x14fa61ef9307b529c6d8810,14,31),(0x142057ef8243c573ff3ad20,14,43),(0x147c54a9ea0b48aa15e85a8,14,49),(0x1d96c5a408ab1044af5de28,15,61),(0x1f76f00df2fb9cc2b9c120,16,16),(0x1cb0cad293dea8aec7aa478,16,46),(0x4a94b37335b9db1b05a7940,16,60),(0x13d180c3f81b9552676f90,17,25),(0x27436cb7faa274d1228f270,17,61),(0x25b67abe45cb43267a0b608,18,60),(0xe68e1813e54e92e4417958,19,51),(0x50b1b9902dec60b6ff1ea,20,39),(0xedaba174203a7070ce31d8,20,55),(0xb5861509f236ca914d50,21,39),(0xe0d59c7638d6662a9bcc6,22,39),(0x18bb1745bf8b6612f7e9d90,22,43),(0x1faf2d3cff19bcff37ae20,23,29),(0xcc1038866b3e8b618b0470,23,51),(0x9583c203ad38c4e10590b8,23,54),(0x175d28c37d91f4901098e40,24,35),(0x1b21801a8a8d6de5b4298,24,42),(0xae04a6d91ca26696ccd7a8,24,55),(0x127b7fc938e8570f6218ec8,24,58),(0x8044722b91213622d5d640,25,25),(0xac5dbfa2d42d5d3278d40,25,38),(0xb8e0b4fe5737a820c20c0,25,39),(0x11f4aaf4af88dc7afe3a1e0,25,51),(0x15ac62bd3cff41468cb87e,26,39),(0x2b61e797a4cf50090893990,26,55),(0x19c44d64d3818aa60a6e210,26,60),(0x1ac318f16f2ebbc483ba3e0,28,55),(0x2b5d3af9a41de41604aaf50,29,29),(0x951166b81951feb3f1e360,29,30),(0x82e112ff2427cb3ca2fc0,29,39),(0x3c6d962f960f837d746e70,29,40),(0x1e5006e093fe39344afd58,29,41),(0x1b332d6daf97cc9e1430e8,30,39),(0x21ab4913ae176fa78acc3e0,30,46),(0x22dd8c41da70723379d0178,31,45),(0x25503c223bbc96c84e4cff8,31,46),(0x3fdb01accd36db46cbdede,32,39),(0xf425a8ef0cca3f973bbdd8,32,52),(0x2b4772f360b8146b12ba648,33,46),(0x1beddf69fa61eb87e0fad90,33,61),(0x1948b0c1c88b25645404d2,35,39),(0x15502265318d9977e64fbc,38,58),(0xeb3b7341c488200040c74,38,61),(0x164e0f5138d4c4913b633,39,39),(0x8146f0d0e113ee4816c3b,39,41),(0x3d074315dc0f0b73e0610c,39,49),(0x2f35e9aa824e59be1c5520,39,55),(0x393c5cdbf27a52c4733f34,40,43),(0x335344568c6a22069028c,40,46),(0x231c92b62dbe7ec6835090,40,54),(0xe4af49d7da281ac28a148,40,55),(0xd16dfd0dc74878cbc60bd0,40,60),(0x1b8d0b42cf617bf5c96ac4,41,51),(0x1cc47f6403fbcc15946740,41,58),(0x3260c4980bcb20f587b144,41,60),(0xa55f55c276b0de676dd6f4,41,61),(0x4f3507a45db900516c9178,42,48),(0x48259799f621645392ca48,42,52),(0x48cf757052915ecd529014,42,55),(0x2e036297ac16a7fab18664,42,60),(0x151f2dde6d9ebf5ae6a9b1c,44,58)]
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
theorem conclusion : AffineWireTree.Solves t12546 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12546

namespace W113Vega13.C00.N12547
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12547
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12547.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xddd473499d45529d15e,0x1020110101100,[.raw 2 0x1fd775f 20 0x643764361930042801271e1f1e1401c80f013302]⟩,⟨2,0xaad5076b78e3fbf28e4,0x1001020111001,[.raw 2 0x1f7f57d 6 0x13802013d02]⟩,⟨2,0x5c91fc2b0a7e53fd8,0x1000110120100,[.raw 2 0x1fd77df 10 0x1370207040133020304]⟩,⟨2,0x2eefae6d02bde9f73b2,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b020133022404]⟩,⟨2,0x41d184643df9a65f9bc,0x1000100110200,[.raw 2 0x1fdf5ff 21 0x13702013b013a01330130012d012b020b02030211]⟩,⟨2,0x647f89b9e4e544e6ee8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x27f52cb6bc24469dd8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x165cb262380ebbf6a18,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013b02]⟩,⟨2,0x3070f9589830abeddd8,0x120101010011,[.raw 2 0x37dddf5 10 0x1330224040136020904]⟩,⟨2,0x2e6d86ffcf8ccc473e2,0x110121000110,[.raw 2 0x35ddfd7 6 0x13d02013802]⟩,⟨2,0x3c3f6c5f0255247dcbc,0x110101020110,[.raw 2 0x35ddfd7 10 0x13d0133013206013802]⟩,⟨2,0x5f3b1e34f0542a3f866,0x1001002110001,[.raw 2 0x1f7f5fd 8 0x13902013d020304]⟩,⟨2,0x133b1e00183c4d251c4,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13902013d0222020306]⟩,⟨2,0x25f7098556d28f9cfb8,0x1020110100100,[.raw 2 0x1fd77df 16 0x13d01390136013401300a0133020304]⟩,⟨2,0x14c705574f558d29b66,0x101101210011,[.raw 2 0x375ddf5 23 0x53a0538052c0a22021f041d021902130a010f13013602]⟩,⟨2,0x43021d15d7960fed8,0x1010010201100,[.raw 2 0x1df7f5f 23 0x13602053a0538052c0a22021f041d021902130a010f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12547.length) := [(0x9130fc5975e9e302a98,1,16),(0x30e057f0b5f5f0b5dec,1,39),(0x3457a3075f950a76f66c,3,13),(0x130746c9dd732918f688,3,31),(0x68ae758b94b9cff254,3,41),(0x21ac96232d3ce6b24e4,11,14),(0x391798edd97eb9458d8,13,54),(0x214f575f138e03296c8,14,14),(0x1b99a3bd6f4121f5abc6,14,49),(0x91011d12511155e7828,14,52),(0xeea0cdc021588b51b9e,14,53),(0x70f9c85112eb0f23cc6,16,50),(0x1fcbbc2e6ccd06800b4,17,52),(0xf4ae9aa6866a03a456e,18,51),(0x2edade8eb50515eb4858,18,60),(0x28d84bc02f7ae3b6edc,19,35),(0x84860423691427bf9ce,19,50),(0x5b59effe6c24f2913b2,20,54),(0x5d549631cbb274da734,22,45),(0x1376bf8cd332d399d6c6,22,55),(0x2d9d45e4516e268b0f8,22,60),(0x118d7590e7a195f2f10,23,29),(0x5746b07c425d00c0e58,23,57),(0x144885770245887245f6,23,58),(0x4b6a26ba3cd9cea75c8,24,29),(0x15397deaf734e4e24c90,24,34),(0x1a55aee7ee1e16567344,24,35),(0x1ec9369bceda03504bda,24,54),(0x72cb982591833d16a1e,24,57),(0x7be564b2155a0c0558,25,25),(0x3878c26f9bf5502b150,25,35),(0x5a4d227cf83b0256096,25,57),(0xac038dfa74aa588e6de,26,52),(0x13ac53f39246916c4500,26,60),(0x1590fba0bec6e2109fa,27,48),(0xb052e45d03c35089eca,27,58),(0x75eddb744d6bb775250,28,52),(0x9c5796ad28ff7015e66,28,55),(0x128444cb8d383b576070,29,29),(0x10c0888e630c630270,29,43),(0xfb7a0af8ca48ab28de2,29,48),(0x130f6943038ced60c006,29,56),(0x21ca08bce0fc95db258a,29,58),(0x19eb5fa64d24fd8c63f4,31,51),(0x19222966438c871ab82e,31,54),(0xbfe11483040d92d0d7c,31,58),(0x28b723af2def9b500da,32,48),(0x1325fcfe2bcfd9c728ca,32,50),(0x2bf212ad0b3ef35dab4,32,55),(0x4a1cb1455795db2ba18,33,50),(0x8e6d92abb45ac4b7832,35,39),(0x1eac2f54a56169410fa0,35,46),(0xcc9d890308e8d0407a,36,39),(0x2dcc6232d23a2697c298,36,58),(0xba85b268377dbc7c74,38,52),(0x67142a444f12501c7a,39,53),(0xd7bcb8afd2d6ca79fc,39,54),(0x3214cb98d6bc23b4eb3,39,58),(0xaf43309dbfa71f0540,40,43),(0x1e1413bb9d79cf616ff,41,54),(0xd5f37d665183a98432,42,52),(0x8da350713b3e17bae4,42,54),(0x25319892f0d3b64596e,43,43),(0x8442fbbcd287e5ff261,43,51),(0x175e35b5c8a22732634a,44,52),(0x88660c3087053a65940,46,53),(0x4e31b5a8d957d138d61,46,54),(0x17707df0b30046c2fb6,46,57),(0x133a1974f2a9261ca8a2,47,55),(0x1775d0d625c8307ce1cc,47,60),(0x404ac8928ec66e8110c4,48,58),(0x34ba211083180c315ac,52,52),(0x155dfed66e7cd32927c1,52,57),(0x207fca2e7c0affc19368,52,58),(0x8fe903c82bd78b19e0a,56,56),(0x13ade94275d66de0ede9,58,61)]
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
theorem conclusion : AffineWireTree.Solves t12547 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12547

namespace W113Vega13.C00.N12548
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12548
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12548.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3f4ddd709679cec30998,0x1001010111200,[.raw 2 0x1f7757f 15 0x13b02013c01370135012d0201020b]⟩,⟨2,0x9a244c5253fb567356f8,0x1001010111002,[.raw 2 0x1f7757f 15 0x13802013c01370135012d0201020b]⟩,⟨2,0xa4c10925cbf388d52fde,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x4a021619ededec745f22,0x1001010211001,[.raw 2 0x1f77d7d 12 0x13802013c0136012c020108]⟩,⟨2,0x66cd008c787a72e65b80,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013b02]⟩,⟨2,0x917a243549753afb35c0,0x1020110101100,[.raw 2 0x1fd775f 20 0x643764361930042801271e1f1e1401c80f013302]⟩,⟨2,0x1d345021fe5e52018e34,0x1020110100100,[.raw 2 0x1fd77df 14 0x13c013701360207080133020304]⟩,⟨2,0x3051c31de8f080af0038,0x110101000211,[.raw 2 0x35ddff5 15 0x13c01370135012d0201020b013b02]⟩,⟨2,0x2e90e3934b96dc866868,0x110101200100,[.raw 2 0x35ddfdf 12 0x13c0136012c060138020104]⟩,⟨2,0x42122ebdd0dd817a8534,0x110101000112,[.raw 2 0x35ddfd7 15 0x13c01370135012d0201020b013802]⟩,⟨2,0x2127b5e7c767a6ff6a9c,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x139020130020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12548.length) := [(0x13619f10142e26b951b8,1,39),(0x308936add6ed0ca713e50,3,13),(0x2e5093b10ec376e7322c8,3,15),(0x416e425e3ec6933ffcc60,3,25),(0x180144d789a19ebbad128,3,26),(0x1c7224cb9465607e2e070,3,30),(0x1705fd0d694e6dde51466,7,58),(0xf5c9595e4cd4d7c55ce0,11,14),(0x49c47cfb395ac6025608,11,26),(0x1a16df097c0188e85200,13,35),(0xf2f57f37d53c730d457e,13,54),(0x97ed1a4d10ce2f5ac88,14,14),(0x1c0ac7c5192b91cfc7ebc,14,45),(0xa8ed755fe3b14062be48,14,49),(0x575795b5a07c9fcd2d58,14,52),(0x1b0525510f801c68c9644,16,35),(0x102364c0d531c51a12c5c,16,50),(0x5dea39bd0451c7fcb50,17,52),(0x607dc982feb0b683daf2,18,46),(0x255873fa45d1178b7670,19,54),(0x39f63738022e2388e008,20,55),(0x64ba7b20a9b52129a7da,22,45),(0xca17c338e0b37cd932e6,23,54),(0x2787380465c5354f91038,24,35),(0x1aafb431a7f23765b8920,24,54),(0x1ae9854f13f5015907936,24,55),(0x23060aeb950b7084a8872,24,58),(0x25ad741b310d02a496de2,24,60),(0x5b42ee397053de5cfa04,25,25),(0x2759406c5b910249f484,25,29),(0x97bb3cf07456cb8cb78,25,30),(0x1505e41bfdf973aa9f51c,25,35),(0x114ff1fda8fd8108d46,25,39),(0xe427538f98d1abe8710a,25,52),(0x32c22ba1ea39a96bc882,25,56),(0xb48e3a38db2e87c384c,25,58),(0x18140ef3a8e25f0052c56,26,52),(0xe1136479f9900437404,26,54),(0xaf301d3ae9556e4c24,27,55),(0x137ec4cd415a45378e80,27,60),(0xfe30439183b8a2ae5d70,29,29),(0xaccad1b7a4b46a2f7b8,29,30),(0xb8b7f758d6811a2110e,29,39),(0xf105134e4c3d46103434,29,55),(0xe36ca9397b425f9b31d8,29,60),(0x3e7c4ef12e0cba5cd92,30,39),(0x870982a5cfa10af276d0,30,58),(0x2fb62ce96e3987db9b6c,31,54),(0x6a23afe7c848f0f691be,31,57),(0x438f3929b2e92bb1752c,31,58),(0x14b5334eded20fbc53228,32,36),(0x13a32bf99ada1aed7162,32,46),(0x6f19c237fed0dd1b2e86,33,46),(0x5e79669afaf027388330,33,50),(0xe8949ba5dde8d0ed827a,33,54),(0x9a13d106d58d63d2cd8,35,39),(0x1b6e87b5fda56c98b932,35,40),(0x74bde0abdee75c9cc746,35,46),(0x164be4eabf23b2daa554,36,39),(0x3e98ebcdbc5ffb39fcee,36,58),(0x279b8fbcf1dee9ff1c1f,38,52),(0x1fb7127c10fed1bb4a81,38,60),(0x1543b652788da5b1228d,39,45),(0x73b4f394ff46b8d80f9,39,46),(0x23f66ad73b3e56815e47,39,54),(0x3a52942845e765c1b68,40,54),(0x1654567f45bc708b480,40,58),(0x22eec7939f8d4d948301,41,54),(0x17200bd1cf60c0b1d263,41,58),(0xbc75d93e3f339e8b32f,42,52),(0x14af4c808136fc50a5dd,42,54),(0x16ed4e7288a544cd690a,42,55),(0xa4fe490f65c27da66e58,44,46),(0x4eb088ec25ddf39d2bd0,44,52),(0x1ad9118abd90642395a41,44,60),(0x477018f30790ffec14e1d,45,60),(0x5bdea6c36e49cb74cb6a,46,58),(0x30485cbaff072ecef959,48,55),(0xdba662563a5e5192705f,53,55),(0x3b707bfa819e4f420469,55,55),(0x1b6c03b9d05fb6fa77788,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12548 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12548

namespace W113Vega13.C00.N12549
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12549
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12549.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xe1eb98bd1397d7d1c0d64,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x376951c5ca2878f49b4a2,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x5efc4adef3ca035a0d7a0,0x110201001011,[.raw 2 0x35fdf75 34 0x13b02030402de374b364b3401af33643101af2d0b290426641b1e1902de1806eb17]⟩,⟨2,0x47c05d519e5b5f3bf49fc,0x110101001012,[.raw 2 0x35ddf77 27 0x13b020304053a1e38193705360f3305310f2d041b0418020e1e15]⟩,⟨2,0x44b754763f8163e29c31a,0x120101000011,[.raw 2 0x37ddff5 17 0x13b021e36053301260a1d0a1a02181e0d]⟩,⟨2,0x74dea2ae92b3f67fd9eca,0x1001010111002,[.raw 2 0x1f7757f 21 0x138020f3b053a0a37052d0421021b0216020e1911]⟩,⟨2,0x4b64cfa80cbb404649d38,0x1001010110102,[.raw 2 0x1f775df 27 0x53a1e38193705360f3305310f2d041b0418020e1e15013b020304]⟩,⟨2,0x2c39626ae75422ac910c2,0x1001010111102,[.raw 2 0x1f7755f 27 0x1938053705360a350533052c0220021b081a0418040e2317013b02]⟩,⟨2,0x90f590a0d4b5d5dbfe94,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x193a4a71229369d4213ec,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0x42264de1cb2724d1c6e6e,0x1000210110100,[.raw 2 0x1ff75df 21 0x137020704013b013a013401330130012b0403020f]⟩,⟨2,0x573497ca22eb931967414,0x1020110101100,[.raw 2 0x1fd775f 20 0x643764361930042801271e1f1e1401c80f013302]⟩,⟨2,0xed2f314abd4ae607a724,0x1001010211001,[.raw 2 0x1f77d7d 29 0x13802193b053a233719330f31052d01270a2306200c1e021d02163719]⟩,⟨2,0x7f759941ae34dcb8968a,0x120100111100,[.raw 2 0x37df55f 16 0x136013401330130012c02030c012b02]⟩,⟨2,0x281381c4b39960d7cbabe,0x121001010011,[.raw 2 0x377ddf5 20 0x13302643764361930042801271e1f1e1401c80f]⟩,⟨2,0x266bdd61380a29b8a4908,0x120101001011,[.raw 2 0x37ddf75 35 0x13b02030402de3707b6364b34089a33643101af2d0b290426641b1e1902de1806eb17]⟩,⟨2,0xdfb2328aac6d79a64c3e,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0xc382322df15dbe160662a,0x110101200100,[.raw 2 0x35ddfdf 29 0x283b283a05376e360534052d412c012a1c1d021b021969170138020104]⟩,⟨2,0x7cc4459e8687651e20c4,0x1021011000011,[.raw 2 0x1f75ff5 16 0x12b020136013401330130012c02030c]⟩,⟨2,0x32a2887862594aab01f04,0x10211000111,[.raw 2 0x3df5fd5 12 0x130012c012b060134020304]⟩,⟨2,0x112c3f4be2dec64167c64,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xcd2d21a0227b7206884a,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12549.length) := [(0x1a0b89dd6c2920d57f478,7,40),(0x20f2030fa4a5f79f50bac,13,13),(0x8b4e91780aa4ea916ec44,13,35),(0x263ddaed04ec8eb3f2d14,13,57),(0x3ac38a0be91b7604c8830,14,14),(0x1a2e5c2374cbfb4711f396,14,45),(0xb425f052de67dde831810,14,51),(0x263ddaed04ec8eb3f2d14,14,52),(0x12f0993d6edacd5a68c8ce,17,52),(0x9a6b95289f38e632f9bf0,17,54),(0x8c5155228686bfc8e476a,18,45),(0x2e9cdbcf8471dab44285a,20,58),(0x25e3085cbf3b811d45b12,21,52),(0x95909fcd0a486015869a6,22,45),(0x4ce05e1e4945d0b6afee6,23,54),(0x5a58505175f8a4db591a8,24,24),(0x852ec420be76c0cf6de80,24,28),(0x12bdf458afb2e77372850,24,39),(0x31e5bf3129dee028ed80a,24,52),(0xa9df2c2b3ede2c53f18a6,24,54),(0x5c456daa82c01381e362,24,55),(0x3420b576734e15b8fd358,24,57),(0x1266fec88f359396d7981a,24,58),(0x88cf90a363160ee662b74,25,25),(0xabb047c641b1231fe4e18,25,29),(0x526e2cdf4f088e58c26c,25,39),(0x319498d4ffaa95432430,25,40),(0x23af645496f35900fb4e,25,51),(0x13023e13bb87ba422b1190,25,52),(0x3353f7501c02d531c73dc,25,56),(0x1e13b7ff5d18fdaf6bcbf8,26,35),(0x17ebf543f3c44666205818,26,52),(0x2b3b64f2703fb14e63cb4a,26,54),(0x314014b5132423ee21410,27,58),(0x34957504782723ae2a45e,27,59),(0x138dc4fdc1f42dbd43f7d8,29,29),(0x71b305ed2736083e55698,29,32),(0x7a712bc0e68573676a814,29,44),(0x54dab6bc895e69683556e,30,58),(0x23e0e47a563ad92e716a0,30,59),(0x4c8890fd539663bf1d310,31,32),(0xccd8725a85ac36f6750ea,31,54),(0xd78b257baeac04adbe10c,32,46),(0x1d840cc4b857be289ff0d8,33,35),(0x155bcc8a8037f730953bf0,33,52),(0x791a12ea28437679b11ca,33,54),(0xe7d3e9d79a9b9d558ee3a,33,59),(0x7e1ae1b83c3e6019a98e,38,44),(0x29090f5b1a94db212451b,38,52),(0x678bc7de71c5a7929f0b9,38,54),(0x14c5ddb6132e6d7289b31,38,55),(0x34ab5386dc7c115c67991,38,58),(0x5919ad51c9fdc58b5bde9,38,59),(0x4be62440e069e335a62,39,39),(0x275966593ea0854ffe373,39,45),(0x2c1272d6046769b1b50be,39,51),(0x97b4809253d1fbafda9f,39,54),(0x98f11682bf5577e33d84,39,55),(0xb5a5007e37848c08650c,40,44),(0x1cb3e9fb782f14252788,40,46),(0x2423b1fc176431ba47a65,40,51),(0x8d8b4638f2af7fbae19,41,51),(0x5f101886430f11ae54b03,41,54),(0x2bdf44ab80cf8db9f0b8a,41,58),(0x107f061b675d43702bf8d,42,44),(0x241052911e87a6fddea23,42,45),(0x41c4078c07fc28eb88b6,42,51),(0x1871b73893936b1a30031,42,54),(0x20e1c8a8562770442d4e7,42,55),(0x15362e61b71aafdc352e72,46,46)]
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
theorem conclusion : AffineWireTree.Solves t12549 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12549

namespace W113Vega13.C00.N12550
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12550
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12550.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,58637,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x5b49d,0x110201000110,[.raw 2 0x35fdfd7 8 0x13802012f020704]⟩,⟨2,0x18dbf,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,71919,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,63765,0x1000110120100,[.raw 2 0x1fd77df 10 0x1370207040133020304]⟩,⟨2,0x1be23,0x1020110101100,[.raw 2 0x1fd775f 20 0x643764361930042801271e1f1e1401c80f013302]⟩,⟨2,1480,0x120101000110,[.raw 2 0x37ddfd7 25 0x138021936053414330a30052f0128021d061a021902181e15]⟩,⟨2,62412,0x1001210111001,[.raw 2 0x1f7757d 8 0x12f020704013802]⟩,⟨2,50869,0x1020110100100,[.raw 2 0x1fd77df 16 0x13601340130012c012b0a0133020304]⟩,⟨2,80327,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,20641,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12550.length) := [(11280,0,0),(21774,0,1),(21292,0,2),(22537,0,3),(22561,0,4),(22476,0,5),(22465,0,6),(23084,0,7),(22465,0,8),(23005,0,9),(23690,0,10),(23084,0,11),(22145,0,12),(11923,1,1),(23658,1,2),(22181,1,3),(22171,1,4),(22239,1,5),(22233,1,6),(22276,1,7),(22248,1,8),(22543,1,9),(21662,1,10),(21628,1,11),(22165,1,12),(0xcfafa,1,45),(11598,2,2),(22196,2,3),(22028,2,4),(22589,2,5),(22550,2,6),(22541,2,7),(22593,2,8),(22701,2,9),(22161,2,10),(21399,2,11),(21582,2,12),(11271,3,3),(22541,3,4),(22569,3,5),(22562,3,6),(22550,3,7),(22549,3,8),(22539,3,9),(22542,3,10),(22547,3,11),(22574,3,12),(0x1a0235,3,14),(41474,3,16),(0x2c08f,3,17),(0x1166f8,3,31),(0x23354a,3,32),(1986,3,39),(0x3dd69,3,54),(0x15a264,3,56),(11285,4,4),(22540,4,5),(22573,4,6),(22581,4,7),(22528,4,8),(22661,4,9),(22680,4,10),(22574,4,11),(22466,4,12),(11402,5,5),(22794,5,6),(22031,5,7),(22800,5,8),(21989,5,9),(22026,5,10),(22166,5,11),(22556,5,12),(11372,6,6),(21982,6,7),(22805,6,8),(21937,6,9),(22021,6,10),(22145,6,11),(22531,6,12),(11415,7,7),(21975,7,8),(22792,7,9),(22381,7,10),(23145,7,11),(23311,7,12),(46980,7,44),(0x1940d9,7,53),(0xdcf36,7,56),(11398,8,8),(21965,8,9),(22043,8,10),(22167,8,11),(22488,8,12),(11491,9,9),(22006,9,10),(22836,9,11),(23401,9,12),(11562,10,10),(23850,10,11),(23170,10,12),(11840,11,11),(22544,11,12),(0x25512,11,45),(0x2f757a,11,49),(0x229f62,11,50),(0x112c45,11,55),(11087,12,12),(0xe922e,13,35),(0xa7c34,16,35),(0x2ce90,18,35),(0x5c4fd,18,54),(0x93454,19,35),(50254,20,35),(0x78695,23,35),(0x2dcb9,24,25),(0x1666b9,24,34),(0x6b15f,24,36),(13929,24,43),(0x2350c,24,47),(0x128177,24,48),(0x199df3,24,52),(0xf5c12,24,54),(0x248e4,25,45),(0x22a80,25,48),(0x835e0,25,52),(0x64000,25,53),(0x318fa,25,54),(55402,26,49),(0x6949a,26,52),(53648,26,54),(0x4c9dc,28,35),(0x1f4ff,29,44),(0x3fc7e,29,48),(31925,31,51),(42704,31,54),(0x4e9f80,34,56),(26664,35,39),(49245,35,41),(0x3780e3,35,48),(0x2139be,35,52),(0x7bd0d,36,45),(6503,39,51),(1102,40,40),(0x3769e,44,48),(0x49809,44,52),(27728,45,45),(0xdd67e,45,49),(0x23a2a,45,50),(0x1da148,45,54),(0x9e749,47,51),(0x30f8a,48,48),(0x9c5ec,48,49),(0x71d30,48,50),(0x1302f5,48,51),(0x2e0324,48,53),(0x2177f,48,55),(27109,48,56),(77645,49,51),(0x1444b5,49,54),(0x10a329,50,54),(0x12079d,51,52),(0x23f0c,51,53),(0x8317e,51,56),(0x3f1b81,52,53),(0xc354a,52,56),(0x817fe,54,54),(0x1b89f4,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x292f1,![3,-4,1,0,-1,1,1,2,1,2,-2,-1,-1]),(77,![36,4,39,0,6,-15,-15,-28,-15,-32,-35,16,40]),(1416,![8,-23,-10,0,0,15,15,-25,15,-40,18,8,-15]),(1404,![24,-15,-17,0,2,-17,-17,17,-17,9,34,40,10])]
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
theorem conclusion : AffineWireTree.Solves t12550 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12550

namespace W113Vega13.C00.N12554
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12554
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12554.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x9bc0bfb9c48,0x1001010121100,[.raw 2 0x1f7775f 8 0x138020133022404]⟩,⟨2,0x10ee6f2eec4,0x1020110101100,[.raw 2 0x1fd775f 30 0x2c5367d327d30052a05280327022601fa241e1d1e18141403f417013302]⟩,⟨2,0x562f7f46ab0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1ad46b981ec4,0x110210001110,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩,⟨2,0x989ac0d5750,0x110201001101,[.raw 2 0x35fdf5d 21 0x13502053a053905360a340530021d061902180a11]⟩,⟨2,0x8e5a7bf79c4,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013802]⟩,⟨2,0x32688cf459c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12554.length) := [(0xc40c3c65b898,3,45),(0x417b4c3e4780,9,44),(0x49a2dc409840,11,50),(0x1680c3e641c8,11,51),(0xecd1f7c7e988,12,51),(0x399248dd428,13,35),(0x6e1043c422c,13,49),(0x63880fe432c,13,55),(0x30354a72164,14,49),(0x1e5a07a02b0,14,50),(0xc3eb19a823c,15,58),(0x193a845c8744,16,51),(0xe24963566a0,16,58),(0xb584a19bad8,17,52),(0x932ae2a9484,18,52),(0x1afe5bd9a41c,18,53),(0xaccc1b56768,19,35),(0xe803f989888,19,51),(0x163bd4194224,19,52),(0xaffffc3107c,20,54),(0xc6a40b612bc,21,52),(0x2aa0f18c66c8,22,52),(0x1566ff4f83c0,23,54),(0xc3248178ed0,24,24),(0x5a696bfee0,24,39),(0x3799cfcff8,25,29),(0x1214f509ab98,25,48),(0x42a4854698,25,51),(0xe678d4821c0,25,52),(0xd21485badf8,25,53),(0xb0675e46520,25,55),(0x1cd1f9275dc0,25,57),(0x16517e0a7630,26,35),(0x25a7129f450,26,51),(0x277e0fef2158,26,54),(0x205be57dbc64,26,57),(0x12e45350a010,27,54),(0x399e35348e0,28,29),(0x399248dd428,28,35),(0x1aa2697ea60,28,52),(0x854ed94759c,28,54),(0x157ff09892a0,29,29),(0x28d14e2f40,29,39),(0x176dc16b0288,29,44),(0x2bd78117df48,29,55),(0x277f52ac2544,31,54),(0x1685cb36d988,33,35),(0x6f97f97944a,33,52),(0x298a18311c64,33,54),(0xd8b6398b78,35,41),(0x5a645d5288,35,42),(0x29272c301778,35,45),(0xa62f446853c,35,51),(0xad5a4e079864,36,51),(0x29f8cb07964c,36,58),(0x39d51d0a0b,39,52),(0x11320cfac78,39,54),(0x2ae0cc842e6,40,54),(0x3efae88434a,41,54),(0x2674a89619a,41,58),(0x23581807530,42,54),(0x23e6c20ef1e,42,58),(0x32aff549ad4,43,48),(0x8a8ce2d1322,43,53),(0x429607bc9f0,43,57),(0xb5073387934,44,47),(0xb5073387934,44,58),(0x180f42f65d42,45,47),(0x7ddd80bfdf48,45,49),(0x11c43fcbc400,45,50),(0x6236d389e93e,45,51),(0x70acfb592f4a,45,58),(0x1a89c0d9fea4,46,50),(0x3289dac2b974,47,51),(0x1f71b49bee6c,47,52),(0x7b2d13b33a56,47,53),(0x339c73e02ac,49,51),(0x369a2d4585a,50,50),(0x4199da21b924,50,52),(0x350243fc50ce,51,55),(0x1cf994820ab9,52,58),(0x2bbacb3957cc,53,53),(0x465fc357b44e,55,56),(0x8f42d259b786,57,57),(0x299619285f7c,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12554 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12554

namespace W113Vega13.C00.N12555
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12555
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12555.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2c5f4709e13a74a1c4,0x110101001112,[.raw 2 0x35ddf57 8 0x135020104013a02]⟩,⟨2,0x1915aaf65d46749960,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13a020139020604]⟩,⟨2,0x1e8e22e971a5d4bff0,0x1001010121100,[.raw 2 0x1f7775f 8 0x138020133022404]⟩,⟨2,0x60995a67b8ddf1c8c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x765ed9b7b53694064,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0xe2426dcaee02e080,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013802]⟩,⟨2,0x31ad4a7fa6fb80c78,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x1112b07feac243ae8,0x10210001111,[.raw 2 0x3df7f55 8 0x130020134020604]⟩,⟨2,0xbf6a8b35368b84c4,0x1201100111000,[.raw 2 0x1f5f57f 8 0x134020304012d02]⟩,⟨2,0xfbd1bb0360ae425cc,0x10010201111,[.raw 2 0x3df7f55 10 0x1300223040134020604]⟩,⟨2,0x2d6c6d11a436457ac,0x1020010101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0x5259b4cf03c4186a8,0x1021010101100,[.raw 2 0x1f7775f 10 0x1360209040133022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12555.length) := [(0x7821beddd3066d5c80,1,14),(0x17bf3bb9d6b4aef822c,1,51),(0x26de4960de159dd300,13,35),(0x2ca6f9ae117f54d8a8,13,54),(0x1e88a8a924d97ac00,13,55),(0x3b1c09fb6fc9031ed0,14,49),(0x2fbec571b401abd314,14,50),(0xb071dd593e2d98480,14,55),(0x77c346cc39a9d224,14,57),(0x2da4b2927a0cee1b1c,15,55),(0x969bad18bba671ea8,16,35),(0x16516f064b310e4346,16,50),(0x38f2dadf42ca2fabc8,16,51),(0x130ab754f7cc96a620,17,43),(0x9942c71a69dce45f8,17,50),(0xf9015718f76f5cb08,17,52),(0x117196eccabed1c650,17,57),(0x45c7bf047863c7a900,20,54),(0x10c81b403d6ee64a8,22,51),(0x13f5292cefa0784dc8,22,57),(0x13b17084eccc20dc1c,23,54),(0x85568c7e794a62d8,24,39),(0x10b3a98b21917072a8,24,52),(0x1a26ce52beaca7310,25,43),(0x296228f9e281d4aa28,25,52),(0xbdb880f9ff5d081bc,25,54),(0x676847a3b942abc0dc,26,54),(0x2ba378a66a49f269ac,26,57),(0x25f193679783cffda,27,50),(0x1f0ecec2e6cc37a40c,27,55),(0x27790b780b1ce34360,29,29),(0xb35ef1310001b24a4,29,47),(0x11cead00af402e7c,29,53),(0x1f9936b695e11ecdb0,29,54),(0x276fb49f791a1f19a8,29,55),(0x37ee7ff3125883460,30,54),(0x4fe558285f97231534,32,50),(0x77d5b7d5b7337c4a0,32,52),(0x6d2c9fca74f1670b0,33,35),(0x6fc9388985eee2b3cc,33,50),(0x688ceca7db857bda0,33,52),(0x29041aca50dab39330,33,54),(0x4d7d0bc88b895a1820,34,51),(0x65a6ee89c9938933e8,35,45),(0x1124a6f28f6823f480,35,46),(0x2af434cbfc8ffe0b4,36,39),(0x21187d3d245d04b30,38,54),(0x383a485a3faf2708e,38,55),(0x7173e19d5ab60e10,39,39),(0xdcaf04d1eb8f86320,39,44),(0x6ce7709b9ee3d01be,39,48),(0x32698cd54fc3fa12,39,49),(0x479d8afd4487a2e34,39,53),(0x11a72a7686dcdff22,39,54),(0x69cf2a993227b1aca,39,57),(0x6367a5647847bc9f0,39,58),(0x179d6e1c15d98a024,40,54),(0x129bc70dd5651003c,41,54),(0xa710038d6ebb117c,41,55),(0x286f36c6e5624c5e5,42,50),(0x47f59d14e3a2dbfd6,43,43),(0x289a904ee77d3482c4,43,44),(0x5d4365aff6921e04ee,43,46),(0x2bbaab6a532a0065ee,44,47),(0x431647c594a7c998a0,44,52),(0x3f14444ef093ad9994,45,55),(0x259860cf4b6ea194b8,46,49),(0xa226071482b4ec7ea6,46,52),(0x98097a2a38b9a08fa6,46,53),(0x65d807112a6b72ac90,46,55),(0x47243d69ade7061c54,49,51),(0x9b57402b1188641a48,49,57),(0x18edf6da73996c6fc6,50,53),(0x11e88e44bd833ceaedf,50,57),(0x11b2dc4867dc68ed36,51,53),(0x251d464c228dede8e0,51,57),(0x10fb039f055922fc86c,52,56),(0x551c2e2a06ccf8b05a,53,53),(0x16313ab5452dcdd3186,53,57),(0x5edffc627a3f6bc9e6,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t12555 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12555

namespace W113Vega13.C00.N12557
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12557
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12557.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x8f5e4f8,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013802]⟩,⟨2,0xc13353c,0x1001010121100,[.raw 2 0x1f7775f 8 0x138020133022404]⟩,⟨2,0x262e28e,0x1000200111100,[.raw 2 0x1fff55f 14 0x13202013701340130012c012b0a]⟩,⟨2,0x6d70a40,0x1000100121100,[.raw 2 0x1fdf75f 25 0x13202233a1938233705360534232d01291c1d021902184115]⟩,⟨2,0x1ccc846,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x308d0d8,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013902]⟩,⟨2,0x6f8f9c8,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x5676133,0x101101210001,[.raw 2 0x375ddfd 16 0x139013701340130012c0a0136020104]⟩,⟨2,0x5d2e355,0x1001001210001,[.raw 2 0x1f7ddfd 16 0x139020137013601340130012c02010c]⟩,⟨2,0x21ec676,0x110110201110,[.raw 2 0x35d7f57 16 0x137013601340130012c02010c013902]⟩,⟨2,0x163129c,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x139020130020b04]⟩,⟨2,0x2cd127e,0x1010010201110,[.raw 2 0x1df7f57 16 0x1360201040139013701340130012c0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12557.length) := [(0x2d235,0,0),(0x5a5e8,0,1),(0x5a452,0,2),(0x5a377,0,3),(0x5a1fd,0,4),(0x5a4e0,0,5),(0x5a42f,0,6),(0x5a033,0,7),(0x5a321,0,8),(0x5a0e7,0,9),(0x5a322,0,10),(0x5a71f,0,11),(0x5a515,0,12),(0x2cef6,1,1),(0x5a8e4,1,2),(0x5a113,1,3),(0x5a109,1,4),(0x59eca,1,5),(0x5a497,1,6),(0x5a733,1,7),(0x59fa5,1,8),(0x5a6f7,1,9),(0x59ec8,1,10),(0x5a577,1,11),(0x5a909,1,12),(0x56cf13fa,1,54),(0x2cfbc,2,2),(0x5a783,2,3),(0x5a82d,2,4),(0x5a21c,2,5),(0x5a039,2,6),(0x59eff,2,7),(0x5a365,2,8),(0x5a077,2,9),(0x5a656,2,10),(0x5a259,2,11),(0x5a5f1,2,12),(0x2d0a0,3,3),(0x5a17c,3,4),(0x5a229,3,5),(0x5a500,3,6),(0x5a740,3,7),(0x5a1a8,3,8),(0x5a672,3,9),(0x59f2b,3,10),(0x5a45c,3,11),(0x5a4f4,3,12),(0x11848ec,3,44),(0xa082e608,3,45),(0xb5d3f936,3,52),(0x69b57649,3,53),(0x2fb7afcd,3,54),(0x227421663,3,58),(0x2cf22,4,4),(0x5a5b1,4,5),(0x5a558,4,6),(0x5a4fa,4,7),(0x5a3ec,4,8),(0x5a422,4,9),(0x5a181,4,10),(0x5a784,4,11),(0x5a262,4,12),(0x2d119,5,5),(0x5a481,5,6),(0x5a7db,5,7),(0x5a343,5,8),(0x5a6eb,5,9),(0x5a1d6,5,10),(0x59e73,5,11),(0x5a167,5,12),(0x2d180,6,6),(0x5a10e,6,7),(0x5a4f2,6,8),(0x5a1ca,6,9),(0x5a609,6,10),(0x5a232,6,11),(0x5a210,6,12),(0x2d03c,7,7),(0x5a83c,7,8),(0x5a022,7,9),(0x5a8ef,7,10),(0x5a2a2,7,11),(0x59d48,7,12),(0x2d1b7,8,8),(0x5a718,8,9),(0x5a1a5,8,10),(0x59fa8,8,11),(0x5a10e,8,12),(0x2d063,9,9),(0x5a85f,9,10),(0x5a35e,9,11),(0x59f0a,9,12),(0x7e9eca,9,39),(0x2d00e,10,10),(0x5a165,10,11),(0x5a421,10,12),(0x618a2a7e,10,55),(0x2d151,11,11),(0x5aa42,11,12),(0x2d542,12,12),(0x3fa653a,14,35),(0x3318c31,15,55),(0x798f918,19,55),(0x8e5b956,20,52),(0x209a6753,24,54),(0x13ce5824,25,52),(0x9be33d8,26,52),(0x511da6a,28,52),(0xa7e3c48,28,55),(0x10973bfe,29,35),(0x2c883488,29,50),(0x11ebf603,29,54),(0x17ed8559,29,55),(0x81b6d55,29,57),(0x1cd11faf,32,52),(0x26f29692,33,55),(0x9629ae43,35,43),(0x45e16edc,35,45),(0x18523c47,35,48),(0x538c1b30,35,51),(0xef8e5f9,35,52),(0xe20b21d,35,53),(0xbd629339,36,50),(0x13671bdde,36,51),(0x403a81a6,36,53),(0x23bd46b0,36,54),(0x3aed7a95,36,55),(0x18f3e,39,45),(0x269d58f,39,48),(0x24d5f4,39,49),(0x1226098,39,51),(0x6628fe,39,53),(0x2afbabd,39,54),(0x7aaf4f,39,56),(0x112efc,40,55),(0x60dfc1e9,44,50),(0x16f1128,44,53),(0x2ca1bced,44,54),(0x2a0cbfd0,45,50),(0x1a3871f4,45,57),(0x36d039b,46,53),(0x659f78c3,48,54),(0xb2eedb0,49,51),(0x787515f4,49,58),(0x9cab08f,50,54),(0xddc0552,50,58),(0x3246ae5,51,52),(0xf03b853,51,57),(0x1f47c5c6,52,52),(0x22149a83,52,54),(0x237a8845,52,56),(0x13a289bb,52,58),(0x2d3c8533,53,57),(0x2297de46,53,58),(0x6953bffb,54,58),(0x5380b979,55,57),(0x322e2ffc,57,57),(0x48bbb189,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(49278,![15,15,14,3,-5,-17,-6,-18,-18,-18,-9,32,40]),(16482,![7,-35,30,-30,-14,-18,20,40,-21,35,-39,-6,16]),(0x254c293,![3,2,2,0,0,-1,-4,-3,-1,0,1,2,2]),(0xbc9ee,![30,-40,-8,1,11,-17,0,4,-7,3,-2,-11,7]),(0x10e8e29,![2,-2,2,0,-1,4,3,-1,-3,-2,-3,4,-2]),(0x27d09e0,![1,2,-1,-1,0,-1,-2,-4,-1,-2,4,2,3]),(0x9b042,![12,21,-6,-6,4,-11,-15,-40,-11,-22,35,16,25]),(0x1f07e,![40,-28,-6,-6,5,-1,16,-11,-6,-7,-13,1,1]),(0x133b5f,![6,12,-31,8,40,-14,-9,7,-6,9,0,-40,4]),(0x5b4f3,![0,22,27,-1,-10,-16,3,-21,-16,6,-4,21,40]),(0xb5bdb,![26,-32,14,-20,-4,-16,2,39,-16,25,-40,-11,13]),(0x2c9a6,![13,-25,-14,-40,-17,-5,20,-17,-5,-5,36,-9,13])]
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
theorem conclusion : AffineWireTree.Solves t12557 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12557

namespace W113Vega13.C00.N12558
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12558
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12558.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,95103,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013802]⟩,⟨2,65758,0x1001010111200,[.raw 2 0x1f7757f 10 0x13802013a0132012d06]⟩,⟨2,4737,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,97242,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013a020704]⟩,⟨2,0x1a2a8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x275bd,0x1001010121100,[.raw 2 0x1f7775f 8 0x138020133022404]⟩,⟨2,0x1e407,0x110101000211,[.raw 2 0x35ddff5 10 0x13a0132012d06013802]⟩,⟨2,54333,0x110110201100,[.raw 2 0x35d7f5f 16 0x137013601340130012c0a0139020104]⟩,⟨2,0x191bd,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013a0138013206]⟩,⟨2,68675,0x110110201110,[.raw 2 0x35d7f57 16 0x137013601340130012c02010c013902]⟩,⟨2,85480,0x1001001210001,[.raw 2 0x1f7ddfd 16 0x139020137013601340130012c02010c]⟩,⟨2,33528,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x1390201040137013601340130012c0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12558.length) := [(4640,0,0),(12027,0,1),(12597,0,2),(11970,0,3),(10036,0,4),(11551,0,5),(12380,0,6),(13225,0,7),(13013,0,8),(13480,0,9),(11443,0,10),(11383,0,11),(11923,0,12),(5939,1,1),(11770,1,2),(11563,1,3),(12089,1,4),(11764,1,5),(10925,1,6),(11834,1,7),(11904,1,8),(11715,1,9),(11872,1,10),(11658,1,11),(10954,1,12),(0x126602,1,50),(0x303d16,1,51),(60204,1,54),(5633,2,2),(11779,2,3),(11883,2,4),(12660,2,5),(11169,2,6),(11224,2,7),(11890,2,8),(11071,2,9),(12026,2,10),(11896,2,11),(10750,2,12),(37363,2,55),(5790,3,3),(11958,3,4),(11517,3,5),(11794,3,6),(11819,3,7),(11739,3,8),(11730,3,9),(11561,3,10),(0x1053bd,3,11),(11697,3,12),(0x168912,3,45),(5676,4,4),(11003,4,5),(11952,4,6),(12543,4,7),(11821,4,8),(12606,4,9),(12213,4,10),(11433,4,11),(12783,4,12),(0x2abb8f,4,50),(0x6caa2,4,54),(0x2ca496,4,55),(5549,5,5),(12147,5,6),(12226,5,7),(12324,5,8),(12341,5,9),(10748,5,10),(11938,5,11),(12310,5,12),(6492,6,6),(11325,6,7),(11301,6,8),(11256,6,9),(11357,6,10),(11477,6,11),(11883,6,12),(5584,7,7),(10586,7,8),(10787,7,9),(11470,7,10),(12120,7,11),(12100,7,12),(5598,8,8),(10665,8,9),(11840,8,10),(12778,8,11),(11680,8,12),(5178,9,9),(11913,9,10),(12259,9,11),(11817,9,12),(0x4e2e1,9,52),(6184,10,10),(11688,10,11),(11814,10,12),(5653,11,11),(10498,11,12),(0x28ea6a,11,50),(0x26dc9e,11,54),(5150,12,12),(0x1dd34,13,54),(0x187b6,14,35),(89788,15,55),(0x60816,16,54),(4125,20,52),(0x10459e,24,54),(56843,25,53),(0x1ee85,28,55),(0xdaa1d,29,52),(0x56237,29,54),(17248,29,55),(0x18c22,29,57),(497,30,39),(0x45213,32,52),(0x7750b,33,54),(0x782fc,33,55),(65685,34,39),(0xfab4d,34,52),(0x1a032,34,55),(0xdfb7c,35,43),(0x18434d,35,45),(0x2667c5,35,46),(0x1db5ea,35,49),(25239,35,53),(0x3376a8,36,50),(0x488d7c,36,51),(72048,36,53),(16689,36,57),(0x13938e,36,58),(676,39,39),(2193,39,44),(18800,39,48),(23224,39,52),(46730,41,55),(0x27ce7,43,51),(0xb49b0,44,50),(0x2650e,44,55),(0xbf875,44,58),(0xb77d2,45,50),(0xa6445,45,54),(0x1ad286,45,58),(0xf3d90,46,50),(38371,46,51),(0x1a033,46,53),(96816,46,54),(0x164c73,46,58),(0x9b3ba,48,52),(0xe1715,48,54),(0xa7b43,48,57),(0x9cf84,48,58),(0x9f1a0,51,52),(0xde5cc,51,55),(0x70008,51,58),(0x265be,52,52),(0x20264f,52,56),(0x26c66,53,58),(69765,54,56),(0x20e39,55,57),(0xea7b4,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1438,![18,10,4,0,-5,-12,0,-12,-12,-16,-5,20,40]),(211,![1,13,-7,0,26,-9,-35,-23,-8,-11,40,4,-12]),(533,![2,17,32,0,-40,22,-19,-14,26,-4,-1,36,-23]),(547,![1,26,8,0,9,-11,-40,31,-1,23,-24,-5,8]),(32267,![2,4,3,0,1,3,2,-1,-4,-2,-2,-3,-2]),(445,![4,14,40,-1,-5,-12,-7,-17,-24,0,-11,39,22]),(431,![32,-2,-22,5,19,29,-13,-37,-24,-40,27,15,-16]),(346,![10,-38,14,-21,-18,-5,40,6,1,-25,-2,10,-10])]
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
theorem conclusion : AffineWireTree.Solves t12558 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12558

namespace W113Vega13.C00.N12559
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12559
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12559.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1bbb5194f29eddc675704,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x89b759ba6cbc495e5138,0x2111011000011,[.raw 2 0x3575ff5 27 0x5380a3705360a340531052e052b021f0219040e020d1917013202]⟩,⟨2,0x15a1c30765596324126c0,0x2000100111100,[.raw 2 0x3fdf55f 27 0x1320205380a3705360a340531052e052b021f0219040e020d1917]⟩,⟨2,0x4acd16d19ff69ec59e20,0x1020110101100,[.raw 2 0x1fd775f 25 0x19384b3632323230012a01290128012701260a187d15013302]⟩,⟨2,0xec267b35b74b1a2dc914,0x120101000011,[.raw 2 0x37ddff5 17 0x138021e36053301260a1d0a1a02181e0d]⟩,⟨2,0x333e21ad6ee85a7da5cc,0x1021010111100,[.raw 2 0x1f7755f 17 0x1e36053301260a1d0a1a02181e0d013802]⟩,⟨2,0x6003fe0980006d62c13c,0x1021010110100,[.raw 2 0x1f775df 23 0xf3605330531052c041d0418020d0a0f01380137013206]⟩,⟨2,0x3be58290f4439a42e800,0x121001010011,[.raw 2 0x377ddf5 25 0x1330219384b3632323230012a01290128012701260a187d15]⟩,⟨2,0x5036ce5f1f6aca167ac,0x120110101100,[.raw 2 0x37d775f 18 0x137013601340130012c0a01330132012b06]⟩,⟨2,0x857213082888c85354a8,0x210011000111,[.raw 2 0x3df5fd5 10 0x12d0201370134013206]⟩,⟨2,0x1176e12de87819338400,0x10211001111,[.raw 2 0x3df5f55 8 0x130020604013402]⟩,⟨2,0x7a10735898849c30a60,0x2010011000111,[.raw 2 0x3df5fd5 14 0x132012d012b0601370134013206]⟩,⟨2,0x11c8fee16560d7551f4c,0x10011200111,[.raw 2 0x3df5fd5 16 0x130012c012b02230801370134013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12559.length) := [(0x9641d7843b48b523b78,11,26),(0x18e4d889aa0fd0a0f0a20,13,35),(0x42e713ff73018999ae18,13,46),(0x2b710649b72f2ce659160,13,51),(0x1a4102311ab69f584e78,13,52),(0x5461a3e37150a25ebdd8,14,14),(0x3e346870a72a1d0f63a8,14,25),(0x8e3dbd22ddb3894a8eb0,14,26),(0x11b58e059c43283922e,14,39),(0x23e59c2f52153398ab10,14,50),(0x5cd1fc5acfaf51cc2f6c,15,46),(0x1d30436032a44cb0e5730,16,45),(0x1b4cd0a6af1b7889de584,16,54),(0x17a89d082a8a4e4897d2,17,39),(0x493fce526bc7385545dc,17,52),(0x9ee08ff13a653b4d7afc,18,44),(0x10bd3f0859f62d5d21864,18,46),(0x18debcd3e3c9098030098,19,35),(0x138a44ba4db568ba0b708,20,44),(0xcf960bd3dfb7bd76c68c,20,54),(0x146038bd3a89fa013e844,21,55),(0x12b6e61b0c62f49aace04,22,55),(0x1f9494485316ecc8ed800,23,54),(0x21bf19e9a4c62ae8b3a58,24,24),(0x188cb82c3e364079136e8,24,29),(0x10b9a108e598370298c08,24,32),(0x216baeed1f414f166e0,24,38),(0x8ecf9a3efbc40035a7e,24,39),(0x678181282429d7d545c,24,40),(0x5dd90ca66c6bc522998,25,25),(0x3b89b135c07342788e40,25,28),(0xbed9a53c86bba4f22068,25,29),(0x44aff3f25f049eb5a26,25,39),(0x661c81c074b6d4682a8,25,40),(0x70683478a99cceab6860,25,43),(0xbbea746fa7281ac4440,25,51),(0xaad3331d1977c4feaf730,26,35),(0x10d35c99bfe72db8870c,26,45),(0x3bd821049c23097155884,26,46),(0x20a2783936d49b45953c,26,54),(0x1f99591c0e23a816170c,26,55),(0x8fddf82723bc42c089b0,27,55),(0x5f1a60efc8bd88ca8108,27,56),(0xf8e2c7cb3cc2797c229c,28,44),(0x7fdc95f34289d373d400,29,30),(0x5d5f040c4b1fc40bc808,29,32),(0x2411809c1a818d1dac308,31,35),(0x18c9eba02b8eb6f90d2b8,31,54),(0x10d9b0e0f261e16ba5358,31,55),(0x12e8610b840bdb4d41fe4,32,46),(0x434b3d3e5c3cfcb0c5df0,33,35),(0xb2c7ecf1b7ca50031480,33,52),(0x254b0e67ef442ade2c448,33,55),(0x541bd6ea94a665c842af0,33,56),(0x30789b8f831b870a0650,35,41),(0x5143a248fa255a701594,35,42),(0xbd4500d0df518f97934,38,46),(0x10883ab1dd849c44f4c,38,52),(0x4c7633cb97420b41a626,38,54),(0x609958ae443044be988,38,55),(0x219d7f9818cf49fa889c,38,56),(0x18544f5f87db01886ab,39,43),(0x3447f99e904db880e4e,39,44),(0x8bebeacd461d4ca16ff,39,49),(0x7d34c5127e686357bc9,39,50),(0x366fa4503f3867afa8e7,39,51),(0x212975f0b84617ab218,39,54),(0x10cff82b1e5e37af55de,40,44),(0x8fd1ad0de62c77d04c,40,46),(0x4047032315d98bcf1412,40,51),(0x12961d7fab02f8e9822a,40,52),(0x19a91e21a1399ebfffe2,40,55),(0x313fa6f7073d5b17bd4,41,44),(0x35c816bbacb4ef16a262,41,54),(0x193ca76749212b14bd2a,41,55),(0x1e79ea1bbced8a743bbe,42,44),(0xe806536e24ca02b65a2,42,50),(0x25ec0f4b357ab38a882c,42,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t12559 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12559

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve12559 : AffineWireTree.Solves t12559 goal := N12559.conclusion
theorem solve12558 : AffineWireTree.Solves t12558 goal := N12558.conclusion
theorem solve12557 : AffineWireTree.Solves t12557 goal := N12557.conclusion
theorem solve12556 : AffineWireTree.Solves t12556 goal := AffineWireTree.combine t12556 l12556 goal solve12557 solve12558
theorem solve12555 : AffineWireTree.Solves t12555 goal := N12555.conclusion
theorem solve12554 : AffineWireTree.Solves t12554 goal := N12554.conclusion
theorem solve12553 : AffineWireTree.Solves t12553 goal := AffineWireTree.combine t12553 l12553 goal solve12554 solve12555
theorem solve12552 : AffineWireTree.Solves t12552 goal := AffineWireTree.combine t12552 l12552 goal solve12553 solve12556
theorem solve12551 : AffineWireTree.Solves t12551 goal := AffineWireTree.combine t12551 l12551 goal solve12552 solve12559
theorem solve12550 : AffineWireTree.Solves t12550 goal := N12550.conclusion
theorem solve12549 : AffineWireTree.Solves t12549 goal := N12549.conclusion
theorem solve12548 : AffineWireTree.Solves t12548 goal := N12548.conclusion
theorem solve12547 : AffineWireTree.Solves t12547 goal := N12547.conclusion
theorem solve12546 : AffineWireTree.Solves t12546 goal := N12546.conclusion
theorem solve12545 : AffineWireTree.Solves t12545 goal := AffineWireTree.combine t12545 l12545 goal solve12546 solve12547
theorem solve12544 : AffineWireTree.Solves t12544 goal := AffineWireTree.combine t12544 l12544 goal solve12545 solve12548
theorem solve12543 : AffineWireTree.Solves t12543 goal := AffineWireTree.combine t12543 l12543 goal solve12544 solve12549
theorem solve12542 : AffineWireTree.Solves t12542 goal := N12542.conclusion
theorem solve12541 : AffineWireTree.Solves t12541 goal := N12541.conclusion
theorem solve12540 : AffineWireTree.Solves t12540 goal := N12540.conclusion
theorem solve12539 : AffineWireTree.Solves t12539 goal := AffineWireTree.combine t12539 l12539 goal solve12540 solve12541
theorem solve12538 : AffineWireTree.Solves t12538 goal := AffineWireTree.combine t12538 l12538 goal solve12539 solve12542
theorem solve12537 : AffineWireTree.Solves t12537 goal := AffineWireTree.combine t12537 l12537 goal solve12538 solve12543
theorem solve12536 : AffineWireTree.Solves t12536 goal := N12536.conclusion
theorem solve12535 : AffineWireTree.Solves t12535 goal := N12535.conclusion
theorem solve12534 : AffineWireTree.Solves t12534 goal := AffineWireTree.combine t12534 l12534 goal solve12535 solve12536
theorem solve12533 : AffineWireTree.Solves t12533 goal := AffineWireTree.combine t12533 l12533 goal solve12534 solve12537
theorem solve12532 : AffineWireTree.Solves t12532 goal := AffineWireTree.combine t12532 l12532 goal solve12533 solve12550
theorem solve12531 : AffineWireTree.Solves t12531 goal := AffineWireTree.combine t12531 l12531 goal solve12532 solve12551
theorem solve12530 : AffineWireTree.Solves t12530 goal := N12530.conclusion
theorem solve12529 : AffineWireTree.Solves t12529 goal := N12529.conclusion
theorem solve12528 : AffineWireTree.Solves t12528 goal := N12528.conclusion
theorem solve12527 : AffineWireTree.Solves t12527 goal := AffineWireTree.combine t12527 l12527 goal solve12528 solve12529
theorem solve12526 : AffineWireTree.Solves t12526 goal := N12526.conclusion
theorem solve12525 : AffineWireTree.Solves t12525 goal := AffineWireTree.combine t12525 l12525 goal solve12526 solve12527
theorem solve12524 : AffineWireTree.Solves t12524 goal := AffineWireTree.combine t12524 l12524 goal solve12525 solve12530
theorem solve12523 : AffineWireTree.Solves t12523 goal := N12523.conclusion
theorem solve12522 : AffineWireTree.Solves t12522 goal := N12522.conclusion
theorem solve12521 : AffineWireTree.Solves t12521 goal := AffineWireTree.combine t12521 l12521 goal solve12522 solve12523
theorem solve12520 : AffineWireTree.Solves t12520 goal := AffineWireTree.combine t12520 l12520 goal solve12521 solve12524
theorem solve12519 : AffineWireTree.Solves t12519 goal := N12519.conclusion
theorem solve12518 : AffineWireTree.Solves t12518 goal := N12518.conclusion
theorem solve12517 : AffineWireTree.Solves t12517 goal := N12517.conclusion
theorem solve12516 : AffineWireTree.Solves t12516 goal := N12516.conclusion
theorem solve12515 : AffineWireTree.Solves t12515 goal := AffineWireTree.combine t12515 l12515 goal solve12516 solve12517
theorem solve12514 : AffineWireTree.Solves t12514 goal := AffineWireTree.combine t12514 l12514 goal solve12515 solve12518
theorem solve12513 : AffineWireTree.Solves t12513 goal := AffineWireTree.combine t12513 l12513 goal solve12514 solve12519
theorem solve12512 : AffineWireTree.Solves t12512 goal := N12512.conclusion
theorem solve12511 : AffineWireTree.Solves t12511 goal := N12511.conclusion
theorem solve12510 : AffineWireTree.Solves t12510 goal := N12510.conclusion
theorem solve12509 : AffineWireTree.Solves t12509 goal := N12509.conclusion
theorem solve12508 : AffineWireTree.Solves t12508 goal := AffineWireTree.combine t12508 l12508 goal solve12509 solve12510
theorem solve12507 : AffineWireTree.Solves t12507 goal := N12507.conclusion
theorem solve12506 : AffineWireTree.Solves t12506 goal := AffineWireTree.combine t12506 l12506 goal solve12507 solve12508
theorem solve12505 : AffineWireTree.Solves t12505 goal := AffineWireTree.combine t12505 l12505 goal solve12506 solve12511
theorem solve12504 : AffineWireTree.Solves t12504 goal := AffineWireTree.combine t12504 l12504 goal solve12505 solve12512
theorem solve12503 : AffineWireTree.Solves t12503 goal := AffineWireTree.combine t12503 l12503 goal solve12504 solve12513
theorem solve12502 : AffineWireTree.Solves t12502 goal := AffineWireTree.combine t12502 l12502 goal solve12503 solve12520
theorem solve12501 : AffineWireTree.Solves t12501 goal := N12501.conclusion
theorem solve12500 : AffineWireTree.Solves t12500 goal := N12500.conclusion
theorem solve12499 : AffineWireTree.Solves t12499 goal := N12499.conclusion
theorem solve12498 : AffineWireTree.Solves t12498 goal := AffineWireTree.combine t12498 l12498 goal solve12499 solve12500
theorem solve12497 : AffineWireTree.Solves t12497 goal := AffineWireTree.combine t12497 l12497 goal solve12498 solve12501
theorem solve12496 : AffineWireTree.Solves t12496 goal := N12496.conclusion
theorem solve12495 : AffineWireTree.Solves t12495 goal := AffineWireTree.combine t12495 l12495 goal solve12496 solve12497
theorem solve12494 : AffineWireTree.Solves t12494 goal := AffineWireTree.combine t12494 l12494 goal solve12495 solve12502
theorem solve12493 : AffineWireTree.Solves t12493 goal := N12493.conclusion
theorem solve12492 : AffineWireTree.Solves t12492 goal := N12492.conclusion
theorem solve12491 : AffineWireTree.Solves t12491 goal := N12491.conclusion
theorem solve12490 : AffineWireTree.Solves t12490 goal := AffineWireTree.combine t12490 l12490 goal solve12491 solve12492
theorem solve12489 : AffineWireTree.Solves t12489 goal := N12489.conclusion
theorem solve12488 : AffineWireTree.Solves t12488 goal := AffineWireTree.combine t12488 l12488 goal solve12489 solve12490
theorem solve12487 : AffineWireTree.Solves t12487 goal := N12487.conclusion
theorem solve12486 : AffineWireTree.Solves t12486 goal := N12486.conclusion
theorem solve12485 : AffineWireTree.Solves t12485 goal := N12485.conclusion
theorem solve12484 : AffineWireTree.Solves t12484 goal := AffineWireTree.combine t12484 l12484 goal solve12485 solve12486
theorem solve12483 : AffineWireTree.Solves t12483 goal := AffineWireTree.combine t12483 l12483 goal solve12484 solve12487
theorem solve12482 : AffineWireTree.Solves t12482 goal := AffineWireTree.combine t12482 l12482 goal solve12483 solve12488
theorem solve12481 : AffineWireTree.Solves t12481 goal := N12481.conclusion
theorem solve12480 : AffineWireTree.Solves t12480 goal := AffineWireTree.combine t12480 l12480 goal solve12481 solve12482
theorem solve12479 : AffineWireTree.Solves t12479 goal := AffineWireTree.combine t12479 l12479 goal solve12480 solve12493
theorem solve12478 : AffineWireTree.Solves t12478 goal := N12478.conclusion
theorem solve12477 : AffineWireTree.Solves t12477 goal := N12477.conclusion
theorem solve12476 : AffineWireTree.Solves t12476 goal := AffineWireTree.combine t12476 l12476 goal solve12477 solve12478
theorem solve12475 : AffineWireTree.Solves t12475 goal := AffineWireTree.combine t12475 l12475 goal solve12476 solve12479
theorem solve12474 : AffineWireTree.Solves t12474 goal := AffineWireTree.combine t12474 l12474 goal solve12475 solve12494
theorem solve12473 : AffineWireTree.Solves t12473 goal := AffineWireTree.combine t12473 l12473 goal solve12474 solve12531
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
    have v12105 : Valid t12105 x := by
      refine push_valid 38 t12104 ⟨l12104, false⟩ x v12104 ?_
      change 0 ≤ evalLinear l12104 x
      rw [e12104]
      exact hpos 7512 (by decide)
    have e12105 : evalLinear l12105 x = signedMass w 4921 := eval_mask w 4921 l12105 (by decide +kernel)
    have v12106 : Valid t12106 x := by
      refine push_valid 38 t12105 ⟨l12105, false⟩ x v12105 ?_
      change 0 ≤ evalLinear l12105 x
      rw [e12105]
      exact hpos 4921 (by decide)
    have e12106 : evalLinear l12106 x = signedMass w 1423 := eval_mask w 1423 l12106 (by decide +kernel)
    have v12107 : Valid t12107 x := by
      refine push_valid 38 t12106 ⟨l12106, false⟩ x v12106 ?_
      change 0 ≤ evalLinear l12106 x
      rw [e12106]
      exact hpos 1423 (by decide)
    have e12107 : evalLinear l12107 x = signedMass w 4775 := eval_mask w 4775 l12107 (by decide +kernel)
    have v12108 : Valid t12108 x := by
      refine push_valid 38 t12107 ⟨l12107, false⟩ x v12107 ?_
      change 0 ≤ evalLinear l12107 x
      rw [e12107]
      exact hpos 4775 (by decide)
    have e12108 : evalLinear l12108 x = signedMass w 4412 := eval_mask w 4412 l12108 (by decide +kernel)
    have v12109 : Valid t12109 x := by
      refine push_valid 38 t12108 ⟨l12108, false⟩ x v12108 ?_
      change 0 ≤ evalLinear l12108 x
      rw [e12108]
      exact hpos 4412 (by decide)
    have e12109 : evalLinear l12109 x = signedMass w 3667 := eval_mask w 3667 l12109 (by decide +kernel)
    have v12110 : Valid t12110 x := by
      refine push_valid 38 t12109 ⟨l12109, false⟩ x v12109 ?_
      change 0 ≤ evalLinear l12109 x
      rw [e12109]
      exact hpos 3667 (by decide)
    have e12110 : evalLinear l12110 x = signedMass w 1231 := eval_mask w 1231 l12110 (by decide +kernel)
    have v12472 : Valid t12472 x := by
      refine push_valid 38 t12110 ⟨negLinear l12110, true⟩ x v12110 ?_
      change 0 < evalLinear (negLinear l12110) x
      rw [evalLinear_neg, e12110]
      exact neg_pos.mpr (hneg 1231 (by decide))
    have e12472 : evalLinear l12472 x = signedMass w 3405 := eval_mask w 3405 l12472 (by decide +kernel)
    have v12473 : Valid t12473 x := by
      refine push_valid 38 t12472 ⟨l12472, false⟩ x v12472 ?_
      change 0 ≤ evalLinear l12472 x
      rw [e12472]
      exact hpos 3405 (by decide)
    exact solve12473 x (fun j => hw.nonneg _) (weights_mass w hw) v12473
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
