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
def t12560 := AffineClosure.negative t12472 l12472
def l12560 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t12561 := AffineClosure.positive t12560 l12560
def l12561 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t12562 := AffineClosure.positive t12561 l12561
def l12562 : Linear 13 := ![1,1,-1,1,1,-1,-1,-1,-1,1,-1,1,1]
def t12563 := AffineClosure.positive t12562 l12562
def l12563 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,1]
def t12564 := AffineClosure.positive t12563 l12563
def l12564 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1]
def t12565 := AffineClosure.positive t12564 l12564
def l12565 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t12566 := AffineClosure.positive t12565 l12565
def l12566 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12567 := AffineClosure.positive t12566 l12566
def t12568 := AffineClosure.negative t12566 l12566
def l12568 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12569 := AffineClosure.positive t12568 l12568
def t12570 := AffineClosure.negative t12568 l12568
def t12571 := AffineClosure.negative t12565 l12565
def l12571 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12572 := AffineClosure.positive t12571 l12571
def l12572 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t12573 := AffineClosure.positive t12572 l12572
def t12574 := AffineClosure.negative t12572 l12572
def t12575 := AffineClosure.negative t12571 l12571
def l12575 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12576 := AffineClosure.positive t12575 l12575
def l12576 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t12577 := AffineClosure.positive t12576 l12576
def t12578 := AffineClosure.negative t12576 l12576
def t12579 := AffineClosure.negative t12575 l12575
def t12580 := AffineClosure.negative t12564 l12564
def l12580 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12581 := AffineClosure.positive t12580 l12580
def l12581 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t12582 := AffineClosure.positive t12581 l12581
def t12583 := AffineClosure.negative t12581 l12581
def l12583 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t12584 := AffineClosure.positive t12583 l12583
def t12585 := AffineClosure.negative t12583 l12583
def l12585 : Linear 13 := ![-1,1,1,1,-1,1,-1,-1,-1,-1,1,-1,1]
def t12586 := AffineClosure.positive t12585 l12585
def t12587 := AffineClosure.negative t12585 l12585
def t12588 := AffineClosure.negative t12580 l12580
def l12588 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12589 := AffineClosure.positive t12588 l12588
def l12589 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t12590 := AffineClosure.positive t12589 l12589
def t12591 := AffineClosure.negative t12589 l12589
def t12592 := AffineClosure.negative t12588 l12588
def t12593 := AffineClosure.negative t12563 l12563
def l12593 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12594 := AffineClosure.positive t12593 l12593
def t12595 := AffineClosure.negative t12593 l12593
def l12595 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t12596 := AffineClosure.positive t12595 l12595
def l12596 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12597 := AffineClosure.positive t12596 l12596
def t12598 := AffineClosure.negative t12596 l12596
def t12599 := AffineClosure.negative t12595 l12595
def l12599 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12600 := AffineClosure.positive t12599 l12599
def t12601 := AffineClosure.negative t12599 l12599
def t12602 := AffineClosure.negative t12562 l12562
def l12602 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,1,-1]
def t12603 := AffineClosure.positive t12602 l12602
def l12603 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t12604 := AffineClosure.positive t12603 l12603
def l12604 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t12605 := AffineClosure.positive t12604 l12604
def t12606 := AffineClosure.negative t12604 l12604
def t12607 := AffineClosure.negative t12603 l12603
def l12607 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1]
def t12608 := AffineClosure.positive t12607 l12607
def t12609 := AffineClosure.negative t12607 l12607
def l12609 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t12610 := AffineClosure.positive t12609 l12609
def t12611 := AffineClosure.negative t12609 l12609
def t12612 := AffineClosure.negative t12602 l12602
def l12612 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t12613 := AffineClosure.positive t12612 l12612
def l12613 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t12614 := AffineClosure.positive t12613 l12613
def t12615 := AffineClosure.negative t12613 l12613
def t12616 := AffineClosure.negative t12612 l12612
def l12616 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12617 := AffineClosure.positive t12616 l12616
def t12618 := AffineClosure.negative t12616 l12616
def l12618 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12619 := AffineClosure.positive t12618 l12618
def l12619 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12620 := AffineClosure.positive t12619 l12619
def t12621 := AffineClosure.negative t12619 l12619
def t12622 := AffineClosure.negative t12618 l12618
def t12623 := AffineClosure.negative t12561 l12561
def t12624 := AffineClosure.negative t12560 l12560
def l12624 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t12625 := AffineClosure.positive t12624 l12624
def l12625 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t12626 := AffineClosure.positive t12625 l12625
def t12627 := AffineClosure.negative t12625 l12625
def t12628 := AffineClosure.negative t12624 l12624
def l12628 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12629 := AffineClosure.positive t12628 l12628
def l12629 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t12630 := AffineClosure.positive t12629 l12629
def l12630 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12631 := AffineClosure.positive t12630 l12630
def t12632 := AffineClosure.negative t12630 l12630
def t12633 := AffineClosure.negative t12629 l12629
def l12633 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t12634 := AffineClosure.positive t12633 l12633
def t12635 := AffineClosure.negative t12633 l12633
def l12635 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t12636 := AffineClosure.positive t12635 l12635
def t12637 := AffineClosure.negative t12635 l12635
def t12638 := AffineClosure.negative t12628 l12628
def l12638 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t12639 := AffineClosure.positive t12638 l12638
def l12639 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t12640 := AffineClosure.positive t12639 l12639
def l12640 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12641 := AffineClosure.positive t12640 l12640
def t12642 := AffineClosure.negative t12640 l12640
def t12643 := AffineClosure.negative t12639 l12639
def t12644 := AffineClosure.negative t12638 l12638
def l12644 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12645 := AffineClosure.positive t12644 l12644
def l12645 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t12646 := AffineClosure.positive t12645 l12645
def t12647 := AffineClosure.negative t12645 l12645
def t12648 := AffineClosure.negative t12644 l12644
end W113Vega13.C00

namespace W113Vega13.C00.N12567
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12567
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12567.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x47cfc74432da58a9a8,0x110011000211,[.raw 2 0x35f5ff5 27 0x12d020a3b0a39053805360f320531052c0220021d041c02181917]⟩,⟨2,0x527a7a282ab54519e0,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0xa7f744acd89916a738,0x110210001110,[.raw 2 0x35f7f57 10 0x13c02012f012c012b06]⟩,⟨2,0x4c19a4ef09f41ea048,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0x1bef199197b461a098,0x1021010000110,[.raw 2 0x1f77fd7 29 0x13b020a3a05380536053001281e241e2302210820021f041d061c2819]⟩,⟨2,0xe04f9e9476197037d0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩,⟨2,0x79f75cf8a52aa3278,0x2011011000011,[.raw 2 0x3d75ff5 27 0x12b020a3a0a390f380a340a32052e052d052c0620021f020f1e17]⟩,⟨2,0x3b552e405a0157fb90,0x2000100111100,[.raw 2 0x3fdf55f 22 0x13202323819344b2d4b2b012a022802270a0d019611]⟩,⟨2,0x41fee1909995538778,0x2000010100111,[.raw 2 0x3ff77d5 31 0x13a024b3b32393238323601962e192c012801270326141d1e1c0a1b01e119]⟩,⟨2,0x43fd8364c0ecac93f0,0x1001001110021,[.raw 2 0x1f7d5fd 35 0x4b3a01c8361934019632322f4b2c4b2b032a02270390235a1d3c190a1503a91b013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12567.length) := [(0x4724fb9e5776f7bc7c0,13,35),(0xa91c0c1d4f1221d950,13,48),(0xfb531b751ff47b77aa,16,56),(0x7ea4b57eefa7398e62,23,56),(0xdeed3daa3209e621d0,24,46),(0x39a3477caba43b650,24,48),(0x121569fba857d635c38,24,53),(0x3c439690de570bdda8,24,54),(0x1f2083cc089e7d0484,24,58),(0x10e8d99dafaf7ec0b40,24,59),(0x1d2b8e388e751cdeb0,25,48),(0x3754d171d967f28928,26,48),(0x483eea9d80986e0fc8,26,59),(0xbdc6c35443de89cfc4,26,60),(0xb28a8bbef3e3c1122c,27,58),(0x14ee4468fce5c977b30,27,59),(0x1bab6d760dd45ef560,28,52),(0x273927821110b4f9bc,28,58),(0x960b927108e9030a10,29,29),(0x2b04401e4da5ed6bf8,29,45),(0x328bb65216461e258,29,58),(0x591a801b77f75df600,30,35),(0x2f9bb1a3d2168b5962,31,56),(0x34d6d8c005810ca4308,31,59),(0x20e512d754dceedbc30,31,60),(0x2218cefe68eeb577960,32,35),(0x31b806a3167574971b0,32,36),(0x6e0c1a36ce55efbea8,32,53),(0xf014ccfb41f8051e98,32,58),(0x34c166fa1a1f4e14198,32,60),(0x6e415f282ae3dd0e6f0,34,45),(0x34c77c1e6cb9a373f4,34,58),(0x337e8d08a55ee76fe0,35,38),(0x2cf8d423fc882a6b30,35,41),(0x3a83947da946fc24560,35,44),(0x3357c0cacdf1c9e8c48,35,53),(0x377e2e71b8e913ec80,35,59),(0x7fe3086b36922b33430,36,45),(0xb7c7cb12117ae87c,40,40),(0x706e200ef0b2d99d0,40,46),(0x78c34e0cc6dff32018,40,48),(0x217585c52825a886ec,40,54),(0xcc91bcf513c16c3dc,40,59),(0xba88d2ee6490a6e7c,41,56),(0xcc1b3b749c1951851,42,56),(0x4455b206efec7f5d1c,43,44),(0x2ba4234aa60f9556634,43,45),(0x3ab3d921e94e9cc7fcf,43,56),(0x5396ae0eaa720b59ab4,44,46),(0x2da07aae1aa8cf91404,44,54),(0x330d9c8ce30c1d115b4,44,58),(0xfe2304bc5f99642f4,44,59),(0x550a5f2bdb7d3a70d00,44,60),(0x3a1e859b3d92fca8a70,45,54),(0x181793ea317d2372b44,46,51),(0x6f5ee57e73fa41a8fc,46,53),(0x11f614ab23356b8d064,46,54),(0x4d0b69e2294f222cb2,46,56),(0x205803f7489932b0e28,48,48),(0x4b5828490c50f3b7678,48,53),(0xc73281da508970f050,48,56),(0x2dff6b7341707352f18,48,58),(0xa4ec4b4c4e673f5b68,48,60),(0x4441ca1e763d88945c,49,59),(0x18caacc21c33d8d89a8,49,60),(0x134be3979455d3a8ba0,50,53),(0x210b69ef233ac1b2e4,50,54),(0x2345a6bbe2c0cf0a4a4,52,52),(0x177816d038f6f0efd94,52,57),(0xcb8366421c737faea4,53,53),(0x30f6d25c1ab684552fc,53,59),(0x729841aaa96c71327c,54,56),(0x3b2966df03e645bb344,54,60),(0x2f1f000602d4acbc68d,56,56),(0x24d404deaa7caf828db,56,58),(0x205d974a5068844f24e,56,59),(0x11148b59b052a6255b8,57,58),(0x75a917955b56f3ca0a,57,60),(0x2a5144f76feef3316e6,58,59),(0xdc436d54e6203de1c,58,60),(0x205e0278eb223f60856,59,60),(0x1d1b71755ebab07aa06,60,60)]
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
theorem conclusion : AffineWireTree.Solves t12567 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12567

namespace W113Vega13.C00.N12569
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12569
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12569.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x4c1fb3b0f49fb3fc,0x2010010000111,[.raw 2 0x3df7fd5 38 0x13d0202933802933602ac3501962e03902c0f28212702266e200a1e3c1d6e1802b6120baa1b]⟩,⟨2,0x1f1d1d36a56c6794,0x2010010001111,[.raw 2 0x3df7f55 39 0x13d02030401e13c01af3607843401fa2e058a2c06281b270226641d6e195a171e125a0e0cd91b]⟩,⟨2,0x2cf17f034bdbd364,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x23e43b63d215b1c0,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x13c02053b05380534053014220220021f061e0a071413]⟩,⟨2,0x3fea364d6f35584,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x110b027cc5b7b9a8,0x110011000211,[.raw 2 0x35f5ff5 27 0x12d020a3c0a3b1e390f38053619320a2c08200a1d061806163717]⟩,⟨2,0x12d938e70c5df818,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12569.length) := [(0xffd9f3682f4ec40,3,17),(0x5c2add697ff2f330,3,24),(0x642f44830b88fc0,3,39),(0x1926320938faa0aac,3,44),(0x1094da430aae4c38,3,54),(0x2a94ef4a6014b69f0,7,46),(0x200238764c97a5a0,7,58),(0x4f2f356a480b700,13,56),(0x4a240bdfbe454bc,14,56),(0x325518af73ace668,15,53),(0x5233b82f581c32f0,16,35),(0x656c8cf9b6f1e2d0,16,56),(0x2110e31db926929c,17,56),(0x18a73a35d819410c,19,53),(0x4c942e1a0d37d80,24,30),(0x2b24ba818a7e9a8,24,39),(0xbcda6dcb2d66c58,24,46),(0xdde60c15eba4c78,24,52),(0x965419af6dfb0650,26,53),(0x9ceb1e4acff6a41c,27,53),(0x24d3d324adda790,28,40),(0x1bebed06acad08d4,28,53),(0x1c5d8e812d1d2f40,29,29),(0x8c07aa08fc664440,29,31),(0x8e9564ac3a446ed8,29,35),(0x4a7ff9237304ab4,29,40),(0x1bf49993780c2fc8,29,48),(0x2772c12e90abc3f8,29,53),(0x212c398bf8da4e58,29,54),(0x5d713ffc88e2ad4,29,56),(0x15d7f1ad87ff48bc0,30,35),(0x99d35bd2dd651570,30,44),(0x67f05a7dacbf4cd0,30,48),(0x477301f8cc8444ec,30,57),(0x5cfe8b58cab228c0,30,59),(0x3163c654b2018be8,31,54),(0xbed53b43f1af85c0,31,57),(0x66cf372d8aca978,32,32),(0x17340e7e98c69c90,32,35),(0xcc3b9960855ce680,32,44),(0xe21f58a7b6fc88b2,32,48),(0x79fedf2b1c8bd5e0,32,56),(0x123aa5b866dea9f84,32,59),(0x7484744dd64150,33,53),(0x7812d9198a451ed0,34,34),(0x1a7c016528d64585c,34,45),(0x45bc2813a31602b4c,34,48),(0x22dddfb722bd20f40,34,59),(0x2738d277e78a10d8,35,40),(0x1e04be4383c42f8c,35,45),(0x1d62a37d19363f148,35,46),(0x161b9d923b7004b98,35,51),(0xd48eb7dc3be0118,35,59),(0xc242ccc9a37582dc,35,61),(0x61693c87b4bc1dec,36,51),(0x4393b8276bba54a,38,56),(0x9fc987c196055ca,39,44),(0x49c8437164b5ba0,39,45),(0x868b95147e659c6,39,56),(0x17251cde67c31e8e,40,48),(0x2616adb5363a306,41,53),(0xa7a9bfaea5ac0142,43,45),(0x30b49e43da5e0ef6,43,51),(0xc7319eb8e843322e,44,52),(0x2f53619e4586d95a,44,53),(0xb3e29c3260e163d6,45,46),(0x1541c287a63bb9ae1,45,48),(0x9a41ffd79341ccb4,45,61),(0x17eda50743a21420c,46,48),(0x194c83cedfab6fac,46,56),(0xdf1b6c8336c55186,47,53),(0x99e140d68065505f,48,48),(0xbc6426b82d61645d,48,53),(0x193308ded4f6c8a1f,48,59),(0x34bf85fe45ea9f6c,51,54),(0x80941c637f98585a,51,58),(0x769a5c7551590964,52,52),(0x2470831634c117f6,52,56),(0x46b8fbfaeb4a6,53,58),(0xa05f01d90070dca,56,56),(0x1cbc97ef7e2998be,56,59),(0x3b04424f7e301db8,57,57),(0x3dc3f5190b9276e,57,59),(0x16d36564e66aa46f0,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t12569 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12569

namespace W113Vega13.C00.N12570
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12570
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12570.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x89dbe2052892150df266c7799a,0x1001010200110,[.raw 2 0x1f77fd7 33 0x13d013b013a060a3a05380536053001281e241e2302210820021f041d061c2819]⟩,⟨2,0x273716b981363ecccf6fc4a57e,0x1001010100120,[.raw 2 0x1f777df 38 0x13d013b013a060a3d64381e366e30502e0128018c2401a02326201e1f0a1e381d1c1901f51b]⟩,⟨2,0x14b8d3e94ae462cd1446964e5e,0x2011011000011,[.raw 2 0x3d75ff5 27 0x12b020a3a0a390f380a340a32052e052d052c0620021f020f1e17]⟩,⟨2,0x1e4f6b3f80adda29b874feacb4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2e4571aaaada3ebea18321f48a,0x1000100111200,[.raw 2 0x1fdf57f 23 0x132020a3d053c0a3b0538192d021c041b021802161913]⟩,⟨2,0x41647645c5ac6151fc451a9e56,0x1001000111021,[.raw 2 0x1f7f57d 14 0x136022204013d013b012d022408]⟩,⟨2,0x105dabbdf1810e7bc461162da4,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩,⟨2,0x19b38d23ccc42d3b3201d3a2d4,0x1000200111100,[.raw 2 0x1fff55f 14 0x13202013d01340130012d012b0a]⟩,⟨2,0x630632b7137e1bd51ed1acc360,0x2000100111100,[.raw 2 0x3fdf55f 22 0x13202323819344b2d4b2b0129022802270a0e019611]⟩,⟨2,0x4ae9eb816753ef1f4f66e73e5e,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013d0132012b06]⟩,⟨2,0x19d152372fce42c6f0239bf8ea,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x2522f87e4cd7405a2ea7da4c80,0x1001200111001,[.raw 2 0x1f7f57d 12 0x12f02013d013b012d022408]⟩,⟨2,0x35324cacedaf25248de0b224b4,0x1101001010021,[.raw 2 0x177ddfd 18 0x138012c012b06013d013b0130022402230a]⟩,⟨2,0x1890d2c60667ffab34b7631fd6,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0x1dc25b3d8abf642ef89053c472,0x110211000110,[.raw 2 0x35f5fd7 12 0x13d013b012d022408012f02]⟩,⟨2,0x44fdfda541a1a58a71dc4ee5c,0x110112001110,[.raw 2 0x35d7f57 21 0x53d0a3b0535052e052c081f021e0a031411013c02]⟩,⟨2,0x198b9cda2e334d9b7b710ff41c,0x110110201110,[.raw 2 0x35d7f57 23 0x53d053b053805340a30052d1422081e020f1913013c02]⟩,⟨2,0x91ef54f6a1be34a7c655911c0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2f3dba36beeedad991ef36c4be,0x1010010200110,[.raw 2 0x1df7fd7 36 0x13b02240223065a3d2d3c283a05392d381e30052d192c01280e1f181c081b061801821b]⟩,⟨2,0x4a76dce764ea64b42cb9475e4,0x1110210000110,[.raw 2 0x15f7fd7 33 0x463b0a3a0a38053537340f2e1e2d052c5024141f0610040f5a19013d013c013006]⟩,⟨2,0x2b01cb3722453b5369aacddd66,0x110101011021,[.raw 2 0x35ddd7d 38 0xa3d64381e366e30502e0128018c2401a02326201e1f0a1e381d1c1901f51b013d013b013a06]⟩,⟨2,0x16ed4331173556ee7cf3539b50,0x110101010021,[.raw 2 0x35dddfd 14 0x133022404013d013b013a020308]⟩,⟨2,0x16b6e7904e9900382bc8653dfe,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x13c02053d053b053805340a30052d1422081e020f1913]⟩,⟨2,0xeaee7f602fa90ff5d37606a4a,0x1001002110001,[.raw 2 0x1f7f5fd 21 0x13c02053d0a3b0535052e052c081f021e0a031411]⟩,⟨2,0x1455c5aff8c8ea0d31992010f8,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12570.length) := [(0x51cb44ad3eb2faf8d441c6bfb0,13,45),(0x3ec467f65cfaaebf8bd7370868,13,56),(0xf4543796d170fdd17d22571660,14,35),(0x119e62eb82edf74989fa58dc44c,14,45),(0x57b2cf65df09b3e9e4be66ee78,15,48),(0x157319e0ad5d73ac9dcb45d7512,15,56),(0x8c1b985f883c532346b84525a2,15,58),(0x2c09a7a47a7a458367d90fcf78,16,32),(0x5e83f12b28efd2b7359943f5ce,16,45),(0xd80be061a6390e4d971af6f74e,17,52),(0x2ef8c432359bf9dc26e8c9634e,17,56),(0x34353b32d1960516846c5b0860,18,32),(0x481192ba94da9f4e80c2c94702,18,50),(0xb88d7354a042b3c331e4441f6e,18,60),(0x22cc08f9f9a7faa2193a017254,19,56),(0x302be2dc0a1d8031d3c6490e24,20,48),(0x2bacdf729b71452371f508283c,21,56),(0x3ad14250b73c5a594deaceccf4,22,35),(0x5fb9e785148f9202d9d95b249a,22,56),(0x1682b4dad1c349994b74441ebb4,22,58),(0x174ec47e752ff1396f1ae1278c,24,40),(0xbcb37d66d044726902828b7bc,25,29),(0x4305b5b36ef3e7b3b7502c328a,25,53),(0x839e27085ff0384f4b51aba318,25,59),(0x8b9d75172d2796bc543d92db52,25,60),(0x8a7dd5f340951f99dde1c77eb2,26,46),(0xa9a731e8c71814f01656a0bd1c,26,53),(0x3af6339cac9433b973582b5a66,26,56),(0x703118720e2fe9240686b6040a,26,58),(0x42c9663568dde7a01955ee978,27,48),(0x31e662b39373d1202b348227de,27,53),(0x775f5bf664b055ae7aa861f4e,28,40),(0xbab4e5bc721ce7d014ac355f6,29,61),(0x8f6657a01286f1787bd6838a4,30,59),(0x20ddaf328ab0aec9d210ae33c,31,32),(0xbcbe5dc0d10fa8421e53d5788a,31,48),(0x6975fd206debb488fcca4f9fc,32,40),(0x2b9cdbcb08d87c4c71ab3a4a5e,33,46),(0x3dbb3f87340fcad692eed0851a,33,56),(0x985d5658809f2df27e4e86e2ee,35,38),(0x325ea23547d35e3ec2168a096e,35,39),(0x90cdce87b34d458909499a70a,35,40),(0x5b1b1a65c155c0d0855940e2c8,36,38),(0x1d2668422ef104a67a3af57bd5,38,46),(0x4ff7b2cc6d267c490b90b75e24,38,48),(0x63de07fde4a18f2191eb899f8,38,58),(0x65bc90952a7eb072e76da0fd7,39,56),(0x397d162729668e1e60ef033c9a,39,59),(0x2c2ff4ca088885e66768b55f3,39,60),(0x23a64b7d96b7062f2f3f22d7db,39,61),(0xc3e608e2ed87501aa2071bb5,40,40),(0x6bf5a290296165f35502cd7ce,40,48),(0x3220a165bc18e8dc273b745166,40,51),(0x8d73b492a69571d2ea40459b8,40,56),(0x2af2ac67fa09a585af2311985,40,59),(0x2b472bb2fd302ac7a21c8ebc5d,40,60),(0x391aa256232ffc97195c8e307,41,45),(0xeaf6b885fa133d7208a41d94f,41,48),(0x792ff210bc084a64391ce5bdb,41,56),(0x1888f0f1791541f45989e0b2a5,41,59),(0x7ece037780b8fbf9bd1080d0d,42,44),(0x99f74964d805ea57ac884dc94,42,48),(0x3763dda0a2f2a1e02fe7432d1,42,53),(0x10305b9ce88f15b916043c6b172,44,44),(0x4a0dbf247adef9774f5699d9d1,52,61),(0x71b0b3f3891ef12609e47a8970,54,54),(0x15d406512cbe03043bf9c2f27f8,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12570 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12570

namespace W113Vega13.C00.N12573
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12573
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12573.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xef24eee27cf08f38fe820e,0x2010010000111,[.raw 2 0x3df7fd5 37 0x13c0202c53b4b3801af3602ac35643401962e16270d261e203c1d1e1801d2125a1109e21b]⟩,⟨2,0x28c5237b51de6f16b16b46,0x1010010000112,[.raw 2 0x1df7fd7 10 0x13c02013b0139013306]⟩,⟨2,0x593773e0da2441a4d2f7a2,0x1010010000211,[.raw 2 0x1df7ff5 12 0x13c0201390133012c020308]⟩,⟨2,0x5897bd80baa6ab5e05a52,0x2010010001111,[.raw 2 0x3df7f55 29 0x13c0203041936019634192e7d2c4b2b032702260a1d14191e12029315]⟩,⟨2,0x155b42a13e667284fc0db0,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201390133012d06]⟩,⟨2,0x3bcfd87dce57787f94481c,0x2000100111100,[.raw 2 0x3fdf55f 22 0x13202323819344b2d4b2b0129022802270a0e019611]⟩,⟨2,0x30ad9d52c6b372ea5b24a8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x27e66bb87f6591e530803e,0x1000110121100,[.raw 2 0x1fd775f 21 0x53d053c053b053a052e0220021e06180f11013302]⟩,⟨2,0x31b8e16d805f713f5252be,0x111011000211,[.raw 2 0x3575ff5 10 0x1390133012d06013202]⟩,⟨2,0x270a10d38a87e14362e8a4,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x12546e4151a07d2e30a9a4,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x3b60d3d1f3d8b5674fcb8c,0x1201100111000,[.raw 2 0x1f5f57f 8 0x134020304012d02]⟩,⟨2,0xc7f22a742e16dfd6a37c68,0x1001010020011,[.raw 2 0x1f77ff5 22 0x13d02012a012901280127012614214620141a01af11]⟩,⟨2,0x127a5a4511808a3efd2aba,0x2000010100111,[.raw 2 0x3ff77d5 10 0x13a0201390133012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12573.length) := [(0xaf9dc866bef8083f4571b4,13,56),(0x3b0ae28b65bccacd1658fa,13,58),(0x7a94fe67175354021e900c,14,43),(0xbd1fc8ffdbb412d8e090e,15,48),(0xeeebaa7824f1082cdf738c,16,56),(0x5e2e9090b3d54857b60e,16,57),(0x2e294818df6570fde3cc5c,17,50),(0x3dc59d56ace990deaf324e,17,52),(0x7363c429da949fce8618a,17,54),(0x4aeff04d0600365c2b1856,17,56),(0x1c6f80e47fa13e47ed5714,18,54),(0xa4f0b43f14e5a4f4418f8,18,56),(0x21bdf4d42365ea793c24320,18,59),(0x173cf3474a0a791afbad8a,19,59),(0x7b4e517f558f5ca5df2114,20,35),(0x15bed17199463d13a9c5db4,21,35),(0x1728347b9f82f3f66437cc,22,22),(0x16cb520c9de7287e439426e,22,48),(0x1da98ffe46d139079fd5fa,22,60),(0x61c92eb3339e7ba9d44488,23,52),(0x66f5638553d00588af8ba,23,53),(0x1290903bfaf1ada33e4052,23,56),(0x1bf4bf4d9489b369c39224,23,59),(0x1cf186154e7e0bd59bfecd4,23,61),(0x207b0c10b4a6aeb2d42578,24,24),(0xaf9c9d4f3894342bfce28,24,39),(0x9917abf0709deebf046488,24,50),(0x3495aa13f1f47bd78366ae,24,53),(0x2624a974419c78de72c700,25,29),(0x849c28194703214ba16580,25,54),(0x13c321bd88fbe7cc918a9e6,25,56),(0x1d67f00af117795cf380a,25,61),(0x63bed53c5575978039b842,26,53),(0x1b357ccf0809ef178e9d9a2,26,61),(0x3c964d459260d47c567e40,27,29),(0x9e1aa5bcf0ddf510bb848,27,39),(0x2b6feedb4aba5818f05bc,27,40),(0x573cce7ffa9989171f2996,27,43),(0x26db75956e5e0e024e273c,28,29),(0x4bb4adac4028ad0919acca,28,43),(0x76ac1c05bee0a8ca7117c,29,30),(0x10be474354fb38893c1ca,29,42),(0xf0b13718587681f2010632,30,43),(0x14e170ce15673655ea56f36,30,47),(0x15523899d266c58f8b22aa8,30,48),(0x2e4786f226274c67ce547e,30,55),(0x7926b1b9238eb2d02bc06,30,57),(0x750888fe8289bab5a4caa,30,60),(0x2f3166957cef86caaa4e2,31,40),(0xd53f14a8c3fb24d7d89842,31,60),(0xa0272361166dc51704c8cc,31,61),(0x65aae3268cb7651acb7b30,32,32),(0x2ad41975cdb077791c7e04,35,38),(0x3b3126c433d381d85ff33a,35,39),(0x3026dbf5983704c1618088,35,40),(0x2ce18ea3fccab4cfd1d44a,35,41),(0xe6d2a261d9496cd9060d2,35,42),(0x8fc6384293cf3e6bb3532,38,48),(0x5dcec93355a91e0b316bda,39,44),(0x4a8c63c851f6a9d335debe,39,45),(0x471dc1419f2797205f3f71,39,54),(0x278b2955034014b829f80b,39,56),(0x5ee1d8b5c94b382a469f1a,39,57),(0x16baf7589cb8cbba3bbe22,39,59),(0x14e055dac77428b66d3711,39,61),(0x1fd977d78abc0be821561e,40,43),(0xe844cf4aea1caee571f6a,40,48),(0x795b3a57031d5600b9b04,40,57),(0xa6c0a76e059b4e761c795,40,58),(0x32e2fd7ec1c3e84086c0a5,41,48),(0xd9f4691e3e11dacf3c2ee,41,57),(0x397e491fb5042f7f71f6f,41,59),(0xf4af364d1b9339111b76c,41,61),(0x3e4ff059379c18e88aab4a,42,53),(0x3f5679d933307eb55f2339,43,45),(0x1b2003c83676434c28fc7ea,45,60),(0x1ec6a84befa3ee37749a6df,46,49),(0x988a1487cde2378a29d642,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12573 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12573

namespace W113Vega13.C00.N12574
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12574
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12574.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x267a0b8a8bd28dd66702a41c,0x2010010000111,[.raw 2 0x3df7fd5 37 0x13c0202c53b4b3801af3602ac35643401962e16270d261e203c1d1e1801d2125a1109e21b]⟩,⟨2,0x2e239a3d8feb0e188d17d2c,0x1010010000211,[.raw 2 0x1df7ff5 12 0x13c0201390133012c020308]⟩,⟨2,0x16a95903befaf831d0cf0008,0x1010010000112,[.raw 2 0x1df7fd7 10 0x13c02013b0139013306]⟩,⟨2,0x1fa5576e182ec5b715d5c058,0x2000100111100,[.raw 2 0x3fdf55f 22 0x13202323819344b2d4b2b0129022802270a0e019611]⟩,⟨2,0x62c8a08849a1fecf30a394a,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201390133012d06]⟩,⟨2,0x5caeeeea08922d5f317446c,0x111011000211,[.raw 2 0x3575ff5 10 0x1390133012d06013202]⟩,⟨2,0x4141ea3282a619f34264e46,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201390133013206]⟩,⟨2,0xc62e6fbf3cc2a723275f57c,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x22373fa98882e6b1744af4c,0x210011000111,[.raw 2 0x3df5fd5 8 0x12d020134020304]⟩,⟨2,0xa4d94db566db8f798d7742,0x1000110121100,[.raw 2 0x1fd775f 21 0x53c053b053a0535052e0220021f06180f11013302]⟩,⟨2,0x4149329d87fc6f204b70aa0,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x4dc634a612bc1016c3e2700,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x14de29daac5a7b1e50b9a90a,0x1201100111000,[.raw 2 0x1f5f57f 8 0x134020304012d02]⟩,⟨2,0x80d84dae69ce9de78421c96,0x1010010200110,[.raw 2 0x1df7fd7 14 0x13d013c013506013b0139013306]⟩,⟨2,0x1202006da60014be696e0ea8,0x1101001010021,[.raw 2 0x177ddfd 14 0x138012c012b06013d0135013006]⟩,⟨2,0x5f0ffd441ef7d47ac52b56a,0x1001001011021,[.raw 2 0x1f7dd7d 14 0x13602013d013501340130012d0a]⟩,⟨2,0x1b247b736f8f70bc861b9c0c,0x1001010210011,[.raw 2 0x1f77df5 27 0x233a05381e350a3305300128081d021c061a021904183c17013d02]⟩,⟨2,0x22c7c121aa776d21c5260fc,0x110201010011,[.raw 2 0x35fddf5 21 0x193c143b0a350a2e052c0221041e0e1d2811013902]⟩,⟨2,0xcbb563fac8e3392865833a,0x2001001011011,[.raw 2 0x3f7dd75 12 0x13602013d013c0134020708]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12574.length) := [(0x352580ca6aa1ff5ef6441a0,9,39),(0x63dc2e2dc02befe4443eb91c,13,35),(0x16795ea5a4a50b04f82a810a,13,56),(0xf8c21f9558834e752879e0e,16,48),(0x4b60e8faba12dcddf4ebae54,16,56),(0x45cc6a59a74299e641defd74,18,53),(0x895ced53b8e723e3aa791d4,18,56),(0x1cda1696a447dccf39e2d072,18,59),(0x1b340709233e674fc8d0344c,19,56),(0xa81164292c4ba4ac15fb0f2,19,59),(0x494fe8cdec828ffc58272b0,20,48),(0x16f7f5e9d66c8cedb0dcf3f0,21,35),(0x584fab863745eda04f7b0e24,21,53),(0x41a16779987b11fc52aa4f0,22,35),(0x3647bd6a206d2a684d02bb2,22,43),(0x24a5b0bfcaec38bb9049ee74,22,48),(0x127c82960938e72985d1478,22,60),(0xa4d7d6a221182d325d94584,23,53),(0x5180c1524acc7a6bfb4b8d98,23,59),(0xea8ad82cb4742eaf1dbc20,24,39),(0x19c5dbb5da1957922857078a,24,46),(0x513e40dd1566b09c8d607170,24,47),(0x17858c4a22f9e4f8a7547616,24,52),(0x23df25f15ab9160cfb9144f6,24,53),(0x5a5e1a7d427dd5987125f5e,24,54),(0x147dec803931663decfcd910,25,29),(0x1718ddce42b84a26687b890,25,43),(0x1d75d805025709ccd49a0758,25,54),(0x360f911aaadafa3570df174c,25,56),(0x166f3ce705d931679ce5e9ea,26,48),(0x253b33eb1dd66ec72335c182,26,60),(0x40e3b2d1b199760af5d7e44,27,29),(0x44433843a22a3dc5eedf9c76,27,43),(0x43aab3abb62c8c9554a2fde,27,53),(0xe2e3562f811339b4f2655b0,28,29),(0x72ed0e2023bef1318f7dc62,28,43),(0x10a06ebf0d3d4d483cd53bc6,28,60),(0x87e642710bd7d1dd3acfb2c,29,44),(0x43378c27d8d7b2a03fed6cac,30,48),(0x36429c7840ddf8a250cf5de,30,60),(0x14c29058320b2982d70ebac,31,56),(0x15c17ac668a9a790b3aa792,32,60),(0x993a45e5af7faae1a425594,32,61),(0x467c9330ba13c5955fb4ee6,35,38),(0x1427534b2bed3af3189a0cfa,35,39),(0xba4bc0a8e6bfc2c2c039bba,35,40),(0x6d2d1973421d2d489b46856,35,41),(0x492a36ac7d55534247cbdc8,35,42),(0x220a48adad764a65f71f87c,38,48),(0x1063404acd9934e34f156ce3,39,44),(0xe2009957ff8b221a9ee8ff,39,45),(0x23a7d6749f4b0a425e389bb,39,48),(0x6631a36846e7e05e56e88cb,39,54),(0x4048788298b206fbd0941,39,56),(0xb37c4bac67059d2d0aa93be,39,57),(0x2569cdcc65076f627d0aa0c,40,43),(0x2e103d3c6926e0ec455a037,40,47),(0x339a72a218b6566e57665a9,40,48),(0x34d8a3086fff95eea8603c6,40,51),(0x244a0bde742eb551cd552e1,40,54),(0xaec45d1a6252714d1f2c803,41,48),(0x52b62a0b784b4535a0844ba,42,48),(0x6c68c42c36ba498dbd8328e,42,53),(0xeaf2a43e1c53ff067b55cba,44,46),(0x7069beb8a338c9f46ccbb29c,44,52),(0x244b290ffb7e24614d064dd0,45,46),(0xeca13f411b011080a314000,45,60),(0x1b733947c79820fc66719579,46,49),(0x75e2b4a11b43b5f410faebc4,47,53),(0x5ff6edeab2943e0e1b9c87fd,52,59),(0x212c0a13b9a1c0f7943b5bb,53,54),(0x789b7f0327830270e4fef103,54,56),(0x46eff9461b3fcf9b4231680b,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t12574 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12574

namespace W113Vega13.C00.N12577
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12577
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12577.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2e5a92d1487fb139649d88b1b0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x2bfc94dcbde115acdba11cd072,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0132012b06012d02]⟩,⟨2,0x1efdafba94870696fc3acdc6e0,0x1201100111000,[.raw 2 0x1f5f57f 17 0x13c013901380134012e0222030d012d02]⟩,⟨2,0x3c46a045a66691c1c0a0a7907a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13702013c02]⟩,⟨2,0x39c4375b292d801ec02860c3e0,0x1000200111100,[.raw 2 0x1fff55f 14 0x13202013c01340130012d012b0a]⟩,⟨2,0x21dca6892f5c1b40a5d3837adc,0x1001000111002,[.raw 2 0x1f7f57f 21 0x13e02193a232d0129012646240a210a1f181b7811]⟩,⟨2,0x473828451d201be2096f135d08,0x1001000211001,[.raw 2 0x1f7fd7d 26 0x13e02323719351930192d4b2c012a032901270a20321e01af15]⟩,⟨2,0x1b6e01b26b023418105a4ff4be,0x1000110121100,[.raw 2 0x1fd775f 21 0x53d053a05350532052e0220041f04180f11013302]⟩,⟨2,0x53a596fa165c451d3eb88cb36e,0x2000100111100,[.raw 2 0x3fdf55f 22 0x13202323819344b2d4b2b012a022802270a0d019611]⟩,⟨2,0x9b5e5100246de347ad4b187152,0x2001000111001,[.raw 2 0x3f7f57d 29 0x13e020a3914370a360f350a340530192e232d0f2c01272824021b2819]⟩,⟨2,0xf665561d6ae685a81d526725a,0x2011011000011,[.raw 2 0x3d75ff5 27 0x12b020a3a0a390f380a340a32052e052d052c0620021f020f1e17]⟩,⟨2,0x7a854d5b548eddf509971dff74,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c0132012d06]⟩,⟨2,0x14d68d8f70177f9d4c21ad14b0,0x110011000211,[.raw 2 0x35f5ff5 29 0x12d02193e05380f370536143205300f2c01270420061d021b0a182d19]⟩,⟨2,0x33db68fd794853bc935ab94f1c,0x110021000111,[.raw 2 0x35fdfd5 17 0x12d02013d013c013901350130012e020d]⟩,⟨2,0x1bc63f27f6d7cc7d31c6229f94,0x100102111100,[.raw 2 0x37df55f 10 0x13c0132012d06012b02]⟩,⟨2,0x5c7ee8a90bfed3e95524cffe1e,0x1001010120010,[.raw 2 0x1f777f7 23 0x135020f3e05300a2e0a2d052c02210220041b02180f13]⟩,⟨2,0x34459d91a84b563d13c1865e02,0x111001020011,[.raw 2 0x357dff5 21 0x13302053d053a05350532052e0220041f04180f11]⟩,⟨2,0x19b4c39cc03ae72967ce41e996,0x1001010101102,[.raw 2 0x1f7775f 25 0x13e0139012d06053b0a3a053505300a2e052d0220081d1411]⟩,⟨2,0x349cdf0be6d6c86c9a216702ea,0x1001001110002,[.raw 2 0x1f7d5ff 12 0x13e012c012b060130020b04]⟩,⟨2,0x44fde080505697bcca97e8107e,0x110201010011,[.raw 2 0x35fddf5 21 0x53b0a3a053505300a2e052d0220081d1411013902]⟩,⟨2,0x1475d0dfea630234466be5dcfe,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013902]⟩,⟨2,0x21e6779d1ad6507380fa2d50f8,0x1101000110002,[.raw 2 0x177f5ff 25 0x13e0134012d06053905360f30052c0a2b0420041f02191411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12577.length) := [(0xac04bd5fbb5b5e9ac057b87892,13,45),(0x38ae54e47ae58555d44d363f08,13,56),(0x49f58484a69ec0bf90b99c5e34,14,14),(0x2e5318e89a402aa564e796e000,14,43),(0x3fabf0a9921476a0b815cdbca,14,56),(0x3189d9e4d3e23afb951a2c2fa2,14,58),(0x19947c1c670c709e78541c61ba,16,48),(0x9c7ffe10fa39a4a7e257b43f08,16,56),(0x95a495adb0da41da3efb1a9758,17,52),(0xcfe2762d6cc2cca4be32486dda,18,44),(0x91da1d3b9d3b62daf6c2d176a,19,54),(0x14d9c06a53cbd40e4f1fa308f2,19,56),(0x17d7330cd4f9d76b5f04ea10322,19,62),(0x96c7e481d55bfb0a8d2061c16,22,45),(0xb998d5d28f93907321953db3ae,22,46),(0x84f983e048b3480306161f626a,22,58),(0x71e4c2bb1ff1be479a8dad6e20,23,53),(0x594ff9deb2c0ec444b12156264,24,30),(0x12fdf80b6d00fa04d81dca323c,24,44),(0x8d84c022e4ac8f5cb18d03ff0,24,52),(0x16a3e779af236fa0cf08588dec2,24,57),(0x5cec59329f2232ca09e018f948,25,29),(0x22f7f186fd95128bfd1556ab86,25,54),(0x8a4ce0667b2f803b365ea7eeaa,25,56),(0xf33dc520c2d532f72e4aeb4194,26,46),(0x17d2fddb5774223326b3bc33650,26,53),(0xc4a26e4f639e6276ba7a5444d2,26,58),(0x7539a2d2fe357490d04385ed98,27,27),(0x114579543989ceef6ecb1684e4,27,52),(0x43b0247ada222d047deeafe9c,28,46),(0x2ca9df1afa7cd1b3280a6b78b8,29,30),(0x30c5ae584ecde1666e0acf07e,29,40),(0x1988fc2f8e3762b846c97ff88,29,41),(0x17834d41f8d3b819f0314a16092,29,44),(0xde473faac2a9fe24080c5a632,30,46),(0x2405833a84685505cd41ae17b6,30,48),(0x16abf1b1edd85dac350aa3a0b22,31,46),(0x2d79100c679f92ffcf2d890c0c,31,53),(0x7c176b035b8a0d5b05c0183330,32,32),(0x2237dc17acf8df00b55469f90a,32,39),(0xa6108e5e0994f091df464823a,32,40),(0x466b4bf5819311fc7e51714f7c,33,46),(0x7977a11524c4aa420a47e42108,33,56),(0x34297e12aa18d3765e8066ade4,36,38),(0x7f7a578b5ffd51b3c999b6330,38,52),(0x2b8394a589dc0befd0c63e17cd,38,58),(0x5c986bc8656875f7edc97785,38,59),(0x1b7e2ad48f2cc77b0db9ebffbf,38,61),(0x3b1d8b0613b51be74cef23fc93,38,62),(0x1d038d8c606f0b69468c35db8,39,39),(0x198e7606f3bc148ff2ecc7ee69,39,44),(0x376947e8643cacb2d743cf28f8,39,45),(0x3d93aaeb92d14e94ac1ef34ed,39,48),(0x58ccaa063e5865fc977b16ebd5,39,53),(0x1fff0e9d396e216bad960e52f2,39,54),(0x1bbc557b0a008a620ccea73e0e,40,43),(0xb9e3ff3fa275b14fc8c40cc55,40,45),(0x178e926b61b114d1f3866e879d,40,46),(0x299c447c3ce35187df3da28eeb,40,53),(0xb942d472d1db0a0845fa8181,40,61),(0x2579c2f922cec087e8e5a3fac1,41,48),(0x195a4419e90d9b8c33d2adb2e0,41,51),(0x22dc6c359634d10c4ded27e10e,41,53),(0x48e3b881b82ff6f875af5f8e9,41,60),(0x419f072d29c3a00023924c830,41,62),(0x727201102297c15b580d63eb1,42,53),(0x1102d8cdf06b76f7327a37c928,42,55),(0x16724359689dcb7b1327866c07e,46,56),(0x3b93854b43f60efdb044691fab,54,54),(0xd792920daa848c47436c6aa911,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12577 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12577

namespace W113Vega13.C00.N12578
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12578
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12578.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x22b61d267e43355acdd00dc2c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13702013c02]⟩,⟨2,0x1f540d971f7a562641dcd63f4,0x1001200111001,[.raw 2 0x1f7f57d 6 0x12f02013e02]⟩,⟨2,0x12bf760b65dddd3ed0452b8b8,0x1201100111000,[.raw 2 0x1f5f57f 17 0x13c013901380134012e0222030d012d02]⟩,⟨2,0x87f916880ca55897cd361c168,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13d02013e020304]⟩,⟨2,0x217039f2774ba6323b9542c6e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c0132012d06]⟩,⟨2,0x2fb46316501dc513e0a9a64a8,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013c0132012b06]⟩,⟨2,0x918d81573ade193c1f82bdf0,0x1001010120001,[.raw 2 0x1f777fd 29 0x13d02413e23380a37233614350a30052e0e212220021d041806146419]⟩,⟨2,0x29b0e9f221bc370cf9baa44f0,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13702013c0132012d06]⟩,⟨2,0x51bb99d2c570dd26fb23b02b0,0x2000100111100,[.raw 2 0x3fdf55f 22 0x13202323819344b2d4b2b012a022802270a0d019611]⟩,⟨2,0x2207e036a212fc55c061fccd2,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x442ece2a3e3339a8343d9fd4,0x100102111100,[.raw 2 0x37df55f 10 0x13c0132012d06012b02]⟩,⟨2,0x841b8f01892ac8b3e8b88bd8,0x102101111000,[.raw 2 0x37dd57f 6 0x13c02013702]⟩,⟨2,0x3fefc70ffbaf812ab68868a0a,0x1000010200111,[.raw 2 0x1ff7fd5 8 0x13a02013c020a04]⟩,⟨2,0x161a62ed249faca0b3156396a,0x111001020011,[.raw 2 0x357dff5 21 0x13302053d053a05350532052e0220041f04180f11]⟩,⟨2,0x16c55be2bdbd063ad0369ad34,0x1001001011021,[.raw 2 0x1f7dd7d 8 0x13602013e022204]⟩,⟨2,0x239088b8df89236cd45d265b6,0x110201010011,[.raw 2 0x35fddf5 21 0x53b0a3a053505300a2e052d0220081d1411013902]⟩,⟨2,0xaddce332e7d00137df971420,0x112001010011,[.raw 2 0x35fddf5 6 0x13302013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12578.length) := [(0x8718cffc9b1144482bf49185a,13,43),(0x8774cbffcb5ad977bd35f4a42,13,56),(0xccd2028edb419c4cc5b0ab62e,13,58),(0x11a1a7305b4441a6fb2094092,14,43),(0x3e9e4dd50e53f9243bd7ea6fe,14,55),(0x418ba5bddf161f3e77ccc8876,14,56),(0x249f1e1e26a0cbe9bcfd49516,15,56),(0x319d38d67a1dbdfffb468beb4,16,56),(0x1c5efbc07db248a9004d9bb1c,16,58),(0x3645e6c75e5a74624a8087e90,17,52),(0x610646aebbbf7f0708a7a0cfe,18,46),(0x449974e1d5c17eff7cdcf43d2,18,53),(0x7603b0826f36542f436742060,18,54),(0x6cc1b6921dff0514ab5d3a3fc,18,56),(0x151d2b34e380c155839321cc2,19,56),(0x214d74f3016ec841996c0ee06,20,58),(0x3c235216a400685928e7ca10a,21,53),(0xd380873b83442184947c0024,22,45),(0x2eb2a872b1130e4aeb5848d02,22,46),(0x245f750f2243f28fe2d769028,22,53),(0x4a2fcb955240a6c95ca7daed0,22,56),(0x30a73b9cc2fe9e2f9e7cd0052,23,60),(0xac7d749898f8743e6e9dda980,24,47),(0x50f6f052f42fb3ef20365bc0e,24,52),(0x591c4ee0bc58895fd1fefcc4c,24,57),(0x19bcd07a5c12af5441b05fd18,24,58),(0x5d84cf7ca9bcfe20c3621a980,25,52),(0x393f8b30f98e6a280e1fb39bc,25,53),(0x6e3a5a1451b1867232c32c2a,25,54),(0xbafa4be9dcc01e22756cd3414,26,43),(0x3b872b4a6296a1869e281f20a,26,46),(0x1257f6f748e29a9831c25b8f6,26,52),(0x2fe0fde5dc9443b40ae5e7b60,26,56),(0xa0e34a77452404a13e8663b72,26,58),(0x3d1c2bbd8a600d87396db71de,27,43),(0x31661923f92cee664adb5b784,28,29),(0xb4a3bfeeb548da60b48cfd21a,28,46),(0xd34b831b01fb764690f0a0fe8,28,53),(0xb823554e9dc18affd3dfeb48,29,29),(0x38844588b35c7358272cc9c34,29,59),(0x79f9900be8e4567960673beec,29,61),(0x3a8d40a4e85c10475cfd4f058,30,48),(0x29eddb4a7352e900c5e78eae,31,46),(0x21658c059b738ed2bfe998ec2,31,48),(0x10efa44ae9814fba8e27076a8,32,32),(0x97898e19c77c2cbfeba3712e,32,39),(0x2e04aa1bf33c98b58cbb1773c,32,46),(0x3aad34884c0125928a70984,33,34),(0xc0a920025f6cfc8fd87cf9da,33,56),(0xd1757cc56ce68cf9c6552683e,33,58),(0x26e82de86ce5a14e5bf2fa656,35,38),(0x6eb740ed0d0fd0c83f24c832,35,39),(0x147b508918988085bf0d6d7a6,35,41),(0x170149ba3b07811c88598c533,38,61),(0x14e62f25a1504455c939a80d,39,39),(0xeaab79eae1eef317450d2872,39,44),(0xc24e98f1a48ee09d56f74e99,39,45),(0x3d72efedfaf2d3f5a4b27525,39,57),(0x615f13cf2668d7dfe87d59f6,39,58),(0x5e05ed80b73e3bddba129265,39,60),(0xf01f1dcb4c78b28a81c6913,40,43),(0x1462febf3c06a236fc4a8ebac,40,45),(0x5738c61535900a614e073c9f,40,46),(0x13342b53a186c1adca36ccdec,40,48),(0x4e9d8557cec817152aa1da18,40,54),(0x69e44ef58e7670a1f4eef09,40,60),(0x1001de41ea54b0fb8658e02f6,40,61),(0x5e6c6b5be9eff5d706bd98d1,42,45),(0x1150f73adca54ca6787ad87a4,42,48),(0x105396c6ad1b9302c0ea514319,44,52),(0x1883576edb56c587cd3de01f5,45,55),(0x6dd06c71d9cb8116c35a82b7d,46,59),(0x7d373044aac31bd9c93fadf08,47,53),(0x91d8ac3e49540599e55028362,53,58),(0xfc0f40e9b86587c3dd2e7de,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12578 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12578

namespace W113Vega13.C00.N12579
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12579
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12579.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6b88191e2925048fbb873a66,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x77bf83aea6013a3683ab784,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201390133012d06]⟩,⟨2,0x5de68eae37e3c2916c49ea64,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13702013c02]⟩,⟨2,0x1201ce6a69725c3f4669c27e,0x1000200111100,[.raw 2 0x1fff55f 14 0x13202013c01340130012d012b0a]⟩,⟨2,0x9db442d3e7b79d4aa359cbce,0x2000100111100,[.raw 2 0x3fdf55f 22 0x13202323819344b2d4b2b0129022802270a0e019611]⟩,⟨2,0x2d8eeb87e0ffae1accb59fbe,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x6641fc64370a8be4c3a5638c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩,⟨2,0xc1d478d123f3436978dc402,0x1000110121100,[.raw 2 0x1fd775f 21 0x53b0a3a053505300a2e052d022008181411013302]⟩,⟨2,0xd3fd9596ba8d5038e9cc836,0x110101001120,[.raw 2 0x35ddf5f 27 0x13d02233a05381e350a3305300128081d021c061a021904183c17]⟩,⟨2,0x7ab4ad4d771dcce95b78651a,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013c0132012b06]⟩,⟨2,0xe22c29d5cbbfd866393038d0,0x1001010110021,[.raw 2 0x1f775fd 27 0x233a05381e350a3305300128081d021c061a021904183c17013d02]⟩,⟨2,0x145c957358ce2e973fd22562,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0132012b06012d02]⟩,⟨2,0x420d9c9f2908da8d90a1e75c,0x111001020011,[.raw 2 0x357dff5 21 0x13302053b0a3a053505300a2e052d022008181411]⟩,⟨2,0x1d4249b60da114d3162bd8fe,0x111001010021,[.raw 2 0x357ddfd 19 0x13302023d013b023a023902350130012e030f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12579.length) := [(0xdf87be4fbaf6209066f1c0,4,40),(0xc2bc5b1d57058126631c00c,13,34),(0x1fb9b7f731e3425387f8c9118,13,35),(0x4293ceab11f8cd600aea8462,13,43),(0xab04df51b48a2d2d9f3074c8,13,56),(0xe9eeccf3a7bc2f8155dbf61a,13,58),(0x1471115defb46c71aa6763a0,14,43),(0xb27660bbbbf000bea304710e,14,56),(0x962bad648078abea95c28190,15,34),(0x25644f4d61b3bc51492aa0f2,15,58),(0x813234889faaea26b2b63e0a,16,45),(0x48e636e5fabec5ded2d1b9ac,16,56),(0x18447dbef5269622aa6b7cdc,17,46),(0xbb54a9488348448c1b1b97ca,17,56),(0x2c17649ecdc36882d9a5672e,18,46),(0xa36d7d097876277669e64500,18,60),(0x28330848cdf8053a0a27441a,19,56),(0x5238e036ce0a1f26a567fe2,22,56),(0x4bbef4934472687cfbe6bffc,23,60),(0x7edfda9bab04e957c05d918,24,40),(0x1dff5264e03905752093ca8c,24,47),(0x1239423bd7b40b2604c2cd814,24,52),(0x1b117e046e8911f7d7fa387c,24,53),(0x89e2202e748930d7b4168490,24,57),(0x5a92c081c75e9ffc31d5dfe,25,40),(0x140956a7987889e626491c62c,25,52),(0x145e5f4f7f908ced31a1e1130,25,53),(0x20a4fd16a8351995d64bc114c,26,34),(0x2250752d083560af68e05fe8c,26,43),(0x1038792ed8db189b665b415ea,26,48),(0x2494b1c261697f1f163f9902,26,52),(0x4cb5cef35dd7a0bde973dc2c,26,56),(0x1c9fee00008f17b79940b8eba,26,58),(0xdbf9e370021955a7184295a0,27,43),(0x15981896ff21586f3f9a07372,27,48),(0x796b40bddfe44520cbfa5248,28,46),(0x991f9a8299727307da8d7336,28,48),(0x2dd6199c2776fe86f4c919992,28,53),(0x459ffd683891bc04c12698b8,29,29),(0x4f93ff63eda5453838cfb158,29,53),(0x4e228af485886994fa924dec,29,59),(0x89f246833f59b2e814d7e36,31,52),(0x4c865aa4206e35f57632818,32,40),(0x28879f69c4dfb0cc9ac5894a,32,58),(0x88a72ef101613d1ace867b0c,33,34),(0x27ecf9144deddc91afbf7018,33,48),(0x156fbd157e11badcb6661216,33,52),(0x3b4faa98ea45c66be62d5dae,33,56),(0x33062e721235fbc1d96f8304,35,38),(0x52b450383bf4364b40873620,35,41),(0x27e00bee35f5702f322f347,38,43),(0x324faadbe46d5d2538f3b0a,38,52),(0x411e21891f35c54be8c252b5,38,58),(0x4366193ec6394d5eb2b2edf,39,44),(0x24cb2447d2fd530c0ee8b1df,39,45),(0x117c9453d5a990f8a04688ee,39,54),(0x41b7987980067747dd3aecf,39,56),(0x2a8afd78cfc960786f644a03,39,57),(0x78053a9eadea8e0e826d9bc,39,59),(0x10a1aca6edcae7380f2395a5,39,60),(0xc14aa166b8654f2530bbe82,39,61),(0x223b7b8c1fc02d76b2da6fd,40,40),(0x21625c906f45e6f50fe83805,40,45),(0x2edda60ec105583b56cb518f,40,48),(0x1262beffa952dab0c45c7757,40,50),(0x441b5722643a84cf1f7277da,40,51),(0x1886f2ecf656949d2831117e,40,54),(0x5b48b415b85d13758320,40,59),(0xb66671b39043cd834f0ce16,41,48),(0x59b34bc3da290421c97096d,41,58),(0x718b8ef8d3b0e08861ad21d,42,45),(0x2166fa55228f15495b1e2ed5e,43,45),(0x9a7a7b7348232d513dc32f69,44,52),(0x122183be2d8151dbe61c08bed,47,53),(0x29fd3578543eb241d9fe3b6b7,47,59),(0xb58451d0cc6477f8e857620,52,60),(0x1841c42bc41c2c1540fe84378,54,54),(0x2b632576fd9f050fa144b9d4,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12579 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12579

namespace W113Vega13.C00.N12582
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12582
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12582.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xc6e4e0490275f6577010f92,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x2c1c8acc9bf438c9c812452,0x210011000111,[.raw 2 0x3df5fd5 8 0x12d020134020304]⟩,⟨2,0xb22ef6c57014fcd262043fa,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201390133012d06]⟩,⟨2,0xce99d11fb7b50a0fb90ec20,0x1021010000111,[.raw 2 0x1f77fd5 10 0x13702013a0224022306]⟩,⟨2,0xb8291a14b3e7ab1b1fd96aa,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x14d5a2bf2c40989c61937206,0x110210001110,[.raw 2 0x35f7f57 10 0x13b02012f012c012b06]⟩,⟨2,0x38f4f6becb8d3c1222e8886,0x1001010100211,[.raw 2 0x1f777f5 10 0x13102013a0132012d06]⟩,⟨2,0xaa0bba0a39678c91ce3e73a,0x1001010120011,[.raw 2 0x1f777f5 12 0x135020004013a0132012d06]⟩,⟨2,0x55a2109f727c7ec7ad9b7e,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩,⟨2,0x6ff99930365c2c169222092,0x2000100111100,[.raw 2 0x3fdf55f 22 0x13202323819344b2d4b2b012a022802270a0d019611]⟩,⟨2,0x1d1de55821828c8e9a01fb6,0x120100111100,[.raw 2 0x37df55f 12 0x13a0132012d022208012b02]⟩,⟨2,0x19a5cefdb35b1e8a9a2e1f8,0x110110001120,[.raw 2 0x35d7f5f 27 0x13b020539143605340a320a310a2c0f2b14243223081d02192317]⟩,⟨2,0x35e844cf917e2a24093b422,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013a0132012d022208]⟩,⟨2,0x963a2d0cc06f63083f9600e,0x1020010100110,[.raw 2 0x1ff77d7 12 0x13c0224022306013a020004]⟩,⟨2,0x85046116adc2a5d79a4b850,0x1001001110021,[.raw 2 0x1f7d5fd 27 0x539143605340a320a310a2c0f2b14243223081d02192317013b02]⟩,⟨2,0x691d462559683a9951d9356,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12582.length) := [(0x4e4e679cc94207d6afe91c6,13,56),(0x113109063265cdb4dba2ba4c,14,35),(0x2addb2e9982e9cdfa9aeb726,14,56),(0x3780ac2c947b31df12c14da0,14,60),(0x14f5491a18f5de44c13150b4,15,35),(0x27b4ee1947618fe2b02bf7d2,15,50),(0x718a58c41afb36081da1cfe,15,60),(0x24d45ddd7de4179a57257868,16,35),(0x22238612415fd9fee7fdaf36,16,45),(0x2d2c67c007022407fb8e5952,16,56),(0x198660754a02466d96aa15ac,16,60),(0x12cdd1e5af12e6bc64684a,17,56),(0x30d525ef8ff5ae037f056f0,19,35),(0x105cc1c608bf3030d2cfec6c,19,52),(0x97413b1827b2fd4b186678,19,60),(0x5cf45271938c2d501bb2156,20,52),(0xa090935bd0dcd454260cce8,21,56),(0x220da8bc042eb7bcfe07028,23,35),(0xe2dc7d65be8d056fe8b8df2,23,60),(0x1ce058cef1430ad55212f0a8,24,36),(0x11593e43f0441fb1619fdbe0,24,43),(0xdc86a1ae2139209a35b0ec,24,46),(0x17528768d043f1f524a99c0e,24,53),(0x46090b572b5443a55d6334,24,59),(0x10a9454f290d63040345b930,25,34),(0x3a0c504842b14d7a91f63728,25,35),(0x3bc98650f31c074bb576fbda,25,48),(0x1a26ae8a2c0f0678ab8e6b86,25,56),(0x23bdeb3db3f4a078a1692554,25,60),(0x1b3340ad1cb8cfa13a718dd0,26,36),(0xb5210bccc36c09b2fa73e66,26,56),(0xd96147cf129e8c0a7a01a86,26,60),(0x1f93acfe89dfed01ab8594b0,28,36),(0x3b75ce1589775e9eaa7d40,28,52),(0x1dc2315d40cbc360d0be40,28,53),(0x29a5da3563586c8866dac00,29,29),(0x58fc2a800f292b809bb17d6,29,45),(0x2c03d08ab4fbf28c5b683c4,29,52),(0x5e4e7dffec3e7d5fdb2dc04,31,34),(0x1cb97987177157e26f455750,31,60),(0x37b893cbc8507c49a16cbcc0,32,36),(0xb3f05ed109fb7a012ca13c,32,46),(0x72c2cc19d3a1e81425c9e16,32,52),(0x9bd884c0035647f872453ec,33,56),(0x36b2296bcaac397fcfbad10,33,60),(0x17836970305f24065a801e6,34,39),(0x1466caa35950e76e6df93b40,35,38),(0x5f40918f7a7918c481586f4,35,41),(0xd5f89ca44f687c349a80f8,35,42),(0x286be8a1ad911eb5f9d7386,36,38),(0x37d54f0168bceb824b05c93,38,48),(0x8ba62a0c7f44e26383b58d,38,50),(0x1c40e59bbe9f5dfb51120f2,39,44),(0x19d72691538ca042d68664f,39,60),(0x1703c7f4f882d16aa68f59,40,40),(0x4203674271dc4335a179930,40,47),(0x5798142c07579b37fb69c15,40,48),(0x8a9d6769851e9872ebb6db,40,50),(0x1b984a14114c826fbd2e89b,40,53),(0x40ae60f160ef5961ac34690,40,54),(0x69e153f2a6033f772701cc,40,58),(0x12c95dd94ab4640432ab4ee,41,60),(0x197294e7fc45dc73b3ec2bd,42,60),(0x528e7bd0a5574463027a1754,43,45),(0x26f76a76f75d49ee1df1364c,44,46),(0x18647c51823d3aec16002868,45,45),(0x2758e4ad77dbd8b4c25f5225,45,46),(0x321ba1013973aa12d73916a2,48,53),(0xba55fe79141a9bb0cd1a700e,48,59),(0x1769a8e2ad69d6cc2d53b4f4,50,56),(0x2f145984dd19f5a129e8f64c,53,53),(0x3599efee37bc79174e87bba,53,58),(0x1e535d139d38a842a8f3197f,54,56),(0x380d200aca0b5a4441643f2d,57,57),(0x294ceef4156c7b848778cbfe,58,58),(0x1caf3bb645cc1b4e8afc6ec1,59,59)]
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
theorem conclusion : AffineWireTree.Solves t12582 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12582

namespace W113Vega13.C00.N12584
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12584.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xfcfaf4ae696d4cb06a9c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201390133012d06]⟩,⟨2,0xd5e46caa24760fcdbfa2,0x1000100121100,[.raw 2 0x1fdf75f 29 0x13202053c1e3b0f3a053819355a330a30462d0228021b0e1912186e19]⟩,⟨2,0x1e7d91e1e14c00406cde8,0x2000100111100,[.raw 2 0x3fdf55f 22 0x13202323819344b2d4b2b0129022802270a0e019611]⟩,⟨2,0x13508ce8d2b34dd5f0912,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x15b57155fdfce9d59c63c,0x1001010200111,[.raw 2 0x1f77fd5 10 0x13102013a0224022306]⟩,⟨2,0x8fd432566d6f3056543a,0x1021010000111,[.raw 2 0x1f77fd5 10 0x13702013a0224022306]⟩,⟨2,0x28543ff014fee610fb76e,0x1011010000211,[.raw 2 0x1d77ff5 27 0x13702053d0a3c0a3b053a0f3905380f36232c14230620041f3217]⟩,⟨2,0xb7a352aa8d26df4e6306,0x1001010100211,[.raw 2 0x1f777f5 10 0x13102013a0132012d06]⟩,⟨2,0x26d49e724dab948dc5b2c,0x110210001110,[.raw 2 0x35f7f57 10 0x13b02012f012c012b06]⟩,⟨2,0x44e395ac5517ccd55b2e,0x1001010120011,[.raw 2 0x1f777f5 43 0x2ac3d01af38323701af35643401fa3101e130322d0329072803c222781d01c819079d1b013a0132012d06]⟩,⟨2,0xb26db005ef48f9b13858,0x100101111002,[.raw 2 0x37dd57f 6 0x13c02013702]⟩,⟨2,0x4923d4f1eb303c6d3f70,0x110110001120,[.raw 2 0x35d7f5f 27 0x13b020539143605340a320a310a2c0f2b14243223081d02192317]⟩,⟨2,0x26f350e8da84337344972,0x1001001110021,[.raw 2 0x1f7d5fd 27 0x539143605340a320a310a2c0f2b14243223081d02192317013b02]⟩,⟨2,0xe772117d80cd7c0c21b2,0x110101020011,[.raw 2 0x35ddff5 12 0x133022404013d0139013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12584.length) := [(0x43ea26028ef716af2d378,13,35),(0x208210aceabf50f07030,15,50),(0x7e343bde35eb7da06034a,16,61),(0x760a60614844449fc348,17,52),(0xd138c051a41a7f89d118,18,61),(0x11742a787cb8763167d18,20,34),(0x3b212b76d565689a6aa54,20,35),(0xba18713e4281afe59bf6,21,61),(0x18c03fad08cc787b2420,22,56),(0xebdabe1559326567d096,22,61),(0x4feb06adbb2fbafc4326a,24,43),(0x2ea30e1411abeaba21790,24,53),(0x42d7b43021ad1d10006a4,25,56),(0x86670ce2037a070ab7c76,25,61),(0xc7af72c7a0a2764db99a2,27,43),(0x457eba86f7f0651ee4afe,28,43),(0x61d5919c83e2ecad06a2a,28,52),(0x37bb0136e9b8526991ba8,28,53),(0x5c23827e9a045e2738118,29,35),(0xe2aa15a5749806b4ab288,29,36),(0x107f9f40af379bd551280,29,46),(0x7bb97ca0cecc8e2829f5a,29,53),(0x23ae2d58c319a5d19f938,32,50),(0x18dc236c0bf96387dc54a,32,52),(0x7bd204841b46712baa94,34,53),(0xac545b6a5387618c8036,34,54),(0x53792c3d3467fbf80cc2,35,38),(0x50caa1544297cd509150,35,40),(0x18af1c22f4a1b36e21914,35,41),(0x1e47cfb358c4737639180,35,46),(0x7fb8560741fd8f63bad98,36,44),(0x9b3833e20eff2fb1dbe74,36,51),(0xfb87881661e3e51b91790,36,55),(0x3009e40749c0d5322c8d,39,44),(0x1e116d39d89684202e29,39,55),(0x6ed355a320620c2d2ec6,39,59),(0xfddc9dca28cd409cdb7c,40,48),(0x107718241240750b546a,40,50),(0xfa823d4a29b51c64997,40,54),(0x2ad320954292b0f8e121,40,56),(0x115577a72451bc1b0d93,40,58),(0x93e9c8df7aecc9c1feaa,40,61),(0xa0bf2ed7c68c2a3b64d,41,56),(0xee4a04cb7a1afbf17e21,42,56),(0x13f1ccb00c6d4fc820db,42,61),(0xaf763083b9a806e071c5,43,44),(0x115ae15507fa4298110baa,43,51),(0x5bf28fb6ef2e8f489d3cf,43,56),(0xcec3c1623248e2c4bf887,44,50),(0x129e3b06eb6ac3c0c76d8,44,52),(0x2659782bf2f2f5a1a684c,44,53),(0xcadd3fb37f2a0797ce1ec,44,59),(0xc4c355ca0134daf98ef5,45,54),(0x5c12ed70cbc1812cd9e6f,45,56),(0x1f4e82fbe6ed88ca5a37f,46,51),(0x4ed56775f823c82304f75,46,58),(0x8bd6fc0b429c74fdd4902,46,61),(0x8876be88f5643976985ad,47,47),(0x7de9d2e1d68d58f71cd01,48,48),(0x304e6c859f2f3378c82b3,48,53),(0x13b781c641ca7058db618,48,56),(0x38af830bc539d7cf4da45,48,57),(0x15d88d2c82cc31e1a1982,50,52),(0x3c2d4819689eea8fcfe44,50,59),(0xabaeb59551e4bed2db67e,50,60),(0x33453b48648d7455fae3f,52,54),(0x85436bbc5358c69c106a8,52,57),(0x646b2fe6f8c8e9a5f8011,53,57),(0xe654905e7308a6acf387e,54,59),(0x100b172d4bbb7e1507a329,54,61),(0xf335439948dbba3c90eea,55,56),(0x183ae05168d525da9b0a1,55,60),(0xe6f5f56b32618b890e97a,56,56),(0x42cfec1bdbfcc7bc7ac3e,57,57),(0x33e5c941a042e309175e5,58,58),(0x1fc59769299fe1e40ebc01,58,60),(0x13b144b463b302276e21c7,59,59),(0x144b179c4bdb27e66426,60,61)]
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
theorem conclusion : AffineWireTree.Solves t12584 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12584

namespace W113Vega13.C00.N12586
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12586
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12586.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2c5afed34db8fcc3283b0d15a,0x110011000211,[.raw 2 0x35f5ff5 29 0x12d020a3e053a0a3905380a3705360532052f0f2c021d021c06181e19]⟩,⟨2,0x527f1f5ea419768de0d8f5d0a,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x366526413ad2dd27f6848ea22,0x1000100121100,[.raw 2 0x1fdf75f 29 0x13202053c0f3a053837355a330a30462d02280c1f021b021912186e19]⟩,⟨2,0xe08bfa73367e15340310c15c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x3de86c2ee4ec931b32f30af3e,0x2000100111100,[.raw 2 0x3fdf55f 22 0x13202323819344b2d4b2b012a022802270a0d019611]⟩,⟨2,0x18d6d024e766e7fa330643be0,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013d020704]⟩,⟨2,0x946f7abc7df9dc459a2c2206,0x120100111100,[.raw 2 0x37df55f 12 0x13a0132012d022208012b02]⟩,⟨2,0xc0cfb65ddcd93dd02fadd994,0x110101021100,[.raw 2 0x35ddf5f 14 0x13a0132012d06013c0137013506]⟩,⟨2,0x48bda49fc62252f878251cc2,0x1001010111020,[.raw 2 0x1f7757f 12 0x135020304013d0132012d06]⟩,⟨2,0x1460eb76f6b4b16ddc8a464fc,0x1021010000111,[.raw 2 0x1f77fd5 10 0x13702013a0224022306]⟩,⟨2,0x358feea1878a112616bb64f6c,0x1201100111000,[.raw 2 0x1f5f57f 41 0x2f73e04d83c01963b02f73a01c83905bc38193508cc340e281027322301962201d2180fe91b012d02]⟩,⟨2,0x1206582a63f9900ac608497da,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12f02013b012c012b06]⟩,⟨2,0x3a3aa7edff5659ee95b9c12e4,0x110210001110,[.raw 2 0x35f7f57 10 0x13b02012f012c012b06]⟩,⟨2,0x2b0fbbe18cb28ff9400b803d6,0x1001010200111,[.raw 2 0x1f77fd5 10 0x13102013a0224022306]⟩,⟨2,0x2575655c5b80d35df6917b100,0x1001010120011,[.raw 2 0x1f777f5 14 0x13c0137013506013a0132012d06]⟩,⟨2,0x7e5a6034d3abcabe59c3c862,0x110110001120,[.raw 2 0x35d7f5f 23 0x13b020a3e053d053705360533052f0a2c081902121913]⟩,⟨2,0x36a78434ae1f48f31815d084,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x4abe0d95a66db96fa3aada98,0x1001000111021,[.raw 2 0x1f7f57d 12 0x136022204013b012c012b06]⟩,⟨2,0xc2df59506c820110c76ef2d0,0x1001001110021,[.raw 2 0x1f7d5fd 23 0xa3e053d053705360533052f0a2c081902121913013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12586.length) := [(0x56967eacccb49b25d19534c8a,13,56),(0x1c9a3757ae9b4da3a087cf672,13,62),(0x33accd43e01bd75b42f6c4c9e,14,45),(0x5814f7db09aa1048004da7ece,14,56),(0x7b5b107ba60dadbdf6d08f0e0,14,62),(0x8d7bcb04988e3aa01bb52df4,15,48),(0x4e520ea8c36cc247bb1c41898,15,62),(0x1eeff937825e05245211e3ea2,16,48),(0x36fe84b42a7392ae9b5181972,16,56),(0xb1ec8a91ac961379ae686c31c,17,52),(0xc3305d94a739c1212d4695764,17,62),(0x4fdff24702e0c8857f865e542,19,56),(0x352d6442699d4903d63697bda,20,53),(0x10f682262a46548425401b72a,22,45),(0x30eabb0e118a5ca0b6eaa93c0,22,56),(0x13c2f50f05f6a329a25b977e70,24,34),(0xdeea90c35baae0217f57db1e,24,40),(0x27ff74149c7f74318eef958f4,24,52),(0xaa70f7b0bea1185dc013da760,24,53),(0x3070805b50ba46c74e2e49ce8,24,57),(0xb4165845dbed35362a55c5f86,24,59),(0x4c13d8992c47c590e65a4e76e,25,53),(0x59bfdd779bdda8a63708cd0ca,25,56),(0xed639a84523f676781610ede,25,58),(0x4828891196424e3c271b6f788,26,48),(0x419d79af9cf462fe89e023b4e,26,53),(0x25a35f3f793624a971c04d604,26,56),(0x6908d19b72ed83c40f665d96,26,59),(0xad6d4f8cf85efc99a04d35cb4,26,62),(0x2ba906e4f640cd53bf0f78d5c,28,36),(0x5b3ac177338f30b97994aee82,28,52),(0x549e8c2a187995d9438429776,29,53),(0x16bd98d351e9dcb00486ed3da,29,59),(0xf6ab496ba4d7fa45fffa6e0,29,60),(0x43b485823cb62c45238acd976,29,61),(0xe482bff3a89cfb1564cfeba82,30,48),(0x17dd2497526d2a40f66ea570e,30,58),(0x39547468078851a178c19273a,31,55),(0x6d3b02a3d5a09fe2912498a06,32,46),(0x564f08a7ad09fc6b413432bba,32,52),(0x87026544b07297c9ff2e214e0,32,60),(0x2a0dfe54e91645f1bd917985e,33,52),(0x110d5a8aacb9f2286065c9d16,33,56),(0x6cdf60c998df1b2d45d5eff36,33,59),(0x3c1d1332ff0e1508ba11f19ba,35,39),(0x130ed68960a5644887058e920,35,40),(0x47fbf6f3f465f7a46da84f656,35,41),(0x1b29fcb381089e298ffcca1480,35,46),(0x42747ee8202d56097b3ff471,38,48),(0x12e6c67b18edcf869debffe0d,38,62),(0xd408a60edf871c92b81d4f10,39,44),(0xaac5161d98e37add84233028,39,55),(0xf2fc027887607e162108f108,39,58),(0x1107a666e1340107edc834d4,40,40),(0x633353800d0927981b9239e2,40,47),(0xf305a5da4b84e2b1f49d1aa7,40,48),(0xd2bbd9f2c1e9df8b6db26896,40,50),(0x2206c38d9006cfb11ca859f1e,40,51),(0x1c225c62a6c985c981ab45e6d,40,54),(0x7cb9ae862573c919b117f81b,40,55),(0x13fec8d6d677901318d3e615b,41,48),(0xdc83f64e2e19af0730b1d5f4,41,53),(0x2424083161d24b9dce14be1,41,56),(0xbc863d1f2ee14c912675a879,41,58),(0x892307dadcadc574a7d5ff5c,42,52),(0xb2253391741db1954413f4caa,44,58),(0xba19a3239562bb98008ed631,44,62),(0x62c1f41bc2d8c81d7d329d377,45,62),(0xabab4cecd5e589662a9fa3aa6,48,53),(0x83d327e4a246c4a1ef2e38db2,48,59),(0x4886f0d7d2ce9e335cc37d606,55,59),(0x56e35de89b8936eb054a3ca5c,56,56),(0x6d7d3e3d4af1e6cabd9b2cd3c,56,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12586 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12586

namespace W113Vega13.C00.N12587
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12587
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12587.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x22abe,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x20251,0x2000100111100,[.raw 2 0x3fdf55f 22 0x13202323819344b2d4b2b012a022802270a0d019611]⟩,⟨2,15786,0x111011020011,[.raw 2 0x3575ff5 35 0x2f73e02de3a05d53508e53302f73007842d16280826501e01961a500d0eba17013202]⟩,⟨2,24044,0x2111011000011,[.raw 2 0x3575ff5 22 0x323819344b2d4b2b012a022802270a0d019611013202]⟩,⟨2,0x36c08,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,54468,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩,⟨2,550,0x1001010200111,[.raw 2 0x1f77fd5 10 0x13102013a0224022306]⟩,⟨2,41722,0x110210001110,[.raw 2 0x35f7f57 10 0x13b02012f012c012b06]⟩,⟨2,0x315df,0x1010010201110,[.raw 2 0x1df7f57 21 0x13b0132012b022308013e013d012f012c0223020b]⟩,⟨2,13037,0x110120001110,[.raw 2 0x35dff57 12 0x13b02013e0132012b022308]⟩,⟨2,94812,0x1001021110001,[.raw 2 0x1f7d5fd 12 0x13e0132012b022308013b02]⟩,⟨2,37215,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,18216,0x101101010021,[.raw 2 0x375ddfd 25 0x13e023d0138013601350130022c030f013b0132012b022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12587.length) := [(2916,0,0),(4642,0,1),(5013,0,2),(5240,0,3),(5414,0,4),(5344,0,5),(4913,0,6),(5626,0,7),(5368,0,8),(5290,0,9),(5140,0,10),(5309,0,11),(5313,0,12),(87684,0,56),(2478,1,1),(5591,1,2),(5862,1,3),(4470,1,4),(5351,1,5),(5269,1,6),(5116,1,7),(5303,1,8),(6352,1,9),(5270,1,10),(5461,1,11),(5331,1,12),(2846,2,2),(5125,2,3),(4741,2,4),(5308,2,5),(5344,2,6),(4811,2,7),(5274,2,8),(5651,2,9),(5027,2,10),(5352,2,11),(5358,2,12),(2417,3,3),(5806,3,4),(5140,3,5),(5527,3,6),(5116,3,7),(5150,3,8),(4320,3,9),(5362,3,10),(5049,3,11),(5157,3,12),(2781,4,4),(5263,4,5),(5083,4,6),(5874,4,7),(5253,4,8),(5426,4,9),(5562,4,10),(5217,4,11),(5173,4,12),(2622,5,5),(5215,5,6),(5202,5,7),(5254,5,8),(5206,5,9),(5182,5,10),(5240,5,11),(5262,5,12),(2688,6,6),(5175,6,7),(5223,6,8),(5549,6,9),(5359,6,10),(5276,6,11),(5208,6,12),(2813,7,7),(5204,7,8),(4596,7,9),(5420,7,10),(5109,7,11),(5167,7,12),(0xf83f1,7,35),(0x17704f,7,48),(2640,8,8),(5210,8,9),(5190,8,10),(5262,8,11),(5264,8,12),(2177,9,9),(4950,9,10),(5143,9,11),(5283,9,12),(2740,10,10),(5171,10,11),(5173,10,12),(0x5705a3,10,35),(0xd9c5e,10,48),(2639,11,11),(5270,11,12),(2641,12,12),(0x6cc10,12,56),(0xd1e08,13,35),(48823,13,48),(0xde31b,14,35),(0x28b15,14,56),(48431,15,56),(0x9032b,16,35),(0x2e924,16,50),(0x2e5d0,18,56),(53897,25,48),(0x1b0b6,25,56),(0x2465f,29,50),(38153,29,54),(0x224f2,32,48),(4942,33,35),(0x1e5173,34,50),(0xd568b,34,53),(0x7afa2,34,54),(0xadf79,34,58),(0x2e3b13,35,45),(51983,35,48),(0xfd90b,35,54),(0x303026,35,59),(0x5491ef,36,45),(0x21f4bb,36,50),(0xb7236,36,56),(0x213202,36,58),(60225,40,48),(5933,40,56),(3150,40,58),(0x7d293,43,44),(0x1d8596,43,45),(0x85bcf,43,48),(0xe1b48,43,51),(0xa443d,43,53),(0xbe61a,43,55),(33421,43,58),(18352,43,62),(0x2c2e8,44,56),(0x126bb9,45,50),(0xdae30,45,56),(0x38970,45,59),(0x194c98,45,61),(49221,46,50),(0x5dfd1,46,53),(0xc2196,46,54),(0x32e68,46,56),(0x507b7,46,58),(0x3a3ea,47,53),(0x4ac6b,48,48),(0x12d302,48,53),(78920,48,54),(0x432df,50,52),(0x129554,50,53),(0x28ed8,50,55),(5891,50,56),(0x219c8e,50,59),(10023,51,57),(0x6d2d8,51,59),(0x81f9b,52,53),(0x399d8,52,58),(0xa5c0c,53,53),(74954,53,58),(0x4425a,53,61),(0x1310dc,54,55),(0x6db80,55,57),(0x2eb1c3,55,59),(0x25968,58,60),(0x17696f,59,59),(0x19fba3,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(340,![29,-36,-38,8,40,-1,-12,40,-1,-27,15,-7,-6]),(297,![7,31,2,-30,18,-3,8,-12,-3,-40,-5,-7,-1]),(1034,![40,-11,8,-26,-12,8,-21,-2,8,9,-26,7,11])]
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
theorem conclusion : AffineWireTree.Solves t12587 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12587

namespace W113Vega13.C00.N12590
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12590
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12590.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4dfb41cc4202afaeb7fc624,0x1000100111200,[.raw 2 0x1fdf57f 23 0x13202013d013c013b023a01380137042d0423021b0713]⟩,⟨2,0xb20bf8a9491f3f839cde8c,0x1000100121100,[.raw 2 0x1fdf75f 29 0x132020a3a05381e35283305302d2d0128061f021d021c02190a183c19]⟩,⟨2,0x55111b7897c5ef39b36e0a0,0x1001010101120,[.raw 2 0x1f7775f 8 0x13d020133022404]⟩,⟨2,0x28a35f4c2a02848895259e6,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13d013b013a022408012d02]⟩,⟨2,0x4e7b204c7184330e17f78e6,0x2000100111100,[.raw 2 0x3fdf55f 22 0x13202323819344b2d4b2b0129022802270a0e019611]⟩,⟨2,0x11acdbe4981629d6ef46538,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404013d02]⟩,⟨2,0x37acf843659b6f1ca175476,0x1001001210001,[.raw 2 0x1f7ddfd 29 0x13b02053d0f3a0a3805350f341930192d3c220220121e041806104619]⟩,⟨2,0x339784703a2ee74591073cc,0x1001002110001,[.raw 2 0x1f7f5fd 12 0x13b02013d013a012d022408]⟩,⟨2,0xd435f7485edf064dc6fc1e,0x1001010120011,[.raw 2 0x1f777f5 32 0x323b19384b3546345f30322d01285a22121a2419080d01d217013a0132012d06]⟩,⟨2,0x4eeb19614dedd9ce31a590c,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013d013b013a022408]⟩,⟨2,0xba2748cf087e9e08d43d86,0x110011000211,[.raw 2 0x35f5ff5 23 0x12d02053d053b0a39053805370a320420041d02181413]⟩,⟨2,0x92e41da9301801118b630a,0x1000210101110,[.raw 2 0x1ff7757 16 0x13d022404013b013a01340130012d0a]⟩,⟨2,0x6478cbf6f46c32f32c68a4,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩,⟨2,0x3b14a689f3f5a73c6c2da28,0x111001020011,[.raw 2 0x357dff5 8 0x13302013c022404]⟩,⟨2,0x18546536bee3114f3b781f2,0x110110201110,[.raw 2 0x35d7f57 29 0x53d0f3a0a3805350f341930192d3c220220121e041806104619013b02]⟩,⟨2,0x716704b7874e68c480f12c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12590.length) := [(0xda6d8fba8e450e4efb3e8,14,35),(0x319aa6bfb7e77e3b700f86,15,46),(0x2ef5ded141dd84d81e3b3a2,15,48),(0x9d1896a7a2a187d32371ffa,15,56),(0xb8569728eee396740efb9a4,16,35),(0xc9dd83d1cd54cbaca1a620a,16,55),(0x789622853b8fcf94839bfaa,16,56),(0xf8a19762fe5c43f30b079cc,17,35),(0x42327acbb70aa259e31f7c8,18,56),(0x1220162ac50e6872a5fb1fc8,22,35),(0xa0d4bf90ffce83b4841116,22,53),(0x64a0177113e1b8074cc1e6a,22,56),(0x10a1aa48c076441a56090b6,22,59),(0x125df0b67a3bf02e61ea82f4,24,36),(0x2800ae343ca58c30a26ab52,24,48),(0x13436c7ea02dc0c6d91a5fc,25,34),(0x510d2c2f723a8b5864348d8,25,48),(0x7a0de97e1d4cfcc12af22,25,53),(0x5a31471d2579982b632eed6,25,56),(0x238429eb61bf4ee24bd139e,25,59),(0xf89bfb3e87de7d57e01dc8c,26,35),(0x352b3cdad9776382fc604c2,26,53),(0x3cec3f85847bfb19d2588ce,28,53),(0x347386ba3e04f45d4c50724,29,29),(0xa11132ca9ad8b6e263da32,29,52),(0xac51a50804f7f29c739388c,30,48),(0x40af41db3a1472e781437d8,30,52),(0x64e2192946771c893708e8e,30,58),(0x4afc08cbc299ef70e702732,31,48),(0x2c3997786eb5ed5974d9d96,31,58),(0x2703542e9d3bc5d79f66a25c,32,36),(0x67b0461db2c9c122b1c47ce,32,46),(0xe0772f3050225fea5e839b4,32,52),(0x461ec450aa1728dc2fb10c,32,56),(0x2d726a36a3cd8dc74ab3f0,33,52),(0x1d05e66c619cc35bc142762,33,56),(0x987735f69c3b63d8861dad4,34,46),(0x4a0108a103cf34f1ec54f90,35,38),(0x3c9feda1f9caf319badffea,35,39),(0xdd3e02367dda9df71392ee,35,40),(0x9192296a7346eaf62c80ba,35,42),(0x1b99ff9db9590c4556327ae6,36,51),(0x411809512ba6621478c5aae8,36,60),(0xb7a1577c12cad878a6b45b,38,48),(0x104443ab380586603c33448,39,58),(0x61134aab4983798438cdd9,39,59),(0x19f7e08dbdff5a048f753,40,40),(0x72f8c8db452c5800cf131b,40,45),(0xc4b60dd78ee6ce04db8375,40,46),(0x228440546efa6dd5f8913cb,40,48),(0xaab2c863d1391ff678e182,40,50),(0xb1746b3871de4e0135178f,40,53),(0x5025f7c12e2167fcf36127,40,58),(0x2f99547eda3cf59ea0a4892,40,59),(0x10e7025ab85db482376f6bb,40,60),(0x9424b052942b4e509b3184,41,48),(0xa0e8d6c6f2e6d6a44c6d7b,41,52),(0x6d135fe0bafbaf3304616e,41,53),(0x82f714b4b95edd2ebb9c02,42,52),(0xfa2c551f2e19528bd35f926,43,45),(0x14ea17807a53b02fc8fc5fdc,43,51),(0x1ece5fedcbf7967825b87f4,43,55),(0x87b280a566308a047a7931,44,48),(0x1edc792cb0df9015df6e519d,45,45),(0x74159bda2819eb79dc91b85,45,46),(0xe5a742c0ad05c4f888298ea,45,55),(0x155856ded74140c7efea694d,46,56),(0x547770800232c484d6dbb8,50,56),(0x6a234a2d7c64182d7cc124e,50,61),(0x93e7dce705a2e37798aa178,53,53),(0x1884ec411d9303abacfd6a89,54,59),(0x3fbecfb9f2852859aa051d2,56,56),(0xa31836806f6fcc638d40ebb,56,59),(0xb52a9a7487e36a806a96c17,57,57),(0xadabf4d5f1f73c3f8524ee1,59,59),(0x7922b54a41543aa117f32fe,61,61)]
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
theorem conclusion : AffineWireTree.Solves t12590 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12590

namespace W113Vega13.C00.N12591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x12a7d129a8f17709d528a3fc,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x64b776abd5f4d1e549a5ae6,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1390133013206012d02]⟩,⟨2,0x620bf3ccad384ce33adc3c4,0x1201100111000,[.raw 2 0x1f5f57f 8 0x134020304012d02]⟩,⟨2,0x619d23d044e10e19b65d8bc,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201390133012d06]⟩,⟨2,0x1592dc582b2d794f294e6656,0x1001010121110,[.raw 2 0x1f77757 30 0x4b3c0a3805370a3650350f30052d0a2c0327162106201c1a019b19013d02]⟩,⟨2,0x1d9a43e7a084c55226f0992,0x1001010101112,[.raw 2 0x1f77757 27 0x1e390f380f3623310a303223081f021e041a041602124b17013d02]⟩,⟨2,0x1fea25b1eac308f3cc5566,0x1101000111002,[.raw 2 0x177f57f 16 0x13d013901380223080130012c012b06]⟩,⟨2,0x106a1b84e88a6b9dbd4a2474,0x2000100111100,[.raw 2 0x3fdf55f 22 0x13202323819344b2d4b2b0129022802270a0e019611]⟩,⟨2,0x126290de7b569e27ec56db56,0x1101001020011,[.raw 2 0x177dff5 24 0x1360134012d06013d013a0139013501320130012d022310]⟩,⟨2,0x717b73b19396ab92e295148,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0xc4091282b1074a0d61aa68,0x210011000111,[.raw 2 0x3df5fd5 8 0x12d020134020304]⟩,⟨2,0x1ba65edd458d3aa5dee86ea0,0x110021000111,[.raw 2 0x35fdfd5 12 0x12d02013d01390135020308]⟩,⟨2,0x88b77e9f71dc1f6cc1e832e,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201390133013206]⟩,⟨2,0x16851592ea286756f08ed5a,0x110101010002,[.raw 2 0x35dddff 27 0x13d021e390f380f3623310a303223081f021e041a041602124b17]⟩,⟨2,0x26604af21ca2aa8b197a0e1e,0x120101010001,[.raw 2 0x37dddfd 33 0x13d02283c233a14385f37143664350f324b30142e0727018c232220321602931b]⟩,⟨2,0xc45e9e0912c96576301696,0x110101020001,[.raw 2 0x35ddffd 30 0x13d024b3c0a3805370a3650350f30052d0a2c0327162106201c1a019b19]⟩,⟨2,0xc5313fa168e6a40a25c7eca,0x1001001110002,[.raw 2 0x1f7d5ff 23 0x13b02053a05390a380a3414300f2d1422081f020f2313]⟩,⟨2,0x1428fa997b43de3b9fc18eb6,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x13b020a3a0539053805350a300a2d052c1e22061e04101e15]⟩,⟨2,0x2347a5c6324f176b3051922,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩,⟨2,0xd1c52bea3a0b67137b574b6,0x1001010120011,[.raw 2 0x1f777f5 34 0x1963d4b3801e1350196314b3002290328019622321a3c1903f415013a0132012d06]⟩,⟨2,0x2ee67a46c7013499e566902,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12591.length) := [(0x3bc9ef8b9df69bd813c6dc6a,13,56),(0x65b7b8962ba1a532d817237c,14,35),(0x51568693335ed632f1b2528e,14,45),(0x37afefccac1d7540e187ce4,14,56),(0x2c4e438385480ba1742a54c4,15,48),(0x236787039adf30f42c818d6a,15,50),(0x3e989f88eb4fed1d10b0cb2e,15,56),(0x125227ce8bce7ed30fd1c3d6,16,48),(0x6eb7e17959c07b80e48f508,16,50),(0x1c37644684126ff27ae12456,16,56),(0x2d27a9281ca88b6f8e9d661e,16,60),(0x3e8b2da9a658bfcf7cc09058,17,35),(0x1c2291a4b411fe062033994c,18,58),(0x3965232c9cb2b1f928eed8e,19,53),(0x2e6e925000b0aa060689489c,19,56),(0x41fe96e866fd5cd4e1eafea2,20,52),(0xc7148c515f45cd1c4c5e33c,20,53),(0x31d466763cb3c367fdd63214,20,57),(0x23605a696854d0bf3eede6e4,21,56),(0x2b653b29be6ab514dc609b26,22,43),(0x33d9892fe590af87eafbf64a,23,53),(0x279708efb8226263fedda9b8,23,58),(0x367a253f7a5a6dd4a7f1033c,24,48),(0x5a8d7bec88f5b85112d10c0,24,52),(0x6370da0e3b9c3000e07bf0e8,24,53),(0xdd39c9eca37454e1163a066,24,57),(0xf2cef942dc3b22c46c2b89a,25,48),(0x2b95c0816b07bda13ae1945c,25,54),(0xf97cff1d44e072423820f8a,25,58),(0x2171ce298002d4290587b45e,27,43),(0x1dfef9bcf61074d4e54ce60a,27,53),(0x2860e55d0f687317e3e67092,27,61),(0x5cc31264e0b5eff56727e78,28,46),(0x2377c29eaa0a821178b95b7e,28,50),(0x1f2d6b8577d72d4e1a5277e6,28,53),(0x1272916481f4e7a7a3c135ee,28,54),(0xe22dbe01386c620564376aa,28,59),(0xf977740ff41ed663dd9756,29,39),(0x2520776a58b451dc8580815c,29,44),(0x22ddadfca3a262f3c4eb7b6e,29,61),(0xef292ab8b12380b1e20f81c,30,44),(0x528ad38e3cb731988c8a96a,31,48),(0x111f55fc60e560a64a04cb2a,31,54),(0x32b4a8b0a30c13d953293d8c,32,36),(0x21ca207d561346c4be5379e,32,39),(0x2b257d5bb68b911b96515212,32,52),(0x817b246803104d82afd73ae,34,38),(0x6368ed319c77cbe46eb3074,34,39),(0x100ed6336a8fc9f17f282a28,35,38),(0x164fb8416fdbc75c700eab2,35,39),(0x1d8815954c4c3a0d2acfb2d2,35,40),(0xbc226e6acd24399d739b278,35,42),(0x54b56af19fab6091a194a6c,36,58),(0x96d207ea74f4edb423f0449,38,57),(0xdde4af220fc50b74e7b97f0,38,61),(0x46185ca2602273b7a616b5,39,39),(0x5649657cd304238b584fbef,39,45),(0x6ca8305e4b9f24e5e49871a,39,48),(0x5ea8ba3d811ff1c4dae0043,39,55),(0x65dd6ba86cffe7464315b8c,39,58),(0xf30053d3a5baf18310d1cbc,40,48),(0x323bab7e49a6924045b24c7,40,50),(0x98f1cdc5ee0a5288b1d13f5,40,59),(0xa1b825f048c55804e6cca85,40,61),(0xeae170f66ada586f6d2e41,41,48),(0x4d239cf07420e3484e32e08,41,53),(0x9eadb76ea65a112281142a8,42,53),(0x17c323c01cdbca55b4d6d68,42,58),(0x472b3bbe79b210d7a256f6d,43,43),(0x186925e040ede321a0b014fd,44,44),(0x909768d66c826277ad370392,58,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t12591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12591

namespace W113Vega13.C00.N12592
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12592
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12592.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x41c8a7b84853454f3dd15e98,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201390133013206]⟩,⟨2,0x234795a685f1bb79e383c458,0x110012000111,[.raw 2 0x35f7fd5 25 0x12d020f3c1e3b193a19390f360f351432052e081e02173215]⟩,⟨2,0x8ccbd999172d7038fe41d6a8,0x2000100111100,[.raw 2 0x3fdf55f 26 0x132024b3c7d384b357d2d7d2b022a082805273c0e140d03c215]⟩,⟨2,0x48e27d585b86c9911ebcbd1a,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201390133012d06]⟩,⟨2,0x93ddc2d833ca116e77282d8,0x1000210111100,[.raw 2 0x1ff755f 12 0x132020704013c0139013306]⟩,⟨2,0x485568a0abe0acdf91a27e74,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x421d7525732cf40248018442,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x1b370444e11975cbf4aa0de,0x1001010111120,[.raw 2 0x1f7755f 39 0x2de3801af3702de3607843501af30048d2d1d2701260a2102de2002f21a0298180cd919013c02]⟩,⟨2,0x3a346de7c1832d2b51f766e4,0x1101001010021,[.raw 2 0x177ddfd 24 0x138012c012b06013c013a0139013501320130012d022310]⟩,⟨2,0x3c05873e24fda178e918a948,0x1001102111000,[.raw 2 0x1f5f57f 25 0xf3c1e3b193a19390f360f351432052e081e02173215012d02]⟩,⟨2,0x8550ddc1c4464c4e05b519c,0x1021010000111,[.raw 2 0x1f77fd5 10 0x13702013a0224022306]⟩,⟨2,0x8cdc0675446a6ed92f4dfa20,0x210101000011,[.raw 2 0x3dddff5 23 0x13c02013a013902380134012e042d06230218020b0413]⟩,⟨2,0x596594916c71f588bd8f43ce,0x1001010210011,[.raw 2 0x1f77df5 38 0x323b19384b3546345f30322d01285a22121a2419080d01d217013c013a01390132012d02230c]⟩,⟨2,0x292ee78f6257552af8d78d80,0x1001010200111,[.raw 2 0x1f77fd5 10 0x13102013a0224022306]⟩,⟨2,0xfeebdcd0e3b315b7fb785b6,0x1001010110120,[.raw 2 0x1f775df 35 0x233801b93723360284350f30372d01a52c032702212420261a1e1802cf19013c020304]⟩,⟨2,0xc118d1c9414fd393a1da3e0,0x110211000110,[.raw 2 0x35f5fd7 16 0x13c013a013901350132022d0c012f02]⟩,⟨2,0x9094d8c230bc8883931ad54,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013702]⟩,⟨2,0x4edd426bf26b9cdc9978b18,0x1001010120011,[.raw 2 0x1f777f5 32 0x323b19384b3546345f30322d01285a22121a2419080d01d217013a0132012d06]⟩,⟨2,0x1bbff9768c1c80ca22f189f0,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3169729fd6b0f7c1d7842c2,0x120100111100,[.raw 2 0x37df55f 12 0x13a0132012d022208012b02]⟩,⟨2,0x1d91eb58869d40ea43694e68,0x110101021100,[.raw 2 0x35ddf5f 32 0x13a0132012d06323b19384b3546345f30322d01285a22121a2419080d01d217]⟩,⟨2,0x33f21c799c041706266b0d74,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩,⟨2,0x333b18f662f70ead61b578a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3a9fdbb68ae6c4727e44c1fc,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x13b020a3a0539053805350a300a2d052c1e22061e04101e15]⟩,⟨2,0x493f60ab9a3ac0e47cdf0f8,0x1001001011021,[.raw 2 0x1f7dd7d 18 0x13602013c013a013901350132022d02220e]⟩,⟨2,0x69e0af7283ffa61d0eb9cf0,0x110110200110,[.raw 2 0x35d7fd7 20 0x13c013a013901350132022d02220e013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12592.length) := [(0xceb8d584e4b267f2d6303b1c,13,56),(0xac74ad66fa5e348d63c68438,14,43),(0x140ff27178e3d353906e5ef24,14,45),(0x227a9975756dd30da409aee8,15,15),(0x8969b9b397799b7b27bc3446,15,56),(0x89abeccc3e4c61ab0fc5f5ea,16,56),(0xda93cb8e3871885873db274a,18,56),(0x109812e0173ca2881e82d240,20,57),(0x4fc8ee185800ffda2be78128,21,56),(0x2e140b552ee65fac1f62c644,22,22),(0x26946f4f03f0b9cee9b9a5f2,22,43),(0x851644165198b614dbad9626,22,45),(0x6139595ba6457d239515af92,22,53),(0x124916919d9a1317b80243bbe,22,56),(0x744eeaa5b442c669cf909e4a,23,53),(0xd902fc17aa731073d643c66,23,58),(0x8fbaa36c861dd8a09c9bea4,24,39),(0x62b0d7d45a27eeaa550fd0e,24,40),(0x9fab3080e9b6f168fbb034c8,24,57),(0x4c7510c1895199d79449b762,25,43),(0xc9be3090c111929e6f65d364,25,56),(0xa9ff6926942a25fe415b1852,25,59),(0x271f1d37471b45b247fd3eb4,26,35),(0x434d016a64f5cfdd6d839138,27,43),(0x14a150a5e9ecb7f464d13272,27,48),(0x13c13b7860a4befee86ec6b5e,27,60),(0x27fd32c215636a2f94dba70c,28,46),(0x900bc34b9928e5e1ff2f9d4,28,53),(0x2af040e409c79193be45f4b2,29,60),(0x37450cabd4d568a0e911e5c8,30,48),(0x121846a7cdd89730d3bb5ce4,32,38),(0x1f098a527c7f12f5b1346aa,32,40),(0xf40872acbf7b7737dd620d66,32,46),(0x2c9045ec7a74b25dfdbddc7e0,33,35),(0x2884e065f922ce60db732df4,35,38),(0x58dbacec5c6eab3877902538,35,39),(0x10b72287c07e4f9f8b0b0826,35,40),(0x5633ac86539a44cf9bf39c24,35,41),(0x3d8e96706871582fb0502a64,35,42),(0x170ebda0b1ce611bed80787,38,50),(0x10775b8f9b5351ee0a77a0b9,38,52),(0x4512d16aebb25a0f5d2a98a3,38,57),(0x37bffa6ab3b3e8bde27916aa,38,60),(0x243019a0ed3befc527e59c0,39,44),(0x6843fe46571b0a7d8f4392f,39,45),(0x13e42bf55f4b18dba4d5220b,39,48),(0x16c2217bf3d94b7a638f522,39,50),(0x24ac9ecb952d9b666db7503,39,55),(0x167bcaa626eaea4853a5cca7,39,58),(0x68b4f454a1da1541cedd3a3,39,59),(0xd9c6213de4716485a1a6b1,40,40),(0x5cc0fc7f61d06f15811a4506,40,45),(0x5056a4dbd60cf2d834ace7fc,40,48),(0x341dd9f1ca31fcd232e74684,40,50),(0x3125e73b1e9cb18de93f3803,40,53),(0xb1a9b760c20b280d1a5767b,40,56),(0x288dc7b5312a0fe6f040b5a8,40,58),(0x559c8e3c58d1a69222cb21c6,40,59),(0x19d7968c52c96b1c24ca4e6,41,56),(0x1f7f94f1a3b716820bf664c1,41,58),(0x6c393c4c6a82866850c87cb,42,45),(0x13b7022f84bdcb132b688637,42,48),(0x18566797f76d5e8e57053153,42,53),(0x123c3beddfc4a26c49aa725d7,46,56),(0x13a2a2801ad6b1a0f5513161f,50,52),(0x1eef93750051919b820b13de9,51,54)]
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
theorem conclusion : AffineWireTree.Solves t12592 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12592

namespace W113Vega13.C00.N12594
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12594
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12594.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2002a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x41087,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,46248,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,43489,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x12f012c012b06013a02]⟩,⟨2,0x4839d,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩,⟨2,0x19058,0x110210001110,[.raw 2 0x35f7f57 10 0x13a02012f012c012b06]⟩,⟨2,22296,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,92153,0x1001001110021,[.raw 2 0x1f7d5fd 12 0x136012c012b022208013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12594.length) := [(875,0,0),(2361,0,1),(2410,0,2),(1538,0,3),(510,0,4),(2203,0,5),(1480,0,6),(2055,0,7),(2211,0,8),(2725,0,9),(1395,0,10),(2669,0,11),(2291,0,12),(0x1e1ca9,0,56),(285,1,1),(1269,1,2),(2775,1,3),(2415,1,4),(2203,1,5),(1607,1,6),(2156,1,7),(2227,1,8),(2064,1,9),(2178,1,10),(966,1,11),(2196,1,12),(779,2,2),(2144,2,3),(2586,2,4),(1708,2,5),(2163,2,6),(1707,2,7),(1761,2,8),(1551,2,9),(2365,2,10),(1421,2,11),(1659,2,12),(569,3,3),(2456,3,4),(1382,3,5),(2161,3,6),(1845,3,7),(1425,3,8),(1471,3,9),(1819,3,10),(1695,3,11),(1525,3,12),(0x3533d0,3,52),(1192,4,4),(2007,4,5),(1567,4,6),(1891,4,7),(1958,4,8),(1335,4,9),(1059,4,10),(1969,4,11),(1887,4,12),(807,5,5),(2366,5,6),(1646,5,7),(1563,5,8),(1650,5,9),(2259,5,10),(2143,5,11),(1576,5,12),(478,6,6),(2443,6,7),(2365,6,8),(2821,6,9),(1164,6,10),(1328,6,11),(2611,6,12),(768,7,7),(1648,7,8),(1360,7,9),(2304,7,10),(2456,7,11),(1476,7,12),(782,8,8),(1624,8,9),(2256,8,10),(2138,8,11),(1558,8,12),(756,9,9),(2734,9,10),(3014,9,11),(1372,9,12),(0x40b093,9,53),(593,10,10),(1966,10,11),(2470,10,12),(313,11,11),(2534,11,12),(702,12,12),(0x4fb53d,12,35),(14776,14,35),(0x74dbb,15,35),(73200,15,48),(0x3c1da,18,57),(0x939bf,23,57),(0xffe42,24,34),(0x45423,24,43),(0x693dd,24,52),(66975,24,53),(0x71f88,25,43),(0x34504,25,50),(0x1d6ed,25,57),(18242,27,43),(0x20602,27,50),(0x90eef,27,57),(86502,28,52),(93820,28,57),(58334,29,36),(0x1c33f,29,50),(79341,29,53),(0x81edb,30,35),(54971,31,50),(81773,31,57),(52835,32,34),(0x25257,32,53),(0x2edb6,33,35),(0xb513e,34,44),(0x3edca9,34,57),(0x184476,34,58),(54169,35,41),(659,35,42),(0x30f8f,35,46),(0x2760f9,35,48),(0x11acc1,35,53),(0x1946c8,36,48),(0x5485d,36,55),(0x20840e,36,58),(92604,38,48),(42397,39,57),(25833,40,43),(39383,40,48),(53848,40,50),(19197,40,52),(42201,40,54),(4328,42,48),(22675,42,56),(0x338fda,43,44),(0xd4c8c,43,45),(0x1f1501,43,48),(0x201b71,43,56),(0x2b7b52,44,50),(0x14af99,44,52),(0xd10c4,44,57),(0x1b2e66,44,58),(0xb31aa,45,48),(0xe88d7,47,53),(0x31012,47,56),(0x1ee3e4,48,48),(0x36438,48,52),(0x7d26a,48,53),(0x2e05e,48,55),(0x22630,49,56),(0x9464a,50,53),(0x1818a6,50,56),(29358,52,52),(0x9b1c0,52,57),(0xe226c,52,58),(0x9ce6d,53,55),(0x203e3,54,56),(0x21fc2b,54,58),(0x12868b,55,56),(84650,56,56),(0xd994b,56,57),(0xbbf01,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(317,![25,2,30,-22,-40,2,2,-19,2,19,-5,29,0]),(1039,![25,1,-14,-40,3,-7,-7,20,-7,31,8,-37,10]),(717,![23,-40,-27,23,23,4,3,1,4,-3,19,-25,2]),(2561,![40,-1,-22,-36,-40,2,1,15,2,40,20,3,11]),(3168,![22,16,-12,-21,13,-23,40,-22,-23,-33,30,22,-30])]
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
theorem conclusion : AffineWireTree.Solves t12594 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12594

namespace W113Vega13.C00.N12597
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12597
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12597.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x55b5d3d591f540e6473198e,0x2010010000111,[.raw 2 0x3df7fd5 36 0x13c020196387d360196354b2e01c82c082811273c201e1d32180a17018c120a1105d51b]⟩,⟨2,0x30cc80d88e8d171a64440cc,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x78d59ac665ccbc24a8727c,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x2171a8844ae8e4443041c16,0x2010010001111,[.raw 2 0x3df7f55 39 0x13c02030401e13a01af3607843401fa2e058a2c08281b27641d6e195a170a1214115a0e0cd91b]⟩,⟨2,0x1c97bea04fd6e2798f93b96,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x81febab552870367b2f3af6,0x1001010121100,[.raw 2 0x1f7775f 17 0x13b0209041e3901293c240a210c1d550b]⟩,⟨2,0x134b032335d9c7cbe90bd86,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x1912b01d2c70038b36015fe,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x2144a048b137c41caa6f816,0x2111011000011,[.raw 2 0x3575ff5 22 0x323819344b2d4b2b012a022802270a0d019611013202]⟩,⟨2,0x7bf2ab63df20fea3f19620,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x4f18318f6d4b2f44667a246,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13c02012c0209020306]⟩,⟨2,0x674736cf6e8837ae4a6e060,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13a020130020b04]⟩,⟨2,0xea7d63b05024a59d3cbcbe,0x2001001110001,[.raw 2 0x3f7d5fd 36 0x13a0202ac3c03903b193901c83802c53401e130642e1827012601a01f6e1d1e0f04d819]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12597.length) := [(0x1b06e4987fc00fa1a1c7c96,9,39),(0x8ff3e8882013054bf94214,11,39),(0x6abb064bd9aba8c4dd60980,13,35),(0x91fc536690aec5038dabbc,14,56),(0x42796087235c4e3d727175c,14,59),(0x24375fc67ac9704ab94cf4c,15,34),(0x2633c9468b17f06b2d0beb0,15,35),(0xbd1cb80aa40d4602a20d4ba,15,48),(0x445167b2b21f7f76bbef1e0,15,56),(0x8070b31af96f3b463bffaac,16,35),(0xf4b69eba6b5fd6d95e3850c,16,56),(0x2ca424d214ea6e042cc0c78,17,52),(0x6c936ba6d6ecfa362e21d56,17,53),(0xceb41ef78c823627989c254,18,52),(0x1451b39c09046d5d4dcb72a,18,56),(0x78c71f7fe542e9be463172c,19,53),(0x78228b2be587884a651954,19,56),(0x5d535367ececa5d82976c4,20,34),(0x48396453861df062bcd502e,20,48),(0x849ddc54b6b63637f424720,20,53),(0xf0e8f95c96c78d49979c5c0,21,35),(0xdafae3dbe04c10a1557af84,21,53),(0x74cdce541d3afe27ef2c6e6,22,48),(0xf0add4f3ff6d2ea206ab94,23,31),(0x18509ea974121a184947ad8,24,24),(0xaad6a23186923797e4c1c6,24,39),(0x6272904c71695703f065cca,24,52),(0xd53d73dcd6567fca2377094,24,53),(0xdab0fe0d6434c9d1288d9d4,24,59),(0x101dc872941d89ab453d2edc,25,56),(0x9140608fd9562750d0571e,26,53),(0x4f61a0b31d38de9b267dae6,26,59),(0xb5622281a4901e622dfe9e,27,39),(0xf244c075bb5a9a7dce9b7c,27,40),(0x1efd3609058ad94666a647a,27,43),(0x3beb812f703ec9e6b8af484,27,48),(0xa1979d8a9734010824c24d4,28,36),(0x5602acaf64fb8b93e22bea,28,39),(0x1b05265165c08542119c7c,28,40),(0x11e97110cc847ab095167630,28,53),(0xf0a923be58dcf5cf8036ba8,28,57),(0x2f6c3941515d97b969352bc,29,29),(0x225f862b30fde1e48300e0,29,48),(0x4ac216cd8916379e7b07f4e,29,53),(0x18024d494e813fdb8d438cc,29,57),(0x28680c96718e6850dcd8b80,30,32),(0xd89b4150744017be26e37f4,30,50),(0x31544f7dbb229026ba1a562,30,54),(0x7038680ca4ebafc5a9f3f8,31,40),(0x125901dc2f4234123aacc5f2,31,54),(0xb28dce5a37df2f10a7e0f8,32,32),(0x2525015d06c3eafd129a16,32,39),(0x1304ffadeaf71770e5bc70e,33,57),(0x9f0aa65edd2a78cbba3b1e,34,38),(0x15025e8d9aa1107a8004df18,34,46),(0x2c7917f8fe4ea04588e4b436,34,60),(0xe5ea6398a3cec90a953a7c,35,38),(0x26c2eab74afe20e875e2e70,35,40),(0x1dc858349ce9e45db7f6714,35,41),(0x417367a1ffeef9492ad1d,38,39),(0x12de06112e65862ef7074a7,38,48),(0x1b5161fa813dc6f57839541,38,59),(0x17c584038e364ca6c23357a,39,44),(0x3010537f38d0dd6873e993c,39,45),(0x414b0c1efd49d3570b68b,40,40),(0x95c789ff0d1986800f4d6c,40,43),(0x1397f7cbd1529d9af952de0,40,48),(0x123d014877b38f07d1ccae8,40,58),(0x18f3d182cc55cb413a830d0,41,48),(0x4dddeca18159cd00f1f4b1,41,53),(0x56498aea4b94493db2942e,42,53),(0xcb7bbc39b8f983f0a3a6ab,42,56),(0x278b32f0a0c26903e7e3b71d,45,60),(0x1b37f227e6141f832b945fb8,46,56),(0x5b9624a0e6dafff6648d6c5,47,57),(0x7384feb8d8f7fc7f86cc6f9,48,48),(0xcb6844ca518aa69650a0f9e,48,60),(0x2e190317f62c3810fb502c6,54,57),(0xd62692d2b0b7913c6942629,56,59)]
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
theorem conclusion : AffineWireTree.Solves t12597 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12597

namespace W113Vega13.C00.N12598
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12598
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12598.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x21ae9747bce76f19dae6ca844,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13702013c02]⟩,⟨2,0x374875d1c8bdaf1636a7cdbcc,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013c0137013206]⟩,⟨2,0x42a84878a31bbd9ff2e99fc28,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013c0132012b06]⟩,⟨2,0xa59e46deb17b0922c2fbc6f4,0x101102111000,[.raw 2 0x375f57f 10 0x13c020132012d012b06]⟩,⟨2,0x1984e1f98b9f0bddbb011300c,0x101101211000,[.raw 2 0x375dd7f 10 0x13c0201370224022306]⟩,⟨2,0x2d5b0fbc77f88e9b1dc81a4d0,0x102101111000,[.raw 2 0x37dd57f 6 0x13c02013702]⟩,⟨2,0x57ab89e012258b974f09e1b20,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13c0137013206012d02]⟩,⟨2,0x308c74e36340a2597942b0138,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1370224022306013c02]⟩,⟨2,0xd56e433c8a84641325bb4850,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013c0137012d06]⟩,⟨2,0x33186999050152ab100802d68,0x1000200111100,[.raw 2 0x1fff55f 14 0x13202013c01340130012d012b0a]⟩,⟨2,0x8fd56d8e5a0d8cb57476a078,0x100102111100,[.raw 2 0x37df55f 10 0x13c0132012d06012b02]⟩,⟨2,0x6bfefc60bf29f248673aae78,0x1011010000211,[.raw 2 0x1d77ff5 10 0x13702013c0132012d06]⟩,⟨2,0x9d4c04d4e5b55f9e79161748,0x111011020011,[.raw 2 0x3575ff5 33 0x323c643b3239193864350196333230322d192b042801260a1f321b01e11b013202]⟩,⟨2,0x4e62e9ee9179fc336310c28c,0x111211000011,[.raw 2 0x3575ff5 14 0x13c01340130012d012b0a013202]⟩,⟨2,0x863e613ae7b842e4fb4695f0,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b02013c0132012d06]⟩,⟨2,0x27358014b22163b6dcd0a870,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0132012b06012d02]⟩,⟨2,0x5051f9771bd9f7f59862b9dc,0x1001120111000,[.raw 2 0x1f5f57f 14 0x13c013b01340130012b0a012d02]⟩,⟨2,0x6666a70a2d2f1daf9fd6bc4a8,0x1001001210001,[.raw 2 0x1f7ddfd 34 0x13a02193c193b1939323819354b340196304b2d0327022601c8220a20321e01e11b]⟩,⟨2,0x62004586c39adb3154a53564,0x111001020011,[.raw 2 0x357dff5 17 0x133021e3b193201290a240a1f0c183c0d]⟩,⟨2,0x147f06119a007dd0bf6478048,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13a020130020b04]⟩,⟨2,0x28b5421315192bcb68b5717d4,0x110101020011,[.raw 2 0x35ddff5 19 0x1e3901293c240a210c1d550b013c013b013706]⟩,⟨2,0xcb764b2cced11d67849be20,0x110110201110,[.raw 2 0x35d7f57 34 0x193c193b1939323819354b340196304b2d0327022601c8220a20321e01e11b013a02]⟩,⟨2,0x3b38743e9cea3fb3c2bc43024,0x110001010021,[.raw 2 0x35fddfd 34 0x13902553c323832364635373201aa3101cd300f2c0d273c24021f3e181613038b1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12598.length) := [(0x1af115d8070f87aaac395eb8c,14,45),(0x6810507404ced2f313186bdd0,15,48),(0x6d84d2c707715a762d3fe2800,15,59),(0x2e66eb12962a367b46e420e38,16,52),(0x1157f0d5f4a87fc50cb2587930,16,56),(0x5be6adb167ad98eb70c650f4c,16,59),(0x32ecb872a12b539e98a8cc430,17,52),(0x9395f9392ea2d3f472a151f68,18,56),(0x40b01a19c19c55368a6410890,18,57),(0x23161117505bf584a01b89c270,20,34),(0x4585cd746fdd6118adf6eff88,20,48),(0x4fc5d25ebdb4e6d191bf7c48,20,59),(0xa789a86c05cd8874a3f349b94,22,43),(0xbdd45ec5084faed3bc913378c,22,55),(0x7b739707d9107ea911a96bbd4,22,57),(0x7164f00a79ccc66c52b048c40,22,59),(0x6cb03f39a37e7878f5fd8b08c,23,60),(0xc8ac4a142b75a92bb67e8ef16,24,53),(0x7c1801075d04e59305e30a5cc,25,43),(0x3cd3b8406223a33654b9669ec,25,56),(0x8d80cf4a7de16c569caf654f0,25,58),(0x7802f132cb7bf5d74174d5c00,26,52),(0x9b0532c033d38406f377c0540,26,57),(0x2f8186332e0fe77136ff22d30,26,59),(0xf95782c46c960a2dd8b3ac4e0,27,43),(0x2f187dfe7d884983cade365c0,28,36),(0x757b83dd6112c015091886ff8,28,52),(0x4eeccf72929f1bf4b53188328,28,53),(0x630c618b080568720bd8f4cc2,29,53),(0xd91fd2f03581660e1392e0a0,29,60),(0x1bb7580499955c6de5378efbe4,30,48),(0x7e18769eb3daf64fc28c26c58,30,52),(0x2dea8015254541c3f122671c,31,40),(0x19413d19c4c25485f00191628,31,48),(0x7c7c9284083db886f5686fe8,32,39),(0x324111009adf130e7785f301c,32,52),(0x1a5029090b41136defc36dd162,33,57),(0x66079d00b8807f95bf3379666,33,59),(0x1ac3bea84a3b5d11ac99fff44,34,41),(0x15bb304b2f6580f6d16ed8a84,35,39),(0x3c3f7e5b63ec2c0c63ea05fec,35,46),(0xe11e17b0cfdc334c1d55b304,36,40),(0x8ce0c5e3fe1b41a153199f3a,38,48),(0x1492ad0eeecccdf1715014880,38,52),(0xd18a8368b8e1f01f312fee6,39,39),(0x1060c3cca3c781db37326b08e,39,44),(0x9075f9683207724e7ac46706,39,45),(0xd6141ad96c71dd2bdae7b0e4,39,52),(0x11ad8de749cf29217a176fe68,39,57),(0x2554d7401d788b426014b70,40,40),(0x22115539d05a6d2946d34ba1c,40,48),(0x64718e6fc1217b990c6d3012,40,56),(0x1cc70b8456ec5376c99701a3b,40,57),(0x2361b9f53eb9a425a8361f282,40,58),(0xbd8db680509bd4f0b18c9fa7,40,59),(0xa7fa0d0ab47d79ba4a4fd9e4,40,60),(0x12bd62bdd5e34a3feba80039e,41,48),(0x1b09fc51036111e13d1a60a97,41,57),(0x409689ba34fc03e6c1bdfe37,41,59),(0x51d77e6aeb8c7f85210fb4d6,42,55),(0x1320c7138924d069588ad63cf,42,57),(0xa95110cb50cb5a4f544950c5,42,59),(0x1631c37cdd01393d8628507e0,46,56),(0x80fdc39c5d6d6b45042aca8e0,46,60),(0xb2692d5a1b8dfc30826ba3874,50,56),(0x32c247f3f8a470bffd35df940,54,54),(0x527b829173627b7b90f6cd308,54,56),(0x82034a500e0ecae93fac480bc,56,59),(0x15e5115b2fc660525f16b563ac,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12598 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12598

namespace W113Vega13.C00.N12600
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12600.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x61c33b0eff76769683a58,0x2010010000111,[.raw 2 0x3df7fd5 36 0x13c020196387d360196354b2e01c82c082811273c201e1d32180a17018c120a1105d51b]⟩,⟨2,0x27a3d5859b3afdff24489e,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x37016289f6ed78e38ed20c,0x2010010001111,[.raw 2 0x3df7f55 39 0x13c02030401e13a01af3607843401fa2e058a2c08281b27641d6e195a170a1214115a0e0cd91b]⟩,⟨2,0x406761f7256b9c9e84f5e0,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x3e44138d8dd31d57546f84,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013b020704]⟩,⟨2,0x11c8c557c646ba68b6cf34,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x1ba3abd83472abedd7e2d0,0x2111011000011,[.raw 2 0x3575ff5 22 0x323819344b2d4b2b012a022802270a0d019611013202]⟩,⟨2,0x21e0df5db30021147a3406,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x1bf0f138c1187202623f48,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13c02012c0209020306]⟩,⟨2,0x98c86c363768e0f53c2e2,0x1010010001211,[.raw 2 0x1df7f75 10 0x13c020304012c020904]⟩,⟨2,0x6aa676f663a3bc008e93f,0x1001100110002,[.raw 2 0x1f5f5ff 12 0x13a0134013006012d020304]⟩,⟨2,0x22fbc91a3c82e2805547df,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1d77fd3984cb9d455aea07,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13a020130020b04]⟩,⟨2,0x18ce38132e2f9e1d667209,0x1001001111002,[.raw 2 0x1f7d57f 12 0x13a02030401340130012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12600.length) := [(0xa083026a59a1a75bf98240,3,17),(0xa1820b53f3dc8fb9dd2e48,3,28),(0xba5975dad0b451b984b918,3,29),(0x13937acd291dbf76edf1a00,3,32),(0x16feec925868dccdf4e7a,7,40),(0x2ca8ceb396ce508925454,9,39),(0x37184d4a740cc7479eee9c,13,57),(0x63b0bb3e3999f43e2f1052,14,57),(0x25831b05f36c97a968e0f6,15,48),(0xa03e817328c3d9d0a959f6,16,56),(0x407dec29ffd856d9338772,18,52),(0x1fce55a0435c2895eb79f4,18,56),(0xb8748cad734943223be1e,20,48),(0xe509bb2ceed67e0748b58,20,53),(0x4aaea21654b396410c4aa4,21,35),(0x108dde93a6f088e19ac2234,22,35),(0xf4cfcfabfbcd217a37b40,22,53),(0x30ae2c538509ac7c21f352,23,52),(0x3fbee2840b51886d8b2ff6,23,53),(0x6bbd1cd20c26db41a2cf8,24,39),(0x206e91d29f97a032be580,24,40),(0xd5bcee606bfd284d1dbc24,24,53),(0x3142b593744814b38a9c92,25,56),(0x3a710c72d3e18bd1b842e0,25,59),(0xa3cdc6029b4dc20fcf176a,26,53),(0x22dd1f964500f2137c0ca8,27,57),(0x10356587311cf1784675b68,27,59),(0xc95c16f602e88f64026a36,28,53),(0xb4110dd2479754cc5fb2fc,28,57),(0x1f9243bf837deb49e57a8c,28,59),(0x1a66f4a788317386431694,29,30),(0xced2ae506c4fe0855c84e8,29,53),(0xddf20ca3a901188029054,29,59),(0x99760ebc6e6866eaa6fc4,30,32),(0x4e77251a9c106d8af7d06a,30,50),(0x3518c06de2631f31af9a6c,30,59),(0xdcb4dc014f83cddbdc3f20,31,36),(0xb29c479d12eef399308f64,31,57),(0xa66cfef1196dcbb4b835b6,31,58),(0x3d60a3f31d36030c56e22,32,39),(0x22d79af70668cada477df4,33,53),(0x40fc041b041a79301f2b0,33,57),(0x582814f8c8ce8136383b0,34,40),(0x9ca0c6d034b0497cfc72c,34,46),(0x824b18820980ab83ede88a,34,60),(0x7b03865b69447ae88cd18,35,39),(0x27787d0527d2895e4bbec4,35,41),(0x199b4ca35d023f3c1285ac,35,42),(0x3729f019056c0546b107b06,35,46),(0xa9a2c4a1b54718d5cab226,35,54),(0x23f0f9f4e7409f87cc6d,38,39),(0x14205e61d50cbcb975c07d,38,48),(0x1765c72be812cdea32d3e,38,53),(0x5087b73e16b6293318e,39,39),(0x1534083bc64c9d9b631f13,39,45),(0x53bf03a67093d88bd8831,39,56),(0x81c87afe986f17c9f054,40,40),(0x7641649a69a092d2049a4,40,44),(0x393bcbfad64bae0b07e38,40,45),(0x1f9411646f56f2099723f0,40,48),(0x3507902b02ab99ff2d048,40,56),(0xbe9d482bed48871d098d0,40,58),(0x174bb09e4c065c0fb0ca1,40,60),(0x1288338f9e6e5e02db34ca,41,48),(0x108e6542420d833f5e305f,41,57),(0x1042823b5084b041541b0a,42,53),(0xd355cfd3e66033bcc1b16a,44,52),(0x8188b12535b3fc9aa93146,44,59),(0x142da151a5d93eb9512074,45,46),(0x1bf1cd751e78ca524891e37,45,60),(0xe2b2975fe30ee925b8336d,46,56),(0x1dcbc6fd3d67acf1154f6fe,48,48),(0x531644500b38a55e0bafaf,48,60),(0x1faaedfb80de3eb3e35c22c,50,52),(0x1a69f85da0c9b71b8d567d,50,56),(0x9bc20ede769d3d9277f92d,56,58),(0x12527247da913a169120e3d,56,60),(0x105f9bf165263bebd8f23e,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t12600 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12600

namespace W113Vega13.C00.N12601
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12601.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x247863bdaec743359d105f6,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013c0137013206]⟩,⟨2,0x3847f9692527dfb7cc1da60,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13c0137013206012d02]⟩,⟨2,0x166649b8454f6c28699c60e,0x1000200111100,[.raw 2 0x1fff55f 8 0x13202013b020704]⟩,⟨2,0x22384db933dd9cc31633d70,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d02013c0132012b06]⟩,⟨2,0x95016606738d9799ed60cc,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13702013c02]⟩,⟨2,0x25fb84a1ef012bf3273bb00,0x2111011000011,[.raw 2 0x3575ff5 22 0x323819344b2d4b2b012a022802270a0d019611013202]⟩,⟨2,0xf466030ec5cd79f9324930,0x111011020011,[.raw 2 0x3575ff5 34 0x323c323919386435019633323001962d192b042801260a1f0a1b281801e11b013202]⟩,⟨2,0x1baef6a9fc85ac1290782d8,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c0132012b06012d02]⟩,⟨2,0x1b5f6ec38d25d0af9f5c076,0x102101111000,[.raw 2 0x37dd57f 6 0x13c02013702]⟩,⟨2,0x1a0f3102de6867a3dfe489e,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x267314c31d1fdb7d2d6f9ce,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1370224022306013c02]⟩,⟨2,0x3fe66bffe4e851f06479dc8,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13a020130020b04]⟩,⟨2,0x1ec78db3aaf35d5bfd9216c,0x110001010021,[.raw 2 0x35fddfd 34 0x13902553c323832364635373201aa3101cd300f2c0d273c24021f3e181613038b1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12601.length) := [(0xe78c32efb6b6e2c21add0e0,13,57),(0x4be60ea2fd75fd5ec4fb2bc,15,48),(0x1d534458ed6aefe25d3d5f0,15,56),(0xc288c149070a4b250e88f0,16,50),(0x7ea5e7f99ecc4165cfb7286,16,56),(0x261453c67baa55009581c30,17,52),(0x4b904b16937a1f5013335cc,18,56),(0x24698019c70f21f48bcdc7c,19,57),(0x176aa176950b3e36d70a394,20,35),(0x2f8ed2a65985d2c71eb63ea,21,53),(0x124e5dd79347ddcd9c82ec3c,22,35),(0x7025cb8fe6a0682aae71778,22,43),(0x5d96cd43e4594a1cfe21810,22,53),(0x33b810b0ce0f7604d47c022,22,55),(0x132ad0a203af7ebcb2e777e,22,56),(0x1d9ae8d7e032e52bc9b46ac,22,57),(0x451bb9763644be7e0dac9a4,23,48),(0x958ac3f401692f273ba44a,24,52),(0xe08f54a26fe0a987fb95c24,24,53),(0x3fe9977f5a238b3b1607fc2,25,52),(0x17d95424449deca75072f8,25,53),(0x63186e0802ae40136c6e43a,25,56),(0x3290c12401c72ba130bf66c,25,59),(0x293fe1724949ccc2d48409a,26,48),(0xf311362953cec654ae576c,26,52),(0xa4b46e202fc22b2e6ef4fa,26,53),(0x63e4a0874d0d38104814cb6,27,43),(0x58f9320382aa3d5f42c7e0,28,36),(0x4240f1a79d1443eed627d9a,28,53),(0x266bfcf342ad212a2805088,28,57),(0x6ecba4f08212086d3c012f0,29,53),(0x19a48997771ff919b2ae99e,30,48),(0x362c7315f2b89308d17b08a,30,52),(0xc296ded3dbebb87b0afc35c,31,48),(0xac0b80f07ce5685882a2c82,31,57),(0xa90329354401aa9d879d10,33,48),(0x4a4ef5c9bbe47cd8a3bd1ae,33,57),(0x15b8d9f87ab98c2aa796d4,34,42),(0x241101506d06c4bd316cf73e,34,50),(0x264df36d1b58de36661fcba,35,41),(0xb6b71dfe269ce3c8b1fcdc,35,42),(0x26f660f6b5f07bdd3d0abc8c,35,46),(0x8e2628f9f3ca0335a50540,36,38),(0x100de49f31105ecf733f52e,36,40),(0x43502ca1244d7be7e3d7f9,38,48),(0x58f5d3409b33236aaf9b3b,38,52),(0x220a69bd66309d60390fc,39,39),(0x3c0a698a5225aad8ea4bee,39,44),(0xe34a190c2363c2c482751f,39,45),(0x7063a41b1b08055ce32d52,39,50),(0x994421fb435876a710bbc,39,55),(0x7372327bbd12fca84bb2c1,39,59),(0x4a56d495a3a27d6ddb492,40,40),(0x7307b36d06b8f1bc93ae6c,40,48),(0x272212e014330d774f89da,40,50),(0x36a1b7e0e16eaefd707af5,40,52),(0x2acadfd3a08f4ecded33e4,40,53),(0x4e10a3d41a1aa8ed7ce12a,40,57),(0x9e18f9dd5539dc07ac61dc,40,58),(0x1df1d1034b3eda5450eb00c,41,48),(0x215b7c8064657eee94a851,41,57),(0x64b981e72f767625e16deb,42,52),(0x1414dd62408523a2be02cc6,42,57),(0x8cd61fa1bf7f5fe32fc22b,43,45),(0x195efd8f998f4327997689a,44,52),(0xd4f45d0346a9be490ea7a69,45,55),(0xc18736469ab3b480683ab31,46,56),(0x5f736657df7940976cc4f17,46,60),(0x25b9a47df835ae70dd7d8e4,49,55),(0x1203c0fd4fd07a9067020abf,50,56),(0x1172115b4dc94374643012e5,53,58),(0x3657243c6c78c70f0d3aa46,54,60),(0x2ec518d6cf13887b96f9a5a,55,55),(0x28a58492926f490a01ff66e,56,56),(0x170f658e88ecc7fa2c3b19f,56,58),(0xa919a0e4c66761ba169652a,58,60),(0x16176730e81e04e53da9d60,59,59),(0x955cf3c13798542e9d0e53c,59,60),(0xb48bbe99ff3f608a6121baa,60,60)]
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
theorem conclusion : AffineWireTree.Solves t12601 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12601

namespace W113Vega13.C00.N12605
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12605
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12605.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x247ee,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x29563,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,21510,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,10909,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,16915,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,50417,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13801360134020308012d02]⟩,⟨2,0x277c3,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013801360134020308]⟩,⟨2,92667,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404013b02]⟩,⟨2,0x2f269,0x1001010101120,[.raw 2 0x1f7775f 8 0x13b020133022404]⟩,⟨2,82623,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x13a02053b053905350a340f30052d0a220420041e02100a0b1917]⟩,⟨2,51298,0x1101002010011,[.raw 2 0x177fdf5 12 0x1360134012d060138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12605.length) := [(7292,0,0),(15513,0,1),(16551,0,2),(16316,0,3),(14893,0,4),(15092,0,5),(15460,0,6),(15507,0,7),(15112,0,8),(15338,0,9),(16085,0,10),(16959,0,11),(17061,0,12),(0x5e5ae,0,46),(7526,1,1),(15504,1,2),(15519,1,3),(15750,1,4),(15855,1,5),(16101,1,6),(15948,1,7),(15971,1,8),(15183,1,9),(15684,1,10),(15812,1,11),(15228,1,12),(7668,2,2),(15077,2,3),(15964,2,4),(15854,2,5),(15781,2,6),(16016,2,7),(15927,2,8),(15244,2,9),(15082,2,10),(15458,2,11),(15204,2,12),(8377,3,3),(16035,3,4),(15753,3,5),(15562,3,6),(15839,3,7),(15724,3,8),(15761,3,9),(14947,3,10),(15241,3,11),(15823,3,12),(0x1c7b9f,3,35),(7723,4,4),(15324,4,5),(15377,4,6),(15412,4,7),(15269,4,8),(15746,4,9),(16186,4,10),(15976,4,11),(16190,4,12),(0xe8fbb,4,52),(7784,5,5),(15504,5,6),(15316,5,7),(15539,5,8),(16011,5,9),(15923,5,10),(15592,5,11),(15742,5,12),(7688,6,6),(15229,6,7),(15480,6,8),(16112,6,9),(15781,6,10),(15429,6,11),(15689,6,12),(7695,7,7),(15293,7,8),(15736,7,9),(15688,7,10),(15934,7,11),(16350,7,12),(0x2c0b0,7,34),(0x237728,7,48),(7739,8,8),(16008,8,9),(15887,8,10),(15562,8,11),(15715,8,12),(7853,9,9),(15773,9,10),(15305,9,11),(14924,9,12),(7815,10,10),(14804,10,11),(14608,10,12),(7807,11,11),(15848,11,12),(0x1774b8,11,48),(0x77e20,11,53),(8001,12,12),(0xf5a89,14,35),(73575,14,57),(0x8be95,15,35),(20706,16,48),(0x42d66,17,35),(0xc2310,18,35),(0x223f8,20,35),(0x374a5,22,35),(22820,23,52),(0x70398,24,34),(0x48d32,24,35),(0x1951d7,24,36),(0x1ce6c,24,43),(49976,24,52),(73331,26,35),(0x4013b,26,46),(0x6868d,29,52),(0x4ff7e,29,57),(0xab1ca,32,36),(0x288d8,32,52),(7792,32,53),(45983,34,40),(0x2083bb,34,59),(23040,35,38),(0xc3425,35,54),(0x1e8e5e,35,59),(0x29178,36,48),(0x474af3,36,51),(0x3f01b,36,55),(11301,40,46),(16421,40,48),(21478,40,51),(14288,40,53),(12570,40,54),(5995,40,57),(25965,40,58),(5084,42,57),(0x78b8a,43,51),(0x26009,43,55),(0xa93ee,43,57),(0x86b54,45,46),(0xdb0c2,45,48),(0x444c2,45,57),(15198,45,58),(0xa6b6f,46,48),(0x62e16,46,50),(0x22575,46,51),(0xb18d2,46,52),(0x4ab72,46,54),(0x279cc,46,58),(0x83714,48,56),(0x9ddc1,48,59),(56419,51,53),(0x356a2,52,53),(0x6f678,52,56),(0x100841,52,57),(0x46920,53,55),(0x38c42,53,57),(0x2e29b,53,58),(45977,54,54),(59362,55,57),(0x25a2c,55,58),(2344,56,56),(0xa29bf,56,57),(49012,57,58),(0x2c5ea,58,58),(82143,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(918,![14,5,16,14,-12,-11,-11,3,-11,-10,-19,26,40]),(1620,![40,25,-10,-14,12,-3,-19,-7,-3,14,-19,-24,-2]),(511,![28,-5,-9,3,40,-20,-20,16,-20,-27,5,15,30]),(645,![28,-19,-30,-15,26,19,19,19,19,-11,-13,-23,-40]),(5487,![3,6,11,-40,-5,-3,0,0,-3,-8,6,9,-5]),(48857,![0,2,-2,-2,2,-3,4,0,-3,3,-3,-2,2])]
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
theorem conclusion : AffineWireTree.Solves t12605 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12605

namespace W113Vega13.C00.N12606
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12606
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12606.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x841419d5daa4daa8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x2c99806ba4576f666,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x3818a7bd180db36e2,0x110101020001,[.raw 2 0x35ddffd 10 0x13b0201350203020206]⟩,⟨2,0x4a2ccb231e8317a5e,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0xe73373fcb44f1682,0x111211000011,[.raw 2 0x3575ff5 23 0xa3905380f340530052b041f021d021b02191413013202]⟩,⟨2,0x33200f39b074c4810,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1380136013406012d020304]⟩,⟨2,0x2919905ba76577378,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13801360134020308012d02]⟩,⟨2,0x10f1686d400e4e704,0x110101010002,[.raw 2 0x35dddff 8 0x13b020131020304]⟩,⟨2,0x2bbfd2dc82fdea062,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013b020304]⟩,⟨2,0x1728dbfdf26cd7f9c,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013b02]⟩,⟨2,0x649e85df6ea146f8,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x246347304ef058676,0x1101002010011,[.raw 2 0x177fdf5 12 0x1360134012d060138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12606.length) := [(0x1b051ca085cc7effc,3,40),(0x2e42208ba9d3258d04,3,50),(0x3a1f363d013844dc56,7,48),(0x9e034bc14b09e0bca,11,50),(0x2a0f867f9dbf9f0ff0,11,54),(0xbe0359a95b9d8f882,13,52),(0x145d08b43c1015b81c,14,35),(0x51a09250be2fd242,14,52),(0x272cf0f2fed5af9c2,15,52),(0x6d9e2d9df9e15b268,16,50),(0x63f8b60ef33ed482,16,52),(0x146f63b89bc39994,16,54),(0x384a1730dcf5157ba,17,53),(0x111da584ab7e1d22fc,18,35),(0xbf6b49bc071456e4,18,53),(0x15be6c32bc94ce130,21,52),(0xca4b2efc50bd310c0,22,35),(0x4026e4ace0b62a4d8,22,52),(0x5510766db5d06078c,23,53),(0xc180830b53c4b1b0,23,57),(0x10d9d26ce821382c54,24,35),(0x836c6fb7449167e0c,24,50),(0x85494abdd85e88794,24,53),(0x34e381c4033a85f8e,26,53),(0x487e4cd307159de2e,27,53),(0x733f1c95e16ff647c,28,53),(0x243282dae522b9f80,28,57),(0xd615d12789b0f8718,29,36),(0x46e18793c6b6f3be,29,39),(0x1ed9770a58e8d72a2,29,56),(0x10fbfd2242a470ec8,30,57),(0x1761fe02e89404974,31,48),(0xf577897c62b853b90,32,36),(0x78f110e07c348f9f6,32,52),(0x396d6b314ac61bf04,32,57),(0x6cc083fbbeb32b740,34,46),(0x15dc75bf8b3e61cd8,35,38),(0x497beda13ae0ccc8,35,39),(0xed7df9a2c486beb2,35,40),(0x28a0115f7d1640452,35,42),(0x194ed1a9ecfdce59f0,35,54),(0xa3b6ad6273d3d8aac,36,51),(0x55d8bbecde11ad63,39,44),(0x21544db7a451fe27,39,53),(0xb322215ead74d463,40,48),(0xdae0781c2b19642,40,50),(0x4fd65cd5feb5629f,40,54),(0x10ed54d766545322f,40,59),(0x8b808591ed73ee316,43,46),(0xe4cee01f1249b5509,43,55),(0x2606945342f33fb1b,43,59),(0x4dd8922f9f6cdb4c7,44,44),(0x96f2590b3d494f401,44,48),(0x23a79949e288843ce4,45,45),(0x21ecc8dcdaf91eb3d7,45,48),(0x13eb8279b523eecf72,45,52),(0x261cc4b5b59a020bf9,45,54),(0x77e6eaab37cbada0,46,47),(0x298c19829c86b08fa,46,48),(0x68ae53d188f486ffb,46,52),(0x10dca9cff3edc389a6,46,54),(0x358ee2815cd5bebb8,46,55),(0xc697a8e9d5e50e22a,47,53),(0xfed28dc0898e03349,48,57),(0xf771e83216b69e9cf,49,53),(0xa58d1591e55ab7ac9,50,50),(0x702ad9c16fe1ee60b,51,58),(0x24e89cfa7a456953c,52,55),(0x24bb34e2ea25d3944,52,59),(0x61cc48d336482878f,53,54),(0xb889a558bb9bee8b7,54,54),(0x44f88c9dcdba12602,54,55),(0x8e8126aa0f3c825a1,54,57),(0x2745ea4a77aed8389,55,58),(0x5ff0cde60f1394e81,56,56),(0x8adeec29e6951143f,56,57),(0x3c5a1348f2ab1f483,56,59),(0xe802545aaee50c16f,57,59),(0x6fa3984055b1e2f39,58,59),(0x8e62c13fec72f61d9,59,59)]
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
theorem conclusion : AffineWireTree.Solves t12606 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12606

namespace W113Vega13.C00.N12608
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12608.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x34439e7,0x110012001111,[.raw 2 0x35f7f55 12 0x12d02030401380136013406]⟩,⟨2,0x9f2a4dd,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013801360134020308]⟩,⟨2,0x7e193e4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x981b4ff,0x1000100121100,[.raw 2 0x1fdf75f 29 0x132020a3a053905360f35233305301e2d052c0128021d021908182d19]⟩,⟨2,0x74217fb,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩,⟨2,0x91df141,0x1101001010021,[.raw 2 0x177ddfd 16 0x1360134012d06013a01380136022208]⟩,⟨2,0x9110788,0x1000010200111,[.raw 2 0x1ff7fd5 29 0x13b0241391438193614353734052e0a2b2620061d121c08180a147819]⟩,⟨2,0x2407430,0x1000110101120,[.raw 2 0x1fd775f 16 0x13b013a01380136013402030c013302]⟩,⟨2,0x84a155,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0xca7c10,0x110210001110,[.raw 2 0x35f7f57 10 0x13a02012f012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12608.length) := [(0xd5848,0,0),(0x1ab2b2,0,1),(0x1ab0bd,0,2),(0x1aafd0,0,3),(0x1aaf35,0,4),(0x1ab320,0,5),(0x1ab1e4,0,6),(0x1aae29,0,7),(0x1ab334,0,8),(0x1ab12f,0,9),(0x1aafad,0,10),(0x1ab036,0,11),(0x1aaf41,0,12),(0x924535dc,0,53),(0xd586c,1,1),(0x1aaefd,1,2),(0x1ab17e,1,3),(0x1ab3a5,1,4),(0x1aaf00,1,5),(0x1aaff0,1,6),(0x1ab27d,1,7),(0x1aaee4,1,8),(0x1aadcd,1,9),(0x1ab1c3,1,10),(0x1ab2d2,1,11),(0x1ab1f1,1,12),(0xd58b3,2,2),(0x1ab24b,2,3),(0x1ab308,2,4),(0x1aaeaf,2,5),(0x1aafe3,2,6),(0x1ab364,2,7),(0x1aaea9,2,8),(0x1aaf06,2,9),(0x1ab160,2,10),(0x1ab163,2,11),(0x1ab1e0,2,12),(0xca8d7457,2,58),(0xd59d4,3,3),(0x1ab1a7,3,4),(0x1aae90,3,5),(0x1aaf80,3,6),(0x1aaf63,3,7),(0x1aae94,3,8),(0x1ab139,3,9),(0x1ab175,3,10),(0x1ab084,3,11),(0x1ab453,3,12),(0xd56d1,4,4),(0x1ab063,4,5),(0x1ab17d,4,6),(0x1aac56,4,7),(0x1ab089,4,8),(0x1ab46c,4,9),(0x1ab0d6,4,10),(0x1ab03b,4,11),(0x1ab2fa,4,12),(0xd5a66,5,5),(0x1ab150,5,6),(0x1ab125,5,7),(0x1ab4ba,5,8),(0x1aaed1,5,9),(0x1aafc7,5,10),(0x1ab122,5,11),(0x1aad63,5,12),(0xd5902,6,6),(0x1ab2c5,6,7),(0x1ab150,6,8),(0x1aad5f,6,9),(0x1ab07f,6,10),(0x1ab32a,6,11),(0x1aaeb7,6,12),(0xd5781,7,7),(0x1ab13b,7,8),(0x1ab64e,7,9),(0x1ab0a0,7,10),(0x1aaf1b,7,11),(0x1ab032,7,12),(0xd5a5a,8,8),(0x1aaed1,8,9),(0x1aafd3,8,10),(0x1ab11e,8,11),(0x1aad71,8,12),(0xd59e1,9,9),(0x1ab272,9,10),(0x1aadc9,9,11),(0x1ab1e8,9,12),(0xd5887,10,10),(0x1aafdd,10,11),(0x1ab1c2,10,12),(0xd597e,11,11),(0x1aafd5,11,12),(0xd5ab7,12,12),(0x11b63038,14,35),(0xdb4249a,14,48),(0x1c78d4fc,17,35),(0x210ef56,22,59),(0x1ab12be6,24,35),(0x1381e1fa,24,43),(0x124101ee,24,46),(0xc61f7db,24,48),(0x840e9a4,24,53),(0xa5fe21e,24,58),(0xee31eb7,26,59),(0x9d2624b,29,57),(0x181ac060,31,35),(0x1126f9f8,31,48),(0x17fc8c10,32,59),(0xa29dcb8,34,56),(0x45327bb,35,38),(0x4609869,35,39),(0x4431c5e,35,40),(0x22075e9c,35,44),(0x88b761a1,35,46),(0x2a8905f6,35,57),(0x60bf1d76,35,59),(0xd23be0,40,48),(0x2e1cf38,40,54),(0x4dab0c9,43,44),(0x1312b697,43,48),(0x11acc9ab,43,51),(0xbe176b9,43,52),(0x2e3b44b2,43,57),(0x3ab46cd9,44,46),(0x4b4ea6d,44,48),(0xbf1b521,44,53),(0x1222097d,44,58),(0x19d1ec98,45,46),(0x10593acf,45,48),(0x15ec6ef5,45,53),(0x17e1bffe,45,58),(0x1854b46c,45,59),(0x3e6de630,46,48),(0x3616f406,46,51),(0x7afcfea,46,54),(0x1155d31f,46,57),(0x716d6f2,47,52),(0x620f9426,48,52),(0x44c90cf2,48,56),(0xb6aca86d,48,57),(0x68eadbc1,48,59),(0x1e9e9cbd,49,58),(0x2c4323bb,49,59),(0x1213a1d3,50,50),(0x30327854,50,54),(0x97052818,50,58),(0x1d230a29,51,53),(0x144db15e,51,54),(0xe748187,51,57),(0x40594f99,51,59),(0x16b4ef0f,52,53),(0x19167955,52,54),(0x37348b3,52,55),(0xb7f9ed5,52,56),(0x19d9b3b1,53,57),(0x131b0832,53,59),(0x1a015e15,54,54),(0x17ad9db9,54,55),(0x11ea4605,54,58),(0x447d52d2,54,59),(0x2b1a8c9d,55,59),(0x4d8700f,56,58),(0x3a739695,57,58),(0x18b4f76e,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2c552,![19,-13,-29,5,40,-7,-16,31,-7,-35,5,10,1]),(0x9896e,![32,6,-40,5,30,1,-12,1,1,-40,6,22,11]),(0x95144,![10,-8,-9,-28,-19,34,20,3,34,-14,-12,8,-40]),(0x7f046,![15,-31,-13,11,13,25,-32,-6,25,23,0,-40,10]),(0xbb9f6,![40,-28,-25,5,19,-3,-22,9,-3,-13,16,12,21]),(0x3198e,![30,15,-24,-32,5,28,-3,-21,28,0,-8,-2,-40]),(19870,![1,-1,15,17,2,8,7,-29,8,-40,-12,17,5]),(0x1b8e64,![8,14,-5,-12,-25,-11,11,8,-11,-2,8,40,-4])]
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
theorem conclusion : AffineWireTree.Solves t12608 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12608

namespace W113Vega13.C00.N12610
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12610
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12610.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4d16434,0x110012001111,[.raw 2 0x35f7f55 12 0x12d02030401380136013406]⟩,⟨2,0x9e631de,0x1000100111200,[.raw 2 0x1fdf57f 29 0x13202233c053a1e3905381e37053514332d2d01273223061b06186419]⟩,⟨2,0x5eef525,0x2000100111100,[.raw 2 0x3fdf55f 17 0x13202013901340131012e012d012b020d]⟩,⟨2,0x47d1dcf,0x1000100121100,[.raw 2 0x1fdf75f 25 0x13202053c0a3b1e35233305301e2d0128061f021a04183215]⟩,⟨2,0x6a4790a,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013801360134020308]⟩,⟨2,0xfbc494,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13801360134020308012d02]⟩,⟨2,0xc0b2a1d,0x1101001010021,[.raw 2 0x177ddfd 16 0x1360134012d06013a01380136022208]⟩,⟨2,0x481eb41,0x110210001110,[.raw 2 0x35f7f57 10 0x13a02012f012c012b06]⟩,⟨2,0x2e44f4c,0x1021010000111,[.raw 2 0x1f77fd5 10 0x13702013b0224022306]⟩,⟨2,0x2ff3166,0x1001010200111,[.raw 2 0x1f77fd5 10 0x13102013b0224022306]⟩,⟨2,0x437bda7,0x1001010100211,[.raw 2 0x1f777f5 10 0x13102013b0132012d06]⟩,⟨2,0x2e8fa5,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12610.length) := [(0x66e82,0,0),(0xcdc95,0,1),(0xce1d4,0,2),(0xcdfa6,0,3),(0xce415,0,4),(0xce378,0,5),(0xcdbb1,0,6),(0xcdd1b,0,7),(0xce38a,0,8),(0xcdc0e,0,9),(0xcda60,0,10),(0xcdcf4,0,11),(0xce203,0,12),(0x66f36,1,1),(0xce46d,1,2),(0xcdd93,1,3),(0xce498,1,4),(0xce433,1,5),(0xcd85c,1,6),(0xcdbf6,1,7),(0xce415,1,8),(0xcd9b7,1,9),(0xcd859,1,10),(0xcddb3,1,11),(0xce402,1,12),(0x66f11,2,2),(0xcdf26,2,3),(0xcdb81,2,4),(0xcdb4e,2,5),(0xce1b3,2,6),(0xce269,2,7),(0xcdb26,2,8),(0xce2f0,2,9),(0xce36a,2,10),(0xce27e,2,11),(0xcde41,2,12),(0x66f62,3,3),(0xcde59,3,4),(0xce02c,3,5),(0xce247,3,6),(0xce10f,3,7),(0xce044,3,8),(0xcdf22,3,9),(0xce11c,3,10),(0xcdfa6,3,11),(0xcdcab,3,12),(0x561f7fc5,3,48),(0x5022666b,3,51),(0x66eb9,4,4),(0xcdac4,4,5),(0xce342,4,6),(0xce5b8,4,7),(0xcdb00,4,8),(0xce2a3,4,9),(0xce131,4,10),(0xce2ed,4,11),(0xcda5a,4,12),(0x80d13d4,4,52),(0x66cc1,5,5),(0xce493,5,6),(0xce3db,5,7),(0xcd978,5,8),(0xce537,5,9),(0xce5ac,5,10),(0xce283,5,11),(0xcdcc2,5,12),(0x66f06,6,6),(0xcda8a,6,7),(0xce481,6,8),(0xcdbbd,6,9),(0xcde45,6,10),(0xcdbcf,6,11),(0xce2ba,6,12),(0x66da7,7,7),(0xce3cf,7,8),(0xcd9f7,7,9),(0xcda4d,7,10),(0xcdd55,7,11),(0xce308,7,12),(0x9b3e5559,7,48),(0x66cb7,8,8),(0xce551,8,9),(0xce59c,8,10),(0xce275,8,11),(0xcdce4,8,12),(0x66d86,9,9),(0xcdd14,9,10),(0xcdc90,9,11),(0xce3f1,9,12),(0x66eed,10,10),(0xcdb52,10,11),(0xce181,10,12),(0x66e5d,11,11),(0xce29f,11,12),(0xcdd19403,11,35),(0x5edb25c5,11,48),(0x66d9c,12,12),(0x2b11a1fe,13,35),(0x47915653,14,35),(0x2cfd434,17,35),(0x231f2907,18,35),(0x2332ff13,20,35),(0xe2f3109,21,52),(0x5c6f9e2,23,48),(0x21de6d40,24,35),(0x112a943c,24,46),(0x113bf5b1,24,52),(0x7bd0dc0,27,35),(0x8cdb35a,29,52),(0x5140462,32,52),(0x3256bb,34,39),(0xd7b31b,34,40),(0x3dfe46ae,34,50),(0x185b1e3b,34,54),(0x7a468f6e,35,37),(0x168f0e76,35,46),(0x2f6ccfdd,35,54),(0x118abf6c,35,59),(0x2a63dc94,36,48),(0xae4a4ccd,36,51),(0xe99b78d,36,53),(0x8b2c675f,36,59),(0x11a25ac6,36,60),(0x3dd1769,39,48),(0x1192037,39,58),(0x3790881,40,48),(0x985e4f,40,53),(0x225e3a0,40,54),(0xdcf6d9,42,58),(0xb41fd74,43,51),(0x13df457b,43,53),(0x40553d3e,43,55),(0x7a9335c,43,59),(0x3477cbaf,43,60),(0xdfaeede,44,58),(0x65ebf03,45,54),(0x1d158147,45,58),(0x12192454,46,50),(0x16ac6d9a,46,59),(0x1ed6ac1,47,52),(0x8b249b5,47,53),(0x685e8ec9,48,49),(0x2f48790,50,54),(0x19fc1eaf,50,58),(0x1d296ad7,51,52),(0xf402737,51,54),(0xd336010,51,57),(0x168b4658,52,52),(0x1cb429a3,52,54),(0x618bff9,52,55),(0x1dce677d,52,60),(0x15125965,53,54),(0x15ca92da,53,57),(0x93632ff,54,54),(0x2ed7143c,54,55),(0x23b1221f,54,60),(0x44989bd0,55,58),(0x363d756b,57,59),(0x30d81ddb,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1ce0ff8,![2,-2,-1,0,4,-2,-3,3,-2,-3,1,2,3]),(0x4aca78,![2,0,-3,1,3,0,0,3,0,-4,-2,2,0]),(0x3aadf,![20,-12,-3,-40,-19,12,12,13,12,-1,4,20,-29]),(0x3727cc7,![3,1,-2,1,4,-2,-2,0,-2,-4,1,2,3]),(16535,![31,6,-24,11,40,-18,-18,-3,-18,-40,11,18,31]),(0x8ec22,![2,40,17,-31,-14,-9,-27,10,-9,5,-16,5,16]),(0x3b606,![25,17,-17,0,40,-12,-16,16,-12,-27,-26,13,1]),(98876,![1,-9,-11,40,13,-5,6,-18,-5,8,6,6,-3]),(0x12f6c5,![10,-13,-6,-9,-2,17,18,-8,17,-18,2,25,-40]),(0x1a00fd,![26,-24,-40,-28,14,10,1,-9,10,37,-5,-14,11]),(0x26b23,![28,39,-26,-5,-33,-40,30,35,-40,36,32,24,-25])]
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
theorem conclusion : AffineWireTree.Solves t12610 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12610

namespace W113Vega13.C00.N12611
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12611
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12611.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2185f329f46901a656f0a2ee,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013b0131012d06]⟩,⟨2,0xa95d26eed6b71f22602674ca,0x2000100111100,[.raw 2 0x3fdf55f 23 0x13202053c05390a34052d0a2b021f0212040e020d1913]⟩,⟨2,0x349a4c518f5bf06bf98b39d2,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013801360134020308]⟩,⟨2,0x52295e5d66f8ab882f8d97a4,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d02013b0132013106]⟩,⟨2,0xdb91853a0500c4516c14f00,0x2010011000111,[.raw 2 0x3df5fd5 12 0x132012d012b060134020304]⟩,⟨2,0x20c103e203f5ad913b3fac4c,0x110211000110,[.raw 2 0x35f5fd7 10 0x13a012c012b06012f02]⟩,⟨2,0x2081c17e4ffefc806fef855e,0x1001010200111,[.raw 2 0x1f77fd5 10 0x13102013b0224022306]⟩,⟨2,0x72487320bf3cacaab81f5686,0x1001010100121,[.raw 2 0x1f777dd 19 0x13102013c013b013a01360133012c0224020f]⟩,⟨2,0xdaa807248e907543fc05288,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13b0132013106012d02]⟩,⟨2,0x2ee55d3627ef5d4b5d84b524,0x110101021100,[.raw 2 0x35ddf5f 12 0x13b0132012d060135020004]⟩,⟨2,0x4758ee057fb60a50f7a5246,0x110101011200,[.raw 2 0x35ddd7f 10 0x13b0132012d06013102]⟩,⟨2,0x3d22cbc53bbc4f51bf85ae28,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13801360134020308012d02]⟩,⟨2,0x1e2a4d66893649183c930800,0x110110001120,[.raw 2 0x35d7f5f 31 0x13a020a3c37360534233214310a2f1e2c192b012a0a246423141d0c19691b]⟩,⟨2,0x28dc1f045de0ffb7736a6bc,0x1101001010021,[.raw 2 0x177ddfd 16 0x1360134012d06013a01380136022208]⟩,⟨2,0xa3bf0c23215cbf33b86f032,0x1010010200110,[.raw 2 0x1df7fd7 14 0x13c0137012c060139012f012c06]⟩,⟨2,0x2f3c8ebc8aa7f8d335ea9c7c,0x1001010120010,[.raw 2 0x1f777f7 12 0x13502013b0132012d020008]⟩,⟨2,0x2d2c6507c9f6343416495da2,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12611.length) := [(0x2865606a8560a0a9c5295b14,13,45),(0x2e08d3bc0b923d26adf3975e,13,51),(0xf23f9228b0a5324c2bbec246,13,54),(0x38a689191814e409a15b9a58,14,14),(0x21d98acf40ebc1ccdf1eedfa4,14,35),(0xf5931e6046ff9dd583ee882,14,54),(0x29e4758fcbd38eba1356cc,14,55),(0x719840e5ba42c3636ed02902,14,60),(0xbe7c40ebffb3a30773b8324,16,54),(0x1fd09a231a76823072bab112,16,55),(0x9f5a73140d9f87ddaadd677c,17,50),(0xdd4a2da4f6b4e540164f5e84,17,52),(0x5bec048b37242bb6c5299606,18,50),(0x918c9b537826e29a16967d98,18,54),(0x481964fa58fc2c1496f1a8e6,20,44),(0x2ca95698e5c5c60b616e84b4,20,52),(0x7ef2126445223d269c0f5de4,20,58),(0x54704b3cb8d805096ccba720,21,58),(0x19f8c7526f43e1bc74b35d2a,22,45),(0x543154cf9927b2e6e3ef2562,22,52),(0x3ddb23fbd8a1000fdd82937c,22,54),(0x13c87c9eb8022a709d6bfa50,23,34),(0x188a41b689cff34511370774,23,35),(0x553a0fe02e51a046e891a1f8,23,48),(0x209ecaeb7e8f37157b432c,24,24),(0x1e036e75ac181ce6990e13334,24,34),(0x857d2201c1aa8119e8e69c2a,24,48),(0x7710533bab1af0b8e3ab7796,24,53),(0x29c0331de80beeb4014cd10a,24,56),(0x1153ca609697553419b010c64,24,58),(0x894b25f6a6c3e5f08d042d1e,24,60),(0x1e291607307aa3914e0a9a64,25,25),(0x184bf0565cc4fb393a1bd884,25,29),(0x64c2d5efba5c2922a3d356ce,25,48),(0x8238df9edb466c3d04a98c70,25,53),(0x138fee2a30ebf853b0e894a8,25,57),(0xeb4a83e4241af05010cf59f8,26,52),(0x1a53c5acdaaaf85cc15e11f0,26,53),(0x1b055cdfdce025b4ec61dc644,26,60),(0x1bd5a7d7145eb4524e96e19a,28,52),(0x29c17198d3c341b57ad67b8c,29,44),(0xce556518cb3ffbae10db03a,29,52),(0x288418c245103844a36f3004,29,53),(0x8642b327eb76feb16613c0a0,31,55),(0xdc9650c302f606a4f35fa590,32,46),(0x5452950569dae78b4c57b634,32,50),(0x1659a34a4e674be08dc4f9ce,32,54),(0x1e84fd9773755fce26b5cf2e4,33,58),(0x8fe62e67aa0cae67adcd35a8,33,60),(0x38e94d1199f598cba07f4858,35,39),(0x35551550daa0ef02b7b4cbd0,35,40),(0x42ef07079db85a52fa70e2dc,35,42),(0x883aa2a878c4c17ab584c07,38,52),(0x1d04f82a43f4d406870a52,38,58),(0x14e1277d43e7f9f1b9392318,38,60),(0x339bf115cd051dd72ef7b28,39,44),(0x82e8af2acd2cfea57be7fb4,39,50),(0x1bd0fd8ed30abdebe80f3b5,39,52),(0x74b8f33ba7adaee310f6ba7,39,54),(0x6a2d00205325db6fa589437,39,55),(0xc79fb8c148987c5c9c837e5,39,59),(0xb76be1f729d1b3cf965ccc,40,40),(0x144d37fd6e8e597514cc60db,40,47),(0x163fc2440ad678f23d70cd93,40,48),(0x9236a8e1712d04f49843919,40,50),(0x1fcb3cdd244011bd7d60b064,40,51),(0x5cbce01d1cd875c608ac414,40,53),(0x452dd46a3b3d61978c3079,40,54),(0x9604faae27fb50a59a1f2b,42,52),(0x162e5309d2532ddc917fba62,42,58),(0x253f93bf6222739572182443,46,54),(0xde3b5c8e96db7777c789f4c1,55,57),(0x20ffdf05ef650ea253dddbbf,55,58),(0xf89fa86b78fcee30f386f91d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12611 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12611

namespace W113Vega13.C00.N12614
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12614
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12614.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xd54dd4be663461d019370,0x1001010200110,[.raw 2 0x1f77fd7 21 0x13b02013a0136012e022d062402230222021c0511]⟩,⟨2,0x8204f7d94077012ef1615c,0x1001010100120,[.raw 2 0x1f777df 23 0x13b02053a0536052e0a240a230a22041f061d0a030f13]⟩,⟨2,0x6963d1df16e129056a220,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x4e12eca31921388ce8a164,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x10251d8bf25e72bc9879c8,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013801360134020308]⟩,⟨2,0x12a83af3d6b94d125863f0,0x110012001111,[.raw 2 0x35f7f55 12 0x12d02030401380136013406]⟩,⟨2,0x167561fee11b2b65d716b8,0x1001010121100,[.raw 2 0x1f7775f 10 0x13a0209040133022404]⟩,⟨2,0x2fa4233fd4b198d3097848,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1380136013406012d020304]⟩,⟨2,0x1b0fb0c573a3565ff7a5e0,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13801360134020308012d02]⟩,⟨2,0x15cf9900a90e730d36d8d4,0x110101010021,[.raw 2 0x35dddfd 10 0x133022404013b020304]⟩,⟨2,0x1166ac82a5460baf4093a4,0x1101001020011,[.raw 2 0x177dff5 20 0x1360134012d06013a013801340133013002030c]⟩,⟨2,0x9d3d7fda1c545ec78ded8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩,⟨2,0x125b15ee6432d0126b282c,0x1000110101120,[.raw 2 0x1fd775f 10 0x13b0224020306013302]⟩,⟨2,0x69decff669f3a54602630,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x43f5ea3fb093b99a1cc8c,0x1101002010011,[.raw 2 0x177fdf5 12 0x1360134012d060138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12614.length) := [(0x3f248eebd138ab836288c,3,39),(0xfbe3a4b2cfb87ce84ed70,9,40),(0x4397cd8534a9e6813c554,13,54),(0x4b6475dd78fffa8cc53462,14,35),(0x6d6feae3b8a4bd14f321b0,14,45),(0x2e876d2cf21fa86552974c,14,46),(0x6a40b5a001847938039e6c,14,53),(0x118e00d9186465e23e9638,15,48),(0x579b5bcffa63b7ac13bfc4,15,58),(0x5fa4a58f0a0996b96d7a8,16,55),(0x5b62fd8d59783d4780da8c,16,58),(0x9fdcece739198e805f6c4,17,53),(0x2fff6f284033d56bab3490,18,46),(0x13855a4f5cdd8f4ed53590,18,57),(0xb677fa436a8663246f545c,18,58),(0x2194c0b91219d401a876c8,19,57),(0x714e7d9440dfd31e3d5ca,20,35),(0x518da3b0e28edff6e63284,21,52),(0x1726cf2f8a2b327e679a60,22,34),(0x311cea7aa00f781a095ea8,22,35),(0x763df478107d374a3660ac,22,43),(0x1340ca45754fff36227988,22,46),(0x64a0e3507fd8c4fafc9850,22,52),(0x34b8c3f15ebf0adc43036c,22,54),(0x7590b0a16e5553720d20,22,57),(0xb6ff697f56db5432230174,22,58),(0x34eb229b68ff1bc4d3c35d8,24,35),(0x1cb7b3330538eead5460a70,24,36),(0x70e65b1b99aa738fdecec,24,40),(0xc048eedfaf6413f42d368,24,48),(0x10ab8f9967d662af06d1f34,24,53),(0x352aa5b48f9244ad5e36c,25,59),(0xe94f02daeb76018588474,26,57),(0x213bee774b872b84312dfc0,27,36),(0x81d797e32826c576662614,27,48),(0x4cf87a3043d572753e964,28,40),(0x252b3693796c74d7a1cf1a,28,52),(0x57a1ff1c08f27ae1551de4,28,53),(0xb84bc9363d1cb6647ebb8,29,29),(0x8bae9269f108f2b48d630a,29,52),(0xcbe557777f3e920196b70,31,31),(0x5d8c732aab8cb0e8ed4ed8,31,45),(0x410593a539cd30b8810528,31,48),(0x4200771fc05116409ab730,32,36),(0x71ff7e778d5aa12616398,32,48),(0x41575e40f89917006fb69e,32,52),(0x81ac49052239a23a92fcc,32,54),(0x82ade2863273a2cbf38254,33,46),(0x6ceb7e87edc79cc8bfd730,33,48),(0x1b5dd3cc50e27309cdbca2,33,52),(0xe59874d203e51aa861c2c4,33,58),(0x14306386479cc7514cb902,34,42),(0x204728e05a048bc93d99b4,34,57),(0x59430ae9e1ef29b36f433,35,39),(0x592a207dccbfb974403f62,35,42),(0xa0eb641ef5384885132567,35,55),(0xa5977bfbb5ea85fc1a54,38,53),(0x6162f4dead4976c5e744b,39,52),(0x28b8b326e6bf1a3f4fb04,39,54),(0x19c12058cfd03fdc86fa0,39,59),(0x125b8389d813a48ca2a8,40,40),(0x708aa20b4849d132c9ec6,40,48),(0x7b10c56b99ab5d2ee945e,40,51),(0x6d74d24302fdf75f2ae34,40,55),(0x1e4cbcca183833ce91dde,40,56),(0x230ed62be599c49fc24ce,40,58),(0xdbd7c97c49296ead436f2,41,52),(0x1255426b366b2a2138f474,41,54),(0x218cc061fac4ddf5cbfb5,42,48),(0x436eef2db3642d8a7600fe,43,51),(0x13620e937af059613cf360,47,57),(0x9135274f650a4ab3a294aa,50,50),(0xb5ad9ed52bf8261d7b6012,51,54),(0x22a73b56061202aee5844e,53,54),(0x7b22f5c3a9f8a26d7efb62,53,55),(0x2c08aae2e99b1dc61074e6,54,54),(0x9fd96e574cca12232f0964,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12614 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12614

namespace W113Vega13.C00.N12615
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12615
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12615.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1ac6b2c97ac738bb7a956,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x610cc019443ff30653ec,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1380136013406012d020304]⟩,⟨2,0x1a6b7f12e047a2235f0a8,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13801360134020308012d02]⟩,⟨2,0x74a4c3ef9524afe48b4a,0x110101011002,[.raw 2 0x35ddd7f 6 0x13b02013102]⟩,⟨2,0x7dc11dffb423cfbbb614,0x110101021001,[.raw 2 0x35ddf7d 30 0x13b02233a41370a3650350a34233314304b2c02270221101a0618018219]⟩,⟨2,0x24d6c4d1c83d4eec3e990,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013b02]⟩,⟨2,0x5f1e834c677a46f28e0a,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013801360134020308]⟩,⟨2,0x11f46ce64b7c9244ff534,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x6ec86a924b1c152306da,0x110101020011,[.raw 2 0x35ddff5 10 0x133022404013a020904]⟩,⟨2,0x3122b73861a18539ab40,0x1001001021011,[.raw 2 0x1f7df75 16 0x13602013a0138013401330130020b0c]⟩,⟨2,0x1a8f6fd0c8145828da3c,0x1001002011011,[.raw 2 0x1f7fd75 8 0x136020138020b04]⟩,⟨2,0xfe7299414ea48f77f50e,0x1101002010011,[.raw 2 0x177fdf5 12 0x1360134012d060138020304]⟩,⟨2,0x1370dc187e016b136fea,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12615.length) := [(0x29064f1a9bf58c8c5f8,3,32),(0x203b20bcd6eefbb5d9f86e,3,46),(0x5ed8029b55f0130e84ff8,9,43),(0x13d3b55026620d198340c8,11,57),(0x1a424eb6230d4033bf72,13,54),(0x4ed0765dc432712e7b2e4,14,35),(0xd4ccf3265d034ec66050,14,57),(0x1ce4a932e8a59ecc8cd1c,15,48),(0x467dee423f5e04fc60de,15,52),(0xefca9ec521c3acddb0de,15,54),(0xe5c156e9b8e7d022d50e,16,54),(0x197a3a51a21f27ecfbf82,16,58),(0x298082c69705af666e5f0,17,53),(0x14a640f7e151fe8d4c31c,17,57),(0x8dd58a07810eb4ca8bac,18,35),(0x46ec5dddb28595dbb1ebe,18,53),(0x137fc1edaf16316a7f820,20,58),(0x66d3c0f459214a3c13c4,21,52),(0xc6cbf749ea2cfb03f56c4,22,35),(0x1e7a6c6446ea03d8a624,22,43),(0x8cb4369cdbe4e58a6e7a4,22,52),(0x34395e9e7d31c421def40,22,54),(0x2f1665f6854e76445799c,23,35),(0xfec3d302f3fc9fd8332,23,53),(0x947981debf966c7ab0bc,24,34),(0xd7c3dd0f7bf3c300a5788,24,35),(0x162b7c2c47cc80b1dc214,24,48),(0x4939cc6b2769faede6a6c,24,53),(0x1d1e98eecec05263bf92a,24,56),(0x2211c37808c487eb45312,24,58),(0x1bf2838f6f03618000756,26,57),(0x9f00b6623c194cfe53f8,26,58),(0x1cfc22f74a6d201a4c84a,27,53),(0xcc62bdbcfbf93a96c70,28,40),(0x779871c83df70d80bfc4,28,53),(0x1c707f702754085a2d4f6,29,53),(0x19254801548f9bc40170e,30,48),(0x127560d67798665c777b8,31,48),(0x3a23288396883ccbaa8,32,39),(0x18db36f08fed9ade5c7da,32,52),(0x1b4c1dee1326499ff70b8,33,52),(0xaf38a9e16f6093e61834,33,58),(0x58bbec35a7881b530eb8,34,38),(0xa0d6592305b958bce844,35,39),(0x91bcf66dcd39b3e65534,35,42),(0x28c64aa1ec533b92d3142,35,54),(0x9ec88ace7babc176641f2,36,51),(0x289ad9332b5093cf1d4c,38,48),(0x884bad4ac8580db30bbf,38,52),(0x20c0420d49584a4a1cc,39,39),(0x1bff9efc107bda3561dd,39,45),(0x57a4389e064d888c03e4,39,48),(0x45994507bed2142084f8,39,51),(0x432a1119bf7fa643d11d,39,57),(0x253a89acf06f60a29ee1,40,48),(0x1fbcdbb0033ac3ed3668,40,53),(0x8466794c6e1d04ae7aeb,40,59),(0x7d1e2a31f61e16f39229b,43,51),(0x835223647211141fd345a,43,55),(0x3c3baaf104c032c3736d,44,44),(0x911a6149dd2aaeaed5677,45,45),(0x6229f219ab17b40163631,45,49),(0x2f55e514cf6ae818dca96,46,52),(0x63345f92645753089d44f,46,54),(0x5f0c4cae86cf613b02f3b,47,53),(0x958f585c00067b3389f56,48,48),(0x1607b23202260aad717f,48,58),(0x15dd6b56776ce5c80705c,49,55),(0x6075d4644284807b3c9c,49,57),(0xfb2b39b2887fceabc234,50,58),(0xb68b6a759b1130b2063e,52,57),(0x19fed0dbcb1cf36cc99de,53,55),(0x3b616fcd67892bfa3480,53,57),(0x15a16f1acac955825ee9b,54,55),(0x840d35ec0e294dec7222,54,57),(0x2e9bf88fe35ba568923b1,54,58),(0x743486c0471c9ca23c90f,55,58),(0x4e6b474f26314e5a08e0d,56,56),(0x6636fd61b977e313f64e,59,59)]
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
theorem conclusion : AffineWireTree.Solves t12615 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12615

namespace W113Vega13.C00.N12617
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12617
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12617.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x166c42f42a88fb1de696,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x6525d6100fbdae2548ea,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x147d606963920078c4a6e,0x1001010110002,[.raw 2 0x1f775ff 12 0x13b02013a0132012d020308]⟩,⟨2,0x8ce1f8265f404a22098e,0x1001010111002,[.raw 2 0x1f7757f 12 0x13b020304013a0132012d06]⟩,⟨2,0x923ed65b7ffdd2f09fb8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x25a976d5003f85a32d98,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x32c05aadc5008c551e0a,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x39d8d1cbbbf0a8c6a646,0x110101000112,[.raw 2 0x35ddfd7 12 0x13a0132012d06013b020304]⟩,⟨2,0xa2ccd605c37c2f0f7f90,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1380136013406012d020304]⟩,⟨2,0x10bd8d22867c38c9ae4e,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13801360134020308012d02]⟩,⟨2,0x68b917a97479d111d94,0x2101100111000,[.raw 2 0x375f57f 12 0x1340203040132012d012b06]⟩,⟨2,0x4f2740ce4053a2eef0c4,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x9c095e74407252650bbc,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩,⟨2,0x2fb94e6a00f09762e064,0x111001020011,[.raw 2 0x357dff5 21 0x133020a3b05350f32052e052d041f021e04181411]⟩,⟨2,0x4f8ac940778c400f6c9e,0x1001002011011,[.raw 2 0x1f7fd75 8 0x136020138020b04]⟩,⟨2,0x9ecc9a00815374c831a,0x1101002010011,[.raw 2 0x177fdf5 12 0x1360134012d060138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12617.length) := [(0x4ba7779261cbb7b2d4fa,3,38),(0x2f5d9d0ccc9719e6af6,3,40),(0x2d5295c5edb0c3ddf6e8,13,34),(0x286ef66a19bea0da57d8c,13,54),(0x1128a71aefee3c905c93a,13,58),(0xb382a0868b5b60c10436,14,52),(0x7621eeaa3e859d37658,14,54),(0x238ff28f29ecdecd1d36,14,55),(0x9977c72eeaacdabcf9c0,15,34),(0x8390da7d496988b4bbd8,15,48),(0x16ce530b7e6665b215bf4,15,52),(0x14392dbeb1ab4d1f0688,16,55),(0xd8889afc7d6176acccb0,17,52),(0x13d1a325cffcf7dfcac4a,17,54),(0xd267e6214fbf0f33c5ce,18,46),(0x45e3a090e5ff53e8caa4,20,48),(0xcbde04a149e3c2ff44bc,21,52),(0xbccb28541004198606,21,59),(0x69f18e7d2340015308ec,22,34),(0x8608db09602596ab37ce,22,51),(0x9a6600da088369fd8d08,22,53),(0x29c7c85ffe7da15c13aa4,22,54),(0x19577d9574dc620eca90a,22,59),(0x1582f1b65a3833713434,24,39),(0x3a8b8392c94af37740a0,24,50),(0x28802eac46d2fde433336,24,57),(0x312fbc5c313fec2f2cb2c,24,58),(0x9b34d8c1f85bfdea4180,25,52),(0x658a4f686d823a50419c,25,53),(0x22cbcb6d10ae82e8b5f30,26,34),(0xa5ac230890a4829463a,26,54),(0x4dc4015c724846432c66,26,55),(0x1331b67db114bc983abd6,26,57),(0x32ff25db754ec5f785de,27,48),(0x414a593d4093a22753ba,28,46),(0x13c6304d57fa1131ae8c6,28,48),(0x2030fd1fc008d1eed859e,28,53),(0x64cd844019723636bb96,28,54),(0x16bd4371f8aef3f2a593a,28,59),(0x3b4e9a56161cd9969c7e4,29,35),(0x141ff7397ff9aa17b2fbc,29,36),(0x45d9ae34ff07f87ecc4e,29,48),(0x205a6193e47d0cf43200,29,54),(0x2fbb493edfecaf327366,29,56),(0x2c71fff97828b340513ca,29,57),(0x42f4a83506256e7146d3c,29,58),(0x6c7bc2e305dbcdaa16f2,30,53),(0x13d00c4c41d3faabd0898,31,48),(0xb83c3328dea4a5f9f67c,31,58),(0x104df5cbe2afea52f37d4,32,46),(0x1925848b48c6986a4c8fa,33,46),(0x20d8645155a3a40d6b04,34,38),(0xd44310a0eac35d969242,35,38),(0xa7324f651b256bb0787a,35,41),(0x334f4773d0949a47dcbc0,35,53),(0x11c6244a813c5388ffc4,38,48),(0x2ed6fac95a3a377c507,38,54),(0x3aaa3f18e769c2943162,38,58),(0x2c2fcc9470573c2a11b3,39,45),(0x33f7c01b0c65efe21122,39,53),(0x1ab8f819d514a71e7763,39,59),(0x1e35cc9c2ce50b162681,40,48),(0x2599b5f91ff177c67cf9,40,59),(0x4a7d0a1664c85f119c0,42,53),(0x18e76325c17f4e0e60b7,42,59),(0x785a057fb0ff2497b1508,45,55),(0x74a106b1a612f11d81d5e,45,58),(0x7e2cdd3a6dee07e957c,46,46),(0x5ffc2f963f6b9ea88ebde,47,53),(0x477e47e1089a4a4b6983,47,59),(0xc39f52d4cb618addb228,49,55),(0x7534645facfbbfdb8c12,50,52),(0xe358ac21266f1de446e,51,54),(0x15693e78ab569c0e8a81d,51,57),(0x1a25b94b4d6b93642ee5b,52,57),(0x1fdd17eaa41cd72861abb,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12617 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12617

namespace W113Vega13.C00.N12620
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12620
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12620.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x61103c5,0x1001010110021,[.raw 2 0x1f775fd 10 0x135012f012d06013b02]⟩,⟨2,0x83f06af,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013801360134020308]⟩,⟨2,0x99ba395,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013c013a012d06]⟩,⟨2,0x7de3738,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0xa49e725,0x110101001120,[.raw 2 0x35ddf5f 10 0x13b020135012f012d06]⟩,⟨2,0x2014cbb,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13c013a013206012d02]⟩,⟨2,0x23a7f73,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13801360134020308012d02]⟩,⟨2,0x15b606c,0x1001010111200,[.raw 2 0x1f7757f 10 0x13c02013a0132012d06]⟩,⟨2,0x54e6520,0x1101001010021,[.raw 2 0x177ddfd 21 0x1360134012d06013b01380135013002220203020d]⟩,⟨2,0x1015516,0x110210001110,[.raw 2 0x35f7f57 23 0x13d020a3a0f390a3814360f31052f0a2c0128021d1e13]⟩,⟨2,0x5a016ca,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12620.length) := [(0x67c16,0,0),(0xcf88c,0,1),(0xcfb30,0,2),(0xcfc65,0,3),(0xcf834,0,4),(0xcfb0b,0,5),(0xcfb2c,0,6),(0xcf9a8,0,7),(0xcfb31,0,8),(0xcfa9b,0,9),(0xcfa1e,0,10),(0xcfc92,0,11),(0xcfa04,0,12),(0x17a2f77a,0,46),(0xa026025c,0,48),(0x47089e0,0,52),(0x67f3d,1,1),(0xcff3a,1,2),(0xcf907,1,3),(0xcf8ba,1,4),(0xcf932,1,5),(0xcf8e6,1,6),(0xcf8ee,1,7),(0xcf8f4,1,8),(0xcf7fb,1,9),(0xcf8e4,1,10),(0xcf93c,1,11),(0xcf8da,1,12),(0x67db6,2,2),(0xcf615,2,3),(0xcfcea,2,4),(0xcf8ef,2,5),(0xcf8c0,2,6),(0xcf9a4,2,7),(0xcf8a3,2,8),(0xcf6db,2,9),(0xcf9e2,2,10),(0xcf47e,2,11),(0xcf8e0,2,12),(0x41700240,2,48),(0x9f48b040,2,52),(0x67cd6,3,3),(0xd000b,3,4),(0xcfa1f,3,5),(0xcfa42,3,6),(0xcfa17,3,7),(0xcfa06,3,8),(0xcf804,3,9),(0xcfb01,3,10),(0xcf59d,3,11),(0xcfb5d,3,12),(0xa24220db,3,46),(0x67a8f,4,4),(0xcfa65,4,5),(0xcfa55,4,6),(0xcf8ac,4,7),(0xcfa46,4,8),(0xd00cf,4,9),(0xcf836,4,10),(0xcfdd6,4,11),(0xcfad4,4,12),(0x67d12,5,5),(0xcfa40,5,6),(0xcfad6,5,7),(0xcfa4c,5,8),(0xcfad7,5,9),(0xcfa7e,5,10),(0xcfaf8,5,11),(0xcfa96,5,12),(0x67d2b,6,6),(0xcfaec,6,7),(0xcfa4d,6,8),(0xcfac3,6,9),(0xcfa92,6,10),(0xcfafc,6,11),(0xcfab9,6,12),(0x67d6d,7,7),(0xcfaf4,7,8),(0xcfaaf,7,9),(0xcfab8,7,10),(0xcfc2e,7,11),(0xcfa0c,7,12),(0x67d29,8,8),(0xcfad9,8,9),(0xcfa90,8,10),(0xcfafe,8,11),(0xcfacf,8,12),(0x6798a,9,9),(0xcfbf3,9,10),(0xcf827,9,11),(0xcfad7,9,12),(0x67d1f,10,10),(0xcfc7e,10,11),(0xcfa8a,10,12),(0x67b7c,11,11),(0xcf9c2,11,12),(0x356b0777,11,48),(0x67d28,12,12),(0xad90ad,13,35),(0x1bb4748c,14,35),(0xa37500d,14,61),(0x37c9f019,15,35),(0x5bdd57e,15,48),(0x14260c8,17,35),(0x6b15db0,17,48),(0x5d8d344f,19,35),(0xc50df5,20,35),(0x24ccd44,22,48),(0xebee4b,22,61),(0x3d702e,24,43),(0x7e52b01,24,48),(0x6e58b05,25,52),(0x1d723ed,26,52),(0x83de101,27,34),(0x7dce2c8,27,43),(0x1f7066,28,40),(0xc2a9692,28,48),(0xd01c4b,29,40),(0x16fc4cc5,29,52),(0xe0a31,29,58),(0x88d22b8,30,48),(0x98408fa,31,48),(0x15757454,31,61),(0x1574b14d,33,52),(0xfa44097,34,45),(0x3ab8cd45,34,51),(0x153676a3,34,54),(0x2db382a4,34,55),(0x114700f63,34,60),(0x42b0e3b,35,40),(0x65d2b1b,35,46),(0x3267cfbd,35,51),(0x28f61a19,35,55),(0x4867bb47,35,61),(0x1addc71,36,40),(0x99984495,36,51),(0x34c1e,40,40),(0x910ac8,40,46),(0x1b01069,40,53),(0x1e34d2f,40,58),(0x49c8bc,40,61),(0xba3b7b,42,48),(0x39db2059,43,45),(0x240a85cc,43,51),(0x8a49a8c,43,53),(0x2b040d7b,43,60),(0x23c61e69,44,46),(0x14a36f30,44,52),(0xebe64e4,45,57),(0x3f30f405,46,47),(0x178a1671,46,60),(0x1593c00c,47,53),(0x4448d45d,51,54),(0x148fabb8,52,54),(0xf848ed1,53,57),(0x7da4eda,54,54),(0x2a7e4fc1,54,55),(0x1fe85e9,54,57),(0xbab54d5,54,60),(0x317e2a6,56,58),(0x2d98a81c,57,61),(0x421c53c,58,58),(0x32dcc682,58,61),(0x348dcbf7,59,61),(0x1c37147,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2592d,![40,-5,6,-10,30,-26,-26,17,-26,-36,-6,40,34]),(0x16ef061,![1,-2,4,1,-4,-1,-1,-2,-1,4,0,1,3]),(0x741f7,![15,8,-15,-40,-24,1,1,23,1,19,9,15,-9]),(0x52b50d8,![0,1,-2,0,-2,3,3,-3,3,0,0,-1,-4]),(0x549f3,![14,0,-28,-27,40,1,1,6,1,-32,12,-31,0]),(0xf8e55,![26,12,-21,-29,-19,-4,-4,19,-4,40,4,-3,-4])]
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
theorem conclusion : AffineWireTree.Solves t12620 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12620

namespace W113Vega13.C00.N12621
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12621
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12621.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2b994c6,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013c013a012d06]⟩,⟨2,0x2e89611,0x1001010110201,[.raw 2 0x1f775fd 14 0x13d013c01340130012d0a013b02]⟩,⟨2,0x6e39e64,0x1001010110021,[.raw 2 0x1f775fd 10 0x135012f012d06013b02]⟩,⟨2,0x2447ef9,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0xd8e51b,0x1001010111200,[.raw 2 0x1f7757f 10 0x13c02013a0132012d06]⟩,⟨2,0xa321211,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x7130b51,0x110102001110,[.raw 2 0x35dff57 8 0x13b02013d020704]⟩,⟨2,0x1c3e3a9,0x110101001120,[.raw 2 0x35ddf5f 10 0x13b020135012f012d06]⟩,⟨2,0x59d66f2,0x1001100111200,[.raw 2 0x1f5f57f 10 0x13c013a013206012d02]⟩,⟨2,0xfbf251,0x111011000211,[.raw 2 0x3575ff5 10 0x13c013a012d06013202]⟩,⟨2,0x23a3c3,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x5ff3ef,0x111001020011,[.raw 2 0x357dff5 8 0x13302013c022404]⟩,⟨2,0x802856c,0x1101001010021,[.raw 2 0x177ddfd 21 0x1360134012d06013b01380135013002220203020d]⟩,⟨2,0x57ab368,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013801360134020308]⟩,⟨2,0x45471dd,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12621.length) := [(0xb6601,0,0),(0x16d1b5,0,1),(0x16d198,0,2),(0x16cf69,0,3),(0x16ce2d,0,4),(0x16cf23,0,5),(0x16cf00,0,6),(0x16d0a5,0,7),(0x16cf2a,0,8),(0x16d282,0,9),(0x16cdc6,0,10),(0x16cee0,0,11),(0x16cedd,0,12),(0x46b47bb,0,48),(0xb692c,1,1),(0x16c81b,1,2),(0x16cf0e,1,3),(0x16d102,1,4),(0x16ce7d,1,5),(0x16ce3d,1,6),(0x16d5cc,1,7),(0x16ce68,1,8),(0x16d3bb,1,9),(0x16d019,1,10),(0x16ce29,1,11),(0x16d0d6,1,12),(0xb69a5,2,2),(0x16d36f,2,3),(0x16cc2b,2,4),(0x16d18c,2,5),(0x16d1ba,2,6),(0x16cbe7,2,7),(0x16d1cf,2,8),(0x16cd98,2,9),(0x16d236,2,10),(0x16d434,2,11),(0x16ce7f,2,12),(0xb69b0,3,3),(0x16d34e,3,4),(0x16cfa6,3,5),(0x16cfdf,3,6),(0x16c966,3,7),(0x16cfc1,3,8),(0x16cc9f,3,9),(0x16cb1b,3,10),(0x16ca9d,3,11),(0x16d06a,3,12),(0xf91660,3,32),(0x6051666c,3,46),(0x189cccd4,3,55),(0xa3a80ff,3,56),(0x589c7290,3,57),(0xb6bc0,4,4),(0x16cfff,4,5),(0x16d007,4,6),(0x16cf3e,4,7),(0x16cfc2,4,8),(0x16cc8b,4,9),(0x16cbf7,4,10),(0x16c917,4,11),(0x16ce8e,4,12),(0xb67c8,5,5),(0x16cfa2,5,6),(0x16cd26,5,7),(0x16cf91,5,8),(0x16cb83,5,9),(0x16d064,5,10),(0x16d152,5,11),(0x16d04c,5,12),(0xb67c2,6,6),(0x16cd2a,6,7),(0x16cf9a,6,8),(0x16cb69,6,9),(0x16d050,6,10),(0x16d14e,6,11),(0x16d03a,6,12),(0xb69da,7,7),(0x16cd24,7,8),(0x16d43d,7,9),(0x16cf33,7,10),(0x16cce7,7,11),(0x16d144,7,12),(0x142f492,7,40),(0xb67cc,8,8),(0x16cb8b,8,9),(0x16d065,8,10),(0x16d14d,8,11),(0x16d05e,8,12),(0xb6c8c,9,9),(0x16d056,9,10),(0x16cff4,9,11),(0x16d475,9,12),(0xb67f6,10,10),(0x16d0d2,10,11),(0x16cd19,10,12),(0xb693a,11,11),(0x16cca9,11,12),(0x117132b2f,11,35),(0x53e230b0,11,48),(0xb6681,12,12),(0x243e7b5e,13,34),(0x8aa82cf,14,35),(0x229bdd7,15,48),(0x28b7a7a,18,46),(0x4ad2637,20,35),(0xa12533b,22,48),(0xf27941e,23,48),(0x13a7669,23,52),(0x23942b,25,48),(0xeb3dc6c,25,52),(0xcc2c51b,28,48),(0x201792ef,29,52),(0x671aee9,32,52),(0xb46e12f,33,34),(0x1245104e,33,35),(0xe57b040,33,52),(0x302ee3e,34,41),(0x67c5818,34,54),(0xfa4f647,34,55),(0x1143413a1,34,60),(0x231d7e0,35,41),(0x4874e14,35,42),(0xd0b1a1a,35,51),(0x3ac8d23e,35,53),(0x73c5ec8f,35,59),(0x481c09a0,36,51),(0x263f1196,37,48),(0x154a0ea,40,44),(0xd72132,40,47),(0x34e84da,40,51),(0x23f7630,40,53),(0x16f3db,40,54),(0x534a871,40,61),(0xd0540d,42,48),(0x43cd0dfb,43,45),(0x1a0095ed,43,51),(0x518d7ede,43,60),(0x2fcc8ef,44,46),(0x27c4654,45,61),(0x41af26b,46,47),(0x8f1b34,46,61),(0xd7f5bde,47,48),(0x61084b5,47,51),(0x799905e,48,48),(0x284c26bb,50,52),(0x4f13b63c,51,54),(0x175467bc,51,61),(0x162a85f8,52,56),(0x458c9283,52,60),(0x7bf977e,52,61),(0xb2aeee,53,54),(0x80031ca,53,58),(0x749936dd,53,61),(0x19fed5c0,54,55),(0x32dcab4a,54,60),(0x3468b5e,58,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3947c89,![2,0,0,0,3,-2,-2,1,-2,-3,0,4,2]),(59021,![25,4,-3,2,25,-21,-21,7,-21,-28,1,40,20]),(42673,![0,2,29,9,-40,-8,-8,-7,-8,28,-3,25,23]),(0xd62af69,![2,2,0,-4,0,-1,-1,0,-1,1,0,-1,0]),(0x33c97,![12,-3,12,5,1,-18,-18,-10,-18,-7,14,16,40]),(0x83ad5,![40,-12,-14,3,32,5,5,-29,5,-22,-9,-38,3]),(0x33017,![9,33,-32,-3,15,-17,-17,31,-17,40,-12,-27,16]),(0x882c5,![20,-30,-40,29,3,7,7,28,7,2,27,23,-2]),(0x3bc42,![17,-28,40,15,-14,-13,-13,-23,-13,28,8,6,22]),(0x1e8b3,![36,40,-28,17,27,-28,-28,7,-28,4,-9,35,25]),(0x50e6e,![8,-10,3,38,40,4,4,-30,4,-29,-23,-34,5])]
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
theorem conclusion : AffineWireTree.Solves t12621 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12621

namespace W113Vega13.C00.N12622
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12622
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12622.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3bef38b2e6391afd732650e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x376932895507fec562118c,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0xc7bd6fde75b56b6cc6ecf2,0x1000100120100,[.raw 2 0x1fdf7df 10 0x1390201330207020306]⟩,⟨2,0x1b8c7839f1e71a313c8781a,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x14b617f1ccbaaa1db8f402,0x110101001120,[.raw 2 0x35ddf5f 8 0x13b020135020004]⟩,⟨2,0x353f33547e2091889080530,0x110201000011,[.raw 2 0x35fdff5 22 0x13c02012a01290128012701261421141a461801af11]⟩,⟨2,0x104f3df5d269d7b4450c288,0x1001010110021,[.raw 2 0x1f775fd 8 0x135020004013b02]⟩,⟨2,0x18959844a6875561847edb2,0x1001010110120,[.raw 2 0x1f775df 23 0x53b0a3714350a2c0220041a0218020e1911013c020304]⟩,⟨2,0x2f57de922d65460f899fd8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013c02]⟩,⟨2,0xbba09620a990ced15ebbfc,0x1101001010021,[.raw 2 0x177ddfd 21 0x1360134012d06013b01380135013002220203020d]⟩,⟨2,0x9d92be749179acceab0d76,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x204cbe3cb9c15bbee0130,0x2011011001011,[.raw 2 0x3d75f75 12 0x12b02030401340132012d06]⟩,⟨2,0x39400bd35c5da370de030c,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x33b7f5af26abe8ed46198,0x111011021011,[.raw 2 0x3575f75 10 0x1330207020306013902]⟩,⟨2,0x12cceb65bc7813c4d1120c,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13801360134020308012d02]⟩,⟨2,0x10a70702bcb1f7d43691b2c,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1380136013406012d020304]⟩,⟨2,0xe27f25ba9a5f52641f7b36,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x422f92ff9b27a7c52504ac,0x1001001011021,[.raw 2 0x1f7dd7d 21 0x13602023b0138013502340130022d042202070311]⟩,⟨2,0x133f56f5a0e0d1ce6aa4abc,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13702012c020304]⟩,⟨2,0x308689b395fbe28876d14e,0x1001002011011,[.raw 2 0x1f7fd75 8 0x136020138020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12622.length) := [(0x13f281cfd0bc2c9e55d5872,3,38),(0x391427ac7aefb43545e6b8,3,39),(0x1b0f493f2842204a1a4fa0,4,40),(0x97ecb51fe8ca239e34b8d0,9,39),(0x8d9254b6c1d178d8f5fa798,13,35),(0x3ee5c9fa8c3a993ffea7878,13,54),(0x2755e5085d8d5f2ce3d25e,13,55),(0x2fb00a3e76e9820b20188cc,14,45),(0x7f2e9c44cc9509d5e3ce3c,15,34),(0x1843b38c106b96a52fe088,15,35),(0x39d68999bebb8fc70842cc2,15,52),(0x43e6da63ba6933b59dd508,18,46),(0x476db5d4da6c7c9874b1868,19,35),(0x9e8f2d9851a39608193a16,20,48),(0x2973a14f7ae9f602256b4a8,21,35),(0x1b7dab61c87f88bb8625ae0,21,60),(0x6cb49b7c713ea5e26f9944,22,22),(0x6f79ecea054d827de825d4,22,26),(0x64b55c1400d63f9f644def0,22,45),(0x1f09789818bcab1cad4654a,22,54),(0x1e874e7b4bf55c1b2e62d76,23,52),(0x714b4153bf74f00aea436,23,53),(0x130f40cfc53d92e0be1581c,24,24),(0xc7352f161fe2258094d4fc,24,28),(0x2118951adf89600e7780e2,24,39),(0x15e2375de7f384c1a0e7da,24,40),(0x2a064836d9ba25c25478bfc,24,52),(0x653cc5d4311719df71cadd4,24,56),(0x21590471931b22c3f38feee,25,51),(0x438ac4aa6d2d92c8ad683e,25,55),(0x2aeefb3f213bf11846f0144,26,34),(0x27ae823a5156f6eee356d98,26,46),(0x5560d80302f41086c25550,26,52),(0x1776c02ee3ec0765efa862,27,48),(0x9cc3c546b216792a7fc3d22,27,60),(0xa08e15b251a28a905ee920,28,48),(0x219922e6f453d883035d4ec,28,53),(0x69efa4bb5b5ce5b32a30702,29,53),(0x1af9f98dd90dddab28786c,29,56),(0xf4f7ded80ca6c6a2241b14,32,46),(0x7fae04e97c6c403689c2ba,32,59),(0x85c634e9bcff5412ddb26f4,33,35),(0x172be0a23c07eb104a16234,33,52),(0x101e2037cce2108d9cf905e6,33,60),(0x6c1ab2818b9f53738f3e44,35,38),(0x6dae4c24968cfa75990bd6,35,39),(0x2374a319c2380335be7897e,35,41),(0xcfc50904bf5b36cf4eaff2,35,42),(0x345c188168f740956e3e84,38,52),(0x291d2cfe3a3f3c9ed01e23,38,60),(0xa180744de876ec0457d21,39,45),(0x186e5bcf29b68ab6050893,39,54),(0x7934563acb9b1ea4a2d6e,40,40),(0xb409b6fd487f22d4a0b154,40,45),(0x7ed4243a1969ef1bb78e7,40,46),(0xea48460c7255cb92637819,40,48),(0x1efd929a7bb32fcce44c00,40,50),(0x13e809e4a32e059c10226d8,40,51),(0x580523b932aad4af4e0d04,40,53),(0x49fc1e968fa4a5fb2d83f1,40,54),(0x7b6bfc3eb1428b87a4bb03,40,57),(0x53a016abab2243b74635c54,43,51),(0x31dc46b2e249852a4624490,45,55),(0x4946ab4f77ba87de63e7555,47,53),(0xaf8cc2515ed1db49ef30e9,48,48),(0x292989ef0ee5caead29de6b,49,55),(0x4929f2ae795740f21d26072,51,54),(0x94453ec239980f238d6f49d,52,57),(0x3176be84e9c63f71dd4d835,53,55),(0x36a7d12687771b01d4e2b42,53,57),(0x59c2db8ed43c191425b5268,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12622 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12622

namespace W113Vega13.C00.N12623
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12623
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12623.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x39975625693c9038fbf3a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x18fa6c7f538a74004b450,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x662939fef92fb20e9653a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1399ae77d8226576161e4,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x2c38cb9e0cf5613865378,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013702]⟩,⟨2,0x1739944653628584a3cce,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x45611c4f79c76634a6908,0x110101211000,[.raw 2 0x35ddd7f 8 0x137020a04013102]⟩,⟨2,0x3440eb81abd61db5e7d6a,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1370132012b020908012d02]⟩,⟨2,0x236c65e63081b39322a5a,0x100101211000,[.raw 2 0x37ddd7f 25 0x137020a340533053205300a2d052b0a220218041604151415]⟩,⟨2,0x978e569a5fa04b090552,0x100102111000,[.raw 2 0x37df57f 8 0x13702012b020204]⟩,⟨2,0x318254f35091d888d932,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201370132012b020908]⟩,⟨2,0x16c4b24e6537239757c00,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x1f5f4533d01d8e3437a9e,0x1001010200111,[.raw 2 0x1f77fd5 8 0x131020137020a04]⟩,⟨2,0x12cbfbac0a24864845c76,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x1ce50d7630d30310c906c,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12623.length) := [(0xe0e355593f35a82499e58,3,16),(0x36f392bb98476b549986d6,11,46),(0x6920d24182e3eeee1ec6c,13,35),(0x9279e0a3a345209dee62e,13,45),(0x67105d97b24b6243da07e,13,54),(0x5d0b36e561bd98c1e2010,15,34),(0x2ba026e2a022f4e14281a,15,46),(0x7f00ceb998252e24acc98,15,48),(0x11d9ecd6cfbda338cfae,15,54),(0x6a99b99dc8f620f86be52,15,55),(0x4474fa2049ff83ca0ee78,16,35),(0xbfe94761212b0ed77d526,16,51),(0x3c3854f830be9988b9be0,16,54),(0x457bbd03aa4e227ec42f0,18,53),(0x3415765f3f748111afcc,19,35),(0x8fee91a6b9280cccc0a,19,55),(0x376664235125025e7cd2,20,48),(0x80508a9577517d920e67c,22,48),(0x4a521c5cebb71f2ed716c,22,54),(0xdcefaa3ff5de4862ffd8,23,53),(0xb37f2d6af8b892dd8c4dc,24,36),(0x13eba92b8a157a7b7b4788,24,43),(0x34eb9cb159a1b97e06efe,24,48),(0x378d7549a78267be5c660,24,50),(0x8269f2873bd5d021f8106,24,52),(0xc4b0371b02d769733cf18,24,53),(0xee798126a7b9db5e651e8,24,55),(0x5ecf0212b8b0fbe2249c,25,25),(0x15a3a0a69c60b76ef464b0,26,34),(0x12544ca95784618e5cfdc8,26,48),(0x19a688a873a7a7f039d984,26,52),(0x1565b310f2934f0b63398,26,53),(0x13f86051e205f116614d76,26,54),(0xd39b4d880ae02566f081e,26,55),(0xc48a6044628cee34ba990,27,48),(0x3aeef2d0e748ac1e60fa8,28,48),(0x9b39388f4939e96f54362,28,55),(0x29c24250c966fbf8426c8,29,29),(0xce4531a6e62f424939c,29,42),(0x77c57518010872bd3996e,29,43),(0xcb512ad01840d31950e8,29,44),(0x2d70b0d2589794dc8ef530,29,55),(0x102408d56af37c698b3c,32,39),(0x253fe521600f37b90e260,32,43),(0x61d22a14fde173eda6000,32,48),(0x3022dd2c2d7a2c317ab46,32,50),(0x518f1344509f91e5a7478,32,52),(0x93aaad96f78741a5c17e4,32,55),(0x4509382829510afa16fe8,33,34),(0xa372ad7ab46154a3dfd3a,33,55),(0x227dd578328e8a3884f64,35,39),(0x2119b2f35bf90a9713d9e,35,40),(0x24660f0f8107cfbdafda2,35,41),(0x2c7e60a28ae7a98c837934,35,46),(0xcc8dec25fc75802cd337,38,48),(0x4ac8ee8ebccf888f41e3,38,52),(0x162a17d46952b5f66bc,39,39),(0x8fef46539dca859fddf3,39,44),(0x6f5331bc2b9cc5e8a3ad,39,50),(0x8ce4d4a6ca84806c3a9,40,40),(0x23cb12c6d9b252ccb8a6,40,52),(0x7982f8743e536cf236c9,40,53),(0x9a3d2bc0c0464fb161d2,40,54),(0x3bb5e85e7c8f87ac9a57,40,55),(0x26a210f61054b785bde77,41,48),(0x28855e79acb485cb0a80,41,55),(0x64b3092d733e34207aa9,42,44),(0x7203347c3cfb11cc83f4,42,53),(0x86cb9222c7542d06777df,43,44),(0x50faf4c1b1762681df2d03,43,51),(0x14e8038b19b9b5c08e1be,44,55),(0xbe689e91a2f8d50ad50fc,45,54),(0x15ea9d2d6b5abd223f50a5,46,46),(0xe1d559cdbc2755893312a,48,48),(0x315e9d5bb4744cedfe5a6,50,50),(0x6c9ca7e386961da6a136d,50,55),(0x1c2356b9e43c43f82ad96d,51,52)]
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
theorem conclusion : AffineWireTree.Solves t12623 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12623

namespace W113Vega13.C00.N12626
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12626.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x40f3c0d72d222137df4a,0x110010001112,[.raw 2 0x35f7f57 10 0x13802012f012c012b06]⟩,⟨2,0x3b2b4886d2e6049061a56,0x210010001111,[.raw 2 0x3df7f55 8 0x138020134020604]⟩,⟨2,0x413b3cc8fec066c4d7e88,0x2010010001111,[.raw 2 0x3df7f55 12 0x1380132012b060134020604]⟩,⟨2,0x64af6f5cf3969175201c6,0x1001010100120,[.raw 2 0x1f777df 21 0x137020538052e14240a230221061d02191e031411]⟩,⟨2,0x17e284581f315b0975784,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x350135e83e7439b321b6,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x23ee51e27ada5a6bfeab0,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x2bee159afd9039138a3c,0x2110010001110,[.raw 2 0x35f7f57 14 0x1380137012e06012f012c012b06]⟩,⟨2,0x1929cdc16298bdea2725e,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x3cc5f7a47cbdd5b9991fe,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1bea66fe0991b801a2634,0x1021011000011,[.raw 2 0x1f75ff5 29 0x12b0223380f360a350f34053314320a2f052e1620081d041806164119]⟩,⟨2,0x16f9dd22a3beefb84b192,0x110101211001,[.raw 2 0x35ddd7d 23 0x538052f052e052d14240a230220061c02191413013702]⟩,⟨2,0x31d9bc036119edbc82ba,0x1000110121100,[.raw 2 0x1fd775f 19 0x53805360a32052e021f041904180f0f013302]⟩,⟨2,0xccefe9752e579125ed66,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x802a371c87da55c9a742,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xf509b9b954afb6004254,0x120100111100,[.raw 2 0x37df55f 29 0x23380f360a350f34053314320a2f052e1620081d041806164119012b02]⟩,⟨2,0x173c3bbfabb8071837e74,0x1020110101100,[.raw 2 0x1fd775f 12 0x1360132012b020308013302]⟩,⟨2,0xf8dd4c1da69a415acc4e,0x121001010011,[.raw 2 0x377ddf5 12 0x1330201360132012b020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12626.length) := [(0x3cf61f5d58ef7d2d60502,3,38),(0xf9a32c20348f4c7ce9f4,3,40),(0x43068700d3b92398f77a,9,39),(0x3aefeef168815aad2a3f8,13,43),(0x148db3a086181c04d61514,13,56),(0x284b12ab61e1973a1a8c0,14,25),(0x1fe4371f2f27d0d36f6e4,14,35),(0x20929589ca81d02889370,14,36),(0xbda0fdfb98bd08b4ba64c,14,46),(0x4cc3ff6325af0b790b97e,14,53),(0x1539b70a9a4a9b866fa88,15,56),(0x19b084f46c43fb4f3212,16,50),(0x1437d22826ffe06f7d85e,17,46),(0x1648aba5b982d0fb6a28a,18,50),(0x4c3802d94ad5cf9025522,18,52),(0x61d7cc996e2d66f5cc23a,19,44),(0x1223bc6e0d159eb51541a,19,50),(0x4ba9200aa56acfe729d24,21,36),(0x10c4618691d78845c1176,21,43),(0xa7721177f15d1c1e6654,21,55),(0x488c68d41409c46a6f8b6,21,56),(0x90c2afa5eb82db6582d4,22,43),(0x1b3c1687a0043d1db44d0,22,55),(0x421f8bbc7bc5f5cb1fbd8,23,29),(0x1526cd8c5304c45f1150,23,40),(0x42d620652fd020f223544,24,30),(0x117c7edec354b3a7b1420,24,32),(0x9cfdf57a41409702e155c,24,35),(0x4c2f9aecf6608d801d570,24,46),(0xb73874888f2486b0008fc,24,53),(0x1cf5e98c9defb901cf9e0,25,29),(0x56acda5019d5ef7a56a36,25,43),(0x1ba9bdc7b739b35e9fc20,25,47),(0x154f5af5a83eee29d6f20,25,52),(0x1114c8571a724edc25b32,25,54),(0x4e51d4abc091a29be1810,26,35),(0x12abaeb0c910bbcbead048,26,36),(0x146ffb8bc8a3936b76de2,26,46),(0xa6a90601b087f98a43828,26,50),(0xe75ba353bc0d9c7550a58,26,53),(0x2377163bf6bdf8c0c2bfa,27,53),(0x104d66de39d9b2abbfb8,28,40),(0x8db3955186ddb37e3ed28,28,53),(0x4cefb749bcc1a3469b4b0,29,29),(0x438d2d7e12d675dbea5fc,29,31),(0xfdb31898708db3b9580,29,39),(0x1173006ac02c0c58cf8a6,29,44),(0x55ca9cbdab6dbd3987ca,29,52),(0x67b48bd31a47d90b7771a,29,53),(0x32c26e7c75744c77824dc,30,48),(0xdf5d492b3e29fd21ce8aa,30,50),(0x1857777dad3f0a8119844,31,32),(0x1d1d1eefa1ca347788774,31,54),(0x17956cdb9b1940bf18020,32,54),(0x92fe945aa6c0312766ea0,33,46),(0x3a30ad4260f7ca3ce5bf0,33,54),(0x2da7d39820d2d514b501c,35,38),(0xfd529c9e166cf8f90c14,35,40),(0x3058c120d084238f27e7e,35,42),(0x14ea0f5ad54ce9f72d192,36,38),(0x19b2667634fe8657a400,38,48),(0x6aff87e596b86a79d0c4,39,51),(0x392580ccea163b5e738c,39,55),(0xe03c079e68a7ef860f,40,40),(0x3f8512ca0058e187f9c5,40,43),(0x1421d62b8ada8674fd5f6,40,47),(0xc7f72ebdcb7a96507058,40,48),(0x13bf2261311c11a0f4f6,41,50),(0x1345cea91669b6bd7d36f,42,55),(0x941a56265bec04cdcaa95,44,52),(0xa17222cced05302fc0c10,45,45),(0x83a957adbf3a09f3b0440,47,53),(0xa7993bc8ec89b089a55f0,48,48),(0x1ab2568a846e5bf99f23ba,48,54)]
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
theorem conclusion : AffineWireTree.Solves t12626 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12626

namespace W113Vega13.C00.N12627
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12627
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12627.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2143c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x18b73,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,708,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,17821,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x189bf,0x1001102111000,[.raw 2 0x1f5f57f 8 0x138020304012d02]⟩,⟨2,87017,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13802012d020304]⟩,⟨2,0x31524,0x1001010100120,[.raw 2 0x1f777df 10 0x1370201330224020306]⟩,⟨2,69742,0x1001010101120,[.raw 2 0x1f7775f 10 0x1370203040133022404]⟩,⟨2,84936,0x110101010021,[.raw 2 0x35dddfd 10 0x1330224040137020304]⟩,⟨2,0x1baae,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020138020304]⟩,⟨2,15825,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,10499,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013802]⟩,⟨2,54700,0x120110101100,[.raw 2 0x37d775f 12 0x13602030401330132012b06]⟩,⟨2,5119,0x1021001010011,[.raw 2 0x1f7ddf5 12 0x1330132012b060136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12627.length) := [(1477,0,0),(3380,0,1),(3422,0,2),(3280,0,3),(3273,0,4),(3253,0,5),(3364,0,6),(2999,0,7),(3225,0,8),(3223,0,9),(3196,0,10),(3473,0,11),(3434,0,12),(0x807dc,0,46),(0xafd12,0,53),(1610,1,1),(3190,1,2),(3346,1,3),(3375,1,4),(3332,1,5),(3234,1,6),(3415,1,7),(3270,1,8),(3273,1,9),(3216,1,10),(3231,1,11),(3138,1,12),(1889,2,2),(3301,2,3),(3307,2,4),(3736,2,5),(2963,2,6),(3331,2,7),(3233,2,8),(2823,2,9),(2962,2,10),(2737,2,11),(3098,2,12),(0x92473,2,53),(1618,3,3),(3241,3,4),(3222,3,5),(3274,3,6),(3218,3,7),(3270,3,8),(3268,3,9),(3268,3,10),(3272,3,11),(3223,3,12),(0x3c700,3,20),(0x81ae3,3,22),(0x6c051,3,24),(31055,3,40),(0x64ba4,3,43),(0xa34b4,3,46),(0x27247,3,48),(0x1beed9,3,50),(0x36e68,3,53),(1623,4,4),(3316,4,5),(3150,4,6),(3146,4,7),(3329,4,8),(3356,4,9),(3207,4,10),(3614,4,11),(3027,4,12),(1793,5,5),(3180,5,6),(3091,5,7),(3247,5,8),(2802,5,9),(2962,5,10),(2862,5,11),(3183,5,12),(1566,6,6),(3366,6,7),(3395,6,8),(3729,6,9),(3496,6,10),(3709,6,11),(3115,6,12),(1548,7,7),(3211,7,8),(3353,7,9),(3345,7,10),(3518,7,11),(3441,7,12),(0x10c924,7,48),(1637,8,8),(3206,8,9),(3231,8,10),(3213,8,11),(3379,8,12),(1733,9,9),(3528,9,10),(3371,9,11),(3612,9,12),(1829,9,52),(1771,10,10),(3413,10,11),(3544,10,12),(1547,11,11),(3369,11,12),(0x13b212,11,50),(0xc6555,11,51),(1677,12,12),(0x1ab83e,12,35),(0xa612c,12,50),(0xbc5ae,14,35),(94723,14,53),(0x68ed4,17,35),(0x33ecb,18,35),(0x30b56,22,35),(0x1fcc2,23,48),(68767,24,34),(0x1701bd,24,35),(0x2138ab,24,36),(0x243f0,24,46),(19281,24,52),(0x4dcea,24,53),(0x2fa33,26,46),(6846,28,40),(9539,29,40),(77340,31,54),(0x573c5,32,36),(1207,32,40),(0x2ad0d,32,52),(0xa655b,34,50),(20781,35,39),(0x1cef0,35,40),(8991,35,42),(0xcc088,35,47),(0x6f823,35,50),(0x666b9,35,54),(0x3daa28,35,55),(0x96989,36,44),(0x5dc4c,36,48),(97655,36,50),(0x335e90,36,51),(2481,40,56),(0x766ae,43,52),(0x83ad0,43,53),(0x303b2,44,48),(0x46f7a,44,54),(0x7b20f,45,45),(0xd1502,45,46),(0x1185c9,45,48),(7570,45,50),(0x32bbd,45,55),(0xf3840,46,50),(0x79804,46,51),(0xb600d,47,53),(0xa4e36,48,54),(0x2a024,48,55),(84428,50,55),(0x18e1b,51,52),(0x9da41,51,53),(0x5e3b8,52,56),(62712,54,54),(0xb1c92,54,55),(0x61a5d,54,56),(2450,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(27000,![4,-1,3,0,3,-3,-4,1,-3,-1,-1,4,4]),(639,![4,27,-12,0,31,-11,9,-8,2,-6,-20,21,-40]),(618,![11,-4,-13,0,25,-12,29,11,-8,-19,-4,-40,13]),(440,![40,-19,-19,0,2,12,-22,28,13,17,8,-12,-27]),(1094,![3,-1,40,0,5,39,-22,-12,3,-33,-29,-27,-17])]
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
theorem conclusion : AffineWireTree.Solves t12627 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12627

namespace W113Vega13.C00.N12631
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12631
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12631.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xd07318a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x12a7576,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x7bda803,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x6fb85af,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x29df580,0x110101021001,[.raw 2 0x35ddf7d 8 0x137020135020204]⟩,⟨2,0x8102a6e,0x120101011001,[.raw 2 0x37ddd7d 14 0x1370201390138012b022302090a]⟩,⟨2,0x12b1707,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x12f012c012b06013802]⟩,⟨2,0x6c14f54,0x110210001110,[.raw 2 0x35f7f57 10 0x13802012f012c012b06]⟩,⟨2,0xc156f04,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12631.length) := [(0x396e4,0,0),(0x72890,0,1),(0x727b6,0,2),(0x72ae5,0,3),(0x72e91,0,4),(0x72f0f,0,5),(0x73010,0,6),(0x72a6f,0,7),(0x729d6,0,8),(0x72c82,0,9),(0x72db8,0,10),(0x72be7,0,11),(0x727ca,0,12),(0x3967d,1,1),(0x72d3e,1,2),(0x72da3,1,3),(0x726f7,1,4),(0x72c6b,1,5),(0x7252c,1,6),(0x7351f,1,7),(0x732a2,1,8),(0x72d08,1,9),(0x72e46,1,10),(0x723ff,1,11),(0x726f8,1,12),(0xdd30acf,1,58),(0x39707,2,2),(0x72f30,2,3),(0x7261b,2,4),(0x72edf,2,5),(0x72426,2,6),(0x73621,2,7),(0x732f0,2,8),(0x72a82,2,9),(0x72e00,2,10),(0x72523,2,11),(0x7259c,2,12),(0x39844,3,3),(0x72a63,3,4),(0x72f48,3,5),(0x72854,3,6),(0x73178,3,7),(0x72a79,3,8),(0x72673,3,9),(0x72c84,3,10),(0x72b09,3,11),(0x727c9,3,12),(0x3d3e5b5b,3,32),(0x4d8841ec,3,46),(0x27cd9827,3,51),(0x5c1f8c72,3,52),(0xd485c660,3,53),(0x31e1e705,3,54),(0x1048f1cdb,3,55),(0x6ded4490,3,58),(0x39736,4,4),(0x72e1c,4,5),(0x72e29,4,6),(0x728f0,4,7),(0x72d67,4,8),(0x72db7,4,9),(0x72d4d,4,10),(0x72c80,4,11),(0x72a11,4,12),(0x39707,5,5),(0x72f72,5,6),(0x7265a,5,7),(0x720fa,5,8),(0x72997,5,9),(0x72a5d,5,10),(0x73409,5,11),(0x72fff,5,12),(0x398e8,6,6),(0x721e1,6,7),(0x72a0f,6,8),(0x73410,6,9),(0x72c72,6,10),(0x73173,6,11),(0x72eaa,6,12),(0x39ba0,7,7),(0x72c01,7,8),(0x723bd,7,9),(0x72aa1,7,10),(0x72760,7,11),(0x72d2b,7,12),(0xbb4f07,7,56),(0x396bd,8,8),(0x7291e,8,9),(0x72866,8,10),(0x72b86,8,11),(0x7351a,8,12),(0x397ee,9,9),(0x72992,9,10),(0x73155,9,11),(0x730ea,9,12),(0x57727d1e,9,52),(0xbb071806,9,53),(0x39534,10,10),(0x72eaf,10,11),(0x72e8e,10,12),(0x396bd,11,11),(0x726c1,11,12),(0x137b6f63,11,56),(0x39250,12,12),(0xe93636a8,12,35),(0x31f9f88b,14,35),(0x6a8b9c7,14,43),(0x323df56c,17,35),(0xc03059c,18,43),(0xbcbe11a,18,57),(0x1e67db5,22,35),(0x2bffa5b,23,51),(0xc1967be,23,57),(0x10301ac0,24,35),(0xcd36a6e,24,53),(0x22decd19,25,56),(0x8831f3f,25,57),(0xd633c0a,29,46),(0xbb3ab4c,29,53),(0xbb3c9a6,29,58),(0xf2f8c92,31,56),(0x129470b7,31,57),(0x4ba57,32,39),(0x17289cb5,32,52),(0x142d59,32,53),(0x30a079f,35,38),(0xdd8617,35,39),(0x11d9a81,35,40),(0x19b86aa,35,42),(0x38f57e6c,35,43),(0x8ef9604,35,47),(0xaa2bb854,35,49),(0x2114fa58,36,46),(0x7b77c957,36,51),(0x38b5c677,36,58),(0x1a445bd,39,43),(0x4d3771,39,51),(0x3a90fa8,39,56),(0x2ec3227,39,57),(0xed0099,39,58),(0x2da1de,40,43),(0x518cd0ab,43,45),(0xaf93adb,43,46),(0x427d5184,43,58),(0x27570b89,44,57),(0xbee275d,45,45),(0x12767956,45,56),(0x1ee7972d,46,47),(0x1471b401,46,48),(0x1300eb35,46,55),(0x24d83bd2,47,53),(0x2a8680a3,47,58),(0x53c6e51,48,52),(0x1a13d667,49,56),(0x20c9b94f,49,57),(0x309c5f16,50,53),(0x34f80e3f,50,54),(0x562172df,50,56),(0x5810551c,50,58),(0x449386eb,51,52),(0x1429a1,52,53),(0x1eff6b8f,52,58),(0x202d9afb,53,55),(0x147bae3e,53,58),(0x2a38fcd2,56,56),(0x1742aa91,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3c951,![24,29,14,0,2,-17,-13,-15,-17,-19,-22,36,40]),(0x8adf8,![33,-7,-20,-2,40,-18,-1,13,-3,-36,2,-18,-13]),(10822,![20,-33,-26,6,15,40,32,-40,-38,9,5,36,-8]),(0xd887f,![18,26,5,4,-19,10,1,28,-40,7,6,-6,-20]),(0xddf20,![4,26,35,5,18,-36,12,-16,-40,-19,-15,19,40]),(0x6fb92,![14,-21,2,25,-14,-2,-40,-9,-2,34,9,5,34]),(0xb71b6,![6,-14,-30,-37,12,-13,37,-40,9,37,-3,9,17])]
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
theorem conclusion : AffineWireTree.Solves t12631 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12631

namespace W113Vega13.C00.N12632
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12632.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x70b2960c454e8fc33f726,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x5e75726e0848f86733e4,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13902012d0209020306]⟩,⟨2,0x316ae5114b818d6402b56,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x1e6a8a201ba9ba08480de,0x110011001211,[.raw 2 0x35f5f75 10 0x12d0203040139020904]⟩,⟨2,0xdcb8c373d51fcd7eb866,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x1a245bf946c680488e24c,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x56d5a9de6655c8668896,0x2100100110100,[.raw 2 0x37df5df 12 0x1340132012d06012b020304]⟩,⟨2,0xa083d3df9af0e60b0712,0x110101001021,[.raw 2 0x35ddf7d 10 0x13a0203040135020204]⟩,⟨2,0x3f5d5abdc18819abe61e,0x1001010111120,[.raw 2 0x1f7755f 10 0x1350203020206013a02]⟩,⟨2,0x1fcf9c8556935335e5cee,0x110101021001,[.raw 2 0x35ddf7d 8 0x137020135020204]⟩,⟨2,0x50577785251d02219970,0x120100111100,[.raw 2 0x37df55f 19 0x138013701360133023202230209020f012b02]⟩,⟨2,0x18d86a9ea16de53a564a4,0x110101020101,[.raw 2 0x35ddfdd 14 0x1390137012d0209080135020304]⟩,⟨2,0x42b44f37ccd1f8d6c47c,0x210011000111,[.raw 2 0x3df5fd5 8 0x12d020134020304]⟩,⟨2,0x10eaa85b89c216c46a524,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x304c5bc09270ad90a562,0x1001010121010,[.raw 2 0x1f77777 14 0x13502030401390137012d020908]⟩,⟨2,0x33b34bcec6e43f87efa6,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b020138013701360133023202230209020f]⟩,⟨2,0x1c3f46a0fae47db6e9f42,0x1201100110000,[.raw 2 0x1f5f5ff 8 0x13402012d020304]⟩,⟨2,0xaa844a65c6ec18c9852e,0x100101210100,[.raw 2 0x37ddddf 12 0x12c020138012f012b022308]⟩,⟨2,0x2ef6def3e7e780f45860,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013102]⟩,⟨2,0x1bc9ff4bb2bf48773135a,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x3793db46e36eced7c91ea,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013702]⟩,⟨2,0x13b37d56e38a33a5e7e0,0x1021010100110,[.raw 2 0x1f777d7 14 0x1390138012b022302090a013702]⟩,⟨2,0x286250c4907ad254cdb0,0x1020110100100,[.raw 2 0x1fd77df 12 0x1360132012b060133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12632.length) := [(0x166f6f19cbbeedd15fc78,3,38),(0x109ef1381ff65bd0463a,3,40),(0x269b8a93104a67d72f55c,9,39),(0x3534e7e0275e458bc4f1c,11,26),(0xf30fa47ed3f9107945aec,13,35),(0x3caad917258fad869b30a,13,46),(0x80e493fcc573d2201bae,13,53),(0x4543674ff2609a3f9bd90,14,14),(0x5ea7d9612369a5580cc8,14,22),(0x9559bced44228408b458c,14,35),(0x1e44d8d05fdcd5eb37046,14,56),(0x51395acbf6aa141432490,15,35),(0x8fa06dc2ad9621a293b8,16,46),(0x1767a5dd82ef511f79f10,17,35),(0x506c1c554e24965f044d4,17,52),(0xf3607413314457fbad1c,17,56),(0x6b95e2111ee65e4d8cadc,18,35),(0x20be64cc3df6d8bf07198,18,46),(0x696a5d63f4ad7d801ddf0,18,51),(0x4c28be51ab625eebae48e,18,53),(0x1593919f39311d3e02ad6,18,56),(0xe801ec69ca9dc7329680,19,56),(0x44d10c6f6a5f1b27aa846,22,45),(0x7b4eac70ca8636bdec690,22,56),(0x12a4d394b3487121116a4,23,43),(0x4c912fbd9640162de45cc,23,53),(0x693d6354a7a7c7a988170,24,24),(0xa618e0a648451f96d1cc,24,28),(0x107e1c424e74ae2e6075c,24,29),(0xdbf83b0c11d0af3d10,24,32),(0x8a483d44476a3968f37e,24,39),(0x140d3fbb7d2b53a5ac5860,24,54),(0x36593cd1eadbeff96e84,25,25),(0x36c186dedcb4caf4790e6,25,48),(0x27bb320e4dc66980d7f2,26,45),(0xea2be1847f94914f5b88,26,46),(0x6f7abe3b962c73cf3c930,26,53),(0x1ef3a6ab1e3b4e7e8efa,26,56),(0x14a9b07d52cbf3cc3105b8,27,58),(0xf92c775198b0425f2c8c4,29,53),(0x20d5d1feea7cc7a084dbe,30,57),(0x6a45178be65b651cf3b90,31,57),(0x292372897d55cd91a926,32,39),(0x8aeca785e1e374a531734,33,35),(0x3958c299d67aa3a2a0f2,33,53),(0xc00713e3c872d6a13a300,33,56),(0x134c03cc81c58df2b408ba,33,58),(0x13f36484537beb8a237a,35,39),(0x184fb07beebd51cf5111a,35,40),(0x61f19152a3c6c45ee1e96,35,42),(0x260d575f9965ab9ceb56a,38,58),(0x9f8afe3c1e5ab49c9dec,39,50),(0x65ceac88a9032c962c64,39,51),(0x3bc5fc0808a1e38bddfd,39,57),(0x7f33160cf9dad077bc33,40,43),(0x12198f47e97a8cbd76114,40,48),(0x897d43dd97c1ac834a36,40,50),(0x1420859c180c05bc32b31,40,51),(0x3c1f60ca50b0d0508847,40,53),(0x16b27f48e91a2113e96b0,40,55),(0x7c3a60d22d3c6176278,42,56),(0xaa24c6a3e5babf84e9bb,42,57),(0x75e6980f5c7be384cd43,42,58),(0x3858af4ba10b5f9084495,44,58),(0x91bbdf325c07f10d99cc,46,46),(0x3206934359c227de79c53,46,52),(0x44d3eb9247751a22a1bfa,48,54),(0x1df04516a295d7dd62646e,50,52),(0x8b56d4a55fb19091346e,54,57)]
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
theorem conclusion : AffineWireTree.Solves t12632 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12632

namespace W113Vega13.C00.N12634
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12634
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12634.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xe53b25b491f2f8afb770,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x1828eb1cd5ed76bbc5740,0x210011000111,[.raw 2 0x3df5fd5 8 0x12d020134020304]⟩,⟨2,0x24642f7a23eab15a457bc,0x110201000011,[.raw 2 0x35fdff5 26 0x13a012f012d06012a01290128012701261421141a461801af11]⟩,⟨2,0x464457e2f1e3e98e47d98,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xd4197abc935d3ae8e9c8,0x1000100121100,[.raw 2 0x1fdf75f 27 0x1320219390f3728351e33412d012804200e1d041a1018040d5a17]⟩,⟨2,0x21cb6ee8297c11ef7f72,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x2fe130fc3541f672cd64,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x1ba279469044ffc695f6,0x110101021001,[.raw 2 0x35ddf7d 8 0x137020135020204]⟩,⟨2,0x5eb303ce757d39d6b5a4,0x110201000110,[.raw 2 0x35fdfd7 10 0x13a020204012f020704]⟩,⟨2,0x21896523184a4ed05300c,0x110201000010,[.raw 2 0x35fdff7 19 0x13a02232f232d012a01280a210a1a18183c0f]⟩,⟨2,0x279712136ff7c2d6127f2,0x120101000010,[.raw 2 0x37ddff7 29 0x13a020f3705360a330a32052f0a2d052b14230a180616020e020d1419]⟩,⟨2,0x29107808444af68852bee,0x110101210000,[.raw 2 0x35dddff 31 0x233a0a371e361e331e32052c052b0128142308200a1904183c190131020304]⟩,⟨2,0xc0f8a053c821a977ee4e,0x2010011000111,[.raw 2 0x3df5fd5 12 0x132012d012b060134020304]⟩,⟨2,0x4ad6e7eeefae3121b4b2,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x2b300984713f54cfd54e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x5173b855dc347ff1f37a,0x100101210100,[.raw 2 0x37ddddf 12 0x12c020138012f012b022308]⟩,⟨2,0xe7ff20b12fddfca6b9ae,0x1001010110021,[.raw 2 0x1f775fd 14 0x135012f012d06013a0203020206]⟩,⟨2,0x28dce77e654fd341c7ee,0x1001010111021,[.raw 2 0x1f7757d 14 0x135012f012d020308013a020204]⟩,⟨2,0x38e46654216aae760266,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b020138013701360133023202230209020f]⟩,⟨2,0x11db6be17cc8b47075ef0,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013702]⟩,⟨2,0x2674e749839d31db3544,0x1001010120110,[.raw 2 0x1f777d7 8 0x135020204013702]⟩,⟨2,0xd1e4edca6cc8cfbff328,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13102193a0a370a35052f01280a230e20021e061a0a032d15]⟩,⟨2,0x69452c074bd82b450e8,0x10211000111,[.raw 2 0x3df5fd5 12 0x130012c012b060134020304]⟩,⟨2,0x481b6e4e59aea07c4692,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x5ea00ed42b882ed98910,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x7602cbe8548955f5741c,0x1021001010011,[.raw 2 0x1f7ddf5 12 0x1330132012b060136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12634.length) := [(0xa011c3992a3fd3f21ede,2,40),(0x2812952678534988ee924,13,13),(0x465aa34d579ba45b8460,13,14),(0x5ed0458d329cf1c92f6c,13,18),(0xdfa89ef8a3a29de76248,13,26),(0x6b2d8f7defdd5bc0278,13,51),(0x298f07e4bf0115249c77c,13,57),(0x20e597b78a62d93991dc,14,14),(0x17ac087e9f69cbd595cc8,14,16),(0x137de08ca9537b7104618,14,22),(0x5b1584577b3338de468,14,40),(0x61889286165edf1c2724,16,26),(0x12a265a2db3c34ab97ea0,17,17),(0x2ed07b68c20f7d46faa0,17,18),(0x24d5bda3f03204a7e1936,17,46),(0x304753262fd36d456030a,17,52),(0x12b0940f050bbeeb59d0,18,32),(0x3b5e501c6c3896ceb7a10,18,51),(0xd25fbd19eb91f0f9e40e,19,52),(0x19607131838cbd0fe332,21,40),(0xfc349a2dbea0da9c1f34,22,31),(0x1d13c1b2f4920c2d6584,22,39),(0x4d379b2704f440ba2ab08,24,24),(0x1dd7369d9739fd93f613c,24,28),(0x3b0b6d99505b3248c650,24,39),(0xcb28fb5963d9c9346272,24,40),(0x3a17f346117899135db6,24,42),(0x82d09104fc246b4cdfd24,24,54),(0x730b8bd99a695967fd4,25,25),(0x18e42df1d34c15ce9df60,25,29),(0x3b2e153c8e887d95f67f4,25,43),(0x8c26c5974a2a9909e1ec,26,26),(0x27ca371491368807e5f94,26,52),(0x7923329ab61f522f5de6,27,54),(0x3c686cd390e4ff27885a0,27,58),(0x3f6c382786de4c843d518,29,58),(0x1f9d1ae691d0357c72a98,31,32),(0x5feae9b9dd265330a58,32,40),(0x23d807980f2ee11b9b0c,32,46),(0x30427eb49b050ff0e2ae0,33,56),(0x5113b97d0e3024f22e536,33,58),(0x1452d03172b73796058b0,35,38),(0xf1406992b1443cebbbfc,35,39),(0x2e9c16221b104c42e1ee4,35,41),(0x6c6f34108c6691fd6cd2,38,50),(0x1db595efbba7ea87985c,38,55),(0x1a61906db651dc7dffb0a,38,58),(0x5264fbddeeaefd96bba9,39,43),(0x630f15b8fa15fb5dbde3,39,45),(0x69a8e31d7132a23f12f5,39,50),(0xb19b6b08d53bda32aa49,39,51),(0x2e850464a31ea54c40b8,39,55),(0x12f3e0e225cf24ef03ac,40,43),(0x983e06e9307785554f7b,40,45),(0x6236bfbcdc137da6876d,40,48),(0x3550417517574ee1ebac,40,50),(0xe466845e5aa4db6a6644,40,51),(0x17d64230961fe51a7ce32,40,55),(0x434eca33121dc764e9c6,41,50),(0xf85d0aa060e607750874,41,55),(0x2314884faf907175dd64,41,58),(0x2486481f11040969aedf,42,43),(0x3872a8741374882179ab,42,45),(0x9b93234ad4cf7442176e,42,54),(0x53dd5898b2c6d1e2a604,42,55)]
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
theorem conclusion : AffineWireTree.Solves t12634 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12634

namespace W113Vega13.C00.N12636
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12636
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12636.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x4bece32f5b93c8831af678,0x2010010001111,[.raw 2 0x3df7f55 12 0x13b0132012b060134020604]⟩,⟨2,0xdc2ffba3338a317b324de,0x110010001211,[.raw 2 0x35f7f75 12 0x13b020132012c012b020908]⟩,⟨2,0xacc3d10523ddcdda9ea94,0x110010001112,[.raw 2 0x35f7f57 10 0x13b02012f012c012b06]⟩,⟨2,0x13890678e34fd61f3a41b6,0x210010001111,[.raw 2 0x3df7f55 8 0x13b020134020604]⟩,⟨2,0x7a82cab6b0ef317aab7ee,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x561dfad8bd2868d4db2b4,0x1010010001211,[.raw 2 0x1df7f75 12 0x13b0132012b06012c020904]⟩,⟨2,0x294b7a906b09c6bf766bca,0x2000100111100,[.raw 2 0x3fdf55f 27 0x132021e3b05392334052e1e2d3c2b012702190a12020e080d5a17]⟩,⟨2,0x77de5eb442884d45b24d8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3670397db7017772f5d56,0x120100111100,[.raw 2 0x37df55f 25 0xf3b0537053605350a340a320a20041d021804161e15012b02]⟩,⟨2,0xb1658d2f9ac1e9b9871a2,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b020f3b0537053605350a340a320a20041d021804161e15]⟩,⟨2,0x2369af3fac6a4bce7fb2ca,0x110101021001,[.raw 2 0x35ddf7d 8 0x137020135020204]⟩,⟨2,0x1c82bfe1fc37ec4118dfc6,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x103288481e3a6005d49796,0x1201100111000,[.raw 2 0x1f5f57f 8 0x134020304012d02]⟩,⟨2,0x18d41c61870facf4936916,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12f020138012c012b06]⟩,⟨2,0x259decbc2afe7615041e88,0x210011000111,[.raw 2 0x3df5fd5 8 0x12d020134020304]⟩,⟨2,0x629596092a56fe06124d4,0x1001201110001,[.raw 2 0x1f7d5fd 10 0x12f012c012b06013802]⟩,⟨2,0x379e2d6a2020c516a3638,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013102]⟩,⟨2,0x26a52c5f6d8c8fae29b8ca,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013702]⟩,⟨2,0xb1801bc0041968ce1881e,0x121001010011,[.raw 2 0x377ddf5 12 0x1330201360132012b020308]⟩,⟨2,0x22556e258f7a975608c9d2,0x1020110101100,[.raw 2 0x1fd775f 12 0x1360132012b020308013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12636.length) := [(0x266e4d5a15e62e9dee03f2,3,38),(0x2c297911d46942f8c079ee,9,39),(0x1c73bdaa1132b4020b9d1a,13,43),(0x7bc089ac42aa760c4c4cbc,13,59),(0x317ce08cb4548eb7d27200,14,35),(0x6bd9cd7da655fa55c28cf6,14,59),(0x2ceb3c15f8bfe4431e22e8,15,35),(0x9d33d663c3448f97ebd626,15,50),(0x22628be8c6e15137c704b4,16,35),(0x5cada29e7610ae26a4dc,17,53),(0x409f25350bb5fe1a6cc50,18,50),(0x4117ca1fe35f5efcb3a2f0,18,52),(0x60a8b02aec1db141f45f02,21,43),(0xce29acd7572a7212d1bdc,21,53),(0x6f43616512455b484e8d64,22,35),(0x24697015047ca8f5ff59bc,23,29),(0xcd1ecea0cb1a82e961c4e,23,50),(0x5a7810f67c73868357e878,23,53),(0x11bcd2e3994eb56430cce00,24,35),(0x198355e257bdbf8f4bf01c,24,36),(0x3f059b4ff6653d3d407058,24,55),(0x3b75dd4ce0e31377e00248,25,36),(0x19e77a2ad30eec2f03b850,25,43),(0x5957146684380a48b99a08,25,50),(0x3afcd2b84c8180be99b2e8,25,52),(0x3f93579d72ab1cb25e646a,25,54),(0x3f7425e033d807c89a28c,26,46),(0x2e02256c438c224d6b90e4,26,50),(0xdfedc93eb81f3b61fc4ae6,26,53),(0x9c24b3dfbcfe5942b692ec,27,53),(0x12227cc3efa9894f610e90,28,53),(0x24697015047ca8f5ff59bc,29,29),(0x52dceb9ace384fdd6698da,29,44),(0xeade21ce3c2553d96913e,29,52),(0x210e6dd5db0f61234c1800,29,57),(0x26338486e1de89e2ff51e,30,43),(0x6a830db54c2917239af0a,30,50),(0x5c7cbd3b65b7943f85ee28,31,43),(0x5fbcd83d245e2cbada5930,31,53),(0x55d97e7be9de87ca9f7f9c,32,48),(0xcefe6c271f1cfe33c2945c,32,56),(0xbc7da9c26825f8e7f7c816,33,53),(0x240b83926843984f7b4428,35,40),(0x1737f50b37abaa4c2daafc,35,42),(0x83e91f531be9465edb941,38,53),(0x58e821f2f6c02848445ba,38,57),(0x1b810d7ed41d1d25826f,39,39),(0x15ff36a0171a52971b5fb5,39,44),(0x2a0dc5d31314a865a04341,39,50),(0xc513218b956c7d531e6b,39,51),(0x892e34ee0dd8068c7c21f,39,59),(0x6d97fc12fd1a5a7a0a8d8,40,43),(0xd6e545a9b0b48c77905a,40,47),(0x8e2634997f1b279d4fd3,40,48),(0xc8c921dabcacbd1aa81c0,40,50),(0x9a1d3caca436e26445893,42,50),(0x5e0fce08a194cbdab5254,42,53),(0x14a23245e72c7d5a2a3e681,43,57),(0x10f7788700590d63556d232,44,44),(0xf94b087c63197e83769e98,45,45),(0x8760b08fe32cbc4116c3fe,46,57),(0xad37ed8124b4ad4746db0c,46,59),(0x1918b91dc64bf460690716,47,52),(0x1c675f6589861e4ec4e491,47,54),(0x1312c0186dc0a4e26d93677,47,55),(0x111385da4ec6dcb94d631cd,48,48),(0x233518cc4a564705a8fffe6,48,54),(0x179431bfa36cd6aa27a731e,49,52),(0x1d1993ea2be216ad00c243,51,52),(0x258f664a3af2f1628db585,53,58),(0x176213c0e15d7b8b168d37a,54,57),(0x12f23914f786c7d50334cc6,55,55)]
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
theorem conclusion : AffineWireTree.Solves t12636 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12636

namespace W113Vega13.C00.N12637
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12637
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12637.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1e834,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x328d7,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13b020304012d02]⟩,⟨2,19907,0x1000100121100,[.raw 2 0x1fdf75f 27 0x1320219390f3728351e33412d012804200e1d041a1018040d5a17]⟩,⟨2,0x19883,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x299bf,0x110101021001,[.raw 2 0x35ddf7d 8 0x137020135020204]⟩,⟨2,0x187e9,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013b020304]⟩,⟨2,70223,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013b02]⟩,⟨2,19485,0x110210001111,[.raw 2 0x35f7f55 8 0x130020b04013b02]⟩,⟨2,0x26831,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013702]⟩,⟨2,1260,0x1020110101100,[.raw 2 0x1fd775f 12 0x1360132012b020308013302]⟩,⟨2,23998,0x121001010011,[.raw 2 0x377ddf5 12 0x1330201360132012b020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12637.length) := [(5036,0,0),(9623,0,1),(9073,0,2),(9723,0,3),(9926,0,4),(8893,0,5),(9207,0,6),(9779,0,7),(8923,0,8),(8386,0,9),(9364,0,10),(8758,0,11),(9156,0,12),(4991,1,1),(10050,1,2),(9120,1,3),(9605,1,4),(8970,1,5),(9606,1,6),(9566,1,7),(8990,1,8),(8521,1,9),(8765,1,10),(8795,1,11),(8927,1,12),(0x87693,1,54),(5464,2,2),(8530,2,3),(9101,2,4),(8894,2,5),(9766,2,6),(9166,2,7),(8896,2,8),(9137,2,9),(8413,2,10),(9395,2,11),(9381,2,12),(0x26025,2,53),(4900,3,3),(9699,3,4),(9306,3,5),(8997,3,6),(9524,3,7),(9275,3,8),(8951,3,9),(9691,3,10),(9043,3,11),(9329,3,12),(0x34751f,3,34),(0xb322b,3,43),(0x53763a,3,46),(0x9510d,3,48),(0x40265c,3,50),(0x327b4a,3,52),(0x257bab,3,53),(0x1dd98d,3,56),(4912,4,4),(9004,4,5),(9233,4,6),(9745,4,7),(9030,4,8),(8518,4,9),(9344,4,10),(8798,4,11),(9172,4,12),(4883,5,5),(9321,5,6),(9137,5,7),(9748,5,8),(9763,5,9),(9447,5,10),(9338,5,11),(9085,5,12),(4794,6,6),(9296,6,7),(9322,6,8),(9156,6,9),(8921,6,10),(9089,6,11),(8939,6,12),(4834,7,7),(9108,7,8),(8584,7,9),(9277,7,10),(8799,7,11),(9029,7,12),(4861,8,8),(9730,8,9),(9454,8,10),(9339,8,11),(9024,8,12),(5315,9,9),(9507,9,10),(10199,9,11),(9747,9,12),(0x22a2e6,9,35),(4928,10,10),(9438,10,11),(9478,10,12),(5067,11,11),(9988,11,12),(5093,12,12),(0x133dbd,14,35),(0x3039f,16,50),(0x536a3,17,35),(0x2d023,17,53),(0x50814,18,35),(62508,18,50),(51504,18,51),(21239,18,53),(54709,19,50),(49386,22,50),(0x27688,23,48),(0x2df0c,23,53),(0x7ce3d,24,35),(0x683cb,24,36),(63779,24,43),(0x35e4b,24,52),(0x55e85,24,56),(0x39213,26,50),(0x3cb30,26,53),(0x41dd8,29,46),(0x7bf95,32,36),(0x5e187,33,53),(0x95112,35,35),(75948,35,38),(72089,35,39),(0x333d05,35,47),(0x79eae,35,52),(0x1a00c,35,54),(0x2a2b9,36,44),(86770,36,48),(0x225177,36,51),(0x159f20,36,54),(8523,39,50),(8942,39,51),(4004,39,54),(791,40,48),(81468,43,43),(0x3db8b,43,46),(30781,43,51),(0x3d655,43,57),(0xb09b7,44,48),(0x1e733,44,52),(0x3594e,44,53),(0x44fab,44,56),(0x3cf26,45,45),(0x65757,45,49),(0xb09d1,45,56),(15110,46,48),(0x36f09,46,50),(0x2c0ed,46,59),(0x73b09,47,53),(0x3c647,47,55),(0x3983e,48,54),(0x11e637,48,57),(0x10bd02,49,53),(0x2f63b,49,54),(0x69762,49,56),(43223,50,57),(0x14efc3,51,52),(0xd67fa,51,57),(0xec24f,52,59),(0x631f2,53,59),(0x240a5,54,59),(0x5871f,55,59),(0x4a872,56,56),(0x3419c,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(979,![13,-4,8,8,9,-24,-17,0,-24,-4,7,21,40]),(2051,![12,-15,-40,22,10,6,-13,8,6,-5,22,-7,-2]),(524,![25,24,10,7,22,-13,6,20,-13,-40,-10,-27,-15])]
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
theorem conclusion : AffineWireTree.Solves t12637 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12637

namespace W113Vega13.C00.N12641
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12641.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3bd008c,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x5b2123,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b020133022404]⟩,⟨2,0xf38336c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x130d300,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x7f45eb2,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0xc32d6b9,0x110101021001,[.raw 2 0x35ddf7d 8 0x137020135020204]⟩,⟨2,0x96cd0f1,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013702]⟩,⟨2,0x8c9dc,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013102]⟩,⟨2,0x446b6f3,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1380201360203020106]⟩,⟨2,0xfca67d,0x110110201110,[.raw 2 0x35d7f57 10 0x1360203020106013802]⟩,⟨2,0x439743c,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1380201040136020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12641.length) := [(0x2260d,0,0),(0x4513c,0,1),(0x44ebd,0,2),(0x4535c,0,3),(0x452df,0,4),(0x452ca,0,5),(0x452a4,0,6),(0x44fda,0,7),(0x45505,0,8),(0x453ba,0,9),(0x456ac,0,10),(0x4514e,0,11),(0x44ffd,0,12),(0x226be,1,1),(0x44ea7,1,2),(0x45504,1,3),(0x4527b,1,4),(0x454c1,1,5),(0x4514a,1,6),(0x45312,1,7),(0x452d2,1,8),(0x4523a,1,9),(0x457bc,1,10),(0x44e24,1,11),(0x45001,1,12),(0x2238a,2,2),(0x4562b,2,3),(0x456e2,2,4),(0x44f96,2,5),(0x451e3,2,6),(0x44f7f,2,7),(0x4591f,2,8),(0x45897,2,9),(0x4569b,2,10),(0x44d7f,2,11),(0x451a0,2,12),(0x22655,3,3),(0x44f9b,3,4),(0x452c1,3,5),(0x452dc,3,6),(0x454ce,3,7),(0x452a6,3,8),(0x451f0,3,9),(0x44eae,3,10),(0x451c6,3,11),(0x44d59,3,12),(0x107ec43c,3,32),(0x83b7bccb,3,35),(0xe74934ec,3,46),(0x37db06e9,3,48),(0xafda33db,3,50),(0x11fa11f40,3,51),(0x1294b4638,3,53),(0x9f1a58da,3,54),(0x5a4bf724,3,58),(0x2df98193,3,59),(0x22680,4,4),(0x45585,4,5),(0x451c5,4,6),(0x454b1,4,7),(0x44f1c,4,8),(0x44ed9,4,9),(0x453ef,4,10),(0x453a7,4,11),(0x44f8e,4,12),(0x2266f,5,5),(0x4538e,5,6),(0x450bb,5,7),(0x45409,5,8),(0x454b8,5,9),(0x44e0b,5,10),(0x45268,5,11),(0x455c5,5,12),(0x22927,6,6),(0x45364,6,7),(0x452a9,6,8),(0x451da,6,9),(0x451a6,6,10),(0x4512c,6,11),(0x450c9,6,12),(0x227ec,7,7),(0x4548a,7,8),(0x453cc,7,9),(0x450ec,7,10),(0x4516c,7,11),(0x452c9,7,12),(0x22582,8,8),(0x44bc1,8,9),(0x45066,8,10),(0x455b1,8,11),(0x4561e,8,12),(0x22638,9,9),(0x450c2,9,10),(0x45774,9,11),(0x455d3,9,12),(0x83023a2e,9,53),(0x22553,10,10),(0x45542,10,11),(0x4554d,10,12),(0x2272a,11,11),(0x44ee9,11,12),(0x22486,12,12),(0x4c2c254a,14,35),(0xc475579,17,53),(0xdf14ce5,18,35),(0x3298562,18,57),(0x59210da,23,57),(0x1ca0b82c,24,35),(0x13042707,24,53),(0x2f5db48,29,46),(0x54c78f9,29,53),(0x33cc63e2,31,35),(0x647a661,31,57),(0x277d6b7d,32,52),(0x723af34,34,46),(0x1a00c762,34,59),(0x22d28fc8,35,43),(0x1b28f381,35,49),(0xa3bdc82,35,50),(0x6e16b11d,36,51),(0x20cd3715,36,59),(0x112a3c2,39,51),(0x1a7118,39,53),(0x1a08f02,39,57),(0x253b55,40,51),(0x84e86b75,43,45),(0x11e26bf3,43,51),(0x2a1b3b71,43,52),(0x15e5e199,43,55),(0x14dd561a,43,59),(0xd7e3dc8,44,53),(0x14c7d091,44,57),(0x30a84709,45,57),(0x1261bf77,46,47),(0x258e570b,46,48),(0x5fec4d2,46,51),(0xd23ede9,46,52),(0x3875132,46,55),(0x297d51ee,47,53),(0x18992db9,47,59),(0x1151ca18,48,52),(0x55ddf43,48,59),(0x471d7d2a,49,53),(0xb6a3f40,49,57),(0x252e0796,50,53),(0x2ae6cdfa,50,54),(0x36ca69c3,50,59),(0x557cdd68,51,52),(0x48db5b3d,51,56),(0x2e6bc78b,52,53),(0x1cd77007,52,54),(0x109d4b07,52,58),(0x30ba13ed,52,59),(0xbbafb20,53,56),(0x4bf03ca,55,56),(0x378cf588,56,56),(0x5151007,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb22e80,![2,3,2,0,0,-2,-1,-1,-2,-2,-3,4,4]),(0x7fc6e,![21,30,19,0,2,-17,-7,-12,-19,-21,-29,37,40]),(0x2538c,![29,-20,-32,-2,-18,-17,-17,15,-10,15,40,5,38]),(0xcfe3c,![10,27,40,-2,-3,-19,14,-14,-23,7,-30,4,20]),(0x7ad7f,![40,-19,-1,1,6,1,-15,4,-9,4,-6,-7,5]),(0xc2ffc,![12,19,0,-7,16,-12,13,19,1,-40,-1,-27,-18]),(0x1138efc,![0,1,-4,0,4,-4,0,-1,3,3,-2,-1,1]),(0x71502,![0,12,-37,0,36,-40,4,-14,34,34,-21,-15,9]),(0x33b92,![32,16,12,-13,6,-24,-26,-14,-28,-20,10,21,40]),(0xf8d5e,![1,2,3,-4,-2,0,0,2,0,-1,-2,0,-3]),(0x8de7a,![14,22,30,-40,-17,2,1,18,0,-5,-23,0,-28]),(25227,![21,7,28,0,5,-14,2,14,-40,-38,-11,15,40]),(0x46cbc,![22,-40,-23,-2,4,-2,-22,-8,-5,21,16,17,27]),(0x7ed22,![18,13,-40,-19,34,-36,39,-7,-1,-7,7,-10,-2])]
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
theorem conclusion : AffineWireTree.Solves t12641 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12641

namespace W113Vega13.C00.N12642
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12642
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12642.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1bf6cce099803092d22,0x1000200110100,[.raw 2 0x1fff5df 12 0x13902013b02090207020308]⟩,⟨2,0x12c3f7a3fd358b72aefd0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1fba7f192a48e934baf8,0x1000100120100,[.raw 2 0x1fdf7df 10 0x1390201330207020306]⟩,⟨2,0x29f939e0be0300a46c5a,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13902012d0209020306]⟩,⟨2,0x42812e67222a088edf34,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x70cc727929c5d8a0c872,0x110011001211,[.raw 2 0x35f5f75 10 0x12d0203040139020904]⟩,⟨2,0x7272356cbccc310ed258,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x1e508585514e3436ff66,0x110101000021,[.raw 2 0x35ddffd 10 0x13b0201350203020206]⟩,⟨2,0x1250e1321d0cf79f3542,0x110101021001,[.raw 2 0x35ddf7d 8 0x137020135020204]⟩,⟨2,0x2fb69c5ff3b036beebfc,0x110101020101,[.raw 2 0x35ddfdd 12 0x13a0137012c060135020304]⟩,⟨2,0x59673a04f090b35a12d2,0x1201100110000,[.raw 2 0x1f5f5ff 8 0x13402012d020304]⟩,⟨2,0x6e36f7f6f3f74754148,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x4d1c5c6a3dede01f7cae,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0xf54d44b5306fed2672,0x2010011000111,[.raw 2 0x3df5fd5 12 0x132012d012b060134020304]⟩,⟨2,0x5275b67c61c0e2bb5f4a,0x1001010110120,[.raw 2 0x1f775df 10 0x135020204013b020304]⟩,⟨2,0x2bbb0fe80892dc99bba0,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013102]⟩,⟨2,0x60899ec57431e5324e06,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0xa5b3d670324cff50368,0x1001001211011,[.raw 2 0x1f7dd75 10 0x1380203020106013602]⟩,⟨2,0xa45ce21e3997d587a22,0x1001010121010,[.raw 2 0x1f77777 12 0x135020304013a0137012c06]⟩,⟨2,0x3eae29f47d8dab0a1902,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013702]⟩,⟨2,0x15260381c96cc33791c8,0x1001010120110,[.raw 2 0x1f777d7 8 0x135020204013702]⟩,⟨2,0x14f288a421b2b39f34ae,0x1011010001211,[.raw 2 0x1d77f75 8 0x13a020304012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12642.length) := [(0x746dc197332ce186998a,3,38),(0x4c78f585d5c2f4ccff40,9,39),(0xd454c9ac41294624ee74,11,16),(0x2482ce328a2c03ba0bd8,11,22),(0x1708e1e3700ed610808c8,11,46),(0xcc557958e02620561dd0,13,46),(0x85d2557f58e2abd853d8,14,14),(0x1b5ce825dfbb897a4510,14,16),(0x5b553887e1f9591c756e0,14,35),(0x1f7ef87840e6a4f83f10,14,45),(0x22408bf523b96f8f46ae,14,46),(0x8bd20062ff80f2de1aa,15,46),(0x154ad322176ed888fcbfc,16,35),(0x1a0dde2ea136c7737b24,17,59),(0x31af6d7476943b6ac058,18,46),(0xe9248cb9d4e910f24478,18,51),(0x17a22a215fc6bdb6d182c,19,35),(0x464e74ac03cbd819398c,21,53),(0x5858ce678394cb6a3ba8,21,54),(0x14935c25f787b694a6358,22,45),(0x12d9be6522e19e504a34,23,24),(0x2192ab4cd080a74144da,23,48),(0x628a7505facf3095d9d8,23,53),(0x65125aefffde91f9d22e,23,54),(0x11bc0a3079981a8c6f4cc,24,24),(0x163d1aa566e4df7ac2c4,24,25),(0x6f17b91b3e53a314cc4,24,28),(0x46a714e0cbb6ad327b50,24,29),(0x820f3144893662ba5e5c,24,32),(0x10791cf1b22c220d478c,24,39),(0x218d551ba766ded0fc2f6,24,54),(0xc6a1183f9c46e68a8fc,25,43),(0x685d7ee733bc59d4f8bc,25,56),(0x6b7404bb891f01be17c2,26,46),(0x11bf78e3ebe35cbfa13c4,26,53),(0x2b09bfe36dd9b197042,27,53),(0x49a6c67f2c41a5d4d494,27,56),(0x3b7af42ea06c4bdcb3fd4,27,59),(0x355b82282ea0852c89178,29,53),(0x289b07d0dae2e5a840a0,30,57),(0x6cc3f19562874f222428,31,48),(0x53c417d8d03e04c8c556,31,57),(0x392950f3c5337e98ea22,31,58),(0x8b205e621784696e110,32,39),(0x9d85e932adb48b617556,32,54),(0x28149573c5c9bb1e93a90,33,35),(0x4e7a377fdf1c655777f32,33,59),(0x3f054da0e29df8844bc4,35,40),(0x69c625b00508bf062020,35,41),(0x485c0159ac8fe6b70b98,35,42),(0xbdb3dd90a25df92d5b0,38,56),(0x5eeba29a38a68b97411f,38,59),(0x1313bdd1493180253cb6,39,51),(0x5f211b2c9bd1fd8d236,39,56),(0x17299f7c0c0fd901bfd1,39,57),(0x84fd274eb6a349c924,39,58),(0x25108a501d00d5a900a6,40,48),(0x29c05e99cd7509d3c659,40,51),(0x1e5d53d1bd1b4b1ae6c5,40,53),(0x31fd8b73b548ad44f6c0,40,55),(0xbe268300df462d2912c,40,56),(0x3d7d7717fc6a80c9aab,41,56),(0x34df97746877dc19f79,41,57),(0xd19e9ee7fc966559957,42,53),(0x2463e7b7807357c9e81,42,59),(0xa78b44e31bc893036015,44,57),(0xcd2751ddaee355f5f652,48,54),(0x51df86abf4fcab0d81d90,50,52),(0x399dc79a05947bbcef5f,52,52),(0x14e6c0d1c51940c63fcbe,54,57)]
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
theorem conclusion : AffineWireTree.Solves t12642 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12642

namespace W113Vega13.C00.N12643
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12643.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xdd26fcd4985a8aacddd0d2,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x185cc5bde2e47d61390314e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x50e322d4189a080dec6d48,0x100102111000,[.raw 2 0x37df57f 8 0x13a02012b020204]⟩,⟨2,0x142607e812667a7d0d8fbc,0x100101211000,[.raw 2 0x37ddd7f 25 0x13a021e391e36053101290c1d0a1a24160c150a0e020d7815]⟩,⟨2,0xf7fb15f0ef874eaaa082ec,0x110101021001,[.raw 2 0x35ddf7d 8 0x137020135020204]⟩,⟨2,0x1191aa55f2d0d372030c186,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x13a0139012b020908012d020304]⟩,⟨2,0xa8d1991a4d138b12d02016,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013102]⟩,⟨2,0xc2b7b68bd83b46dd55729a,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013a02]⟩,⟨2,0x31acc44b87613c63b2682c,0x120100111100,[.raw 2 0x37df55f 12 0x13601330132020308012b02]⟩,⟨2,0x4e9c8b413f664d28b5d140,0x1001010200111,[.raw 2 0x1f77fd5 23 0x131020f3a053705360535052e052b0420021d04161413]⟩,⟨2,0x1df35547bef42cc799d944,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x3e05e3182291a36aac272c,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013a0132012b020908]⟩,⟨2,0xb6704db7a402da16619cc,0x1010010200111,[.raw 2 0x1df7fd5 23 0x13901310130012e012d012b022302220211013a020904]⟩,⟨2,0x1f80917f7afe5af6c4015c,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x10629438463d90ec1181c,0x110110200100,[.raw 2 0x35d7fdf 10 0x1360201380203020106]⟩,⟨2,0xfabe01a63401dc33f1420,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1380201040136020304]⟩,⟨2,0x653af334948f7319783d72,0x121001010011,[.raw 2 0x377ddf5 12 0x1330201360132012b020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12643.length) := [(0x1408da6f70c2ba81a7c10c0,3,15),(0x4b0f28622fc11dfd0794884,3,16),(0x5d7dc45b892e85826c7554,9,39),(0x1626757065381f86eaf6cc,11,13),(0x50983e717ab13fea2fd580,13,26),(0x1a3f86f0652d1c09193e760,14,14),(0x13a7947f0f1808179c2e91c,14,45),(0x1888f2fe27d428d57284a86,16,50),(0x22df8be5f225978457f70e,17,53),(0x9dc13fd1bf414898424fa8,17,58),(0x119d9f3ad06f5d37134c354,18,35),(0x30c6cf5c307857370cfe2de,18,51),(0x3025c4f612bdddd0b5d765a,18,53),(0x3fbab893493b1be5ca97e0,19,51),(0x138cefdf94e214bc7786e32,19,53),(0x4a867be5f503a4e4b1b8a4,23,48),(0xd489b76316517657a30fda,23,53),(0xea28ece60e7dcea112d256,23,57),(0x4344eb32d3391a024880f4,24,48),(0xd9d07b5f2ca8e66657da12,24,49),(0x6298f6eb5afe74f2d9a7b2,24,57),(0x394235c4f81ac18c5fe69d4,24,58),(0xd62614dc075d5b4eba4a4a,25,53),(0x4ede1dc969911d9157b790,26,26),(0xdd65846b215044cc3cae46,26,46),(0xa508af3517659f9d43fb60,26,48),(0x332a4116c552a687afc0b16,26,52),(0x25d00b81955acd33eddf104,26,53),(0x2ce3f86396ce6cf10bbfa50,27,48),(0x24768b81dd8d77a350ac1ce,27,53),(0x5d9dcc6a9356390f9eb80,29,29),(0xbd85d9a5d135d3d58b62bc,29,35),(0xc3f7c8c23234b7a7441d8c,29,56),(0x4670ef3d99f1e31f31c95f6,29,58),(0xcacd4fe65161bda4563c16,30,48),(0x7f2989cb5d28ef08d4b16c,30,57),(0xd63f6aa4749547631a2b2c,31,45),(0x124399b572240ea0698a914,31,48),(0x131dab215f34bd6b2c783f8,32,43),(0x52882d007fe8269908c63e4,32,48),(0x3318ae74a0e2772ec9544b4,32,52),(0x47e1b6a6018244fff543604,32,58),(0x1be3113ff510c7c397f2814,33,58),(0x3924d483c1bb69c5452ef8,34,40),(0x185966a83859bae821ed38,35,39),(0x46dbfe71121cbb616ea4a0,35,40),(0x870bb4834843ad1e5222ac,35,42),(0x38a1b857e980cd9054961c,38,43),(0x216efa55f18876707a9efd,38,52),(0x256f9258d1434342d00af,38,57),(0x2ae55f1d572417ed121a9d,38,58),(0x2589a8f91b6f2989e569,39,39),(0x395a12bdd324b9b5ae6976,39,51),(0x1e9c33ee760f141f1b78d8,39,54),(0x243e2c9a1340bfcd1919b4,39,57),(0xffbe1d76ddac571bc2ef4,39,58),(0xa4baa5b3b730832e0cb77,40,52),(0x3cdee062231b62fa401f97,40,55),(0x5ed0b5003c00dbf032ea6a,41,48),(0x1e9578bc2c028b0552273f,41,51),(0x1041de0c87fabfda4598bf,41,58),(0x25fbf2d1b9a20f1ce4fb39,42,45),(0x201c69d66bc8e91a61d67,42,54),(0x20aec2f5864387b1070294,42,56),(0x7ba9d24012a7ef55747ddc,42,57),(0x628a7daff6bc6b4052e8e5,42,58),(0xb39547492a2f7d63c1c415,43,51),(0x29d734fc1831255724e9e87,43,54),(0x1e3231a029e8939369250ed,43,56),(0x7b172815b153fce2341a2a,44,57),(0x18bc4ecb55d036d79d1c136,46,52),(0x1c0d466f857c49820d6ade2,47,55),(0x462c6c35460ebcab44bc33,50,50),(0x18b01aad4b40aa97cbe7688,56,56),(0xb13cd84c203e526f1b89af,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12643 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12643

namespace W113Vega13.C00.N12646
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12646
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12646.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,32830,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404013b02]⟩,⟨2,48289,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013b02]⟩,⟨2,91620,0x110101021001,[.raw 2 0x35ddf7d 8 0x137020135020204]⟩,⟨2,0x35447,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,39323,0x1000100121100,[.raw 2 0x1fdf75f 27 0x1320219390f3728351e33412d012804200e1d041a1018040d5a17]⟩,⟨2,55396,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x31e42,0x1001010101120,[.raw 2 0x1f7775f 8 0x13b020133022404]⟩,⟨2,4616,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,30670,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,4774,0x1201100111000,[.raw 2 0x1f5f57f 8 0x134020304012d02]⟩,⟨2,2873,0x1001010121100,[.raw 2 0x1f7775f 8 0x13a020133022404]⟩,⟨2,0x1911c,0x1001001210001,[.raw 2 0x1f7ddfd 29 0x13802053b053905360535053405300a2202210220021f021e02101419]⟩,⟨2,85206,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,12170,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1380201040136020304]⟩,⟨2,7751,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013802]⟩,⟨2,59262,0x110110201110,[.raw 2 0x35d7f57 29 0x53b053905360535053405300a2202210220021f021e02101419013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12646.length) := [(16131,0,0),(32270,0,1),(32775,0,2),(33251,0,3),(32983,0,4),(33958,0,5),(34041,0,6),(33915,0,7),(34009,0,8),(34091,0,9),(33767,0,10),(31929,0,11),(31875,0,12),(17149,1,1),(33573,1,2),(33177,1,3),(33245,1,4),(32884,1,5),(35047,1,6),(33227,1,7),(33753,1,8),(32845,1,9),(32213,1,10),(33143,1,11),(32955,1,12),(16680,2,2),(33230,2,3),(33226,2,4),(33195,2,5),(34022,2,6),(33346,2,7),(33538,2,8),(33210,2,9),(32884,2,10),(33072,2,11),(32998,2,12),(16640,3,3),(33294,3,4),(33363,3,5),(33252,3,6),(33326,3,7),(33304,3,8),(33340,3,9),(33374,3,10),(33172,3,11),(33214,3,12),(0x1dd244,3,35),(0x510596,3,46),(0x3f7411,3,50),(0x9737b,3,53),(0x1630f6,3,54),(16623,4,4),(33375,4,5),(33698,4,6),(33402,4,7),(33466,4,8),(33354,4,9),(33188,4,10),(32972,4,11),(33010,4,12),(16711,5,5),(32247,5,6),(33221,5,7),(32965,5,8),(33421,5,9),(33761,5,10),(33535,5,11),(33669,5,12),(16791,6,6),(32550,6,7),(32546,6,8),(31962,6,9),(32222,6,10),(34622,6,11),(34764,6,12),(16576,7,7),(32898,7,8),(33176,7,9),(33506,7,10),(33658,7,11),(33774,7,12),(16403,8,8),(32872,8,9),(33182,8,10),(34178,8,11),(34144,8,12),(16724,9,9),(33846,9,10),(33760,9,11),(33824,9,12),(17132,10,10),(33022,10,11),(33090,10,12),(16225,11,11),(32052,11,12),(15971,12,12),(0x168032,14,35),(44190,14,43),(0x3bf1d,14,46),(29086,22,46),(5336,22,54),(0x1919d,23,48),(0xc3700,24,35),(0x26a77,24,48),(0x445d8,24,53),(80102,29,53),(282,30,48),(11241,31,48),(0x71259,32,52),(0xbc591,34,54),(0x6a2ce,34,57),(0x1ba349,34,59),(0x134712,35,54),(0xf72bc,35,56),(0x2f35fc,35,57),(0x25a201,35,59),(0xf24f6,36,44),(0x2bda7e,36,50),(0x41511f,36,51),(0x3c7ce7,36,58),(21297,38,52),(38594,39,54),(3073,40,51),(0xaf622,43,45),(39281,43,51),(0xb7082,43,52),(19788,43,58),(40233,44,48),(0x7e749,45,45),(83294,45,46),(0x23936,45,56),(0xe408f,46,48),(0x8cfe3,46,51),(0x6878e,46,54),(0x5f18b,46,57),(29456,46,58),(0x619b9,46,59),(0x408b8,47,54),(0x44212,47,58),(0x468ac,48,53),(0xf0fbf,48,54),(0x13b1e3,48,57),(0x49989,48,59),(0x19f1de,50,54),(70240,50,57),(0xf5426,50,59),(0xd0267,51,52),(0xdb427,51,57),(0x3dbdb,51,59),(0xdb35b,52,53),(66128,52,56),(0xd50da,52,58),(0x465a8,53,53),(0xbfaf6,53,55),(0x1bda3,53,57),(0x11d49d,54,55),(42670,55,55),(0x18c4f3,55,56),(0x9d92e,56,56),(0xf5d50,56,58),(0x1b56fc,57,58),(0xc7262,58,59),(0x58f25,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(705,![38,15,10,2,9,-13,-36,-15,-25,-18,0,35,40]),(99,![15,-38,-13,3,-3,18,-40,8,-3,21,33,-9,-6]),(1272,![24,-6,-4,8,16,1,19,7,-24,-18,3,-40,9])]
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
theorem conclusion : AffineWireTree.Solves t12646 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12646

namespace W113Vega13.C00.N12647
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12647
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12647.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xebc5467,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0xcf1af22,0x110101020001,[.raw 2 0x35ddffd 8 0x13b02013a020104]⟩,⟨2,0xbff7b0,0x110101021001,[.raw 2 0x35ddf7d 8 0x137020135020204]⟩,⟨2,0x37dc4e5,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x90dc2e9,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x9c1da5,0x1001010121100,[.raw 2 0x1f7775f 8 0x13a020133022404]⟩,⟨2,0x44f79dc,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x1380201360203020106]⟩,⟨2,0xd20e81,0x110110201110,[.raw 2 0x35d7f57 10 0x1360203020106013802]⟩,⟨2,0x3b352ee,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1380201040136020304]⟩,⟨2,0x54eee50,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013702]⟩,⟨2,0x3cac958,0x1001010101112,[.raw 2 0x1f77757 8 0x131020304013b02]⟩,⟨2,0x169661,0x110110001112,[.raw 2 0x35d7f57 8 0x130020b04013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12647.length) := [(0x99216,0,0),(0x1323ad,0,1),(0x13239c,0,2),(0x132694,0,3),(0x132615,0,4),(0x1328bd,0,5),(0x13254e,0,6),(0x13284c,0,7),(0x132aff,0,8),(0x1326c3,0,9),(0x132a75,0,10),(0x13256c,0,11),(0x1320ce,0,12),(0x99004,1,1),(0x132101,1,2),(0x1326bb,1,3),(0x132676,1,4),(0x1329e8,1,5),(0x132657,1,6),(0x132905,1,7),(0x132af0,1,8),(0x1328f6,1,9),(0x132cc2,1,10),(0x1320e3,1,11),(0x13202d,1,12),(0x98f77,2,2),(0x1326af,2,3),(0x132785,2,4),(0x13297a,2,5),(0x1325d4,2,6),(0x132846,2,7),(0x132c48,2,8),(0x1326d7,2,9),(0x132d71,2,10),(0x1322f6,2,11),(0x132074,2,12),(0x99357,3,3),(0x1326b7,3,4),(0x1326b3,3,5),(0x1326a8,3,6),(0x1326aa,3,7),(0x1326b1,3,8),(0x13269b,3,9),(0x1326ab,3,10),(0x1326a8,3,11),(0x1326b6,3,12),(0x11b59351,3,13),(0xaa0fb425,3,35),(0x3184a64a,3,45),(0x44136e05,3,46),(0x6c6006c3,3,53),(0x546e7c6e,3,55),(0x90576fd6,3,58),(0x992c0,4,4),(0x1327e7,4,5),(0x132565,4,6),(0x13274d,4,7),(0x13270b,4,8),(0x1327ac,4,9),(0x13269c,4,10),(0x1326d9,4,11),(0x132561,4,12),(0x991aa,5,5),(0x13287b,5,6),(0x1324c6,5,7),(0x132457,5,8),(0x1324b2,5,9),(0x132390,5,10),(0x13292e,5,11),(0x132b19,5,12),(0x991fe,6,6),(0x13273e,6,7),(0x13289d,6,8),(0x1326f3,6,9),(0x1327cb,6,10),(0x1328ba,6,11),(0x1324a2,6,12),(0x992a3,7,7),(0x132514,7,8),(0x13251f,7,9),(0x132483,7,10),(0x13291c,7,11),(0x1329f4,7,12),(0x99067,8,8),(0x132542,8,9),(0x132118,8,10),(0x1327f4,8,11),(0x132c6f,8,12),(0x9935c,9,9),(0x1324fe,9,10),(0x132905,9,11),(0x132b05,9,12),(0x7586d3b7,9,53),(0x98ffa,10,10),(0x132af5,10,11),(0x132d59,10,12),(0x98f00,11,11),(0x1321ac,11,12),(0x2b472745,11,35),(0x3c5ce361,11,43),(0x23616b83,11,48),(0xe7bf3c1,11,50),(0x98f67,12,12),(0x58068071,14,35),(0x6b2fa88,17,53),(0x1b33a846,18,35),(0x998ae44,18,50),(0x1d4d4991,24,35),(0x1247ece4,24,53),(0xfe75b5f,25,57),(0x11609375,26,50),(0x2f4c06d,26,53),(0x484e89,29,39),(0x43596cf,29,46),(0x20837e0,29,53),(0x1ba126af,30,50),(0x2ae08f9b,31,35),(0x2890177,32,50),(0x25061450,32,52),(0x16dd5bd1,33,57),(0x53c03a8,34,58),(0x1acc22e,35,39),(0x64b26f,35,40),(0x6f6f058,35,54),(0x66125864,36,51),(0x266a759b,36,58),(0x1f8039,39,48),(0x4b8411,39,51),(0x89564f,39,59),(0x12a513d5,43,44),(0x460a123a,43,45),(0x19984dab,43,46),(0x107a3738,43,51),(0x121a4ec3,43,52),(0xa2ac71,43,57),(0x11a2dc54,43,58),(0x105a34d,44,48),(0x22313f33,44,50),(0x17c7d51d,44,53),(0x14c4a4b6,45,48),(0xfbe2d4c,45,50),(0x12c0335a,46,47),(0x35a51374,46,48),(0x10b7dc61,46,51),(0x2491df17,46,52),(0x4381365d,47,53),(0x120185a7,47,58),(0x13884a3c,48,52),(0xccf8847,48,58),(0x4172cfcf,49,53),(0xbc61c71,50,57),(0x3371a0a4,50,58),(0x4b98aa03,51,52),(0x55234a5a,51,56),(0x759aa11,52,53),(0x58fec428,52,58),(0xd5cc0b2,52,59),(0x7499e65,53,56),(0x287dd5b,55,56),(0x1646ae51,56,56),(0x1fab3257,56,57),(0xb8581c0,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb19b0,![18,36,20,0,5,-17,-2,-17,-20,-18,-29,39,40]),(0x21f298c,![3,-2,-1,0,-1,0,-4,1,-1,-1,3,0,3]),(0xdce28,![30,-8,-11,0,24,-15,38,-6,-17,-28,4,-40,9]),(0x9f177,![18,8,27,0,-21,36,-9,16,-40,17,-21,-31,-3]),(0xd51ad,![15,18,40,0,-3,-17,14,-5,-28,2,-30,3,25]),(0xc4b9e,![38,-40,-8,0,-10,11,-11,-13,-17,13,15,0,26]),(0x204b3ea,![3,1,-3,0,4,-4,-1,-1,3,4,-3,-3,0]),(0xd684d,![29,-5,2,0,11,-3,19,0,-2,-40,4,-18,-19])]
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
theorem conclusion : AffineWireTree.Solves t12647 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12647

namespace W113Vega13.C00.N12648
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12648.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x266180a1427d5e466778d24a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xf6138d368463a8204948ce,0x111011200011,[.raw 2 0x3575ff5 33 0x4a63902933619310e2a012905ee23019622281e6e1d281c018c19079d17013202]⟩,⟨2,0xfded9418f9af59680e08682,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x3cfd8d3ba1a78c084d5a444,0x110101000021,[.raw 2 0x35ddffd 10 0x13a0201350203020206]⟩,⟨2,0x127cc14dcb8da31b01dc2224,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0xbf0a9e1e22074358574058,0x110101021001,[.raw 2 0x35ddf7d 8 0x137020135020204]⟩,⟨2,0x8f19cbc6a51ee5ca031fbfa,0x1020100110100,[.raw 2 0x1fdf5df 12 0x13601330232012b08013902]⟩,⟨2,0x1dad122fe21c1a42b76b88,0x1001010111120,[.raw 2 0x1f7755f 10 0x1350203020206013a02]⟩,⟨2,0x6094836df59635b8ad92308,0x1001010110120,[.raw 2 0x1f775df 10 0x135020204013a020304]⟩,⟨2,0x370959bf76f5163ef797ce6,0x1201100111000,[.raw 2 0x1f5f57f 8 0x134020304012d02]⟩,⟨2,0x2a2987287145ace34b5600a,0x210011000111,[.raw 2 0x3df5fd5 8 0x12d020134020304]⟩,⟨2,0x5ca78ab65b934e8c785b22,0x2010011000111,[.raw 2 0x3df5fd5 12 0x132012d012b060134020304]⟩,⟨2,0xad4c06ab173418f176152e,0x210011001111,[.raw 2 0x3df5f55 8 0x12d020304013402]⟩,⟨2,0x8a8396ef1a5e09b652a31e4,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x9c7cac264691298f1c35324,0x121001010011,[.raw 2 0x377ddf5 12 0x1330201360132012b020308]⟩,⟨2,0x762ef058f05cd9859fff24e,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x14c06523779c407d429a2a,0x1001010120110,[.raw 2 0x1f777d7 8 0x135020204013702]⟩,⟨2,0x6c177b2d2b5dd4dee7fa696,0x110101011002,[.raw 2 0x35ddd7f 6 0x13702013102]⟩,⟨2,0xc5a1ad2eec76aaca7f0072c,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013702]⟩,⟨2,0x28f938ad0520fa1b6e270a6,0x1001001211011,[.raw 2 0x1f7dd75 10 0x1380203020106013602]⟩,⟨2,0x4326d8a8e4e0efac4e6a36,0x1021001010011,[.raw 2 0x1f7ddf5 12 0x1330132012b060136020304]⟩,⟨2,0x21a14f37228a2163eb9479a,0x110101200101,[.raw 2 0x35ddfdd 16 0x13a01380136020302020a0135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12648.length) := [(0x1375568199a6cf7c01fab2a,3,38),(0xd258df1f02481d2de74d76e,9,39),(0x43cd569f2635612b9a382280,13,35),(0xea1eaade7c0c37b8b715654,13,46),(0x628c6a67586331875418dce,13,57),(0xf0ae133a7d63c4087541074,14,14),(0xc352149d3ded5846b796e24,14,16),(0x354120447375cbad36a0300c,14,35),(0x12efb256e499700006c03816,14,45),(0x768034ef65410c101119b06,14,53),(0x43ea87b4d666a32c2f55cebc,15,35),(0xcc9d97e651e348a48e5abce,15,50),(0x2758d6c2e5b9a0a6150cb74,15,52),(0x2e2248e793c49585975cf04,16,35),(0x59823fb09c59378161fc964a,16,50),(0xae7a010166a7e48439c39c0,17,35),(0x245e3414bb34a039b19d30f0,17,50),(0x1cf45b58fc9e088be59c7aa,17,52),(0x596368a950964dc74be7034,18,50),(0x37ce9e55fd8cdd2ca868d6fc,18,51),(0x2452b606621fb50a506e4eb0,19,35),(0x2204d9600c5518a96478d10,19,50),(0x27ba48380b6c0e5944a6fa6,20,57),(0xd5d580b6c9eb40e5179a2,22,39),(0x25823c589406912f4daa28ac,22,45),(0x31861416282df2d8d828696,22,46),(0x97e9272d7a318c3102d7d0c,22,53),(0x2ecfc08e2b170ec345acafca,22,57),(0xe87e5228be8bca92fd69f96,23,48),(0x84ffe83df2bd0070c220222,23,54),(0x1892b1f06950cbe5ee98e618,24,24),(0x13701e70d1d72e7178a50148,24,29),(0x10e3a67a35a116106a07e628,24,32),(0xcca939b28874b4063af64c,24,39),(0x2f189075b40dc6000066c4ea,24,54),(0xc4f52e2d4d8205d7b7dff82,25,48),(0x1324546d9df5fbbeccc33a52,25,56),(0x91501410b1a53314a9ba8a8,26,45),(0x1bb38c4ecc33405647c010c0,26,46),(0x19c5d6378b6edb29fea08008,26,53),(0x406bf36b47960ce5c6e71142,27,58),(0x2d3bbd3f72476ba24c63276,28,50),(0x149e1d7db283a93f507ba00e,28,53),(0x40bf313583ff18a55c0a8b48,29,53),(0xd1c2287c759e0db345de582,31,58),(0x146dd53e59866b11c4c3e70,32,32),(0xf36f7df377e26034e51b20,32,39),(0xc7f36f608a9db176c3d814,32,52),(0x27f0685ca5b6d666a7c75984,33,35),(0x18c99ceb97e7b50edc2d50c0,33,52),(0x36d4bc145dec4e26557e1202,33,57),(0x950c58ca5a74d4aaa72ab254,33,58),(0x183ff30170d9c04a765e2d48,35,42),(0x30fc819261c424460249e5,38,53),(0x8e152df87b28090b6e9d638,38,58),(0xddf2f4792bc0da973c3,39,39),(0x600583968e1086880cd6c3,39,56),(0x2067c9524e3b81da8fa5f00,40,50),(0x2efbefc499c2ab9ccf73e1e,40,53),(0x72ada674e9057a08a5229c8,40,55),(0x12a879f6e3c5c101259feb,40,58),(0x185567cc697856667dd9bb1,41,56),(0x4dd247197c538ab9bca91c7,42,50),(0x14aa8d25d70754e2712398a,42,54),(0x35b83ecea97f10f5c5e89b4,42,58),(0xcb59e7885518a51de8b67c5,46,46),(0x1b54fa2b06ff63a00d5731e3,46,51),(0x44b9bf55fe4e7854c3bd1735,48,54),(0x11b24ceea919d0281852136d,53,56),(0x3502a36429c0655f511ea2a,54,54)]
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
theorem conclusion : AffineWireTree.Solves t12648 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12648

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve12648 : AffineWireTree.Solves t12648 goal := N12648.conclusion
theorem solve12647 : AffineWireTree.Solves t12647 goal := N12647.conclusion
theorem solve12646 : AffineWireTree.Solves t12646 goal := N12646.conclusion
theorem solve12645 : AffineWireTree.Solves t12645 goal := AffineWireTree.combine t12645 l12645 goal solve12646 solve12647
theorem solve12644 : AffineWireTree.Solves t12644 goal := AffineWireTree.combine t12644 l12644 goal solve12645 solve12648
theorem solve12643 : AffineWireTree.Solves t12643 goal := N12643.conclusion
theorem solve12642 : AffineWireTree.Solves t12642 goal := N12642.conclusion
theorem solve12641 : AffineWireTree.Solves t12641 goal := N12641.conclusion
theorem solve12640 : AffineWireTree.Solves t12640 goal := AffineWireTree.combine t12640 l12640 goal solve12641 solve12642
theorem solve12639 : AffineWireTree.Solves t12639 goal := AffineWireTree.combine t12639 l12639 goal solve12640 solve12643
theorem solve12638 : AffineWireTree.Solves t12638 goal := AffineWireTree.combine t12638 l12638 goal solve12639 solve12644
theorem solve12637 : AffineWireTree.Solves t12637 goal := N12637.conclusion
theorem solve12636 : AffineWireTree.Solves t12636 goal := N12636.conclusion
theorem solve12635 : AffineWireTree.Solves t12635 goal := AffineWireTree.combine t12635 l12635 goal solve12636 solve12637
theorem solve12634 : AffineWireTree.Solves t12634 goal := N12634.conclusion
theorem solve12633 : AffineWireTree.Solves t12633 goal := AffineWireTree.combine t12633 l12633 goal solve12634 solve12635
theorem solve12632 : AffineWireTree.Solves t12632 goal := N12632.conclusion
theorem solve12631 : AffineWireTree.Solves t12631 goal := N12631.conclusion
theorem solve12630 : AffineWireTree.Solves t12630 goal := AffineWireTree.combine t12630 l12630 goal solve12631 solve12632
theorem solve12629 : AffineWireTree.Solves t12629 goal := AffineWireTree.combine t12629 l12629 goal solve12630 solve12633
theorem solve12628 : AffineWireTree.Solves t12628 goal := AffineWireTree.combine t12628 l12628 goal solve12629 solve12638
theorem solve12627 : AffineWireTree.Solves t12627 goal := N12627.conclusion
theorem solve12626 : AffineWireTree.Solves t12626 goal := N12626.conclusion
theorem solve12625 : AffineWireTree.Solves t12625 goal := AffineWireTree.combine t12625 l12625 goal solve12626 solve12627
theorem solve12624 : AffineWireTree.Solves t12624 goal := AffineWireTree.combine t12624 l12624 goal solve12625 solve12628
theorem solve12623 : AffineWireTree.Solves t12623 goal := N12623.conclusion
theorem solve12622 : AffineWireTree.Solves t12622 goal := N12622.conclusion
theorem solve12621 : AffineWireTree.Solves t12621 goal := N12621.conclusion
theorem solve12620 : AffineWireTree.Solves t12620 goal := N12620.conclusion
theorem solve12619 : AffineWireTree.Solves t12619 goal := AffineWireTree.combine t12619 l12619 goal solve12620 solve12621
theorem solve12618 : AffineWireTree.Solves t12618 goal := AffineWireTree.combine t12618 l12618 goal solve12619 solve12622
theorem solve12617 : AffineWireTree.Solves t12617 goal := N12617.conclusion
theorem solve12616 : AffineWireTree.Solves t12616 goal := AffineWireTree.combine t12616 l12616 goal solve12617 solve12618
theorem solve12615 : AffineWireTree.Solves t12615 goal := N12615.conclusion
theorem solve12614 : AffineWireTree.Solves t12614 goal := N12614.conclusion
theorem solve12613 : AffineWireTree.Solves t12613 goal := AffineWireTree.combine t12613 l12613 goal solve12614 solve12615
theorem solve12612 : AffineWireTree.Solves t12612 goal := AffineWireTree.combine t12612 l12612 goal solve12613 solve12616
theorem solve12611 : AffineWireTree.Solves t12611 goal := N12611.conclusion
theorem solve12610 : AffineWireTree.Solves t12610 goal := N12610.conclusion
theorem solve12609 : AffineWireTree.Solves t12609 goal := AffineWireTree.combine t12609 l12609 goal solve12610 solve12611
theorem solve12608 : AffineWireTree.Solves t12608 goal := N12608.conclusion
theorem solve12607 : AffineWireTree.Solves t12607 goal := AffineWireTree.combine t12607 l12607 goal solve12608 solve12609
theorem solve12606 : AffineWireTree.Solves t12606 goal := N12606.conclusion
theorem solve12605 : AffineWireTree.Solves t12605 goal := N12605.conclusion
theorem solve12604 : AffineWireTree.Solves t12604 goal := AffineWireTree.combine t12604 l12604 goal solve12605 solve12606
theorem solve12603 : AffineWireTree.Solves t12603 goal := AffineWireTree.combine t12603 l12603 goal solve12604 solve12607
theorem solve12602 : AffineWireTree.Solves t12602 goal := AffineWireTree.combine t12602 l12602 goal solve12603 solve12612
theorem solve12601 : AffineWireTree.Solves t12601 goal := N12601.conclusion
theorem solve12600 : AffineWireTree.Solves t12600 goal := N12600.conclusion
theorem solve12599 : AffineWireTree.Solves t12599 goal := AffineWireTree.combine t12599 l12599 goal solve12600 solve12601
theorem solve12598 : AffineWireTree.Solves t12598 goal := N12598.conclusion
theorem solve12597 : AffineWireTree.Solves t12597 goal := N12597.conclusion
theorem solve12596 : AffineWireTree.Solves t12596 goal := AffineWireTree.combine t12596 l12596 goal solve12597 solve12598
theorem solve12595 : AffineWireTree.Solves t12595 goal := AffineWireTree.combine t12595 l12595 goal solve12596 solve12599
theorem solve12594 : AffineWireTree.Solves t12594 goal := N12594.conclusion
theorem solve12593 : AffineWireTree.Solves t12593 goal := AffineWireTree.combine t12593 l12593 goal solve12594 solve12595
theorem solve12592 : AffineWireTree.Solves t12592 goal := N12592.conclusion
theorem solve12591 : AffineWireTree.Solves t12591 goal := N12591.conclusion
theorem solve12590 : AffineWireTree.Solves t12590 goal := N12590.conclusion
theorem solve12589 : AffineWireTree.Solves t12589 goal := AffineWireTree.combine t12589 l12589 goal solve12590 solve12591
theorem solve12588 : AffineWireTree.Solves t12588 goal := AffineWireTree.combine t12588 l12588 goal solve12589 solve12592
theorem solve12587 : AffineWireTree.Solves t12587 goal := N12587.conclusion
theorem solve12586 : AffineWireTree.Solves t12586 goal := N12586.conclusion
theorem solve12585 : AffineWireTree.Solves t12585 goal := AffineWireTree.combine t12585 l12585 goal solve12586 solve12587
theorem solve12584 : AffineWireTree.Solves t12584 goal := N12584.conclusion
theorem solve12583 : AffineWireTree.Solves t12583 goal := AffineWireTree.combine t12583 l12583 goal solve12584 solve12585
theorem solve12582 : AffineWireTree.Solves t12582 goal := N12582.conclusion
theorem solve12581 : AffineWireTree.Solves t12581 goal := AffineWireTree.combine t12581 l12581 goal solve12582 solve12583
theorem solve12580 : AffineWireTree.Solves t12580 goal := AffineWireTree.combine t12580 l12580 goal solve12581 solve12588
theorem solve12579 : AffineWireTree.Solves t12579 goal := N12579.conclusion
theorem solve12578 : AffineWireTree.Solves t12578 goal := N12578.conclusion
theorem solve12577 : AffineWireTree.Solves t12577 goal := N12577.conclusion
theorem solve12576 : AffineWireTree.Solves t12576 goal := AffineWireTree.combine t12576 l12576 goal solve12577 solve12578
theorem solve12575 : AffineWireTree.Solves t12575 goal := AffineWireTree.combine t12575 l12575 goal solve12576 solve12579
theorem solve12574 : AffineWireTree.Solves t12574 goal := N12574.conclusion
theorem solve12573 : AffineWireTree.Solves t12573 goal := N12573.conclusion
theorem solve12572 : AffineWireTree.Solves t12572 goal := AffineWireTree.combine t12572 l12572 goal solve12573 solve12574
theorem solve12571 : AffineWireTree.Solves t12571 goal := AffineWireTree.combine t12571 l12571 goal solve12572 solve12575
theorem solve12570 : AffineWireTree.Solves t12570 goal := N12570.conclusion
theorem solve12569 : AffineWireTree.Solves t12569 goal := N12569.conclusion
theorem solve12568 : AffineWireTree.Solves t12568 goal := AffineWireTree.combine t12568 l12568 goal solve12569 solve12570
theorem solve12567 : AffineWireTree.Solves t12567 goal := N12567.conclusion
theorem solve12566 : AffineWireTree.Solves t12566 goal := AffineWireTree.combine t12566 l12566 goal solve12567 solve12568
theorem solve12565 : AffineWireTree.Solves t12565 goal := AffineWireTree.combine t12565 l12565 goal solve12566 solve12571
theorem solve12564 : AffineWireTree.Solves t12564 goal := AffineWireTree.combine t12564 l12564 goal solve12565 solve12580
theorem solve12563 : AffineWireTree.Solves t12563 goal := AffineWireTree.combine t12563 l12563 goal solve12564 solve12593
theorem solve12562 : AffineWireTree.Solves t12562 goal := AffineWireTree.combine t12562 l12562 goal solve12563 solve12602
theorem solve12561 : AffineWireTree.Solves t12561 goal := AffineWireTree.combine t12561 l12561 goal solve12562 solve12623
theorem solve12560 : AffineWireTree.Solves t12560 goal := AffineWireTree.combine t12560 l12560 goal solve12561 solve12624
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
    have v12560 : Valid t12560 x := by
      refine push_valid 38 t12472 ⟨negLinear l12472, true⟩ x v12472 ?_
      change 0 < evalLinear (negLinear l12472) x
      rw [evalLinear_neg, e12472]
      exact neg_pos.mpr (hneg 3405 (by decide))
    exact solve12560 x (fun j => hw.nonneg _) (weights_mass w hw) v12560
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
