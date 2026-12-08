import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
def t12111 := AffineClosure.positive t12110 l12110
def l12111 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t12112 := AffineClosure.positive t12111 l12111
def l12112 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12113 := AffineClosure.positive t12112 l12112
def l12113 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12114 := AffineClosure.positive t12113 l12113
def l12114 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12115 := AffineClosure.positive t12114 l12114
def l12115 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12116 := AffineClosure.positive t12115 l12115
def l12116 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12117 := AffineClosure.positive t12116 l12116
def t12118 := AffineClosure.negative t12116 l12116
def l12118 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t12119 := AffineClosure.positive t12118 l12118
def t12120 := AffineClosure.negative t12118 l12118
def t12121 := AffineClosure.negative t12115 l12115
def l12121 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12122 := AffineClosure.positive t12121 l12121
def t12123 := AffineClosure.negative t12121 l12121
def l12123 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,1,-1]
def t12124 := AffineClosure.positive t12123 l12123
def t12125 := AffineClosure.negative t12123 l12123
def t12126 := AffineClosure.negative t12114 l12114
def l12126 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12127 := AffineClosure.positive t12126 l12126
def t12128 := AffineClosure.negative t12126 l12126
def l12128 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,1,-1]
def t12129 := AffineClosure.positive t12128 l12128
def t12130 := AffineClosure.negative t12128 l12128
def l12130 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12131 := AffineClosure.positive t12130 l12130
def t12132 := AffineClosure.negative t12130 l12130
def t12133 := AffineClosure.negative t12113 l12113
def l12133 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t12134 := AffineClosure.positive t12133 l12133
def l12134 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,1,1]
def t12135 := AffineClosure.positive t12134 l12134
def l12135 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12136 := AffineClosure.positive t12135 l12135
def l12136 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t12137 := AffineClosure.positive t12136 l12136
def l12137 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t12138 := AffineClosure.positive t12137 l12137
def t12139 := AffineClosure.negative t12137 l12137
def l12139 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t12140 := AffineClosure.positive t12139 l12139
def t12141 := AffineClosure.negative t12139 l12139
def t12142 := AffineClosure.negative t12136 l12136
def t12143 := AffineClosure.negative t12135 l12135
def t12144 := AffineClosure.negative t12134 l12134
def l12144 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t12145 := AffineClosure.positive t12144 l12144
def l12145 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t12146 := AffineClosure.positive t12145 l12145
def l12146 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t12147 := AffineClosure.positive t12146 l12146
def l12147 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12148 := AffineClosure.positive t12147 l12147
def l12148 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t12149 := AffineClosure.positive t12148 l12148
def l12149 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t12150 := AffineClosure.positive t12149 l12149
def l12150 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12151 := AffineClosure.positive t12150 l12150
def t12152 := AffineClosure.negative t12150 l12150
def t12153 := AffineClosure.negative t12149 l12149
def l12153 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12154 := AffineClosure.positive t12153 l12153
def t12155 := AffineClosure.negative t12153 l12153
def l12155 : Linear 13 := ![-1,1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t12156 := AffineClosure.positive t12155 l12155
def l12156 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t12157 := AffineClosure.positive t12156 l12156
def t12158 := AffineClosure.negative t12156 l12156
def t12159 := AffineClosure.negative t12155 l12155
def t12160 := AffineClosure.negative t12148 l12148
def l12160 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t12161 := AffineClosure.positive t12160 l12160
def t12162 := AffineClosure.negative t12160 l12160
def l12162 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t12163 := AffineClosure.positive t12162 l12162
def t12164 := AffineClosure.negative t12162 l12162
def l12164 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t12165 := AffineClosure.positive t12164 l12164
def l12165 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t12166 := AffineClosure.positive t12165 l12165
def t12167 := AffineClosure.negative t12165 l12165
def t12168 := AffineClosure.negative t12164 l12164
def t12169 := AffineClosure.negative t12147 l12147
def t12170 := AffineClosure.negative t12146 l12146
def l12170 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,-1,1]
def t12171 := AffineClosure.positive t12170 l12170
def l12171 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t12172 := AffineClosure.positive t12171 l12171
def t12173 := AffineClosure.negative t12171 l12171
def l12173 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,-1,1,1,1,1,-1]
def t12174 := AffineClosure.positive t12173 l12173
def t12175 := AffineClosure.negative t12173 l12173
def t12176 := AffineClosure.negative t12170 l12170
def t12177 := AffineClosure.negative t12145 l12145
def l12177 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t12178 := AffineClosure.positive t12177 l12177
def l12178 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t12179 := AffineClosure.positive t12178 l12178
def l12179 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t12180 := AffineClosure.positive t12179 l12179
def t12181 := AffineClosure.negative t12179 l12179
def t12182 := AffineClosure.negative t12178 l12178
def t12183 := AffineClosure.negative t12177 l12177
def t12184 := AffineClosure.negative t12144 l12144
def t12185 := AffineClosure.negative t12133 l12133
def t12186 := AffineClosure.negative t12112 l12112
def l12186 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,-1,1,-1,1]
def t12187 := AffineClosure.positive t12186 l12186
def l12187 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t12188 := AffineClosure.positive t12187 l12187
def l12188 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12189 := AffineClosure.positive t12188 l12188
def t12190 := AffineClosure.negative t12188 l12188
def l12190 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12191 := AffineClosure.positive t12190 l12190
def t12192 := AffineClosure.negative t12190 l12190
def t12193 := AffineClosure.negative t12187 l12187
def t12194 := AffineClosure.negative t12186 l12186
def l12194 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t12195 := AffineClosure.positive t12194 l12194
def l12195 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12196 := AffineClosure.positive t12195 l12195
def l12196 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t12197 := AffineClosure.positive t12196 l12196
def t12198 := AffineClosure.negative t12196 l12196
def l12198 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t12199 := AffineClosure.positive t12198 l12198
def l12199 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t12200 := AffineClosure.positive t12199 l12199
def t12201 := AffineClosure.negative t12199 l12199
def t12202 := AffineClosure.negative t12198 l12198
def l12202 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t12203 := AffineClosure.positive t12202 l12202
def l12203 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t12204 := AffineClosure.positive t12203 l12203
def t12205 := AffineClosure.negative t12203 l12203
def t12206 := AffineClosure.negative t12202 l12202
def t12207 := AffineClosure.negative t12195 l12195
def l12207 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t12208 := AffineClosure.positive t12207 l12207
def t12209 := AffineClosure.negative t12207 l12207
def t12210 := AffineClosure.negative t12194 l12194
def l12210 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t12211 := AffineClosure.positive t12210 l12210
def l12211 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t12212 := AffineClosure.positive t12211 l12211
def t12213 := AffineClosure.negative t12211 l12211
def t12214 := AffineClosure.negative t12210 l12210
def l12214 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t12215 := AffineClosure.positive t12214 l12214
def l12215 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,-1,-1]
def t12216 := AffineClosure.positive t12215 l12215
def t12217 := AffineClosure.negative t12215 l12215
def t12218 := AffineClosure.negative t12214 l12214
def l12218 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t12219 := AffineClosure.positive t12218 l12218
def l12219 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t12220 := AffineClosure.positive t12219 l12219
def l12220 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t12221 := AffineClosure.positive t12220 l12220
def t12222 := AffineClosure.negative t12220 l12220
def l12222 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t12223 := AffineClosure.positive t12222 l12222
def t12224 := AffineClosure.negative t12222 l12222
def t12225 := AffineClosure.negative t12219 l12219
def t12226 := AffineClosure.negative t12218 l12218
end W113Vega13.C00

namespace W113Vega13.C00.N12117
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12117.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3f6eadf8083285339ea3e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x50c8d81a96c729a69178c,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0xace3a6726272ec69973e8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x285511250aafdcb9d053aa,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x13602013a020604]⟩,⟨2,0x2209ef47a96572cf1205c,0x1001010120001,[.raw 2 0x1f777fd 31 0x13602283a05391e3828343c3332321e2e2d2c022716210a1d0818040e781b]⟩,⟨2,0x23cb849cf889e9e31500b4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xae0cc2412c36dc0df7e7a,0x110121001110,[.raw 2 0x35ddf57 8 0x13a020604013602]⟩,⟨2,0x3b7fc5ba9f11c0de45be4,0x110121000110,[.raw 2 0x35ddfd7 12 0x13a012c012b060136020304]⟩,⟨2,0x484181060ae4678be30ba,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x13916f247b199f190bedba,0x110210001110,[.raw 2 0x35f7f57 10 0x13a02012f012c012b06]⟩,⟨2,0x36a76adf83c32ff9a6d8e6,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13902012c0209020306]⟩,⟨2,0x4aea88cfba46b6e4e5d44,0x1020110100100,[.raw 2 0x1fd77df 31 0x293397d360390350293327d2e082a032903280827032605a3150133020304]⟩,⟨2,0xe6541dbe5b66fbfdce010,0x20110101100,[.raw 2 0x3fd775f 31 0x1350203042d3914381436018c332832372e012706160e130a12160e019b17]⟩,⟨2,0x542bc6392b744a76f65e2,0x110101020110,[.raw 2 0x35ddfd7 16 0x13a01330132012c012b0a0136020304]⟩,⟨2,0x22662b62b33739693f5a,0x110120001110,[.raw 2 0x35dff57 8 0x13a020136020604]⟩,⟨2,0x134c3304d9e92c620577c,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x67dc6b8295cf4a849c906,0x2001010100111,[.raw 2 0x3f777d5 6 0x13102012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12117.length) := [(0x94d08258643730e5b5450,3,38),(0x1f300a10ba0d0b8a4100c0,3,39),(0x1140d33c06917436d463e4,3,40),(0x4228c328b3d29f73c1312,3,41),(0x806f2a9397fb8d366c786,3,42),(0x1dfbdaca142439a63ab6ec,9,39),(0x3ca39f8e63c7842aff6f4,14,14),(0xe0e4f8ab2a350d14cf534,14,18),(0x5bff619bff9bea1946f58,16,44),(0x2342beada6c625711f60,16,51),(0xd30fd6fc63f7e8702f2b8,16,58),(0x3dba5c38d22472971385c,17,46),(0x2d7bb6b54d2e6bd6a9e21e,18,46),(0x30b29df50a2d3d71beee50,18,50),(0x33aa5869ada8a7a2ff8404,18,57),(0x2081e8b1819b2fc3bb5ee4,19,58),(0x10838142c483243ce54dea,22,52),(0x529bb1cd8fc1eaa632dc96,22,58),(0x4503f4b5425b05be80c54,23,29),(0x1c8250987729ec230bfd32,23,53),(0x1442c241088e741c2a63f8,24,29),(0x567aaf6efbe1a8bf1eac28,24,34),(0x5e0b8ca2f263a43e021b2,24,46),(0x527add93c04547b480a698,24,47),(0x115430ddf66ccfac688ad2,24,53),(0x2b1abef2f7420b59be614,24,56),(0x1909fd2db17ed4cfe96bec,25,34),(0x298fa541ad77e4b71c2990,25,35),(0xc73a4d902a988ed241b14,25,51),(0x2b28385cdeb6a9d4a6dcf8,26,34),(0x1106f3fa8217622ee35d5c,26,35),(0x1475d88aeff67ccd89f40e,26,51),(0x3035610780ee251ac11426,26,56),(0x29a08b83c597af0ff60942,26,57),(0x801f0fe2f24bd283d8b78,27,29),(0x12a05a6b335e935b2760,27,39),(0x8df8d1e68a106759ef0ca,27,46),(0x142c8c9d5da79e5993e6b0,28,29),(0xf73a714fc199ea63cc744,28,50),(0x8def2dd592e4682f3da06,28,52),(0x2b40578def72dcd24f90e,28,53),(0x74fad3a51cbdf9d684858,28,56),(0x1d88f56885959f0b07848,29,30),(0x3a95e913016d8cd5f6518,29,31),(0x1f6ce19d061b926cf178e0,29,32),(0x48adb36862d507f2681c4,29,33),(0x6593212dd45ceb9b127a,29,42),(0x2f5318e6c9ae57f23747ce,31,55),(0x375c5db162596896c03caa,31,57),(0x1ee6aff2952fc3af87109c,32,53),(0xc7e5952adc729e76dc0d8,32,56),(0x40ee1e93bfd9d0c7ee329e,32,58),(0x2ccb7ca8389c022dc8ae94,33,34),(0x16a687a1d7f318227e21ec,33,58),(0xd761c9da302079167ab54,35,38),(0x1f73fb390a9337ba71d50,35,39),(0xcfd90cd8b960f79961e16,35,41),(0x23eee4e54abf47440ec82,38,47),(0x5f0a3dcd76b8771af5b33,38,56),(0x36d74389b2bacfe43bfe,39,39),(0x1e7c8baf018e146bd23bad,39,44),(0x7e462069f548056fa16e3,39,49),(0x6f95150e019a7ce508b4c,39,52),(0x76bd70fc380c4c1bb1bd2,39,58),(0x5e0e6bc8e212dda83d945,40,52),(0x6cdcf94ee5502bd5b0718,41,51),(0x16bc13a3f8cd4b239ff74,41,58),(0x1dc0ac70764d8be99d0ef,42,51),(0x1eb59a609b0ec9a606bba5,44,46),(0x33b77309fcf1c8e3c4c0e0,44,47),(0xeae4fa567a4a927a4dd585,44,50),(0x6d79c8eaed60d9c02f9864,46,49),(0xc8ee9241d9f6addf69f598,49,57),(0x66f4a1bd111bf32bd5cccf,53,53),(0x17c2b4ce3b5b3ad9794372,54,56)]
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
theorem conclusion : AffineWireTree.Solves t12117 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12117

namespace W113Vega13.C00.N12119
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12119.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xd89b4c7,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202013b020604]⟩,⟨2,0x5176325,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x8473850,0x110110201110,[.raw 2 0x35d7f57 27 0x53b05380535053205300a22061e021d0210140b0a031917013a02]⟩,⟨2,0x9936ab9,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13902012c0209020306]⟩,⟨2,0x6af4205,0x1010010001211,[.raw 2 0x1df7f75 8 0x13702012c020904]⟩,⟨2,0x51d67bb,0x110110000112,[.raw 2 0x35d7fd7 10 0x13b022404013a020304]⟩,⟨2,0x4e5c26f,0x1101001210011,[.raw 2 0x177ddf5 12 0x13a020b0201060135020304]⟩,⟨2,0x314b117,0x1001010121010,[.raw 2 0x1f77777 14 0x13802013b013a0130012e012c0a]⟩,⟨2,0x17c7d4a,0x1121001010011,[.raw 2 0x177ddf5 29 0x53a14390a382d33052f192e0a22021606130411080e3c170135020304]⟩,⟨2,0x1db747a,0x2001010100111,[.raw 2 0x3f777d5 6 0x13102012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12119.length) := [(75352,0,0),(0x24e43,0,1),(0x24dcb,0,2),(0x24df8,0,3),(0x24eab,0,4),(0x24fcb,0,5),(0x24e19,0,6),(0x24c1e,0,7),(0x24ffb,0,8),(0x24be2,0,9),(0x24cac,0,10),(0x24e5e,0,11),(0x24e40,0,12),(74113,1,1),(0x24fa2,1,2),(0x24e24,1,3),(0x24eac,1,4),(0x2510c,1,5),(0x24b2e,1,6),(0x24fd7,1,7),(0x24d6c,1,8),(0x24eeb,1,9),(0x24fdd,1,10),(0x24695,1,11),(0x24c71,1,12),(0x4ad34c78,1,59),(75631,2,2),(0x24dcf,2,3),(0x250d4,2,4),(0x24b6a,2,5),(0x24b84,2,6),(0x24dcf,2,7),(0x24cde,2,8),(0x24fb7,2,9),(0x24ec3,2,10),(0x2512f,2,11),(0x24bf7,2,12),(75512,3,3),(0x24dc7,3,4),(0x24ded,3,5),(0x24e04,3,6),(0x24def,3,7),(0x24e02,3,8),(0x24e0d,3,9),(0x24e12,3,10),(0x24e08,3,11),(0x24df3,3,12),(0x28cfb721,3,16),(0x4b8a3403,3,24),(0x20384a59,3,29),(0x14785d37,3,32),(0x3a6d83f,3,39),(0x11d6616,3,44),(0x16f33dda5,3,46),(0xe28d84c,3,50),(0x16283e101,3,53),(0x5d3462d0,3,59),(76212,4,4),(0x24ad2,4,5),(0x24910,4,6),(0x249f3,4,7),(0x24f8c,4,8),(0x24d5d,4,9),(0x24bb9,4,10),(0x2507b,4,11),(0x24efd,4,12),(75400,5,5),(0x25130,5,6),(0x24fa5,5,7),(0x24c2c,5,8),(0x24ed5,5,9),(0x24e99,5,10),(0x24e7f,5,11),(0x24e78,5,12),(76071,6,6),(0x250df,6,7),(0x24d96,6,8),(0x24d51,6,9),(0x24f0d,6,10),(0x24959,6,11),(0x24e37,6,12),(0xfc1c3ce,6,56),(75643,7,7),(0x24db1,7,8),(0x24e34,7,9),(0x24e54,7,10),(0x24e38,7,11),(0x24e40,7,12),(75363,8,8),(0x24ef5,8,9),(0x24e57,8,10),(0x24e15,8,11),(0x24dfa,8,12),(75105,9,9),(0x24ca2,9,10),(0x24e7a,9,11),(0x24f04,9,12),(75422,10,10),(0x24eaa,10,11),(0x24f52,10,12),(74969,11,11),(0x24d04,11,12),(0x72be2192,11,29),(0xbb6e006e,11,35),(0x85093483,11,50),(0x3737a334,11,52),(75221,12,12),(0x303a3a63,12,56),(0x19edece,18,29),(0xc268437,18,52),(0xc817b29,21,56),(0x85ae245,23,56),(0x15f89cb,24,35),(0x4dbadfa,25,56),(0x2ba16bb,29,29),(0x2ef5cdc,29,30),(0x12b34a,29,31),(0x48b724,29,32),(0x198e803,29,35),(0x74c8780,29,36),(0x971c3cb,29,44),(0x238cf58,29,46),(0x1f976238,29,53),(0x4ced42fb,31,35),(0x1097845,31,52),(0x61c555d,32,56),(0xb7c200,34,39),(0x64e1ce08,34,46),(0x7eb10ed0,34,59),(0x9dbc8d,35,40),(0x5501a81a,35,54),(0x70d849fc,35,56),(0xd737209,35,59),(0xcb81797,36,52),(0x84e2fdcb,36,59),(0x29ddbf,38,56),(0x559ac1f,39,44),(0xee6c1e,39,48),(0x148734f,39,52),(0x2d2a7d,39,56),(0x625b7df,39,59),(0xe7d9df,40,52),(0x112d7723,43,52),(0x3eba0653,44,46),(0x6758afea,44,50),(0x1bfad8b3,44,51),(0x3a24b670,44,53),(0x2b930ffa,44,55),(0xabb4aac,46,48),(0x1592b46f,46,56),(0xab0a171,46,59),(0x273bd9b1,48,51),(0x27af84fe,48,55),(0x1fc9376d,48,57),(0x2a38232a,50,53),(0x129ad651,50,54),(0x2e5fe6b6,50,56),(0x678774a,50,59),(0x42ea79ee,53,53),(0xc4c8a03,53,56),(0xb8fd7bb,53,58),(0xff24050,53,59),(0x256b00c9,55,59),(0xa3f1c67,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4f5d4,![33,-40,-12,0,18,-6,-12,13,-17,-1,10,-25,-6]),(0x2990a7,![40,-6,-9,0,9,-4,-11,-1,-11,-18,-7,-6,15]),(0x5f78e,![10,-9,-30,0,-34,16,40,13,-3,7,8,-27,4]),(0xd7ff5,![7,-20,-26,0,33,-10,-16,4,36,15,14,-34,-40]),(0x928db,![18,40,-32,0,10,-29,17,-4,-13,27,10,31,-13]),(0x8ca20,![3,40,6,0,7,-14,-9,0,0,-31,-15,30,13]),(0x58b48,![40,2,-2,0,-23,-18,7,4,-11,8,-8,-18,33]),(71947,![20,-9,-19,0,40,-19,-13,-20,12,6,-4,-3,-3])]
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
theorem conclusion : AffineWireTree.Solves t12119 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12119

namespace W113Vega13.C00.N12120
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12120.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x473cd,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x3af51,0x2010010000111,[.raw 2 0x3df7fd5 10 0x13902013b020b020906]⟩,⟨2,28275,0x2110010000111,[.raw 2 0x35f7fd5 10 0x139020b04013b020904]⟩,⟨2,0x18c41,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,75706,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,26939,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x2c98c,0x1001010200111,[.raw 2 0x1f77fd5 14 0x13102013b01350133020b02030a]⟩,⟨2,536,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,26911,0x1101001210011,[.raw 2 0x177ddf5 12 0x13a020b0201060135020304]⟩,⟨2,24246,0x1121001010011,[.raw 2 0x177ddf5 29 0x53a14390a382d33052f192e0a22021606130411080e3c170135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12120.length) := [(311,0,0),(1710,0,1),(2282,0,2),(1591,0,3),(1945,0,4),(1594,0,5),(2017,0,6),(922,0,7),(1508,0,8),(1045,0,9),(1799,0,10),(1105,0,11),(2074,0,12),(0x1d446b,0,56),(710,1,1),(1228,1,2),(1523,1,3),(1631,1,4),(1926,1,5),(1715,1,6),(1862,1,7),(2000,1,8),(2227,1,9),(1833,1,10),(1379,1,11),(994,1,12),(452,2,2),(1530,2,3),(1371,2,4),(1993,2,5),(1660,2,6),(2066,2,7),(1708,2,8),(2563,2,9),(2031,2,10),(1467,2,11),(960,2,12),(0x104058,2,56),(796,3,3),(1672,3,4),(1773,3,5),(1717,3,6),(1688,3,7),(1748,3,8),(1891,3,9),(1826,3,10),(0x4e774c,3,11),(1456,3,12),(0x20281,3,29),(0xb71af5,3,36),(0x51445,3,46),(0x6c586,3,50),(0x200948,3,53),(799,4,4),(1791,4,5),(1580,4,6),(2109,4,7),(2057,4,8),(1992,4,9),(1656,4,10),(1770,4,11),(1135,4,12),(750,5,5),(1600,5,6),(1613,5,7),(1667,5,8),(1307,5,9),(1453,5,10),(1940,5,11),(2052,5,12),(835,6,6),(1662,6,7),(1326,6,8),(1664,6,9),(1692,6,10),(1864,6,11),(1961,6,12),(713,7,7),(2194,7,8),(1231,7,9),(1397,7,10),(1527,7,11),(1638,7,12),(1443,8,8),(1651,8,9),(1113,8,10),(2034,8,11),(944,8,12),(318,9,9),(1246,9,10),(1968,9,11),(2569,9,12),(0x1acddc,9,34),(0xcffec,9,35),(782,10,10),(1942,10,11),(2501,10,12),(78569,11,11),(1097,11,12),(0x3876d1,11,35),(0x229c5f,11,44),(0x5b472,11,45),(0x127388,11,49),(0x1056ba,11,53),(0x5d265,11,54),(0xc04c2,11,55),(716,12,12),(43609,14,34),(0x2ad9b,14,56),(0x66219,15,56),(0x38045,17,56),(0x33305,22,56),(5933,23,56),(0xa40ba,24,34),(73202,24,35),(0x2feee,24,56),(0x4107e,24,59),(0x38266,26,56),(0xa0d9d,26,59),(0x5e4b3,27,34),(89022,28,56),(0xde6c9,29,34),(0x748f1,29,48),(0xbbd3a,29,54),(97064,31,44),(0x1ef64,31,48),(0x4892d,31,51),(0x6c680,31,54),(0x89540,34,54),(0x6417a,34,55),(0x95901,34,57),(35419,35,39),(0xce864,35,47),(0xccff2,35,54),(0x232f8b,35,57),(0xf7091,36,44),(30719,36,48),(0x719ca,36,51),(7049,39,44),(61183,39,45),(15126,39,51),(70547,39,52),(14024,39,54),(4649,41,56),(0xdd779,44,46),(0xbe3fe,44,53),(0xd158f,44,59),(0xd3e8a,45,47),(4812,45,49),(0x187247,45,57),(0x43d11,46,48),(0xd2f94,47,56),(0x64988,48,53),(0x7371e,48,55),(0xbd909,48,57),(0x9cae6,48,59),(0x9e1c1,50,53),(0x8364e,51,57),(0x10aca1,51,59),(0xcbe07,53,53),(0x108343,54,57),(0x121a97,54,59),(0x21428,56,58),(0x503bf,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x27463,![4,-1,-2,0,-1,1,1,2,1,1,-2,0,-2]),(977,![21,-8,-5,0,-16,-1,6,-7,-40,6,15,0,24]),(393,![31,-20,-34,-6,-18,13,1,17,-9,40,19,-7,-25]),(0x38a50,![0,4,1,-2,-2,0,1,0,1,2,-2,1,-1]),(60128,![4,1,0,1,-1,-1,-1,1,-2,0,-1,3,3]),(91,![40,12,2,9,-10,-11,-9,12,-22,-5,-10,32,26])]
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
theorem conclusion : AffineWireTree.Solves t12120 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12120

namespace W113Vega13.C00.N12122
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12122.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x804fe9a4a18167bd022c944,0x1020010001111,[.raw 2 0x1ff7f55 26 0x13702193964363235192e0427012664231e20461d0a1101af15]⟩,⟨2,0x35c91bac25569d319094792,0x101102111000,[.raw 2 0x375f57f 10 0x139020132012d012b06]⟩,⟨2,0x6ce2d33619f415adce61236,0x1010020001111,[.raw 2 0x1dfff55 14 0x13702013a01390136012c012b0a]⟩,⟨2,0x3d8068ffe6ee98da9379fb8,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1390132012b06012d02]⟩,⟨2,0x36bab6ddad03c8d5d887468,0x1000100121100,[.raw 2 0x1fdf75f 31 0x13202193a19397d38323619347d3301fa2d042801263c1d28180a0d02ac19]⟩,⟨2,0x91999b0e3f8e4a367223c58,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x5a74ac1ec12f74728cc499e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x12e7bffbaf3a04822930456c,0x1001020110001,[.raw 2 0x1f7f5fd 31 0x13602463a0a392d34192e1e2c02270e1f061d0a1906180211020e040d781b]⟩,⟨2,0x2fdfab569ee394cbb6479c2,0x1001010120001,[.raw 2 0x1f777fd 40 0x1360202c53a01fa3802c53403903303c23201c82e02c52c0d270226019621641d1e18320e07841b]⟩,⟨2,0xc3a253137313d223498f5c0,0x1000100211100,[.raw 2 0x1fdfd5f 12 0x132020139012d012b022208]⟩,⟨2,0x936a9aecfc1690f2b20574c,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201390132012b06]⟩,⟨2,0x7da165b9fb6de5b3ccfb53e,0x1010010200111,[.raw 2 0x1df7fd5 25 0x3237283505330a320531052d32230e13020e040d3715013902]⟩,⟨2,0x5696aa1b7e12400e854456,0x101101211000,[.raw 2 0x375dd7f 25 0x139023237283505330a320531052d32230e13020e040d3715]⟩,⟨2,0xc3691ccb57972ed6d5e05d8,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,0x721706fa61cbf02703ca774,0x110210001110,[.raw 2 0x35f7f57 10 0x13a02012f012c012b06]⟩,⟨2,0x36951bb3de5a8ee23d9ad94,0x1000110121100,[.raw 2 0x1fd775f 27 0xa380f36053519320a2e0a2d052c081f0219081802102817013302]⟩,⟨2,0x12f3f07543f2feb5ae3b590,0x101121110000,[.raw 2 0x375d5ff 14 0x13a01390136012c012b0a013702]⟩,⟨2,0x1f609a15edca3333ca9313c,0x110121000110,[.raw 2 0x35ddfd7 12 0x13a012c012b060136020304]⟩,⟨2,0x1098e62576691355f4ba3c8,0x111011200011,[.raw 2 0x3575ff5 12 0x139012d012b022208013202]⟩,⟨2,0x17352107d484e4aea9d6b58,0x1001010200111,[.raw 2 0x1f77fd5 27 0x13102053a233905360f3505340f30282e1e245a230220081d3c17]⟩,⟨2,0x408e1c9514eb3e01dba09aa,0x110120001110,[.raw 2 0x35dff57 32 0x13a02193902f73601af34192e01af2c01af2b01270426321932120a1103db17]⟩,⟨2,0x51512f377cb3471aab99e9a,0x110101211000,[.raw 2 0x35ddd7f 27 0x53a233905360f3505340f30282e1e245a230220081d3c17013102]⟩,⟨2,0xca771eb78b99a9f8c0b62,0x111001020011,[.raw 2 0x357dff5 27 0x133020a380f36053519320a2e0a2d052c081f0219081802102817]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12122.length) := [(0xc5a1617d44a2c7ee17d8572,3,40),(0x87e4178f01c45cf8a812364,9,39),(0x2aeae2ea4ebdabf475ab5518,13,55),(0x43707dcf79bb338f52363e4,14,14),(0x1bfbdd459461b763ae849aaa,14,55),(0x104276de46c13fea5e457f30,15,56),(0xf7d9af781693d9a71e357a8,16,58),(0x1762b49e37dd73a3a62492a,17,39),(0x1a9bab6ae8a0e75fe1368732,18,46),(0x3991ca4cb6d0b1693acaf44,19,29),(0x1522e7a97cd322415cd6cda,19,44),(0x780d9e649a3821a6997d502,19,49),(0x166ac737659b29b9c5e1ef1e,19,50),(0x824a1cc1bbbfff9c7889702,20,53),(0x6fdfaa86996af8fed8319ac,22,56),(0x121032a4dd1a1c140ff10420,22,58),(0x10ad5839be945a0ee2f2fb28,23,53),(0x39bdff4a92c627d0be2b063c,24,34),(0x44d33b71ffbcfb368c83d3f4,24,35),(0x14ab3ec025386d32b32dfb6c,24,47),(0x5befc844fb9d4f8d505be34,25,29),(0x11e334d093198fe5e95a994c,25,49),(0x6eddbaa9c825b652631581e,25,53),(0x2120672bea0171db84c6a53e,25,54),(0x79a412d1632b2e0d986c494,26,29),(0x72b1e7de6181f609ca701b4,26,46),(0x147f8c72348418214f236990,26,55),(0xfbc58062ac13b96d542dc32,26,56),(0x24cce4f7bdc74ef8d72a6d4,27,29),(0x6dc9ed7d5f658659cfd1700,28,29),(0x8cd4b390883acd284a2c80a,28,50),(0x1595e1d3301b2f09bd4e0fa6,28,53),(0x8aa6719ac94b6c21811b550,29,29),(0x3fb84c9ef360cdada7d9a50,29,31),(0x7d042c75d8950c11390a36a,29,44),(0x7caafe5b8e2cc98bdf28408,29,57),(0x8eb5e59bc56c89e80f0205c,30,50),(0x86ef70f2a07d18b66f74b22,30,53),(0x121032a4dd1a1c140ff10420,30,58),(0x536185cff24296cf461be5e,32,50),(0x75a27f6d1d95ed6e76fba42,32,56),(0x61fff095728b20e2c65a654,32,58),(0x2d0f776e33756fa398095288,33,34),(0x1607166fce2b4018129cf8e,35,38),(0x67104189e7f6d67870ace6e,35,39),(0x90668d0c85e27b6526ec324,35,41),(0x69f10018c35234797ba608,38,47),(0x1bd40ec677fddc909d8a8e7,38,57),(0x52bc182ea75cbb7bc638345,39,44),(0x2e527eec110265e6f89f6d4,39,49),(0xb80c94b0098c7739b9e60e,39,50),(0x26aaca6ea403084a1ca2068,39,51),(0x5b6c2b3c86d2b94c2a716e3,39,52),(0x8e0ddff6061a961772bea,40,47),(0x284ce49a9f73046c7da89ce,40,51),(0x17417f3a8de2a848dc20d0f,40,52),(0x2cdc63ca3a74dffcdeb83c,40,54),(0x128d154f4bd91fc63b76601,40,57),(0x1145472a2fa664b22debb0,41,50),(0x47246d170097ab667cdbc57,41,51),(0x121734bc62b0563fb3b8102,41,52),(0x60b685d7a5ae6ecb410cb1d,42,58),(0xbb502e9b4d0ae6f56dd1da9,43,52),(0x8a6fbbd50c7aff5453d91ca,46,57),(0x33c5cc1e9b445c9a5f0b9f7c,48,53),(0xd297d6253beec22d6daf79c,52,53),(0x14e8b40c402e0c471ab188bd,53,53),(0x1c17c494fb521d27857fda1,53,56),(0x407028463ad6a2b3307b9e2,53,57)]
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
theorem conclusion : AffineWireTree.Solves t12122 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12122

namespace W113Vega13.C00.N12124
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12124.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x340afb242a8d9462a372,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1390132012b06012d02]⟩,⟨2,0x39f29e77c2de15d997a4,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702013902]⟩,⟨2,0x45939525f02c82f49402,0x1010010001211,[.raw 2 0x1df7f75 8 0x13702012c020904]⟩,⟨2,0x1f2d159c29618de1ca42,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x9a6ce8522559c0b12c96,0x1000100121100,[.raw 2 0x1fdf75f 32 0x1320201963b0191383235643401f52d0826021e01a01d161a1419520d04a617]⟩,⟨2,0x1562ef2ba2bb7ee9fcf4,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x14d80e930a61401ef110,0x1020010001111,[.raw 2 0x1ff7f55 37 0x1370203db3a04bf3905a33505a33301c82e642c0b2913271e2607b622462002ac1d0e8819]⟩,⟨2,0x324af2285162102c0294,0x20110101100,[.raw 2 0x3fd775f 27 0x135020304053a053805370f3305320a2e0a22021d0213060e1915]⟩,⟨2,0x5fd52f45d428d7c5c3c,0x1020110101100,[.raw 2 0x1fd775f 29 0x3db37039035039032032a102810271e201e171e141e0f07b615013302]⟩,⟨2,0x385e1246083bda5ba38,0x1000100211100,[.raw 2 0x1fdfd5f 36 0x1320203db3b019635192d02c52b0c2a0429132764240bdc2301a01f01fa1d3c19089a19]⟩,⟨2,0x1c92d63142844d8f0370,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x13a020135020b0203020108]⟩,⟨2,0x18852603d073e4d9a608,0x1101001211011,[.raw 2 0x177dd75 12 0x13a020b0203020108013502]⟩,⟨2,0x1bb4186f5d0461367076,0x1001001110002,[.raw 2 0x1f7d5ff 8 0x13a020130020b04]⟩,⟨2,0x100a94aee2d06f724a2c,0x1001010200111,[.raw 2 0x1f77fd5 31 0x131020a3b553905382d3532346e2e502401962350220620021e161d01a519]⟩,⟨2,0x543f047bc899abc918c,0x1121001010011,[.raw 2 0x177ddf5 27 0x53a053805370f3305320a2e0a22021d0213060e19150135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12124.length) := [(0x2983228488578268d250,9,39),(0x2c96d95b44bbc1040394,13,55),(0x2f6495d7c109bbddc322,16,49),(0x52465c1fe5b8ab9dff18,16,56),(0xc78cab5d80629bebcd56,17,50),(0x81dcf8f941137ed9034,19,49),(0xc8faa0248b11661c5580,20,50),(0x371b541f162d06b0ddb2,22,53),(0x4da977e8c02d13d9a9ec,22,55),(0x1ff6e574c173fa0a4092,22,56),(0x16523d8dafac23835b0,23,52),(0x1cb9fe6bcd0080db97f80,24,35),(0x37e6655a2b1afb3c1e5e,24,50),(0x4b83cfc2df19920d2c48,24,52),(0x1c4436b53f6dbe9e090a,24,57),(0x1736bad1590f5629be20,25,25),(0x9089ab7435a0c0eef450,25,29),(0xdcada9e95817b7b19078,26,36),(0xb108bdd74a65df843972,26,56),(0x2c8314679212b29403e,27,56),(0x1218259b20072a8aa2b4,28,29),(0x59924946c514e2335814,29,29),(0x17c1dc2facb3d363b640,29,32),(0x26cf000214205f65bd60,29,33),(0x40da9e54fc73649a7f8,29,36),(0x54d4f0a85aac7acde44,29,40),(0x762b74db419416c05c,29,41),(0x932513ec09bf73ec4966,29,48),(0xb16ca468aebeb31cab5a,29,53),(0x72884c76ae7320a30ae8,29,59),(0x545feffaf36be999862,30,56),(0xbe82c1c14cae40f2f62,31,56),(0x3626a7ad25dde424cae,32,48),(0x46cba54f45e8bfb528be,32,50),(0x2a9234e3d2a09933d448,32,53),(0x8f2e52d1a802c268be20,33,36),(0x88d8f31059941d275dc4,33,50),(0x74a4178ef9381e3a3586,33,56),(0xe46790f3310625b3923c,34,34),(0x3baf02f37d44411fb4f2,34,47),(0x5e519a27a6afc8ebe66,35,41),(0xcad7acc8796c2214092c,35,47),(0x7194bc4e2e7a5483c9ae,35,48),(0x16ac4b906b4d78a416b6a,35,54),(0x4b7135e342b2c25a982,38,50),(0xcb0795ff46d98323add,38,56),(0x17aff66865c98e1e3000,38,57),(0x175a9dd6531efa8cbd81,39,44),(0x29646f901b93c980a56,39,50),(0x258b02c8ebce7305ebec,39,51),(0x3c8fee92dc6cf365e07,39,52),(0xab755df8a6d62e6705c,39,53),(0x9b66553f2b3385d55d,39,56),(0x1342726095c5ab482d06,39,57),(0x25d1a09d86139d1dcb5,39,59),(0x970ffb0a4e6cdec2100,40,50),(0x18bfa51f243ec2da6ae4,40,52),(0x137bbfb58e714181eaa1,40,56),(0x7d402752c3d74d254fc,40,59),(0x766987a681c0fab60d,41,55),(0x1e1fb663fda0da93e9,41,56),(0x14707a71f042c82c60d4,41,59),(0x136e6db9894d200c786d,42,55),(0xd45679fc3ccb2f02348,42,56),(0x1be6ccf11b972c6431c,43,59),(0xaae8268dde037dd0487c,46,51),(0x6f7b1d94a79465b6b686,46,52),(0x2387d3de0275b522c772f,46,59),(0x4fd58904b16154340750,47,58),(0xf085fbc13238938b5ea7,47,59),(0x1b6c8708e30374b6310cd,48,53),(0xe342018547f490fce0cb,49,49),(0x606de1479916451f5658,50,50),(0x171b039f71949bb2d13f2,53,53),(0x3585bc70f357221176023,53,57),(0x1835e6751371f793c6d9,57,57),(0x993d14bf74daf2c39f05,58,58)]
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
theorem conclusion : AffineWireTree.Solves t12124 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12124

namespace W113Vega13.C00.N12125
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12125.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x108d51e12da0b4d5640,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x3f4d2b8cfdca3c70e30,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x17be044d4a5ffc60dc2,0x2110010001111,[.raw 2 0x35f7f55 12 0x137020b04013b0139013606]⟩,⟨2,0x764e783970060f93bc8,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13702013902]⟩,⟨2,0x28529e263602ccb99da,0x1000100121100,[.raw 2 0x1fdf75f 23 0x1320205390538053605350f33052d041f0218040d1413]⟩,⟨2,0x5614d127a6c3399afe6,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1390132012b06012d02]⟩,⟨2,0x1084151692ad012dc56,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13b0139013606012d020304]⟩,⟨2,0xb669811961f52f2dac,0x101102111000,[.raw 2 0x375f57f 35 0x1390203a93b01963a03903701af361934192e04bf2d0127042632190a18321706d219]⟩,⟨2,0x1109359e9b6ed042802,0x2101101110000,[.raw 2 0x375d5ff 12 0x13b01390136020b08013702]⟩,⟨2,0x1d8e6cbe60428429f5c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1f17aa1ee20333712e,0x101101211000,[.raw 2 0x375dd7f 27 0x139020a3b0a3a32370a350a310a2d0f2c01291423322202153c17]⟩,⟨2,0x8b18dc467245a03e88,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x22125e73afc8ada7dbc,0x20110101100,[.raw 2 0x3fd775f 31 0x135020304053b053a0a380a37053632330a32052f192e142206130e0e4119]⟩,⟨2,0x1d5b0eeca7f5b157ce0,0x1020110101100,[.raw 2 0x1fd775f 26 0xf3b55376435643204280427061f06170c160c0f01e615013302]⟩,⟨2,0x151d546ca116a8fdace,0x111011020011,[.raw 2 0x3575ff5 23 0x5390538053605350f33052d041f0218040d1413013202]⟩,⟨2,0x32f127904837faf6b20,0x1001010200111,[.raw 2 0x1f77fd5 21 0x131020239013501340133022e0224022302220311]⟩,⟨2,0x6ad470521a6fdfb008,0x2001010110001,[.raw 2 0x3f775fd 10 0x13602013b020b020306]⟩,⟨2,0x701c951319427add920,0x1001010210001,[.raw 2 0x1f77dfd 14 0x13602013b0139012d022202030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12125.length) := [(0x48ca1b4873ece2e0948,1,24),(0xf0431b091e13969ea4,3,38),(0xdd144263059d1961a6,3,40),(0x109d9052d66a6c974148,13,55),(0x522faecb1de1ba5cf48,14,55),(0xed6c2b04e7bfdbc8994,15,34),(0x23c8f8eafd5f5f61134,15,55),(0x1d6de9a6b60a316fee8,16,48),(0x5fc8277a9180a75e546,16,50),(0xcb91c3fbc9b717b210,16,56),(0x76c9ade0ba77da1a2f8,17,56),(0x8fdb2043c185840d33c,18,54),(0x28c7b97748116e455a4,19,54),(0x73c47cb14aa8f00f970,19,56),(0xa12d7891bfc85a821c,20,56),(0x148ea0bc7b4cd401bad4,22,56),(0xc775357d6894ddc95c,24,34),(0x31ef7583774312122e60,24,35),(0x18a854feda1ae7da340a,24,57),(0xbd8a9ede40d669cd064,24,59),(0x66f7e4f2a1c284e4c9a,25,54),(0x707d13d57a282bafac,26,29),(0xcf74e672c508358aca0,26,36),(0x4d08f897a0b83a7534a,26,56),(0x83208364264aee5c98c,26,59),(0x5cf7e3b11582ea3bf1c,28,56),(0x4ba363b69735f9d00a0,29,29),(0x1154b0c12846ceaa32e0,29,34),(0xec5818ac6c789ade484,29,35),(0x1088b4ee3232df9c3efe,29,44),(0x5352cec7a0818f71456,29,51),(0xeef4bcab8e4096a7128,29,52),(0x4802a27557651dddd56,29,54),(0x321bb98881cdd17034,29,57),(0x1b0ee4a1dcfcb110c44,32,50),(0x7fe11d5562532fd6ee4,33,50),(0xa3b933bce2f26812472,33,56),(0x2c2aa1426194704d1e,34,38),(0xdd1389cfe9f2172990,34,40),(0xca459c6e6a20e9bdf0,35,38),(0x14dabc6fc8202cb65fc,35,39),(0x3bcf28be8265a55046,35,40),(0x93c01031bc4e85a9828,35,46),(0x404e6edb7e9ae221622,35,53),(0x8c7ab9b32a59057dda0,36,48),(0x8f6beb940539d3ff6e,38,57),(0xef907cad41edde9ea,39,39),(0x269dac1c0f89bbbb8b0,39,44),(0xbf5affe0d9abf4fe95,39,50),(0x1d049eeddc47343ef0c,39,51),(0x1640a75c519b033a7f8,39,52),(0x5f802682fafba577bd,39,53),(0x443c1bd9a584cb4057,39,56),(0x1435d14274ba924e82,40,57),(0xeba5346d823860549c,41,48),(0x741a236ec547aba295,42,56),(0x80287a0bd3787613ce0,44,59),(0x3e2d95a546425de3d3c,45,59),(0xf8d2dcd4584958dc673,46,50),(0x13b189118133a2f0ae86,46,51),(0xd40963093f3771ea10f,46,52),(0x4adfa551ba45bd2046dd,46,57),(0x133377da5bfb372ec13e,47,52),(0x20db1a2a2dfa75b58889,47,54),(0x16512797647e2aa74797,48,48),(0x1138625650cad2d87ad5,48,53),(0x854babecc447bfb13fc,49,49),(0x2bd5250e10421704f478,50,50),(0xb00b5ccc999836fcbcd,51,53),(0x57eb6716ed2318da40a,51,59),(0x12331b0781400601e526,52,53),(0x84959b0abb4a17f30d9,52,54),(0xfde4d6a32bc860a4509,53,53),(0x32c4910c40964773b4e3,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t12125 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12125

namespace W113Vega13.C00.N12127
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12127.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x33048550c36d9bbe520,0x110101001112,[.raw 2 0x35ddf57 10 0x1380203020106013602]⟩,⟨2,0x1e22abeb0e1f46a079a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x5621d3a34d040e5b2e4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x153981f5a1678eb6b0e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x3ceac3c4823aee76eaa,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,0x3ee1c4425d844555c86,0x1020110101100,[.raw 2 0x1fd775f 29 0x3903703903503db3213280d2703261e1f1e151e141e1007b615013302]⟩,⟨2,0x2c2bf01d6cfd92518b6,0x110210001110,[.raw 2 0x35f7f57 23 0x13902053805350532052f052b021d0419021202110f13]⟩,⟨2,0x763ed3c4e72835b4592,0x1010010001211,[.raw 2 0x1df7f75 8 0x13702012c020904]⟩,⟨2,0x21d3270ee7a3b290388,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360203040138020104]⟩,⟨2,0x4136cc0432fd148cd7c,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x136020139020604]⟩,⟨2,0x8d987196f81c06fe90,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x147aa191f2d64a3fb8e,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x271803ceb757bc3fc2,0x1001010121001,[.raw 2 0x1f7777d 16 0x136020304013901330132012c012b0a]⟩,⟨2,0x1ae21a2b4fcbb6c919c,0x110101000112,[.raw 2 0x35ddfd7 10 0x1380201040136020304]⟩,⟨2,0x58aef939ab45dba7b4,0x121001010011,[.raw 2 0x377ddf5 29 0x1330203903703903503db3213280d2703261e1f1e151e141e1007b615]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12127.length) := [(0x12e3b54a5f58f22c2cac,3,22),(0x1e72427299cb17ab86c,3,32),(0x4ed8590d1d0152a820c,3,38),(0x17ef36f5fde9655ec90,3,39),(0x4a612a8b634675a85ce,3,40),(0x12f8d9516d57bc4ac02e,3,46),(0x1f6273dcec660bf87ab6,3,53),(0x421916e258c7de9fd82,9,39),(0x52c3ebb4c986d8d8b96,14,49),(0x457a77e05219d3716f4,15,50),(0x3629a066cd0c8c97b90,16,57),(0x12ff26656ff30180a0a,17,43),(0x7d093610974b9a1fc12,17,50),(0xd0ab36d23ea856dc9c,17,55),(0x84a03819e6be7386788,18,43),(0x50fc08d820d34bde338,18,50),(0x817cbd11178d4b37f0c,18,55),(0x489ba27dd7efb101fae,18,56),(0xa5633df83acb480f54,19,49),(0x94ea4ab5583ba71a184,19,51),(0x385a7e65c2eb0d04f60,19,56),(0xa5d4d0ff5ce1a7aedf4,19,57),(0x2bc4b6acd392bbda208,20,35),(0x140d898ae5e9c5640f1c,22,57),(0xc6fdc32e2affc2686c0,23,35),(0xc0ad66cf5bbb3f73d90,24,29),(0x1503ca0d4c0a606aa684,24,34),(0x1733e0d3f2fac9fdc300,24,35),(0x36b840c533062bbb80,24,39),(0x2ffc7921bccd3dd5f6e,24,47),(0x53728a2e7b70148df4e,24,50),(0xefa9ae4aa700b2c6c,25,39),(0x7882bb16f84a0858a94,25,54),(0x345913a9e029ce38830,26,29),(0xdbb706bb602d3a395e0,26,35),(0x39afa5ee76b66a9c22e,26,46),(0x85a2b4918778cec5228,26,50),(0x4a680dd22a6bde576c8,26,55),(0x2f7c88ff03e8aa92a8,27,29),(0x7168a04a666505c530,27,39),(0x886432c4cc4aed6a3f4,29,29),(0xc32f977abf8847bb88,29,32),(0xa905c914765127320ac,29,44),(0x34dbf96f3b29f211c30,29,48),(0x8007a211116b9520c2c,29,52),(0x63afb7df0e4c324e4ee,29,53),(0xbe7aafa000cbd28760e,29,56),(0x23ad79b642a0f8b5298,30,35),(0xcb13d7a6a9d3b33a82,30,53),(0x1833db06dd0cc1781bc,31,51),(0x7464af3fb8c4b1291a2,31,56),(0x193763adca024554f1a,32,47),(0x9a96bbb7c6cf88ac206,32,57),(0x148a766819cf481db38,33,35),(0x3adddc7fb92de2b9bfc,33,55),(0x2837386f61524179774,33,57),(0x353c1883d6e54e435072,34,44),(0x10ed02202013ebef69d0,34,52),(0x86d7affa5e6157babe,35,38),(0x56e0e6509173a97801c,35,41),(0x2ea3077ef6ea0a3e9,39,39),(0x434cf5646e3025f2b3b,39,44),(0x11793779559c4d0b223,39,49),(0x1093042d0e122bffd64,39,52),(0x3edd065f32eb1f1284,39,53),(0x4dab8d60caf1b32e47,39,57),(0x45a6d8dad985ba529,42,57),(0x2d5e576f25784b328882,44,50),(0x19563de804c2c5a075f4,45,55),(0x2fead7e6b4b11114b90,46,52),(0x1643ea047ce6b67d765e,47,53),(0x25640c003b2e9d95b86f,49,55),(0x58b97faaf974bff0824,50,50),(0x161ee29a66d5e89d991,51,55),(0x1dc1f2c562683465fb80,52,53),(0x10341d923c6e3e7d0591,53,53),(0x2646fc96edee75efe82,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t12127 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12127

namespace W113Vega13.C00.N12129
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12129.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x70e3071,0x110101001112,[.raw 2 0x35ddf57 10 0x1380203020106013602]⟩,⟨2,0x6dd358a,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360203040138020104]⟩,⟨2,0x3268abb,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x89bbc82,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x249323b,0x1001010110002,[.raw 2 0x1f775ff 10 0x1360201380203020106]⟩,⟨2,0x2e35785,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x1322dfd,0x110101000112,[.raw 2 0x35ddfd7 10 0x1380201040136020304]⟩,⟨2,0x1ca50cc,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,0x8085cd6,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1350203040139020b020106]⟩,⟨2,0x24bae39,0x1020110101100,[.raw 2 0x1fd775f 31 0x3db37039035039032032a10280d2703261e201e171e141e1007b617013302]⟩,⟨2,0xaf2e7ef,0x1010010001211,[.raw 2 0x1df7f75 8 0x13702012c020904]⟩,⟨2,0x5a498,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x139020135020b0203020108]⟩,⟨2,0x229273,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x1390201040135020b020306]⟩,⟨2,0x2081f09,0x1101001210011,[.raw 2 0x177ddf5 12 0x139020b0201060135020304]⟩,⟨2,0x7b9e1d,0x10110201110,[.raw 2 0x3dd7f57 12 0x13502030201060139020b04]⟩,⟨2,0x1d12d11,0x1121001010011,[.raw 2 0x177ddf5 12 0x1330131012e060135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12129.length) := [(0x72e47,0,0),(0xe5c4c,0,1),(0xe5863,0,2),(0xe5fbf,0,3),(0xe6236,0,4),(0xe634a,0,5),(0xe5e53,0,6),(0xe5c96,0,7),(0xe5a1c,0,8),(0xe5e03,0,9),(0xe5c95,0,10),(0xe5ee6,0,11),(0xe5a8d,0,12),(0x72a80,1,1),(0xe5c77,1,2),(0xe5f43,1,3),(0xe5d96,1,4),(0xe6016,1,5),(0xe5b6c,1,6),(0xe5e0c,1,7),(0xe5f9d,1,8),(0x49d2aa0b,1,9),(0xe65d7,1,10),(0xe5e60,1,11),(0xe5385,1,12),(0x63647789,1,34),(0xb445edb,1,35),(0x27a97358,1,49),(0xae0e3b58,1,51),(0x8facc6d5,1,56),(0x213153e9,1,57),(0x72f86,2,2),(0xe5dd8,2,3),(0xe56c6,2,4),(0xe61c0,2,5),(0xe5a8d,2,6),(0xe6481,2,7),(0xe5cf0,2,8),(0xe5fc3,2,9),(0xe5fc0,2,10),(0xe584f,2,11),(0xe5d4a,2,12),(0x72d55,3,3),(0xe5e78,3,4),(0xe590c,3,5),(0xe607d,3,6),(0xe5b5f,3,7),(0xe5ec8,3,8),(0xe5f6f,3,9),(0xe5aaa,3,10),(0x94e6a7b5,3,11),(0xe6008,3,12),(0x79d58246,3,46),(0x76ef68db,3,53),(0x73342,4,4),(0xe5d54,4,5),(0xe6174,4,6),(0xe584f,4,7),(0xe5c28,4,8),(0xe5ec7,4,9),(0xe5833,4,10),(0xe5f7e,4,11),(0xe5d78,4,12),(0x72ae8,5,5),(0xe5c76,5,6),(0xe5963,5,7),(0xe5e21,5,8),(0xe58ee,5,9),(0xe5f27,5,10),(0xe6105,5,11),(0xe60b0,5,12),(0x72f5b,6,6),(0xe5b52,6,7),(0xe6108,6,8),(0xe5df1,6,9),(0xe5c36,6,10),(0xe5d67,6,11),(0xe5a1f,6,12),(0x72e69,7,7),(0xe5f39,7,8),(0xe5890,7,9),(0xe62cd,7,10),(0xe60dc,7,11),(0xe5d8d,7,12),(0xaee793e0,7,34),(0x72f5a,8,8),(0xe63f6,8,9),(0xe575f,8,10),(0xe5a4f,8,11),(0xe6116,8,12),(0x72a92,9,9),(0xe64b0,9,10),(0xe639d,9,11),(0xe54fd,9,12),(0x72af5,10,10),(0xe5917,10,11),(0xe69e4,10,12),(0x72b02,11,11),(0xe5f4f,11,12),(0x907429c,11,29),(0x6044e111,11,35),(0xb641a69c,11,50),(0xeba3dd4,11,55),(0xbb32f2f,11,57),(0x727b3,12,12),(0x1753955a,13,58),(0x1c83946,14,58),(0xad0090c,16,35),(0x1124e84f,20,58),(0x155ff21b,24,29),(0x5c675b5,24,34),(0x58b31018,24,35),(0x1a19c0e,24,39),(0x50c20a2e,24,50),(0x8863083,24,55),(0x1039c021,24,56),(0x26f2fff6,24,58),(0x586e3d,26,39),(0x9d5c93,29,29),(0x1f113c48,29,44),(0x2985bd0,29,51),(0x2b641aee,34,45),(0x32cb1cd,34,48),(0x23c06531,34,52),(0x14bb6abd,34,53),(0x2e333275,34,58),(0x296199d9,35,36),(0x2013c15a,35,46),(0x1ebecfce,35,54),(0x82de804a,36,51),(0xff8e5e,36,55),(0x62e6e3b,39,44),(0x44aeca,39,45),(0x3391a76,39,48),(0x536b2,39,53),(0x9906d3,39,58),(0x2677f58b,44,55),(0x160232c2,46,49),(0x188c5137,46,52),(0x1fdd77e5,46,58),(0x630620e,47,51),(0x2ad88aa,47,55),(0x27b07db8,48,50),(0x2b0c4674,48,55),(0x239a9722,48,56),(0x298cb701,49,55),(0x1fba3114,50,50),(0x2444b37b,51,58),(0x10a1fa73,53,58),(0xc9f66c,54,55),(0x23b4d3b8,55,58),(0x21499d59,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xff80b,![27,-27,8,0,7,-35,3,-21,22,-40,20,24,-16]),(0x4398f69,![2,-1,-3,0,1,4,0,3,-4,-1,-3,0,1]),(35802,![13,26,13,-25,-8,-25,22,-6,-9,20,-27,-12,40]),(0x9d3322e,![2,1,-1,-1,1,1,1,1,-2,1,-4,0,2]),(0x1b25fa7,![2,1,0,-4,0,-2,0,-1,0,0,1,0,0]),(0xdb3a0,![19,8,2,-40,3,-20,-3,-6,0,-2,11,-5,-3]),(24110,![13,-10,-17,17,40,-29,32,-39,37,4,-20,13,-20]),(0x150b03,![6,-28,-18,1,8,7,-9,9,11,-2,25,-32,-40]),(0x4e935,![36,6,-40,-12,40,23,-9,-3,-40,5,-21,-6,13]),(0x83f90,![4,-25,-11,40,33,-10,25,-37,12,-25,-4,34,-11]),(0x43959,![24,29,12,-1,8,-40,-5,-20,18,5,-16,4,22]),(0x95b94,![20,18,-28,-12,5,25,-13,29,-39,31,-36,-33,40])]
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
theorem conclusion : AffineWireTree.Solves t12129 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12129

namespace W113Vega13.C00.N12131
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12131.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,29902,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13a02012d0209020306]⟩,⟨2,0x1d045,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,77820,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,16155,0x110101000112,[.raw 2 0x35ddfd7 10 0x1380201040136020304]⟩,⟨2,31970,0x110101001112,[.raw 2 0x35ddf57 10 0x1380203020106013602]⟩,⟨2,78628,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013b02]⟩,⟨2,72626,0x1001010110002,[.raw 2 0x1f775ff 10 0x1360201380203020106]⟩,⟨2,40685,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360203040138020104]⟩,⟨2,46531,0x1001010121100,[.raw 2 0x1f7775f 8 0x13b020133022404]⟩,⟨2,12679,0x1020110101100,[.raw 2 0x1fd775f 29 0x3db37039035039032032a102810271e201e171e141e0f07b615013302]⟩,⟨2,97339,0x20110101100,[.raw 2 0x3fd775f 10 0x1350203040133020c04]⟩,⟨2,1475,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x18dbe,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1350203040139020b020106]⟩,⟨2,50424,0x110101000211,[.raw 2 0x35ddff5 8 0x138020104013b02]⟩,⟨2,5719,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,31080,0x110110201110,[.raw 2 0x35d7f57 12 0x135020b0203020108013902]⟩,⟨2,19671,0x1101001210011,[.raw 2 0x177ddf5 12 0x139020b0201060135020304]⟩,⟨2,11481,0x1121001010011,[.raw 2 0x177ddf5 10 0x133020c040135020304]⟩,⟨2,4834,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x24b21,0x1010010001211,[.raw 2 0x1df7f75 8 0x13702012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12131.length) := [(4779,0,0),(9268,0,1),(8883,0,2),(8979,0,3),(8254,0,4),(8179,0,5),(8612,0,6),(9275,0,7),(8888,0,8),(8337,0,9),(9981,0,10),(8598,0,11),(8190,0,12),(4432,1,1),(8479,1,2),(8859,1,3),(8358,1,4),(8689,1,5),(9006,1,6),(9337,1,7),(8874,1,8),(8837,1,9),(9683,1,10),(8260,1,11),(8148,1,12),(0x13f51c,1,34),(0x138ce0,1,35),(0xa0f08,1,56),(4084,2,2),(8840,2,3),(8455,2,4),(9435,2,5),(9253,2,6),(9424,2,7),(8814,2,8),(9074,2,9),(9072,2,10),(8327,2,11),(8385,2,12),(4403,3,3),(8955,3,4),(8829,3,5),(8815,3,6),(8840,3,7),(8806,3,8),(8861,3,9),(8813,3,10),(8796,3,11),(8829,3,12),(0x10a0e3,3,15),(0x5944b,3,24),(0x25710,3,29),(0x51e42,3,30),(25922,3,38),(25290,3,41),(0x18f0c0,3,46),(0x15fc94,3,53),(4697,4,4),(9657,4,5),(9504,4,6),(8521,4,7),(8936,4,8),(9343,4,9),(7849,4,10),(8876,4,11),(9276,4,12),(4507,5,5),(8371,5,6),(8081,5,7),(9243,5,8),(8977,5,9),(8090,5,10),(9669,5,11),(9574,5,12),(4541,6,6),(8090,6,7),(8978,6,8),(9097,6,9),(8469,6,10),(8962,6,11),(9220,6,12),(4471,7,7),(9047,7,8),(8320,7,9),(9712,7,10),(9117,7,11),(8617,7,12),(0x1c6021,7,34),(0x2bc443,7,35),(0x8ffa0,7,56),(4243,8,8),(8950,8,9),(8251,8,10),(9032,8,11),(9307,8,12),(4604,9,9),(8230,9,10),(9091,9,11),(9395,9,12),(0x195db,9,39),(0x21e96,9,46),(5007,10,10),(8643,10,11),(8497,10,12),(0x50c8f,11,11),(8674,11,12),(0xe21d2,11,35),(12766,11,39),(0x29c8d,11,49),(0x4f5a2,11,51),(0xf0d29,11,55),(0x55a52,11,56),(0xcae5d,11,57),(4343,12,12),(70094,24,34),(0x42054,24,35),(82736,24,50),(3139,27,39),(0x1b30a,29,29),(0x4a105,29,35),(31193,29,51),(0x58718,31,35),(18382,31,39),(0x2a2a1,31,51),(13923,31,56),(0x7b0bb,34,44),(69761,34,53),(0x3292b,34,59),(0xb604b,35,36),(0xb12f3,35,48),(0x15073a,35,54),(0x262516,36,51),(52833,39,44),(26196,39,45),(15609,39,48),(25286,39,51),(13938,39,53),(26443,39,59),(0x6a6e2,44,46),(0x84a31,44,50),(0x8293f,44,58),(0x37e9d,46,48),(67662,46,49),(7866,46,53),(53167,46,56),(0x6f993,47,52),(0x5daf4,47,59),(0x5ae45,48,55),(0xf3510,48,56),(0x38edf,48,58),(94089,49,55),(62263,50,53),(0x58f1d,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(22879,![3,-1,1,0,-2,-1,2,2,-2,1,-4,1,4]),(530,![1,22,40,0,18,-35,-25,-28,3,-13,-5,26,23]),(30908,![0,4,-1,0,0,1,1,-1,-1,2,-1,1,0]),(724,![35,30,4,0,-29,-36,4,20,-19,-14,40,-21,-17]),(57689,![2,3,0,0,-1,0,1,2,-4,0,-2,0,3]),(1450,![22,25,3,0,-14,0,12,18,-40,-5,-17,1,26]),(248,![21,5,3,0,-32,1,-40,32,3,-28,39,13,-20]),(736,![39,-8,-16,0,14,-40,25,-10,-2,-6,10,13,-18])]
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
theorem conclusion : AffineWireTree.Solves t12131 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12131

namespace W113Vega13.C00.N12132
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12132.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x33e68305229a454b7d52252,0x1000200110100,[.raw 2 0x1fff5df 12 0x13a02013b02090207020308]⟩,⟨2,0x359fde31f353b99cd122b7e,0x1000200111100,[.raw 2 0x1fff55f 10 0x13202013b0209020706]⟩,⟨2,0x13b4291892dbad5a11b5b54,0x1000100120100,[.raw 2 0x1fdf7df 10 0x13a0201330207020306]⟩,⟨2,0x10cf9402f2acf5afe6275a0e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x3bdc084a0f2a34c64ef570c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xc4c8344fa370d739c206786,0x110201000011,[.raw 2 0x35fdff5 22 0x13b02012a01290128012701261421141a461801af11]⟩,⟨2,0x23a13103f1a69234fb6f1cc,0x110211000011,[.raw 2 0x35f5ff5 10 0x13b0207040132020904]⟩,⟨2,0x17e63c184111456c8e98046,0x111211000011,[.raw 2 0x3575ff5 10 0x13b0209020706013202]⟩,⟨2,0x34817dd47ebf1a9b5894bc0,0x110101001012,[.raw 2 0x35ddf77 27 0x13b020304053a0f38233605350533052c04200c1a0618080e3215]⟩,⟨2,0x34b6cb4b6c6972b1b6eabe8,0x2100100110100,[.raw 2 0x37df5df 10 0x13a020b04012b020304]⟩,⟨2,0x1328a2d49c076d3bcb1872,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x472c7e0eccf0143bca515cc,0x120101000011,[.raw 2 0x37ddff5 25 0x13b02323719354b33192e0226642306202e181016060d7315]⟩,⟨2,0x2af3ffba46117fd65996b74,0x1100100110200,[.raw 2 0x17df5ff 10 0x13a020b040134020904]⟩,⟨2,0xe50d5d6784504bba91f572,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x337d3e1dce11aec4a7208f8,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x443236895470846cc62d6a6,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x5e527187e91ae812967b220,0x1001010211001,[.raw 2 0x1f77d7d 31 0x136020304143b0f3a05350f330a31052c01270a2302210420041e021a2319]⟩,⟨2,0xb458ca7c2917e3091e9cc1c,0x1001010110002,[.raw 2 0x1f775ff 10 0x1360201380203020106]⟩,⟨2,0x9f3656d42a5f15c2997c3c,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360203040138020104]⟩,⟨2,0x99f8bf66af06afa894439f8,0x20110101100,[.raw 2 0x3fd775f 10 0x1350203040133020c04]⟩,⟨2,0x353f0dd6c1b0f5cb9b0afa0,0x1000110120100,[.raw 2 0x1fd77df 10 0x13a0207040133020304]⟩,⟨2,0x6727b2a17a50cbf8b0553fc,0x10110200100,[.raw 2 0x3dd7fdf 12 0x135020139020b0203020108]⟩,⟨2,0x92e2962f0c31000fd61e38,0x110110200100,[.raw 2 0x35d7fdf 12 0x135020b0401390203020106]⟩,⟨2,0x96a296c8cabfbd735a5060,0x10101001112,[.raw 2 0x3dddf57 14 0x13b013401320209080136020b04]⟩,⟨2,0x30003f8af6b41cc7abdac2,0x1021001010011,[.raw 2 0x1f7ddf5 14 0x1330132012b060135020b020306]⟩,⟨2,0x37e1907906aa1a8e59e3c3a,0x110101200110,[.raw 2 0x35ddfd7 31 0x143b0f3a05350f330a31052c01270a2302210420041e021a23190136020304]⟩,⟨2,0x9a8f96d97c8b58b14c12ea,0x1101010110002,[.raw 2 0x17775ff 14 0x136020b04013b01340132020908]⟩,⟨2,0x86290ccd941ea3c6552e77e,0x1010010001211,[.raw 2 0x1df7f75 8 0x13702012c020904]⟩,⟨2,0x39575b7dd23ec52ca828bb2,0x121001010011,[.raw 2 0x377ddf5 29 0x1330203db37039035039032032a102810271e201e171e141e0f07b615]⟩,⟨2,0x36e66dc39c3d96e9a162dbe,0x1010010001112,[.raw 2 0x1df7f57 14 0x13702013b0136012c020902030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12132.length) := [(0xebae6df3620410a4602dc04,3,38),(0xecec34d770329efe29c45a,3,42),(0x15a5a43aa4ded5fc6205b700,11,15),(0x24ed7e868469c4b11146dd4,11,38),(0x7d53605f1234f62b33f6dac,13,35),(0x5557cda573f0142a5d449ba,13,51),(0x8bff0869b1a253b95acb42c,14,14),(0x841b7fb8445375f085a9d98,14,45),(0xce3e9b13ddfa15225717de,14,55),(0x58a592b9e6ffca20d453584,15,46),(0x2352d6f3befd5346bc599cc,15,50),(0x269c5140b1b78e629495f5c2,17,58),(0x2019f50250dc538f2a9e168,19,58),(0x21fba969192b612086506f1e,22,45),(0x16df034e1f6ac6f5373ed004,22,52),(0x14648bea1b528e70a91fd22c,24,28),(0x41ce9a605e0820297929b38,24,39),(0x53594498b9606db90d080c,24,40),(0x259868a8f08b71a5a6b8488c,24,53),(0x1dae9a945a8b410be4260afe,24,57),(0x51e60ff3b9b73b4e4c33298,24,58),(0x23ceabc83799b2f9a20da94,25,47),(0x22b9901e1d51be51b391fe4e,25,51),(0x6e11e3082a812cc00c6b606,25,54),(0x3ae06e1b979b9e645dc4cb0,25,56),(0x8e4858751baa2fbd24c915a,25,57),(0x25a298483778241315bc792,25,59),(0x17731c2acbac8a0fd2e58c0,26,35),(0x2bddd0d9c41a14fc6a07b4,26,39),(0x7bd9aac43c0aa3f19cf935c,26,56),(0x1053993d3a601b7337298962,27,59),(0x17b2f235d32564084dae890,28,52),(0x143f160ee767d3a7336f2d70,29,29),(0xb091624af4a2327550b0bc0,29,32),(0xc1dc6c56952bc90d3f07764,29,53),(0x1414ac827622173c1138f94c,30,34),(0x1c735562769f8dab2ffb138,30,53),(0xa00981a45124a131b28f690,30,59),(0x3eed019ef94dd465b49490ec,31,35),(0x1260e45352938c3f84d8c526,31,51),(0x933863e272e8767e67a90c8,31,56),(0x12bd17d532a4801afa8569ba,31,59),(0x68e56a3b448092e10bb5d00,32,46),(0x7c50083fa5013eda92a7592,33,46),(0x26a5496cac86f67c9cef8246,33,59),(0x89a54ca4d431d1a4a664d0,35,38),(0x1dcde6b89ade44f5bc4934,35,39),(0x10fec9a0112e73bf817c83e2,35,41),(0x411f92c9ff822ab794ba4a4,38,59),(0x2e08ef811227034f1fb37a,39,39),(0x6b8bfc3f89629b85555204f,39,44),(0x1ac2c98194a90e6acbd44ea,39,49),(0x819d01fd0e25f47ef57293d,39,51),(0x5e931eb673e4110d2f16bfe,39,52),(0x1da1719c20eb48dba2bb649,40,51),(0x296fc0befe21c97994a3d35,40,52),(0xd258ba32d2e6881b98c97d,40,53),(0x32c0ac6cb858c24d6a7043,40,54),(0xad9078914d19d505c4bdda,41,59),(0x5b97b928bdb21ed1b885d7,42,55),(0x2f62a1566ad92aa96b287e6,44,46),(0x4187c6112754ec6581f7a829,53,53)]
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
theorem conclusion : AffineWireTree.Solves t12132 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12132

namespace W113Vega13.C00.N12138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x56c5dd9,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x6d1f624,0x1000100111200,[.raw 2 0x1fdf57f 26 0x132023c3c283a2339143428331931502d01272e1b061501d715]⟩,⟨2,0x56e091,0x1000200111100,[.raw 2 0x1fff55f 12 0x1320201370130012b020b08]⟩,⟨2,0x110de04a,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,0x2439e4e,0x120101011001,[.raw 2 0x37ddd7d 16 0x13c0224040139013501330132012b0a]⟩,⟨2,0x55b3fb6,0x1001010120110,[.raw 2 0x1f777d7 10 0x13a020104013c022404]⟩,⟨2,0x6269146,0x110101020011,[.raw 2 0x35ddff5 10 0x133022404013a020304]⟩,⟨2,0x8df670,0x110210001111,[.raw 2 0x35f7f55 12 0x130020b0401370132012b06]⟩,⟨2,0x54287a,0x1001100110200,[.raw 2 0x1f5f5ff 19 0x13b0137013206013c01390134012d0224020b]⟩,⟨2,0x487395b,0x1001102110000,[.raw 2 0x1f5f5ff 19 0x1370132012b06013c01390134012d0224020b]⟩,⟨2,0x48f64a,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1380137013206012d02]⟩,⟨2,0x2d1326b,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1370132012b020308012d02]⟩,⟨2,0x22676a8,0x1010010201111,[.raw 2 0x1df7f55 10 0x1380224022306013702]⟩,⟨2,0xc150a2,0x1010210001111,[.raw 2 0x1df7f55 8 0x138022404013702]⟩,⟨2,0x12a0c37,0x111011000211,[.raw 2 0x3575ff5 26 0x3c3c283a2339143428331931502d01272e1b061501d715013202]⟩,⟨2,0x353f9c1,0x110012001111,[.raw 2 0x35f7f55 19 0x13c01390134012d0224020b01370132012b06]⟩,⟨2,0x48f7a1,0x1121001010011,[.raw 2 0x177ddf5 12 0x1330131012e060135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12138.length) := [(0xe6326,0,0),(0x1cc8f3,0,1),(0x1ccb87,0,2),(0x1cc8e4,0,3),(0x1cc8bc,0,4),(0x1cc77b,0,5),(0x1ccbd4,0,6),(0x1cc68e,0,7),(0x1cc92f,0,8),(0x1cc79b,0,9),(0x1cc919,0,10),(0x1ccc86,0,11),(0x1cc907,0,12),(0xe61e5,1,1),(0x1cca56,1,2),(0x1cc8ff,1,3),(0x1cca74,1,4),(0x1cc995,1,5),(0x1cca79,1,6),(0x1cc771,1,7),(0x1cc2e2,1,8),(0x1cc949,1,9),(0x1cca86,1,10),(0x1cca9d,1,11),(0x1cc9cd,1,12),(0xc50da67,1,31),(0xe6339,2,2),(0x1cc914,2,3),(0x1cc8a5,2,4),(0x1cca91,2,5),(0x1cc47f,2,6),(0x1ccbe1,2,7),(0x1ccb33,2,8),(0x1cc94c,2,9),(0x1cc8b4,2,10),(0x1cc62b,2,11),(0x1cc79e,2,12),(0xe6489,3,3),(0x1cc8ea,3,4),(0x1cc8de,3,5),(0x1cc8e5,3,6),(0x1cc8eb,3,7),(0x1cc90e,3,8),(0x1cc8e5,3,9),(0x1cc91b,3,10),(0x1bb811464,3,11),(0x1cc8d6,3,12),(0x2997243d,3,29),(0x6c99ff5d,3,34),(0xbf555107,3,46),(0x1da446d5,3,47),(0x66652398,3,50),(0x968e16e1,3,54),(0x9ea1df45,3,55),(0x3185faaa,3,59),(0x78e43b65,3,60),(0xe6442,4,4),(0x1cc90f,4,5),(0x1cc880,4,6),(0x1cc95a,4,7),(0x1ccab7,4,8),(0x1cc8e3,4,9),(0x1cc88b,4,10),(0x1cc862,4,11),(0x1cc8df,4,12),(0xe63af,5,5),(0x1ccb99,5,6),(0x1cc760,5,7),(0x1cc9a5,5,8),(0x1cc836,5,9),(0x1cc86e,5,10),(0x1ccb39,5,11),(0x1cc900,5,12),(0xe6332,6,6),(0x1cccb0,6,7),(0x1cc9a9,6,8),(0x1ccc2d,6,9),(0x1cc795,6,10),(0x1cc11a,6,11),(0x1cca07,6,12),(0xe632a,7,7),(0x1cc7b8,7,8),(0x1cc7b1,7,9),(0x1cc919,7,10),(0x1ccd48,7,11),(0x1cc8cd,7,12),(0xe6184,8,8),(0x1cc7ec,8,9),(0x1ccac2,8,10),(0x1ccd0b,8,11),(0x1cc844,8,12),(0xe651f,9,9),(0x1cc87e,9,10),(0x1cc7b7,9,11),(0x1ccb0e,9,12),(0xe64a6,10,10),(0x1cc927,10,11),(0x1cc8f6,10,12),(0xe63ef,11,11),(0x1cc59d,11,12),(0xe657c,12,12),(0x1076d172,14,57),(0x35f4324,18,51),(0x388c812,18,53),(0x19a7266,18,60),(0x43fd093,20,57),(0x12d4edbf,23,50),(0x33edde9f,24,35),(0x1e74234,24,52),(0x884844f,24,57),(0x6b1b92,25,50),(0x1e6db5a,25,54),(0xc82d667,25,57),(0xf4f56d,28,57),(0x6471e91,30,50),(0x57d86d4b,31,35),(0x67e279b,31,52),(0x1d62124c,31,53),(0xef07466,31,57),(0x3bf68f33,34,53),(0x5ba7606,35,39),(0x12b40afc,35,48),(0x468bbd11,35,50),(0xc4713d37,35,54),(0x170fb537,36,48),(0xad1528bd,36,50),(0xb72257d4,36,51),(0x1ed62326,36,52),(0x3f7faec6,36,53),(0x19639efa,36,55),(0x19ae25b2,36,57),(0x3b79cca1,36,60),(0x118a0de,39,52),(0x1566797,39,53),(0x255523f,39,55),(0x6de6bb,39,60),(0xc16b2b4,43,51),(0x2a0919ee,43,52),(0x95f9af1,43,57),(0x3204c8a,43,60),(0x33c4895,46,47),(0x148f3a8f,46,48),(0xbfdeaf3,46,49),(0x162a1ac3,46,52),(0x78e08cb,47,52),(0x267a74a3,47,53),(0x69a7f764,48,52),(0x15d2132d,48,55),(0x35e001fe,48,57),(0x35444605,50,50),(0x257882a6,50,52),(0x31e2929b,50,53),(0x280aabb1,50,55),(0x641c4ba4,50,57),(0x3aabf603,52,57),(0x6e6ce17,53,55),(0x3e2d313,54,54),(0x22cfee1c,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x11edc2,![1,21,3,0,4,-32,-12,-25,-2,-1,22,8,40]),(0x1afea,![6,-2,10,1,1,-3,-30,3,15,-26,9,40,-23]),(40614,![11,-34,4,0,12,5,-5,-3,-40,1,11,9,6]),(0x606bc65,![1,-1,-1,0,3,-3,0,2,-3,0,-1,-1,4]),(0x8197d,![3,40,1,0,-2,-31,-15,-9,34,-11,1,12,18]),(0x71b2d,![26,11,-30,0,-3,20,-39,31,15,11,-5,-40,-7])]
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
theorem conclusion : AffineWireTree.Solves t12138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12138

namespace W113Vega13.C00.N12140
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12140.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x5c65902763568ceea1c9c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0xc377c33c8f5ea0476ae5a,0x1001010101120,[.raw 2 0x1f7775f 8 0x13d020133022404]⟩,⟨2,0xb92bc8d9aaf37aaeb076,0x1001010201110,[.raw 2 0x1f77f57 23 0x13d0205360a35052e052d0a2414230221041d04120f13]⟩,⟨2,0x1af3c67b10d700ca1e5882,0x1001020110001,[.raw 2 0x1f7f5fd 14 0x13602013d01370130012e012d0a]⟩,⟨2,0x2c0e3d3841c4a54d65380,0x1001010120001,[.raw 2 0x1f777fd 14 0x13602013d01330130012e012c0a]⟩,⟨2,0x5553ea4cbf71076093eda,0x1001010120100,[.raw 2 0x1f777df 10 0x13a0201330224020306]⟩,⟨2,0x4e856be21e3e04090caf4,0x1001010121100,[.raw 2 0x1f7775f 10 0x13a0203040133022404]⟩,⟨2,0x8b35b18448d92d8cf9a2e,0x110101010021,[.raw 2 0x35dddfd 8 0x133022404013d02]⟩,⟨2,0xcc79b66283ef6d284f76a,0x110101210001,[.raw 2 0x35dddfd 23 0x5360a35052e052d0a2414230221041d04120f13013d02]⟩,⟨2,0x13e34c66acece7a30cfaa,0x120100111100,[.raw 2 0x37df55f 14 0x13501330132020b02030a012b02]⟩,⟨2,0x2e2f2a02898560a77a620,0x101102111000,[.raw 2 0x375f57f 12 0x1370203040132012d012b06]⟩,⟨2,0x4a222b44d39056157492a,0x101101210000,[.raw 2 0x375ddff 10 0x1370201380224022306]⟩,⟨2,0xbc31259c5f037a4e47d0c,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1370132012b06012d020304]⟩,⟨2,0x3e02ffd2f53e88d05ef98,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1380137013206012d02]⟩,⟨2,0x9e0a22ec7f8a50296e234,0x1001102111000,[.raw 2 0x1f5f57f 19 0x13d023701340132012f012e012b020f012d02]⟩,⟨2,0x8fb79d0db5c27862f650,0x1010012000111,[.raw 2 0x1df7fd5 12 0x132012d012b060137020304]⟩,⟨2,0x27462d3e4151d21930756,0x1010210000111,[.raw 2 0x1df7fd5 10 0x13b0224040137020304]⟩,⟨2,0x7f53857fe4e464f68a078,0x1010010201111,[.raw 2 0x1df7f55 10 0x1380224022306013702]⟩,⟨2,0x18981da9cb36407891764a,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,0x6b9ed17ef0878c3038f88,0x1020110100100,[.raw 2 0x1fd77df 27 0xa3c05361e350a320f2e052b0a2202160212060e23150133020304]⟩,⟨2,0x80ed433c9ad9eb59d6aa8,0x1020110101100,[.raw 2 0x1fd775f 25 0x193d053c0f3632350f322d2e0a1f0c160612020e4115013302]⟩,⟨2,0x14e7731158d6173f0472ae,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x1320201390437013601350233052b06230622021f020b02030617]⟩,⟨2,0x181da779dde4a6e0bc24e,0x120110101100,[.raw 2 0x37d775f 14 0x135020b02030601330132012b06]⟩,⟨2,0x4a8b38c3daab04baecb40,0x110101021110,[.raw 2 0x35ddf57 14 0x13d01330130012e012c0a013602]⟩,⟨2,0x670f82b260a43a8accfc,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x1cbea5cef39d2adecf7e0,0x11011200011,[.raw 2 0x3d75ff5 14 0x1370134012b0222080132020b04]⟩,⟨2,0x2aad8e321172173ad1cf8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13b02012c020304]⟩,⟨2,0x71c88f5137dee498c8358,0x1001020101110,[.raw 2 0x1f7f757 14 0x13d02013701360130012e012d0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12140.length) := [(0xdbc4ad4fdb0ac017cdd10,3,40),(0xa622b8316d2310383b70c,13,14),(0x3bddc053220cc583e320c,13,43),(0x183ec24c1d67aedf23ae56,13,54),(0x34512dd0a0439c8742d48a,14,45),(0x28d78aed9bd2f799c3c80a,14,46),(0x1a5f12ac39dae05eaf9a2,14,57),(0x32d7c046458e48eec9fb4,15,18),(0x1f0a5395a41197fbd48ac,16,22),(0x14866b5bd147fd552a81ea,16,50),(0x68bc35383f632ab77712,16,52),(0x9645005e4608090584e72,16,57),(0x14a10cf4fa40cc25a9feaa,17,46),(0x203fbd61f56361b014e1c0,17,60),(0x523ad4a71961c67fd1240,18,24),(0x13d483d00474b7e0f8d44c,18,32),(0x1f127832cf8fc65c646870,18,46),(0x30919c7212db62d96e1f86,18,58),(0x1d50ce91c58872c92c43f6,20,50),(0x18bdb4a848c2a0872f7e0,22,46),(0x7fb65af8168c011fdb636,22,52),(0x217eada6e831e5253386a,23,55),(0x13592e268736869e7ab8650,24,35),(0xb81b128d19771b8e7222e,24,47),(0xd7abadaee1c5f330830a8,24,60),(0xd3a06305b6a9b17256be2,25,47),(0xff4ceb82aa49c83945e42,25,54),(0xcce067deec3df07cdd4ce,26,46),(0x48b90d9a563abb118277e,26,50),(0x2eeec87fcbb5f8b9e29a0c,26,54),(0xc7153dee22847d6340f8e,26,60),(0x12d8318a0e246a1faef820,28,31),(0x1cc8ad80486872e1441606,28,46),(0x226a34acc24d0ed44ed8e6,28,53),(0x158bb4204c53d8842b85d0,29,29),(0x10fe61fd892ee29842f30a,29,43),(0x825b08512e6c183499a70,30,47),(0x1a1ad197021e18e4f1a440,30,53),(0x2135d18c06f695de03ea4,31,31),(0x5d7fba11b35304e8646f0,31,32),(0x1b792aa1b1b024dc5af70,31,33),(0xecd1a650fc7e6f2f4bb16,31,45),(0x74c1aab2324c6526262b2,31,57),(0x637ad01e3d479f8128f95c,32,36),(0xcae008e2e81d1ffbee4a0,32,47),(0x67da678a7b1029a61a86c,32,60),(0xa7d387bf54daa83c5cb2e,35,39),(0x2b258f805985d71e6a83c,35,40),(0x2272dec26c122e9ec1f49,38,54),(0x305ab77d255028f811b6d,39,52),(0x46d3d0b7b6b75b90771d7,39,53),(0x36e84caff4c52dbd57548,39,55),(0x716169739c8882ab3a651,39,61),(0x3941ae2f2abb378bfde02,40,51),(0x2cf386d4e4c0baede8917,40,54),(0x4c9fa51df3bdd6025dae,40,55),(0xf06e66fd3cd9a808d4a5,40,57),(0x68a9c89888709fc6f195,41,50),(0x119b11d99ee3bb424273,42,48),(0x13277d7811385ef9313d8,42,52),(0x1920fe26998ce85fa5f81,42,53),(0x14033be7b9b6eaf86ab3f,42,61),(0x33672b24fad6ee65e7b36d,53,53),(0x6c7d3a47a0112d0c8f07e5,55,55)]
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
theorem conclusion : AffineWireTree.Solves t12140 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12140

namespace W113Vega13.C00.N12141
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12141.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x19dba7c1f028fc40984,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201380137012d06]⟩,⟨2,0x1bdc6540c06d681189a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0xe3b280829230572dca,0x120101010001,[.raw 2 0x37dddfd 16 0x13d020139013501330132012b02030c]⟩,⟨2,0x2c434ea5301a650dfe,0x1001010101112,[.raw 2 0x1f77757 13 0x13901340131012f0209013d02]⟩,⟨2,0x25c15bd5952a2b1bb1e,0x1001010120110,[.raw 2 0x1f777d7 10 0x13a020104013d020304]⟩,⟨2,0xbc64b3888813caaeb2,0x110101010002,[.raw 2 0x35dddff 13 0x13d02013901340131012f0209]⟩,⟨2,0xe7e628b3ceeec1bdd4,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013d0139012b06]⟩,⟨2,0xb03704844e835a2a18,0x110101020011,[.raw 2 0x35ddff5 10 0x133022404013a020304]⟩,⟨2,0x17266e90145f19b296,0x101101210000,[.raw 2 0x375ddff 10 0x1370201380224022306]⟩,⟨2,0x6fb2e9a522405d8902,0x2111011000011,[.raw 2 0x3575ff5 10 0x13d0139012b06013202]⟩,⟨2,0x585f4ceba1a385d7dc,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x13b0137013206012d020304]⟩,⟨2,0x9d4872951d67daf49a,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1370132012b06012d020304]⟩,⟨2,0x1366d2b7b2d9e5ad60e,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1370132012b020308012d02]⟩,⟨2,0x1300a0f75a58646e804,0x1010010201111,[.raw 2 0x1df7f55 10 0x1380224022306013702]⟩,⟨2,0x2b1cdd8fbfb22eb742,0x1010012001111,[.raw 2 0x1df7f55 10 0x1340131012e06013702]⟩,⟨2,0x103053daf689a42a4,0x1012010001111,[.raw 2 0x1df7f55 6 0x13802013702]⟩,⟨2,0x2ea93928da6353605fe,0x20110100100,[.raw 2 0x3fd77df 17 0x135020139013402330131012f022e020d]⟩,⟨2,0x15192e518390462fb2,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,0xbe5b2c7523a6135252,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201370132012b020308]⟩,⟨2,0x1d2168a73b12131e86,0x1121001010011,[.raw 2 0x177ddf5 12 0x1330131012e060135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12141.length) := [(0x12e8bff3e28a285c80c,3,15),(0x1320017dfb03cbeb6988,3,24),(0x40a029e7045fbccf00,3,26),(0x13d2d5ed4e2150fca88,3,40),(0x61284f9619b9d0a508,3,41),(0x3fd3ad2dd4d380fd66c,14,35),(0x8681ac75c6ddd1c878,14,43),(0xc53558871aa7ac75e6,14,46),(0x172423fff7fe60314e2,14,52),(0x4da7df204318bc0a174,14,57),(0x6fb44d8f1afb781416,17,46),(0x7ce4999f1baef27c8b0,18,35),(0x13a115e655f233aa1a0,18,46),(0x3e49f4164674d909f98,18,50),(0x6092a1995402e08d454,18,53),(0x12800747d901a887820,21,57),(0x8809b9f01202dc95b4,24,25),(0xfa8ca75810cd7db93d8,24,35),(0xbb5f43750e4403a342,24,52),(0x23bbf36da6d6342e31e,25,54),(0x470aa1c910a73f8e22,25,57),(0x270cd088b14e3ae0526,26,46),(0x15a25a47451d7eee356,26,57),(0x6aeb6ea58bcfafb659c,26,60),(0x47a515b85d318e1410e,29,48),(0x5728dc31ad0934d241a,29,60),(0x1365359759c4ac2e2b0,30,48),(0xceaea8acdac175144f8,31,35),(0xf3ac78aca5e153812e,31,51),(0x2d0cb4012d2d7d05df4,31,53),(0x52fd07a696e5c445666,33,60),(0x438e052607dbcbce9f4,34,34),(0x4674677dd8d5e1f2f64,34,48),(0x9e0ca578721c7be68a,35,40),(0x5dd60c6dd7d34cf64c,35,42),(0xe7e419cf6d5f504219e,35,49),(0x12affe35255770ae2256,35,53),(0x7931150305ad32163bc,35,56),(0x28f94de1645209d050,39,52),(0x27fa1cdbc78aacc4f4,39,55),(0x3032b16bf5bda5464,39,59),(0x5a544393763a03e04a,39,60),(0x3269277e7deebd9e8c,40,50),(0x247317e5b1b77d8e73,40,51),(0x1d2072c6d4ad2f2be4e,43,43),(0x76b2fc2e2d4d7fccd73,43,51),(0xb55c76ab27a25216da,43,52),(0x141668cb42abf469866,43,59),(0x455b560dc103c228aab,44,60),(0x170cabe179f7dd488f0,46,50),(0x96f3b26c606914a4cdb,46,51),(0x3fd4cbe26b32b4cb1b4,46,54),(0x2a59cdb3c80fd89c693,47,53),(0x428419c9e3e6a2dcabb,47,55),(0x3edf49f36b757ce1f74,49,52),(0xb88a02b693f572a288,49,53),(0x8da644cf9e40f313ff4,50,50),(0xe456787187db19d15,50,57),(0xdde3dc661c8d5539f5e,51,54),(0x1784d0937ac99af33bb,51,57),(0x170015dbc868f0be3c3,52,53),(0x439c1d81dcabd5d11d7,52,59),(0x83d94687d4f688392ef,52,60),(0xf998060de97baf69da1,53,53),(0x29b45dda221bf2ce068,53,55),(0xa4dd2b575b123d1a78e,53,60),(0xa6eaa7367616f86f924,54,54),(0xedd5754fc68a7cd50f1,55,55),(0x639279ff48404d141a0,57,58),(0x34cb0f1e620206064a9,57,59),(0xa3e2ab20e9bd7c5c299,57,60),(0x1818ee7b527fed2831b5,58,60)]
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
theorem conclusion : AffineWireTree.Solves t12141 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12141

namespace W113Vega13.C00.N12142
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12142.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1374489fad0c2245eba10,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201380137012d06]⟩,⟨2,0x101d39605654f58297ffc,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x5009638809613ee12d98,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1b9e1cf532b1dc4a80e4,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1380137013206012d02]⟩,⟨2,0xa645377c31080f591856,0x1001010121100,[.raw 2 0x1f7775f 10 0x13a0203040133022404]⟩,⟨2,0x1e14cbe4c81da256f8be,0x1001010120001,[.raw 2 0x1f777fd 23 0x13602013b013a0339013503340332022e012d021d0313]⟩,⟨2,0x360e16deac64bb1b2f4c,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x132020f3b0a390537053605350f2d0f2b0a22041d021c04161417]⟩,⟨2,0x63a45da217cebe76affa,0x100101112000,[.raw 2 0x37dd5ff 6 0x13b02013802]⟩,⟨2,0x938c739bf174884894ac,0x102101110000,[.raw 2 0x37dd5ff 6 0x13702013802]⟩,⟨2,0x26098a4d1e02bd40096c,0x101101210000,[.raw 2 0x375ddff 10 0x1370201340222020c06]⟩,⟨2,0x895bdb1c957aa858939a,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1370132012b06012d020304]⟩,⟨2,0x40637f7f33cfd784a93a,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1370132012b020308012d02]⟩,⟨2,0x14673c2ea4ee66a760b60,0x20110101100,[.raw 2 0x3fd775f 10 0x1350203040133020c04]⟩,⟨2,0x4164c1ca3d83345bb86c,0x110101020011,[.raw 2 0x35ddff5 10 0x133022404013a020304]⟩,⟨2,0x2bf0126bca1dd21cd93e,0x1010010201111,[.raw 2 0x1df7f55 10 0x1340222020c06013702]⟩,⟨2,0x969e1375fa09c38a43d8,0x110101021110,[.raw 2 0x35ddf57 23 0x13b013a0339013503340332022e012d021d0313013602]⟩,⟨2,0x3be05e83ea99d59f0bb0,0x1012010001111,[.raw 2 0x1df7f55 6 0x13802013702]⟩,⟨2,0x7aeafb242ee45b5cb1ba,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13802013b02]⟩,⟨2,0x18038a0cdb10270a741a,0x10101210001,[.raw 2 0x3ddddfd 18 0x13b013501330132012f012d012b0e013902]⟩,⟨2,0xd4764e0b10e000e77f06,0x121001010011,[.raw 2 0x377ddf5 27 0x133020f390a38053628350f340f32052f142e0a2b061204102d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12142.length) := [(0x3a225095c2be96563b41a,13,56),(0xdd777f7e026f5361996,13,57),(0x3475c5c6bb4dd85fa3b4,14,14),(0x1cc307229b13ad276d6d2,14,46),(0x2a5645c6e93568c25a92a,14,57),(0x157fcada04658210b2da0,15,57),(0x22fe458001031f88440c4,15,59),(0x2e5bfd48f4710f3e1f2ec,16,35),(0x17c6606048273dc06a69c,16,48),(0x2eaff756acbace0c96c08,16,50),(0x2176eeb72f9cc314d37ac,16,51),(0xdfeafb5fff075dd6e91e,16,52),(0x541e5f68c551cf888ab2,17,57),(0x22bcaa0a9ddbbe5a87ade,19,50),(0x111877b829b17da14e8ec,19,51),(0x170e31dc75414e9869cf0,20,50),(0xcfb9e817426630f6aa8c,22,29),(0x5ffd6ebd347dc8479722,22,43),(0x136aceabe72bd256904a0,22,46),(0x4b04392e0448e2a797b3e,22,48),(0x6c8403e7acf9b715e8ae,22,53),(0x326fb73951fdf9e97ec50,24,35),(0x24d07156d80cf5deeae4a,24,59),(0xe2ccd36f0f8376746700,25,47),(0x69219dc2a8f191e5d802,25,54),(0x361359684fa5314e7cd6a,26,47),(0x18168e95b7a329dfdd9c6,26,54),(0x45f068a543c14400dc4a,26,57),(0x80e2abb70a02d4fe7700,27,59),(0x55499007fc91e2ccf25c,28,48),(0x13f3e4d4300d01954c416,28,50),(0x180159c70874b48eccde,28,59),(0x169790c521e935582e604,29,29),(0xb68035413ce0b426d5a,29,42),(0x4942a745a90d113ad5c8,29,49),(0x2943f856d47c12b43e0a2,29,59),(0x1043a1a620a471870b3de,30,48),(0x7c5ab49061cc8bdd1f6e,31,45),(0x494a8a962ddc41ee570,32,46),(0x13e447da7194e3a862eb0,32,47),(0x493fd06a9b4007cbe17d6,32,48),(0x18820076375a871ff6e02,32,50),(0x1f414dc6f6330f6ead7d4,33,59),(0x8444b9e9c96a35568b4,34,41),(0x5b44f297cdde3870cbea,35,39),(0xa839aaa6e58b9922c6a,35,41),(0xa332f0ef2bcaaef7ce2,38,57),(0x6fd1f5fb34356aa540d5,38,59),(0x78434a7a8113c7cc12b7,39,49),(0x1dae8a4c7a29362a1b89,39,50),(0x190ed0e9a3aed7195431,39,51),(0x371465f7409528975517,39,52),(0x273fb78feb3a9817a997,39,53),(0x4124ba327ad3bbf01a07,39,55),(0x7cc929aa702039d5f23,39,56),(0x6ac710707d809b3477c,39,57),(0x1b38483e7a397e60415b,40,52),(0x3a0acc6eb8f52cbc62ef,40,54),(0x129b63fa49f9da6775a8,40,59),(0x9f85469bd415aefb33,41,48),(0x879b032f2cbf736d1418,41,59),(0x1e7911a096c2e8ebae96,42,48),(0x103dc06c9e4b42a1df70,42,52),(0x364c429c7a2c102d056e,42,53),(0x427b39e247441f5cc4d,42,59),(0x8fe2879c20b16aa34fb66,43,51),(0x46f375f2868e7eece1672,43,58),(0x40962b1fefbcb89462866,46,46),(0x16f9e0739f29dcbcd2ae3,46,51),(0x421ed874dda68f24cb625,47,53),(0xc3742ae37a39ce6c42b0,53,53),(0x234ff306393b9a35b56de,54,54)]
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
theorem conclusion : AffineWireTree.Solves t12142 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12142

namespace W113Vega13.C00.N12143
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12143.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x457301847f0e10e0c6da420,0x2000100111100,[.raw 2 0x3fdf55f 23 0x132020f3a0a3905370a360535052e0a2b060e040d1e13]⟩,⟨2,0x626b67f1b09db0f033db5c,0x1000200111100,[.raw 2 0x1fff55f 27 0x132020f3a0539053705360535052b021d041b0218020d0a071417]⟩,⟨2,0x1e1072f6e49e0d85ae48830,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201380137012d06]⟩,⟨2,0x28c2750c8926dace17cd2bc,0x1000100211100,[.raw 2 0x1fdfd5f 40 0x13202089a3a079d39643702933607b6354b3407e8334b2d212807270e882302d41b02d4190f9e1b]⟩,⟨2,0x1a0e47cfed5e57951da56a,0x2111011000011,[.raw 2 0x3575ff5 23 0xf3a0a3905370a360535052e0a2b060e040d1e13013202]⟩,⟨2,0xd4f8aab0ff815420c6a07e,0x110101001112,[.raw 2 0x35ddf57 10 0x13a0138012c06013602]⟩,⟨2,0x19414febdc08032f5a58b18,0x1001010210001,[.raw 2 0x1f77dfd 30 0x13602373a0a390a350a3437322d2c04276e2312210e1e161d0e16019119]⟩,⟨2,0x1b75793c42d77371d412cf4,0x1001010110002,[.raw 2 0x1f775ff 10 0x13602013a0138012c06]⟩,⟨2,0x9df0a39d3ab64d60a6db46,0x110101001012,[.raw 2 0x35ddf77 10 0x13a0201380136012c06]⟩,⟨2,0x1d58d3f0e16d097b7543f0c,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201370132012b020308]⟩,⟨2,0x5bb57c2063975e9851d516,0x1101010201110,[.raw 2 0x1777f57 29 0x13902143a14360f3505340a330f32052f0a2c0f2b0620021d02191919]⟩,⟨2,0x16cd5853d95ac5fd764982e,0x10101210001,[.raw 2 0x3ddddfd 29 0x143a14360f3505340a330f32052f0a2c0f2b0620021d02191919013902]⟩,⟨2,0xc8a94d71c6899fb58ad3c,0x110012001111,[.raw 2 0x35f7f55 12 0x134020b0401370132012b06]⟩,⟨2,0xfb96f72403edeb629101ca,0x1010010201111,[.raw 2 0x1df7f55 31 0x4b3a463605354134018c32462d01294623021938161c10100d01d219013702]⟩,⟨2,0x175c4d169ea85dafe48f9c,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310130012e06013702]⟩,⟨2,0x23a35298bcffcfd486b1050,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,0x9f6fd228df2cbdb296bd5c,0x120101001011,[.raw 2 0x37ddf75 27 0x13a020a390a361435053419330f320a2e052b0a230618040e1417]⟩,⟨2,0xe66c2e4f66528009700c2,0x1010012000111,[.raw 2 0x1df7fd5 12 0x132012d012b060137020304]⟩,⟨2,0xeaf5c6f7b6b36daf637622,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0xbbba76eeb7b91abb8c3bb0,0x110101200110,[.raw 2 0x35ddfd7 20 0x13a0139013501330132012c012b0e0136020304]⟩,⟨2,0x14bb992b1d4bd008e861148,0x121001010011,[.raw 2 0x377ddf5 37 0x1330201af3a193902ac3802c53604f13502ac3405ee3201af2e112812276e103c0e09b019]⟩,⟨2,0xb4793c9e15f56f1f57a952,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xa41ce577427dabb23d7354,0x1011010001211,[.raw 2 0x1d77f75 6 0x13802012c02]⟩,⟨2,0x677e21a14e1ec52ac1c366,0x110100201110,[.raw 2 0x35dff57 40 0x13a01390135013301320a193702de3601af34192e01962c01962b01270426321932120a1103c217]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12143.length) := [(0x28296908fa798b90c9a772,3,41),(0x91be1af287fa79c17a4e58,13,13),(0x2075fa814c84bd51ef6f798,13,14),(0x38ef65ec14bc147efaa8f24,13,35),(0xa873a05164223c3fadb1ae,13,46),(0x35ef0658134ea34fe61dc18,13,52),(0x1f64def550a684211316514,14,14),(0x177f1ceccd87e284f7b1f8,14,39),(0x5a4220480747306298e1ea,14,46),(0x1511dd5727c52b35b1d6614,14,51),(0x2fc7a724b367908f8f4bf4,14,52),(0x675c2d05fd48de35dfe44e6,14,57),(0x810b1162c831b75ab972306,16,57),(0x2c02edda7718f06269ce638,17,57),(0x144bd58a78c4ed216663782,19,55),(0x343ec3e92f1537eb94403a,21,46),(0x2eaf8de2636f2d5504bfc0,22,24),(0x4986ce2aaf4d9253a24fce2,22,48),(0x22a5c86f2b4686b6c6cee6c,22,52),(0xf4d492559641fb322682b8,23,29),(0x2cb06c3041d5889f873c614,24,28),(0x4304de572d26a1ed0492b4,24,39),(0x22a5b99237bf74453230c9a,24,53),(0x88340b0fc6ff4e99f93cbb6,24,55),(0xe4c79ebab00faf9304539a,25,43),(0x2a4fd6e1426266a27399a0e,25,54),(0x113875c38bbe0591e024308,27,53),(0x79d032eda06f0bf82819f4,27,58),(0x61d86867a50091dae37e18,28,29),(0x1cfe5f43dbebacf252e62e0,29,29),(0x1532e6746105eab61c0b68c,29,52),(0x294ed0cf5f19d25f9cc1912,29,55),(0x49ceca8e9c94c0df66f4c14,30,53),(0x5e0b0d63562b733e58272f8,31,34),(0x2b639a499a638b6f8a9cf86,31,51),(0x5a61c260fee060619f25718,31,53),(0x2bba27f1a84521d2efb9584,32,46),(0x11c180d67919665ec4b2390,32,53),(0xf083d5792c486ca7467288e,33,58),(0x641dc5317b63f2cddf10de,35,38),(0x24bd75c4f81d8143842edb2,35,41),(0x1034cc2ad0e34ad567570a9,38,50),(0x3f7cbb4d490956b51501f8,38,53),(0x25d7233b9c0635e1efe72bb,38,58),(0x4d6d9887435ee371909a99,39,44),(0x2e10f698551f3c2894d81e,39,50),(0xd0f9573dbfc39a030fed23,39,51),(0xcd14c63ccf1d8a89d17749,39,52),(0xdefa5a2029744466a978c3,39,55),(0x10c0918f7f697a28598c3d,39,57),(0x1bec2ff4204c23807bc474,40,45),(0x2bdca73eb2a0ca39880a50,40,46),(0x14212407dc3f869b5c72ec,40,51),(0xdea0db427b7f75e244559d,40,52),(0x14a26f54587b464bf686dbd,40,54),(0x11685d73895e61caa0773a9,41,50),(0xf4f7d60aad3c13f26236ea,41,51),(0x122a363f274d47da4fabb2,41,55),(0x9c7adbb3409c92b2cbf228,41,58),(0x10b957bc2f4d65133c754e,42,50),(0xb73a0a7f044d733282ab,42,51),(0xda7fd2ddf5fee3450cd0ae,42,52),(0xb24f58bf51b86b9fc58751,42,53),(0x1cb5e06a5bc8f33f759c97,42,55),(0x1c40313a805c2c5402af2ea,43,43),(0xfb04cb6715347d4b4d70bb,43,52),(0x2ad9e21543ebab49d2e9dde,55,55),(0x233bc9225e16c4d62e15418,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12143 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12143

namespace W113Vega13.C00.N12151
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12151.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1dfca52e1da474e9c5a72320,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1370132012b06012d020304]⟩,⟨2,0x1dd81b31564b35ed2054e388,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1380137013206012d02]⟩,⟨2,0x1b3b48c0ec4fb277ccfb8d0,0x1101200111000,[.raw 2 0x177f57f 30 0x13e0201fa3f01af3901c83401af30322d03290727321f641b461904a615]⟩,⟨2,0x4bcf5bc4ad1cc78133d48f8,0x1101110200,[.raw 2 0x3f5d5ff 12 0x13f01380237013408013c02]⟩,⟨2,0x15cfddf8c746fc88812af37c,0x1000100121100,[.raw 2 0x1fdf75f 23 0x132020540053b05370535052d021f021d021a040d0f13]⟩,⟨2,0x11db0f36734d6947677da304,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201380137012d06]⟩,⟨2,0x124a66ef50cd9232dfda70e8,0x101101210000,[.raw 2 0x375ddff 21 0x13702053c053905320a23021f0219041602100f11]⟩,⟨2,0x869bc281a8d955706964df4,0x1010010201111,[.raw 2 0x1df7f55 21 0x53c053905320a23021f0219041602100f11013702]⟩,⟨2,0x63f9e9d77528832713fba90,0x2110010001111,[.raw 2 0x35f7f55 10 0x13c0201370132012b06]⟩,⟨2,0x3d32c88f246d1beb15b0fd0,0x1210010001111,[.raw 2 0x1df7f55 6 0x13c02013702]⟩,⟨2,0x1796efb92a2837ef77e8c30,0x101201110000,[.raw 2 0x377d5ff 32 0x13702323f373c143805326930052f192e232b0127021f021808170a1301871b]⟩,⟨2,0x1aede4ab23d6d7ea4442a8,0x1000200111100,[.raw 2 0x1fff55f 14 0x13202013e01370130012d012b0a]⟩,⟨2,0x32ca459842d4ade6a13e77c,0x1001010121100,[.raw 2 0x1f7775f 8 0x13d020133022404]⟩,⟨2,0x608299973406ef2a9a60650,0x1001010101112,[.raw 2 0x1f77757 12 0x131020304013e0139012d06]⟩,⟨2,0xb7ba8fe313f1ed3f34e188,0x110101021001,[.raw 2 0x35ddf7d 12 0x13b0224040140013a012c06]⟩,⟨2,0x1bf524e5cc64be82b2747500,0x110101020001,[.raw 2 0x35ddffd 12 0x13e0139012d060140020204]⟩,⟨2,0xdc27dfd84afdea99fb3edf4,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013b022404]⟩,⟨2,0xd3bbe63d1598eac8b6afe78,0x1001010121010,[.raw 2 0x1f77777 23 0x14002373f053c1e3b0539192d052c01280a210c1b3c13]⟩,⟨2,0x1bda26697950a1a5cbcf2f70,0x20110101100,[.raw 2 0x3fd775f 27 0x13502030405400a3f053c053b14330a2e052b02160413040e1e15]⟩,⟨2,0x1d80a0385d7654388c029848,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201370132012b020308]⟩,⟨2,0x2e36b527f58c0a1f6daf978,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013d02]⟩,⟨2,0x6c733fbd512a805502537ac,0x1020110101100,[.raw 2 0x1fd775f 24 0x193c19384b3519346432192b032802270a10019613013302]⟩,⟨2,0x13a5a042fae51049c4e9704,0x2111011000011,[.raw 2 0x3575ff5 10 0x13e012d012b06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12151.length) := [(0x575d50bbe6ad2a0af8facec,3,40),(0x177d932ac0030bba92e55ec0,13,60),(0x3200fac9ae9f2b9e387834c,14,39),(0x60c0655c53b32e75d8be170,14,43),(0xb54bb87a83daf7d67de1d8c,15,62),(0x125a43da138f944964b3ce04,16,48),(0x44dfc9abe01be90a93484910,17,63),(0x7aab60620f0099ecf30f68c,18,55),(0x276fa69467f5def03f14c1a,19,53),(0x2b05a6fa4722a75cf9e16fc,19,55),(0x6e6e9b95e7c00e49bb9cf6c,19,62),(0x273e485e7eb45282a020a5f8,19,64),(0xe29787b398f607f6b22fd3c,20,63),(0x2738a4136fa16efce3f5d8,20,64),(0x12e474b621015b0d1417292c,22,60),(0x45cde4f1902dbc9e684e4efc,23,64),(0x157dde06ec879ff116a755790,24,35),(0x29a8e71e5c3267447213525c,24,63),(0x4e62c5e6f519091672acee34,24,64),(0x45415f8ec0b33fefe5546c,26,62),(0x25e13d755792cd7b201b76d4,26,63),(0x3442d8ea2337783bbf30c3cc,26,64),(0x1a28405ac8a027efedcdab54,28,57),(0xc31121083163d06baf60850,28,62),(0x368d53c9a88d856a0a1c578,29,29),(0x3adb5e1146e9b32080021fac,29,57),(0x6d539436f618a729c14399c8,30,48),(0x18dd48f542bdd60ba0bfb632,30,53),(0xc510e85547b4d47c347f8a8,31,31),(0x5dd3207ab70b4c3ee0cae2e4,31,44),(0x1ffc48bfa2dbec2bc214233c,31,53),(0x427497a7353645a22a953a58,32,36),(0x3d151c66fcf6f14329fe6b14,32,50),(0x5b1775860d918cb0e0156244,32,62),(0xf26c3af9047bbdf6595b2cc,32,63),(0x43497b5baa600bedc8c744dc,33,64),(0x4df5f940968dfc8c9cfbf80,34,40),(0x9918fd402d7384e58b653c,34,47),(0x1f8764615964037bd3c55f7c,34,54),(0xb4d05715da7d972c7e9ab4c,35,40),(0x212225629cda38ff79f8ef98,35,42),(0x16d8f021b0fb49bb846e86d8,35,47),(0x2517a4540d323f4ec4baf50,38,52),(0xe08b8fcf46815c81a05bc,39,39),(0x556edeb850d27a843b4b1bc,39,45),(0x370a007b8570472d09b4578,39,52),(0xda6ecfd83cfbb4a8f26d22c,39,55),(0x8a1d603b82dd9a31590eb1c,39,59),(0x6eb9285df227d0c2857e216,39,63),(0x608807fae3970f0dc3a3c40,39,64),(0x520e25207dfee16f4103078,40,52),(0x512ae6bb0e19c6d252e88dc,40,57),(0x50b6bcaf6eeeeedd96da3b4,40,59),(0x2875aca56d0935269948eb0,41,48),(0x32812988b2ec9b5e6afd7c6,41,57),(0x627fa8859de0b92e7c022c0,41,62),(0x2c2990bdd990b51260dd412,41,64),(0x843c5a27569239fb68957e,42,53),(0x46bbaa9f29c5dd6c9105ad8,42,63),(0x3c1ab3f26fc233a753cd3d8,42,64),(0x91f4b1795072d29bab1f1a6,46,59),(0x447591048c6cdbedf495accf,47,53),(0x1c28808886abc9312af00c0e,47,54),(0x625499cf2b293422d5e081ac,48,53),(0x6e9900b617ffe9351f789074,49,53),(0x3ca301329672b27cd99227fd,53,53),(0x7214c411599d5f50f613f12e,55,55),(0x17c3d822f94d0eb1927fccc6,57,57),(0x553d916bdcdedce861ef9580,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t12151 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12151

namespace W113Vega13.C00.N12152
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12152.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1ff211ebbd9a20d2bef74b1c,0x1001010110002,[.raw 2 0x1f775ff 10 0x1360201400203020106]⟩,⟨2,0x2364be208878c8074714568,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013d02]⟩,⟨2,0x18b85557b2bb904b830adf34,0x110101020001,[.raw 2 0x35ddffd 12 0x13e0139012d06013d020104]⟩,⟨2,0x52f0fbbb9d05ec4e47a2f4c,0x1001010111200,[.raw 2 0x1f7757f 8 0x13d020140020104]⟩,⟨2,0x1462d8e059920788b3a040ec,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x13e45e1f36b7b55414cd470,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x13f0201380137012d020308]⟩,⟨2,0xa607cf7bd1e082a0bf47fc0,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013e012d012b06]⟩,⟨2,0x1d5a8c091846c5c8d84626c,0x1001010121110,[.raw 2 0x1f77757 12 0x13d020104013e0139012d06]⟩,⟨2,0x1e5f70a79f975e4690f23c38,0x110101000211,[.raw 2 0x35ddff5 8 0x140020104013d02]⟩,⟨2,0x1b69a4581d91b7e38a2fdb8,0x110101001102,[.raw 2 0x35ddf5f 10 0x1400203040136020104]⟩,⟨2,0x48783ee4547053433599a9c,0x110101001112,[.raw 2 0x35ddf57 10 0x1400203020106013602]⟩,⟨2,0x1b44ab241920deb18fd894dc,0x20110101100,[.raw 2 0x3fd775f 29 0x135020304053f053e053c193305320a2e052b021902160213040e1e17]⟩,⟨2,0xb0714f14c122d6b85d6e7ac,0x1020110101100,[.raw 2 0x1fd775f 24 0x193c19384b3519346432192b032802270a10019613013302]⟩,⟨2,0xd47824deae2648caa9ac080,0x1001010121100,[.raw 2 0x1f7775f 8 0x13d020133022404]⟩,⟨2,0x1e74619e095f99758cd1358,0x1101110200,[.raw 2 0x3f5d5ff 12 0x13f01380237013408013c02]⟩,⟨2,0x8646ed4b5bb3433ed992d2c,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13702013c02]⟩,⟨2,0x9a536866a73943b537e5f4c,0x101101210000,[.raw 2 0x375ddff 21 0x13702053c053905320a23021f0219041602100f11]⟩,⟨2,0x70c921f56a404358916d8e8,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1370132012b06012d020304]⟩,⟨2,0x7762e5ffa29603125e4dd84,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1370132012b020308012d02]⟩,⟨2,0x387981dad2abbc4319bae64,0x1210010001111,[.raw 2 0x1df7f55 6 0x13c02013702]⟩,⟨2,0x990aa18db475e4b048c9628,0x1010010201111,[.raw 2 0x1df7f55 21 0x53c053905320a23021f0219041602100f11013702]⟩,⟨2,0x16a7f803679a8503ab6e86c,0x1001010101112,[.raw 2 0x1f77757 12 0x131020304013e0139012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12152.length) := [(0x2f77ec18c171ca6d6b394dd8,1,17),(0x113512419a3894dad82718c,1,38),(0xa91aa88b7df3f33667fe90c,3,38),(0x9848c3e683a35f806f2dd78,3,41),(0x7b6aca9fc9019e50dea81e,13,39),(0x27b4bd9e529c0b754a62e868,13,43),(0x5a2780098d8a571ae0d6c20,14,52),(0x1bb48455dbb9762cd1665d10,16,50),(0x1cd375eb08b7d3bc660b9188,16,52),(0x1f21182aa302ed092fb95854,17,63),(0x2cc338849b3f49d2982d6888,18,46),(0x18aa750837d81aefac05849c,18,53),(0x480b0ba17c3e5d030b1b67c,18,55),(0x92e0b60eb60cfbd4b6ef9c,19,46),(0x16887d87d03efbc22157bce0,20,62),(0x3e3386bfb63a4eb685828678,23,35),(0xb5cf4ccf3b000ccacd7b86b8,24,35),(0x5914e672f20729643487c58,24,39),(0x27205d4f17dbb77ab3326988,24,50),(0xa36c782eecfc4e937c9da4,25,39),(0x21119c85e87d30881248b5b8,25,62),(0x132a92991983f8aa5173ad98,26,63),(0x155dcedd8d52199647b3ccc,27,39),(0xa83ffd39646415a7e986108,29,29),(0x33ce2addd231cc53e0b156ac,29,46),(0x1c921d5d0a8ba4405b19bd48,29,57),(0xa56569a1b42d47cad83608c,29,59),(0x17c6060099a0abe40b7770e,30,39),(0x34a44beb40b9744a8f61898,30,57),(0x403215fb5a1ed2d16b90c0c0,30,62),(0xae0d9564fed08f06a8d49b8,31,46),(0x30e99f80f1a8400ff7a160b4,31,52),(0x15fb6334a372d32c00f3749c,31,55),(0x1d6ece46fa4d8ce7c89cc400,31,57),(0xacec0b2923db057851ffa3c,31,59),(0x1b31075d2d3f2f548862ade4,32,48),(0xb0c8f328c0dd1b1ff78f1cc,33,46),(0x2609faea1185ec48fe55c7a8,33,50),(0xfeb5273664360f1f83ce618,33,52),(0x3ffd058b34810b9b890d15c,35,40),(0x156d6c7ae079d0ab9c989aa4,35,41),(0x2eebe814c5b7fc54c0def20,35,42),(0xd9aff2e7bff62fd8f730f6cc,35,48),(0x703ac225b6c79c06ccd23bf8,35,54),(0x143cc5db7aba87c0cd88d3,38,39),(0xabcc6bef7b6fb6b0cf0742c,38,62),(0x10b761afb72d2387282691,39,39),(0x23af5a3b10d6a74e2bce935,39,44),(0xacb1b316b5bf51c4af633b8,39,45),(0x4a61055e7de98337ff8bdae,39,52),(0x37c946743b28bd6e6eb4d7,39,53),(0x85278a023008ad237f10722,39,57),(0x448c70b544c8e605ce3ef3a,39,63),(0x1476d34006791eecdddee66,41,52),(0x1bb2c593b7c1e1238f7828c,42,52),(0x109155510f020bbf3cd199ca,43,59),(0x56539e6ecbcabc16c122158c,45,64),(0xf1f1a7e305aa44f82183284,46,47),(0x1abe5b469d409c97bc44a69e,46,56),(0x29dfdbe786fe77afa73a121a,46,60),(0x63e9939290a0c9f3b5d31acc,46,64),(0x63ded311e4f2ba3ce7da8cd8,47,53),(0x22af4a22683beb0cb5b06d34,48,59),(0x3cac86bc06d6baf05e0b86a6,50,50),(0x8d5d08b037f160f965bc76b8,53,53),(0x3d4e908b634ed0d4bea0722,53,55),(0x67ce08bf4ce35dcefa4c62ec,55,55),(0x198194c0ba6adf8a8f6bd258,55,64),(0x6988f3f6f1d1000840170528,57,57),(0x48fea666e0863a86c2bf1ec4,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t12152 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12152

namespace W113Vega13.C00.N12154
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12154
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12154.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,55692,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x25801,0x1000100111200,[.raw 2 0x1fdf57f 15 0x13202013f013a0137012d0202020b]⟩,⟨2,1745,0x110101020001,[.raw 2 0x35ddffd 14 0x13e0139012d060140013d012d06]⟩,⟨2,0x1d388,0x1001010121110,[.raw 2 0x1f77757 14 0x140013d012d06013e0139012d06]⟩,⟨2,0x1a405,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013d02]⟩,⟨2,23332,0x2111011000011,[.raw 2 0x3575ff5 10 0x13e012d012b06013202]⟩,⟨2,0x393b4,0x20110101100,[.raw 2 0x3fd775f 29 0x135020304053e053c053a1e330f320a2e0a2b0a230413040e020d2817]⟩,⟨2,14501,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13702013c02]⟩,⟨2,95931,0x2001101110000,[.raw 2 0x3f5d5ff 10 0x1370132012b06013c02]⟩,⟨2,63807,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201370132012b020308]⟩,⟨2,50563,0x2110010001111,[.raw 2 0x35f7f55 10 0x13c0201370132012b06]⟩,⟨2,42529,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1370132012b020308012d02]⟩,⟨2,36664,0x1121001010011,[.raw 2 0x177ddf5 29 0x53e053c053a1e330f320a2e0a2b0a230413040e020d28170135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12154.length) := [(757,0,0),(1565,0,1),(1707,0,2),(1537,0,3),(1572,0,4),(1604,0,5),(1476,0,6),(1365,0,7),(1246,0,8),(1301,0,9),(1789,0,10),(1892,0,11),(1716,0,12),(832,1,1),(1306,1,2),(1570,1,3),(1487,1,4),(1339,1,5),(1469,1,6),(2234,1,7),(2217,1,8),(1902,1,9),(1022,1,10),(929,1,11),(1373,1,12),(20065,1,39),(847,2,2),(1532,2,3),(1869,2,4),(1312,2,5),(1869,2,6),(2126,2,7),(922,2,8),(1982,2,9),(806,2,10),(1293,2,11),(2083,2,12),(768,3,3),(1499,3,4),(1536,3,5),(1565,3,6),(1554,3,7),(1552,3,8),(1580,3,9),(1554,3,10),(1555,3,11),(1549,3,12),(844,4,4),(1489,4,5),(1490,4,6),(1523,4,7),(1099,4,8),(1479,4,9),(1511,4,10),(1948,4,11),(1768,4,12),(895,5,5),(1690,5,6),(1208,5,7),(1388,5,8),(1294,5,9),(1929,5,10),(1576,5,11),(1403,5,12),(715,6,6),(2143,6,7),(1208,6,8),(1685,6,9),(1141,6,10),(1686,6,11),(1762,6,12),(320,7,7),(1886,7,8),(1702,7,9),(1186,7,10),(1961,7,11),(1415,7,12),(1579,8,8),(1592,8,9),(1651,8,10),(916,8,11),(1027,8,12),(958,9,9),(1070,9,10),(1589,9,11),(1763,9,12),(1259,10,10),(1269,10,11),(1159,10,12),(614,11,11),(1882,11,12),(828,12,12),(0x5fe7e,14,63),(9408,16,50),(35335,18,53),(0x2f0e0,18,64),(11418,19,64),(59466,21,63),(0x2a517,23,50),(46826,23,52),(0x1094c1,24,35),(0x803e6,24,50),(0x46e87,24,52),(0x21efb,24,63),(0x1bc8f,25,61),(0x3e31f,25,63),(0x4af03,25,64),(0x66b4f,30,50),(0x2807c,30,52),(0x22bbe0,31,35),(0x1b012,31,50),(0x20392,31,53),(685,31,64),(32884,32,50),(40828,32,62),(0xbaf7e,34,50),(0x8097d,35,49),(0x1030da,35,53),(0x20b4b3,35,54),(51797,35,60),(0x15a602,35,62),(0x207e51,36,48),(0xa9c91,36,53),(0x189450,36,55),(0x44ec19,36,59),(0x247d6,36,64),(2461,38,63),(7596,39,44),(4724,39,45),(19608,39,48),(12324,39,51),(7548,39,52),(53994,39,55),(26009,40,50),(12471,40,52),(17463,42,52),(0x225b2,44,50),(0x2e809,44,62),(47790,44,63),(0x43acd,45,64),(50916,46,49),(0x36de8,46,64),(0x10f7f8,47,55),(0x7f1f9,49,53),(0x4208c,49,61),(0x299e1,50,53),(0x30154,52,55),(0x5e7db,53,62),(0xe3724,53,63),(29341,54,61),(0x3cad4,54,62),(54492,54,63),(0x6be9d,55,57),(31411,57,62),(0xf3ca9,59,62),(0x1b423c,59,63),(0xfd87e,60,60),(75195,60,61),(0xed789,60,64),(0x616d9,61,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(412,![9,-10,-10,0,-1,12,-14,40,12,0,-17,-10,-16]),(656,![36,-40,-34,0,38,-23,16,-11,-23,6,1,-40,11]),(801,![1,11,21,0,14,-16,16,19,-16,10,-40,11,24]),(172,![2,-8,9,0,-17,23,-6,-16,16,-6,10,15,-40]),(943,![9,11,0,0,16,-18,15,-40,1,-7,6,7,1]),(1742,![7,-25,8,0,5,15,5,-6,-40,-5,6,13,7]),(399,![18,-10,-28,0,3,16,-9,-25,20,-40,34,12,-30]),(56353,![2,-1,-1,0,4,-4,1,-3,-3,0,1,-1,3]),(217,![24,-11,-13,0,40,-37,11,-33,-31,-3,12,-10,31])]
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
theorem conclusion : AffineWireTree.Solves t12154 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12154

namespace W113Vega13.C00.N12157
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12157.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x63b5457e11ec56d1373a0,0x110101020001,[.raw 2 0x35ddffd 17 0x14201400139012e0222020b013d020104]⟩,⟨2,0x31eb1f28e1d70058a0ac8,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013d02]⟩,⟨2,0x19826263ff90d3fa4eb2,0x1000200111100,[.raw 2 0x1fff55f 26 0x13202784205403c3f0a3e4135412b0228021f141b161001af15]⟩,⟨2,0x89a79a53998fe0580451e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x6b5afc06ef6d236ebff14,0x1000100111200,[.raw 2 0x1fdf57f 23 0x1320205421940053d1933053105300127061b061a2d13]⟩,⟨2,0x526a07c0c06d1f0d03ee0,0x1001010121110,[.raw 2 0x1f77757 17 0x13d020104014201400139012e0222020b]⟩,⟨2,0x2bdf9722af308777d9e8a,0x1101001210001,[.raw 2 0x177ddfd 22 0x1420140013e0132012b02230c013e01350134020108]⟩,⟨2,0x12244f565ca798b218f3e,0x121001010011,[.raw 2 0x377ddf5 34 0x133023c3c0a3a018235283401aa320f300f2e2d2b0528042706180c160a10028e1b]⟩,⟨2,0x63dd8ade6b43ac0851eb6,0x20110101100,[.raw 2 0x3fd775f 35 0x13e01350134060a410f3e0f3c0a365a331e32232e192b0a23021904160813100e6e1b]⟩,⟨2,0x391de8bfb7e11e287c9ac,0x1101001210011,[.raw 2 0x177ddf5 29 0x1442053e053c0a32052e052b322302190413040e1e15013e0135013406]⟩,⟨2,0x3eb06304f55379ebd474,0x10210100100,[.raw 2 0x3df77df 29 0x135025f422d3e233c28342332192e232b0127081a02190a1202115f19]⟩,⟨2,0x22b19b1a0f8a5867e3dfc,0x110110201100,[.raw 2 0x35d7f5f 23 0x13f023e013c02350134012c020d01420132012b022308]⟩,⟨2,0x198bc44cd165b23612d94,0x10110201110,[.raw 2 0x3dd7f57 22 0x13e0135013402010801420140013e0132012b02230c]⟩,⟨2,0x142f0f04cca44affb15cc,0x1001001210011,[.raw 2 0x1f7ddf5 23 0x1420132012b022308013f023e013c02350134012c020d]⟩,⟨2,0x62530654a2179cb45648,0x1101110200,[.raw 2 0x3f5d5ff 12 0x13a02370134013208013c02]⟩,⟨2,0x556caf6d6d9407b40cc6,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13702013c02]⟩,⟨2,0x306d7476cb6519a96a3bc,0x2001101110000,[.raw 2 0x3f5d5ff 10 0x1370132012b06013c02]⟩,⟨2,0xc3cb9dfe92d276a4a3fc,0x101101210000,[.raw 2 0x375ddff 21 0x13702053c053905320a23021f0219041602100f11]⟩,⟨2,0x1c12f3ffa5599f74c334a,0x2110010001111,[.raw 2 0x35f7f55 10 0x13c0201370132012b06]⟩,⟨2,0x7a9db2786ae4bf8eaba4,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201380137013206]⟩,⟨2,0x3255e3912bdea08a3e9f8,0x1210010001111,[.raw 2 0x1df7f55 6 0x13c02013702]⟩,⟨2,0x47b2a8ac197cfcd5d07fe,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d02013e013701340132012b0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12157.length) := [(0x23980453572c7edd623534,3,24),(0xb2ae31d4459fce3b2864,3,38),(0xe32e1bc90128e1223ca68,13,63),(0xfe7b9b309f63e0e97aee0,18,35),(0x115f72e520ccee6d276fd4,18,59),(0x5f082d088de1cbc156006,19,66),(0x28e19a97a69b9c5867a48,24,35),(0x131cae4b5238a5653f08ea,24,50),(0x176a4ccef9bd6e02477c86,24,52),(0xf41725f443a6ae09a0e4,25,26),(0xb5ed2fa9610f1c77d02c,25,49),(0x829cde57572f9274a4334,25,50),(0xb927692995a92778c9656,25,52),(0x13f5d81254f2fd5827b078,25,54),(0x5deeddaed7d580da67642,25,61),(0x556128131bd83570b695a,25,66),(0xb025cf464101aee152882,26,63),(0x2094aa05260907a2a05090,27,35),(0x1241dbb0edf2bb48a8600,28,62),(0x14c99c019792023b0b5bb6,29,57),(0x3a780f85281fca9f276e8,29,62),(0x1a1a6f748b3e7404fe0a1a,29,63),(0xe6004533a2304b9bf4d80,30,50),(0x199145e60989828d3afce,30,53),(0x2b639bcd53d87a30906054,31,35),(0xf78a7aeaf0f5e695a36a6,31,52),(0xfbd2e23596be953e164ee,31,55),(0xafc79392a43568f9a6034,31,65),(0x174e08648857ba5045c204,32,62),(0x28dcb8c166c91f343874a,35,40),(0x134d621d67ce801a90b7c0,35,64),(0x603718879a0be4810f98a6,36,51),(0x50c23db24262de498ecdf6,36,59),(0xbe8f5ce69aeaaf6a7eb6,38,50),(0xb664ec6cbf4d9ca625c5,38,62),(0xa254d83b83f71344323,39,39),(0xf721e524c2da920822af,39,51),(0x42d979b825ebfc29f1d45,39,52),(0x14ed389df0ad6183292e7,39,53),(0x14706e6be3886d96a3fdd,39,55),(0x16979ed4f65162fc3f5bb,39,58),(0x57d227154b553dae8663,39,59),(0x1c0f2e5525d74206534,39,64),(0x4312ae202b1d39020ad32,39,66),(0x1543eddd2bb6f207b98e,40,52),(0x108d1e6d779d7f4702a78,40,63),(0x1aa4a5175e679f1b79e5e,41,50),(0x7999ccbb76c84494f26d,41,52),(0x1d7b2d6c5d11334b4dcc,42,52),(0x272ae0012332e06da9077d,44,50),(0x7987c54867a44168b8c44,44,64),(0x2640ea5760c8bd9d16a71,44,66),(0x1957ce6638df858d8e759e,46,48),(0x273e72d6ad5df2ec3d0a24,48,53),(0x24c7a829232023f9dcd25,49,55),(0x10b0080bf36fa55b5581be,49,61),(0x23720d1b11e3c634c27c77,49,65),(0xba3e9c9905a8e1a7992a8,49,66),(0x1425f1c4f268530791f942,52,64),(0x3b16d59ad1d9fbf33000a9,53,53),(0x37bf89538b20dca70bf3f2,53,62),(0x2ba90fabba1ae76c5072e3,53,63),(0x1399274980684c3d1f6c3a,54,62),(0x132785320e72eaeb919ec2,54,63),(0x14144794040c1b6ae481be,57,57),(0x143b7e978e2ac8fb9a3e71,57,59),(0x12da9b603326f4d747caf2,59,64),(0x3a6e745142950dd98a53fe,60,60),(0x59cfe201578b65615fc42,60,64),(0x1c83521b0ded82173fdf12,66,66)]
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
theorem conclusion : AffineWireTree.Solves t12157 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12157

namespace W113Vega13.C00.N12158
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12158.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1aa77,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,64815,0x1000100111200,[.raw 2 0x1fdf57f 15 0x13202013f013a0137012d0202020b]⟩,⟨2,0x1d997,0x1001010121110,[.raw 2 0x1f77757 10 0x13d0201040139020b04]⟩,⟨2,0x2868b,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013d02]⟩,⟨2,0x3b909,0x20110101100,[.raw 2 0x3fd775f 31 0x14201370130060542053e053c053a1e330a320a2e052b02190413040e2317]⟩,⟨2,3747,0x110211001011,[.raw 2 0x35f5f75 12 0x13f022404013a0137013206]⟩,⟨2,78827,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13702013c02]⟩,⟨2,6802,0x2001101110000,[.raw 2 0x3f5d5ff 10 0x1370132012b06013c02]⟩,⟨2,26020,0x110012000111,[.raw 2 0x35f7fd5 14 0x12d02013e013701340132012b0a]⟩,⟨2,82052,0x2110010001111,[.raw 2 0x35f7f55 10 0x13c0201370132012b06]⟩,⟨2,43375,0x1001102110000,[.raw 2 0x1f5f5ff 17 0x1370132012b06013f013c0134012c0209]⟩,⟨2,35107,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13e013701340132012b0a012d02]⟩,⟨2,10148,0x1001010100112,[.raw 2 0x1f777d7 8 0x13102013b022404]⟩,⟨2,9201,0x1121001010011,[.raw 2 0x177ddf5 31 0x542053e053c053a1e330a320a2e052b02190413040e231701420137013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12158.length) := [(1262,0,0),(2470,0,1),(2727,0,2),(2638,0,3),(2660,0,4),(2766,0,5),(2704,0,6),(2605,0,7),(2684,0,8),(2646,0,9),(2618,0,10),(2689,0,11),(2617,0,12),(1947,1,1),(3103,1,2),(2674,1,3),(2228,1,4),(2328,1,5),(1794,1,6),(2729,1,7),(3156,1,8),(2594,1,9),(2612,1,10),(3115,1,11),(3359,1,12),(72044,1,39),(0x3bc28,1,49),(0x161201,1,64),(1212,2,2),(2665,2,3),(2853,2,4),(2269,2,5),(2695,2,6),(2796,2,7),(2541,2,8),(2907,2,9),(2377,2,10),(2150,2,11),(3230,2,12),(1330,3,3),(2596,3,4),(2620,3,5),(2684,3,6),(2665,3,7),(2658,3,8),(2644,3,9),(2664,3,10),(2659,3,11),(2639,3,12),(33376,3,40),(1299,4,4),(2762,4,5),(2748,4,6),(2569,4,7),(2526,4,8),(2610,4,9),(2678,4,10),(2983,4,11),(2409,4,12),(1607,5,5),(2966,5,6),(2800,5,7),(2562,5,8),(2714,5,9),(2481,5,10),(2240,5,11),(1965,5,12),(1538,6,6),(2649,6,7),(2336,6,8),(2670,6,9),(2664,6,10),(2683,6,11),(2069,6,12),(1451,7,7),(2642,7,8),(2863,7,9),(2295,7,10),(2616,7,11),(2616,7,12),(1432,8,8),(2504,8,9),(2833,8,10),(2686,8,11),(2761,8,12),(1451,9,9),(2330,9,10),(2711,9,11),(2663,9,12),(1584,10,10),(2697,10,11),(2661,10,12),(1031,11,11),(3220,11,12),(1747,12,12),(0x42344,13,63),(0x2abd7,14,63),(0x371ae,15,62),(95874,16,50),(0x595cf,16,52),(0x5b093,23,50),(37042,23,62),(0xfe7cb,24,35),(0x54494,24,50),(0x39736,24,52),(0x2199c,24,66),(96313,25,35),(0x207cc,25,61),(54669,25,62),(78278,27,52),(0x21e6a,28,63),(450,29,63),(0x2a7a2,30,50),(0x1e71d,30,52),(0x101c67,31,35),(0x72759,31,50),(47864,31,52),(94517,31,66),(0x4547c,32,62),(0x9d136,34,55),(0x12ec45,35,48),(0x141225,35,54),(14891,35,57),(0xddb03,36,48),(38571,36,50),(0x27d1e1,36,51),(0x164f48,36,53),(0x14d853,36,59),(0x38995,36,61),(0xbd25e,36,66),(0x61df9,37,52),(18773,38,63),(26462,39,44),(18125,39,48),(1749,39,51),(18995,39,53),(48772,39,55),(10421,39,61),(0xd3e24,44,50),(0x1881b,44,62),(54695,44,64),(0x39447,46,50),(0x117444,47,55),(55439,48,55),(0x2c20c,48,64),(0xeea75,49,55),(0x25c2f,49,61),(0x869d4,49,65),(0x19c9ca,49,66),(25659,50,64),(0x5b900,50,66),(0x62c12,52,53),(0x3099f,52,64),(0xacffb,53,55),(0x3cfea,54,62),(0x6ebc1,55,55),(0x3a802,55,64),(97633,57,62),(0x42c45,59,64),(0x2dbb5,62,64),(0x159156,62,66),(0x10a596,64,66)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(88439,![0,1,2,0,1,-1,1,3,-1,1,-4,2,1]),(716,![20,-11,-7,0,-18,22,-25,40,22,16,-23,-23,-25]),(1010,![4,3,-28,0,21,-10,17,3,-10,12,-8,-40,17]),(942,![2,-2,16,0,9,-13,13,23,-26,33,-40,-17,26]),(517,![3,-26,-4,0,16,-40,12,-25,-14,-8,26,3,29]),(1639,![3,-40,-13,0,10,20,27,0,-13,2,-2,-15,-30])]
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
theorem conclusion : AffineWireTree.Solves t12158 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12158

namespace W113Vega13.C00.N12159
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12159.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5b51110,0x1001010121100,[.raw 2 0x1f7775f 8 0x13d020133022404]⟩,⟨2,0x1f45b0b,0x1001010121110,[.raw 2 0x1f77757 17 0x13d0201040140013e013901330224020b]⟩,⟨2,0x69fec12,0x1000200111100,[.raw 2 0x1fff55f 12 0x13202013f013a0137022408]⟩,⟨2,0x21b4300,0x1000100211100,[.raw 2 0x1fdfd5f 40 0x1320208cc3f02933702933501fa3302932d1d2a0b2907b623078422461e0a1d461c01b4190ea11b]⟩,⟨2,0x432b361,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013f013a012c06]⟩,⟨2,0x4bce03c,0x110101020001,[.raw 2 0x35ddffd 17 0x140013e013901330224020b013d020104]⟩,⟨2,0x39205e2,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013d02]⟩,⟨2,0xca129a4,0x20110101100,[.raw 2 0x3fd775f 31 0x13f0135013206053e053c053a1e330f320a2e0a2b0a230413040e020d2817]⟩,⟨2,0x24f9fb3,0x20110101110,[.raw 2 0x3fd7757 20 0x13e013501340201080140013e01330132012b0a]⟩,⟨2,0x9a8c67,0x20110100110,[.raw 2 0x3fd77d7 33 0x1350201040f3e0f3c503b0a360a332832232e192b0a23021904160812100e6e1b]⟩,⟨2,0x44ec2f5,0x2110010001111,[.raw 2 0x35f7f55 10 0x13c0201370132012b06]⟩,⟨2,0x2ea3163,0x1001102110000,[.raw 2 0x1f5f5ff 17 0x1370132012b06013f013c0134012c0209]⟩,⟨2,0xc3ce81,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13f01370232012b08012d02]⟩,⟨2,0x53b2695,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13702013c02]⟩,⟨2,0x127de0d,0x101101210000,[.raw 2 0x375ddff 21 0x13702053c053905320a23021f0219041602100f11]⟩,⟨2,0xa3ab7a,0x1121001011001,[.raw 2 0x177dd7d 33 0xf3e0f3c503b0a360a332832232e192b0a23021904160812100e6e1b0135020104]⟩,⟨2,0x25cca2,0x1121001011011,[.raw 2 0x177dd75 29 0x283f053e233c5f334b32192e232b0127081a02190a1202115f19013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12159.length) := [(68124,0,0),(0x21714,0,1),(0x218a7,0,2),(0x21754,0,3),(0x21471,0,4),(0x2177c,0,5),(0x217a2,0,6),(0x217fa,0,7),(0x2185e,0,8),(0x21833,0,9),(0x2179d,0,10),(0x2176b,0,11),(0x2177d,0,12),(68513,1,1),(0x2173d,1,2),(0x2172c,1,3),(0x21727,1,4),(0x2171f,1,5),(0x21714,1,6),(0x2173a,1,7),(0x21709,1,8),(0x21741,1,9),(0x2170d,1,10),(0x2170f,1,11),(0x2173f,1,12),(0xa8057cc,1,19),(0x1356bfc7,1,46),(0x5014888a,1,60),(68617,2,2),(0x21735,2,3),(0x218f8,2,4),(0x216fa,2,5),(0x218e1,2,6),(0x21939,2,7),(0x21600,2,8),(0x218e4,2,9),(0x21242,2,10),(0x21618,2,11),(0x2170c,2,12),(68501,3,3),(0x2172d,3,4),(0x2173b,3,5),(0x21734,3,6),(0x2173c,3,7),(0x21719,3,8),(0x2170f,3,9),(0x21711,3,10),(0x21713,3,11),(0x21733,3,12),(0x18743868,3,23),(0x288dd9b1,3,48),(0x82f0a3c8,3,64),(68275,4,4),(0x214f5,4,5),(0x217af,4,6),(0x21779,4,7),(0x21659,4,8),(0x217ec,4,9),(0x2182a,4,10),(0x21836,4,11),(0x21b30,4,12),(68638,5,5),(0x2141d,5,6),(0x216e0,5,7),(0x21880,5,8),(0x2159d,5,9),(0x219eb,5,10),(0x2184d,5,11),(0x21693,5,12),(68371,6,6),(0x21898,6,7),(0x21489,6,8),(0x21747,6,9),(0x21617,6,10),(0x218eb,6,11),(0x21c63,6,12),(68564,7,7),(0x2163c,7,8),(0x21841,7,9),(0x213d5,7,10),(0x21815,7,11),(0x2175b,7,12),(0x215b8d38,7,52),(68645,8,8),(0x21589,8,9),(0x2197b,8,10),(0x217bd,8,11),(0x2159d,8,12),(68639,9,9),(0x214a6,9,10),(0x217de,9,11),(0x218ee,9,12),(69162,10,10),(0x214f6,10,11),(0x2126a,10,12),(0x3ed8d0f8,10,65),(68302,11,11),(0x2153e,11,12),(68362,12,12),(0x2b40f52,13,62),(0x113e54ff,13,63),(0x145d66f,14,62),(0xb664f05,15,50),(0xb09609b,15,62),(0xc71c2ec,15,65),(0x2763a638,16,50),(0x1a4e23c6,16,52),(0x83f856d,18,50),(0x36205d2,18,53),(0x142e89b0,23,50),(0x4fd7d22,23,52),(0x62f1f84f,24,35),(0x14de0556,24,50),(0x538355d,25,35),(0x1109d3d,25,55),(0x126e681a,25,61),(0x104352f3,25,62),(0x2303cf,26,39),(0x9f8b586,26,65),(0x2ef00ae,27,50),(0x4eb52a8,27,52),(0x3e0476b,30,35),(0x2669f25,30,65),(0x2f0cffe9,31,35),(0x9ae4aba,31,50),(0x1562d42,31,63),(0x918d255,32,65),(0x73e7b67,33,62),(0x11bc25c,34,39),(0x11d2f393,34,52),(0x93324d53,34,55),(0x628c4b8e,35,36),(0x6ef9d4c4,35,49),(0x86737807,36,50),(0xdea7e02d,36,51),(0x291d416f,36,52),(0x6a8cf872,36,53),(0x19c73638,36,61),(0x15ddbee,39,44),(0x3867b26,39,48),(0x580f71,39,51),(0x5abed35,39,55),(0xfff2f9,39,61),(0x13e1772,42,52),(0x32489acc,47,55),(0x18303816,48,55),(0x39cab668,49,53),(0x6490a46,52,53),(0x27a4a510,52,55),(0xfffbe35,53,65),(0x31e02254,55,55),(0x12406655,55,57),(0x18149268,60,62),(0xad63ed3,64,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6cf4c,![3,0,-11,0,4,-4,14,4,-4,29,-15,-40,8]),(0xb6695,![6,0,-23,0,-3,15,-20,-25,15,-14,40,-9,-26]),(0x3fd6b,![22,0,2,0,0,-19,-40,4,-16,-14,15,15,37]),(0x11b5dfb,![1,0,1,0,0,4,-2,4,-1,-1,-3,1,-2]),(0x1381a5e,![1,0,0,0,-1,1,-3,-2,2,-4,4,4,-4]),(0x7475c,![30,0,-24,0,40,5,9,-15,-8,-6,-11,-18,-25]),(0x59bb2,![1,0,19,0,-13,5,-5,37,5,30,-40,-11,-5]),(24517,![10,0,-6,0,40,-29,23,-11,-29,21,-17,-27,23]),(0x874e8,![3,0,-6,0,2,-3,1,-40,-2,-22,34,16,1]),(0x154721,![12,0,-19,0,2,23,-13,5,22,-11,3,-8,-40]),(0xf2784,![22,0,-17,0,40,-17,25,-25,-8,15,-16,-31,-8])]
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
theorem conclusion : AffineWireTree.Solves t12159 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12159

namespace W113Vega13.C00.N12161
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12161.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,87458,0x1100100111200,[.raw 2 0x17df57f 14 0x13c0137013206013f013a012d06]⟩,⟨2,0x1fd1d,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201380137012d06]⟩,⟨2,95214,0x1001010121110,[.raw 2 0x1f77757 12 0x13d020104013c0139013706]⟩,⟨2,8719,0x1001010121100,[.raw 2 0x1f7775f 8 0x13d020133022404]⟩,⟨2,0x3a87d,0x20110101100,[.raw 2 0x3fd775f 12 0x13f013c0135060133020c04]⟩,⟨2,0x1a898,0x1101110002,[.raw 2 0x3f5d5ff 27 0x193f053b1e390f3705362331052c0a22041f021d04123217013c02]⟩,⟨2,7466,0x1101110200,[.raw 2 0x3f5d5ff 10 0x13f013a012c06013c02]⟩,⟨2,83171,0x2001101110000,[.raw 2 0x3f5d5ff 10 0x1370132012b06013c02]⟩,⟨2,20211,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13f020c04012d02]⟩,⟨2,20004,0x2101111000,[.raw 2 0x3fdd57f 10 0x13f02013c013a013706]⟩,⟨2,43137,0x111211000011,[.raw 2 0x3575ff5 12 0x13c02370130012b08013202]⟩,⟨2,0x1b2cc,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013d02]⟩,⟨2,4324,0x2111011000011,[.raw 2 0x3575ff5 10 0x13c0137012b06013202]⟩,⟨2,20510,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,15007,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013f020c04]⟩,⟨2,4700,0x1121001010011,[.raw 2 0x177ddf5 12 0x133020c04013f013c013506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12161.length) := [(2356,0,0),(4121,0,1),(2955,0,2),(3941,0,3),(4373,0,4),(3418,0,5),(3772,0,6),(3131,0,7),(4054,0,8),(3764,0,9),(5070,0,10),(3772,0,11),(3606,0,12),(1479,1,1),(5076,1,2),(3994,1,3),(3712,1,4),(4591,1,5),(3559,1,6),(4326,1,7),(3501,1,8),(3897,1,9),(3373,1,10),(3335,1,11),(3859,1,12),(0x1e913,1,49),(0x612b8,1,54),(30254,1,55),(0xe7d73,1,60),(2303,2,2),(3980,2,3),(4294,2,4),(3006,2,5),(5151,2,6),(4388,2,7),(4156,2,8),(4483,2,9),(2585,2,10),(4011,2,11),(5245,2,12),(1982,3,3),(3938,3,4),(3946,3,5),(3951,3,6),(3964,3,7),(3958,3,8),(4003,3,9),(4001,3,10),(3985,3,11),(3981,3,12),(0xcafd7,3,44),(0x48eb8,3,54),(32191,3,61),(1724,4,4),(4595,4,5),(3728,4,6),(3536,4,7),(4450,4,8),(3703,4,9),(4189,4,10),(4831,4,11),(2745,4,12),(1640,5,5),(4601,5,6),(3654,5,7),(3692,5,8),(4248,5,9),(4184,5,10),(4404,5,11),(5076,5,12),(1713,6,6),(5225,6,7),(4044,6,8),(3981,6,9),(2786,6,10),(2938,6,11),(4013,6,12),(2519,7,7),(3190,7,8),(4793,7,9),(3063,7,10),(3519,7,11),(4737,7,12),(1755,8,8),(3779,8,9),(4134,8,10),(4100,8,11),(4425,8,12),(2130,9,9),(3322,9,10),(3416,9,11),(4038,9,12),(2892,10,10),(3712,10,11),(3076,10,12),(2208,11,11),(4860,11,12),(0x4c6e6,11,46),(0x198097,11,50),(0x38da8,11,54),(0xea42c,11,60),(1461,12,12),(0x877c3,15,63),(0x1b606,17,63),(75958,18,51),(0x1e98b,18,53),(0x1e6c2,18,59),(67860,18,61),(0x20273,18,62),(0x411dd,19,63),(5012,21,63),(0x534f1,23,63),(0x106d71,24,35),(0x298a0,24,63),(0x271dc,25,55),(0x2cca5,25,60),(403,26,39),(68300,28,63),(93023,31,34),(21064,31,48),(47368,31,62),(11834,32,63),(33619,33,63),(0xd8882,34,36),(42906,34,39),(0x104a1b,34,55),(0x338c7c,35,48),(0x34f3f,35,49),(0x84fc8,35,50),(0x5b553,35,53),(0x14d708,35,54),(0x184565,35,55),(0x17198c,35,60),(0x132b3b,36,48),(0x4b5977,36,50),(0x2e1c41,36,51),(0x2147fb,36,53),(0x18d909,36,59),(1270,39,48),(32467,39,50),(194,39,51),(34907,39,55),(6956,39,59),(747,39,61),(77154,39,62),(69322,46,59),(0x79ad9,46,60),(0x640d0,47,62),(0x58a94,49,61),(0x5c36a,49,62),(0x325cb,49,63),(0x67bfc,50,50),(0x3f86b,50,54),(0x7ee78,50,55),(0xa6923,50,63),(69088,54,61),(0xbcd52,60,60),(0x1701bb,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(690,![4,-22,1,0,15,-18,22,-35,-40,5,12,0,23]),(74,![1,-2,-16,0,5,22,-24,24,-31,40,-12,0,17]),(807,![12,-27,23,0,-30,35,-15,7,0,-6,2,9,-40]),(474,![27,-2,-25,0,10,-13,-9,-40,7,-12,39,6,-21]),(531,![12,11,-12,0,-19,-13,17,23,-12,15,15,-40,-21]),(341,![9,-24,-40,0,-9,32,-28,0,-6,-10,40,13,-17]),(947,![20,-17,-20,0,40,-27,8,-19,-21,-6,4,7,20]),(1588,![5,33,-20,0,-18,-24,40,-20,10,10,24,29,-30])]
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
theorem conclusion : AffineWireTree.Solves t12161 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12161

namespace W113Vega13.C00.N12163
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12163.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x30d5551c6e9100b9ef3602,0x110101020001,[.raw 2 0x35ddffd 17 0x13f013b013901370224020b013d020104]⟩,⟨2,0x631aa805cd9d778d556542,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013d02]⟩,⟨2,0x3f0ab9586466c7f4ccf934,0x110101010002,[.raw 2 0x35dddff 17 0x13f013b013901370224020b0131020304]⟩,⟨2,0x1da5f851b419179d77d592,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xd7b75c8e3d697c277e7e7c,0x1000100111200,[.raw 2 0x1fdf57f 25 0x132020a40143d0f3b053a0535193314312d2d01270c1b5015]⟩,⟨2,0xc06e6440ee8ad9a988ca,0x1001010121100,[.raw 2 0x1f7775f 8 0x13d020133022404]⟩,⟨2,0x5180e8197af9643419b2da,0x1001010121110,[.raw 2 0x1f77757 17 0x13d020104013f013b013901370224020b]⟩,⟨2,0xe9ebcb58d811f8679aa0da,0x20110101100,[.raw 2 0x3fd775f 31 0x1350203040540193f0f3b053632332832052e142b012702190613040d3c19]⟩,⟨2,0x1eb54a732417d1dde40130,0x10110201110,[.raw 2 0x3dd7f57 20 0x13502030201060140013f01370132012b02230c]⟩,⟨2,0x1efcbb0e7b231338fd3536,0x1101001210001,[.raw 2 0x177ddfd 20 0x140013f01370132012b02230c01350203020106]⟩,⟨2,0x37fce746dea826bc2368da,0x1101001210011,[.raw 2 0x177ddf5 20 0x140013f01370132012b022302010e0135020304]⟩,⟨2,0x4f48eb20546d10b0c23492,0x1001001211001,[.raw 2 0x1f7dd7d 16 0x1400132012b0223080135020b020106]⟩,⟨2,0x39e1d224270ef4dd7a4d0a,0x121001010011,[.raw 2 0x377ddf5 24 0x13302193c19384b3519346432192b032802270a10019613]⟩,⟨2,0x23edfe099ef9f4fc6d01d6,0x1000100211100,[.raw 2 0x1fdfd5f 14 0x1320201370130012b0223020b0a]⟩,⟨2,0x2f64728d794d33d8ec4c12,0x1101111200,[.raw 2 0x3f5d57f 12 0x13802370134013208013f02]⟩,⟨2,0xf0494bbb55e2fc5d69e3c,0x2001101110000,[.raw 2 0x3f5d5ff 10 0x1370132012b06013c02]⟩,⟨2,0x2ef59fc0b087a52ea68ba,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13702013c02]⟩,⟨2,0x8546df6a605152cd279fc,0x101101210000,[.raw 2 0x375ddff 21 0x13702053c053905320a23021f0219041602100f11]⟩,⟨2,0x4e3c4f2df0380ef22ffc2e,0x2110010000111,[.raw 2 0x35f7fd5 12 0x13f0201370132012b020308]⟩,⟨2,0x11b30822d92504e48e58e6,0x1110010000211,[.raw 2 0x15f7ff5 12 0x13f02013802370134013208]⟩,⟨2,0x1cc292207592249ac92bfc,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13f020137020304]⟩,⟨2,0x57097ac81e04b10c4fe40,0x1010010201111,[.raw 2 0x1df7f55 21 0x53c053905320a23021f0219041602100f11013702]⟩,⟨2,0x15d1695f7b5dd5604f37f8,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201370132012b020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12163.length) := [(0xd5c5a0e9e856de834fd8ec,1,29),(0x5fed1339965085e1940c68,1,31),(0x89bb480ea8b41d453f69ce,1,39),(0x1e1b3dde514f88f52781b28,3,15),(0x406a0b47f542bcc495b7c2c,3,30),(0x3c91b84fb72eb2c3b62038,3,40),(0x4a78f7ba300f8cbeef3cd94,3,53),(0x2f5509e73deaf3ce994f48,13,62),(0xa12a25c2d423c6194f0fb6,14,62),(0x398e7c6be3795113ac5866,14,63),(0x12d7fdab6115d12cedf7940,15,35),(0x803b691930333c876c9dcc,15,50),(0xc63c64818951eea7206d22,16,50),(0x436ef2232b2f50f8447850,16,53),(0x569e7edd59f31da1b6c576,17,50),(0x42526b23faacae31e8bcfa,17,62),(0x108be3e76a39abfe9250ac6,17,64),(0x5717569783e19aa3ae52b8,18,62),(0x1adf05aa52d5d0d2b6c8d26,21,64),(0x1f7039d1d1fa0ed38cec40c,24,35),(0x1e7bb034cef0ca7625e168c,24,50),(0x26a8c23a7554372704ab90,25,25),(0xe1646b2ebccb032f95a00,25,26),(0x41b261e031f10c7dc3cb38,25,49),(0x13dbbffa7110b4130aaafc6,25,50),(0x267f66c661f3fe3e9cab458,25,61),(0x1526391a8c676340c3cf6ea,25,62),(0x162a6af1224a0c37d270160,25,64),(0xac8595cad74caac442e2d2,26,62),(0x584c689b063235b4dece48,29,29),(0x48af972fe305f80d7b4640,29,64),(0xea051519980ad3b0dd66a8,30,34),(0x10f2363769074742039c85c,30,50),(0x462cb3068976fb9716866c,30,55),(0x3a46bd80ec9ff04aaccd3d8,31,35),(0x3ae321a9b8fe121ebdfc60,31,50),(0xb19d8570a9e6fd8f0c9d5c,32,64),(0x15845dc6b1a3beebf08dd34,34,53),(0x9a98a45597fe43f1cbbc0,35,40),(0x51dcd8e6379719de0cf18a,35,42),(0x635546d290c5eea7b3a8f08,35,54),(0x25376209bd38d5c8b996a80,35,63),(0xa85ddbaf86c4443bfa2c4fa,36,51),(0x2a6ba50e5881fbcf63910d,38,64),(0x9ba3aa9b5a0e26335326,39,39),(0x2453a3840ace89e2c02ad,39,48),(0x1b56c29c21dff3275e41c3,39,50),(0x14d3a7c201e281f6dc545c,39,51),(0x2457f6b48b5dd557f836ac,39,53),(0x5083a7531d50469d8ee32c,39,55),(0x34fa4bcdef2bcfda31be89,39,58),(0x151646299d5efb01593ed4,39,61),(0x74875e62f419edd72f3934,39,62),(0x1b1ce5654d0a4ce1017fe5,39,63),(0x542b7868b187dc53b3a3cf,43,43),(0x13891716068c96f75efe12f,43,58),(0x105c53206c71a92399f2223,43,59),(0x7430beb2ed9499736f7a7f,44,50),(0x1ac3927afb710493deae55,46,57),(0xafbc2db6199e39f9ce6419,46,63),(0x1b01944cfcbf6f680a263f9,49,51),(0x11a44175b9a3434e07fe9e,49,61),(0x87ceccef4d518a6a617b36,50,50),(0xa152ee4b07b8a75e588a7e,51,64),(0x468f74c364be59c6898e5d2,53,53),(0xea8e4e20e3a2ea3339dd7f,55,55),(0x2a76c7cea6338eba5d54a6c,57,57),(0x601195c6ad69e23c8846aa,59,63),(0x381f2947ebf37c5e9594a67,60,63)]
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
theorem conclusion : AffineWireTree.Solves t12163 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12163

namespace W113Vega13.C00.N12166
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12166.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x381fb12,0x1000100111200,[.raw 2 0x1fdf57f 19 0x132020a42053e05370220021b0219040e140f]⟩,⟨2,0x22b07f5,0x1001010120001,[.raw 2 0x1f777fd 16 0x136020142014101370134012e02010c]⟩,⟨2,0x59753bc,0x1000100110200,[.raw 2 0x1fdf5ff 28 0x141023c42323b1e3401270a1f0a1e0a1b081a0c190c110a0e018717]⟩,⟨2,0x47eae60,0x1000100120100,[.raw 2 0x1fdf7df 10 0x1410201330207020306]⟩,⟨2,0xab5ca16,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,0x3f82936,0x110101020001,[.raw 2 0x35ddffd 10 0x139020b04013d020104]⟩,⟨2,0x3abf040,0x20110100100,[.raw 2 0x3fd77df 12 0x1350201330131012e020308]⟩,⟨2,0x3b2592d,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013d02]⟩,⟨2,0x1badf8f,0x1001010121001,[.raw 2 0x1f7777d 18 0x13602030401420141013e0137012e02010c]⟩,⟨2,0x3a534c7,0x1001010121110,[.raw 2 0x1f77757 10 0x13d0201040139020b04]⟩,⟨2,0x11373e7,0x111211000011,[.raw 2 0x3575ff5 12 0x1370130012b020b08013202]⟩,⟨2,0xca34e5,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13702013c02]⟩,⟨2,0x13c4d5f,0x201101111000,[.raw 2 0x3f5d57f 8 0x137020304013f02]⟩,⟨2,0x2b1e7e1,0x2110010001111,[.raw 2 0x35f7f55 10 0x13c0201370132012b06]⟩,⟨2,0x66f6699,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1370132012b060134020b04]⟩,⟨2,0x7e8c0c,0x1010010201111,[.raw 2 0x1df7f55 21 0x53c053905320a23021f0219041602100f11013702]⟩,⟨2,0x2a83294,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13f020137020304]⟩,⟨2,0x83c58c,0x1121001010011,[.raw 2 0x177ddf5 12 0x1330131012e060135020304]⟩,⟨2,0x85aafd,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201370132012b020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12166.length) := [(0x9cc30,0,0),(0x1397a1,0,1),(0x13987d,0,2),(0x139740,0,3),(0x139874,0,4),(0x1397c3,0,5),(0x139542,0,6),(0x139679,0,7),(0x139553,0,8),(0x139906,0,9),(0x13956e,0,10),(0x1399ca,0,11),(0x139851,0,12),(0x9cb96,1,1),(0x139800,1,2),(0x13971d,1,3),(0x1396e3,1,4),(0x1397de,1,5),(0x139767,1,6),(0x1397ac,1,7),(0x13979a,1,8),(0x139743,1,9),(0x1396d9,1,10),(0x13970d,1,11),(0x1395cc,1,12),(0x5ab7634,1,29),(0x39ced533,1,55),(0x2ad8944,1,65),(0x9cd7a,2,2),(0x139749,2,3),(0x13979d,2,4),(0x139876,2,5),(0x139663,2,6),(0x139704,2,7),(0x139695,2,8),(0x139962,2,9),(0x13933f,2,10),(0x1398f5,2,11),(0x139514,2,12),(0x9cb97,3,3),(0x139774,3,4),(0x139761,3,5),(0x13974e,3,6),(0x139731,3,7),(0x139746,3,8),(0x139733,3,9),(0x13973c,3,10),(0x13974c,3,11),(0x139747,3,12),(0x112d865a,3,24),(0x1811becb,3,37),(0x250b9fa,3,40),(0x4c7cb46,3,53),(0x9cc17,4,4),(0x1397e9,4,5),(0x1394da,4,6),(0x1396c5,4,7),(0x139577,4,8),(0x13984c,4,9),(0x139660,4,10),(0x1399b8,4,11),(0x139819,4,12),(0x9cb7a,5,5),(0x1396b3,5,6),(0x13966a,5,7),(0x13963b,5,8),(0x139858,5,9),(0x139605,5,10),(0x1398d9,5,11),(0x1397f6,5,12),(0x9cd64,6,6),(0x139821,6,7),(0x139ab9,6,8),(0x13951e,6,9),(0x1399d2,6,10),(0x13933a,6,11),(0x139509,6,12),(0x9cb1b,7,7),(0x13985f,7,8),(0x139688,7,9),(0x13994d,7,10),(0x139673,7,11),(0x139728,7,12),(0x9ccf4,8,8),(0x1395f3,8,9),(0x1398bf,8,10),(0x139389,8,11),(0x139649,8,12),(0x9cc72,9,9),(0x139472,9,10),(0x139a00,9,11),(0x13964e,9,12),(0x9cda6,10,10),(0x139392,10,11),(0x139931,10,12),(0x9ce16,11,11),(0x1398cd,11,12),(0x286c3cb5,11,50),(0xb8cb3a2,11,65),(0x9cc12,12,12),(0x44bad41,18,52),(0x464281c,18,64),(0x5e8d73d,18,66),(0x1397630,19,66),(0x58d908ee,24,35),(0x14cbe49d,24,50),(0x1942829,25,54),(0x1edee8c7,29,36),(0x117a9ac,29,46),(0x1d95023a,31,35),(0x202c2da,31,50),(0x407aa6,31,65),(0x3fb654,34,39),(0x367c96c0,34,52),(0x74ed83b1,34,55),(0xb32fd04e,35,36),(0x2d160a8,35,39),(0x2468688b,35,53),(0xe9d0a52f,36,50),(0x318a0c9b,36,52),(0x12d13a93,36,53),(0x370b78a9,36,55),(0x27683582,36,59),(0x7cd2c0b0,36,64),(0x789c4bf5,36,66),(0x1918951,39,44),(0x487ec4,39,45),(0x247e60b,39,48),(0x11d06eb,39,53),(0x1af823,39,54),(0x39997a7,39,55),(0x191d48b,39,62),(0x184e3ec,39,66),(0x514a84a,46,47),(0xce33c5e,46,50),(0xdc4ef0b,46,59),(0x12c9412a,47,52),(0x5c3e1a6e,47,55),(0x17c9fb2b,47,64),(0x1ed02bf2,48,48),(0x21af7ddd,48,55),(0xe296f49,48,57),(0x469d2a1,49,53),(0x2924f9a8,49,61),(0x2558cd4c,49,64),(0x80752db,50,50),(0x1011014e,50,55),(0x15aade2f,50,65),(0x141ea3db,51,63),(0x50506d6,52,53),(0x3028e2a6,52,55),(0x3864523,52,57),(0x12993c1c,54,54),(0x3e3b216f,55,55),(0x23776ad6,55,57),(0x2b10b89e,55,65),(0x11be5195,57,57),(0x5fb05be,59,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x13f91a,![7,-10,-11,0,2,14,2,40,-8,-2,-23,-15,2]),(0x19ce81,![17,-22,-6,0,-6,20,-21,-1,8,-15,17,7,-40]),(0x6d3f6,![2,-14,-40,0,14,-2,-22,2,-19,-13,31,13,40]),(0x1e228c2,![3,4,-2,0,2,-1,-2,0,2,-1,-1,-1,0]),(72856,![21,0,21,0,18,12,-32,-11,-27,24,-33,40,4])]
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
theorem conclusion : AffineWireTree.Solves t12166 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12166

namespace W113Vega13.C00.N12167
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12167.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xdd11093879c95a208e,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x14102013801370134020b08]⟩,⟨2,0xa96a014e3f611f29ce,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201380137012d06]⟩,⟨2,0x5f7b8369e81cfca0ee,0x1000100120100,[.raw 2 0x1fdf7df 10 0x1410201330207020306]⟩,⟨2,0x1f9489dd066e6e76b8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x25da3b08d295bdaca6,0x110101020001,[.raw 2 0x35ddffd 10 0x139020b04013d020104]⟩,⟨2,0x9fc2613012723f47ea,0x1001010121110,[.raw 2 0x1f77757 10 0x13d0201040139020b04]⟩,⟨2,0x10e8ccf069faf2a6a94,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013d02]⟩,⟨2,0x2af4ffbb77aa8ea0ee,0x110110201110,[.raw 2 0x35d7f57 18 0x14001370130020b02030a0142013b013106]⟩,⟨2,0xae6cf47baf162760e6,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,0xa555955b1cebdca91e,0x101101210000,[.raw 2 0x375ddff 21 0x137020542053c05390a23021f021a041602100f11]⟩,⟨2,0x20a6d885ad980fca84,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x13a01370132060134020b04]⟩,⟨2,0x14caa294e92b9dd6ba,0x1001102111000,[.raw 2 0x1f5f57f 12 0x14201380137020308012d02]⟩,⟨2,0xd534f163ccd1a81c2,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13a020137020304]⟩,⟨2,0x4e5d09c6592e1361e0,0x1110010000211,[.raw 2 0x15f7ff5 12 0x13f02013802370134013208]⟩,⟨2,0x954d2892fceb2def42,0x1001001210001,[.raw 2 0x1f7ddfd 18 0x142013b013106014001370130020b02030a]⟩,⟨2,0x4bd2a00661b5caeba,0x1101001210001,[.raw 2 0x177ddfd 18 0x142013b0131020b08014001370130020308]⟩,⟨2,0x43e8702eb57109eaee,0x1101001210011,[.raw 2 0x177ddf5 16 0x14201330131020b02030a0135020304]⟩,⟨2,0x201c7c6fc10bca2430,0x110110000112,[.raw 2 0x35d7fd7 16 0x13f01370130060142013b0131020308]⟩,⟨2,0x442eb5bb9b3798fd54,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02014201380137020308]⟩,⟨2,0x1a9424765abcc270b2,0x1121001010011,[.raw 2 0x177ddf5 12 0x1330131012e060135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12167.length) := [(0xfdd51b493596c6ac24,1,29),(0x5b1760f301a07f4b7c0,3,15),(0x4f893764e4ba2ddba,3,40),(0xa54e687fc1fe14beb4,3,41),(0xc5b01fc479e40bc45e,3,53),(0x73f760cff3f39bf6e4,15,66),(0x31d7c9cf2080b481680,16,34),(0x240accb09de366cc4a,16,50),(0x1098800bfaf32bdbd50,16,55),(0x8c3e51167e1b92e8e0,17,55),(0x26c4eac9420517d6594,18,35),(0x206939717b229dbb7a,18,55),(0x8b123c455cbfd06e8,18,59),(0x20699f3ce428618b21c,18,62),(0x1e3e243123fe0eb4e60,24,35),(0x294c731bbbd66eaf03c,24,50),(0x182ad800fd3bedd20c2,24,55),(0x3e7df51bc67787ff68,25,25),(0xd8b42c2104907a692c,29,29),(0x571c0a3976370f3ecd8,29,34),(0x1936b2f43798346f19e,29,66),(0x1262f38d4438c4525a8,31,35),(0xec0205dffe5cf7bf8c,31,50),(0x215c6f51b44bc3d61da,31,59),(0x29f44112d3b4ab67840,32,55),(0x52d4b0ba87efc63b9a4,34,46),(0x4d9aeafa2b9b3fe8fc,34,48),(0x4470964caa20a646074,34,53),(0x60d179232b606efd6ce,35,47),(0x674d3a71526efcb5874,35,63),(0xabe010b1a7b3eb14,39,39),(0x324cc2522bb3916901,39,51),(0x173ca622dcd037d4fa,39,55),(0xf374f32d86120a94d,39,58),(0x4dc02a4aa66f320cb,39,61),(0x502abbdd9bad4b4d9b,39,62),(0x743f6801fcb9520de,39,63),(0x2e089863f188837e1,40,59),(0x5103cf1a0f83b0c42,42,55),(0x114def313865f762eb6,43,51),(0x2ac962425742de95612,43,59),(0xa0a897be0a9f8fe7d,44,55),(0x7f5a684ee9bdedcd73c,47,59),(0x713b394d5c0ba5ac13,47,62),(0xc8d61b03e38c1602dc,48,53),(0x8442649613e9c93a281,48,64),(0x30e88f2aa19843d1e6b,49,49),(0x4f2c62f8821b0a9771,49,52),(0x428f6b9d18d9639ca01,49,61),(0x204c11453f7b4196cfd,49,62),(0x21f7c0fb55a1c18a730,50,50),(0xdc141da731f04fc0cc,50,53),(0x350d32804dc472f820e,50,60),(0x6051eba73294f895ce,50,66),(0xac0c480fc8e6a030902,51,63),(0x9bbf15f066e82789f35,51,66),(0x4285d6d746a05978062,53,53),(0x28e395a53b347900421,54,54),(0xf4b70340c5333cee55,54,59),(0x348725868ab41f13fd6,54,61),(0x3b188a7423b399e8568,54,66),(0x54f56ec98ad035272,55,55),(0x310dfabe0bda1143f87,55,65),(0x2617f83c36b919ac45b,57,57),(0x190188d2359fd07153c,57,59),(0xaedb1ed6790aee20b1,59,63),(0xa8811b602d046e4d81,59,66),(0x2b836e5fd0525f416cd,60,63),(0x939827d3e3b77b0458b,60,65),(0xb0d9d7ed215d7abd0d,61,63),(0x4ca2e72c426b6337a91,61,66),(0x6df3c5b093b008ba427,65,66)]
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
theorem conclusion : AffineWireTree.Solves t12167 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12167

namespace W113Vega13.C00.N12168
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12168.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xb2f7348,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x6bf34d,0x110101020001,[.raw 2 0x35ddffd 12 0x13c0139013706013d020104]⟩,⟨2,0xddf4da8,0x20110101100,[.raw 2 0x3fd775f 10 0x1350203040133020c04]⟩,⟨2,0x7cf15c3,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013d02]⟩,⟨2,0x6b885e0,0x1001010121110,[.raw 2 0x1f77757 12 0x13d020104013c0139013706]⟩,⟨2,0x179d1d9,0x2111011000011,[.raw 2 0x3575ff5 10 0x13c0137012b06013202]⟩,⟨2,0x2f54d31,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13702013c02]⟩,⟨2,0x1f153d2,0x2001101110000,[.raw 2 0x3f5d5ff 10 0x1370132012b06013c02]⟩,⟨2,0x16c0363,0x201101111000,[.raw 2 0x3f5d57f 8 0x137020304013f02]⟩,⟨2,0x2a898e9,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201370132012b020308]⟩,⟨2,0x5183b78,0x2110010000111,[.raw 2 0x35f7fd5 12 0x13f0201370132012b020308]⟩,⟨2,0x2d9fc4,0x2110010001111,[.raw 2 0x35f7f55 10 0x13c0201370132012b06]⟩,⟨2,0x1d5d5f,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x19d2578,0x1001102110000,[.raw 2 0x1f5f5ff 17 0x1370132012b060141013c0134012c0209]⟩,⟨2,0x3204bd,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1370132012b020308012d02]⟩,⟨2,0x805afa,0x110211001011,[.raw 2 0x35f5f75 12 0x141022404013a0137013206]⟩,⟨2,0x170ad2e,0x1121001011011,[.raw 2 0x177dd75 10 0x133020c020306013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12168.length) := [(0x566d6,0,0),(0xac95e,0,1),(0xac7a9,0,2),(0xacb00,0,3),(0xacc78,0,4),(0xacb6d,0,5),(0xac95c,0,6),(0xaccce,0,7),(0xaca54,0,8),(0xacaf4,0,9),(0xac9f3,0,10),(0xac8b6,0,11),(0xacab7,0,12),(0x8257c8d,1,1),(0xacd95,1,2),(0xacadc,1,3),(0xaca5e,1,4),(0xacbcf,1,5),(0xacc46,1,6),(0xacd48,1,7),(0xac90c,1,8),(0xacdd4,1,9),(0xac67d,1,10),(0xac928,1,11),(0xacc15,1,12),(0x14de7ba,1,16),(0x20858e3,1,39),(0x5679f,2,2),(0xacab5,2,3),(0xac9b1,2,4),(0xacaf9,2,5),(0xacbf7,2,6),(0xac6c9,2,7),(0xaca56,2,8),(0xac973,2,9),(0xacc7c,2,10),(0xad001,2,11),(0xacab0,2,12),(0x5656d,3,3),(0xacafe,3,4),(0xacaea,3,5),(0xacaca,3,6),(0xacab6,3,7),(0xacaf1,3,8),(0xacaca,3,9),(0xacaab,3,10),(0xacabc,3,11),(0xacac3,3,12),(0x727bf06,3,18),(0x549a2456,3,45),(0x94297fc6,3,54),(0x69f37a45,3,60),(0xd474f45,3,61),(0x567f3,4,4),(0xac76c,4,5),(0xacc8e,4,6),(0xacae4,4,7),(0xac65d,4,8),(0xaccf6,4,9),(0xac727,4,10),(0xacb46,4,11),(0xad07b,4,12),(0x5673d,5,5),(0xac76f,5,6),(0xacc3e,5,7),(0xace92,5,8),(0xac793,5,9),(0xaccc0,5,10),(0xacbcc,5,11),(0xac6e1,5,12),(0x56630,6,6),(0xac712,6,7),(0xaca43,6,8),(0xaca77,6,9),(0xacbdf,6,10),(0xace0e,6,11),(0xacd0b,6,12),(0x565c2,7,7),(0xacd97,7,8),(0xac9f6,7,9),(0xacd39,7,10),(0xac600,7,11),(0xac925,7,12),(0x56752,8,8),(0xacc25,8,9),(0xacb63,8,10),(0xac60f,8,11),(0xac4f6,8,12),(0x565a5,9,9),(0xacabb,9,10),(0xac934,9,11),(0xacd2f,9,12),(0x56591,10,10),(0xaca35,10,11),(0xac7d6,10,12),(0x56aff,11,11),(0xacbfd,11,12),(0xfb219bb,11,35),(0xa7304f9,11,52),(0x5693b,12,12),(0xf3b05ed,14,65),(0x636c561,15,65),(0xa2a4ad4,16,50),(0x27657e7,18,50),(0x534b452,21,65),(0xba156a1,22,65),(0x156aede9,23,50),(0x4f39b26d,24,35),(0x23f5059b,24,50),(0x1e6f7d3,26,65),(0x4e9ba4e,27,65),(0x7ec2ec4,28,65),(0x2b5c3bda,30,50),(0x122a9d3f,30,65),(0x1c0331da,31,35),(0x5591fdb,31,52),(0x1e2eec7,31,55),(0x16ad5779,31,64),(0x5e26fdc,32,65),(0xc19f4417,34,36),(0xc9b0b75,35,48),(0x22db8f6d,35,53),(0x3fd41c84,35,54),(0x4cfdab63,35,55),(0x18583b15,36,48),(0x504d93d6,36,50),(0x78b268d7,36,51),(0x51890ea3,36,52),(0x4ceb0dd0,36,53),(0x1665300,36,55),(0x8639a41c,36,59),(0x25ab026,39,48),(0x2ccafe,39,52),(0x5bce3a0,39,55),(0x135683,39,61),(0x370eee7,39,62),(0x3b75438d,47,55),(0xbd51008,47,62),(0x9573c56,48,55),(0x4975b20,48,62),(0x76dbc3f,48,64),(0xe4dd435,49,52),(0x20f75c20,49,55),(0xd6d6bcc,49,61),(0x379007c7,49,64),(0x129b18bf,52,54),(0x8aa1487,52,55),(0x1c8b9f9d,53,55),(0x1380fe67,55,57),(0x1f65baab,63,64)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x48afa,![24,-16,-40,0,-13,35,-28,29,25,-4,7,-40,-37]),(0x1e206,![4,-1,21,0,-2,-2,13,25,-10,11,-40,6,11]),(0x60202,![7,2,26,0,-23,26,-25,10,16,-22,-2,40,-35]),(0x3ec14,![8,-40,-11,0,-11,36,0,12,-23,14,3,-26,-20]),(87592,![17,-27,-7,0,23,0,2,-19,-28,-12,0,40,13]),(0x67ab0c0,![1,0,-1,0,1,-1,0,-4,0,-2,3,2,0]),(0xafa99,![8,1,-9,0,7,-10,-2,-40,4,-22,29,22,4]),(0xf8a3b,![3,-20,11,0,-26,28,-10,3,13,-10,12,8,-40]),(84060,![35,-40,-9,0,21,7,-17,3,-38,5,2,-7,1]),(0x4d0d4c3,![1,0,-3,0,3,0,3,-2,3,1,-2,-2,-4]),(0xd4bd21,![1,3,2,0,1,0,0,2,-1,1,-4,1,1]),(0x3daed,![6,28,17,0,8,2,-1,18,-6,7,-40,14,12]),(0xc96f0,![20,-15,-25,0,20,-9,-4,17,-14,19,-11,-40,14]),(0x29367,![4,-4,9,0,-21,40,-23,26,-33,-13,12,-7,0])]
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
theorem conclusion : AffineWireTree.Solves t12168 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12168

namespace W113Vega13.C00.N12169
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12169.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x1589dfa53a72e27a00cf304,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013c0137012b06]⟩,⟨2,0x12c53d8a10840d1cf784b2,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x181f23158be86835d43dbe8,0x110201000011,[.raw 2 0x35fdff5 22 0x13d02012a01290128012701261421141a461801af11]⟩,⟨2,0x51d47eedc3b74c3a352da4,0x111001020011,[.raw 2 0x357dff5 8 0x133020132020704]⟩,⟨2,0x80d314c187338c50409536,0x110101010002,[.raw 2 0x35dddff 12 0x13c01390137060131020304]⟩,⟨2,0xd27f8ad5ce5794dec4364,0x110101001012,[.raw 2 0x35ddf77 23 0x13d020304053b0f3605350a32052c021b041a040e1411]⟩,⟨2,0x934c53ca93cfc06b3d4612,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x132020f3d0a3b05372336053414330a3101270a230a22041f081e2319]⟩,⟨2,0x30ddaff87d548b1061f732,0x121001010011,[.raw 2 0x377ddf5 22 0x13302323c4b3519346432192b032802270a14019611]⟩,⟨2,0x2fdcd74dac1dffc136a648,0x1100100111200,[.raw 2 0x17df57f 14 0x13c0137013206013a0137013406]⟩,⟨2,0xc4cc24d7cbe465a7e394e6,0x1001010110002,[.raw 2 0x1f775ff 10 0x13602013d0203020206]⟩,⟨2,0x3dff7f78df2461ec2fd596,0x11211000011,[.raw 2 0x3d75ff5 14 0x1370130012b06013c0137013206]⟩,⟨2,0x313a9e15dfbf3efdfe5c40,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b02013c0137013206]⟩,⟨2,0x246ecd5b3f7969888f2df0,0x120101000011,[.raw 2 0x37ddff5 27 0x13d02053a23381e3505342833232e01265a23081a1618020f4b17]⟩,⟨2,0x2225ef34a6604dd3319c76,0x2111011000011,[.raw 2 0x3575ff5 10 0x13c0137012b06013202]⟩,⟨2,0x3034f7a31f3d9847d21004,0x1001010210001,[.raw 2 0x1f77dfd 25 0x136020f3d05370534053201270a230a2204210420041a1915]⟩,⟨2,0x2314ebc129040c5e2ca494,0x1001010210011,[.raw 2 0x1f77df5 31 0x1360201040f3d053c143b0f3505340f3205310f2c01270a23021214031e19]⟩,⟨2,0x12744a8aee2a2e6f7b48c0,0x1100200111100,[.raw 2 0x17ff55f 14 0x13c013701320601370130012b06]⟩,⟨2,0x1c8fbbeb14dfb9a1a616c8,0x20110100100,[.raw 2 0x3fd77df 12 0x1350201330131012e020308]⟩,⟨2,0x841069edc80ffbb1ee5072,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,0x19897a8cc6996d6c496298,0x120110100100,[.raw 2 0x37d77df 16 0x13c013701350601330132012b020308]⟩,⟨2,0x846cc2542421170fe2252a,0x20100110100,[.raw 2 0x3fdf5df 16 0x1350133013206013c0137012b020308]⟩,⟨2,0x321857d1347bf112c40d0c,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1370132012b020308012d02]⟩,⟨2,0xf66f657cea9e210cf3878,0x10101001112,[.raw 2 0x3dddf57 18 0x13d01380137013401320a013c0137013606]⟩,⟨2,0x41cc405cefee6a58e4cc16,0x110101200110,[.raw 2 0x35ddfd7 34 0x553d37354b333c321e31462c052750231021021e06150610320101aa1b0136020304]⟩,⟨2,0x5bd9dd8cf778b6a983e486,0x110101201100,[.raw 2 0x35ddf5f 31 0xf3d053c143b0f3505340f3205310f2c01270a23021214031e190136020104]⟩,⟨2,0x34f0261a6bed7c290a0c8a,0x1110010001211,[.raw 2 0x15f7f75 12 0x13c02013a02370134013208]⟩,⟨2,0x10eec8cd70cf71cf4f3b22,0x110101210000,[.raw 2 0x35dddff 19 0x13701350133012e02240223020d0131020304]⟩,⟨2,0x58f5ed350e5d95d45cd176,0x1001010101112,[.raw 2 0x1f77757 12 0x131020304013c0139013706]⟩,⟨2,0x2947bbd4db7094bb8302a,0x101111200,[.raw 2 0x3fdd57f 14 0x1370134013206013c013a013706]⟩,⟨2,0x6937509834c4856ef791fa,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13a020137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12169.length) := [(0xcf64474a02c02a3cf36c9c,3,38),(0x10838947a418bd25866bbe,7,40),(0x17b92c95e7d88281eda30bc,13,43),(0x376e466f4cb84a8eeb7894,13,46),(0x23d6db9f5abd4eca67cfe14,13,59),(0xe2c2e68324cd865e9c3376,13,61),(0x93ed4100955cadc1a9c760,14,14),(0x1b83accd1f8493380b5828,14,22),(0x147bb22f0029e3fa8a8d98,14,39),(0x4bf9fb91bdb8caa86df8,14,43),(0x19073f2c6e717c5c8b24f84,14,60),(0x443919a744c1ee34451160,16,16),(0x2ca6b981cb0924a9da8760,16,30),(0x6756de2d4cc04a473fbc3c,16,32),(0x4e00c9f80dc70183b3320,17,39),(0x12b609010597bba756924e,17,50),(0x7262787a2e661c578e7c0c,18,24),(0x1ec4a2cdabd7875ebef9a80,22,52),(0xd09a4d11198d9373839bb4,24,32),(0x1c4ec043a8bde11556cb20,24,39),(0x176e94bb5e92039524fb84,24,40),(0x102b7529924405a9e2b086e,24,53),(0x18d65cd10e80fda5f0b280a,24,55),(0x643f18d0832e764fa46434,25,29),(0x6ba576feb8c277ec52caea,25,59),(0x175fd7e52e0cfdcd244c348,26,35),(0x23ba77bec0324ebb55be,26,39),(0xd1f4f415501c1a75f5a14,27,39),(0x10b800d65074834b51742c8,27,53),(0x6c78069ccacc457817cbb8,29,29),(0x745fd04596e171ff75304a,29,55),(0x12f19105cd508746b4b26c,30,55),(0x8f2f86869bf353c4c5efe,30,61),(0x457f4514240130c2d3bd38,31,35),(0x5697163752fa3696dff732,31,53),(0x35d78c394ace3bcf8033b86,31,59),(0x762a7e164513f3de39ccc4c,33,61),(0x2b6d88f00b38b7ec4bf9e8,35,40),(0x8c4b091ceff73658a107e8,35,41),(0x4c8c87eb1afcb3a9674128,35,42),(0xbb8997741902a0de55b2c,38,46),(0x70e1f79be9290bc9ebb2c0,38,50),(0x27bb1adbd622bb57eea3c9,38,55),(0x144dd58ad270d83020a11c,38,59),(0x5b611edbfc55a5d730d8ca,38,61),(0x16baf0bf76fa365cc64ee,39,39),(0x49dfa87ca1ccddd24fefd5,39,44),(0x3fabff21ebc992241f7c91,39,51),(0x5b31951b1e977f73d56331,39,52),(0x6283ae649a2b201b41b41,39,55),(0x20e302b1a5bac2b1939a54,39,58),(0x6bb70f56643b858225361,39,59),(0x165a7b041d2cfe85c02fc,40,46),(0x8af87c05a9d41e97bb7b3,40,52),(0x15481833c12fe43ddcc2ae,40,53),(0x2d958bd9d29c1333e2fdd7,41,52),(0x3fc38d9a3157caebfd523b,41,55),(0x319c5171d49edb3eacb62e,41,61),(0x21252249928209e1d58499,42,52),(0xc649636ab756b8251b71e,42,53),(0x2bbd6b75d26c1f0842b1f95,53,53),(0xdd37e27a4a8a76d2ba2e95,60,60)]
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
theorem conclusion : AffineWireTree.Solves t12169 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12169

namespace W113Vega13.C00.N12172
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12172.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x25989,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x1a6cc,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,34762,0x1100100111200,[.raw 2 0x17df57f 14 0x13e0132012d06013a0137013406]⟩,⟨2,0x25f5e,0x1001010210001,[.raw 2 0x1f77dfd 14 0x13602013d0137012d022204030a]⟩,⟨2,22034,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013e012d012b06]⟩,⟨2,40643,0x110101201110,[.raw 2 0x35ddf57 14 0x13d0137012d022204030a013602]⟩,⟨2,0x22d4c,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,55752,0x110101010002,[.raw 2 0x35dddff 12 0x13e0139012d060131020304]⟩,⟨2,32700,0x2101110000,[.raw 2 0x3fdd5ff 10 0x13c02013e0138012d06]⟩,⟨2,7959,0x1201110000,[.raw 2 0x3f7d5ff 12 0x13c02013e0138012d022408]⟩,⟨2,68449,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13c020131012e012d020308]⟩,⟨2,49267,0x1102111000,[.raw 2 0x3f5f57f 12 0x13c0203040131012e012d06]⟩,⟨2,16503,0x1101210000,[.raw 2 0x3f5ddff 14 0x13c020131012e012d022202030a]⟩,⟨2,98354,0x1001010101112,[.raw 2 0x1f77757 12 0x131020304013e0139012d06]⟩,⟨2,7773,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,5423,0x1121001010011,[.raw 2 0x177ddf5 12 0x1330131012e060135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12172.length) := [(3885,0,0),(5818,0,1),(4741,0,2),(5865,0,3),(6270,0,4),(5709,0,5),(4594,0,6),(7221,0,7),(6395,0,8),(6666,0,9),(5496,0,10),(5739,0,11),(4985,0,12),(40161,1,1),(5652,1,2),(5902,1,3),(5717,1,4),(5749,1,5),(5520,1,6),(6224,1,7),(6787,1,8),(5577,1,9),(6438,1,10),(5935,1,11),(5410,1,12),(0x8d1ec,1,31),(0x2d64fa,1,35),(3167,1,39),(0x17c368,1,60),(0x2da882,1,61),(0x3f2fb,1,62),(3950,2,2),(5951,2,3),(5788,2,4),(7129,2,5),(6445,2,6),(5272,2,7),(5557,2,8),(4558,2,9),(5302,2,10),(6010,2,11),(6209,2,12),(2993,3,3),(0xbf523,3,4),(5980,3,5),(5899,3,6),(5947,3,7),(5930,3,8),(5887,3,9),(5914,3,10),(5898,3,11),(5920,3,12),(0xaed99,3,44),(0x79392,3,46),(0x13e09e,3,51),(3031,4,4),(5612,4,5),(5876,4,6),(6056,4,7),(5284,4,8),(6200,4,9),(5941,4,10),(5651,4,11),(6561,4,12),(3778,5,5),(5191,5,6),(6255,5,7),(6958,5,8),(4646,5,9),(5213,5,10),(6221,5,11),(4342,5,12),(3590,6,6),(4899,6,7),(5325,6,8),(5776,6,9),(6438,6,10),(5651,6,11),(7329,6,12),(3443,7,7),(6617,7,8),(6416,7,9),(5280,7,10),(5996,7,11),(4565,7,12),(2738,8,8),(7104,8,9),(5683,8,10),(6507,8,11),(4880,8,12),(3101,9,9),(6261,9,10),(5707,9,11),(5429,9,12),(3335,10,10),(6045,10,11),(6526,10,12),(2999,11,11),(5232,11,12),(26520,11,39),(0xf4f2c,11,61),(4272,12,12),(0x44d88,13,62),(0x1971e,15,52),(0x41327,16,35),(27898,16,60),(0x2238d,17,52),(86725,18,24),(0x41748,20,52),(43733,23,52),(0x2021e,24,31),(0x215e59,24,35),(0xe95ea,24,36),(0x42bfa,24,48),(0xabf42,24,49),(0x33116,24,52),(0xaf266,24,61),(0x18b571,24,62),(0x39f85,25,59),(6295,26,52),(0x5cce3,30,52),(15027,30,60),(0xc0dc0,30,62),(0x6c756,31,53),(0x31d9c,32,52),(13811,32,60),(0xa729b,32,62),(10628,34,39),(0xb5766,34,53),(42442,35,39),(0xc005d,35,48),(0x16beae,35,49),(0x77550,35,53),(0x6389c,35,54),(0x20acf9,36,51),(0x6282f,36,59),(32955,38,52),(33122,39,45),(5758,39,53),(62021,43,51),(0x3bd3c,43,59),(61864,45,48),(0x1174ac,45,61),(0x24b9d,46,50),(0x5f01f,46,60),(24039,46,62),(0x72ff4,49,59),(0xa8579,50,50),(0x2ef5c,51,61),(0x1c6f4c,51,62),(0x144fcf,53,60),(0x3a914,53,61),(0x6d91f,53,62),(0x5acc7,55,61),(0x9a7bb,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(777,![40,1,-13,0,27,8,0,21,4,-14,-39,-1,-13]),(519,![20,0,-27,0,27,-40,-7,-14,-10,-4,19,-21,39]),(80865,![1,1,0,0,-1,1,0,1,-4,4,-1,0,1]),(230,![8,14,-2,0,-6,10,3,6,-40,40,-12,0,13]),(59,![9,14,-40,0,-12,-13,-7,14,21,27,21,15,-28]),(544,![40,2,-9,0,6,19,-36,30,14,3,-22,-1,-35]),(618,![20,-4,-20,0,5,-23,9,13,-23,40,-11,-11,20]),(207,![20,21,6,0,40,-15,-15,-31,5,-26,-14,-36,20]),(713,![1,40,-8,0,4,4,13,-10,-1,8,-9,21,-8])]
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
theorem conclusion : AffineWireTree.Solves t12172 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12172

namespace W113Vega13.C00.N12174
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12174.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0xaf17a92cc2e4c08b32,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201380137012d06]⟩,⟨2,0x4139f92abd9b84a398,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x31e8eccdf4cad7cfb6,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x371cd59780a5aca612,0x1000200111100,[.raw 2 0x1fff55f 10 0x13202013f0207020106]⟩,⟨2,0x804fff9cb06ce5b6dc,0x1020110101100,[.raw 2 0x1fd775f 38 0x1af3f02933802de3604a63503c23406b93201af2e322b1128122701c810140e0aad19013302]⟩,⟨2,0x9f62e7b55c50939b74,0x20110101100,[.raw 2 0x3fd775f 10 0x1350203040133020c04]⟩,⟨2,0x3093f015174cc835ee,0x1001010110002,[.raw 2 0x1f775ff 14 0x13602013f0132012d020302010a]⟩,⟨2,0x54d433b9ff74729da8,0x1001010110012,[.raw 2 0x1f775f7 14 0x136020104013f0132012d020308]⟩,⟨2,0x1aa3bd0bc1a0df33ec,0x1001010111012,[.raw 2 0x1f77577 14 0x1360203020106013f0132012d06]⟩,⟨2,0x13942aef3d49a46ace,0x10101000102,[.raw 2 0x3dddfdf 16 0x13f013e0132060136020b0203020108]⟩,⟨2,0x19cb62cc8c9dfe9c7c,0x110101000102,[.raw 2 0x35ddfdf 14 0x13f0132012d0601360203020106]⟩,⟨2,0x3f71ebdfff8d0d0fa0,0x110101001102,[.raw 2 0x35ddf5f 14 0x13f0132012d0203080136020104]⟩,⟨2,0x80127a02f7618084c,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x7f84e2d5168f9d672e,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x490dcaf67c4b8901ea,0x1001010210001,[.raw 2 0x1f77dfd 14 0x13602013d0137012d022204030a]⟩,⟨2,0x431c472267d8a92020,0x1001010210011,[.raw 2 0x1f77df5 21 0x136020104013f013d0135012c0223020b0603020f]⟩,⟨2,0x5b6ba311feb49c832,0x1001010211011,[.raw 2 0x1f77d75 23 0x1360203020106013f013d0135012c0223020b0203020f]⟩,⟨2,0x28e45dce33e67998a6,0x110101200110,[.raw 2 0x35ddfd7 16 0x13d0137012d022202030a0136020304]⟩,⟨2,0x16be284cf9fe46cb92,0x110101201110,[.raw 2 0x35ddf57 14 0x13d0137012d022204030a013602]⟩,⟨2,0x262fa177e9d58fa080,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c020c020306012d02]⟩,⟨2,0x106366b74e8888762,0x101101210000,[.raw 2 0x375ddff 10 0x1370201300223020c06]⟩,⟨2,0x298791157a43b626d2,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x13a0137013206012d020304]⟩,⟨2,0x190418bca0fe7cd57a,0x1201110000,[.raw 2 0x3f7d5ff 10 0x13c020130020c020b06]⟩,⟨2,0x409d5ae5e2509f8032,0x110101010002,[.raw 2 0x35dddff 10 0x139020b040131020304]⟩,⟨2,0x83abc1051d95eb2752,0x1101211000,[.raw 2 0x3f5dd7f 12 0x13c020304012d0222020c06]⟩,⟨2,0x212a6031d66682f388,0x101101211000,[.raw 2 0x375dd7f 21 0x137020304013d01360130012d02230222020c020f]⟩,⟨2,0x12c9e4812a10ce19e8,0x1001010101112,[.raw 2 0x1f77757 10 0x1310203040139020b04]⟩,⟨2,0x1ae3de499a69789568,0x121001010011,[.raw 2 0x377ddf5 38 0x1330201af3f02933802de3604a63503c23406b93201af2e322b1128122701c810140e0aad19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12174.length) := [(0xa13447c1748efab4b4,1,17),(0x11c14a89a49ca2b150,1,38),(0x9eddcf7299e7503a9a,3,38),(0x308c5a40bf0da7bdf8,3,40),(0x62e0ea0fd1dc608410,3,41),(0x3563409d090d596154,11,17),(0x23857de93e0673f7400,11,33),(0x1d94772b9fc40129cc0,13,35),(0x2514e72bdbecba0652,13,61),(0x10dd4215a8feb9eb374,13,63),(0x7cdecd70855dc2fc5a,14,61),(0x175a9f319f95e7e5dbc,16,34),(0x4cbc31e36fa5b97e184,16,35),(0x1820b69f87da0115e5e,16,50),(0x103c48ac59ead799a2c,16,53),(0xcf350068c358d705da,16,55),(0x48515cab7de1604310,16,60),(0x14389868a42785689e,17,50),(0xaf8330b1d0c9abec3a,19,59),(0x4658a6ba1f12c833a0,23,34),(0xbacfdfa10de8309588,24,34),(0x8e4d1f4ded5d3e32e20,24,35),(0x5c286e978f80ed498,24,39),(0x14c8b4d1347540f117e,24,49),(0x4b3d537e54698b5477e,24,50),(0xe7cc70893561113312,24,61),(0x46c329dd984c0b8eeda,24,63),(0x4c4366924e5c5b36ae,28,48),(0xe4b2f697eed917328,29,29),(0xe8778ed80594d7c556,29,55),(0x2a654628e89aeff2be,30,48),(0x8c62570712e7f901b8,30,60),(0x3493fd4213da14383c4,31,34),(0x9bdcfda4d16105067e,31,48),(0x32734ffa693327be56,31,59),(0x65672979d1a16e67a6,31,60),(0x1c0bcfde704359553d8,32,36),(0x118257f518c81caf68a,32,63),(0x1aacd37d58154549122,33,50),(0x1f296d1075d7e7e92,34,40),(0x35a5fe399ad48d806a,35,39),(0x5721951e219a2bcbf8,35,43),(0xd88f4b498213b7edcf2,35,54),(0x22c28c0db474b1581ac,36,53),(0x194c6c70ddbcbbd79,39,39),(0x6b9f41819ce1846c2c,39,45),(0xd3d539557cd5387c8,39,60),(0x40bd4bcb89f136c19,39,62),(0x787747600d6e01bb2,40,60),(0x1cbe426ec41cb671d59,44,50),(0x2cbf6cd3ccc2ee02ae4,44,63),(0x5a248bf4bc81da5fe57,45,63),(0x16773cf2136e48c1e72,46,46),(0x168a349e9e20b5fc6c4,48,48),(0xa97dc33b58bc977b57,49,58),(0x2239bb824eaf66f9332,51,61),(0x32ff232451c458f4212,51,63),(0xa90e0c8118a33c64c2,53,54),(0x40aac923d902e6b924,53,60),(0x1ff34209c1e8674482f,53,63),(0x316df1c69efdd888523,54,54),(0x467c7305f61e5c9ce3,59,61),(0x5a788b4f4dba6c85e86,60,60),(0x15e621c7304a5372526,62,63)]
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
theorem conclusion : AffineWireTree.Solves t12174 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12174

namespace W113Vega13.C00.N12175
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12175.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x57df63483d3a42664cc6,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x13a0137013206012d020304]⟩,⟨2,0x864096b5450f9ed99ca4,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1380137013206012d02]⟩,⟨2,0x3a65a3b11837550a6188,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201380137012d06]⟩,⟨2,0x3c684aa7fc0326fd67f2,0x1100100111200,[.raw 2 0x17df57f 12 0x132020b04013c0138012d06]⟩,⟨2,0x8748dc78cf8513f978de,0x1000200111100,[.raw 2 0x1fff55f 12 0x1320201370130012b020b08]⟩,⟨2,0xa45f8177fd28b4b0791c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0xd27cdcc06e5757c1823e,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13c020c020306012d02]⟩,⟨2,0x207160d6baf7fe93a616,0x1101102111000,[.raw 2 0x175f57f 10 0x137020c020306013e02]⟩,⟨2,0x1ed9c3584d5891a142c8,0x1102111000,[.raw 2 0x3f5f57f 10 0x13c020304012d020c04]⟩,⟨2,0xc6f74761f1cfcc0a850a,0x1101210000,[.raw 2 0x3f5ddff 12 0x13c02012d0222020c020308]⟩,⟨2,0x45f208d5e3eef567fc0,0x110101201110,[.raw 2 0x35ddf57 14 0x13d0137012d022204030a013602]⟩,⟨2,0xea053417443063d0dba,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13c020c04012d020304]⟩,⟨2,0x14c6c0ab5b44317879cfa,0x20110101100,[.raw 2 0x3fd775f 10 0x1350203040133020c04]⟩,⟨2,0x46803bdeb97acc0237b2,0x110101020001,[.raw 2 0x35ddffd 12 0x139020b04013f0138013706]⟩,⟨2,0x775b527b12f8663e54d6,0x1020110101100,[.raw 2 0x1fd775f 23 0x53619350f32052e0a2b02120410040e32031e13013302]⟩,⟨2,0x2b8455ba8e5ef13acb3c,0x1001010210001,[.raw 2 0x1f77dfd 14 0x13602013d0137012d022204030a]⟩,⟨2,0x3e9515d7aae74482870e,0x1001010211001,[.raw 2 0x1f77d7d 16 0x136020304013d0137012d022202030a]⟩,⟨2,0x12ab1ef376ff8a1a11d02,0x1001010120001,[.raw 2 0x1f777fd 16 0x13602013f013d013b01370130020b0c]⟩,⟨2,0x20bb6dda663a8503506a,0x20101010001,[.raw 2 0x3fdddfd 27 0x139020a3f0f3b053a053301271e22021a02180410040e0a0b1e17]⟩,⟨2,0x124c880692176df599754,0x120101010001,[.raw 2 0x37dddfd 29 0x139020b04283f053d0a3c233b193a0535052b02272822081606144b17]⟩,⟨2,0x11137ea56546593eb3ba,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x6555ade9152292fb9dfa,0x111211000011,[.raw 2 0x3575ff5 12 0x1370130012b020b08013202]⟩,⟨2,0x4eae8acb52b4e6f2f63c,0x1010010201111,[.raw 2 0x1df7f55 10 0x1300223020c06013702]⟩,⟨2,0x22c87b72bf63357c5d8a,0x1110210000111,[.raw 2 0x15f7fd5 12 0x13a0224020b06013c020304]⟩,⟨2,0x6331e05ee36215e8742,0x1001010101112,[.raw 2 0x1f77757 10 0x1310203040139020b04]⟩,⟨2,0x2f1111f85f7517d4efca,0x1012010000111,[.raw 2 0x1df7fd5 8 0x13a020137020304]⟩,⟨2,0x2c05ec7cc775ab785986,0x1010010200111,[.raw 2 0x1df7fd5 21 0x13d01360130012d02230222020c020f0137020304]⟩,⟨2,0x38d673591d31010e2018,0x1020110100110,[.raw 2 0x1fd77d7 32 0x143f413d053a46350a320f3105300329021d0e1a021602141a10019b1b013b02]⟩,⟨2,0xfb5be9c7b6005850f52,0x10011000211,[.raw 2 0x3df5ff5 12 0x13e02013801370132020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12175.length) := [(0x808104aea55b1bd92086,3,38),(0x5279efd7b60b888a0db6,3,40),(0xaeca2c5519e8fe700b10,3,41),(0x60e14040a407514be44c,14,14),(0x2c7ce9658f2cd74c53e44,16,34),(0x3224c75aa408ef27ce9a0,16,35),(0x50ec40765b65d431adc,17,39),(0x140f45891918c89773bbc,17,50),(0x10b6ece0800acd25dcaf2,17,61),(0x4c03173fc950904f8064,18,24),(0x2dcffed2f55ed9940c1fc,18,59),(0x166a145cc558c54f8c310,18,60),(0x34d6f4cb77b9972d6a754,18,63),(0x1334631157b590e1f9ec,19,24),(0x7b0dd760700a4d16c442,19,55),(0x105264ee9f15a25e340b0,19,59),(0x2ac6ffd14ff31f027fe0a,19,63),(0xd5c31da4904c903bb8ffc,24,35),(0x25f505c508d6b4f8a7fe,24,49),(0x1111151daf7f8211b6d2a,25,54),(0xd84761af5880e577a6ac,29,29),(0x2ee0273a4bfcf6a459e4,29,33),(0x384d8cc0526016c4eba36,29,50),(0xb45299c199f7fe78984c,29,51),(0x9ecb546422b15f828c4a,29,60),(0x5d5480343524fef510b8,29,63),(0x22324c78c9be9aa7bc85c,30,36),(0x2adfd0a5f91a03c5e3f5a,30,48),(0x47bbdf4823865ec86da50,31,34),(0x21cfd707370f9090a57bc,31,60),(0x3d54fa73c2abbfa37d574,32,36),(0x2d069e80e3be0e053c52,32,46),(0x1166be41a5f0b6e6d560,33,46),(0x44ae9a01f19e39a74042,34,40),(0x41a96e14b9a66623822a6,34,48),(0x4a92569f6d77987541508,34,53),(0xc6a62136dd85d4787858,35,39),(0x3d250486cf98447d66aaa,35,48),(0x22984b1c71b73c85ae3,39,39),(0x620c1a7fc91a373418cc,39,49),(0x6f92da23ef205515d8d4,39,50),(0x13a64c61e65b4017649,39,55),(0x1750f937b10d3d75f032,39,59),(0x524db1a3ae5c4a958da9,39,60),(0x11552332228734c8fe17,39,63),(0x67501d064599c0135c4,40,60),(0x2e1a825162f4fff6b8a69,43,62),(0xad29fb56d4fe9f8dbdb8,46,59),(0x1ceafcea4a276462af5b5,46,63),(0x7f5e791766a430285fba,47,53),(0x3167048d492e525dfff31,47,59),(0x7009fd8140c227e59e24c,47,63),(0x1e1319e516eaf596898b,48,52),(0x27e8cead57bc2bce566e,48,63),(0x1e7e37310abda5ba49c3c,49,58),(0xce602683243ddc5bcaeeb,50,50),(0x4de674b87282d4bcb8d25,53,60),(0x714d7183030e6c1bf013a,54,54),(0x6b35c5d4d93a72852971a,55,55),(0x839b763f78f6dbe492db,57,60),(0x30e79aa65743f5975ec64,59,61),(0x39c6cf3a77d0e0e3c1365,60,60),(0x1b0065857d1d50c5d0d8e,61,63)]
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
theorem conclusion : AffineWireTree.Solves t12175 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12175

namespace W113Vega13.C00.N12176
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12176.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2c457,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201380137012d06]⟩,⟨2,0x26764,0x1000100121100,[.raw 2 0x1fdf75f 21 0x13202053d053c0a330530052d021e0218060d1411]⟩,⟨2,0x188d8,0x1020110101100,[.raw 2 0x1fd775f 23 0x53619350f32052e0a2b02120410040e32031e13013302]⟩,⟨2,0x2ff90,0x1102111000,[.raw 2 0x3f5f57f 12 0x13c0203040131012e012d06]⟩,⟨2,0x21cbb,0x1101210000,[.raw 2 0x3f5ddff 14 0x13c020131012e012d022202030a]⟩,⟨2,3187,0x1110010201111,[.raw 2 0x15f7f55 14 0x131012e012d022202030a013c02]⟩,⟨2,0x1a948,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,47442,0x111211000011,[.raw 2 0x3575ff5 12 0x1370130012b020b08013202]⟩,⟨2,12835,0x1112010001111,[.raw 2 0x15f7f55 8 0x138020b04013c02]⟩,⟨2,27137,0x1001010101112,[.raw 2 0x1f77757 10 0x1310203040139020b04]⟩,⟨2,22003,0x121001010011,[.raw 2 0x377ddf5 23 0x13302053619350f32052e0a2b02120410040e32031e13]⟩,⟨2,4158,0x1121001010011,[.raw 2 0x177ddf5 12 0x1330131012e060135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12176.length) := [(3671,0,0),(7362,0,1),(7502,0,2),(7367,0,3),(7334,0,4),(7528,0,5),(7440,0,6),(7315,0,7),(7399,0,8),(7584,0,9),(7340,0,10),(7437,0,11),(7476,0,12),(0x3d4ad3,1,1),(7351,1,2),(0x23928f,1,3),(7326,1,4),(7482,1,5),(7298,1,6),(7326,1,7),(7315,1,8),(7528,1,9),(7677,1,10),(7365,1,11),(7524,1,12),(0x21c0d,1,18),(48316,1,26),(59951,1,39),(0x137017,1,46),(0x279e4f,1,47),(0xfcf45,1,48),(0x12b286,1,52),(0x15eb92,1,59),(3700,2,2),(7452,2,3),(7180,2,4),(7579,2,5),(7092,2,6),(7141,2,7),(7626,2,8),(7360,2,9),(7870,2,10),(7581,2,11),(7066,2,12),(3692,3,3),(7323,3,4),(7463,3,5),(7365,3,6),(7375,3,7),(7231,3,8),(7537,3,9),(7523,3,10),(0x2ae58,3,11),(7594,3,12),(58689,3,29),(0x11c2cc,3,44),(0x392eaa,3,46),(0x40a2fd,3,53),(0x36ed60,3,55),(0x2e041d,3,61),(3843,4,4),(7355,4,5),(7390,4,6),(7517,4,7),(7216,4,8),(7484,4,9),(7412,4,10),(7151,4,11),(7770,4,12),(3715,5,5),(7480,5,6),(7378,5,7),(7569,5,8),(7325,5,9),(7248,5,10),(7565,5,11),(7167,5,12),(3509,6,6),(7273,6,7),(7435,6,8),(7368,6,9),(8044,6,10),(7295,6,11),(7372,6,12),(3754,7,7),(7217,7,8),(7443,7,9),(7771,7,10),(7182,7,11),(7649,7,12),(3514,8,8),(7812,8,9),(7309,8,10),(7462,8,11),(7784,8,12),(3550,9,9),(7472,9,10),(7505,9,11),(6974,9,12),(3302,10,10),(7567,10,11),(7604,10,12),(3791,11,11),(7279,11,12),(3555,12,12),(35588,16,29),(0xa2e5c,16,34),(0x74c07,16,50),(0x4cb82,16,61),(36176,19,50),(25853,19,61),(45524,22,61),(0x5caef,23,50),(0x1b4efb,24,35),(26772,24,50),(0x28ee7,25,61),(62472,26,50),(0x18b87,27,60),(0x1ec01,28,60),(0x2357f,29,60),(0x64c40,29,61),(61119,30,60),(0x4fc4b,31,48),(9166,31,50),(0x1d088,31,60),(42415,31,61),(0x57526,33,50),(3487,33,60),(79745,34,48),(0x4705a,34,53),(0x18de80,34,55),(0x37895,34,60),(0x1f2b7,34,61),(50253,35,39),(38106,35,47),(0x1edb49,35,48),(0x97750,35,60),(0x1887c9,35,61),(9524,36,39),(0x77ac7,36,44),(0x2a33cf,36,51),(0x29ac86,36,53),(0x13a145,36,55),(9191,39,45),(31059,39,49),(19157,39,50),(59731,39,52),(1195,39,57),(11893,39,60),(0x7dd59,43,51),(0x80778,43,61),(0x276e2,45,48),(0x20500,46,59),(0x125e3d,47,50),(0x1e4d19,47,52),(0x20d4b,47,53),(0x1243c2,47,61),(0x355cf,48,48),(0x2d12a,48,61),(0x3b65e,49,53),(0xb61a9,50,50),(93900,51,54),(84012,55,60),(0xeec71,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(608,![11,-2,38,-1,-40,25,-8,-37,16,14,-6,35,-32]),(379,![3,-8,-22,0,1,4,-27,-11,12,-10,40,-6,-15]),(594,![8,19,-1,19,14,-16,14,19,40,-36,-16,8,-40])]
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
theorem conclusion : AffineWireTree.Solves t12176 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12176

namespace W113Vega13.C00.N12180
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12180
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12180.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1a07026,0x1100100111200,[.raw 2 0x17df57f 14 0x13e0137013206013a0137013406]⟩,⟨2,0xfd0c81,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xb159de4,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x13c02013e01370134020908]⟩,⟨2,0x3c36867,0x1000100120100,[.raw 2 0x1fdf7df 10 0x13c0201330207020306]⟩,⟨2,0x497d963,0x1001010100112,[.raw 2 0x1f777d7 12 0x13102013e01390137020308]⟩,⟨2,0x2ad67d7,0x1001010101112,[.raw 2 0x1f77757 12 0x131020304013e0139013706]⟩,⟨2,0x6950865,0x110101010002,[.raw 2 0x35dddff 12 0x13e01390137060131020304]⟩,⟨2,0x14498f2,0x111211000011,[.raw 2 0x3575ff5 12 0x13e02370130012b08013202]⟩,⟨2,0xae49dd3,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,0x45baa01,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13702013e02]⟩,⟨2,0x6c7d16,0x2001101110000,[.raw 2 0x3f5d5ff 10 0x1370132012b06013e02]⟩,⟨2,0x1ccd0c,0x101102110000,[.raw 2 0x375f5ff 32 0x13702503e053b01c334018232372e502b0127081f14190a150c12160e028e19]⟩,⟨2,0x1d62200,0x101101210000,[.raw 2 0x375ddff 21 0x13702053e053905320a23021f0219041602100f11]⟩,⟨2,0x173a089,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x1370132012b06013e0137013406]⟩,⟨2,0x64c90d,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1370132012b020308012d02]⟩,⟨2,0x155b2f7,0x110201010001,[.raw 2 0x35fddfd 14 0x13e0139013706013b0209020306]⟩,⟨2,0x1ccc0c4,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x86bfb8,0x111011021011,[.raw 2 0x3575f75 10 0x1330207020306013c02]⟩,⟨2,0x35d204b,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201370132012b020308]⟩,⟨2,0x27434a,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x5fafe7,0x1121001010011,[.raw 2 0x177ddf5 12 0x1330131012e060135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12180.length) := [(0xc434e,0,0),(0x188b4e,0,1),(0x188dc9,0,2),(0x188ab5,0,3),(0x1886a7,0,4),(0x188a76,0,5),(0x188ce8,0,6),(0x1887f7,0,7),(0x1887fd,0,8),(0x188f38,0,9),(0x188a3a,0,10),(0x188a0f,0,11),(0x188da3,0,12),(0xc42a4,1,1),(0x188b73,1,2),(0x188a97,1,3),(0x188ceb,1,4),(0x188d80,1,5),(0x18858e,1,6),(0x188a33,1,7),(0x188d43,1,8),(0x1884a0,1,9),(0x188b06,1,10),(0x188825,1,11),(0x18887b,1,12),(0xc43a3,2,2),(0x188a80,2,3),(0x188cc6,2,4),(0x188a8c,2,5),(0x1889b3,2,6),(0x188d10,2,7),(0x188b59,2,8),(0x18885f,2,9),(0x188a6b,2,10),(0x188b4a,2,11),(0x1887da,2,12),(0x7136fcec,2,59),(0xc4528,3,3),(0x188a9c,3,4),(0x188a64,3,5),(0x188a99,3,6),(0x188a80,3,7),(0x188a79,3,8),(0x188ab3,3,9),(0x188a79,3,10),(0x74fc09ba,3,11),(0x188a66,3,12),(0x1ddc5c92,3,15),(0xce1b6f6,3,34),(0x16673067,3,44),(0xaae52c1d,3,47),(0x35718ccc,3,50),(0x2aeade9d,3,59),(0x24d4decd,3,60),(0xc4483,4,4),(0x18862b,4,5),(0x188e9f,4,6),(0x1885cc,4,7),(0x1888ee,4,8),(0x188f01,4,9),(0x188a3d,4,10),(0x188a58,4,11),(0x189048,4,12),(0xc453e,5,5),(0x188da0,5,6),(0x188cbc,5,7),(0x1889b6,5,8),(0x188db6,5,9),(0x188b96,5,10),(0x188c1f,5,11),(0x1886e9,5,12),(0xc4269,6,6),(0x188bd3,6,7),(0x188d7b,6,8),(0x18838c,6,9),(0x188a82,6,10),(0x1888c5,6,11),(0x1887fb,6,12),(0xc454c,7,7),(0x1888c3,7,8),(0x188e33,7,9),(0x188b05,7,10),(0x188a60,7,11),(0x1889d8,7,12),(0xc431e,8,8),(0x189061,8,9),(0x188899,8,10),(0x188bb6,8,11),(0x189050,8,12),(0xc4040,9,9),(0x188c38,9,10),(0x18892d,9,11),(0x188307,9,12),(0xc44ad,10,10),(0x188b35,10,11),(0x188bdd,10,12),(0xc4432,11,11),(0x1888f2,11,12),(0x2eb4e3c9,11,57),(0xc4410,12,12),(0x2bc7f60,18,24),(0xc5c491e,18,35),(0x105ba87e,18,51),(0xc468357,18,53),(0x399376b,18,61),(0x758ef2,23,55),(0x53605cdb,24,35),(0x2cf59ed,24,43),(0xf725e9,24,54),(0x6e223d5,24,55),(0x62b38b2,24,57),(0x1f205b71,24,59),(0xb4f105,26,59),(0x136f7058,29,55),(0x8a38f3f,30,55),(0x2c2f43d9,31,35),(0x3cbd111,31,51),(0x7108cdc,31,62),(0x62d296f,32,55),(0x9f708c0,32,59),(0x1a50f05,34,46),(0x12192e9a,34,53),(0x320fec41,34,54),(0x54ca1320,34,59),(0x3fdf5bc,35,39),(0x3093423a,35,48),(0x736f0f07,35,54),(0x233fcac,39,52),(0x46d352,40,55),(0x8949d83,43,61),(0x281512ec,44,59),(0xafbec01,46,48),(0x7d6d02d,46,61),(0x27a66505,47,52),(0x2ec3f9f,47,53),(0x402ccd20,47,55),(0x3aaab50,48,52),(0x413c9bf,48,53),(0x119a5f48,48,59),(0x1817aad2,49,52),(0x86eeaa7,49,53),(0x38918f56,50,55),(0x6f2231f,50,59),(0x4ca908cc,51,59),(0x5434de5,52,62),(0xab0524b,53,59),(0xf2eb308,54,59),(0x1861ac98,54,61),(0xae35af6,55,55),(0x1b580b8,55,57),(0x23c25b4,59,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1aad3,![35,-6,-35,0,40,-1,-25,25,19,-38,-3,2,-19]),(0x7ff5f,![7,7,-9,0,-31,15,4,37,0,22,11,4,-40]),(0x37c9127,![2,1,-2,0,2,-1,1,2,-4,4,-3,0,3]),(0x10224e,![8,-17,14,0,29,-12,-7,-16,15,-40,-8,-2,3]),(92025,![5,40,-3,0,-5,-40,30,-9,27,-4,10,11,-25]),(0xe315e,![1,9,10,0,2,-3,7,0,-16,-2,-13,40,21]),(0x170237,![13,2,-30,0,40,-33,-7,0,15,-9,-5,-5,22]),(0x9084f,![3,-35,12,0,11,17,-29,-5,22,-40,8,-14,-17]),(0x2c26d6,![10,13,-8,0,-12,-23,16,12,25,-6,19,5,-40])]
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
theorem conclusion : AffineWireTree.Solves t12180 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12180

namespace W113Vega13.C00.N12181
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12181.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x66684ff,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13c02012d0209020306]⟩,⟨2,0x72d6e86,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x29d5b9c,0x1000100120100,[.raw 2 0x1fdf7df 10 0x13c0201330207020306]⟩,⟨2,0x1369a55,0x1100100120100,[.raw 2 0x17df7df 12 0x13c020b04013d0207020306]⟩,⟨2,0xed185b,0x10101010002,[.raw 2 0x3ddddff 10 0x139020131020b020306]⟩,⟨2,0x3c4201a,0x110101010002,[.raw 2 0x35dddff 10 0x139020b040131020304]⟩,⟨2,0xda9363,0x10201010001,[.raw 2 0x3dfddfd 12 0x13902013b020b0209020308]⟩,⟨2,0x1eb7936,0x110201010001,[.raw 2 0x35fddfd 12 0x139020b04013b0209020306]⟩,⟨2,0xaa0c66c,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,0x2a9d411,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13e020131012e012d020308]⟩,⟨2,0x18f800,0x1102111000,[.raw 2 0x3f5f57f 12 0x13e0203040131012e012d06]⟩,⟨2,0x2319c3c,0x1101210000,[.raw 2 0x3f5ddff 14 0x13e020131012e012d022202030a]⟩,⟨2,0x174bfdc,0x1101211000,[.raw 2 0x3f5dd7f 14 0x13e0203040131012e012d022208]⟩,⟨2,0xfcd526,0x101101210000,[.raw 2 0x375ddff 12 0x1370201340131012e022208]⟩,⟨2,0x17856b7,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13e0131012e06012d020304]⟩,⟨2,0x8450bc,0x1101102110000,[.raw 2 0x175f5ff 10 0x1370131012e06013402]⟩,⟨2,0x2cdf977,0x1001010101112,[.raw 2 0x1f77757 10 0x1310203040139020b04]⟩,⟨2,0x49962b1,0x1001010100112,[.raw 2 0x1f777d7 10 0x131020139020b020306]⟩,⟨2,0x3519f5,0x1101010100112,[.raw 2 0x17777d7 10 0x131020b040139020304]⟩,⟨2,0x12a4740,0x11211000011,[.raw 2 0x3d75ff5 12 0x1370130012b060132020b04]⟩,⟨2,0x6a893,0x11011021011,[.raw 2 0x3d75f75 12 0x13d0207020306013c020b04]⟩,⟨2,0x2562f99,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0xe6f292,0x111011021011,[.raw 2 0x3575f75 10 0x1330207020306013c02]⟩,⟨2,0x2ada834,0x110012001111,[.raw 2 0x35f7f55 12 0x12d020304013e0131012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12181.length) := [(0x71fc2,0,0),(0xe3fb3,0,1),(0xe3dcd,0,2),(0xe3e89,0,3),(0xe3b89,0,4),(0xe3e73,0,5),(0xe3ef6,0,6),(0xe41a5,0,7),(0xe3c88,0,8),(0xe4131,0,9),(0xe40db,0,10),(0xe3eb7,0,11),(0xe3ca6,0,12),(0x72267,1,1),(0xe3e30,1,2),(0xe3e90,1,3),(0xe3a5c,1,4),(0xe39ff,1,5),(0xe447d,1,6),(0xe42a6,1,7),(0xe3bb8,1,8),(0xe426e,1,9),(0xe3fb2,1,10),(0xe3eb8,1,11),(0xe3cf1,1,12),(0x7216c,2,2),(0xe3ec1,2,3),(0xe3e66,2,4),(0xe3ff4,2,5),(0xe3f79,2,6),(0xe3ae8,2,7),(0xe4026,2,8),(0xe3b6b,2,9),(0xe3c1c,2,10),(0xe3ead,2,11),(0xe3dbb,2,12),(0x8dd7794c,2,59),(0x71f64,3,3),(0xe3e89,3,4),(0xe3ea1,3,5),(0xe3e90,3,6),(0xe3eb9,3,7),(0xe3e7e,3,8),(0xe3e76,3,9),(0xe3e92,3,10),(0xe3e95,3,11),(0xe3e76,3,12),(0x370d9f10,3,15),(0xed2ea62,3,19),(0x3f1a3fbb,3,24),(0x3d53f73f,3,34),(0x1061f74f,3,47),(0x12601215,3,60),(0x71fb8,4,4),(0xe4399,4,5),(0xe3b7f,4,6),(0xe3cb4,4,7),(0xe4117,4,8),(0xe3d71,4,9),(0xe3f04,4,10),(0xe3e84,4,11),(0xe3d9b,4,12),(0x720af,5,5),(0xe3989,5,6),(0xe3aea,5,7),(0xe3fc2,5,8),(0xe3a8e,5,9),(0xe3b23,5,10),(0xe3e71,5,11),(0xe4342,5,12),(0x723a6,6,6),(0xe3e7b,6,7),(0xe3e68,6,8),(0xe4087,6,9),(0xe3ea7,6,10),(0xe3e8d,6,11),(0xe3a58,6,12),(0x72339,7,7),(0xe398a,7,8),(0xe42f7,7,9),(0xe405c,7,10),(0xe3eab,7,11),(0xe4153,7,12),(0x72167,8,8),(0xe3a1a,8,9),(0xe3e04,8,10),(0xe3e7b,8,11),(0xe3d62,8,12),(0x72267,9,9),(0xe3f24,9,10),(0xe3e94,9,11),(0xe404e,9,12),(0x72083,10,10),(0xe3eae,10,11),(0xe3e37,10,12),(0x71f45,11,11),(0xe3e84,11,12),(0x77f26f1,11,29),(0x822fa56,11,61),(0x7208f,12,12),(0x535853e,18,24),(0x1309a67b,18,35),(0xe05fb47,18,51),(0x10b5c1d,18,52),(0x8ebd4b8,18,53),(0x59a8ed01,24,35),(0x21e89d1,24,36),(0x1a1fa75,24,54),(0x1d31dd4,24,57),(0x28e8811a,24,59),(0xa3926a,26,46),(0x4010515,29,55),(0x263254e6,31,34),(0x112237f0,31,35),(0xe3d2324,31,45),(0x167871eb,34,53),(0x12577bd1,34,54),(0x3c810ad1,34,59),(0x3ca828a,35,39),(0x34e0bfc0,35,49),(0x4c5d794e,35,54),(0x1d8e7be1,35,59),(0x40042b94,36,62),(0x187e5e8,39,45),(0xf7ad6f,39,52),(0xb13de8,39,61),(0xd9bb85b,44,59),(0x1059e7cc,45,47),(0xe73367b,46,48),(0x92889a1,46,51),(0x5184d96,46,55),(0x10da1ed3,46,62),(0x1c98322c,47,52),(0x21948637,47,55),(0x11850f48,48,52),(0x1bdc204c,48,62),(0x6c1695a,49,52),(0x237b4484,50,55),(0x39e612a,50,59),(0x5469ad0f,51,59),(0x941a261,53,54),(0x1e7481e7,53,59),(0x391cec0c,54,61),(0x1723f4d,54,62),(0x30ff7f8,55,59),(0x2cc56507,55,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x89323,![6,14,-20,0,-20,-7,-14,40,-17,35,14,0,11]),(0x3379070,![3,0,-3,0,4,-1,-2,2,2,-2,-1,0,-1]),(0xea54f9,![1,-4,2,0,-1,4,-2,2,0,-3,0,0,-3]),(0x26463,![12,-10,-40,0,32,-19,-28,1,18,-19,30,0,5]),(0x78c1b2b,![0,1,-1,0,-2,1,0,1,2,0,2,0,-4]),(0x38602,![2,-13,9,0,24,-7,-2,-8,-20,-2,-21,0,40]),(0x1eae3,![0,12,-35,0,35,-23,2,25,-3,-6,-13,0,40]),(0x5b36e,![15,-27,-6,0,-4,27,-40,27,-30,16,9,0,10]),(0x770f6,![17,40,3,0,-36,-19,22,38,-28,14,13,0,-9]),(0xf6116,![13,7,-21,0,40,-33,1,-11,13,-20,-9,0,22]),(0x6f3c7,![3,-3,9,0,-7,-3,2,-7,31,-40,17,0,-36]),(0x12f154,![14,26,-19,0,-10,-36,40,10,-6,29,17,0,-30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12181 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12181

namespace W113Vega13.C00.N12182
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12182.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,65502,0x1000100120100,[.raw 2 0x1fdf7df 10 0x13c0201330207020306]⟩,⟨2,0x25bd9,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x13c0201380137012d020308]⟩,⟨2,13670,0x2000100110100,[.raw 2 0x3fdf5df 12 0x13c02013d0133012b020308]⟩,⟨2,54895,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013d0133012b06]⟩,⟨2,12471,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1370132012b06012d020304]⟩,⟨2,43642,0x101101210000,[.raw 2 0x375ddff 10 0x1370201380224022306]⟩,⟨2,43823,0x101101211000,[.raw 2 0x375dd7f 12 0x137020304013a0224022306]⟩,⟨2,92939,0x20110100100,[.raw 2 0x3fd77df 12 0x1350201330131012e020308]⟩,⟨2,0x19733,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,0x2aa3b,0x1001010101112,[.raw 2 0x1f77757 12 0x131020304013d0139013306]⟩,⟨2,0x1a662,0x110101010002,[.raw 2 0x35dddff 12 0x13d01390133060131020304]⟩,⟨2,16404,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,16893,0x111211000011,[.raw 2 0x3575ff5 14 0x13d013701330130012b0a013202]⟩,⟨2,7959,0x111011021011,[.raw 2 0x3575f75 10 0x1330207020306013c02]⟩,⟨2,34094,0x110201010001,[.raw 2 0x35fddfd 16 0x13d0139013306013b01380137020308]⟩,⟨2,42623,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201370132012b020308]⟩,⟨2,13476,0x110012001111,[.raw 2 0x35f7f55 12 0x12d02030401370132012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12182.length) := [(3853,0,0),(6394,0,1),(6286,0,2),(6336,0,3),(7215,0,4),(6309,0,5),(6265,0,6),(6882,0,7),(6219,0,8),(6205,0,9),(6403,0,10),(6327,0,11),(6055,0,12),(3421,1,1),(6796,1,2),(6626,1,3),(6319,1,4),(6341,1,5),(7087,1,6),(6684,1,7),(6685,1,8),(6355,1,9),(6495,1,10),(6997,1,11),(6501,1,12),(3455,2,2),(6644,2,3),(6877,2,4),(6281,2,5),(7537,2,6),(6272,2,7),(6347,2,8),(5569,2,9),(6299,2,10),(6957,2,11),(7061,2,12),(0x136e5d,2,59),(3323,3,3),(6367,3,4),(6625,3,5),(6614,3,6),(6678,3,7),(6636,3,8),(6637,3,9),(6650,3,10),(6648,3,11),(6611,3,12),(0x98c31,3,26),(55386,3,38),(1522,3,47),(0x10aafd,3,50),(0x72574,3,54),(33367,3,55),(0x1cd1c9,3,60),(4021,4,4),(6608,4,5),(5564,4,6),(4707,4,7),(6970,4,8),(6040,4,9),(6398,4,10),(6042,4,11),(6302,4,12),(3512,5,5),(6126,5,6),(6649,5,7),(6528,5,8),(6656,5,9),(6768,5,10),(6144,5,11),(6908,5,12),(3952,6,6),(6705,6,7),(6282,6,8),(6654,6,9),(6350,6,10),(7392,6,11),(6472,6,12),(4499,7,7),(5837,7,8),(8343,7,9),(6773,7,10),(6787,7,11),(6141,7,12),(4035,8,8),(5852,8,9),(6854,8,10),(6876,8,11),(5880,8,12),(3955,9,9),(6498,9,10),(6454,9,11),(7558,9,12),(0x168e24,9,59),(3458,10,10),(6456,10,11),(6334,10,12),(3665,11,11),(6252,11,12),(0x14cbe1,11,59),(3803,12,12),(69062,18,24),(87786,18,51),(27017,20,55),(0x1bad6,22,61),(0x112688,24,35),(0x35001,24,43),(34714,24,49),(0x8dbe2,24,59),(80731,25,51),(0x19517,28,55),(18280,29,53),(99115,29,55),(74228,29,61),(0x28d79,30,55),(56266,31,61),(18488,32,55),(0x2a3b5,33,61),(0x22c74e,34,52),(0x7885d,34,53),(0x12f7cd,34,55),(0xd731a,34,61),(48094,35,39),(98816,35,43),(0x32ee9,35,48),(0x1eb080,35,49),(0xba8c4,35,52),(0x105713,35,54),(0x84cdf,35,55),(0x195994,35,56),(0x29539e,35,61),(365,39,39),(16640,39,49),(81501,39,52),(1115,39,53),(14691,39,55),(41650,39,61),(0x10509f,43,51),(0x3d38f,43,52),(0x1fee7,45,57),(13650,46,55),(0x816d4,47,53),(51380,48,48),(0x9bb18,48,52),(0x4515b,48,59),(0x6fe6c,49,52),(2685,49,61),(0x618b7,50,55),(0x7b282,50,61),(0x1b2aa1,51,59),(71463,52,57),(0x7b356,52,61),(0x8f0c3,53,59),(0x64be4,55,55),(0x45fe5,55,57),(7529,58,59),(0x136948,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(154,![1,6,40,0,-38,13,-22,-30,10,40,11,-3,-31]),(163,![0,33,38,0,19,-22,12,-19,-19,20,-40,31,34]),(269,![2,1,15,0,20,5,-5,-38,10,-40,4,-4,-8]),(626,![23,8,-19,0,40,-16,-8,26,-2,-15,-31,12,15]),(528,![15,1,-20,0,-11,3,-22,28,26,0,17,2,-40]),(821,![4,-11,11,0,11,23,17,2,-2,-31,-21,-40,-25]),(516,![11,-6,-3,0,-18,13,-5,35,-40,17,3,-16,13]),(643,![8,15,18,0,-23,-18,40,19,-8,-14,-5,26,-16])]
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
theorem conclusion : AffineWireTree.Solves t12182 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12182

namespace W113Vega13.C00.N12183
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12183.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,83808,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,95824,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,48000,0x1000200111100,[.raw 2 0x1fff55f 21 0x132020f3c0a3b05360535052e041d041b02121411]⟩,⟨2,33,0x1000100211100,[.raw 2 0x1fdfd5f 39 0x1320208cc3c02933702933501fa3102932d132a15290baa23039022461e6e1d461c50190ea11b]⟩,⟨2,0x1e2b8,0x20110101100,[.raw 2 0x3fd775f 14 0x13c013501320601330131012e06]⟩,⟨2,87651,0x110101010002,[.raw 2 0x35dddff 12 0x139020b04013c0132013106]⟩,⟨2,19836,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013c01370232012b08]⟩,⟨2,5253,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x198ee,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,63565,0x1000100110120,[.raw 2 0x1fdf5df 10 0x13b0133013206013c02]⟩,⟨2,60217,0x101101210000,[.raw 2 0x375ddff 10 0x1370201380224022306]⟩,⟨2,1132,0x101101211000,[.raw 2 0x375dd7f 25 0x13c0137013206013b013901380131012e012d022302220211]⟩,⟨2,4372,0x101102110000,[.raw 2 0x375f5ff 10 0x1370201340131012e06]⟩,⟨2,50594,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13c01370232012b08012d02]⟩,⟨2,28644,0x110201010001,[.raw 2 0x35fddfd 16 0x139020b04013c013b0138013701320a]⟩,⟨2,0x26b0d,0x1001010100112,[.raw 2 0x1f777d7 12 0x13102013c01390132020b08]⟩,⟨2,4214,0x1001010101112,[.raw 2 0x1f77757 12 0x13c01320131060139020b04]⟩,⟨2,8487,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13a02013c0137013206]⟩,⟨2,50565,0x1012010001111,[.raw 2 0x1df7f55 6 0x13802013702]⟩,⟨2,1066,0x1010010201111,[.raw 2 0x1df7f55 10 0x1380224022306013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12183.length) := [(5402,0,0),(11013,0,1),(10996,0,2),(10933,0,3),(10943,0,4),(11025,0,5),(11155,0,6),(10910,0,7),(10895,0,8),(11367,0,9),(10794,0,10),(10764,0,11),(11032,0,12),(4926,1,1),(10807,1,2),(10939,1,3),(10332,1,4),(11858,1,5),(10556,1,6),(11493,1,7),(11138,1,8),(10666,1,9),(11453,1,10),(11103,1,11),(9951,1,12),(0xe7d98,1,54),(5224,2,2),(10993,2,3),(11017,2,4),(11242,2,5),(10877,2,6),(11226,2,7),(11250,2,8),(11041,2,9),(10900,2,10),(10732,2,11),(10572,2,12),(0x398d8b,2,59),(5503,3,3),(10953,3,4),(10977,3,5),(10978,3,6),(10971,3,7),(10993,3,8),(10960,3,9),(10978,3,10),(10966,3,11),(10995,3,12),(0x3604d,3,15),(0x24bda,3,26),(0x40705,3,28),(0x30db4,3,53),(5296,4,4),(11417,4,5),(10790,4,6),(11147,4,7),(10893,4,8),(10854,4,9),(11215,4,10),(11025,4,11),(10653,4,12),(0x27aecd,4,60),(5130,5,5),(11210,5,6),(10424,5,7),(10967,5,8),(11022,5,9),(10675,5,10),(11117,5,11),(11635,5,12),(5318,6,6),(11277,6,7),(10992,6,8),(10420,6,9),(11371,6,10),(11181,6,11),(10673,6,12),(5341,7,7),(10712,7,8),(11159,7,9),(10832,7,10),(10962,7,11),(11622,7,12),(5537,8,8),(11204,8,9),(10799,8,10),(11015,8,11),(10811,8,12),(4980,9,9),(11507,9,10),(11627,9,11),(10597,9,12),(0x10c954,9,59),(5315,10,10),(10632,10,11),(11380,10,12),(5272,11,11),(10842,11,12),(0xdc434,11,35),(0x40809,11,46),(0x857bb,11,57),(5282,12,12),(0x7e95d,14,35),(0x28dd6,15,50),(0x1ac76,15,59),(42240,17,50),(0x95bc6,18,35),(45492,18,50),(0x34590,18,51),(51280,18,55),(37518,20,59),(0x417ec,23,50),(0x11a389,24,35),(51223,24,43),(0x504bb,24,47),(57580,24,50),(0x7da5d,24,59),(0x18edb,27,60),(0x23610,29,59),(27047,31,35),(78646,31,55),(7442,31,60),(0x35c3a,32,59),(0x2ea83,32,60),(0xf6198,34,52),(0xc0ed8,34,53),(0x16e6cb,34,59),(25841,35,39),(0x1d329f,35,49),(0x123ff2,35,53),(0x47551,35,56),(39387,35,58),(19026,38,60),(7041,39,49),(26365,39,52),(0x53196,43,52),(0x18919,43,54),(0x3ce57,44,57),(0xbf667,44,59),(40477,46,48),(50966,46,49),(0xacaf8,46,51),(0x40543,46,54),(97725,47,52),(0x29120,47,53),(0xc5dd7,48,57),(0xad876,50,50),(0xb7426,51,54),(0xa3175,51,59),(0xb6b2a,52,58),(0x1cb89,53,53),(0x19d27,53,57),(34900,53,60),(0x6968a,54,54),(9116,54,56),(0x84233,55,55),(0xd70ee,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(970,![11,16,-40,0,30,-4,-10,15,19,-15,-6,-10,-4]),(18039,![1,-4,-1,0,-2,3,-2,2,1,-2,2,1,-3]),(296,![6,-40,-9,0,-18,28,-19,22,5,-22,21,7,-31]),(616,![16,12,18,0,4,-20,-13,-9,1,-40,17,31,11]),(366,![1,19,11,0,-4,6,-7,-23,32,12,-13,16,-40])]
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
theorem conclusion : AffineWireTree.Solves t12183 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12183

namespace W113Vega13.C00.N12184
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12184.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xf59ca467ebc77f44,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x7b0bb6ce658f15c76,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x753ef635dbaee6c9a,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1320201380137012d06]⟩,⟨2,0x47e0416f5a79abbc,0x100102111100,[.raw 2 0x37df55f 10 0x13a0138012c06012b02]⟩,⟨2,0x8cf5b53f88da7f04,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1380137013206012d02]⟩,⟨2,0x1bd2ff9ca13921d26,0x101102111000,[.raw 2 0x375f57f 14 0x13a01380137060132012d012b06]⟩,⟨2,0x471327253d3cf9c08,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x1370132012b06013a0138012d06]⟩,⟨2,0x3131d18a1153450fc,0x1001102111000,[.raw 2 0x1f5f57f 14 0x13a013801370132012b0a012d02]⟩,⟨2,0x44fa20532462496,0x100102111000,[.raw 2 0x37df57f 19 0x13a0205340532052b021d02180215040e0f0f]⟩,⟨2,0x1c8cfb7139f99b0a4,0x101101210000,[.raw 2 0x375ddff 12 0x1370201310130012e022308]⟩,⟨2,0x2682841c1c599c384,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0201380137013206]⟩,⟨2,0xee02ce130cde5e42,0x120100111100,[.raw 2 0x37df55f 16 0x13a0138013501330132020b0c012b02]⟩,⟨2,0x6b9dde2bb167df392,0x110101010002,[.raw 2 0x35dddff 12 0x139020b04013a0138013106]⟩,⟨2,0x4be7a513c0371be5c,0x20110101100,[.raw 2 0x3fd775f 14 0x13a013801350601330131012e06]⟩,⟨2,0x29376a6ac60c93504,0x10110201100,[.raw 2 0x3dd7f5f 16 0x13a0138013506013a01330231012e08]⟩,⟨2,0x3961d4b2dcd0da16,0x110110201100,[.raw 2 0x35d7f5f 20 0x13a01380135020b08013a013301320131012b0a]⟩,⟨2,0x126af60e78fe9f1ee,0x121001010011,[.raw 2 0x377ddf5 25 0x13302193a1938053619350f32052e0a2b02120410040e1e15]⟩,⟨2,0x2e4876c28e502a712,0x111001020011,[.raw 2 0x357dff5 23 0x13302053a05360a320530052e0a2d0219061802101413]⟩,⟨2,0x60f6e0a5d1ec30aa,0x1001001210011,[.raw 2 0x1f7ddf5 20 0x13a013301320131012b0a013a01380135020b08]⟩,⟨2,0x26b04388edd260c46,0x1010010201111,[.raw 2 0x1df7f55 12 0x1310130012e022308013702]⟩,⟨2,0x74fd4146a5f190ca,0x1012010001111,[.raw 2 0x1df7f55 6 0x13802013702]⟩,⟨2,0xa39873ed0c54d36e,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13802013a02]⟩,⟨2,0x1d36d6220e0a8920,0x1011012000111,[.raw 2 0x1d77fd5 19 0x5340532052b021d02180215040e0f0f013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12184.length) := [(0x26d67b9506048d1e14,1,26),(0x1f723bd3d25d1d308,3,40),(0x37f0137d8de553c10,11,16),(0xa620e9dd2027d7340,13,54),(0x14c1d57d21fd7b5456,13,56),(0xac74eeae1e12ee05e,13,58),(0x2b6063f54897f5d7e,15,58),(0x10a13eed9189240c,16,16),(0xbcd6e0f09532a73dc,16,34),(0x4802a537b5892eade,16,46),(0xb9b31326a5d981396,16,50),(0x29931d51ebd6da1e,16,54),(0x1332b16e519ca2ee02,17,50),(0x7fc9921483d97994e,18,50),(0x99bf740be7f1b61c2,18,51),(0x20abfe8d559a4bdb4,19,50),(0x285dc5173cd16569c,19,51),(0x3baa6310e2899a08,22,24),(0x106049d70629f5094,22,43),(0xac9674f1bfa5f866,22,47),(0x2739b4f0693def130,22,48),(0x68481e7c5e878986,22,54),(0x198cb4479b2ce00bb4,24,35),(0xa12ed925ebaf086,24,49),(0x917f8dffc6fcf041c,24,50),(0x23b08b8d618ba12e92,24,58),(0xa051207fa405972bc,25,54),(0xad768d83f6577634,26,26),(0x140e1fcbab163cd2e,26,46),(0x16e45102bc68a8fd18,26,47),(0x4c5c4d36c08a845b8,26,54),(0x72e9575a2caa0076e,27,49),(0x61166c3ae5f02883a,28,48),(0x3db840ad3caf52cb4,29,29),(0x5143a763309fbd140,29,48),(0x7bbb8835df8e335a,29,53),(0x24c41c6440ed1cb0a,29,57),(0xb972f4fef77011e80,29,58),(0xa8849d520561f408c,30,48),(0x7f5c9483a5ecfc770,31,45),(0x5ea3261f7cbdcd966,32,48),(0xcc016f290ef5cfac0,32,49),(0xa9a5a7bd65cc2121e,33,48),(0x26d1c88cf82d076d04,33,58),(0x6be90984a1598d0a,34,40),(0x440a09c9157fe2588,35,39),(0x3f9d02e47a1b50fb46,35,47),(0x660f94e299ad3bf252,36,51),(0x7f7509191a5b2ba7,39,49),(0xa1abf376bf3b845a,39,50),(0x1ecf4962e1f85da88,39,51),(0x2640badc34849394e,39,52),(0xe4064f956a2cf049,39,53),(0x338e5febce4ee315a,39,55),(0xb3eb23096035ff6d,39,56),(0x28ff2b6fd5d906ed0,40,58),(0x9a80f1a4c828e2e2,41,48),(0x2a0bf1c1efe9ada39,41,58),(0x2160c3349cefaf8ef2,43,51),(0x1ca5faf69ec38f3d40,46,56),(0x1a468ca5feb60985bf,47,51),(0x1475dcf932c3ad9f93,47,52),(0x3874f3837cbd21afdf,47,53),(0x2741fc78f61f1a740a,48,53),(0x8d4ce4e65746b8dfb,49,52),(0xa30cd0e494095476,50,50),(0xbaf5f85516858d924,53,53),(0xa476f606aa2442f63,53,57),(0x2086cce0045cc5f7d3,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12184 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12184

namespace W113Vega13.C00.N12185
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12185.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xa9eb5880185fbd2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x2038035fc4ae019a,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x3e04224613e1b3e8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x455b0bc149cda58,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x679241a816549de,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x71635efc23f21da,0x100101210000,[.raw 2 0x37dddff 22 0x13802012a01290128012701261421141a461601af11]⟩,⟨2,0xec4cd352f29e556,0x100102111000,[.raw 2 0x37df57f 21 0x13802030405340532052b021d02180215040e0f0f]⟩,⟨2,0x10b3c4d079cf7b76,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1370132012b060134020b04]⟩,⟨2,0x1507f5b5e430911a,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1370132012b020308012d02]⟩,⟨2,0x14055481a272bb82,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,0x164b5eaefd0916e,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d0201370132012b020308]⟩,⟨2,0x4d078e4be9fa6c0,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x114a0e899e64a2a8,0x110101210000,[.raw 2 0x35dddff 21 0x3c381e351e331e2e01290a200c16550f0131020304]⟩,⟨2,0xa0de25eecabf2d2,0x110101211000,[.raw 2 0x35ddd7f 29 0x78380a353c333730412e022878231420021c1614018c0301b417013102]⟩,⟨2,0x5604cf5ddf335b0,0x1011012000111,[.raw 2 0x1d77fd5 21 0x5340532052b021d02180215040e0f0f0138020304]⟩,⟨2,0x10e016ec7aaebc0a,0x1010010201111,[.raw 2 0x1df7f55 12 0x1310130012e022308013702]⟩,⟨2,0x13e2469e7702b486,0x121001010011,[.raw 2 0x377ddf5 23 0x13302053619350f32052e0a2b02120410040e32031e13]⟩,⟨2,0x1050b33b35c1d5a8,0x111001020011,[.raw 2 0x357dff5 21 0x133020538053605340a32021f04180210020d0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12185.length) := [(0xecc31656c0651304,1,26),(0x235ff98e9dfa36f8,3,13),(0x2828f379bd008d9c,3,15),(0x1fcd0121be8e3528,3,18),(0x1c11ccb208aaf6a40,3,24),(0x7273d6a7579520d4,3,29),(0x792c7bc2416df1f8,3,33),(0x1583dac473645206,3,40),(0x2bb8e84be4478f6c,3,41),(0x18bfed6f62fb4cce,9,39),(0xd747a1a5f234b38c,11,46),(0x43d9be1907682684,13,54),(0x14f1dbf161ce6a82,14,52),(0x2b58e758ce208770,16,34),(0x4e86177ad3a4ce20,16,35),(0x9111a5513623526,16,46),(0x23de6f21a7fefc24,16,48),(0xf6b633e0584dffc,16,51),(0x18bab47df6d3fd46,16,56),(0x2f895fdc51ad573c,18,50),(0x1a2a43ad206bbb9c,19,51),(0x4555395ea3e74e8,20,56),(0x1c48e5332618e54a,22,47),(0x18fa9fdc5179a050,22,48),(0x1a26af7db7a9421c,22,50),(0x102ebf063aae726e,23,50),(0x5d1761d79ab7ae10,24,47),(0xb32833177fdef9e,24,49),(0x33f45733ef998c50,24,50),(0xe56a4506f9154380,24,56),(0x44e51cc109efcf0c,25,54),(0x25d341fd511fa0c,26,43),(0x27c5e786a563c33c,26,46),(0x756f9bcd90c18dcc,26,47),(0x1631638c44cf4042,26,50),(0x56bb4a7e518fd78,26,54),(0x8cdd1757dab8cd8e,28,48),(0xa0d2ce7413e3d78e,28,56),(0xbc48286cfe42130,29,29),(0xfb4bb5f2864b836,29,52),(0x191be95609987efc,29,55),(0x422c87c3f4383e44,29,56),(0x2e46ca3b1996a1c0,30,48),(0x48be908fbdc92e50,30,56),(0x6d9dabf13f47d50,31,48),(0x3fcbc7a019431c0,32,47),(0x20003a0f0b30065a,32,56),(0x3f38906d5f54b620,33,48),(0x637c2c6dcc1a4140,33,56),(0xd846558532f816c,35,39),(0x235d863ed18aa5edc,35,46),(0x2313ed291c50ad8c2,35,47),(0x41d010aba56cb6c,39,49),(0x75362ffa99848bd,39,50),(0x9afa5404a361942,39,51),(0xc1b022a4cac254d,39,52),(0x21a7565faba22c4,39,53),(0x2c4d922bef308b5,39,55),(0x557abfdc2f04f27,41,48),(0xe7c26a8eff0b0c8,41,56),(0x133bd0086ffe4b8d0,43,51),(0x883794f73e3ccfc3,43,53),(0xc04f484479579007,46,46),(0xa586fafe79856d77,46,51),(0x192c8554c78eda0d2,47,51),(0x4c374d0fe24f759b,47,52),(0x91e07ca8c5321a1a,47,53),(0x60fb270cdc20a73,47,55),(0x64e626dfff5d7865,48,48),(0x7004056e3da4fd83,49,53),(0x594a4fb440e38d01,49,55),(0x6553e49b81d74c30,50,50),(0x40fae768bb97ca42,53,53)]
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
theorem conclusion : AffineWireTree.Solves t12185 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12185

namespace W113Vega13.C00.N12189
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12189
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12189.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x21073,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x25597,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x1df71,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,367,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,2484,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,73830,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,56930,0x2000100110100,[.raw 2 0x3fdf5df 10 0x13802012b020b020306]⟩,⟨2,0x2c9b4,0x120101001110,[.raw 2 0x37ddf57 27 0x136020a391937053519330f31052d0a2b01280a230c180a072817]⟩,⟨2,63050,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,61852,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,0x1bf89,0x110210001110,[.raw 2 0x35f7f57 10 0x13902012f012c012b06]⟩,⟨2,33208,0x120110001110,[.raw 2 0x37d7f57 23 0x139020f370535053405330a2b021c021906110a091413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12189.length) := [(14375,0,0),(28891,0,1),(28981,0,2),(28918,0,3),(28957,0,4),(29143,0,5),(28973,0,6),(28785,0,7),(29111,0,8),(28817,0,9),(28759,0,10),(28849,0,11),(28729,0,12),(14443,1,1),(28898,1,2),(28899,1,3),(28886,1,4),(28947,1,5),(29012,1,6),(28880,1,7),(28893,1,8),(28976,1,9),(28924,1,10),(28930,1,11),(28964,1,12),(14441,2,2),(28890,2,3),(28940,2,4),(28852,2,5),(28881,2,6),(28934,2,7),(28869,2,8),(28922,2,9),(28946,2,10),(28934,2,11),(28926,2,12),(14460,3,3),(28941,3,4),(28915,3,5),(28902,3,6),(28891,3,7),(28921,3,8),(28901,3,9),(28934,3,10),(28922,3,11),(28885,3,12),(0x25d31,3,25),(0x23e47,3,40),(0x2d545,3,48),(0x2a2c41,3,53),(14408,4,4),(28745,4,5),(28819,4,6),(29198,4,7),(28768,4,8),(29044,4,9),(28988,4,10),(28942,4,11),(29216,4,12),(0x26f037,4,55),(14248,5,5),(28827,5,6),(29350,5,7),(28497,5,8),(29174,5,9),(29169,5,10),(29021,5,11),(29461,5,12),(14470,6,6),(28963,6,7),(28823,6,8),(28945,6,9),(28992,6,10),(28973,6,11),(28971,6,12),(14188,7,7),(29341,7,8),(28604,7,9),(28648,7,10),(28758,7,11),(28288,7,12),(14251,8,8),(29181,8,9),(29167,8,10),(29010,8,11),(29476,8,12),(14353,9,9),(28766,9,10),(28846,9,11),(28484,9,12),(0x8cf54,9,25),(14403,10,10),(28896,10,11),(28578,10,12),(14456,11,11),(28748,11,12),(0x4e1bb5,11,34),(0x32aa8b,11,47),(0xe0fc9,11,49),(0x813730,11,54),(0x31bae,11,55),(14034,12,12),(0x50b00,13,35),(0x504b6,14,34),(98561,14,57),(0x1e69c,15,55),(10023,15,57),(0x726db,16,35),(26522,16,55),(0x1325e9,18,51),(0x2f3a3,18,52),(0x270aa,18,53),(0x456d6,18,55),(0x43d6f,19,35),(0x2be44,20,35),(85202,20,57),(0xff0bb,24,34),(11196,24,39),(56039,24,43),(0xb00ac,24,47),(0xb2779,24,57),(2271,25,35),(0x8a64a,25,51),(0x3eaae,25,53),(0x32bf0,25,55),(0x61b9a,26,35),(62859,26,55),(0x9567f,26,57),(93066,29,51),(0x9052f,29,53),(0x1bc65,30,55),(31802,32,55),(0x1b3f5,33,35),(38468,33,55),(0x20940,33,57),(37166,34,38),(0x248ddc,34,45),(0xab3d2,34,51),(0x127fd2,34,52),(51787,34,55),(0x10bc8b,35,43),(0x46f5b,35,48),(0x70dc4,35,49),(11880,35,55),(0x103def,35,56),(1290,38,57),(1575,39,44),(4228,39,51),(10757,39,53),(14707,40,47),(17457,40,54),(0xf78da,43,45),(0x151707,43,51),(0xbd7d6,43,52),(0x31ced,43,53),(84154,44,54),(76076,45,54),(0x7ed82,47,51),(0x7a1a9,47,53),(0xb68b5,51,54),(0x2ec64c,51,57),(0x16a2a6,52,57),(0xa9ca1,53,53),(0xb917a,53,54),(0x70f2e,53,57),(0x4e741,55,57),(0xf5c57,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2532e,![4,-1,1,0,-4,1,1,-1,1,0,1,1,-1]),(0x1c927,![2,-1,-3,0,0,1,0,4,1,-1,-1,0,-2]),(1104,![11,0,-2,1,-15,-27,-4,31,-28,20,17,8,40])]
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
theorem conclusion : AffineWireTree.Solves t12189 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12189

namespace W113Vega13.C00.N12191
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12191.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1adb2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,9871,0x1000100120100,[.raw 2 0x1fdf7df 10 0x1380201330207020306]⟩,⟨2,0x2b570,0x110102001110,[.raw 2 0x35dff57 8 0x136020139020704]⟩,⟨2,85005,0x110101020011,[.raw 2 0x35ddff5 8 0x133022404013a02]⟩,⟨2,33471,0x1001010121100,[.raw 2 0x1f7775f 8 0x13a020133022404]⟩,⟨2,67368,0x1001012110001,[.raw 2 0x1f775fd 8 0x139020704013602]⟩,⟨2,3432,0x11011001211,[.raw 2 0x3d75f75 10 0x1340209040138020b04]⟩,⟨2,90195,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x1bb6e,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,21811,0x10011001211,[.raw 2 0x3df5f75 10 0x134020138020b020906]⟩,⟨2,60130,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1350203040139020b020106]⟩,⟨2,21616,0x10110201110,[.raw 2 0x3dd7f57 12 0x13502030201060139020b04]⟩,⟨2,52949,0x1020110101100,[.raw 2 0x1fd775f 12 0x1350131012e020308013302]⟩,⟨2,0x23fa6,0x1001100111200,[.raw 2 0x1f5f57f 15 0x13a01380136012f0209020b012d02]⟩,⟨2,5745,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12191.length) := [(4964,0,0),(10105,0,1),(10298,0,2),(10020,0,3),(9876,0,4),(9459,0,5),(10024,0,6),(9284,0,7),(10358,0,8),(9287,0,9),(10591,0,10),(9993,0,11),(9669,0,12),(0x4ed3a,0,54),(5224,1,1),(10287,1,2),(9995,1,3),(9929,1,4),(9377,1,5),(10105,1,6),(9071,1,7),(9972,1,8),(9048,1,9),(10692,1,10),(10103,1,11),(9728,1,12),(88882,1,51),(0x2dbb8,1,55),(5442,2,2),(9960,2,3),(9858,2,4),(9620,2,5),(9266,2,6),(10466,2,7),(8815,2,8),(9765,2,9),(9507,2,10),(10016,2,11),(11547,2,12),(4968,3,3),(9976,3,4),(9982,3,5),(9998,3,6),(10014,3,7),(9942,3,8),(10012,3,9),(9999,3,10),(0x2c0f93,3,11),(9980,3,12),(0x3bcb9,3,14),(0x78878,3,15),(0x8db6c,3,24),(0xfa9e9,3,31),(26270,3,33),(0x182f03,3,46),(0x27c59a,3,47),(0xf53a0,3,48),(0x217f6e,3,50),(43994,3,54),(0x1a9c62,3,56),(4900,4,4),(10357,4,5),(9792,4,6),(10604,4,7),(10156,4,8),(10063,4,9),(9977,4,10),(9969,4,11),(9493,4,12),(5576,5,5),(9745,5,6),(10450,5,7),(10293,5,8),(10924,5,9),(8961,5,10),(10276,5,11),(9879,5,12),(5466,6,6),(8938,6,7),(11086,6,8),(9549,6,9),(11219,6,10),(9925,6,11),(8127,6,12),(5475,7,7),(9815,7,8),(10803,7,9),(8589,7,10),(9841,7,11),(11539,7,12),(0x290da5,7,55),(4907,8,8),(10743,8,9),(9666,8,10),(9795,8,11),(9644,8,12),(5578,9,9),(9200,9,10),(10054,9,11),(9942,9,12),(5459,10,10),(9765,10,11),(9594,10,12),(5166,11,11),(0x43fe9,11,12),(0x65831,11,18),(0x5057c,11,22),(0x83172,11,31),(0x20e39,11,33),(0x2bc7f1,11,36),(0x1f018,11,46),(0x4ee0f,11,48),(57486,11,50),(0x8a09e,11,52),(0x28db05,11,54),(0x16d505,11,55),(5644,12,12),(0x3f93b,16,35),(0x1c026,16,55),(43624,16,58),(11541,29,29),(0x347b2,31,53),(0x19b7af,34,44),(0x597ad,34,56),(0x2f6704,34,58),(0x346ecc,35,36),(0x15733e,35,43),(0x39d06,35,48),(0x6d6e8,36,51),(0x12fca3,36,53),(0x9e791,36,55),(0xdd5a3,36,57),(0x524c7,36,58),(19828,39,44),(22902,39,45),(17383,39,51),(9233,39,53),(41145,39,58),(0x42df7,43,51),(0x567be,43,55),(0x3439b,44,47),(0x610e6,45,54),(0x245b9,46,47),(0x4c80f,46,57),(0x3cf76,46,58),(0x18cd3c,47,51),(0x175403,47,53),(76723,48,53),(0x12d9b2,48,54),(0x75277,48,55),(0x9a280,51,54),(0x25824,53,53),(0xd831b,53,54),(0x32293,53,56),(0x113d5b,54,54),(0x6ec2c,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(562,![20,11,30,0,-40,-25,-8,17,-17,6,12,3,26]),(18018,![1,3,4,0,0,0,-1,-4,2,-3,-3,1,-1]),(18493,![4,2,-3,0,2,1,-4,0,-2,-1,2,0,0]),(599,![4,-2,-7,0,-7,-33,14,-5,25,-17,40,-26,-26]),(739,![7,19,33,0,1,-27,-23,-5,-27,-40,11,-1,29]),(0x1a74b,![3,2,0,0,-4,0,1,4,-2,1,1,0,-1]),(2278,![26,20,-3,0,-40,2,8,37,-23,14,10,1,-7]),(524,![14,21,-14,0,-5,-11,32,-40,0,-19,26,8,-30]),(328,![15,10,-20,0,19,9,26,-18,-40,14,-35,7,32])]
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
theorem conclusion : AffineWireTree.Solves t12191 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12191

namespace W113Vega13.C00.N12192
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12192.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x251e5eb62d2a3dff666ea2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1f8bc44b2e9ae7f152a00,0x1000100120100,[.raw 2 0x1fdf7df 10 0x1380201330207020306]⟩,⟨2,0x17fb7740b1b655116ff2e,0x110102001110,[.raw 2 0x35dff57 8 0x136020139020704]⟩,⟨2,0xb3c29303d3562759046f2,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13802012d0209020306]⟩,⟨2,0x11b09238e7d9987560c2b2,0x1000200111100,[.raw 2 0x1fff55f 10 0x13202013a0209020706]⟩,⟨2,0x352435e404dba9592c477c,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0xc74e53489124d2485406,0x2100100110100,[.raw 2 0x37df5df 10 0x138020b04012b020304]⟩,⟨2,0x865c0f8fd4b1acb49ea7a,0x1001210110100,[.raw 2 0x1f775df 27 0xf380f3505310f2c0129061d041a1e180a0e020d4b15013a020304]⟩,⟨2,0x18662d63e2c67637992eae,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x113089d43a3022dc9d2872,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x387b09b0d58d0246a8dc2,0x1100100110200,[.raw 2 0x17df5ff 10 0x138020b040134020904]⟩,⟨2,0x2a5140d0d7725467a97bc,0x120101001110,[.raw 2 0x37ddf57 10 0x1360201370209020706]⟩,⟨2,0xc8d75b90ef89858be8ce4,0x20110100100,[.raw 2 0x3fd77df 12 0x1350201330131012e020308]⟩,⟨2,0x98abbe63c6146ff1a7ee8,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,0x15c471f50a7d9ace14bb6c,0x10110200100,[.raw 2 0x3dd7fdf 12 0x135020139020b0203020108]⟩,⟨2,0x250c28977f24b203ab280,0x120110101100,[.raw 2 0x37d775f 14 0x135020b02030601330132012b06]⟩,⟨2,0xa4dc4dba4e0de27477574,0x1000110120100,[.raw 2 0x1fd77df 10 0x1380207040133020304]⟩,⟨2,0xd6293a5aadb418a41f906,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x1380209040134020b04]⟩,⟨2,0xdb907d741eba8f0888602,0x120101000011,[.raw 2 0x37ddff5 23 0x13a0205370536053505330a230618020e020d14030a13]⟩,⟨2,0xaf70a8ca23fbea830e12,0x120101001011,[.raw 2 0x37ddf75 23 0x13a02030405370536053505330a230618020e020d0a11]⟩,⟨2,0x8e1fd842248ffa833e45e,0x1021001010011,[.raw 2 0x1f7ddf5 14 0x1330132012b060135020b020306]⟩,⟨2,0xea9eb731bd3fe659711f6,0x10011001211,[.raw 2 0x3df5f75 10 0x134020138020b020906]⟩,⟨2,0x3f2b6ee3d219ac581467e,0x1101001210011,[.raw 2 0x177ddf5 12 0x139020b0201060135020304]⟩,⟨2,0x21592701139fc7223216,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x88a82be8a1207e6d67f64,0x1021010110001,[.raw 2 0x1f775fd 10 0x1370209020706013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12192.length) := [(0x2a10f9757e2d5a0140e18c,3,15),(0x6c6f64d01f093ca8c32da,3,38),(0xa6164d2c1bec4f2084ed8,3,40),(0x986bbf3209a30b7d21c66,3,42),(0xb79fe7bbb9fdcb5d1f208,9,17),(0x638b9fcbb7547d48efff2,9,39),(0x4e34592bf83ba74d5ec088,11,15),(0x4ac3ff4271056f6e6fadc,13,13),(0x593a9fa99ce556053b8fb6,13,55),(0x177c4c44a167f75a49d1c4,14,14),(0x2514fa4dc91fe733f4c4b6,14,45),(0x2622671952b863502bd7ca,14,52),(0x2c76cc86251d7d37ac714,16,35),(0x2f4ca4998a3b5372e87624,16,55),(0x1dd23cfdb179090fefde0,17,17),(0xc2e8ad709f878230408,17,54),(0x33d8af95f88d3f0598ceb8,19,35),(0x19b21cffe94ffdbe131ad6,22,45),(0x2492b91523a72ce2f6fcac,22,52),(0x1911523366c4b73de4116c,23,53),(0x14da054c7a662414bca594,24,24),(0xc9b484c55e14e7418390,24,28),(0x26ed1a2508325d4b367154,24,29),(0x615cb4763f490c4ed5872,24,38),(0x609a6498c5c93bcdff7e2,24,39),(0x3bd4aeadc716c64afa18c8,24,53),(0x4da1c0629dfc4ee3e1e9b4,24,55),(0x2fe6a46f4fe1a4d4a8d4f8,25,35),(0x596c2d01bc52ef62e25d2e,25,51),(0x75308093a72d3f80738ae,25,55),(0x1bf0edb0e4d4c47d9ee516,25,57),(0x82d889a3c65efb9322983a,27,58),(0x14165893af07f2408f19ac,29,29),(0xb6ec617c2be396edb72fe,29,53),(0x1681229d33e9e8f7f6f039c,31,35),(0x1c879ffa9adc5aef43a6ca,31,52),(0x218a0a67a63990a925f896,31,58),(0x6cdc6f65842a52fd48194,32,34),(0x1bb6b3377ca2d9c2ce1cce,32,53),(0x30807bb499951a00f3dd9a,32,58),(0x3a36b5c740d998555cb1c4,33,35),(0xb19390df2509b97bbc8aae,33,58),(0x2553eb91316793dbf8702,35,39),(0x12fc5bf4c4ee2a78fcc064,35,41),(0x1852fabb1c52fd91480944,35,42),(0x3007e4219657c172aead8,39,44),(0x741278c35fe354af92dec,39,45),(0x16d176632e11b4e525152,39,49),(0x951425a2d97999ddda156,39,51),(0x4badd428dd2bb8b7da56a,39,54),(0x18e4a16dd4ed3c6632fc0,39,56),(0x203234725c28aea85297,40,48),(0xc4ed9f9e1ab1eafd4e791,40,51),(0x88907364bcf2b7f522b6b,40,52),(0x2e3517e6cf09b6e455f52,40,53),(0x2d0ce37f14f0e54602ed6,41,51),(0xf3b189decbf4397fc7f79,43,52),(0x7d040c7695b9ff3759ba11,44,47),(0x606e96c6ebc4a2a13c2069,44,58),(0x3cf899f1b8f3d7a3d73262,46,51),(0x23e3f5fd0b60ab3fda0632,46,55),(0x284aeb53b8674022d1b1fc,48,53),(0x1fa6eacf47f7abaa96008,50,53),(0xa3077e0c7d27847a84df4,52,52),(0x6d17a13b1b9262d4d6b8a7,52,58),(0xa26167cfaaee3635418869,53,53),(0x26882a1202d236c732614,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12192 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12192

namespace W113Vega13.C00.N12193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,55070,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x32236,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x31555,0x20110101100,[.raw 2 0x3fd775f 14 0x138013501320601330131012e06]⟩,⟨2,41126,0x1020110101100,[.raw 2 0x1fd775f 14 0x138013501320131012e0a013302]⟩,⟨2,0x24376,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x1e551,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x316c9,0x120101001110,[.raw 2 0x37ddf57 26 0x136020f3846373735373323310328081a1c180816160d019115]⟩,⟨2,21345,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12193.length) := [(3438,0,0),(7283,0,1),(7017,0,2),(7659,0,3),(8246,0,4),(7639,0,5),(7397,0,6),(8256,0,7),(7397,0,8),(8542,0,9),(7855,0,10),(6859,0,11),(7615,0,12),(4059,1,1),(7242,1,2),(6880,1,3),(8409,1,4),(7336,1,5),(7536,1,6),(6957,1,7),(7850,1,8),(8571,1,9),(7784,1,10),(7672,1,11),(7150,1,12),(0x7a7f3,1,55),(3297,2,2),(7660,2,3),(8347,2,4),(7681,2,5),(7931,2,6),(7287,2,7),(8077,2,8),(8696,2,9),(7864,2,10),(7078,2,11),(7030,2,12),(4010,3,3),(6205,3,4),(8841,3,5),(8221,3,6),(8563,3,7),(7705,3,8),(7386,3,9),(7550,3,10),(0x78f9c8,3,11),(7356,3,12),(0x20dd36,3,47),(0x6d11f,3,48),(2966,4,4),(8724,4,5),(8246,4,6),(7068,4,7),(8128,4,8),(7577,4,9),(7419,4,10),(7583,4,11),(6585,4,12),(3335,5,5),(7011,5,6),(8160,5,7),(7116,5,8),(7059,5,9),(7730,5,10),(8192,5,11),(8895,5,12),(3437,6,6),(8768,6,7),(6763,6,8),(7388,6,9),(7766,6,10),(7688,6,11),(8725,6,12),(3187,7,7),(8810,7,8),(6909,7,9),(7391,7,10),(7969,7,11),(7041,7,12),(0xaabf2,7,55),(3336,8,8),(7537,8,9),(7746,8,10),(7688,8,11),(8655,8,12),(3283,9,9),(7419,9,10),(9045,9,11),(8126,9,12),(0xf3855,9,48),(3771,10,10),(7872,10,11),(7608,10,12),(33556,11,11),(6772,11,12),(0x168b2b,11,47),(0x36ead1,11,49),(0x582cc,11,50),(0x63fba9,11,54),(0x287a69,11,55),(3120,12,12),(0x23c75,13,55),(2710,14,34),(65564,15,55),(52136,15,56),(41840,16,26),(24098,16,44),(0x27a19,16,52),(0x2a724,16,55),(83670,18,55),(16616,22,48),(0x272e1b,24,34),(0x1fa1d,24,36),(0x21955,24,47),(7443,24,48),(46011,24,50),(67011,24,54),(38662,25,34),(74462,26,43),(12109,26,46),(23049,26,55),(0x1d543,26,56),(0x1ab95,31,56),(20345,33,55),(0x1fbf5,33,56),(0xe7a78,34,35),(0x375305,34,44),(0x3ed83,34,45),(0xf108c,34,49),(0xf38a1,34,52),(0x2fd24,34,53),(0x12f18c,34,55),(0x368c08,34,56),(0xfa0f0,35,36),(0x13c5e7,35,43),(0x2b3fe3,36,44),(0xff154,36,49),(0x30d28c,36,51),(0x227014,36,53),(0x21dd31,36,55),(0xf2b88,36,56),(7204,39,44),(4050,39,45),(66,39,52),(84465,41,56),(11539,42,56),(0x6ba19,43,49),(0x84977,43,51),(0x49145,43,52),(0x81bc5,44,47),(0x6ad16,45,47),(0xc8a2f,45,56),(81498,47,48),(0x6910e,47,50),(0x2029e,47,51),(0x68e40,47,53),(0x5caae,48,49),(0x4a403,48,55),(0x70c88,48,56),(0x6fe7d,49,53),(0x1daf1,49,54),(34534,51,54),(0xf7c58,53,54),(0x7a608,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(29088,![2,-2,1,0,-4,2,2,-3,1,0,0,0,0]),(11743,![2,-1,3,2,-1,-3,-2,-1,0,0,1,2,4]),(523,![5,34,11,-40,6,-9,-6,-25,1,12,-1,18,-11]),(87729,![1,0,-1,2,1,-2,0,-1,4,1,0,-1,-2]),(616,![6,1,-6,-23,-34,32,28,-26,27,10,-4,-13,-40]),(393,![32,23,33,-5,-18,-7,2,-24,3,-39,-10,40,10]),(880,![6,-15,12,40,-23,-4,-10,16,21,-32,19,-28,-11]),(928,![3,-17,-27,33,31,-15,15,-40,26,-3,0,17,-6])]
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
theorem conclusion : AffineWireTree.Solves t12193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12193

namespace W113Vega13.C00.N12197
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12197.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x28095e372003ac9b946a,0x1020010000111,[.raw 2 0x1ff7fd5 25 0x13902053a14370f350a2f1e2e50230a1d061c041814092815]⟩,⟨2,0x37134df2c324a4b1df1c,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13902012c0209020306]⟩,⟨2,0x184392d16b1b7f945fde,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x1fff133e4f7362e3909e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xf9e74e7dbe9a6b5a6cc,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0xa9892dd845683e6b51e,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0x19bad95f8c12412d3dc6,0x110210001110,[.raw 2 0x35f7f57 10 0x13802012f012c012b06]⟩,⟨2,0x1b62196aed7110265854,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x19c8d19b33e778306daa,0x110211000110,[.raw 2 0x35f5fd7 10 0x138012c012b06012f02]⟩,⟨2,0x1e78569a2854d7b22bae,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x2aa948fb3eb879614a0,0x10011200110,[.raw 2 0x3df5fd7 14 0x13a012c012b022308012f020b04]⟩,⟨2,0x28a98e8792863ccba328,0x20110001110,[.raw 2 0x3fd7f57 23 0x13a020a350a330532052f052e14230412040e020d0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12197.length) := [(0x172f4731b369a5526d0,9,39),(0x13970a57bde907079858,13,26),(0x4da1bb44a4b29b9163b0,13,51),(0x5b473e0d57d32df795e,14,57),(0x41cec3a93e24e366edb0,15,56),(0x89b1fb68886ae86ebf88,16,57),(0x240969b3ccdb539529a,17,50),(0x3d3c43afa1e46f945b48,18,18),(0x440b9bead38fd3137fba,18,57),(0x16b2cba28edb345bee8a,19,50),(0x3132249adb401b644bce,19,57),(0x6c2cae0fb286db3e9660,21,35),(0x1736950737058b1e92a2,22,55),(0xc0ecf1a4ba527d1e27b4,23,35),(0x36c96f6e37e84a9bbcf0,23,58),(0x183d7a0f395dd2de438,24,24),(0x29ac99ed803a3a5fc9e8,24,25),(0x1869384991635da85e8,24,56),(0x34b1d64c6550e610a7c,24,58),(0x22275b1f2da6e781162a,25,47),(0xa937c2f63e68f767852a,25,51),(0x5aef3174dd8387f4cb2,25,53),(0x5c65b280824f4fcf773e,25,57),(0x2c639f574e629b588f90,25,58),(0x24fdab625451be408028,26,34),(0xcc7cf1b5e3146525c710,26,35),(0x10e7332c8e3ffca445ee,26,51),(0x10e15370d9dab88650d58,26,56),(0xc4329757ad366d7a33c,26,57),(0x2074d99ba02e9e84f482,26,58),(0x727eba05ab9bbf7f9b00,27,58),(0x42cd8228c1f77dc48ad8,28,29),(0x3590b8c6ce9af03e9124,29,31),(0x4c52b7d82a994cdf3d80,29,44),(0x1c377289de1f4625a33a,29,52),(0x118bc05ce83cd322c420,29,53),(0xc2bc9a09de538d7bcd6,29,55),(0xfa8abdafcede94323e28,30,35),(0x77607fcbdd4b97e936ce,30,51),(0x355add6a57c816034e64,31,34),(0x2300114c3296469ecc,31,51),(0x77a8fc7f0050d3c9a282,31,57),(0x3b34d2a79a0286a22b70,32,34),(0xc163aee8c25b073a10f6,32,58),(0xdf4e9a24bc693501efa8,33,35),(0x1662bbfb555c4cd9ea30,33,56),(0x792cbc1eb036c67c1d6,34,38),(0x1684507d4674b44dfb458,34,44),(0xf646390ebd4b27958da,35,38),(0x193859de03f8f303113a,35,40),(0xbae9c24ad626bdafd24,35,41),(0x15e5b05c8d77636e7672,35,42),(0xaf79b305c55cf652906,38,47),(0x3278a47d3f269669eb0,38,55),(0x10804fecf12545663e0f,39,44),(0x7478b039aecfa30d644,39,45),(0x938d47db7533947538,39,47),(0xbca3bc59a195316eabe,39,51),(0x1e1abdb86b0b466f50c,39,52),(0x149bbfe69d8b8f2316bc,39,55),(0x27afb77a53cc3f9bb0,40,40),(0xd7a55db44013a59255b,40,47),(0x92239f78228709485e,40,51),(0xc0068c81b749ce8b9c6,40,52),(0x2c4cd2eb4ce5fc96472,40,53),(0x14b9c5497540774843ce,40,58),(0x75a967adfff5fa84f05,41,51),(0x84433316150a5cc3670,42,47),(0xf9af926425c86e85d197,43,52),(0x512000587c4a158f4e68,44,46),(0x66b790a71378a7321c5a,44,50),(0xca534ba6ddbf1325da08,45,46),(0xf0e96ece17bc7b53af6d,49,57),(0x530da80033bc1f041187,50,50),(0xfa7bd7403a4bd04cd3f5,50,55),(0x4a47231c448d8c735189,51,55),(0x490a27c3597429b228e5,53,55),(0xd14f3eaf8c8cc7bbf1ad,53,58),(0xf01fb1cb50b082e1945,54,54),(0x355feee8cfa6eefc5a9,55,57)]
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
theorem conclusion : AffineWireTree.Solves t12197 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12197

namespace W113Vega13.C00.N12200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x10508001f2b54f385bb6c0,0x1020010000111,[.raw 2 0x1ff7fd5 23 0x13902053c053705350a2e1423041d041c02180a030f13]⟩,⟨2,0x9b33ec200be7a5a2e0558,0x1020010001111,[.raw 2 0x1ff7f55 25 0x139020304053c053a05370a350a2e1423061d021c02180f13]⟩,⟨2,0x28cd5855cc39e655e8b2da,0x1001010100120,[.raw 2 0x1f777df 10 0x13c0201330224020306]⟩,⟨2,0xc7730c456bd2405baeade,0x110101011021,[.raw 2 0x35ddd7d 10 0x1330224020306013c02]⟩,⟨2,0xfbb2bba2199a5046deee2,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13902012c0209020306]⟩,⟨2,0x1e11def02199d06438b8b6,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0xb032c20bfbb3e40022346,0x110211000110,[.raw 2 0x35f5fd7 34 0x48d3b193701e13401c82e02ac2c642b09270126141f0a1d3c1b5019068719012f02]⟩,⟨2,0x7c1ad986cd683384f2a8a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xb9367d4a882320311b4,0x20110101100,[.raw 2 0x3fd775f 31 0x1350203040a3c053a0f392d33052f1e2e021a041606130211040e020d3c19]⟩,⟨2,0xc641850977e751fa49c68,0x10110200100,[.raw 2 0x3dd7fdf 10 0x13502013a0203020106]⟩,⟨2,0x55fade3f2c3dc62e15c8e,0x110101010021,[.raw 2 0x35dddfd 10 0x133022404013c020304]⟩,⟨2,0x187bf44359a0774e3a0ffa,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013a0138012b06]⟩,⟨2,0xc548f051c315cc642080,0x2100100111100,[.raw 2 0x37df55f 10 0x13a0138013206012b02]⟩,⟨2,0x8540bc200b2d6155e73d0,0x110101211001,[.raw 2 0x35ddd7d 14 0x13a01350133022404030a013c02]⟩,⟨2,0x66d42a6be25312c393ce8,0x10011001112,[.raw 2 0x3df5f57 10 0x13402013b013a012f06]⟩,⟨2,0x8a567d181028b05550f2e,0x10110200110,[.raw 2 0x3dd7fd7 10 0x135020104013a020304]⟩,⟨2,0x2bab1441b9e2e43591258,0x110210000110,[.raw 2 0x35f7fd7 29 0x13b02053605350a340a320f2f0a2b021d021c04190217061204112319]⟩,⟨2,0xe04e7cb3e8a35cc845ea0,0x210110000110,[.raw 2 0x3dd7fd7 8 0x13b02013a020304]⟩,⟨2,0x6906e321c108054932328,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0xc1998d21f957ca633680,0x1001200111001,[.raw 2 0x1f7f57d 34 0x12f02048d3b193701e13401c82e02ac2c642b09270126141f0a1d3c1b5019068719]⟩,⟨2,0x486c41acb68aacb98f670,0x1021001111001,[.raw 2 0x1f7d57d 25 0x13a0135023401330132022f022e012b042304090315013b02]⟩,⟨2,0x7d630d6a581519f8f8bc,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x4d5db3d13d97609adedea,0x1101001010211,[.raw 2 0x177ddf5 16 0x13a01390137013301320a0135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12200.length) := [(0x104c63c12b9b8d1a0fc092,3,38),(0x4e25d2ecfe923b5a53b3a8,13,57),(0x51e4565040e578c70e9820,14,35),(0x1a406a8f085c2f865610da,14,57),(0x12171aae8f3fec49bf800,15,50),(0x3da6cb198cf6cfdf4a280,15,59),(0x459ecd5ea750f5966702c,16,57),(0x22f4b709f867f32166a8bc,17,35),(0x4a7cee7c821cc6b92102e0,18,46),(0x1295efd6287103db95f09c,19,50),(0x205d168a00614e61d9d3dc,19,57),(0x587008f5c45ace7a68a8d8,19,58),(0x69f61594649e1b3b0b6e,20,59),(0x220a478d0735cc04fd40e,22,59),(0x36bf6c158c7687a20f9884,24,25),(0x765821271e9f55b84a6400,24,34),(0x5d8934c5e45edc17ffd238,24,36),(0x4469a979d3cb0f8c29b268,24,46),(0xf3ff3419e081994ce5ed2,24,53),(0x26e00ad8eb7402dbda51c,25,26),(0x5ac076a9536bef8a055c84,25,51),(0x993e769e25369ff8b10ea,25,58),(0x76b02a2e0c5ef8263939e8,26,35),(0x82cfe7a70d3d96111012aa,26,56),(0x9caffc878e5fe84b499ce,26,57),(0x3af5c4f89c8aa0dcdd3c58,27,34),(0x1e2563133663faaeec48dc,27,35),(0x418e18333c015a8bac8c7e,27,46),(0xe87d08639851b66317c84,27,59),(0x161ce2b250a700a92354c4,28,29),(0x5bffcca6a2b0bfc71d3ae,28,54),(0x6d182dec7d6f1251cfb12,28,56),(0xaf0ea1c3cc575db30b4b4,29,29),(0x7cdf52aa6e3aa9375aa98,29,32),(0x2c0a34a113dbba3e94fe3c,29,53),(0x6ad32c1014bbb88aeefd58,29,55),(0x837820d423db262c0a0ae,30,51),(0xaf626caca6d71203e84d6,31,46),(0x4230ed405b4d8f3ead19e,31,50),(0x3c70e1f49376f1b5209010,31,51),(0x6d084b0340dac3d0416ebe,31,57),(0xde18d96b2b6debb576518,32,44),(0x4e0f51f868984ffd9493a,32,54),(0x13cc241758585472abb3b8,32,55),(0x15b5b22885dd6c64af1aac,32,56),(0x47b5c453e059e33f5d89ec,33,46),(0x201d817d186c1fe3964164,33,50),(0x4d215cb327986988cf40d8,33,59),(0xc726cb21d7f8320bbe69e,35,38),(0x35d2725c6fb3ee1784e90,35,39),(0xf84e0837b97d2223b4434,35,42),(0xaf36082bc8ca5552c8325,38,56),(0x10b632b1314d10da1675c,39,47),(0x53740f882581e6da092c4,39,53),(0x4626e0121dccda452814a,39,55),(0x159a1bb224377c94a8feb,39,60),(0xc42f00d1e3b8e3b45ae0a,40,47),(0xb96964427dcab66c2013d,40,51),(0xa977e6a03d70561cc265,40,52),(0x681105394df68fcc53fa3,40,53),(0x4d7b54b396535cfb10201,41,50),(0x6ec7895baf38ffb6e930c,41,51),(0x70dd0b924cb0da0ad150b,41,52),(0x460467d66abf601b4f1e,41,57),(0x2215c21a8ca7b00c71748,42,50),(0x2ade5f351e1923b2ae269,42,59),(0x5d85e71bfd3a59ff7db09,42,60),(0x82b200bc857a6d682f0d2e,53,53),(0x1b7729c40e8e4a380556f,57,57)]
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
theorem conclusion : AffineWireTree.Solves t12200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12200

namespace W113Vega13.C00.N12201
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12201.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x430bb7c1cf4f7aff6ff5a,0x1020010000111,[.raw 2 0x1ff7fd5 25 0x139020a370a35052f0f2e2823061d021c02180a090a031415]⟩,⟨2,0x3c031880a8d0aa8ad4ffa,0x1010010000211,[.raw 2 0x1df7ff5 17 0x13902013c01370132012c02230409020d]⟩,⟨2,0x689d88bda2166f38f43ce,0x1010010001211,[.raw 2 0x1df7f75 10 0x139020304012c020904]⟩,⟨2,0x3b397bec88bd5feee8366,0x110101011002,[.raw 2 0x35ddd7f 6 0x13c02013102]⟩,⟨2,0x330c7ab759529ac69cba4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xa969edbcce24d21ccb9cc,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x5ec2a9f95e39c4135b3d0,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x9ed78a5cb587204176d82,0x120101011001,[.raw 2 0x37ddd7d 14 0x13c02013b0132012b022302090a]⟩,⟨2,0x3d6861c1df01ff2289b9c,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013c02]⟩,⟨2,0x5c5141e490e9e090a5552,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013a0138012b06]⟩,⟨2,0x2f788c27b1fa4eb542120,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0xa0f4659264e7f7caf10c,0x110211000110,[.raw 2 0x35f5fd7 34 0x48d3b193701e13401c82e02ac2c642b09270126141f0a1d3c1b5019068719012f02]⟩,⟨2,0xee50bef84c71e5d1a1bc,0x1100100110200,[.raw 2 0x17df5ff 12 0x13b013a0132060134020904]⟩,⟨2,0x7e27841224e155f71cd0c,0x1020010100110,[.raw 2 0x1ff77d7 14 0x13b0132012b022308013c020904]⟩,⟨2,0xa450cfef4bb09e4d56576,0x20110101100,[.raw 2 0x3fd775f 32 0x135020304233a41390a3773331432192f282e0227061a061302110a0d018219]⟩,⟨2,0x5be1bf8cd1f82f719f592,0x10110200100,[.raw 2 0x3dd7fdf 10 0x13502013a0203020106]⟩,⟨2,0x5311342afb27a6f6e58a4,0x110210000110,[.raw 2 0x35f7fd7 29 0x13b02053605350a340a320f2f0a2b021d021c04190217061204112319]⟩,⟨2,0x4357b38953258f60e946a,0x210110000110,[.raw 2 0x3dd7fd7 8 0x13b02013a020304]⟩,⟨2,0x30460b17aa1e87aca3ebe,0x2111011000011,[.raw 2 0x3575ff5 10 0x13a0138012b06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12201.length) := [(0x3ccb13f63054df2cc006a,3,38),(0x85e0f25197779698ec4d0,14,49),(0xaed7793b04b559ef1a322,14,54),(0x2736e130853c069a781348,14,57),(0xb6803e009b0e257a3749c,15,50),(0xeb0fb47471e69f024e020,16,50),(0x15e9f94974e7189ffd8012,17,50),(0x94d03f97ebb61405fca06,17,54),(0x66f332184b60af47bc1be,18,57),(0x9f525563145ea1e9c8d18,19,44),(0x14ebbe397b4d4144ed9cd4,19,57),(0x125ebbb4a7adfa41e5935a,19,58),(0x1effc1dcd6b547b80c08c,20,53),(0x6646dfe38560d51b42922,20,55),(0x3d234d342839d7711c5a2,20,59),(0x1162c5a6c3a4103fe71188,22,59),(0x8b613b0b4a93eaaeb068a,23,51),(0xbafb97b76a470df7e1340,23,53),(0x60c8aeca5413df583ff4,24,24),(0x5ef4c24ac45a072a69190,24,25),(0x251502d68c7d194be8f338,24,34),(0x50e6782bbba200a42cf64,24,47),(0xae3559c6e38a7466cad3c,25,26),(0x16923e4f7aa481e6358578,25,44),(0x83ab13e97f023eb6abebc,25,45),(0xe1097ccff932aabf9c6e4,25,51),(0x20177f4e0a27bebdb04962,25,57),(0xe76a03c521c63553fbb36,25,60),(0x28bb3eeeb19ae2cf572dc0,26,35),(0x2c82f3e8a59e0a826a07fa,26,56),(0x71f2cf21cf58f819ceccc,27,54),(0x8099ecce8fe29a4e870e2,28,53),(0x3aad3362eafa66d4626f8,29,29),(0x678f6ec09b5f1d74ac1b8,29,53),(0x2732c0922cdb29fc96dfcc,29,55),(0x659db9a6f38a5f821c7be,29,56),(0x28062d1dd415d09e7f41e0,29,60),(0x2461caec7896719365198,30,52),(0x583d2f2f6f76530be19ec4,31,35),(0x6b6bae6e6557cc8e6e65c,31,51),(0x2a3e7aa00b47e9b24da7a2,31,57),(0x11ded69b81ffb8a1ba930,32,54),(0x564fe6b54e512de781a0,32,55),(0x470952baeaa9b2139a0ee,32,56),(0x15f54d82d47ebf5b4289f4,33,56),(0x197c6e623d97b01134fa9c,33,59),(0x256cb47f0c465f0a47d16,34,38),(0x155ccb101576847786c7e,35,38),(0x1933ad1f90182542ff598,35,40),(0x99cec746d79ea08093c78,35,42),(0x13e0d488dd39ec5b8468b,38,55),(0x1212b5d511f67665ae393,38,56),(0x570ba12bb86989f71464,39,44),(0x2e9e8bced58a028fe949e,39,49),(0x1db16d6409ea45d155bde,39,51),(0x284dd39e3acf4b173585f,39,53),(0x3b6f8443d749cfc0307a6,39,55),(0x13c81f2579c3908e6bcac,39,58),(0x32a9cb3b4e6d7608b6005,40,51),(0x2fcceca91e692229923d9,40,52),(0x1fe24661b5c644997e2a7,40,56),(0x8e61d3012b4377edd91d,41,52),(0x1059626eb3d9997b58368,42,54),(0x2428654331771048dee31,44,50),(0x2f5edf8da3bacf5fe8c6ef,44,54),(0x1a12886079544154280fbe,46,55),(0x2581d6299f9dbdfbb637fb,50,55),(0x1e6b711a4288685e31d0de,51,55),(0x3e9f0a08c9869b2589a1bf,53,53),(0x2101334f0c43da39a050c,55,57),(0x13ee2c4b9838d9449781b5,58,58),(0xf269c5928af5241d7925e,60,60)]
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
theorem conclusion : AffineWireTree.Solves t12201 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12201

namespace W113Vega13.C00.N12204
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12204
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12204.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xb52213bf2e3070ea793b0,0x1020010001111,[.raw 2 0x1ff7f55 25 0x139020304053d053a05370a350a2e1423061d021c02180f13]⟩,⟨2,0x185052c44c9b897c3a6842,0x1001010100120,[.raw 2 0x1f777df 10 0x13d0201330224020306]⟩,⟨2,0x66e94a403804a8d3c9afe,0x1020010000111,[.raw 2 0x1ff7fd5 23 0x13902053d053705350a2e1423041d041c02180a030f13]⟩,⟨2,0xca7112e9e54a1a97005e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x38101fdff48815824020,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x131cafc3ffa0445a31ad9c,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x21ed18c34e978afc54b20,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x57b49611a96bf1e3b6826,0x110211000110,[.raw 2 0x35f5fd7 32 0x193d193923382d3705363235372e3c2d1e2c01271424121d0e1901871b012f02]⟩,⟨2,0x7986c784ff6147ed24512,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13902012c0209020306]⟩,⟨2,0x6b9fbfb4e2ab16faedcdc,0x1100100111200,[.raw 2 0x17df57f 18 0x13a0138013206013b01390137013501330a]⟩,⟨2,0x12c1caff7f98869ef87f66,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013c0133012b06]⟩,⟨2,0x7fd037bada4c115c0502a,0x20110101100,[.raw 2 0x3fd775f 31 0x1350203040a3d053a0f392d33052f1e2e021a041606130211040e020d3c19]⟩,⟨2,0x4e20f88423a1104ac2a4e,0x10110201100,[.raw 2 0x3dd7f5f 10 0x135020304013a020104]⟩,⟨2,0x8f6d67b29a7e545ebd196,0x110101211001,[.raw 2 0x35ddd7d 14 0x13a01350133022404030a013d02]⟩,⟨2,0x56f149426f07a85cf6c4c,0x110101010021,[.raw 2 0x35dddfd 10 0x133022404013d020304]⟩,⟨2,0x4339b9dd6649b3fdad902,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x1c56084401c640f91dbb8,0x1001200111001,[.raw 2 0x1f7f57d 32 0x12f02193d193923382d3705363235372e3c2d1e2c01271424121d0e1901871b]⟩,⟨2,0x1c3c8979620ecc6bbb67e,0x1001001210011,[.raw 2 0x1f7ddf5 29 0x53d0a3b0539053605320a23041d041902131413013c01350133020308]⟩,⟨2,0xc0dd6dcf0d1ca5fc725a,0x1001001110201,[.raw 2 0x1f7d5fd 12 0x13b0139012c020908013802]⟩,⟨2,0x4166a5d312b7da59c838e,0x10110201110,[.raw 2 0x3dd7f57 25 0xa380a360f35053405321422021d061902141e031915013a02]⟩,⟨2,0xa84e3c797940b105c0238,0x120110001110,[.raw 2 0x37d7f57 38 0x13802463d03b33b01913a01913902c53501ff334b3201b42e032903263a1d2c161e1503fe1b]⟩,⟨2,0x160fd87ba40331904396e,0x2001010100110,[.raw 2 0x3f777d7 10 0x13d02013a0130012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12204.length) := [(0x33a08b49ce1b236d1d82b0,13,57),(0x818876e0dd01b4aad5152,13,59),(0x19755666188b3516d20714,14,35),(0x57d52acbb2a3ebc8a7872,14,57),(0x8306ce637749642a85ff8,16,26),(0x4ca5613692cc8655ac20,16,44),(0x12faea4d3df147c0d9d9c,16,50),(0x984b3bb8569c1ae753350,16,52),(0x1696dbed921232fdac2218,16,57),(0x466aaa81568f3e4d7f6b8,17,35),(0x1aeefd90b6c65216dc9344,18,46),(0x14f92275b61ee037f41108,19,44),(0x13ae6f2a93b597350a3e8c,19,50),(0x99b4f677469520df265d2,19,57),(0x5ff4db28f0ace5891f3e6,19,58),(0x17f6d879d2303ea344fba2,20,56),(0x75cb2a1d49cf695941cb2,22,60),(0x4c66c5fa6ea3f3924090,23,51),(0x28cce88f056db0325439be,23,53),(0x20cd2d7281a84b7a446adc,24,25),(0x675e8d36a38b89d48bae40,24,34),(0x2f8548d8397737832c5470,24,36),(0x26937e38b0b70d7e008836,24,46),(0x2f33c4e35190367f3b036,24,53),(0x4fc3d4063d1091ce0fcdc,25,26),(0x302d35fc520df10b01ba44,25,51),(0x161bf1d67f4ff0ce0dff88,25,52),(0x399afe02f8bc5e428856,25,57),(0x377d904adace5ffb4d3188,26,35),(0x6c866074915096ee380c,26,54),(0x86b74e49fe393c1a9f394,26,56),(0xfe222ab02431ba0144b8,26,57),(0x32066d28b729b0777ce24c,27,34),(0x3a31c585f2d0a86415e2e4,27,35),(0x249436fe293d626677f99e,27,46),(0x109a373d27799d74c6f63e,27,54),(0x102279089c6efc4575e030,28,29),(0x1ebedc89cbab75280420e2,28,53),(0x36c4fcaf50243f00bad60e,28,56),(0x34edd400163f67c5380cc,29,29),(0x1e9414cfefdbfb9614fc,29,40),(0x98218c43c9bb198ef275e,29,53),(0x34f5e21608ad5413bbb0da,29,55),(0x5f025b53f5a1d987fa448,31,46),(0x8aeff9bf047eb26eab75c,31,50),(0x309fa4509dabd17fc0c312,31,51),(0x47b861e7c5534322bb37a4,31,57),(0x12b89c20a6a4bd4b877edc,32,44),(0x32b1cb4e23a4242286ca5c,33,46),(0x1ca68391061045e4c2b6a,33,56),(0x882f9e9a12914fc023c40,33,60),(0x6166f4a6dfe664f0f6094,35,38),(0x563d09652356d277bd4b2,35,42),(0x1365581cbf488bde528a10,38,56),(0x6fdecbfa158fbe903ad75,38,59),(0x2357ab4f4cc2a77e2c423,39,44),(0x29c5747513dbfc2fc41b,39,51),(0x922881159e4f4c160478,39,52),(0x37364fd99ae4ef58558c6,39,53),(0x8b9965096ab52aa63e4e,39,55),(0x73f56a3b21ad8215865f8,39,59),(0x491d335ec34f5d1fa8f50,39,61),(0x32345f927742712b6d5b6,40,47),(0x5aca3e3f15ba5b92b07c2,40,51),(0xc9aa55de3e93de168c490,40,59),(0x17a0a469bb76de0a872e7,41,50),(0x4ac98d1ca933a274e8052,41,51),(0x5a0666dc3515c2a629a7,41,52),(0x17626b99252bc1fad5cb6,41,59),(0x5720e066ac1cf8800db735,53,53)]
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
theorem conclusion : AffineWireTree.Solves t12204 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12204

namespace W113Vega13.C00.N12205
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12205
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12205.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x21bcc5a8d81bcae18cbe,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x569521141175059dafe,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x1ff84edaf714af1eebd4,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013c0133012b06]⟩,⟨2,0x9d19f549dad2392ca86,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x32bb9ae48a42145d4378,0x1020010000111,[.raw 2 0x1ff7fd5 27 0x13902053b0a370a350f2e1e230a22061d021c02180a090a031417]⟩,⟨2,0x3f05aeb963fbc6fc55ca,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13902012c0209020306]⟩,⟨2,0x50d0bd24980a1a08cfb8,0x110101011002,[.raw 2 0x35ddd7f 6 0x13d02013102]⟩,⟨2,0x1d275585bdcced8b11c,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x1066e2ff42276e123142,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0xf8ed5e3058324f0a4c,0x1100100111200,[.raw 2 0x17df57f 18 0x13a0138013206013b01390137013501330a]⟩,⟨2,0x481b460faa23102aa58,0x20110101100,[.raw 2 0x3fd775f 32 0x135020304233a41390a3773331432192f282e0227061a061302110a0d018219]⟩,⟨2,0x8b55828690eb2cdfcf0,0x10110201100,[.raw 2 0x3dd7f5f 10 0x135020304013a020104]⟩,⟨2,0x12efb4cace0f4a41b660,0x110110200100,[.raw 2 0x35d7fdf 12 0x13c0135013306013b020104]⟩,⟨2,0x1e7fdbaa803cf9d74c02,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013d02]⟩,⟨2,0x1bdb79be1eab12bc4f42,0x210110001110,[.raw 2 0x3dd7f57 6 0x13802013a02]⟩,⟨2,0x2d79235923f1b631de7a,0x120110001110,[.raw 2 0x37d7f57 35 0x1380201cd3b5f3a5539019b35019b3323323c2e0a2b012901260a1d0a15181401f01b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12205.length) := [(0x322e74a9e99d3ab2d2ec,3,40),(0x591a975a9435865e6db0,14,35),(0x5f5b90aa4e47771cc96c,14,54),(0x55284af0326a6701af92,14,57),(0x910e9bc78d7629c4524,16,52),(0x79bb57b03c68d9a5d2da,17,50),(0x2ffd36b4f9d6805a690,17,60),(0x88850280b3af2773990,18,29),(0x72581310b234e82df06a,18,51),(0x413afae1fefa1626d442,19,51),(0x1ca963feea386acc4ba,19,57),(0xa701430997584587fe2c,19,58),(0x465139ba24fe4b24b9f0,20,55),(0x4a22257ea8578b1e1fa4,22,56),(0x2980de857c8eea5610ae,23,53),(0x4fae43435d739447ca84,24,25),(0x11fbf70885463b94c00,24,39),(0x252d5924e69ad347abc4,24,54),(0x257e9056e97b404d5d2c,25,26),(0x97acc62ee892cb6f55b0,25,44),(0x27049c9bc1cc47f41832,25,45),(0xf71cae44ecb1fdaf0aca,25,51),(0x67bf71b27f23d5e4d504,25,52),(0x1c6995b4f9ebe8a41caa,25,53),(0x9c2fe23108605d4203f6,25,57),(0x5ae64ee60876c2ef760,25,61),(0x1028055f2c666da869c2c,26,35),(0x8abdc34461348f336740,26,56),(0x7c4de3c10d04805ff2d4,27,35),(0x1358d18d94ab5bf7288,28,29),(0xbff854aa32555fc66f4e,28,53),(0x91a41ae547a3b9540be8,28,56),(0x56ae0f64d1e3c0654af2,29,53),(0x8322762c4112600afbb2,29,55),(0x126b00964e1c4e512b692,29,61),(0x3b7abe4d4cd8c99ec8d8,31,35),(0x44cce6afbbf2ac53db00,31,57),(0x1bb307c1b273eb6a24e0,32,54),(0x7b4adbd3048c6f8696cc,32,56),(0x7b23a42b0d2c91e6378,33,54),(0x2e561c54ec09c7c46aa,33,56),(0x10564e4b1a3bdbf1c6cc,34,38),(0x9750e64a2825950bcae,35,38),(0x1acf81e81104dee8fc9c,35,42),(0xcfd033f972852ff06c9,38,55),(0x168cfc3a20d03485cec,38,56),(0x17567ed38484a023b572,39,44),(0x517adc41d8f982f70b6,39,47),(0x46ec086d051b0a0e666,39,49),(0x2090e18fefbbc41ba6bf,39,51),(0x1422ac9f2450a0c2037,39,52),(0x160bb18fdeb4c5f9bb2a,39,53),(0x1130a752cb0984a1358a,39,55),(0x938a0fef4036a5b0c0c,39,57),(0xd5121effa8faa098c4f,39,58),(0xb75df761c6003b57c22,39,59),(0x7c79fdbda0ef0d8de23,40,52),(0x12a009fb484c1022ec66,40,59),(0x1964793a4a0a2957903,40,61),(0x56b5d85c5d8ef51bd3,41,52),(0x5fefc7e6c5d55432256,41,59),(0xe096e76dc77d8daa42e,42,57),(0x104f23f8a331ffc860cd9,44,50),(0x47b573482b22039b4c32,44,54),(0x13e292ce576bb30ccce5a,46,48),(0x377b0e2ad02485ed6fe7,46,52),(0x6b7e7e99a94931e1a953,46,55),(0x13f5dab1c8c4904b4eaf3,46,60),(0xc073f59b15697080f4a3,49,57),(0x4b6e631de55181047877,50,50),(0x4cf9c79041b9d65a154d,50,55),(0x6798d45cb34126c2f686,50,60),(0x3712bf65d9156a4fc753,51,60),(0x6d0e0d143a88da30d894,53,53),(0x1e69f97f831c76b4dd7e,54,60),(0xf4f06f4e29a2c4785e09,57,60)]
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
theorem conclusion : AffineWireTree.Solves t12205 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12205

namespace W113Vega13.C00.N12206
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12206.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x399017b9d06a81c7038,0x1010010000211,[.raw 2 0x1df7ff5 12 0x13902013b0138012c020908]⟩,⟨2,0x463ead3108bf223fb30,0x1020010000111,[.raw 2 0x1ff7fd5 27 0x139020a3c0f370a35142e1e231422021d041c021802120a091917]⟩,⟨2,0xba01e257b0ade66888,0x1100100121100,[.raw 2 0x17df75f 12 0x13a0138013206013c020704]⟩,⟨2,0xa264636586e19e0266,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x258e9201c769418b692,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202013a0138012b06]⟩,⟨2,0x14490f03c561b626d60,0x110211000110,[.raw 2 0x35f5fd7 10 0x138012c012b06012f02]⟩,⟨2,0x3a4938ea524ca844c60,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x1a51db0cbb0ec2f4616,0x11011000211,[.raw 2 0x3d75ff5 23 0x13c013b013901370135012d0209020f013a0138013206]⟩,⟨2,0xcc21776902e727bbce,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x96a00788a072311384,0x2111011000011,[.raw 2 0x3575ff5 10 0x13a0138012b06013202]⟩,⟨2,0x42ff906ea3abf0b81f0,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13b0138013506013a020104]⟩,⟨2,0x19be717c17d055d4044,0x120101001110,[.raw 2 0x37ddf57 34 0x13602693c373a01913937352d3308285a2301c822021a3a180216020f160d01ff1b]⟩,⟨2,0x271df1fd7383256ce0,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x12f25157aea821a7774,0x110210001110,[.raw 2 0x35f7f57 10 0x13802012f012c012b06]⟩,⟨2,0x237c9995f000e80c72e,0x110110002110,[.raw 2 0x35d7fd7 6 0x13802013b02]⟩,⟨2,0x436ef19df4a55b6bfe,0x120110001110,[.raw 2 0x37d7f57 33 0x1380203db3c193b03db3a193901fa3501e13201e12e092801275a16501505bc17]⟩,⟨2,0x1c7f9157db230b01a4,0x11011020011,[.raw 2 0x3d75ff5 12 0x13c020704013a0138013206]⟩,⟨2,0x9c570b21ed91578408,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12206.length) := [(0xd85f0ebbc8d2fdf330,3,41),(0x7e770a6dbda018a18cc,14,57),(0xc322d87cc4b0b174a6,15,56),(0x1bf3e6b422ae0fd9910,16,45),(0x604a07b77ad0e057680,16,57),(0x99427681ceebd28f9c,18,18),(0x205b513a82f805367e0,19,50),(0xcec530d0332e0479cc0,19,58),(0xbda777afb1ad9c1493c,22,56),(0x368e7951d6c4dd3675c,24,24),(0x1284b324f1c7a01a6a8,24,25),(0x6e1be317d11349ddb28,24,60),(0x2ac8f9ffc3decc94784,25,26),(0xd07f2bb436bb58cd15c,25,34),(0x91467f317f34f1fbeb8,25,35),(0x659eb9cb2213915e42,25,50),(0xa697deabc2e69ae0ed6,25,51),(0x984241fc3684ffdb6a4,25,57),(0x53f08235b28424419ea,25,60),(0x12e93dfcff8a7680758c,26,35),(0xfe1cbd98f3bd56e9e66,26,56),(0x78265bfe48b8e78f2fa,26,57),(0x169426d1d585f1681a6,26,60),(0x670a602d187095b8764,27,34),(0x93229eb9a05f4aa9314,27,35),(0xc58a8afcfbde39a848a,27,60),(0x97ee4e270301f6e7e54,28,56),(0x926730ab52d6353362e,28,60),(0x1364ce9e78988250a64,29,48),(0x48bf55ac8d541a4a226,29,52),(0xf14702a57b80f285244,30,34),(0xcb8b7a21a8e7ce06872,30,60),(0x12855c04319fc1b98130,31,34),(0x58cf07ea0ca3336e83c,31,35),(0x439384adadf28fbdc70,31,57),(0xb7145ac6e4dcce299f0,32,34),(0x294979fe178f431b0b0,32,56),(0x3a30c2763e34858d57c,33,35),(0xd878f250f446542771c,33,56),(0xc8959b190340cfcfec,34,38),(0x27f84e0eee5ab47579e,35,38),(0x259d12e255163931668,38,56),(0x81d3dcc021c51735cf,38,60),(0x1556feae9f864512096,39,44),(0x89be054c4e5ef55a97,39,45),(0x47e0864851e940444b,39,47),(0x4ef9807cc3b2941f52,39,53),(0x1d1d9f5e7d3aff9daef,39,55),(0xc1f452c3d9c7b784eb,39,57),(0x7cbffd02db99946d23,39,58),(0x10710c2c1899b1a4b07,39,59),(0x2e269a929d105837c1,40,47),(0x10783dcbdb9772a3bab,40,48),(0x1089e58af8dfac1e3ce,40,53),(0x2f2d5d67040c5c98bd7,40,59),(0x11ddfc275c8dc0f996c,40,60),(0x13a7a841e0c00082a37,41,56),(0xb72124548489ee7f3f,42,47),(0x6f63eeea879fe86165,42,56),(0x262bfecb49d7fd037dd,43,45),(0x15d477166a99cbd90d5e,43,52),(0x7d27624b0d0d35bbb88,44,46),(0xe8c2a33d7c831c7d52,44,47),(0x30cf368022b9a9b5a86,44,50),(0xf9caa2796775902c058,44,54),(0xb99beb9720f7e8b09da,44,60),(0xb9bb9cf3689e7c482c7,45,46),(0x71ddd5834239bbf401c,46,48),(0x781d0d71561004e4ee3,50,50),(0x6c830ee807c4ad0d731,51,55),(0x9c9b085627dcf369a21,53,53),(0xdc17757d548dc5c169,54,54),(0x14f9f952775478e74cf,54,58),(0x2553478544305023a5a,55,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t12206 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12206

namespace W113Vega13.C00.N12208
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12208.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2fae84dc7fd319562,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x54be31e230fe1cdc4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x9c5fbc0993ad57b1a,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13a02013902]⟩,⟨2,0x793b7d5b1b34b4846,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x62d3c6e6104c342f6,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x124c786dd19dd12ca4,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201390132012b06]⟩,⟨2,0x4096d675839add0d6,0x1020010001111,[.raw 2 0x1ff7f55 23 0x13a0205390a350533052e05251423061d021802111413]⟩,⟨2,0x116c7a3a4eaa5dd38,0x1020110101100,[.raw 2 0x1fd775f 31 0x3db3a039035039032032a10280d2703261e201e171e141e1007b617013302]⟩,⟨2,0xd6c46e61d5ddddc98,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,0x187bfc7d0f9ae80a,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x67e428e63334b5a9a,0x110210001110,[.raw 2 0x35f7f57 10 0x13802012f012c012b06]⟩,⟨2,0x24313ca604bfec140,0x110101211000,[.raw 2 0x35ddd7f 19 0x239013501330130022e02240423030f013102]⟩,⟨2,0x30069577a4a0bc2aa,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x488b714039b215864,0x1001010200111,[.raw 2 0x1f77fd5 19 0x131020239013501330130022e02240423030f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12208.length) := [(0x259146f1770a096404,0,25),(0x56a4689dd1b38180e,0,46),(0xb1cf7200622fc5c6c,13,58),(0x1e9927068a541880da,14,54),(0x2043694a69a24b5d84,14,56),(0x8bbafccd4bf403b32,16,50),(0x4d829f305b0d30f36,17,54),(0xa2a109365267443da,18,54),(0x151876f55af958454c,19,50),(0xd0e4d8e048deaa4d8,22,35),(0x257ad265e4c86a6aa,22,53),(0x63385eb89012b3cb8,23,35),(0x683c49444ccd710060,24,35),(0x6f7117d60d2d34cf2,24,43),(0x108ce22df40b7acb8a,24,56),(0xaaf9c06976066de3c,25,26),(0x49b34d36d8288fb3e,25,44),(0xaa6bd2004f29e1dd2,25,45),(0xe845842ed1f55229e,25,48),(0x1937535e37c885fd20,25,51),(0x178d9de4923e02ab5a,25,53),(0x8df1559c6329350ae,25,58),(0x18431eddd83f2593f0,26,35),(0x1f1ca104fb0114d808,26,43),(0x532f332692bedacd8e,26,56),(0xc47c9e058d6ead0f8,27,54),(0x855a951e0c06920e0,28,35),(0x5a4ad5c35d8fd446,28,57),(0x1b4227f336ca575ca,29,47),(0xafb2b9af6c3d2b686,29,48),(0x3598d94a0252148c0,29,53),(0x11d279a12efe9636e8,29,57),(0x1fefc526982a50a768,30,35),(0x77dbc60d8f238f56e,30,53),(0x5baa90c8391fc865b0,31,34),(0x2942985205fd57ba80,31,35),(0x168ca8e28c1d296c1a,31,58),(0x13dbf8f72c054fa4dc,32,35),(0xcdc5e7cfc3254fae0,33,34),(0x4178f8fb4d219b2612,33,56),(0x18d9e339b67cbb674,34,42),(0x1d694250ebf8c417c,35,38),(0x1b678b7b37def8b9e,35,42),(0x27bd4b5def143e3dc0,36,48),(0x2fed1964a6fddd01f,38,56),(0x14eda51763fbe60dc,39,50),(0x11dd85424c22974c6,39,51),(0xa33d7fb79eea729b,39,53),(0x1b80d71cdf6e8c1f9,40,51),(0x16ef29dbba3c05387,40,52),(0x1d272f3cf8f528ae0,40,58),(0x30c29db75271c442a,41,51),(0x24a052edcb538de25,41,58),(0xafbf1bcc84e401769,43,51),(0x50088b5927c7bf122f,43,52),(0x27f6d054abaeb03d3d,43,57),(0x185f4648a9e5440f1c,44,46),(0x1957267b963bf280f3,44,54),(0x2b8400c8b9418f099e,46,47),(0x13208b692c12f058fa,46,51),(0x361c3c9cb6af1c5d95,46,52),(0x4e0194cb3396624f4d,46,57),(0x39c9ed140c67436737,47,47),(0x4f00ad1b5fa1f3fe03,47,57),(0x519dc04e9770437578,48,53),(0x270c4e1cabe1524d12,49,49),(0xb8f5e0ffc8c0fe452,49,54),(0x237c5487ecb987a560,50,50),(0x2157e67091272b6163,51,56),(0x886a76017ad598c37,52,53),(0x1a10a214fc925f8af,52,56),(0xc86c10a37e4fb7d02,52,57),(0x25ff9551706842b2da,53,53),(0x3f80b8d5200449232b,53,56),(0x8d95e6aed4ec0be648,53,57),(0xd599cbf3d114b7457,54,54),(0x236fdf910b68c1ba98,54,55),(0x3a73400c5d716152a6,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t12208 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12208

namespace W113Vega13.C00.N12209
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12209
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12209.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x21809,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,75428,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,16583,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,76134,0x1000200111100,[.raw 2 0x1fff55f 14 0x13202013a0138012f012d012b0a]⟩,⟨2,0x2c7ed,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201390132012b06]⟩,⟨2,0x1c9f4,0x1010010201111,[.raw 2 0x1df7f55 12 0x1310130012e022308013a02]⟩,⟨2,71176,0x110101211000,[.raw 2 0x35ddd7f 19 0x239013501330130022e02240423030f013102]⟩,⟨2,0x267df,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,52616,0x1010010201110,[.raw 2 0x1df7f57 16 0x1380132012b022308013a012f012d06]⟩,⟨2,9371,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1390132012b06012d02]⟩,⟨2,60193,0x110210001110,[.raw 2 0x35f7f57 10 0x13802012f012c012b06]⟩,⟨2,7526,0x1001010200111,[.raw 2 0x1f77fd5 19 0x131020239013501330130022e02240423030f]⟩,⟨2,36598,0x101101210001,[.raw 2 0x375ddfd 16 0x13a012f012d0601380132012b022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12209.length) := [(2609,0,0),(3666,0,1),(2601,0,2),(3242,0,3),(3628,0,4),(3835,0,5),(2116,0,6),(4350,0,7),(3804,0,8),(2384,0,9),(2284,0,10),(3497,0,11),(3149,0,12),(2272,1,1),(3745,1,2),(3241,1,3),(3128,1,4),(2945,1,5),(2536,1,6),(3026,1,7),(2920,1,8),(3654,1,9),(2624,1,10),(3329,1,11),(4181,1,12),(2157,2,2),(3260,2,3),(2391,2,4),(2722,2,5),(3472,2,6),(2297,2,7),(2709,2,8),(4026,2,9),(3271,2,10),(3440,2,11),(4434,2,12),(0x4e1963,3,3),(3250,3,4),(3209,3,5),(3243,3,6),(3253,3,7),(3254,3,8),(3255,3,9),(3250,3,10),(0x20787b,3,11),(3238,3,12),(0x52bbd,3,28),(0xb726e,3,32),(0x284f13,3,46),(0x3039db,3,51),(0x178b4b,3,53),(0xec33d,3,54),(19476,3,57),(2021,4,4),(3591,4,5),(3114,4,6),(3806,4,7),(3637,4,8),(2579,4,9),(3026,4,10),(3117,4,11),(2233,4,12),(1821,5,5),(2925,5,6),(3933,5,7),(3653,5,8),(2815,5,9),(3203,5,10),(3100,5,11),(2628,5,12),(2066,6,6),(2684,6,7),(2927,6,8),(3460,6,9),(4029,6,10),(3316,6,11),(3293,6,12),(2140,7,7),(3911,7,8),(2405,7,9),(2812,7,10),(3091,7,11),(2213,7,12),(1831,8,8),(2825,8,9),(3185,8,10),(3092,8,11),(2586,8,12),(2147,9,9),(3426,9,10),(3025,9,11),(3868,9,12),(1847,10,10),(3121,10,11),(2785,10,12),(1850,11,11),(3784,11,12),(0x301b90,11,54),(2426,12,12),(0x111d46,12,52),(0xb0047,13,35),(63211,13,48),(1699,13,52),(0x26158,13,56),(0x5e3ed,14,56),(74099,15,35),(0x68880,16,50),(42409,20,50),(0x45268,21,56),(0xc79ef,24,35),(67929,24,36),(55135,25,34),(16600,25,48),(0x7aff1,25,50),(0x2b0bc,25,52),(0x3e45d,25,56),(0x76c68,26,34),(0x251b2,26,35),(0x434df,26,43),(48298,26,46),(53788,26,50),(0x7a7b2,26,56),(0x21e27,29,56),(0x1f524,33,56),(21877,34,40),(0x77535,34,48),(0x141ca4,34,52),(0xa872f,34,53),(33345,35,40),(40535,35,42),(0x6a782,35,45),(0x60ce0,35,48),(0x12797f,35,49),(0x5e464,35,53),(0x2cae78,36,51),(0x339ff,36,52),(0x3d7f7,36,53),(30765,40,48),(0x42aa4,43,48),(0x1211ed,43,51),(0x1733a5,43,52),(0x72fa6,45,52),(0x32425,46,51),(0x70354,48,50),(0xae451,49,52),(0xa0e50,49,56),(0x78a21,50,50),(0x8b894,50,52),(0x86e0f,50,54),(0xcd50c,50,56),(0x4e84d,51,54),(0xbe289,51,56),(0x64c33,52,53),(0x15c30d,52,56),(0x2485e,53,53),(0x1697de,53,54),(0x10d6bd,53,56),(0x46cf8,53,57),(0x2de4b,54,57),(0x113109,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(410,![4,-6,1,0,-17,21,16,-9,21,3,-19,-2,-40]),(799,![16,5,-7,0,-18,11,-40,24,11,27,-1,-32,3]),(600,![1,10,-22,0,40,-18,-22,22,-18,-18,15,-3,21]),(1010,![5,-40,-22,0,6,14,12,18,14,-25,12,2,-27]),(781,![30,15,8,0,-6,-7,-19,6,-7,-10,-12,18,40]),(2186,![2,-4,1,0,-4,2,2,-2,2,-1,1,2,-1]),(389,![40,5,-24,0,16,26,-18,27,26,-20,-25,-4,-39])]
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
theorem conclusion : AffineWireTree.Solves t12209 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12209

namespace W113Vega13.C00.N12212
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12212
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12212.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4f09c38,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x958b7d1,0x110102001110,[.raw 2 0x35dff57 8 0x136020138020704]⟩,⟨2,0x6b15c2c,0x110101011002,[.raw 2 0x35ddd7f 6 0x13a02013102]⟩,⟨2,0xe3c501,0x110201011001,[.raw 2 0x35fdd7d 12 0x13a0201390137012b022208]⟩,⟨2,0x82b9dbe,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,0x5402d4a,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1350203040138020b020106]⟩,⟨2,0x1e50f22,0x110110201100,[.raw 2 0x35d7f5f 12 0x135020b0203060138020104]⟩,⟨2,0x7fe1596,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x4525758,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x139a8d3,0x1001210100110,[.raw 2 0x1f777d7 12 0x1390137012b022208013a02]⟩,⟨2,0x3549889,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x18d3ab4,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x238f570,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,0x1c69c30,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12212.length) := [(0xaf9d5,0,0),(0x15f67c,0,1),(0x15f0c2,0,2),(0x15f0fe,0,3),(0x15f610,0,4),(0x15f893,0,5),(0x15f58a,0,6),(0x15fb62,0,7),(0x15f34e,0,8),(0x15fdcc,0,9),(0x15f50b,0,10),(0x15f3ce,0,11),(0x15f2d5,0,12),(0x67f57729,0,54),(0xafb34,1,1),(0x15f436,1,2),(0x15f553,1,3),(0x15f60a,1,4),(0x15f367,1,5),(0x15f31e,1,6),(0x15f836,1,7),(0x15f360,1,8),(0x15f7aa,1,9),(0x15f8d1,1,10),(0x15f794,1,11),(0x15f8ed,1,12),(0xaf8a1,2,2),(0x15fce1,2,3),(0x15faf0,2,4),(0x15f02d,2,5),(0x15f53e,2,6),(0x15f49a,2,7),(0x15f651,2,8),(0x15fb89,2,9),(0x15f869,2,10),(0x15f71c,2,11),(0x15f8fb,2,12),(0x36fa480,2,54),(0xafcd5,3,3),(0x15f612,3,4),(0x15f62f,3,5),(0x15f1ff,3,6),(0x15f359,3,7),(0x15fc76,3,8),(0x15f127,3,9),(0x15f236,3,10),(0xe6f2f3bd,3,11),(0x15f67c,3,12),(0xb5ce25d,3,16),(0x119ade0f1,3,34),(0xb7d54c7b,3,46),(0x867a8251,3,48),(0xaa1038fa,3,53),(0x538e217a,3,57),(0xaf94c,4,4),(0x15f68b,4,5),(0x15f3a2,4,6),(0x15f63a,4,7),(0x15f591,4,8),(0x15f0a1,4,9),(0x15f6f1,4,10),(0x15f27a,4,11),(0x15f703,4,12),(0xafa33,5,5),(0x15f6cb,5,6),(0x15f85b,5,7),(0x15f48b,5,8),(0x15f837,5,9),(0x15f8be,5,10),(0x15f674,5,11),(0x15f540,5,12),(0xafbd9,6,6),(0x15f398,6,7),(0x15f5d2,6,8),(0x15f266,6,9),(0x15fa81,6,10),(0x15f5cc,6,11),(0x15f417,6,12),(0xafc90,7,7),(0x15f75d,7,8),(0x15f62d,7,9),(0x15f1b3,7,10),(0x15f810,7,11),(0x15f185,7,12),(0xafc64,8,8),(0x15f6f1,8,9),(0x15f4c9,8,10),(0x15f0ad,8,11),(0x15f658,8,12),(0xaf5bc,9,9),(0x15f773,9,10),(0x15f7b8,9,11),(0x15f320,9,12),(0xaf5c1,10,10),(0x15f7f1,10,11),(0x15f680,10,12),(0xafa37,11,11),(0x15f793,11,12),(0x42dadd68,11,34),(0xdf29a7ff,11,35),(0x568f1125,11,48),(0x1cd3ebe5b,11,54),(0xafa2a,12,12),(0x39874f1,14,54),(0xdc2a496,16,35),(0x4cd1478,16,52),(0x75647db,18,51),(0x6a8f5970,24,34),(0xa729803,24,36),(0x3c8cb3d,24,43),(0x36f677b,29,56),(0x385041f4,34,44),(0x3c6d1a98,34,45),(0x3a227088,34,50),(0x349f1aeb,34,53),(0x16d4f037,34,55),(0x55f6093f,34,56),(0x68d1f8f,34,58),(0x81bf725d,35,36),(0x5c097a54,35,43),(0x72ef5d22,35,47),(0x1486c6d6,35,49),(0x30e7eab5,35,55),(0x7421079a,36,51),(0x3d594df8,36,53),(0x2eaf62d6,36,56),(0x35088ec3,36,58),(0x14f6529,39,51),(0x14792f,39,52),(0x3234d8,39,56),(0x3b6678,39,58),(0x1950e562,43,45),(0x1b9a4c74,43,51),(0x1c5fa906,43,53),(0x16a3202b,44,47),(0x8ffb8e,45,54),(0x16c85753,46,55),(0xb04d147,46,56),(0x1cb902ad,47,51),(0x7e4f227,47,53),(0x58b406f,47,55),(0x2f837304,47,58),(0x7a622,48,53),(0x195d3b48,50,54),(0x25abd398,50,55),(0x20815149,51,55),(0x3979d451,52,54),(0x104b5f73,53,53),(0x72705c3a,53,54),(0x94af757,54,55),(0x12ef56cd,54,56),(0x4a6a7a9,54,58),(0x2ec49598,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(33020,![19,22,28,-14,-1,17,15,-29,0,-29,-40,16,-7]),(0x782369f,![3,-1,-2,-3,0,2,0,2,-4,-2,2,2,0]),(0xa01a6,![11,-33,-24,1,31,-11,-7,-28,40,-20,9,31,1]),(0x6d889,![40,-8,27,-2,-34,-14,-15,16,-17,-40,28,1,38]),(0xefa38d,![1,-4,-3,-1,-2,0,1,2,3,0,3,-1,-3]),(0x6626f,![13,-40,-27,-8,-24,4,8,22,32,4,31,-5,-33]),(0x80a15,![13,14,-36,39,12,-19,-12,34,-40,40,26,-4,8]),(0x181c90,![2,-21,-13,-40,9,18,-2,15,-19,13,-14,-8,24]),(0x9ca5e,![6,-14,-28,-8,11,25,20,1,20,4,-17,-15,-40]),(0x12a45f7,![2,1,1,0,3,1,-3,0,1,-3,-4,4,1]),(0x40716,![7,4,-4,22,2,-3,-33,40,11,16,-3,-17,-4]),(0x168125,![34,24,-15,-40,-17,10,3,28,-39,15,7,18,-9]),(0x73cea,![6,6,18,-7,-21,8,-20,-2,16,-40,36,-3,-34]),(0x5ee77,![24,7,-23,40,7,-25,14,-9,1,2,20,29,-16])]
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
theorem conclusion : AffineWireTree.Solves t12212 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12212

namespace W113Vega13.C00.N12213
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12213.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1873e,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,85496,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,21950,0x1100100110200,[.raw 2 0x17df5ff 10 0x139020b040134020904]⟩,⟨2,73348,0x110102001110,[.raw 2 0x35dff57 8 0x136020138020704]⟩,⟨2,57610,0x110101010021,[.raw 2 0x35dddfd 10 0x133022404013a020304]⟩,⟨2,18087,0x110101011021,[.raw 2 0x35ddd7d 10 0x1330224020306013a02]⟩,⟨2,53352,0x1001200111001,[.raw 2 0x1f7f57d 19 0x12f02013a013701350133012e012d0224020f]⟩,⟨2,70633,0x20110101100,[.raw 2 0x3fd775f 12 0x13502030401330131012e06]⟩,⟨2,90677,0x10110200100,[.raw 2 0x3dd7fdf 12 0x135020138020b0203020108]⟩,⟨2,24592,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1350203040138020b020106]⟩,⟨2,36278,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,75472,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x216e3,0x1001010100120,[.raw 2 0x1f777df 10 0x13a0201330224020306]⟩,⟨2,36517,0x1001010200110,[.raw 2 0x1f77fd7 16 0x13a020138013501330224020b04030c]⟩,⟨2,11512,0x1001012110001,[.raw 2 0x1f775fd 8 0x138020704013602]⟩,⟨2,0x1a37b,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12213.length) := [(10714,0,0),(22686,0,1),(22343,0,2),(22233,0,3),(22032,0,4),(22551,0,5),(22310,0,6),(22284,0,7),(22361,0,8),(23472,0,9),(21654,0,10),(21947,0,11),(21619,0,12),(10892,1,1),(21915,1,2),(22239,1,3),(22500,1,4),(22165,1,5),(22490,1,6),(22074,1,7),(22657,1,8),(21816,1,9),(22582,1,10),(0xd7551,1,11),(22001,1,12),(10873,2,2),(22285,2,3),(22423,2,4),(22141,2,5),(22376,2,6),(22131,2,7),(22807,2,8),(22318,2,9),(22693,2,10),(22378,2,11),(21828,2,12),(11154,3,3),(22260,3,4),(22296,3,5),(22262,3,6),(22266,3,7),(22306,3,8),(22239,3,9),(22278,3,10),(22268,3,11),(22299,3,12),(0x60e77,3,15),(0x37d4f,3,16),(0x2f7d9,3,20),(0x1441ca,3,36),(17711,3,40),(0xddf28,3,46),(0x1868e3,3,48),(0x5df64,3,50),(0x7809f,3,53),(20615,3,57),(10962,4,4),(22495,4,5),(22101,4,6),(22614,4,7),(21787,4,8),(22731,4,9),(22190,4,10),(21929,4,11),(22563,4,12),(10893,5,5),(22105,5,6),(21951,5,7),(22675,5,8),(21705,5,9),(22810,5,10),(22708,5,11),(22485,5,12),(10922,6,6),(22564,6,7),(21806,6,8),(22176,6,9),(22607,6,10),(22238,6,11),(22979,6,12),(10782,7,7),(23212,7,8),(21951,7,9),(22254,7,10),(22787,7,11),(21579,7,12),(0x1ba6e7,7,56),(10370,8,8),(22288,8,9),(22147,8,10),(21655,8,11),(23588,8,12),(10206,9,9),(22950,9,10),(22923,9,11),(23126,9,12),(10580,10,10),(21969,10,11),(21643,10,12),(10851,11,11),(22340,11,12),(0x250526,11,34),(0x2c256b,11,35),(0xac766,11,45),(0x1ac93,11,51),(0x6d51a,11,52),(0x15eef0,11,54),(0x1a5b7,11,57),(10203,12,12),(0x4ab14,14,35),(0x67a92,18,35),(0x23818a,24,34),(0x104f8d,24,36),(0x8c818,24,46),(88652,24,58),(0x6ac3b,31,35),(49871,32,34),(0xaf8c6,34,44),(0x28484,34,45),(0xc1d5a,34,56),(80625,34,57),(0x11cc04,35,43),(0x96db7,35,46),(0xf8640,35,47),(0x1544e2,35,53),(7902,35,54),(0x275193,35,58),(34041,36,50),(0x35cbdf,36,51),(0x14d4af,36,53),(0x71d0d,36,56),(23009,40,51),(0x4f87e,43,51),(0x62fed,43,53),(0x497d9,44,46),(0x1a167,44,58),(0x88745,45,46),(0xf72f7,45,48),(92404,45,54),(0x685b6,45,58),(0x53960,46,51),(0x7c18a,46,52),(0x40138,46,55),(0x4adb1,46,56),(0x1fa08,47,51),(39578,47,53),(0x3d652,47,55),(59286,48,53),(0x5715d,50,50),(0xa79ca,50,54),(0x227f5,51,58),(0x1f5e5,52,53),(0x6c83f,52,58),(0xa8eab,53,53),(0xb9c92,53,54),(0x42645,54,54),(85886,54,57),(50326,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(17913,![1,-1,1,0,-4,1,1,-2,1,1,1,0,1]),(465,![9,-10,12,0,-40,7,11,-23,7,8,7,1,10]),(1322,![24,-2,5,0,0,-10,-13,9,-21,-33,21,5,40]),(28847,![1,1,3,0,1,1,2,-1,-1,-3,-4,1,0]),(899,![6,6,30,0,8,10,17,-11,-9,-27,-40,6,-3]),(355,![26,-40,-23,0,0,31,24,22,-12,-8,-2,-27,-14]),(1413,![17,-20,-15,0,19,-18,10,-27,40,-30,16,25,-20])]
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
theorem conclusion : AffineWireTree.Solves t12213 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12213

namespace W113Vega13.C00.N12216
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12216.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1c2f5698f687e9f5a6,0x1000100111200,[.raw 2 0x1fdf57f 23 0x13202053b0a390a3305310a2d052c021b0418040e1913]⟩,⟨2,0x909bcdf7a8f19a0148,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x195d27bf831b4587ac,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704013302]⟩,⟨2,0x830b562fcdf8c2362c,0x1020110101100,[.raw 2 0x1fd775f 40 0x3f43a089a3502933408cc3202933003f42e048d2b1728162702b6160a106e0f0a0e12e01b013302]⟩,⟨2,0x3992d30cc19069ed54,0x1000200111100,[.raw 2 0x1fff55f 31 0x1320201963a7d3932374b3532304b2b022a012902286e1d141b1e1902de19]⟩,⟨2,0x2ab4e791b27a4e451c,0x20110101100,[.raw 2 0x3fd775f 10 0x1350203040133020c04]⟩,⟨2,0x2cc8ebf9c9f64e0d30,0x1100210101100,[.raw 2 0x17f775f 17 0x13a02053b052b0221041d021902180a0d]⟩,⟨2,0x978cebda57b9948c44,0x110102001110,[.raw 2 0x35dff57 8 0x136020138020704]⟩,⟨2,0x483b5d6d628bd2900,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1350203040138020b020106]⟩,⟨2,0x5773dfc39b68e78510,0x110110200100,[.raw 2 0x35d7fdf 12 0x135020b0401380203020106]⟩,⟨2,0x238547d60f46ec4934,0x10110201110,[.raw 2 0x3dd7f57 12 0x13502030201060138020b04]⟩,⟨2,0x14321ff141fdc58916,0x10100201100,[.raw 2 0x3ddff5f 40 0x13b0208cc3a08cc390aad2c092a1f2908cc2301b41e05c61a03b81903b81301b41207a20d1f8719]⟩,⟨2,0x3be0dda22bd6accf6,0x110100201100,[.raw 2 0x35dff5f 24 0x13b020b04012a01290128012701261421141a461901af11]⟩,⟨2,0x58bc7800946d63f822,0x20100101100,[.raw 2 0x3fdf75f 22 0x13b02012a01290128012701261421141a460d01af11]⟩,⟨2,0x3ff37cffc29c4a80b0,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x5c268bad3b90ee9e98,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x5514f897b97c1f834,0x11011200011,[.raw 2 0x3d75ff5 32 0x1963b01aa395f354b33032a081e081d081c6a1908160815029d170132020b04]⟩,⟨2,0x2327c641d9dbbcebe0,0x121001010011,[.raw 2 0x377ddf5 40 0x1330203f43a089a3502933408cc3202933003f42e048d2b1728162702b6160a106e0f0a0e12e01b]⟩,⟨2,0x272db6d10029da75dc,0x121011001011,[.raw 2 0x3775f75 23 0x13902053b05380a3505331432021d0210020e040d0f13]⟩,⟨2,0x100a0683d2b56ac4,0x11001210011,[.raw 2 0x3d7ddf5 17 0x53b05330220021d041902160a0d013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12216.length) := [(0x928fcd5bd3cf55b948,13,13),(0x325e0c876f0eaa7864,14,14),(0x371191cb4f18b82008,14,26),(0xee0a548e92fab5aefa,14,45),(0x52421bf3121d0dde0,14,49),(0xfbba6f93adda1a84a6,14,54),(0x7ba2db838a93409fa2,14,58),(0x11453751ad59f4a2b68,15,50),(0x50d18add40be0214fc,16,26),(0x2ceded7c9f08bacaaa8,16,45),(0x11a91028611d2ba84d4,16,50),(0xa305e631ad65f0176,16,58),(0xd289a092f3f4f05122,17,54),(0x7df7863494bf1a9170,18,47),(0x4fa3919f348a05f8c4,18,55),(0x8bb4715e9a62c533a4,18,58),(0x406af8f299e6732d30,19,26),(0xcf6abcc96f04f9dede,19,44),(0x18ac1b5bbe893633d1a,19,56),(0x84f329c372fb56c1f0,19,58),(0xbc780c4536d50ec30a,22,58),(0xc0f93ad454aa3dd0c4,23,59),(0x370f7b43d8ce76bcfc,24,25),(0x23232964e6a36f84760,24,34),(0x777646ba0af5828dec,24,59),(0x7521f3327efdfdec78,25,25),(0xd38d1fcf78a8939c2c,25,53),(0xb3db25835b8296b854,25,56),(0x58b75b3e1328cb21a6,25,57),(0x2c4b0f9edfce2521f0,26,29),(0xa3e008b13c44fe698,26,39),(0x889e5fafce8fb8b304,26,43),(0x1a5e348c15cb748cec2,26,48),(0x47f6f8a31bfeefac82,26,55),(0x18c23f7e8b32768cb32,27,59),(0x1136a8e1eb6eae3c75a,28,48),(0x27f1e4928d6de64480,28,50),(0x13f4b323f0957de763e,29,44),(0x27a18a06c3c25450e0e,29,51),(0x111b921492eb7eb6718,29,55),(0x9c70a2fc0851b9acb6,30,59),(0x2b9f594b065e44591ce,31,51),(0x6f5412b0d809f6b64e,31,56),(0x14db9ee645588fe6e4,31,59),(0x88e65cf3c53aa0a4dc,32,48),(0x1303c9a4666168bcaa2,32,58),(0x8c9bab8ccba618b208,33,47),(0x46a7f61f15a7b9b2be,33,48),(0xe77a60280fabcc006,33,55),(0x9616e1e9b4b4814dfe,33,58),(0x1fd8b220c1b27c8c54e,33,59),(0x985c5fb3517b7731a,35,39),(0x2f44c17679aca8e324,38,57),(0x59e6e6942114c7eac,39,45),(0x27a3ef3adf830c9540,39,50),(0x2097c4b1c3cf0df31,39,51),(0x1df80b4df8cd367785,39,59),(0x70ce5984809d13243,40,50),(0x11fc98d21d492d0928,41,57),(0x3eaac42452a56d8488,41,59),(0x781b023f6b95c1ec6,42,57),(0xc37342cf8aec11416,42,58),(0x21661ab598362082c6,42,59),(0x9399b2d372343a2500,44,47),(0x6bf6d76ccbb160ff35,44,48),(0xe28da7731a09310fde,45,49),(0x15210161ff9862974d,46,46),(0x1cc49e284ff90016d,49,49),(0x2802a5d3b7e3ccb1173,49,55),(0xe930634fd51bc6591d,51,55),(0x1c609ccd1f4594f64bb,54,55),(0x7dd9ae53a5e7794f5f,55,56)]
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
theorem conclusion : AffineWireTree.Solves t12216 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12216

namespace W113Vega13.C00.N12217
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12217.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x406ed,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020133020704]⟩,⟨2,0x1d62e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x3770d,0x110201001110,[.raw 2 0x35fdf57 10 0x13602013b0135012f06]⟩,⟨2,36452,0x111011000211,[.raw 2 0x3575ff5 8 0x12d020904013202]⟩,⟨2,32925,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x2c35d,0x20110101100,[.raw 2 0x3fd775f 10 0x1350203040133020c04]⟩,⟨2,30114,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,15537,0x110102001110,[.raw 2 0x35dff57 8 0x136020138020704]⟩,⟨2,70497,0x1001210110001,[.raw 2 0x1f775fd 10 0x13b0135012f06013602]⟩,⟨2,22021,0x1121001010011,[.raw 2 0x177ddf5 10 0x133020c040135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12217.length) := [(11782,0,0),(21810,0,1),(22196,0,2),(23273,0,3),(22512,0,4),(22323,0,5),(22999,0,6),(22907,0,7),(23921,0,8),(23230,0,9),(22212,0,10),(21886,0,11),(22780,0,12),(11480,1,1),(23258,1,2),(21405,1,3),(22440,1,4),(23733,1,5),(22627,1,6),(23391,1,7),(20831,1,8),(22498,1,9),(23212,1,10),(23178,1,11),(22906,1,12),(11506,2,2),(22275,2,3),(22678,2,4),(23150,2,5),(22740,2,6),(22619,2,7),(22113,2,8),(22550,2,9),(22782,2,10),(23048,2,11),(22518,2,12),(0x4910ac,2,34),(11108,3,3),(21901,3,4),(23256,3,5),(23342,3,6),(23850,3,7),(22894,3,8),(23521,3,9),(22173,3,10),(21671,3,11),(22915,3,12),(0x68500d,3,34),(10920,4,4),(23600,4,5),(23360,4,6),(23405,4,7),(22431,4,8),(23200,4,9),(22166,4,10),(22246,4,11),(22302,4,12),(11074,5,5),(22010,5,6),(21862,5,7),(22376,5,8),(21930,5,9),(23470,5,10),(23726,5,11),(22897,5,12),(11095,6,6),(22482,6,7),(22847,6,8),(22427,6,9),(23238,6,10),(22978,6,11),(23267,6,12),(10788,7,7),(23846,7,8),(22379,7,9),(22647,7,10),(23075,7,11),(22411,7,12),(11615,8,8),(23402,8,9),(22675,8,10),(21597,8,11),(23667,8,12),(11297,9,9),(22908,9,10),(22690,9,11),(23058,9,12),(11050,10,10),(22676,10,11),(21882,10,12),(11512,11,11),(22314,11,12),(0x6ba186,11,34),(0x9ec45,11,47),(10979,12,12),(72801,13,56),(0x5759f,13,57),(0x1938a,14,48),(0x1af08,14,58),(40536,16,56),(30157,22,52),(0x6bea6,22,58),(0xdbe7e,24,34),(0xc62d5,24,47),(0x78ae5,25,53),(0x28e65,25,57),(0x4f156,26,56),(0x20a60,26,58),(0x66756,29,35),(0x92777,32,34),(0x167204,34,44),(0x2d4496,34,52),(0x45d70,34,53),(0x8e7f3,34,56),(0x1b27a,34,58),(0x200c0f,35,36),(0x30d771,35,43),(0xe8a4c,35,46),(0x1755d2,35,47),(0xf2a5a,35,55),(30773,35,56),(0x23edae,36,51),(0x87296,36,53),(5062,39,50),(10079,40,46),(34714,40,57),(12433,40,58),(0x411b5,43,50),(0x2537d5,43,51),(0xc3514,44,46),(0x2176b,44,54),(0xaf016,45,47),(0x5ace6,45,58),(50899,46,46),(0x6c923,46,50),(0x31cad,46,52),(14732,46,57),(98438,46,59),(0x281be7,47,51),(0x2b789,47,52),(0xfea96,47,53),(0x40265,47,57),(0x197ff,48,53),(0x5ff91,48,54),(0xaaa94,48,56),(0x1cbd9,48,57),(0x96c15,48,58),(0x37b80,49,53),(0x69b8f,49,54),(0x2fd52,50,54),(0x4e632,50,56),(0x5a7f0,50,58),(0x13b3d7,51,54),(0x4a2e5,51,58),(0xb06ad,52,54),(0x9116e,53,53),(0x9e808,53,54),(0x44ca0,53,55),(0x6de8d,53,56),(0xe2d50,53,57),(0x1c790,53,58),(0x24f92,54,54),(0xf3ba1,54,55),(0xd627c,56,58),(0x7ba00,56,59),(0xbbf68,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(132,![14,-23,1,8,20,-22,-23,14,-20,-9,33,6,40]),(0x18e6c,![1,-1,-2,-3,2,0,4,-1,-3,3,-4,1,3]),(40623,![2,2,4,0,-4,0,0,-3,1,3,-2,-1,0]),(0x354d5,![0,1,2,1,0,-2,-2,2,-3,0,1,-2,4]),(1576,![37,-40,-20,24,0,-23,3,10,40,16,-9,-29,15]),(731,![2,29,2,36,30,-32,-17,-40,25,-18,9,21,-3])]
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
theorem conclusion : AffineWireTree.Solves t12217 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12217

namespace W113Vega13.C00.N12221
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12221.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x595bb7f780ae58,0x110102001110,[.raw 2 0x35dff57 8 0x136020138020704]⟩,⟨2,0x1ae1ddd36abe28,0x110011000211,[.raw 2 0x35f5ff5 8 0x12d020132020904]⟩,⟨2,0x38c3b848d4d6f8,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013b0139012c06]⟩,⟨2,0x1ebcad0e42ff2a,0x111011000211,[.raw 2 0x3575ff5 10 0x13b0139012c06013202]⟩,⟨2,0x5ea7ffafcca654,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x1e423ad7b6567e,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x524b633220f2,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0x230f6fa64480b6,0x1100100111200,[.raw 2 0x17df57f 25 0x132020b04023b023a01390238023702350134012d02020513]⟩,⟨2,0x93deed1de2487a,0x20110101100,[.raw 2 0x3fd775f 29 0x135020304053d053c053b05380f3305320a2e02160413020e020d1e17]⟩,⟨2,0x13d80e2bd2b3b4,0x10110201100,[.raw 2 0x3dd7f5f 27 0x135020304143d0f3c05380a31052c142304190a13041202112d15]⟩,⟨2,0x134c873fdc9186,0x110110201110,[.raw 2 0x35d7f57 25 0xa3d053c0f3705350a303c220a1e021d0410040f3715013802]⟩,⟨2,0x8ac223b5b784b0,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x3565067ae1c42,0x1110010200110,[.raw 2 0x15f7fd7 18 0x13c0224022306013d013801370135012f0a]⟩,⟨2,0x49de724a5d5e0,0x110101211000,[.raw 2 0x35ddd7f 16 0x13d013801370135012e02220c013102]⟩,⟨2,0xaf229a9e87956,0x1001010200111,[.raw 2 0x1f77fd5 16 0x13102013d013801370135012e02220c]⟩,⟨2,0x3a8e37b78d501a,0x120101001110,[.raw 2 0x37ddf57 16 0x13602013d013c01380135012f02070c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12221.length) := [(0xa0fdbd2c8591768,3,50),(0x2931e64c5d36bb0,11,47),(0x6a1682282724cd2,11,48),(0xa8832e62a20f9b0,11,54),(0x1bec4bbd17f118,13,60),(0x1327fcbbc88db24,13,61),(0x8d92062c218872,14,60),(0x2db06aa628cf28,16,57),(0x19cd1042e46793a,16,61),(0x150285f26579ce4,18,34),(0x800ec6c80681f0,18,47),(0x1d7e8b1d161e00,19,34),(0x223d5bb9d9a2e6,22,57),(0x66f291b42c9422,23,53),(0x3314fc561928ba,23,57),(0x460712f97a1f40,24,25),(0x554adfe931601cc,24,34),(0xd8ea3cb5bbe706,24,43),(0x10c861a0f0cae24,24,46),(0x26d6c4985360c7c,25,34),(0x75f2c7727d70d8,25,57),(0x96158700cc9e5c,25,58),(0x8c9854da64d0d0,25,60),(0x546a9d4548b984,26,60),(0x690f67760350ec,29,45),(0x46ac70a9e643e6,29,53),(0xc6435bc9741b96,29,56),(0x267115f778dabc,29,58),(0x94e32630da3f3a,29,61),(0x1501275f8ccc708,30,34),(0x4efc0e5e614358,31,60),(0x657b19a2bc327e,31,61),(0xacc766da40d8e0,32,34),(0xfa6851ddc68f26,32,47),(0x11183b05a8354a,34,40),(0xf32513d89df0d0,34,44),(0xb1839219e02fbcc,36,56),(0x267a1436f0d8d66,36,58),(0x4645f6e7e450d94,36,60),(0x2cbe352dea992c,39,53),(0x1150824e63e46d,39,57),(0x29724fe0fc6de7,40,61),(0x1333c2cf25b23d,41,53),(0x598c8d48c6942,41,61),(0x9353dcc7d0cf0,42,57),(0x40c01e634c58a01,43,56),(0x37eb1bacd636887,43,57),(0xfa689d6b1fefed,44,54),(0x4a42f8e4945ba,45,54),(0x15e1e9c013acf30,45,60),(0xb96e58bc17ba9b,45,61),(0x143c1a208208b8,46,53),(0x14cb9d5d67d9791,47,47),(0x1e4d976aef51c9a,47,48),(0xfd9b4e83c1362e,47,50),(0xee8b53dd5c406c,47,53),(0x4e425c3d57b528,47,54),(0x2acf57663d6586b,47,55),(0x1442cebf2864255,48,48),(0x52ddd789b2faaf2,48,53),(0x3865b2c9535f65,48,57),(0x27be2c5f369dab,48,59),(0x2426ebd3916ac8e,48,61),(0x1301bf9836f98a6,49,49),(0x7568216544aad9,49,56),(0x4051a0567d0707,49,57),(0x16cb617181f1d02,50,54),(0x775d4514fb850f,50,57),(0xb00f04060340b6,50,60),(0x1e727e3fa273212,54,54),(0xd418c00b0c87b3,54,56),(0x763d6f95cb030f,55,55),(0x2c7453e1db4a14e,55,58),(0x2af40035adee28a,59,60),(0x303666100651a76,59,61),(0xa2ab73d5cc7ad,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12221 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12221

namespace W113Vega13.C00.N12223
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12223.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x14841fc75f36e873a7ec,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0xd63a538325eee8fab8c,0x1100100111200,[.raw 2 0x17df57f 19 0x132020b04013b01380137013501340133020d]⟩,⟨2,0x17a852837c2615a57088,0x110102001110,[.raw 2 0x35dff57 8 0x136020138020704]⟩,⟨2,0x4c7cbe18c7ba175fa0e,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13e020239013501340133022f022e022c02240223022202000317]⟩,⟨2,0x26ecabf26fb6d87e4964,0x1001010100120,[.raw 2 0x1f777df 12 0x13e02013901330132022408]⟩,⟨2,0x56b288a14fb9b168ee8,0x110101011021,[.raw 2 0x35ddd7d 12 0x13901330132022408013e02]⟩,⟨2,0x15cc8e51716077b7c78,0x11011200011,[.raw 2 0x3d75ff5 25 0x53a14390a380a3614350a2206190216021319130132020b04]⟩,⟨2,0x3c96629ff064da34e68,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0xd096e0157811b2de992,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x10792a8d09c75477702,0x20110101100,[.raw 2 0x3fd775f 14 0x139013501320601330131012e06]⟩,⟨2,0x522da1b623a575eb89e,0x10110200100,[.raw 2 0x3dd7fdf 14 0x13502013901380132020b02010a]⟩,⟨2,0x18fa4da3aaf28b5c5928,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13901350132060138020b020106]⟩,⟨2,0xa7a57aa9355c2e55dce,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0xa3cce9f0ad8b451560,0x110110200100,[.raw 2 0x35d7fdf 14 0x135020b04013901380132020108]⟩,⟨2,0x5bc2bdb5667a1f48338,0x110101010021,[.raw 2 0x35dddfd 12 0x133022404013e0139013206]⟩,⟨2,0xad204280c50dd85ca58,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x7bb9a8f8f9c18d22ede,0x1001200111001,[.raw 2 0x1f7f57d 19 0x12f02013e013701350133012e012d0224020f]⟩,⟨2,0x39a409d0935e907c0a2,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x138020104013901350132020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12223.length) := [(0x37d6bff1f7ab74e842e8,11,33),(0xa07a73bfeaf4c15ab8,13,13),(0xc856fff35e68d3b491c,13,60),(0x9865beb8f637a2296788,14,34),(0x89be38d8fa21808f82c,15,46),(0x2e2601b955aab5f2e134,15,50),(0x2a53b2945368f97d71b4,16,35),(0x39ce85651cbe1f107754,16,45),(0x2fae7cacfb45eb13cdae,16,50),(0x76a9d4ef3a2469a3212,16,52),(0x1392e9627bfc86825f32,16,60),(0x1f90e1a4d21c4f630ff0,20,57),(0x15f612bdff1030a3fea,22,48),(0x1ac6b9d6a0a041e148c8,22,57),(0x1a09b3f03620f6ca2b8c,24,25),(0x16cd2188f590ba26155dc,24,34),(0xb6193da52bf46b3883ec,24,36),(0x5d43f065959505157d64,24,46),(0xbb9abbdaa53090e14d0,24,47),(0x372fa52a703940f8ee20,25,56),(0xe328e57addaedcd3b64,25,60),(0xc6acdc006b11cc92b28,26,34),(0xbb6e52b5bc0c33d9d72,26,62),(0xb8b5d0243b932a516c4,29,55),(0x17620303b7d7577490ee,29,57),(0x123f31847c653da88330,31,35),(0x3a8d72845381ab793328,31,50),(0x808b829dc876772aac,32,46),(0x3e0acac066f45c15604,32,47),(0xf5bb3eab85e22867f3a,32,50),(0x1e96729fe8e31ac65090,33,50),(0x560c6dfda58800d6b0e,34,40),(0x747105fda4647475f182,35,43),(0x272159a078654323f6f0,35,49),(0x307151aae885b7997ffa,35,61),(0xb69677b649be6681dc12,35,62),(0x2cee2472e6cf3e73fc1d8,36,51),(0x78f6740a1bc989d6f270,36,56),(0x77aadddeae94ae13de5,38,57),(0x3f4d18fa91b93abaa52,39,53),(0xf2a7dfe25403df0499,39,56),(0x411e55ae56627ab7e2b,40,46),(0x2a584dc46581f8ea82a,40,47),(0x7dd630f1bfda8210c5,40,48),(0xef44f05fe5445ef3b4,40,57),(0x2b54e0e83d7719ef3c3,40,58),(0x59f083d95456ca23d08,42,56),(0x3c8487edc8af436dc76,42,57),(0x30808d00757c98f00ef1,43,53),(0x3aab1a302c32343c79a0,43,56),(0x7ba8c2458979bea260cd,45,45),(0x259da1af072ad714deb8,45,59),(0x1451c0e69b674e6c81a4,45,60),(0x116d12bf8a2319be5f48,46,50),(0x59766c0736ee81743454,46,51),(0xb3369093f55d03ea84c7,46,52),(0x240c3c28c4420de293c2,46,53),(0x48b44023171ed79e2d2b,46,59),(0x23562a0835dd409a1a6f,46,60),(0x4d77bf924dcd7f99fb95,47,53),(0x67340f122c4a56b7f57d,48,52),(0x467c256155f83d3262e1,48,59),(0x413468b61e29e30248d7,50,50),(0x21e4b6cff9a67b37c57d,52,59),(0x4a239c1c1f024e2cce3d,52,60),(0xcc21811736965ae3a1c7,53,53),(0x162568b7c6a8875abda9,53,57),(0x585d858e11aeeb536ac2,54,54),(0xb0b596a7551cd280fd7a,54,61),(0x16dbaf381ec3506c2841,55,58),(0x7691f9dda87b647ff0e0,56,62),(0x30ca8e81ffc7a4f591b,58,61),(0x1af1853d3396831d0d0,58,62),(0x5f3818b97b970d459e7e,62,62)]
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
theorem conclusion : AffineWireTree.Solves t12223 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12223

namespace W113Vega13.C00.N12224
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12224.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xcb270690f2e34d4c,0x110102001110,[.raw 2 0x35dff57 8 0x136020138020704]⟩,⟨2,0x201a542bdc65c4fe,0x1000200111100,[.raw 2 0x1fff55f 19 0x13202233d2839052d01291424081f0e1d410f]⟩,⟨2,0x91e8cb12540d38cc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x14ac62e5cba505dbe,0x120101011001,[.raw 2 0x37ddd7d 30 0x13e02019b3c3c3a50353c32012701962318190a160e1524140813028e17]⟩,⟨2,0xaa27c20074a6f26,0x110101011002,[.raw 2 0x35ddd7f 6 0x13e02013102]⟩,⟨2,0xd08ae1632f7fc744,0x1001010100112,[.raw 2 0x1f777d7 6 0x13102013e02]⟩,⟨2,0x344fe0810c78edca,0x11011000211,[.raw 2 0x3d75ff5 19 0x13b01380137013501340133020d0132020b04]⟩,⟨2,0x27c5082971910a72,0x11211000011,[.raw 2 0x3d75ff5 14 0x13d013a01390224080132020b04]⟩,⟨2,0x340eeb1b5d52e3ac,0x111211000011,[.raw 2 0x3575ff5 19 0x233d2839052d01291424081f0e1d410f013202]⟩,⟨2,0x6540a076174b2ae0,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x41738366df90ed58,0x20110101100,[.raw 2 0x3fd775f 14 0x139013501320601330131012e06]⟩,⟨2,0xcbfdbd618d44ba45,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13901350132060138020b020106]⟩,⟨2,0x43fbe3021c15a2ed,0x10110201110,[.raw 2 0x3dd7f57 14 0x139013501320201080138020b04]⟩,⟨2,0x19a9bda3c160477e,0x110011000112,[.raw 2 0x35f5fd7 6 0x12d02012f02]⟩,⟨2,0x2bead98499c4759f,0x110110201100,[.raw 2 0x35d7f5f 14 0x13901350132020b080138020104]⟩,⟨2,0x64b381da862c3189,0x110110201110,[.raw 2 0x35d7f57 10 0x1360222020706013802]⟩,⟨2,0x92444d101bbe9fc4,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x62192415c74f6264,0x1001012110001,[.raw 2 0x1f775fd 8 0x138020704013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12224.length) := [(0x62723b6c70de6b3d4,3,24),(0x1967105543899ac24,11,19),(0x51d8a1937e0fb0d0,14,60),(0x4c743809b1df76528,16,35),(0x244b0eb116736ef1a,16,50),(0x295005b5fc563177c,16,60),(0x7ac0f21f60f1aec,18,34),(0x71f94038da3b621c,18,35),(0xfd2c714b3aa93636,18,60),(0x8287bd6dacf498d6,19,45),(0x5a65c8ea1f8fbd98,19,56),(0x13833babc19ac61cc,20,57),(0xbe94e36b9ced6824,22,57),(0x4b9ea9f0bece99b4,24,25),(0x79d3afe41c82cc620,24,34),(0x65660f36be108fcfc,24,36),(0xfb9bf847e4d021d8,24,46),(0xac75c2e7c7efceac,24,50),(0x488cd0c040eff8598,25,56),(0x116f063d9332eb2b0,25,57),(0x82e7d2ad0bbd1f28,26,36),(0x5dd606dc399c522a,26,46),(0x10d1ea71c78d6ec88,26,60),(0x11681c0cc1b397c72,29,55),(0x20e2e132b292c9bd8,31,34),(0x54385e39c3e61b354,31,35),(0x180c0790f7363c624,31,58),(0x32909329d2744f030,31,60),(0x30c1f94d55fccb44,34,40),(0x1054a1f228e3b1abc,34,50),(0x2cb5dad025d428276,34,55),(0x2fb41a4b0559a948c,35,36),(0x10484ba2a7273ea3e,35,48),(0x6f525e0f7349bb22e,35,61),(0x728861def6935f814,36,45),(0x15b75b1bcc6af9e8c,36,51),(0x9653a767e21e6e934,36,58),(0x6f84e35060cfd0130,36,62),(0x29c8c209ec4113a6,39,53),(0x161fd72bea358806,39,60),(0x1c7fb6f1deb64559,39,61),(0x38836cc2babfb67f,40,57),(0x4e2f0da5b34a34c00,43,53),(0x6b03361f4cecd6b3,43,56),(0xab1d479d6b4144c0,43,57),(0x1f4bb1ce69338737,43,58),(0x3168273e95c427c69,43,60),(0x259528587a2286b5,44,47),(0x13a1cc260ac12f33c,44,49),(0x32ae7d384532f2b44,44,54),(0x35a51f2408be352fc,45,45),(0x33cd523e9096bafa5,45,49),(0x192d2a16c207d86ad,46,48),(0x87a40f0fecff5dcc3,46,62),(0x5926595a55856b9b4,47,53),(0x3d4fcac3429c88cad,47,54),(0xc677a0fc1d6ae4d0,47,55),(0x2f07aa4f00728ded0,48,52),(0x107ef5882ff2336d8,48,53),(0x6a9db82ff6ffc611,48,62),(0x1f9128dd851621e9c,49,56),(0x1ac378af95ebafaf5,49,60),(0xc32d961fdd53f8de,50,50),(0x5a0ac0a0bc1aca462,52,60),(0x431f4bd0707cd2c5b,53,53),(0x1bc0c341ebd4d5f60,53,57),(0x65a1a2c1b5928ba8e,54,54),(0x64c7d059cd1252cde,54,61),(0x593cc15da0369aed,55,55),(0x23a34f9cccdfd3a63,55,58),(0x1d7edbe2f4d31878b,55,61),(0x986311d0f7410594e,56,61),(0x240c30876dbab440f,57,58),(0x8aa85f8aab8f93d7,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t12224 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12224

namespace W113Vega13.C00.N12225
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12225.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xf7dbb23,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13202013b0139012c06]⟩,⟨2,0x2102413,0x1100100111200,[.raw 2 0x17df57f 19 0x132020b04013b01380137013501340133020d]⟩,⟨2,0x50e213,0x1100100121100,[.raw 2 0x17df75f 10 0x132020b04013a020704]⟩,⟨2,0xb829d22,0x110102001110,[.raw 2 0x35dff57 8 0x136020138020704]⟩,⟨2,0x5b7c51b,0x20110101100,[.raw 2 0x3fd775f 10 0x1350203040133020c04]⟩,⟨2,0x66c99b0,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1350203040138020b020106]⟩,⟨2,0x2154362,0x111011000211,[.raw 2 0x3575ff5 10 0x13b0139012c06013202]⟩,⟨2,0x732d458,0x111011020011,[.raw 2 0x3575ff5 8 0x133020704013202]⟩,⟨2,0x36a4f60,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x5204a18,0x1001100111002,[.raw 2 0x1f5f57f 6 0x12f02012d02]⟩,⟨2,0x425b99,0x110101211000,[.raw 2 0x35ddd7f 19 0x13c013701350133022e02230222020f013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12225.length) := [(0x503da,0,0),(0xa052b,0,1),(0xa0705,0,2),(0xa08f4,0,3),(0xa064b,0,4),(0xa056a,0,5),(0xa0682,0,6),(0xa0947,0,7),(0xa0aaf,0,8),(0xa04de,0,9),(0xa071a,0,10),(0xa08e2,0,11),(0xa07ac,0,12),(0x503ac,1,1),(0xa07c0,1,2),(0xa09db,1,3),(0xa06e8,1,4),(0xa0755,1,5),(0xa05a1,1,6),(0xa08be,1,7),(0xa0498,1,8),(0xa0897,1,9),(0xa0893,1,10),(0xa0327,1,11),(0xa07f1,1,12),(0x50524,2,2),(0xa0ccf,2,3),(0xa05a8,2,4),(0xa0512,2,5),(0xa0354,2,6),(0xa0b34,2,7),(0xa069c,2,8),(0xa0653,2,9),(0xa076f,2,10),(0xa0391,2,11),(0xa0a71,2,12),(0xdfad099,2,47),(0x50179,3,3),(0xa0233,3,4),(0xa04d1,3,5),(0xa01fb,3,6),(0xa11cf,3,7),(0x9feb3,3,8),(0xa0a5a,3,9),(0xa05f4,3,10),(0x9ffc2,3,11),(0xa12a4,3,12),(0x8886e23b,3,46),(0xf911957,3,48),(0x3be87a79,3,53),(0xa7a168eb,3,54),(0x395bd9ff,3,58),(0x50383,4,4),(0xa0890,4,5),(0xa091c,4,6),(0xa060e,4,7),(0xa0528,4,8),(0xa09af,4,9),(0xa06c7,4,10),(0xa060f,4,11),(0xa069d,4,12),(0x50484,5,5),(0xa0a6b,5,6),(0xa023c,5,7),(0xa067a,5,8),(0xa09a3,5,9),(0xa06ca,5,10),(0xa067a,5,11),(0xa0379,5,12),(0x5032f,6,6),(0xa07e4,6,7),(0xa02a8,6,8),(0xa0825,6,9),(0xa08f2,6,10),(0xa083c,6,11),(0xa06b1,6,12),(0x50145,7,7),(0xa1168,7,8),(0xa0107,7,9),(0xa0515,7,10),(0xa0b17,7,11),(0xa0465,7,12),(0x500e7,8,8),(0xa0641,8,9),(0xa07bd,8,10),(0xa0871,8,11),(0xa0fcf,8,12),(0x503d6,9,9),(0xa07aa,9,10),(0xa0738,9,11),(0xa028e,9,12),(0x3a2375bf,9,60),(0x502ef,10,10),(0xa0794,10,11),(0xa05b4,10,12),(0x50431,11,11),(0xa082c,11,12),(0x254a257ac,11,34),(0xaa7465b8,11,43),(0x2628bfe7,11,46),(0x2daeb8b28,11,54),(0x877dac63,11,60),(0x50213,12,12),(0x30eea1b,13,57),(0x17fb57d,14,57),(0x4097579,16,58),(0x9c73748,21,57),(0x28abcb0,22,57),(0x825580f1,24,34),(0xc145c66,24,43),(0x16a1e0d1,24,47),(0x167b411c,24,54),(0x4d4dd88,25,57),(0x36baa2a0,26,34),(0x64d4194,26,46),(0x2d41380,26,47),(0x3acfa2e,26,57),(0x8c0ebe7,27,57),(0x1a84810,29,60),(0x65024df,33,57),(0x850b073c,34,35),(0x452aa51,34,40),(0x921e6e4f,34,45),(0x43cc8be,34,51),(0x2a40ec18,34,53),(0x8b815954,34,60),(0xed51f504,35,36),(0xa5505a2c,35,43),(0x259b8480,35,54),(0x329fb5de,36,53),(0x4ce48c8b,36,56),(0x11a761080,36,58),(0x86d54,39,48),(0xf1689c,39,58),(0x125272e,39,60),(0xd67594d,43,45),(0x45f88c4f,43,51),(0x2e16a23c,43,53),(0x38146bfe,43,57),(0xb661f4b,44,47),(0x195fd686,45,47),(0xf5f0f12,46,48),(0x2792f114,46,50),(0x299b0131,46,60),(0x3416d22,47,48),(0xbf41984,47,51),(0x1b946645,47,52),(0x23d1883,47,53),(0x1a4447bc,47,58),(0x26cb686c,47,60),(0x38c8752f,48,53),(0x9a21106,48,57),(0x27a602c2,50,54),(0x130c93bd,51,54),(0x44152d5d,52,54),(0x806770ca,53,54),(0xfef0089,53,60),(0x1ea56c9e,54,56),(0x5d4fb4f8,54,59),(0x20a03287,55,60),(0x1dce9f83,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2846a,![20,-28,-31,2,32,-20,-23,23,-11,-38,40,12,39]),(0x57629,![29,34,34,-4,-2,-9,-4,-22,-21,-19,-22,40,31]),(0x5ee24,![21,-20,16,-1,-40,-1,-1,2,23,-4,12,-2,8]),(0x757de,![8,-18,-12,7,14,6,-38,40,-17,-29,19,25,22]),(0x10a367,![10,9,1,-40,-10,10,-5,12,-21,16,-5,-10,10]),(0x74403,![14,-17,-27,-34,9,11,15,-17,17,-10,-1,40,-19]),(0xad0c0,![7,-19,5,-15,-40,4,5,7,34,14,2,-11,-14]),(0xf52d8,![11,31,40,19,-22,-3,-2,-17,-8,14,-22,-14,12]),(0x979ea,![25,-12,15,26,-10,-26,-28,40,23,-40,2,25,35]),(0x18a398,![3,5,-1,36,10,1,8,-40,39,-20,-4,24,-37])]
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
theorem conclusion : AffineWireTree.Solves t12225 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12225

namespace W113Vega13.C00.N12226
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12226.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x522b4107cc39e7b78a4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xa53d872d636f222538c,0x1000100121100,[.raw 2 0x1fdf75f 23 0x13202053b053905350533052d021d021a0218040d0f13]⟩,⟨2,0x95a67c8c164f865bace,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13202012d020904]⟩,⟨2,0x2be23b58233c7b8b4d6,0x1001100111200,[.raw 2 0x1f5f57f 8 0x132020904012d02]⟩,⟨2,0xb088cd61d0efae1f956,0x1001102111000,[.raw 2 0x1f5f57f 30 0x503b413a3c381e373c323c2f232e2d2b042702191618041701b919012d02]⟩,⟨2,0x382fdcbaa5bc7644050,0x101102111000,[.raw 2 0x375f57f 12 0x13b0209040132012d012b06]⟩,⟨2,0x303f4a303ba204be0bc,0x20110101100,[.raw 2 0x3fd775f 10 0x1350203040133020c04]⟩,⟨2,0x11afbbacc5bc030fe52,0x10110201100,[.raw 2 0x3dd7f5f 12 0x1350203040138020b020106]⟩,⟨2,0x15231f9edf3f3eca09a,0x11011020011,[.raw 2 0x3d75ff5 25 0x53b0f3a053905350530052d02190418040d14130132020b04]⟩,⟨2,0xd6affa0a526bc11936,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x27ff617b7e02cdaefb6,0x110012000111,[.raw 2 0x35f7fd5 30 0x12d02503b413a3c381e373c323c2f232e2d2b042702191618041701b919]⟩,⟨2,0x10f4ad8714313227a60,0x111011002011,[.raw 2 0x3575ff5 6 0x13902013202]⟩,⟨2,0x6a6516e0715d391f7c,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x740f4ffcf69af0a2b86,0x121001010011,[.raw 2 0x377ddf5 10 0x133020135020c020306]⟩,⟨2,0x7683c2a4efbaed67d9e,0x110101211000,[.raw 2 0x35ddd7f 28 0x5f3b553a05390a350f2e03280a230a222020021c201001b917013102]⟩,⟨2,0x23c302d198a3f9421e,0x1011010200111,[.raw 2 0x1d77fd5 23 0x143a0535053305321931012a0c16080f020d3713013b02]⟩,⟨2,0x1100c2d572d13a0e4d4,0x1010010200111,[.raw 2 0x1df7fd5 14 0x132012d012b022208013b020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12226.length) := [(0x4674a2c95d14a21b5c0,13,13),(0x4fab51d5c01b11d5714,15,59),(0x4e8fe4bf962f062b94ba,16,50),(0x490639176c13a3343f56,16,57),(0x3729b40d94addb5a1a,17,54),(0x4ddef9ec022a66a8944,18,50),(0x1a7097c29f37b1237428,19,34),(0x249863d57765261f34e,19,50),(0x593479672dc38670d6,19,58),(0x9613ed487fde23b6b64,20,34),(0xc1e3739e60152a6302c,22,47),(0x788f65f5b3268cb79dc,24,25),(0x1e6d813fae195067041c,24,34),(0x965450483d0aeb39d6c,24,43),(0x6d1b5201bd0dfb23ed6,24,58),(0x34028315fefdc870a9b0,24,59),(0x5853950ebb71381248,25,26),(0x11bc6ec095e248deea14,25,34),(0x10f8285c6fc9c816c774,26,36),(0x29af3a875e155297d0a0,26,47),(0xd535384d447703eedbe,26,59),(0x3854c2afca7d090d034,27,48),(0x18b234635c73e151f98c,28,59),(0x21adaed0b63f3cb100,29,35),(0x13f17845bdf5023cef38,29,45),(0x5eb7fe01cfe9574e814,29,48),(0xa102eeff09bb3301e2,29,52),(0x20c7b4ce97eb867826,29,53),(0x486b07c1a0e2fbc06a6,29,57),(0x79c5fea6d321bca33ea,29,58),(0x22a111fb097465fd0774,29,59),(0xe1b97716205e1820278,31,48),(0x1614bdf63b12f8604828,31,59),(0x1ef7d38e8122e3d19cc8,32,47),(0x8a48ba39824ae6339bc,33,47),(0xfe87bd5244edfe57518,33,59),(0x2a05a7034f80fd6b056,34,41),(0x38076eb6d7c12af579e,35,39),(0x3751eff5aab6657013c4,35,43),(0x5519fb817dfb8ba61c10,35,46),(0x16dcd633c91ab6dc5176,36,45),(0x198c456301273a46397a,36,57),(0x36da9a5e6130fc3a23,39,50),(0x1914761eb0026ed7d15,39,56),(0x172c2c89dc7ef838c96,39,58),(0xe5ef62626f3476390b,40,59),(0x2037a49f6fb259303ba,41,48),(0xe7cbf2d0c030a7ecc1,41,57),(0x19f922e274b15ed1b22,41,58),(0x4c110172fa93b95d888,41,59),(0x209db3739bbbee14421,42,53),(0x6ad09d2612b06848083,43,45),(0x45d3d984b2bf329e39ca,43,51),(0x4c5a3a202577b223f,43,52),(0xe4a569987c1639318e1,43,56),(0xc6a0ad8d7b5875b9357,43,57),(0x125805e9129d62f6249c,43,58),(0x33ec921f7767d2a889e0,44,54),(0x32ea9460adbc8d5954c,44,59),(0x2434f583160566de313d,46,46),(0x4ba9b7bee50b500f50d,46,52),(0x15bb160e209fc1ec713a,46,57),(0x32a0f62acfc4840be34,47,56),(0x4c23d744b00abf85a038,47,58),(0xddf0de439ea6acd1e6,48,48),(0x3997b1ed84036c19a537,48,53),(0x165e74d3af3ce16bb31f,48,57),(0x31a6fcf018c9402995d6,49,55),(0xb974ccfa69340fdeb37,50,50),(0x12643dd90ae2c13753e3,53,53),(0x27e72eb6c51f91ced9b0,53,54),(0x12fb35f871531e5bb363,54,54),(0x110ab334d4b46694c576,54,55),(0x2e703e5751a4fe27a35c,55,58),(0x4c1dcf1d9291519fac6,59,59)]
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
theorem conclusion : AffineWireTree.Solves t12226 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12226

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve12226 : AffineWireTree.Solves t12226 goal := N12226.conclusion
theorem solve12225 : AffineWireTree.Solves t12225 goal := N12225.conclusion
theorem solve12224 : AffineWireTree.Solves t12224 goal := N12224.conclusion
theorem solve12223 : AffineWireTree.Solves t12223 goal := N12223.conclusion
theorem solve12222 : AffineWireTree.Solves t12222 goal := AffineWireTree.combine t12222 l12222 goal solve12223 solve12224
theorem solve12221 : AffineWireTree.Solves t12221 goal := N12221.conclusion
theorem solve12220 : AffineWireTree.Solves t12220 goal := AffineWireTree.combine t12220 l12220 goal solve12221 solve12222
theorem solve12219 : AffineWireTree.Solves t12219 goal := AffineWireTree.combine t12219 l12219 goal solve12220 solve12225
theorem solve12218 : AffineWireTree.Solves t12218 goal := AffineWireTree.combine t12218 l12218 goal solve12219 solve12226
theorem solve12217 : AffineWireTree.Solves t12217 goal := N12217.conclusion
theorem solve12216 : AffineWireTree.Solves t12216 goal := N12216.conclusion
theorem solve12215 : AffineWireTree.Solves t12215 goal := AffineWireTree.combine t12215 l12215 goal solve12216 solve12217
theorem solve12214 : AffineWireTree.Solves t12214 goal := AffineWireTree.combine t12214 l12214 goal solve12215 solve12218
theorem solve12213 : AffineWireTree.Solves t12213 goal := N12213.conclusion
theorem solve12212 : AffineWireTree.Solves t12212 goal := N12212.conclusion
theorem solve12211 : AffineWireTree.Solves t12211 goal := AffineWireTree.combine t12211 l12211 goal solve12212 solve12213
theorem solve12210 : AffineWireTree.Solves t12210 goal := AffineWireTree.combine t12210 l12210 goal solve12211 solve12214
theorem solve12209 : AffineWireTree.Solves t12209 goal := N12209.conclusion
theorem solve12208 : AffineWireTree.Solves t12208 goal := N12208.conclusion
theorem solve12207 : AffineWireTree.Solves t12207 goal := AffineWireTree.combine t12207 l12207 goal solve12208 solve12209
theorem solve12206 : AffineWireTree.Solves t12206 goal := N12206.conclusion
theorem solve12205 : AffineWireTree.Solves t12205 goal := N12205.conclusion
theorem solve12204 : AffineWireTree.Solves t12204 goal := N12204.conclusion
theorem solve12203 : AffineWireTree.Solves t12203 goal := AffineWireTree.combine t12203 l12203 goal solve12204 solve12205
theorem solve12202 : AffineWireTree.Solves t12202 goal := AffineWireTree.combine t12202 l12202 goal solve12203 solve12206
theorem solve12201 : AffineWireTree.Solves t12201 goal := N12201.conclusion
theorem solve12200 : AffineWireTree.Solves t12200 goal := N12200.conclusion
theorem solve12199 : AffineWireTree.Solves t12199 goal := AffineWireTree.combine t12199 l12199 goal solve12200 solve12201
theorem solve12198 : AffineWireTree.Solves t12198 goal := AffineWireTree.combine t12198 l12198 goal solve12199 solve12202
theorem solve12197 : AffineWireTree.Solves t12197 goal := N12197.conclusion
theorem solve12196 : AffineWireTree.Solves t12196 goal := AffineWireTree.combine t12196 l12196 goal solve12197 solve12198
theorem solve12195 : AffineWireTree.Solves t12195 goal := AffineWireTree.combine t12195 l12195 goal solve12196 solve12207
theorem solve12194 : AffineWireTree.Solves t12194 goal := AffineWireTree.combine t12194 l12194 goal solve12195 solve12210
theorem solve12193 : AffineWireTree.Solves t12193 goal := N12193.conclusion
theorem solve12192 : AffineWireTree.Solves t12192 goal := N12192.conclusion
theorem solve12191 : AffineWireTree.Solves t12191 goal := N12191.conclusion
theorem solve12190 : AffineWireTree.Solves t12190 goal := AffineWireTree.combine t12190 l12190 goal solve12191 solve12192
theorem solve12189 : AffineWireTree.Solves t12189 goal := N12189.conclusion
theorem solve12188 : AffineWireTree.Solves t12188 goal := AffineWireTree.combine t12188 l12188 goal solve12189 solve12190
theorem solve12187 : AffineWireTree.Solves t12187 goal := AffineWireTree.combine t12187 l12187 goal solve12188 solve12193
theorem solve12186 : AffineWireTree.Solves t12186 goal := AffineWireTree.combine t12186 l12186 goal solve12187 solve12194
theorem solve12185 : AffineWireTree.Solves t12185 goal := N12185.conclusion
theorem solve12184 : AffineWireTree.Solves t12184 goal := N12184.conclusion
theorem solve12183 : AffineWireTree.Solves t12183 goal := N12183.conclusion
theorem solve12182 : AffineWireTree.Solves t12182 goal := N12182.conclusion
theorem solve12181 : AffineWireTree.Solves t12181 goal := N12181.conclusion
theorem solve12180 : AffineWireTree.Solves t12180 goal := N12180.conclusion
theorem solve12179 : AffineWireTree.Solves t12179 goal := AffineWireTree.combine t12179 l12179 goal solve12180 solve12181
theorem solve12178 : AffineWireTree.Solves t12178 goal := AffineWireTree.combine t12178 l12178 goal solve12179 solve12182
theorem solve12177 : AffineWireTree.Solves t12177 goal := AffineWireTree.combine t12177 l12177 goal solve12178 solve12183
theorem solve12176 : AffineWireTree.Solves t12176 goal := N12176.conclusion
theorem solve12175 : AffineWireTree.Solves t12175 goal := N12175.conclusion
theorem solve12174 : AffineWireTree.Solves t12174 goal := N12174.conclusion
theorem solve12173 : AffineWireTree.Solves t12173 goal := AffineWireTree.combine t12173 l12173 goal solve12174 solve12175
theorem solve12172 : AffineWireTree.Solves t12172 goal := N12172.conclusion
theorem solve12171 : AffineWireTree.Solves t12171 goal := AffineWireTree.combine t12171 l12171 goal solve12172 solve12173
theorem solve12170 : AffineWireTree.Solves t12170 goal := AffineWireTree.combine t12170 l12170 goal solve12171 solve12176
theorem solve12169 : AffineWireTree.Solves t12169 goal := N12169.conclusion
theorem solve12168 : AffineWireTree.Solves t12168 goal := N12168.conclusion
theorem solve12167 : AffineWireTree.Solves t12167 goal := N12167.conclusion
theorem solve12166 : AffineWireTree.Solves t12166 goal := N12166.conclusion
theorem solve12165 : AffineWireTree.Solves t12165 goal := AffineWireTree.combine t12165 l12165 goal solve12166 solve12167
theorem solve12164 : AffineWireTree.Solves t12164 goal := AffineWireTree.combine t12164 l12164 goal solve12165 solve12168
theorem solve12163 : AffineWireTree.Solves t12163 goal := N12163.conclusion
theorem solve12162 : AffineWireTree.Solves t12162 goal := AffineWireTree.combine t12162 l12162 goal solve12163 solve12164
theorem solve12161 : AffineWireTree.Solves t12161 goal := N12161.conclusion
theorem solve12160 : AffineWireTree.Solves t12160 goal := AffineWireTree.combine t12160 l12160 goal solve12161 solve12162
theorem solve12159 : AffineWireTree.Solves t12159 goal := N12159.conclusion
theorem solve12158 : AffineWireTree.Solves t12158 goal := N12158.conclusion
theorem solve12157 : AffineWireTree.Solves t12157 goal := N12157.conclusion
theorem solve12156 : AffineWireTree.Solves t12156 goal := AffineWireTree.combine t12156 l12156 goal solve12157 solve12158
theorem solve12155 : AffineWireTree.Solves t12155 goal := AffineWireTree.combine t12155 l12155 goal solve12156 solve12159
theorem solve12154 : AffineWireTree.Solves t12154 goal := N12154.conclusion
theorem solve12153 : AffineWireTree.Solves t12153 goal := AffineWireTree.combine t12153 l12153 goal solve12154 solve12155
theorem solve12152 : AffineWireTree.Solves t12152 goal := N12152.conclusion
theorem solve12151 : AffineWireTree.Solves t12151 goal := N12151.conclusion
theorem solve12150 : AffineWireTree.Solves t12150 goal := AffineWireTree.combine t12150 l12150 goal solve12151 solve12152
theorem solve12149 : AffineWireTree.Solves t12149 goal := AffineWireTree.combine t12149 l12149 goal solve12150 solve12153
theorem solve12148 : AffineWireTree.Solves t12148 goal := AffineWireTree.combine t12148 l12148 goal solve12149 solve12160
theorem solve12147 : AffineWireTree.Solves t12147 goal := AffineWireTree.combine t12147 l12147 goal solve12148 solve12169
theorem solve12146 : AffineWireTree.Solves t12146 goal := AffineWireTree.combine t12146 l12146 goal solve12147 solve12170
theorem solve12145 : AffineWireTree.Solves t12145 goal := AffineWireTree.combine t12145 l12145 goal solve12146 solve12177
theorem solve12144 : AffineWireTree.Solves t12144 goal := AffineWireTree.combine t12144 l12144 goal solve12145 solve12184
theorem solve12143 : AffineWireTree.Solves t12143 goal := N12143.conclusion
theorem solve12142 : AffineWireTree.Solves t12142 goal := N12142.conclusion
theorem solve12141 : AffineWireTree.Solves t12141 goal := N12141.conclusion
theorem solve12140 : AffineWireTree.Solves t12140 goal := N12140.conclusion
theorem solve12139 : AffineWireTree.Solves t12139 goal := AffineWireTree.combine t12139 l12139 goal solve12140 solve12141
theorem solve12138 : AffineWireTree.Solves t12138 goal := N12138.conclusion
theorem solve12137 : AffineWireTree.Solves t12137 goal := AffineWireTree.combine t12137 l12137 goal solve12138 solve12139
theorem solve12136 : AffineWireTree.Solves t12136 goal := AffineWireTree.combine t12136 l12136 goal solve12137 solve12142
theorem solve12135 : AffineWireTree.Solves t12135 goal := AffineWireTree.combine t12135 l12135 goal solve12136 solve12143
theorem solve12134 : AffineWireTree.Solves t12134 goal := AffineWireTree.combine t12134 l12134 goal solve12135 solve12144
theorem solve12133 : AffineWireTree.Solves t12133 goal := AffineWireTree.combine t12133 l12133 goal solve12134 solve12185
theorem solve12132 : AffineWireTree.Solves t12132 goal := N12132.conclusion
theorem solve12131 : AffineWireTree.Solves t12131 goal := N12131.conclusion
theorem solve12130 : AffineWireTree.Solves t12130 goal := AffineWireTree.combine t12130 l12130 goal solve12131 solve12132
theorem solve12129 : AffineWireTree.Solves t12129 goal := N12129.conclusion
theorem solve12128 : AffineWireTree.Solves t12128 goal := AffineWireTree.combine t12128 l12128 goal solve12129 solve12130
theorem solve12127 : AffineWireTree.Solves t12127 goal := N12127.conclusion
theorem solve12126 : AffineWireTree.Solves t12126 goal := AffineWireTree.combine t12126 l12126 goal solve12127 solve12128
theorem solve12125 : AffineWireTree.Solves t12125 goal := N12125.conclusion
theorem solve12124 : AffineWireTree.Solves t12124 goal := N12124.conclusion
theorem solve12123 : AffineWireTree.Solves t12123 goal := AffineWireTree.combine t12123 l12123 goal solve12124 solve12125
theorem solve12122 : AffineWireTree.Solves t12122 goal := N12122.conclusion
theorem solve12121 : AffineWireTree.Solves t12121 goal := AffineWireTree.combine t12121 l12121 goal solve12122 solve12123
theorem solve12120 : AffineWireTree.Solves t12120 goal := N12120.conclusion
theorem solve12119 : AffineWireTree.Solves t12119 goal := N12119.conclusion
theorem solve12118 : AffineWireTree.Solves t12118 goal := AffineWireTree.combine t12118 l12118 goal solve12119 solve12120
theorem solve12117 : AffineWireTree.Solves t12117 goal := N12117.conclusion
theorem solve12116 : AffineWireTree.Solves t12116 goal := AffineWireTree.combine t12116 l12116 goal solve12117 solve12118
theorem solve12115 : AffineWireTree.Solves t12115 goal := AffineWireTree.combine t12115 l12115 goal solve12116 solve12121
theorem solve12114 : AffineWireTree.Solves t12114 goal := AffineWireTree.combine t12114 l12114 goal solve12115 solve12126
theorem solve12113 : AffineWireTree.Solves t12113 goal := AffineWireTree.combine t12113 l12113 goal solve12114 solve12133
theorem solve12112 : AffineWireTree.Solves t12112 goal := AffineWireTree.combine t12112 l12112 goal solve12113 solve12186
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
    have v12111 : Valid t12111 x := by
      refine push_valid 38 t12110 ⟨l12110, false⟩ x v12110 ?_
      change 0 ≤ evalLinear l12110 x
      rw [e12110]
      exact hpos 1231 (by decide)
    have e12111 : evalLinear l12111 x = signedMass w 1444 := eval_mask w 1444 l12111 (by decide +kernel)
    have v12112 : Valid t12112 x := by
      refine push_valid 38 t12111 ⟨l12111, false⟩ x v12111 ?_
      change 0 ≤ evalLinear l12111 x
      rw [e12111]
      exact hpos 1444 (by decide)
    exact solve12112 x (fun j => hw.nonneg _) (weights_mass w hw) v12112
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
