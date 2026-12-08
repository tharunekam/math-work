import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
def t8833 := AffineClosure.positive t8832 l8832
def l8833 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8834 := AffineClosure.positive t8833 l8833
def l8834 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t8835 := AffineClosure.positive t8834 l8834
def l8835 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t9031 := AffineClosure.negative t8835 l8835
def l9031 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t9703 := AffineClosure.negative t9031 l9031
def l9703 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t9881 := AffineClosure.negative t9703 l9703
def l9881 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t9882 := AffineClosure.positive t9881 l9881
def l9882 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t9883 := AffineClosure.positive t9882 l9882
def l9883 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t9884 := AffineClosure.positive t9883 l9883
def l9884 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9885 := AffineClosure.positive t9884 l9884
def t9886 := AffineClosure.negative t9884 l9884
def l9886 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9887 := AffineClosure.positive t9886 l9886
def l9887 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t9888 := AffineClosure.positive t9887 l9887
def l9888 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t9889 := AffineClosure.positive t9888 l9888
def t9890 := AffineClosure.negative t9888 l9888
def t9891 := AffineClosure.negative t9887 l9887
def t9892 := AffineClosure.negative t9886 l9886
def l9892 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t9893 := AffineClosure.positive t9892 l9892
def t9894 := AffineClosure.negative t9892 l9892
def t9895 := AffineClosure.negative t9883 l9883
def l9895 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t9896 := AffineClosure.positive t9895 l9895
def l9896 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9897 := AffineClosure.positive t9896 l9896
def t9898 := AffineClosure.negative t9896 l9896
def l9898 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9899 := AffineClosure.positive t9898 l9898
def t9900 := AffineClosure.negative t9898 l9898
def l9900 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t9901 := AffineClosure.positive t9900 l9900
def t9902 := AffineClosure.negative t9900 l9900
def l9902 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t9903 := AffineClosure.positive t9902 l9902
def t9904 := AffineClosure.negative t9902 l9902
def l9904 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t9905 := AffineClosure.positive t9904 l9904
def t9906 := AffineClosure.negative t9904 l9904
def t9907 := AffineClosure.negative t9895 l9895
def l9907 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,-1]
def t9908 := AffineClosure.positive t9907 l9907
def l9908 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9909 := AffineClosure.positive t9908 l9908
def t9910 := AffineClosure.negative t9908 l9908
def t9911 := AffineClosure.negative t9907 l9907
def l9911 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t9912 := AffineClosure.positive t9911 l9911
def t9913 := AffineClosure.negative t9911 l9911
def l9913 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t9914 := AffineClosure.positive t9913 l9913
def t9915 := AffineClosure.negative t9913 l9913
end W113Vega13.C00

namespace W113Vega13.C00.N9885
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9885
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9885.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x18a9f,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x24562,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,88430,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012e020904]⟩,⟨2,0x1f595,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b0205350532052c0a220620021d02180f0f]⟩,⟨2,71604,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013402]⟩,⟨2,99315,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,31258,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,918,0x110010000211,[.raw 2 0x35f7ff5 23 0x135020a3405300a2b0220021d021804110a060a030f13]⟩,⟨2,0x28748,0x110010000112,[.raw 2 0x35f7fd7 21 0x135020a3405300a2b0220021d021704120a030f11]⟩,⟨2,0x2829e,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9885.length) := [(425,0,0),(3295,0,1),(2825,0,2),(3071,0,3),(1126,0,4),(2881,0,5),(2807,0,6),(2621,0,7),(2847,0,8),(2865,0,9),(2478,0,10),(3351,0,11),(3375,0,12),(908,1,1),(2496,1,2),(0x4c588,1,3),(1987,1,4),(2366,1,5),(2854,1,6),(2068,1,7),(2326,1,8),(2544,1,9),(2425,1,10),(0x3b4072,1,11),(2396,1,12),(1191,2,2),(2407,2,3),(2972,2,4),(2274,2,5),(2250,2,6),(2246,2,7),(2280,2,8),(2260,2,9),(2222,2,10),(2605,2,11),(2533,2,12),(1038,3,3),(2560,3,4),(2321,3,5),(2552,3,6),(2350,3,7),(2318,3,8),(2406,3,9),(2517,3,10),(2046,3,11),(2173,3,12),(0x1bd1f,3,29),(0xa4baf7,3,35),(0x15337d,3,47),(0x3a1a07,3,52),(305,4,4),(3062,4,5),(3157,4,6),(3119,4,7),(3029,4,8),(3085,4,9),(3331,4,10),(1934,4,11),(2123,4,12),(38711,4,44),(1173,5,5),(2213,5,6),(2492,5,7),(2307,5,8),(2308,5,9),(2401,5,10),(2193,5,11),(2156,5,12),(1071,6,6),(2210,6,7),(2290,6,8),(2173,6,9),(2133,6,10),(2842,6,11),(2614,6,12),(0x28e19,6,39),(1460,7,7),(2469,7,8),(2391,7,9),(2815,7,10),(1729,7,11),(1640,7,12),(1179,8,8),(2327,8,9),(2453,8,10),(2293,8,11),(2154,8,12),(1130,9,9),(2278,9,10),(2427,9,11),(2353,9,12),(66776,9,36),(1324,10,10),(2198,10,11),(1904,10,12),(1215,11,11),(2774,11,12),(0x43331c,11,52),(1570,12,12),(0x5f05c,12,29),(51369,13,29),(0x5e9ce,13,35),(98391,14,25),(11504,14,39),(0x3d9c4,14,53),(0x7561e,15,44),(9811,15,53),(19058,17,29),(0x2cc22,17,36),(21361,17,39),(86577,18,25),(0x4e0ea,18,29),(18408,18,47),(0x5d30e,18,53),(53197,21,29),(0x78e55,21,53),(39503,22,53),(0x54213,23,44),(0x7ee98,24,34),(0xc1cd5,24,36),(0x4c529,24,48),(0x38f12,24,52),(19473,25,28),(0x4a760,25,29),(0xf9ebc,25,35),(3862,25,38),(0x49c19,25,43),(0x873e1,25,44),(0x27c14,25,45),(0x44fe8,25,49),(0x127762,25,52),(25869,26,29),(84373,26,53),(0x445ec,29,30),(0x1b707,29,32),(41638,29,33),(10931,29,38),(0x8657b,29,46),(17748,30,32),(0x37433,30,44),(12023,30,51),(0x22492,30,52),(0x1bcd3,32,35),(0x208323,32,36),(0x5e029,33,44),(24839,33,53),(0x16af81,34,52),(0x4db16c,35,35),(57507,35,40),(0x4d1e4e,35,47),(0x3bf228,36,47),(0x5ebd4,36,52),(292,39,39),(33184,39,46),(12917,39,48),(15117,41,44),(12350,41,48),(203,42,53),(0x876b8,44,44),(0x16272e,44,47),(0x2da58,44,51),(43245,44,52),(0x99130,45,52),(0x1840a9,47,48),(0x107919,50,53),(0x659e4,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35405,![2,1,1,0,-3,-1,1,-3,-1,0,-2,3,4]),(284,![16,10,8,-2,-26,-8,10,-33,-7,-1,-23,29,40]),(243,![18,-36,9,-20,-40,2,24,-6,2,10,12,-28,-10]),(10589,![1,-4,-2,2,2,-2,3,2,-3,-2,1,3,1])]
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
theorem conclusion : AffineWireTree.Solves t9885 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9885

namespace W113Vega13.C00.N9889
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9889
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9889.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1d7a5,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012e020904]⟩,⟨2,0x4d5ba,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,36090,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x1c3e1,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013402]⟩,⟨2,29914,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,0x35a35,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x25ce7,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020b04013502]⟩,⟨2,6161,0x1100110201100,[.raw 2 0x17d7f5f 21 0x1370205340530052c052b0a230420041d02190a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9889.length) := [(5461,0,0),(10442,0,1),(10670,0,2),(10411,0,3),(10731,0,4),(10504,0,5),(10880,0,6),(11327,0,7),(10513,0,8),(10197,0,9),(10958,0,10),(10884,0,11),(10850,0,12),(5629,1,1),(10650,1,2),(11243,1,3),(10947,1,4),(10972,1,5),(10472,1,6),(10387,1,7),(10945,1,8),(10921,1,9),(10430,1,10),(10716,1,11),(10618,1,12),(0xb3dab,1,52),(0x15c60f,1,53),(5102,2,2),(10405,2,3),(11221,2,4),(11034,2,5),(10697,2,6),(11910,2,7),(11052,2,8),(10281,2,9),(11227,2,10),(9867,2,11),(9837,2,12),(6154,3,3),(11492,3,4),(10853,3,5),(9978,3,6),(9645,3,7),(10879,3,8),(11388,3,9),(10002,3,10),(11722,3,11),(10954,3,12),(0x1c8543,3,52),(5234,4,4),(10479,4,5),(10336,4,6),(9190,4,7),(10520,4,8),(11161,4,9),(10143,4,10),(11707,4,11),(11543,4,12),(5532,5,5),(10458,5,6),(10022,5,7),(11049,5,8),(11184,5,9),(10731,5,10),(10116,5,11),(10387,5,12),(5714,6,6),(11382,6,7),(10451,6,8),(10504,6,9),(10840,6,10),(10788,6,11),(11035,6,12),(4755,7,7),(9963,7,8),(10936,7,9),(10508,7,10),(11250,7,11),(12009,7,12),(5533,8,8),(11160,8,9),(10723,8,10),(10132,8,11),(10308,8,12),(5571,9,9),(10739,9,10),(10383,9,11),(10161,9,12),(5562,10,10),(9890,10,11),(10449,10,12),(6507,11,11),(11829,11,12),(0x66c94f,11,35),(5600,12,12),(0x39db4c,12,35),(0x1ea90a,13,35),(0x8cf53,13,44),(0x2370c,13,48),(21468,14,48),(0x27e00,15,35),(0x3c92d,15,44),(35299,16,35),(9776,18,29),(0x8b79e,18,47),(3758,19,29),(39009,19,54),(0x8a26b,24,34),(0x15bd7f,24,36),(72023,24,48),(0x3654f,24,53),(82217,25,29),(0x196c8,25,32),(0x341ce,25,45),(0x98ae1,25,52),(0x6a891,25,53),(0x4f496,29,31),(0x519d5,29,36),(20427,29,41),(28435,29,45),(0x437c2,29,46),(0x10f2e5,29,50),(0x37527,29,51),(0x3c25e,29,52),(78056,29,55),(81945,29,56),(0x9be29,30,35),(92247,31,35),(0x14e49c,32,36),(21003,32,39),(0x806f8,32,44),(0x33c07,32,55),(0x90302,33,35),(45154,34,52),(0x3de84d,35,36),(921,35,41),(0xaf14f,35,46),(0x208589,36,44),(0x1ed1fe,36,47),(0x51874,36,52),(0x2d34ca,36,54),(0x214d31,36,56),(0x40862,37,48),(432,39,39),(40810,39,46),(2920,39,47),(44715,39,48),(58689,39,51),(98755,39,54),(0xe9ecc,43,47),(0x3ec77,43,54),(0xa2ff9,44,45),(0xf14ac,44,46),(0xdcd02,44,50),(0x1d8e3,44,52),(1342,44,54),(0x1b386e,44,56),(0xbd207,47,55),(0x506fb,48,48),(0x7b014,48,51),(0x60923,48,55),(0x3db5a,48,56),(0x7c2ec,51,54),(71452,51,55),(0xce9db,52,53),(0x3302e8,52,55),(0x8ee12,54,55),(0x54db2,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(6,![12,-4,30,-17,-36,-17,13,-40,-17,9,-12,23,36]),(45,![8,-40,8,-22,-16,-2,5,10,-2,7,26,-19,-14]),(65,![28,-29,-28,12,27,-40,10,39,-40,-18,7,35,31]),(1552,![15,-10,8,-19,-17,-23,22,1,-23,-10,-11,40,39]),(639,![7,-6,15,-40,-24,0,15,11,0,-10,17,-35,-9]),(2776,![32,-8,6,-3,24,-10,-33,0,-10,-40,8,2,-11])]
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
theorem conclusion : AffineWireTree.Solves t9889 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9889

namespace W113Vega13.C00.N9890
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9890
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9890.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x165d92180c536c142fc12,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x2886ac8b6b117e1d0470,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012e020904]⟩,⟨2,0x6920739991ff064ed9cc,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b020538053605340a230220041d0218020f0f11]⟩,⟨2,0x99d7064a370b7e0a92e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x20d39e8b1d356e2c2f6ec,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x134024b387d367d30642e012a0a28092702ac230a1e641d501902f717]⟩,⟨2,0x55d24b8005c59c2c196e,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x4a26a3ebb68467fc4d9a,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013802]⟩,⟨2,0xf42e87f70cac2c182d38,0x1021011010011,[.raw 2 0x1f75df5 23 0x533052c0a2b02210420021d04190418040d1413013802]⟩,⟨2,0x7c10461427ae389122c0,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,0xcca1074c409092fd3e4e,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x11f6988e2a50114c24f16,0x2010010000111,[.raw 2 0x3df7fd5 8 0x133020135020b04]⟩,⟨2,0x177e7f6cd5c33f29a0fe,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013502]⟩,⟨2,0x113839096083113cc096,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013502]⟩,⟨2,0x8ba091f6fe4e6f793b02,0x110210000111,[.raw 2 0x35f7fd5 27 0x5380a3705360a330530052f052e052d0a24081d02181417013502]⟩,⟨2,0x21b8512ae3b8c6e689d7e,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9890.length) := [(0xf88d2b6b9f7a7d003a34,1,33),(0x419eed5dbe76e3a242a4,13,13),(0x4177287bf45cc1203928,13,14),(0x16124616fa84acba7881e,13,44),(0x88e0dc08482b2e8f3aa0,14,35),(0x6ee3a5a9f0cb004121ee,14,51),(0x1246974ff40bc9e102e28,15,44),(0x52d54c21ead929e7ec61a,16,54),(0x1f8f764e0cce4d33d1f8c,17,17),(0x15db05a7424d303c1c388,17,25),(0x26db7365332539b53ec2,17,39),(0xfcc8a3ab096cc4c8af24,18,29),(0x1a5a2a296bf3cf383114e,18,52),(0x3e437057512cdead7d98a,18,54),(0x4f73574094fb3d6b0da0,19,29),(0x4b1a7bad861bd65f1ea8,20,47),(0x2bd5cc5b58d83b00e74c4,20,48),(0xdeb8623269fcef160a76,21,44),(0x6e8c5bc4ba7b2b6c1e30,22,54),(0x5089e811b4b068b4a734,23,24),(0x4c12b474bf2f3542416c,23,25),(0x5abcecc0044d82c6e68c,23,29),(0x72cb4d6709d65e72f444,23,36),(0x29e97e419a7b8651d68a6,23,48),(0x562848c5ea188c671724,24,24),(0x1012875c0da2624bf99bc,24,29),(0x72de5c421ca12fe44871c,24,36),(0xce4f8d5c1904e3cad1a,24,40),(0x3562950365089a4c158e,24,48),(0x125c5d05aeeb8a39a2d12,24,56),(0x9985333c3e4879e18064,25,25),(0x6970f94a47f09e5c9118,25,26),(0xece29366fdd78f34c4a0,25,33),(0x9a65af2d3ce3a7b96cf8,25,44),(0x4c11d3d9fc449f303babc,25,53),(0x2912c9ba34b25e8efd992,26,44),(0x155e006ca66e9c7ec073c,28,47),(0x49ce56193d3b21b38ac8,28,52),(0x1d85bc0a187e0d7b0450,29,29),(0x15a5a2e64922da2bf15d0,29,31),(0x17782da0d3eab62969f68,29,32),(0xb5864a5e1ae3bffa3708,29,33),(0x2684bf57164622cee56,29,38),(0x22d2161371fb3cf4b704,29,39),(0x1a63469fdbe92a9b80a2,29,40),(0x192f16f522f716a29950,29,42),(0xe35631e34c4be8f5b070,30,31),(0x1a3401b2642c56ed6b22a,30,52),(0x1c3f52ecdae23342d81bc,30,53),(0xf031233f46d5dbc351a0,31,32),(0xa9e47e3dbc85feac0ee6,31,44),(0xf39f2b8264eb905595e8,31,48),(0x684d2dc4287851e5fc2cc,32,36),(0xd531481752a3015e81e,32,40),(0xe9c5c698a70f50fc042,32,55),(0x3ff3c1a1d6546ab7be0da,32,56),(0x3f9ea1077d000ca030826,33,44),(0xf45628ce31ffbba14bb6,33,54),(0xb89acb9ea48ab48cf964,38,44),(0x6a75cd7e5ba3355fc999,38,56),(0x2ae8a7f1bfcb0b15f75,39,39),(0x95ed8d342efd99d79023,39,46),(0x15a9f7566ea4d9845635,39,47),(0x225ecdf2190e536f59fd,39,48),(0x2eb8d4c53c5ddff259ea,39,51),(0x68ca223ca9027ac2d62c,39,52),(0x21b3eae1979ba18e270b,39,53),(0x35b8657e6a893f0e0f06,40,52),(0x625fa563d60d64009a2,40,54),(0x14001a3d449c8a432796,41,44),(0x2061ad7e1cb7e6e31080,41,48),(0x25a80a53c1594370dc9c,41,52),(0x1f6242b181c1c796fb0b,42,48),(0xc0f546335931539a24b,42,51),(0x681070916f0c01cccea4,42,54),(0x793e6aa7ea2af0cc3e6f6,47,48),(0x33bed17f4522ce7951cf0,47,56)]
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
theorem conclusion : AffineWireTree.Solves t9890 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9890

namespace W113Vega13.C00.N9891
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9891
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9891.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x843411e810c68bb64de12,0x1000100121100,[.raw 2 0x1fdf75f 12 0x134020137012f012d020b08]⟩,⟨2,0x3fdf206894b3ce056e2a0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x62c89f8541ced9d058fbe,0x1000110121100,[.raw 2 0x1fd775f 12 0x134012f012d060137020b04]⟩,⟨2,0x82fcd649698f51224e8ca,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x1268b38f4eaffa5ac7162,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904013402]⟩,⟨2,0x35f8ca86eda62cf8ac554,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,0x62052276d130d114c682,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x9859f205f474aa6be2bba,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x33f9600f4214862249c88,0x1120110101100,[.raw 2 0x17d775f 10 0x1360134012506013702]⟩,⟨2,0x1084f5371f3d15b3859d2,0x2010010000111,[.raw 2 0x3df7fd5 8 0x133020135020b04]⟩,⟨2,0x297c657a32889bcca4f8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013502]⟩,⟨2,0x510fc707e39adf18b5c0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013502]⟩,⟨2,0x7cc3ad33ff43e2c5a3b42,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020b04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9891.length) := [(0xab5a2572af4316f187eb8,1,19),(0x29a4c2ed423b965e6f838,1,25),(0x131c596336d4050487b9e,6,39),(0x4d6ae50aba1474bee9b214,13,35),(0x170be5a0d67ea42798c82a,13,44),(0x1dcff8c4b073adcda5ee8,15,35),(0x2ca455f7a74522d00487f8,16,54),(0x3e3c12bd1f21651706606,16,55),(0xd8764600b6408d758e42,17,39),(0x12dc7af66bbaecf9e113c,19,19),(0x109fdbcb6c46516ca61676,19,50),(0x67e80fe5ff238ad3ee180,19,54),(0x49ef03cfa47236f89fe50,19,55),(0x265657a92b635ab6b46b4,20,36),(0x678eee33d6246c2d8cd28,23,35),(0x1799dfb64e3c92b1af238,23,55),(0x64d3d3d04e4ae3c8431d8,24,24),(0xa182718794aef26bfe380,24,34),(0xb2eca8bc4c69f0261ed30,24,35),(0x60b078ddbd38b63f5a958,24,36),(0xb271a318977cace967e,24,40),(0xfc6dd1a0722f7655b65e0,24,44),(0x1191bcfcd2495fc44e63c0,24,48),(0x917fad64ec70ba3a324ea,24,52),(0x3a9c2a1dd582f41eb08f4,25,35),(0x24a96a1da69275a9a736,25,39),(0x2048d262dde2a79be09682,25,44),(0xabb16bf46b3e141c85380,25,52),(0x171c240655df2470c7e4b8,25,53),(0x9266167860a5ff287be66,25,54),(0xbd0388fcc408fb508e8be,25,55),(0xf355b5bb51d8efa114c1e,26,52),(0x71b715c6bbc1f12799a14,29,29),(0x24f250e167846f8b57fd8,30,30),(0xdda670189a1cbf5c936e0,30,35),(0x368d37bcf9d4367844ea00,30,36),(0x53bc66735e0fcd7bad46c,30,44),(0xb96961053262cf10c280a,30,48),(0x1ea425b448732a57447fd0,30,52),(0x1a59e6d6f4232bf0e1b148,30,55),(0x78c360e3dc057d73b6712,31,44),(0x10d78cab8711c06f23e2de,31,55),(0xb86428c025197ef5cb30,32,34),(0x17e3348a675161da528b00,32,44),(0x6eee917962664188937e2,32,48),(0xb30b71c2eda0b3a68daa,34,40),(0x515f4374b9ea4b81390ee,35,38),(0x20a70d81ab29831159e68,35,41),(0x8026e9d042097cd9a83fa,36,38),(0x27e615aa42b7f2174f97c,36,40),(0x5a87868699d2062faac4,36,41),(0x1eea5bfddb19d303787598,36,48),(0x350080c81bc4be98a81f0a,36,55),(0x1c0b120032117c47aa855,38,44),(0xde4b7ceb99c910d15f44,38,52),(0x1de1be9db7b6fc1d3897,39,39),(0x3ce9bbcc262063798eafa,39,46),(0x13451f2387a67bf9f7367,39,47),(0x17373fa54f214bc9a361c,39,48),(0x21f1624cd016b5f6ef4c0,39,52),(0x102d9e7983698a5bef12a,39,55),(0xde2fc61d3e0477023a1e,40,44),(0x303607eed9c26b4e1f772,40,47),(0x4459bcfdd2ad6f4cf7de,40,48),(0x2a74b390f56b730596b8,40,51),(0x184d77c0be9ac008e9598,40,55),(0x15f2d4821cf452059a128,41,48),(0xa0b8642b3d748e1f4f74,41,54),(0x9ca7e6b26f4919f60826,41,55),(0xf4a16803c1a0f12626fb,42,48),(0x8f77d7438b7469577d8b,43,51),(0xefcf5222acdc9023bac09,44,47),(0x1501b986f8ab811d11ca44,44,54),(0xf0d96160033019b6da6ad,44,55),(0xa3cfdd5b24c75fccf7935,46,51),(0x21557ce88ff06ca103ad3a,47,48),(0x108210d1ade6a601d088fa,47,53),(0x1dcdf3d3622697e4c8ea85,50,50),(0x2071f84f65e7aae31d89cb,51,51)]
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
theorem conclusion : AffineWireTree.Solves t9891 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9891

namespace W113Vega13.C00.N9893
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9893
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9893.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xfceae04,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x9ee4435,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012e020904]⟩,⟨2,0x244b6bd,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x6224778,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013402]⟩,⟨2,0xefed5b1,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x1285af,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13102012f02]⟩,⟨2,0x421bac0,0x110211000110,[.raw 2 0x35f5fd7 6 0x12f02013102]⟩,⟨2,0x5873463,0x2010010000111,[.raw 2 0x3df7fd5 8 0x133020135020b04]⟩,⟨2,0xbc8f0f,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020b04013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9893.length) := [(0x81786,0,0),(0x10292d,0,1),(0x1028c4,0,2),(0x102c20,0,3),(0x102f96,0,4),(0x1029fa,0,5),(0x102cc1,0,6),(0x102b99,0,7),(0x1029d4,0,8),(0x102791,0,9),(0x102aaf,0,10),(0x102c23,0,11),(0x102e64,0,12),(0x816a6,1,1),(0x102da3,1,2),(0xd9ed7770,1,3),(0x102869,1,4),(0x102c30,1,5),(0x102aa4,1,6),(0x102b72,1,7),(0x102c89,1,8),(0x102cde,1,9),(0x102dc7,1,10),(0x102cc8,1,11),(0x102998,1,12),(0x11b3885b,1,18),(0xaa4aaa,1,39),(0x115238ad,1,53),(0x81738,2,2),(0x102b9d,2,3),(0x1026d6,2,4),(0x102b42,2,5),(0x102b39,2,6),(0x102bf5,2,7),(0x102b62,2,8),(0x102a7e,2,9),(0x10307a,2,10),(0x103001,2,11),(0x102a25,2,12),(0x8154c,3,3),(0x102cfe,3,4),(0x102d3e,3,5),(0x1029ca,3,6),(0x102b6c,3,7),(0x102d4a,3,8),(0x1030d0,3,9),(0x102688,3,10),(0x1027e7,3,11),(0x102a76,3,12),(0xad2eb4c7,3,34),(0x1dbf28fa,3,35),(0x974a32b4,3,54),(0x81952,4,4),(0x102b1e,4,5),(0x102cd1,4,6),(0x102a53,4,7),(0x102afc,4,8),(0x102ab3,4,9),(0x1026a7,4,10),(0x10283e,4,11),(0x102e9c,4,12),(0x8161e,5,5),(0x102bdb,5,6),(0x102b8a,5,7),(0x102c5d,5,8),(0x102a8e,5,9),(0x102de8,5,10),(0x102b35,5,11),(0x102a4e,5,12),(0x81600,6,6),(0x102bd2,6,7),(0x102bcd,6,8),(0x102f1e,6,9),(0x1026e4,6,10),(0x10291d,6,11),(0x102d1d,6,12),(0x68d55056,6,35),(0x815f6,7,7),(0x102b6c,7,8),(0x1029e3,7,9),(0x102d7f,7,10),(0x102ba8,7,11),(0x102b3e,7,12),(0x8162e,8,8),(0x102abd,8,9),(0x102dc7,8,10),(0x102ad9,8,11),(0x102a25,8,12),(0x81544,9,9),(0x102ebc,9,10),(0x103061,9,11),(0x102e6c,9,12),(0x634678d0,9,35),(0x81647,10,10),(0x102843,10,11),(0x102510,10,12),(0x8171d,11,11),(0x102bbb,11,12),(0x2d1e636d,11,29),(0x1a612777,11,32),(0x94c9f73,11,33),(0x9716f0fb,11,35),(0x67f7d1e5,11,52),(0x8182d,12,12),(0x5b251215,13,35),(0x2d00f39d,13,44),(0x5ebf73d,18,29),(0x21e0b30e,18,47),(0xb23cd9a,18,55),(0xa315be0,25,29),(0x3de17a0,25,34),(0x2a027512,25,35),(0x40318b7,25,44),(0x11a3ef8e,25,50),(0x168e2db9,25,52),(0x52cc6b0,29,29),(0x1c0b5b44,29,35),(0x4e7f7115,29,36),(0x11fa985,29,40),(0x5722852,29,43),(0x11011fc0,29,46),(0x9807906,29,48),(0x1bb21852,29,51),(0x1597ed40,29,54),(0xbbb40d9,30,51),(0xb33cba0,30,52),(0x4323d13,31,47),(0x3d7aecba,32,36),(0x10dbf9d5,32,44),(0x145ab94,32,47),(0x1fd662d,32,51),(0x9e021782,34,52),(0x5a81648a,34,55),(0x9d2991,35,38),(0x4117939,35,39),(0x1ff5b7f,35,40),(0x525d95a1,35,46),(0x2eaebb65,35,47),(0xb2b86b3b,36,44),(0x7f54ce74,36,47),(0xbbfcb3,36,48),(0x3a2a890d,36,52),(0xb46616b7,36,55),(0x1dad3860,37,48),(0x1a039,39,39),(0x5f6d0d6,39,46),(0x20b8900,39,47),(0x32c6bf,39,48),(0xe20b8,39,51),(0x7647da,39,54),(0x75da37,40,48),(0x1b93f0,40,51),(0x64adb064,44,46),(0x14bd3d15,44,47),(0x12e82ef0,44,51),(0x10c7fce3,44,52),(0x33ce5b0,44,54),(0x6aff249c,44,55),(0x15133562,45,52),(0x41537563,47,48),(0x27f828ad,48,51),(0x5c9abd4,48,54),(0x7af077b,52,53),(0x598a1c,52,54),(0x5267db2,53,54),(0x48379196,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7103c,![5,-9,30,-9,-36,-15,22,-40,-15,20,-6,5,24]),(0x10e8f2,![40,-12,4,-17,12,-17,-15,9,-22,-33,-9,29,16]),(0xbbc89,![8,-5,-18,2,18,13,-10,14,13,-31,18,-40,-29]),(0x150980,![17,-16,8,-40,-16,-14,21,12,-14,-20,8,-9,15]),(0x100656,![18,-20,-32,13,40,-5,20,-6,-5,3,-37,-14,34]),(0xde131,![14,-1,15,-34,-2,10,-23,6,10,40,-38,-29,-16])]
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
theorem conclusion : AffineWireTree.Solves t9893 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9893

namespace W113Vega13.C00.N9894
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9894
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9894.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1a466ee8c12b0e78b84ea,0x1000200111100,[.raw 2 0x1fff55f 12 0x134020137012f012d020908]⟩,⟨2,0x77b72d77ecfd18baf29e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012e020904]⟩,⟨2,0x447b1c4f7b8cdfb9717e2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x12225967292def512e5cc,0x1001010111102,[.raw 2 0x1f7755f 19 0x53405300f2d022102200218040e0f0f013702]⟩,⟨2,0x268f02145608dbde3d8e4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x13dba2bc18a9f39f16fc8,0x1000210111100,[.raw 2 0x1ff755f 12 0x134012f012d060137020904]⟩,⟨2,0x1d6c14e77c7417ae7521a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x424681fc0fcd5e6ed6f32,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013402]⟩,⟨2,0xf1658251e6721f88c40,0x111211000011,[.raw 2 0x3575ff5 12 0x137012f012d020908013402]⟩,⟨2,0x4fd66f2796d2fe89d1fc,0x1000100211100,[.raw 2 0x1fdfd5f 24 0x1340219374b30032802270196230a1f0a1e141d140d7d13]⟩,⟨2,0x3b750238b3cddb07f86c,0x1001010111002,[.raw 2 0x1f7757f 19 0x12d020f370a34053002210220021b040e140f]⟩,⟨2,0x1f0277a9122750597d1ca,0x1001010211001,[.raw 2 0x1f77d7d 31 0x12d023237053632341e33053228302d2f032764231a20121d0a13020e781b]⟩,⟨2,0x332b4576590f55078ff78,0x110101000112,[.raw 2 0x35ddfd7 19 0xf370a34053002210220021b040e140f012d02]⟩,⟨2,0x829e86cffdb42798b04c,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x17d82e3562dfea00769a0,0x110101200110,[.raw 2 0x35ddfd7 31 0x3237053632341e33053228302d2f032764231a20121d0a13020e781b012d02]⟩,⟨2,0x38b9d53f19c1b59995de,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013602]⟩,⟨2,0x78903443f7071e532da,0x1001200111001,[.raw 2 0x1f7f57d 6 0x13102012f02]⟩,⟨2,0x193403fa12692ac61bf1e,0x1021010001011,[.raw 2 0x1f77f75 21 0x12c020a3605330530052e0620021d020f0a0b0f11]⟩,⟨2,0x9e69031ddf4bdd256ad0,0x2010010000111,[.raw 2 0x3df7fd5 8 0x133020135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9894.length) := [(0x624a8aceccf62e6671490,3,13),(0x6debf194f792d074dc0a,3,39),(0x2e2b7eeb0550f7816312c,11,33),(0x1c512c5e9af6640542908,13,13),(0x50811e852677292b49a4,13,17),(0x1eb1bd4b0d7f9e3364f4b0,13,35),(0x3e62a8902e06242f4396,13,39),(0x5404cd796d9c64bf83b58,13,44),(0x4770a0b49f99c650c033e,13,50),(0x690e4dc23d72a72d2ed4,14,14),(0xb11a3a3e3159844eafc2,15,52),(0x31936178042ad6b4a4760,16,26),(0x760cd9e68326de68473e,16,46),(0x1f98b19e39c06511b2bb0,16,51),(0x53eec25ac726ea260dc88,16,52),(0x20eb7de400ceabbc4c478,17,17),(0x1bef2fff90b00c03a1434,17,25),(0x5380bf3e74879649260a,17,39),(0x8a454924fea2b8bef4,18,25),(0x973326609d851f6b55ba,21,44),(0x6e9c9f6f68df3b9bb3c70,24,24),(0x1b1d60e7731327bb08130,24,32),(0x241bf831c2cdfb670650,24,39),(0x4e8b389d7ba15579318d0,24,48),(0x407d7377e9964bfccb64e,24,54),(0x63abe5d4961a74bfd1d40,24,55),(0x625e85dca529a5d976c0c,25,29),(0x10c70aca94d489b0fd4bc,25,32),(0x1182740ea94f2654eee060,25,35),(0xdd3ba83b31045acb2,25,39),(0x1139b5b5c8e0e644dadd3a,25,44),(0x5bc524a9035334de5fbb0,25,53),(0x7e122390f74b7523fa008,26,35),(0x54679b58ea2f7d5a7dbee,26,44),(0x48ff7e87f3193a4894fec,26,50),(0x43c6d286765120f69fdf2,26,55),(0x64b4105bdc77e880dcf54,28,47),(0x98d44474b8929e372b88,29,29),(0x136adfeab7deb3a0fcf70,29,32),(0x50adc5ac715a464683bda,29,47),(0xe79d27585bb27dfe64c5a,29,55),(0x67ba19d5ee9ab146eb568,30,32),(0x6c7f436aa454274fef76e,30,44),(0x493ad13b7a32f687eee38,31,34),(0x476ca35a4ceccdecd8db0,31,35),(0x289ddbe6410ac11d3e212,31,44),(0x902d2200f0ab1e36b66e,31,48),(0x7e09b51ca55100dd599a6,31,51),(0x425db97bbd346714d56a,32,40),(0x5a639014575a24e663ba,32,41),(0xab81f90fa6e4c4bc5f328,33,35),(0x35646f4796e65fc09ff2c,33,44),(0xb3cb334c264e079e24b8,33,50),(0x1134bea536eeefd1130bec,33,55),(0x1c8f4c9de59fd7ea27eba,35,39),(0x8e5280821b89cc347f42,35,41),(0x2453add9c43d97bfdb7a1,38,44),(0x301894ba1d18674664e81,38,55),(0x1ac4ba7e7a04043db7421,39,46),(0x1345688bebd0f45eb2a82,39,47),(0x7544696c5a2200e960f4,39,52),(0x1276342039ed5d37207c2,40,45),(0x32a956797b254fc59f5e,40,46),(0x62ce248b05b0daf0205a,40,48),(0x50b3ba26d874c97e7c90,40,51),(0xec5dba827289560b78c,40,52),(0x677f45e5d022f7423554,42,46),(0x53a695cddcaadeab1ada,42,47),(0x1321a55aede5e1d110674,42,48),(0x31e79348fbe04a59be760,44,51),(0x17cd0e98d60864600827b,47,48),(0x8a5a29a70b5b23d8c8d0d,50,50),(0x49e781fcc53a8055ca2c1,51,51)]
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
theorem conclusion : AffineWireTree.Solves t9894 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9894

namespace W113Vega13.C00.N9897
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9897
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9897.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x21d0b,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,70532,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b0205360532052c0a220620021d02180f0f]⟩,⟨2,0x22207,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013402]⟩,⟨2,0x29e0a,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013202]⟩,⟨2,0x1e483,0x1001010101112,[.raw 2 0x1f77757 25 0x1e3305322330052c0127081a02190a12021146033c15013502]⟩,⟨2,69426,0x110101010002,[.raw 2 0x35dddff 25 0x135021e3305322330052c0127081a02190a12021146033c15]⟩,⟨2,0x24c21,0x110010000112,[.raw 2 0x35f7fd7 8 0x136020131020604]⟩,⟨2,0x211ca,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9897.length) := [(2519,0,0),(4907,0,1),(3901,0,2),(1382,0,3),(2735,0,4),(2359,0,5),(5655,0,6),(3373,0,7),(3971,0,8),(4585,0,9),(4129,0,10),(3912,0,11),(4111,0,12),(2214,1,1),(4249,1,2),(0x163d8b,1,3),(4042,1,4),(3580,1,5),(0x6a72ee,1,6),(2673,1,7),(2964,1,8),(3258,1,9),(3789,1,10),(0x328999,1,11),(0x94244,1,12),(11584,1,17),(0x2a99b,1,18),(4872,1,38),(58688,1,39),(0x1391fc,1,45),(0x1391c9,1,50),(2368,2,2),(4005,2,3),(3635,2,4),(4616,2,5),(3836,2,6),(3147,2,7),(2653,2,8),(2908,2,9),(4093,2,10),(4214,2,11),(4731,2,12),(1744,3,3),(2472,3,4),(3960,3,5),(5151,3,6),(4686,3,7),(6179,3,8),(4645,3,9),(4674,3,10),(4511,3,11),(2668,3,12),(0xf8f4c,3,29),(0x518e83,3,35),(0x25ddd,3,39),(0x3e3823,3,51),(1541,4,4),(3072,4,5),(4706,4,6),(4978,4,7),(5651,4,8),(5180,4,9),(4031,4,10),(3610,4,11),(3546,4,12),(0x84855,4,36),(2326,5,5),(3892,5,6),(4214,5,7),(4601,5,8),(3849,5,9),(4076,5,10),(4523,5,11),(3410,5,12),(1835,6,6),(2752,6,7),(2452,6,8),(3232,6,9),(3674,6,10),(3779,6,11),(4196,6,12),(2831,7,7),(4771,7,8),(4794,7,9),(3623,7,10),(3384,7,11),(1768,7,12),(0xd979a,7,44),(1895,8,8),(3823,8,9),(3722,8,10),(3219,8,11),(3363,8,12),(1974,9,9),(3916,9,10),(3041,9,11),(2908,9,12),(0x146609,9,25),(1790,10,10),(3789,10,11),(3985,10,12),(1710,11,11),(5942,11,12),(2710,12,12),(94208,13,48),(3554,17,39),(0x223f5,24,25),(0x1255ae,24,35),(0x1dcd2f,24,36),(3619,24,39),(0xd4d47,24,44),(0x28977,24,48),(0x33ada,24,54),(0x51294,25,29),(0x294ca,25,32),(63660,25,34),(0x6faf9,25,35),(5608,25,39),(0x642ba,25,44),(0x3e2c0,25,48),(0x5b89a,25,49),(0xd2756,25,51),(0x2084f,25,53),(559,26,39),(0x118933,29,36),(0x18b4d,29,44),(0x38247,29,47),(58656,29,52),(0x7d7fd,29,54),(0x3b233,31,44),(0x18cdea,32,36),(21842,32,39),(0x95055,32,54),(2243,33,39),(87971,33,44),(8885,33,54),(0x10c705,35,36),(0xd417c,36,50),(0x12e8e5,36,51),(0xcb804,36,54),(14260,38,48),(33697,39,48),(628,39,49),(0x1b7da,39,51),(21396,44,44),(0xf2f8f,44,47),(0x83de0,44,48),(0x5f3cb,44,51),(0x15e068,44,53),(0xa1cd1,44,54),(0x1aec82,47,48),(0x44df4,47,49),(0x1c215,47,51),(0x3f085,48,54),(0x6a5bf,49,54),(0x630fc,51,52),(0x60f66,51,53),(0x193eaa,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2098,![13,-1,0,40,22,25,-29,5,-31,-22,-9,-30,28]),(225,![2,12,0,-7,3,-1,-18,-20,0,-10,-12,24,40]),(35,![26,-14,-17,23,40,1,-30,-7,-19,-5,-5,17,-25]),(1571,![14,3,19,-24,0,-7,4,-4,-9,-40,18,3,-13]),(643,![2,20,21,-11,-6,-6,12,-31,-17,-20,2,4,40]),(2941,![6,-1,24,6,11,4,-40,1,0,3,-32,2,7]),(1307,![2,-2,-3,0,2,0,-2,-1,3,-4,1,-1,1]),(553,![40,9,-11,-40,16,-34,1,1,-8,16,-9,-4,-9]),(226,![21,16,5,-19,-29,-10,40,-29,-15,-9,15,11,9]),(0x27599,![0,0,2,0,-1,0,1,1,-2,2,0,0,-4]),(20173,![0,1,4,-1,-1,2,-3,0,-3,-2,-1,0,2]),(1717,![0,7,40,-8,-11,25,-26,1,-28,-19,-14,-2,17])]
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
theorem conclusion : AffineWireTree.Solves t9897 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9897

namespace W113Vega13.C00.N9899
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9899.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x28be3,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013202]⟩,⟨2,0x21525,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x30403,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013402]⟩,⟨2,70420,0x1001010101112,[.raw 2 0x1f77757 27 0x233723361e3305322330052c0127081a02190a1202113c17013502]⟩,⟨2,42852,0x1001210101110,[.raw 2 0x1f77757 14 0x13601320130012f012c0a013502]⟩,⟨2,97821,0x110201010001,[.raw 2 0x35fddfd 14 0x13502013601320130012f012c0a]⟩,⟨2,3678,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,78468,0x110010002111,[.raw 2 0x35f7fd5 6 0x13702013602]⟩,⟨2,63223,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1340133013206013602]⟩,⟨2,0x22cc7,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9899.length) := [(2212,0,0),(5326,0,1),(5897,0,2),(5429,0,3),(4738,0,4),(5429,0,5),(4798,0,6),(5591,0,7),(5587,0,8),(5773,0,9),(4501,0,10),(5151,0,11),(5251,0,12),(2584,1,1),(5083,1,2),(5323,1,3),(5236,1,4),(5129,1,5),(5098,1,6),(5109,1,7),(5188,1,8),(5028,1,9),(5277,1,10),(0xbdcfd,1,11),(5233,1,12),(0x36530,1,18),(0x13fbb5,1,36),(88523,1,39),(7719,1,40),(0x1113a1,1,45),(0x174570,1,46),(0x33edd7,1,50),(2101,2,2),(5108,2,3),(5765,2,4),(4733,2,5),(5534,2,6),(4858,2,7),(5008,2,8),(4391,2,9),(6066,2,10),(5218,2,11),(5238,2,12),(2158,3,3),(5225,3,4),(5316,3,5),(5916,3,6),(5050,3,7),(4609,3,8),(5131,3,9),(5374,3,10),(5340,3,11),(4964,3,12),(0x7eadd3,3,35),(0xb5005,3,44),(0x14bdee,3,47),(2628,4,4),(5504,4,5),(4634,4,6),(5471,4,7),(5480,4,8),(5249,4,9),(4429,4,10),(5313,4,11),(5343,4,12),(0x101229,4,36),(2402,5,5),(5177,5,6),(5115,5,7),(5383,5,8),(4654,5,9),(5656,5,10),(5266,5,11),(5181,5,12),(2568,6,6),(5143,6,7),(5330,6,8),(5937,6,9),(5082,6,10),(4814,6,11),(5411,6,12),(2534,7,7),(5148,7,8),(4691,7,9),(5432,7,10),(5324,7,11),(5046,7,12),(2376,8,8),(5007,8,9),(5176,8,10),(5246,8,11),(5050,8,12),(2388,9,9),(6332,9,10),(5144,9,11),(4957,9,12),(0x6fb21,9,25),(2228,10,10),(4960,10,11),(5228,10,12),(2546,11,11),(5438,11,12),(2555,12,12),(0x7119e,13,36),(0x298b2,13,48),(0x21855,16,51),(0x3d899,18,51),(27244,19,51),(0x34239,24,25),(0x146e7b,24,35),(0x15a9ed,24,36),(2939,24,39),(0xd52d0,24,44),(46614,24,48),(0x59c07,25,29),(0x41c5f,25,32),(0xa583b,25,35),(0x20e74,25,43),(0xebe7d,25,44),(0x4068d,25,48),(42244,25,51),(0x58410,25,54),(0x7cfbe,29,36),(0x64e0c,29,52),(0x6a90d,29,55),(10615,30,51),(62072,31,51),(0x1be0d0,32,36),(39130,32,39),(19867,32,44),(0x350ba,32,55),(23329,33,44),(6586,33,47),(19557,33,52),(0x260d6,35,48),(0x1d87ed,35,50),(0x38381a,35,51),(0x135c88,35,55),(0x29cfa,36,44),(0x28819a,36,51),(39131,36,54),(5364,38,48),(9396,39,48),(27309,39,51),(20339,39,54),(0x687df,43,47),(0xd67aa,43,55),(0x21f0ee,44,47),(86690,44,48),(0x9a425,44,51),(0x1598cb,44,55),(64077,47,47),(0x27ee9a,47,48),(0x2cd22,47,52),(0x1f5a3,48,51),(0x293ec,48,54),(0x4208e,51,52),(0x369d5,51,55),(0xa4546,53,55),(98665,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2,![1,1,3,1,-2,-1,4,-4,-2,0,-2,2,4]),(61727,![1,2,-1,0,0,-4,0,1,2,1,0,-2,2]),(143,![9,-27,-23,-11,0,6,-19,34,10,11,18,-17,-40]),(891,![0,1,-14,-2,-16,-15,40,-10,-10,15,31,-10,-2]),(1240,![33,-10,-15,-12,21,4,2,-24,-11,-40,15,13,-6]),(3102,![1,-1,-2,-1,0,0,-4,1,2,3,1,-2,-4]),(1935,![16,-2,-34,-8,6,-21,33,-10,-9,-10,40,-3,-6]),(274,![1,-5,-12,40,5,-16,-24,-3,21,-14,11,-14,25]),(2120,![10,-8,-20,-9,-11,-1,5,11,2,24,14,-5,-40]),(1605,![16,-18,-11,25,24,8,-40,4,5,1,-17,-2,-8]),(1818,![18,4,-9,-23,7,23,1,4,-40,16,-13,-25,20])]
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
theorem conclusion : AffineWireTree.Solves t9899 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9899

namespace W113Vega13.C00.N9901
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9901
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9901.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3bbb4,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013202]⟩,⟨2,0x29dc7,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x2a019,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013402]⟩,⟨2,9146,0x1001010101112,[.raw 2 0x1f77757 25 0x1e3305322330052c0127081a02190a12021146033c15013502]⟩,⟨2,0x1c339,0x1001210101110,[.raw 2 0x1f77757 14 0x13601320130012f012c0a013502]⟩,⟨2,29265,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x2dd01,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,41281,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013702]⟩,⟨2,22330,0x2010010000111,[.raw 2 0x3df7fd5 8 0x133020136020b04]⟩,⟨2,1033,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020b04013602]⟩,⟨2,5602,0x2110010001111,[.raw 2 0x35f7f55 10 0x132012e012c06013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9901.length) := [(4462,0,0),(8542,0,1),(8438,0,2),(8576,0,3),(8673,0,4),(8541,0,5),(8122,0,6),(8722,0,7),(8427,0,8),(8480,0,9),(8564,0,10),(8693,0,11),(8140,0,12),(4257,1,1),(8572,1,2),(8526,1,3),(8532,1,4),(8526,1,5),(8657,1,6),(8401,1,7),(8561,1,8),(8523,1,9),(8489,1,10),(0x6af100,1,11),(8637,1,12),(0x9d1b3,1,17),(0x328ab,1,18),(0x54ee9,1,23),(0x4ec75,1,25),(0x456fe,1,30),(13260,1,31),(33711,1,39),(0x38ca10,1,50),(0xe27d1,1,55),(4321,2,2),(8640,2,3),(8454,2,4),(8657,2,5),(9048,2,6),(8108,2,7),(8312,2,8),(8434,2,9),(8545,2,10),(8327,2,11),(9019,2,12),(4154,3,3),(8374,3,4),(8320,3,5),(8266,3,6),(8730,3,7),(8981,3,8),(8826,3,9),(8347,3,10),(8733,3,11),(8259,3,12),(0x1bcfb1,3,35),(0x7f420,3,47),(0x309e46,3,51),(4293,4,4),(8376,4,5),(8021,4,6),(9025,4,7),(8840,4,8),(8758,4,9),(8490,4,10),(8731,4,11),(8045,4,12),(0x1f1429,4,44),(4151,5,5),(8313,5,6),(8737,5,7),(8952,5,8),(8811,5,9),(8373,5,10),(8712,5,11),(8307,5,12),(4828,6,6),(7726,6,7),(8701,6,8),(8790,6,9),(8218,6,10),(8127,6,11),(9666,6,12),(4615,7,7),(8499,7,8),(8354,7,9),(8788,7,10),(8841,7,11),(7724,7,12),(3987,8,8),(8141,8,9),(8901,8,10),(8403,8,11),(8734,8,12),(4099,9,9),(8790,9,10),(8429,9,11),(8760,9,12),(4189,10,10),(8666,10,11),(8255,10,12),(4348,11,11),(8180,11,12),(0x23efc,11,55),(4790,12,12),(0x31e18,13,48),(53928,14,48),(9464,14,56),(68807,17,25),(0x644c4,17,35),(0x537e2,17,36),(18957,22,56),(0x27e47,24,25),(0x11c2ca,24,35),(0x172eb5,24,36),(0xa9681,24,44),(0x7372b,24,48),(0x23621,24,52),(0x51eed,25,29),(0x3f733,25,32),(0x4270c,25,35),(0x11736e,25,44),(0x918d0,25,48),(0x8e586,25,51),(0x4fe94,25,55),(0xe5309,29,36),(1013,29,39),(0x50b83,29,52),(0xaaf5e,29,56),(0x206f64,32,36),(4201,32,39),(0x3a718,32,56),(85671,33,56),(0xaeeb4,34,44),(1257,35,39),(0xd29a9,35,47),(0x8fe16,35,50),(0x2719c1,35,51),(0x112e25,35,54),(0x24c21,35,56),(0x3e2742,36,51),(34071,39,47),(17483,39,48),(30277,39,50),(65233,39,56),(0x167311,44,44),(0x382d1f,44,47),(0x35902,44,48),(0xd6e4d,44,56),(0x66171,46,51),(0x1dd940,47,48),(0x5721a,47,55),(0x1ac55,48,48),(0x5303d,48,51),(0x1ad94,48,52),(0x25c67,48,55),(0x57997,48,56),(42801,50,50),(0x1c9a70,50,51),(90100,50,55),(0x29483,51,51),(0xa55c5,51,56),(0x117010,52,56),(0x309fc,53,56),(37855,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(203,![14,4,19,-3,-24,-7,26,-40,-6,1,-11,1,24]),(78165,![4,0,0,-1,1,0,-3,-1,-3,-3,1,-1,2]),(0x31452,![0,0,0,1,2,1,-2,0,0,2,-4,-1,3]),(1419,![19,-4,-13,7,12,4,-40,25,-2,-5,7,18,-39]),(1518,![2,-1,15,-28,-20,-27,-10,6,40,29,-23,9,-10])]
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
theorem conclusion : AffineWireTree.Solves t9901 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9901

namespace W113Vega13.C00.N9903
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9903
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9903.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x42bf6e648902970,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x157893e1516e62f0,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013202]⟩,⟨2,0x7f56bf6f8e452c0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013402]⟩,⟨2,0x396a74e3903b9d8,0x1001010101112,[.raw 2 0x1f77757 25 0x5390536373305323c30052d0227101a121278036915013502]⟩,⟨2,0x533fdd99878e34c,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1340133013206013602]⟩,⟨2,0x5fe1cc32d1d084,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013702]⟩,⟨2,0x56a3661d500689c,0x1001210101110,[.raw 2 0x1f77757 30 0x1e391936193205315530372c052778240c21021a24183c01019619013502]⟩,⟨2,0xfa8a18c201a490c,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x614c8c60b4a1b10,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xabe3cf1f19b9df4,0x110201010001,[.raw 2 0x35fddfd 30 0x135021e391936193205315530372c052778240c21021a24183c01019619]⟩,⟨2,0xb5e28bb21b890c,0x110211001110,[.raw 2 0x35f5f57 19 0x12f020304013801370135013301310130020d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9903.length) := [(0x10d19b64e9382ce8,1,3),(0x49c90f5452a54880,1,24),(0x591b6c98fe258f0,1,25),(0x762979c3c7cd7f40,1,36),(0x8c73bb03b47dc08,1,39),(0x3ded73735178a3d0,1,45),(0x78819762b8c2e44c,1,50),(0x20ffa0d44a26b670,1,57),(0x36534c5a803b6900,3,32),(0x201ddeba5271a466,16,51),(0x217c2b43145d56b8,17,35),(0x150f15f24c6d66b8,18,47),(0x27ea5d7150671d54,18,51),(0x7dbbf3353dc2ad4,23,47),(0x115e154b402e7760,24,25),(0x4ae8bd27cef138,24,29),(0x38ea90a1dac6b8c8,24,36),(0x1cf19e3dbde858a8,24,44),(0x2ecad4c6c9add820,24,48),(0x9c19b21c2414048,24,56),(0x8f577c23d439398,25,29),(0x853a215562d1f50,25,32),(0x23864a9d77663088,25,35),(0x5df4e317e6344610,25,44),(0x98b26714f1128c8,25,48),(0x9350baea92b2e0a,25,51),(0x50d42961387f0e58,26,35),(0x221467531c037188,29,36),(0x16cd2806b895d560,29,45),(0x378642d2ecdd05bc,29,46),(0x1f5f1917c5815a8c,29,52),(0x1dd066c64871b0fc,30,51),(0xe85955c688005c8,30,57),(0x143e88e99a2929e4,31,44),(0x1fd5e7314c473dbc,31,47),(0x1ac9245f96eaa986,31,51),(0x1c656f8039e4c1cc,31,55),(0x3bdded5513b928e0,32,35),(0x118f5ad9e2f020c08,32,36),(0x2aec82efa61cc20,32,39),(0xcda13712fc2bb8c,32,46),(0x16099585a260951e,32,51),(0x156f9ec844e2b58c,32,54),(0x189198a005e588f4,32,57),(0x268f652c8dae73b8,33,57),(0x1f26f2eb27a2bc78,35,35),(0x15d575826fca9fc,35,45),(0x55dc6de8910cab88,35,46),(0x4a744dbe8aa84710,35,50),(0x149e05722b48fc10,35,51),(0x1de21884cce4d374,36,51),(0x6114c4f0f628df58,36,56),(0xc26155758a000248,36,57),(0x1cdf60afa3d7fc,39,39),(0x4041c35cb540180,39,47),(0xf2553a979dd22,39,54),(0x817e8598a7dc6c,39,55),(0x2bb2763e94d6232,39,57),(0xf73a8264b112f5,40,51),(0x29c9223c0fd80d82,44,45),(0xa8db68482c22fc84,44,47),(0x26cf8c749466886c,46,55),(0xdcbf28c902dd8318,47,48),(0x545c99655c21ece,47,52),(0x138548fda194f90a,47,55),(0x352315483b17c6a4,48,52),(0x3053d6c1d7e8884a,48,53),(0x4f64badda2471b2c,48,55),(0x4f89104baaf2d5d0,48,57),(0xcada9aa39f532b8,50,50),(0x21be62fbb07af54b,50,51),(0x38f86ce2c788a8fe,50,57),(0x6a2cfb95f1066e3a,51,51),(0x3a0291da8947333,51,54),(0x3b460985fd04ee6d,51,57),(0x1f12e9e3cb2de90a,52,52),(0x217e79988f320ec4,53,53),(0x251bdbd79bf0fc5a,54,57),(0x6881c9b442fbec76,55,55),(0x586cb62319da0b4e,55,57),(0x4520d2388f076912,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t9903 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9903

namespace W113Vega13.C00.N9905
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9905
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9905.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5cf4c358d67d2fce4,0x1001010101112,[.raw 2 0x1f77757 25 0x1e3305322330052c0127081a02190a12021146033c15013502]⟩,⟨2,0x1e2f26f3cd72500f8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x545917dfe9d9ed2d4,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013202]⟩,⟨2,0x1735e250e05fa8358,0x1001210101110,[.raw 2 0x1f77757 14 0x13601320130012f012c0a013502]⟩,⟨2,0x2e8ebc8a76e301514,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013402]⟩,⟨2,0x8826abe483d4c9bc,0x2010010000111,[.raw 2 0x3df7fd5 8 0x133020138020604]⟩,⟨2,0x2529c2c1885b71f50,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013602]⟩,⟨2,0x2be7e65675518ab08,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1380133012e06013602]⟩,⟨2,0x33a36ac70337cb0,0x110012001111,[.raw 2 0x35f7f55 8 0x12e020304013702]⟩,⟨2,0x255d3fdb4fac7134c,0x110201010001,[.raw 2 0x35fddfd 14 0x13502013601320130012f012c0a]⟩,⟨2,0x3deb90f358d63de8c,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x618099f8d548ecf08,0x1101021010011,[.raw 2 0x177ddf5 8 0x13a020104013902]⟩,⟨2,0x82aa65946d52823c,0x10120101100,[.raw 2 0x3ddf75f 8 0x13902013a020104]⟩,⟨2,0x1f7e4ab314b2db940,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9905.length) := [(0x29690d4de71f859230,1,14),(0x3e168ea8ee97ef9748,1,17),(0x2192bd9d4f84c3ef0,1,19),(0x63852c71e939e7500,1,31),(0xe6ae4b6222e4e23c0,1,33),(0x87d5688272a0e960,1,39),(0x35544d4a858d38924c,1,50),(0x404c84005c4dc52c8,3,39),(0x28b53225bc51d6fa54,4,58),(0x1e738f51e10529136,13,51),(0x2d5d508093ed6ab8,13,58),(0x18f8f955f98b48194,14,47),(0x41acec2cbe2fc248,15,44),(0x215c4c3563f5b06b4,15,51),(0x177a35c784682f0dc,16,44),(0x2c69aa716ee950a82,16,48),(0x159e2a60feaa271824,16,51),(0x1f5be466498d75318,17,25),(0x10cb3fb7f493fe2e68,17,35),(0x4297d6a6fd2c64c68,18,35),(0x49048d69012ab3546,20,51),(0x615914041c2a7152,22,51),(0x30d55884c96d45820,24,25),(0x63cc1f6f395970ae8,24,36),(0xa8ccecd53b81729f8,24,44),(0xd31f6bebe99f65d0a,24,48),(0x38e57cc992ff3d260,25,26),(0x53cb92c401d6ab3a8,25,29),(0x3e2ec2995cf43790,25,32),(0x16fe9d1f8b2d400f8,25,33),(0x1d00ebd35031a2c50c,25,44),(0x77559ffd60baec6be,25,48),(0x1c981995d26565a7c,25,58),(0x1d6aafa65e20b48f50,26,35),(0x650c4979ae7a9b868,26,44),(0x57ee9894e99427104,26,51),(0x33473d2800fd61dae,27,51),(0x22227b09ad0570acd0,29,36),(0x3f5323fa8a78a5b50,29,44),(0x2e75a7025ae9e9e1c,29,47),(0x9992ce2f2efbab00,29,48),(0x1c2fe35160f2610afc,29,52),(0x8fcdff762fe521bcc,29,58),(0x2b1715674579b00e0,31,51),(0x34ed0100f24a16db08,32,36),(0x65ee9005edf97504,32,39),(0x22605744862ce7dd0,33,44),(0x607b9bf4ad7f2839a,33,51),(0x1d90efcbc29adc9f8,33,56),(0x4d3adcb4a80be4288,33,58),(0x33e9a8fe389a8e3b80,35,35),(0x229dd999c9d4089248,35,46),(0x64ffe1d38e5fd2f34,35,58),(0xb5b9b6e3610961c,36,39),(0xbd3d3a04b91135d8c,36,44),(0x417d6e035b300a3dc,36,56),(0x4720d2a35a780880,38,51),(0x1a0ae5d20471056a2,39,47),(0x1101e2d7c0cb183b8,39,48),(0x12fd4e64c4d305b58,39,54),(0xca8e27d73cba95cb,40,51),(0x160099a62f8fa4ff,41,48),(0xcadfadc8dc2b4f1,41,51),(0x21aa0ee783014453,42,51),(0x1762027381cbb3fc4,43,47),(0x7b84fd5551caefc76,44,47),(0x42a63dc3a8d8ab2b54,44,57),(0x134b1c990930bf8cfc,46,52),(0x340ab62d10ec690d65,47,48),(0x28c0075361d4df3d0,47,52),(0xd498f1c5e06a6c758,48,55),(0xab58844cf4a8aa2f4,48,56),(0x25bc0d31edbcfe4dc5,48,57),(0x1caa5ec570bb45fb3e,50,50),(0x1d37a39c936dbceac2,55,55),(0xcc5367256c2dba176,55,57),(0xf29cce8c14443b5d6,56,57),(0xde44db2bccd67f076,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t9905 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9905

namespace W113Vega13.C00.N9906
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9906
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9906.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1489aa7a2f7b12c14a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x3dadcb87381148f16,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013202]⟩,⟨2,0x1505aa319803432994,0x121011000011,[.raw 2 0x3775ff5 27 0x13402053a0a380f37193305310a2c02210c20021a0218020f1e17]⟩,⟨2,0x1abc9f6593a2c978b0,0x1001010211001,[.raw 2 0x1f77d7d 12 0x12d02013a01380137022e08]⟩,⟨2,0x8ff080acc89f33624,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013602]⟩,⟨2,0x1e1222b4c40fb643f4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013402]⟩,⟨2,0x4b4f250baae497e4,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x267fa5710c093fa542,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x4219c5ae80fd926a0,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1380133012e06013602]⟩,⟨2,0xa9201386b87c90f94,0x2010010000111,[.raw 2 0x3df7fd5 8 0x133020138020604]⟩,⟨2,0x2276d32e4becef2e,0x1020010000111,[.raw 2 0x1ff7fd5 33 0x13302193a019638193601af347d2c0427012601a020321d321c3219321803a919]⟩,⟨2,0xfaec7a21a217b9cce,0x1010010000112,[.raw 2 0x1df7fd7 27 0x133020a3805360f3505340f300220021f0219021202111e031417]⟩,⟨2,0x5602f359bf738c436,0x110101010002,[.raw 2 0x35dddff 25 0x135021e3305322330052c0127081a02190a12021146033c15]⟩,⟨2,0xec09cb3c98a9a05c6,0x1001010101112,[.raw 2 0x1f77757 25 0x1e3305322330052c0127081a02190a12021146033c15013502]⟩,⟨2,0xb55d5a6bd726756dc,0x1001210101110,[.raw 2 0x1f77757 14 0x13601320130012f012c0a013502]⟩,⟨2,0x3312983c3d3f54ff8,0x1000100111102,[.raw 2 0x1fdf55f 16 0x136013501330132013002030c013402]⟩,⟨2,0xbff01e31d9dbf1f6,0x1001011210001,[.raw 2 0x1f75dfd 14 0x137012e012d06013a0138012e06]⟩,⟨2,0x8ee344bf0928c769e,0x1101011210001,[.raw 2 0x1775dfd 12 0x1380137022e012d08013a02]⟩,⟨2,0x1779cd6443a805460,0x110100201110,[.raw 2 0x35dff57 14 0x13a0138012e060137012e012d06]⟩,⟨2,0x53c0beb8fef5060,0x10100201110,[.raw 2 0x3ddff57 12 0x13a0201380137022e012d08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9906.length) := [(0x29ea448144c5fd3fac,1,17),(0x3d7e8f9aaef64af3a4,1,33),(0x1a89900ec17b799c6,1,39),(0x241df9acd390ba12f0,3,32),(0x1673633ca5f0eaf960,13,58),(0x6e711ae60073e55fca,14,47),(0xf1d6e7dada0ba43f0,15,51),(0x3f0eafccb97ca284b0,16,51),(0x294af3a05c6a5185e8,17,25),(0x1ee8d127cb1ef85f4,17,39),(0x1ab058eab5dda4602c,17,47),(0x3f7291fff0f752cc00,17,50),(0xa3586416a44869b96,17,56),(0x9d46e6881f046fe10,22,25),(0x1d09549a60a85ee3ae,22,51),(0x5ec79a7ecd3318944,23,44),(0xa955193d1b2a626e30,24,36),(0x3f74ca603c829f7cb4,24,44),(0x8bc03bccc885163d0a,24,48),(0x4cba61414495634cfe,24,52),(0x24c2054cb5af990a82,24,53),(0x2df8766d9170f587f8,24,56),(0x18c572ef1f2958284c,24,57),(0xc0a46a799460650e8,24,58),(0x1807d32dc0d90d07d8,25,26),(0x17ca2b1d26b8f440b8,25,29),(0x2f550eefffd1059f50,25,32),(0x6e7957e029ac8aea44,25,44),(0x18af65fe3b51eb466,25,49),(0xb1e3433fdd05e73ec,25,54),(0x12608183d0c9e1c564,25,55),(0x1c95fedf97da7bac2a,25,58),(0x7624d5c28095cc0ef4,26,35),(0xd741047e79bfe9c288,26,51),(0x61a4845761131880c0,26,56),(0x1358bb2f87e3dd0754,26,58),(0xbd3458747828426d4,29,31),(0x3eeed02c50595c5e1c,29,47),(0x46d4b0ebaf28fca87a,29,52),(0xd9083d57a3685a464,30,32),(0x17960029202c6cf78c,30,35),(0x2f3b55100e27cfd000,31,44),(0x10d07975b37ba291b8,31,51),(0x6b83b0302f506f5438,32,36),(0x71c375dbb102d1e504,32,44),(0x44b4193ec08ae1dd36,32,50),(0x3989a9fc396125cf7a,32,58),(0x2fb0ae76749f072128,33,35),(0x44423aec30fd1ecc,33,39),(0x15abbecde4fe9e658e,33,44),(0x38e257e09688d6737a,33,47),(0x33045ef31d912b0a74,33,56),(0x8093663c627796191,38,58),(0x16b3f7e859e737b13,39,46),(0x59d464cb69383eaa3,39,47),(0xb30851c4e419d000,39,50),(0x332ca74783723746,39,51),(0x4397fbb4eb1924480,40,51),(0x22be4d15e7764712f,41,48),(0x651e09c3e4a95bfe71,44,45),(0x1aafb9a91d39e3ed5a,45,57),(0x52e7d5ac2336b3094b,47,48),(0x426a236593c407cd0c,47,50),(0xbf043ba3b7143e9ce3,47,58),(0x7152090c8c96defd63,48,52),(0x3c2dea71058539a9b3,48,53),(0x3cd5b596e65b96510e,48,56),(0xcab4067d212901eb52,50,50),(0x272265bcfc4fde2cc4,50,58),(0x1076483a6e691d73ff7,53,53),(0x3f4fe7ddd6748d3228,55,55),(0x541d0aec68973fda28,57,57)]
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
theorem conclusion : AffineWireTree.Solves t9906 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9906

namespace W113Vega13.C00.N9909
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9909
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9909.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xf4f76fe84642fe97a46,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x191fa2517881320592a6,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b0205370532052c0a220620021d02180f0f]⟩,⟨2,0x397ee682b91b2c9050c,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0xf1cc749403627bd05cc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013402]⟩,⟨2,0x253a3f65378845556bae,0x110010000112,[.raw 2 0x35f7fd7 8 0x137020131020604]⟩,⟨2,0x70414ae70383b57996c,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013202]⟩,⟨2,0x46e0dda14a2dbd2e80c,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x887f86b94702c3b3c54,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9909.length) := [(0x439604da2cab5e55a1b0,1,33),(0xa03200f1c8352a9ad3e,6,39),(0x18d4470d92c1b55e5524,13,29),(0x17fa381a22f16ea9969c,13,32),(0x1ace3aca840b49cf21fc,13,35),(0x2e22c0549e13b472dac8,13,49),(0x3dd15a97d2fe074ec72e,13,51),(0x1e2d84916223cd80512e,13,53),(0x236e2e5fb93fe5a6de4,15,29),(0x32e3047fa27a0259f4bc,15,44),(0x78db723a2d2abc6edd8,15,45),(0x2a97077c62aafc17e7c0,15,54),(0x162a04fdcaf2474f0474,16,51),(0x1c6fe5c3b211f842da,17,39),(0x22e5a1dbc29e2c83bcca,17,52),(0x1659f9ab404da059999c,18,29),(0x21b0d930857f0a6c1a70,18,53),(0xc1444c486ab50a4e68c,19,35),(0x19365a7d8ece53ec4334,19,50),(0x7fbdfe7272cd71253e,19,53),(0x9ccc0de321660f56a54,20,25),(0x12c65985e5618db16ca0,20,54),(0xf3c499f3360e7aabf4,22,54),(0xc77da669c48bd646394,22,55),(0x3e6dffa3652f9081cee0,23,44),(0x5c630f3ed2d7bac3984,24,24),(0x1705c161323fdba716c4,24,25),(0x3d4ba0228cc9ed6a178,24,29),(0xb90fa489ded6f7dc7e,24,40),(0x2a4ad6adfb320029ad02,24,54),(0x4efd7040641cdad44d1c,24,55),(0x16d9d10b74799007b408,25,25),(0x17726a8938facf1d32f8,25,29),(0x248ff72475ef8b1e38ac,25,32),(0x3b2c0eb0481dbe6de1fc,25,34),(0x4af0325c7ae2c9d341ea,25,44),(0x2ddf6c5d0f6499a03aaa,25,49),(0x25428c6f052b4f00de2,25,50),(0x463f5f6ddeb723327ba,26,44),(0x18d90af30c357ead79ec,26,55),(0x2a5fcca910587fd4cf46,28,54),(0x9e1f23b17a9d0f72d30,29,29),(0x66d4e2543ec0cfc8e74,29,30),(0x37dc5390d89638be2ab8,29,31),(0xe339e6be33fa1495b0,29,32),(0x327566edeff43725650,29,38),(0x2f2a384dd89439591a,29,40),(0x4398fa07243c3c57204,29,55),(0x28edefa0aabff0bfcf8c,30,51),(0x15b20e09cba63d5a0800,31,51),(0x5d87a37a2b3ea0c233c,31,53),(0x23e33b6e5fe5750802e4,32,32),(0x63dfb83ab3876067bbb0,32,36),(0x40869c32907f3a2bbf8,32,40),(0x7336f3992fc22b55254,32,44),(0x352ef8435e8f1b68eaf4,32,54),(0x2c074676534db4fedafe,32,55),(0x738c926506ed69027fec,33,35),(0x17a38c1dfff0f2b3c70,33,39),(0x278d195077a7d2fce396,33,44),(0x838c6bdd654f575e6ea,33,50),(0x2a970fe800c7d227174,33,53),(0x1e3c46e5691ddbb159c0,33,54),(0x1c60a49770984f38ac64,33,55),(0x14ef94b26c3f2564ca,35,41),(0xae2007eef02c6c80b3e6,36,49),(0x288275fc0c8d90c4c51,38,44),(0x365c243a9588d4e8eac,38,51),(0xc65d0cbcae92b91404,38,54),(0x24d1bb6ef7ce495a79b,39,48),(0x18acc21057a79823779,39,51),(0x5c6117c9fb2c68eae32,39,53),(0xf2d46e3a0853b823df,40,44),(0x1d0f0665b6d3625effe,40,49),(0x126a67904a40b29a9e6,40,51),(0x1162272ab3132434832,40,54),(0x1153a77704fb9188d0a,41,49),(0x8375c6ce848e2d3574,41,51),(0x739ea01b01675c295e6d,47,48),(0x2f28e36268d407296ab7,48,55),(0x135c1326952acdaaad17,49,54),(0xfdf119ce8a2e1943559,49,55),(0xad449149b27dbfe88f7f,50,50),(0x7a04b0871322980a4fe5,51,55)]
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
theorem conclusion : AffineWireTree.Solves t9909 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9909

namespace W113Vega13.C00.N9910
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9910
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9910.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x62a591c6445d3e1c08,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x2e54267542ba94461e,0x2010010000111,[.raw 2 0x3df7fd5 10 0x1330201370134013206]⟩,⟨2,0x43f24ebc5c05b9da1e,0x1020010000111,[.raw 2 0x1ff7fd5 21 0x133020a370f340532052c0a220620021d02180f11]⟩,⟨2,0x12c486cf2b910ce86c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013702]⟩,⟨2,0x29de0c0062b2e5f398,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1340133013206013702]⟩,⟨2,0x1d59d79af58522b8a2,0x2100100111100,[.raw 2 0x37df55f 6 0x13202012b02]⟩,⟨2,0x766bc27a6e40a06496,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013402]⟩,⟨2,0x3e1d1e716317481d1c,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013202]⟩,⟨2,0x342cc012ca4f1f3478,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xe3c24bcfd3bb78ef0,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9910.length) := [(0x1c85768307ee53440b8,1,33),(0x1bea85583caa427988,13,24),(0x654bde05d8ef19b934,13,29),(0x13a1ec7e0330f94630,13,32),(0x63c18ebf2cbb084746,13,44),(0x3f9a596efd74e15884,13,45),(0x2b650042f89be77824,13,48),(0x367056226d3530d524,15,35),(0xb024b39cab3dcacffc,15,45),(0x14ad7451fef51247fd4,15,51),(0x499a1bfe290fa4131c,15,54),(0x58f2e0b4dc68395a1e,16,51),(0x34efe726ee48d916c4,17,53),(0x32f8bb2a59d8836650,17,55),(0x25c0f021b9911084,18,55),(0x13dacbf31dc0df378,19,33),(0x4a04f62251e3ac854,19,35),(0x3693a8dfd09eb0c324,19,55),(0x1e3a48d90a936dbf1a,21,55),(0x9b24de5063a56d28cc,22,54),(0x79e456314aaa245b14,24,29),(0x1732c1ba1c0f87f0a0,24,34),(0xb97ae88cfa4e6a2168,24,35),(0x221444adbc932f1732,24,44),(0x1368e2a8417ac2a5e08,24,52),(0x177612459b12dd39ac4,24,54),(0x4b467f76a49ce2e71c,25,29),(0x18cc9f4350c28da268,25,32),(0x26c9e6a1bc23f74ff10,25,35),(0xbbd20b49035d08ce86,25,44),(0x316f74afed941e7930,25,49),(0x7f02760b4f93e79d6c,25,50),(0x1737a2701fcb768eeaa,25,51),(0x5d3739b3f2d699e080,25,55),(0x8f3239f3cb5513b3c4,26,54),(0x4ecee3b0b021b28738,28,54),(0x6f13dc0cd8fda5ced0,29,29),(0x807e342dc69d0ab3a0,29,31),(0x4a1255754a3d458a04,29,32),(0xf3af8036568b095b0,29,40),(0x106ab1aa70baee3435a,29,45),(0x18b11750dee9a4d2098,29,46),(0x93b61de4a7fcacbfc0,29,50),(0x15b9de624c68265a9c,29,52),(0xf20a42063613cd8244,29,54),(0x7466a54e22a4217060,32,32),(0x10dc9a42ae9d4d1950,32,40),(0x3cb6f7e09eff249c8,32,41),(0x75b23df2873f50c03e,32,43),(0x836397cb55eb666666,32,44),(0x15d682b94ec0e702520,32,51),(0x31ab5447bca2b01e36,32,52),(0xeb59b631ebaad969f8,32,54),(0x2ed27a18e966e341240,33,35),(0x1f9b8bd37177d8efc00,33,36),(0xd09ab07bd561fa2f2,33,39),(0x9ef396a75e408ce0fa,33,44),(0xa90ee9892f901dbfe2,33,52),(0x119bebfeae3eebcba,33,55),(0x12c904e7fea89363ee,35,41),(0x16ec44c0a529738e6bc,36,48),(0x1226f2608a633879de,38,52),(0x89981e71cbd9bf16a,38,54),(0x1e1767492e51c736e2,39,46),(0x1069b4c607bc0c0f86,39,48),(0xbe05ff2ca2952a16b,39,51),(0xd932728a759d0221c,39,53),(0x102be0eca2210479d8,40,45),(0x1bb5439cf630f24fc7,40,51),(0x1fffa811001ced52e8,40,54),(0xfeaa8b957e11dec42,41,54),(0x259e34bfc4159459751,44,45),(0x29ce78358a0e866d78a,44,46),(0x13e6d6b5c19d954d055,44,51),(0xfd54d8ce8e28a82fe0,45,45),(0x62bfb9eb9265279a1a,47,48),(0x3f021bbea31bdbe55,48,55),(0x5549f12796cb06d535c,50,50),(0x846574fc1f3129ffee,50,53),(0x1f00808238f2035ab13,51,51),(0x2741fd3d3b5d2062280,51,55),(0x2ff9b89868602376e6a,55,55)]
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
theorem conclusion : AffineWireTree.Solves t9910 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9910

namespace W113Vega13.C00.N9912
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9912
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9912.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,99327,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x40b04,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b0205370532052c0a220620021d02180f0f]⟩,⟨2,35391,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013202]⟩,⟨2,0x28deb,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013402]⟩,⟨2,0x2a71a,0x110010000112,[.raw 2 0x35f7fd7 8 0x137020131020604]⟩,⟨2,53076,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x270fb,0x2001010101110,[.raw 2 0x3f77757 8 0x135020136022404]⟩,⟨2,45994,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9912.length) := [(15211,0,0),(31517,0,1),(31122,0,2),(31881,0,3),(30614,0,4),(30482,0,5),(32258,0,6),(31663,0,7),(32031,0,8),(32012,0,9),(31881,0,10),(30724,0,11),(31228,0,12),(15460,1,1),(31735,1,2),(30514,1,3),(31351,1,4),(32085,1,5),(30209,1,6),(31072,1,7),(31570,1,8),(31573,1,9),(30396,1,10),(32035,1,11),(30559,1,12),(0xd9a10,1,51),(15843,2,2),(31471,2,3),(31134,2,4),(31613,2,5),(30398,2,6),(32453,2,7),(31060,2,8),(31057,2,9),(30529,2,10),(30614,2,11),(32030,2,12),(0x2325dd,2,36),(15470,3,3),(30704,3,4),(32548,3,5),(30834,3,6),(31459,3,7),(30891,3,8),(30905,3,9),(30901,3,10),(31020,3,11),(31384,3,12),(0x44b55,3,29),(0x793d1,3,32),(0x42c190,3,35),(0x853cf,3,44),(15380,4,4),(30706,4,5),(32216,4,6),(30439,4,7),(33003,4,8),(32970,4,9),(30911,4,10),(31868,4,11),(30526,4,12),(15011,5,5),(31707,5,6),(32163,5,7),(31086,5,8),(31102,5,9),(32168,5,10),(30563,5,11),(32190,5,12),(16085,6,6),(29948,6,7),(30896,6,8),(30886,6,9),(32374,6,10),(32025,6,11),(30125,6,12),(0x1f984b,6,29),(0xc846f,6,53),(15820,7,7),(30246,7,8),(30249,7,9),(30994,7,10),(31379,7,11),(32023,7,12),(15368,8,8),(30734,8,9),(31272,8,10),(32453,8,11),(31090,8,12),(15357,9,9),(31273,9,10),(32460,9,11),(31091,9,12),(15787,10,10),(30737,10,11),(31189,10,12),(0x6fa15,10,36),(15562,11,11),(31218,11,12),(0x18a8b9,11,51),(15336,12,12),(66706,13,29),(0x405e7,13,44),(3429,13,51),(0xca3cd,17,36),(0x36595,17,53),(0x22fa1,17,55),(0x2c026,18,50),(62011,18,53),(0x8865c,20,36),(36040,24,25),(0x327e8,24,34),(0xfa642,24,35),(0x17df06,24,36),(0xbf96e,24,44),(0x36e9b,24,48),(73699,24,52),(0x234b7,24,55),(0x263e8,25,32),(0xa81db,25,34),(8323,25,39),(0x1fd29,25,44),(0x69474,25,49),(0x456a3,25,50),(0xa99b5,25,51),(0x25016,25,54),(0x1162ca,29,36),(0x51cb8,29,45),(0x19f24,29,47),(0x9a311,29,52),(0x3a7f8,29,54),(1826,31,39),(0x341b0,31,44),(63976,31,55),(91581,32,32),(0x8918e,32,35),(0x25b323,32,36),(0xfd91b,32,55),(0x92ff8,33,35),(0xa4284,33,36),(2463,33,39),(0x4047c,33,52),(0x7751b,34,45),(0x3a9e79,36,44),(0x1a6505,36,49),(0xc4a35,36,50),(0x2c6d1e,36,55),(11097,39,51),(1114,39,55),(0x4707f,43,53),(0x2d622,44,45),(0xb577d,44,46),(0x37313,44,51),(0x700ac,44,54),(0x88743,44,55),(0x6078e,45,49),(0x143869,47,48),(7483,47,51),(0x1573cf,48,52),(0xbb937,49,55),(17845,50,50),(0x117b60,50,55),(0x5a105,51,52),(0x72c4b,51,53),(0x1a9449,51,55),(0xeadb7,53,54),(75221,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(903,![10,9,14,-11,-31,-2,17,-36,-3,-3,-12,15,40]),(1092,![13,-30,-17,12,-20,13,37,-2,-18,-18,40,-24,-1]),(96,![1,34,-3,26,39,-40,2,0,-29,-29,23,3,28]),(180,![40,-23,4,-20,30,36,-33,-26,-35,-35,-5,29,-13]),(25868,![1,0,-3,-2,3,-2,4,-4,2,2,1,2,-3]),(80,![5,0,-31,-18,33,-18,38,-40,22,22,10,24,-26]),(437,![19,12,-40,-21,28,26,19,17,1,1,-39,-38,34])]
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
theorem conclusion : AffineWireTree.Solves t9912 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9912

namespace W113Vega13.C00.N9914
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9914
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9914.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x2ba00,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x1d257,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013202]⟩,⟨2,0x3f8f9,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013402]⟩,⟨2,29166,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x23392,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0x27ba0,0x2001010101110,[.raw 2 0x3f77757 8 0x135020136022404]⟩,⟨2,41687,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013702]⟩,⟨2,63738,0x2110010000111,[.raw 2 0x35f7fd5 8 0x133020b04013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9914.length) := [(5065,0,0),(9915,0,1),(10203,0,2),(10213,0,3),(10451,0,4),(10280,0,5),(10311,0,6),(9535,0,7),(9917,0,8),(9834,0,9),(10199,0,10),(10113,0,11),(10728,0,12),(4822,1,1),(10010,1,2),(10776,1,3),(10304,1,4),(9869,1,5),(10994,1,6),(9790,1,7),(9161,1,8),(9282,1,9),(10966,1,10),(11058,1,11),(10915,1,12),(0x52cb5,1,52),(5150,2,2),(10154,2,3),(8755,2,4),(9957,2,5),(11445,2,6),(10115,2,7),(9959,2,8),(9972,2,9),(10691,2,10),(10547,2,11),(9424,2,12),(5011,3,3),(10189,3,4),(9749,3,5),(9217,3,6),(10963,3,7),(10869,3,8),(10852,3,9),(9233,3,10),(9991,3,11),(9648,3,12),(0x1e80c3,3,51),(5529,4,4),(10355,4,5),(8731,4,6),(12156,4,7),(10802,4,8),(10653,4,9),(10033,4,10),(9327,4,11),(8951,4,12),(0x173f0b,4,36),(5476,5,5),(10209,5,6),(9563,5,7),(9978,5,8),(9962,5,9),(10151,5,10),(9035,5,11),(10530,5,12),(5138,6,6),(8886,6,7),(11182,6,8),(11256,6,9),(8331,6,10),(9449,6,11),(10383,6,12),(6723,6,29),(5238,7,7),(9396,7,8),(9435,7,9),(11023,7,10),(11217,7,11),(10601,7,12),(0x60c61,7,44),(0x64a19,7,51),(4374,8,8),(8793,8,9),(11583,8,10),(10968,8,11),(11113,8,12),(4418,9,9),(11606,9,10),(11005,9,11),(11120,9,12),(4537,10,10),(9446,10,11),(8346,10,12),(5783,11,11),(8876,11,12),(0x416fe,11,51),(5328,12,12),(0x37cc8,17,36),(4210,19,32),(0xd107b,20,36),(20676,24,25),(0x28c5b,24,34),(0x116ccf,24,35),(0x13c879,24,36),(0x5d4fe,24,44),(17193,24,45),(51133,25,29),(61717,25,32),(0x41f88,25,44),(0x41b44,25,45),(0x3ed00,25,48),(0x1e044,29,35),(0x34747,29,36),(21513,29,40),(0x6a8c5,29,46),(90170,29,47),(0x37b3c,29,52),(0x6e704,29,56),(0x14bc92,32,35),(0x1d5d5a,32,36),(13518,32,39),(0x73a35,32,44),(0xf9de3,32,52),(93235,32,54),(0x912af,32,55),(0x70558,33,35),(0x13a669,33,36),(582,33,39),(21688,33,47),(0x2348b,33,52),(0x1f9a7,33,54),(0x14661c,34,56),(0x170934,35,44),(0x3dab50,35,50),(0x36f08a,35,51),(0x189b5f,35,55),(0x99e0b,35,56),(2498,36,38),(0x206608,36,50),(0x2578be,36,51),(0x149ec0,36,53),(0x1b5e6f,36,54),(0xdc509,36,55),(0x7234c,37,48),(17747,38,48),(15547,39,51),(15049,39,56),(42008,40,51),(32898,44,44),(0x112574,44,47),(0xb8d9d,44,51),(0x117841,44,56),(0x1f964,45,55),(0x134766,46,51),(0x12ca84,47,48),(0x27806,47,51),(0x9f513,50,50),(0x3753b,51,52),(0x3d2bd,52,53),(84723,52,56),(0xd2407,53,54),(0x621a8,54,56),(0xd8acd,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(6208,![1,0,2,-1,-4,1,3,-4,0,0,-2,-1,2]),(48,![5,3,18,-12,-35,7,33,-40,2,2,-19,-6,24]),(609,![5,8,-18,17,12,-13,-3,10,1,1,-28,3,40]),(229,![19,-32,-33,-4,14,3,-38,40,5,5,19,7,-21]),(1,![1,20,5,-18,16,3,-40,-9,7,7,-31,28,18]),(761,![5,-13,-14,-6,27,29,-6,-18,-9,-9,-2,-40,28]),(0x2f55a,![2,-1,-2,2,2,0,-4,1,0,0,1,1,-1]),(1303,![7,-7,-28,10,-29,-7,32,40,-2,-2,28,1,-36]),(629,![7,28,6,-20,-23,-2,-27,23,38,38,-40,-13,-30]),(34738,![3,0,-3,-4,3,0,2,-2,1,1,1,-3,-1])]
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
theorem conclusion : AffineWireTree.Solves t9914 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9914

namespace W113Vega13.C00.N9915
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t9915
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t9915.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa209bf2df135b5c2,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013202]⟩,⟨2,0x67603ab72d9de6e8,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020138020404]⟩,⟨2,0xf560d1e1fa19fcf2,0x110121000110,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x1f66f076ed2d8b128,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13202013402]⟩,⟨2,0x22dd6a4ffa297b28,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013202]⟩,⟨2,0x11899cca350c1da1e,0x1001010201110,[.raw 2 0x1f77f57 23 0x135020a380a3605340530052d1e240420021d04190f13]⟩,⟨2,0x127a360d0c00e5ef0,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013802]⟩,⟨2,0x9405c29e14b6338,0x1021011010011,[.raw 2 0x1f75df5 23 0x533052c0a2b02210420021d04190418040d1413013802]⟩,⟨2,0x56a5528e2f052ca4,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02012f02]⟩,⟨2,0xa96e83d9d2cf2300,0x2001010101110,[.raw 2 0x3f77757 8 0x135020136022404]⟩,⟨2,0x98ecbdde4aa38ebc,0x110100201100,[.raw 2 0x35dff5f 22 0x13802012a01290128012701261421141a461901af11]⟩,⟨2,0x57e597fb3f417dd2,0x2010010000111,[.raw 2 0x3df7fd5 8 0x133020137020b04]⟩,⟨2,0x690c91961352c70,0x1020010000111,[.raw 2 0x1ff7fd5 25 0x133020a380f3705350f340a2d0820061d02180210020d1915]⟩,⟨2,0x13fa901c1f0006bd4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t9915.length) := [(0x79111606ec2b0690,1,14),(0xb24ee5a6d6040f7e0,1,17),(0x6a6bde10f4555294,3,30),(0x2110b863aed1ce004,3,32),(0x2655828dc78a0fdc,13,33),(0x10782191932f59ac6,13,44),(0x86bf226eaee6869e,13,48),(0x106785c1fd9e68a5a,13,51),(0xbe61035740540280,13,53),(0x429367ad5c82a176,14,47),(0x124624c5cf6e0ce6a,14,50),(0xed49bb2f744d8168,15,51),(0x11277aa9c0143d226,15,56),(0x3ab3590acdf4623b8,16,51),(0x2ec41a4440dc6a04,17,36),(0x117e7bff809e91d8c,17,50),(0xd268b0c80664f388,18,29),(0x1b542fa283319c7f2,19,50),(0xac7651f73abc2e78,22,36),(0x1d16dcbbc0065ab8,24,24),(0x11cb78404afa697fc,24,29),(0x838966d64b3db6580,24,34),(0xc177b16ba954b0e74,24,36),(0xaabf0d02990b747c,24,44),(0x638cec3683725ff06,24,52),(0x5342b9145a303a938,24,56),(0x80ff89b4cf5aedb8,25,29),(0x1a489cbf69c9af6e4,25,33),(0x1ba16f1d684fae97e,25,44),(0x308c993fe38072c8c,25,48),(0x6215ef911fb05f8c,25,49),(0x23c9b2455930cb6ec,25,51),(0x7c4b3b8d73e99810,25,54),(0x78f59171243e7ede6,25,55),(0x5c66e7816ec92625a,26,51),(0x2e4801fcb14b3cc78,28,36),(0x1d184595f4be9bb6,29,40),(0xc92b688e03c4bf5a,29,46),(0x16fc8bed416ab1886,29,47),(0x5528a1b4e18223ac2,29,52),(0x11f013cd5810095ec,29,54),(0x9b3a9b68e9454d4a,31,44),(0x25704fa580438dd62,31,47),(0x1d120d008c35407e2,31,52),(0x8f985667f17cd4e8,32,32),(0x7772ebd36a385a400,32,36),(0x4927dcd3b640ac4,32,40),(0xfa68b4addd208cd2,32,44),(0x1374f15cca84213c0,32,45),(0x2da1ffcf0be29b24e,32,54),(0xae1c2a464137dd0,32,55),(0x33a4766b49234dd2a,32,56),(0x1516fd3184993154c,33,35),(0xae0c418ade3e8a144,33,36),(0x37f97d7e6ebfd4e,33,39),(0x295031608f1ce07e8,33,44),(0x852fe7a2202d6acc,33,46),(0x2a4fa47e5d97b3c36,33,52),(0xf4b8ad0113af02e8,33,54),(0x6a1d10d27f8e198c0,36,48),(0x69bb0b0bcf6fbbe84,36,54),(0x190a0751711c5902,39,51),(0x5646436d8a41c9b2,40,51),(0x44ea81af811a2e58,40,56),(0x6e99b95e96aef90,41,48),(0x198fe9b992eddeaf,41,51),(0x3c1575e633be988a1,44,47),(0xd581912a41a3282d8,45,45),(0x7097f97dc8d6e924,45,56),(0x32f7ffcdea7c26d18,46,56),(0xac2b67354184b149c,47,48),(0x1f60958583197d8de,47,52),(0x5b696b555744a39f,47,53),(0x2a095d8c71dd0746,48,50),(0x3a802f9503750f1e8,48,52),(0x53344f032454ac6ff,50,50),(0x4ff8bb7d4f36484b6,50,53),(0x308b480e45a9753c2,55,55)]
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
theorem conclusion : AffineWireTree.Solves t9915 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N9915

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve9915 : AffineWireTree.Solves t9915 goal := N9915.conclusion
theorem solve9914 : AffineWireTree.Solves t9914 goal := N9914.conclusion
theorem solve9913 : AffineWireTree.Solves t9913 goal := AffineWireTree.combine t9913 l9913 goal solve9914 solve9915
theorem solve9912 : AffineWireTree.Solves t9912 goal := N9912.conclusion
theorem solve9911 : AffineWireTree.Solves t9911 goal := AffineWireTree.combine t9911 l9911 goal solve9912 solve9913
theorem solve9910 : AffineWireTree.Solves t9910 goal := N9910.conclusion
theorem solve9909 : AffineWireTree.Solves t9909 goal := N9909.conclusion
theorem solve9908 : AffineWireTree.Solves t9908 goal := AffineWireTree.combine t9908 l9908 goal solve9909 solve9910
theorem solve9907 : AffineWireTree.Solves t9907 goal := AffineWireTree.combine t9907 l9907 goal solve9908 solve9911
theorem solve9906 : AffineWireTree.Solves t9906 goal := N9906.conclusion
theorem solve9905 : AffineWireTree.Solves t9905 goal := N9905.conclusion
theorem solve9904 : AffineWireTree.Solves t9904 goal := AffineWireTree.combine t9904 l9904 goal solve9905 solve9906
theorem solve9903 : AffineWireTree.Solves t9903 goal := N9903.conclusion
theorem solve9902 : AffineWireTree.Solves t9902 goal := AffineWireTree.combine t9902 l9902 goal solve9903 solve9904
theorem solve9901 : AffineWireTree.Solves t9901 goal := N9901.conclusion
theorem solve9900 : AffineWireTree.Solves t9900 goal := AffineWireTree.combine t9900 l9900 goal solve9901 solve9902
theorem solve9899 : AffineWireTree.Solves t9899 goal := N9899.conclusion
theorem solve9898 : AffineWireTree.Solves t9898 goal := AffineWireTree.combine t9898 l9898 goal solve9899 solve9900
theorem solve9897 : AffineWireTree.Solves t9897 goal := N9897.conclusion
theorem solve9896 : AffineWireTree.Solves t9896 goal := AffineWireTree.combine t9896 l9896 goal solve9897 solve9898
theorem solve9895 : AffineWireTree.Solves t9895 goal := AffineWireTree.combine t9895 l9895 goal solve9896 solve9907
theorem solve9894 : AffineWireTree.Solves t9894 goal := N9894.conclusion
theorem solve9893 : AffineWireTree.Solves t9893 goal := N9893.conclusion
theorem solve9892 : AffineWireTree.Solves t9892 goal := AffineWireTree.combine t9892 l9892 goal solve9893 solve9894
theorem solve9891 : AffineWireTree.Solves t9891 goal := N9891.conclusion
theorem solve9890 : AffineWireTree.Solves t9890 goal := N9890.conclusion
theorem solve9889 : AffineWireTree.Solves t9889 goal := N9889.conclusion
theorem solve9888 : AffineWireTree.Solves t9888 goal := AffineWireTree.combine t9888 l9888 goal solve9889 solve9890
theorem solve9887 : AffineWireTree.Solves t9887 goal := AffineWireTree.combine t9887 l9887 goal solve9888 solve9891
theorem solve9886 : AffineWireTree.Solves t9886 goal := AffineWireTree.combine t9886 l9886 goal solve9887 solve9892
theorem solve9885 : AffineWireTree.Solves t9885 goal := N9885.conclusion
theorem solve9884 : AffineWireTree.Solves t9884 goal := AffineWireTree.combine t9884 l9884 goal solve9885 solve9886
theorem solve9883 : AffineWireTree.Solves t9883 goal := AffineWireTree.combine t9883 l9883 goal solve9884 solve9895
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
    have v8833 : Valid t8833 x := by
      refine push_valid 38 t8832 ⟨l8832, false⟩ x v8832 ?_
      change 0 ≤ evalLinear l8832 x
      rw [e8832]
      exact hpos 5771 (by decide)
    have e8833 : evalLinear l8833 x = signedMass w 4793 := eval_mask w 4793 l8833 (by decide +kernel)
    have v8834 : Valid t8834 x := by
      refine push_valid 38 t8833 ⟨l8833, false⟩ x v8833 ?_
      change 0 ≤ evalLinear l8833 x
      rw [e8833]
      exact hpos 4793 (by decide)
    have e8834 : evalLinear l8834 x = signedMass w 3271 := eval_mask w 3271 l8834 (by decide +kernel)
    have v8835 : Valid t8835 x := by
      refine push_valid 38 t8834 ⟨l8834, false⟩ x v8834 ?_
      change 0 ≤ evalLinear l8834 x
      rw [e8834]
      exact hpos 3271 (by decide)
    have e8835 : evalLinear l8835 x = signedMass w 4665 := eval_mask w 4665 l8835 (by decide +kernel)
    have v9031 : Valid t9031 x := by
      refine push_valid 38 t8835 ⟨negLinear l8835, true⟩ x v8835 ?_
      change 0 < evalLinear (negLinear l8835) x
      rw [evalLinear_neg, e8835]
      exact neg_pos.mpr (hneg 4665 (by decide))
    have e9031 : evalLinear l9031 x = signedMass w 7512 := eval_mask w 7512 l9031 (by decide +kernel)
    have v9703 : Valid t9703 x := by
      refine push_valid 38 t9031 ⟨negLinear l9031, true⟩ x v9031 ?_
      change 0 < evalLinear (negLinear l9031) x
      rw [evalLinear_neg, e9031]
      exact neg_pos.mpr (hneg 7512 (by decide))
    have e9703 : evalLinear l9703 x = signedMass w 3270 := eval_mask w 3270 l9703 (by decide +kernel)
    have v9881 : Valid t9881 x := by
      refine push_valid 38 t9703 ⟨negLinear l9703, true⟩ x v9703 ?_
      change 0 < evalLinear (negLinear l9703) x
      rw [evalLinear_neg, e9703]
      exact neg_pos.mpr (hneg 3270 (by decide))
    have e9881 : evalLinear l9881 x = signedMass w 6460 := eval_mask w 6460 l9881 (by decide +kernel)
    have v9882 : Valid t9882 x := by
      refine push_valid 38 t9881 ⟨l9881, false⟩ x v9881 ?_
      change 0 ≤ evalLinear l9881 x
      rw [e9881]
      exact hpos 6460 (by decide)
    have e9882 : evalLinear l9882 x = signedMass w 5255 := eval_mask w 5255 l9882 (by decide +kernel)
    have v9883 : Valid t9883 x := by
      refine push_valid 38 t9882 ⟨l9882, false⟩ x v9882 ?_
      change 0 ≤ evalLinear l9882 x
      rw [e9882]
      exact hpos 5255 (by decide)
    exact solve9883 x (fun j => hw.nonneg _) (weights_mass w hw) v9883
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
