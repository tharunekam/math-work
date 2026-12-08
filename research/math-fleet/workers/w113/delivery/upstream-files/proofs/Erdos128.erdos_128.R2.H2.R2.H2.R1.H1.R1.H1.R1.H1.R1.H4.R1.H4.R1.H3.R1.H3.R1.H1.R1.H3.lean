import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
def t14847 := AffineClosure.negative t12105 l12105
def l14847 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t14848 := AffineClosure.positive t14847 l14847
def l14848 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t14849 := AffineClosure.positive t14848 l14848
def l14849 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t14850 := AffineClosure.positive t14849 l14849
def l14850 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t15046 := AffineClosure.negative t14850 l14850
def l15046 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15047 := AffineClosure.positive t15046 l15046
def l15047 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15048 := AffineClosure.positive t15047 l15047
def l15048 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,1,-1,1,-1,-1]
def t15049 := AffineClosure.positive t15048 l15048
def l15049 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t15050 := AffineClosure.positive t15049 l15049
def t15051 := AffineClosure.negative t15049 l15049
def l15051 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15052 := AffineClosure.positive t15051 l15051
def t15053 := AffineClosure.negative t15051 l15051
def t15054 := AffineClosure.negative t15048 l15048
def t15055 := AffineClosure.negative t15047 l15047
def t15056 := AffineClosure.negative t15046 l15046
def l15056 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t15057 := AffineClosure.positive t15056 l15056
def l15057 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t15058 := AffineClosure.positive t15057 l15057
def l15058 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t15059 := AffineClosure.positive t15058 l15058
def l15059 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15060 := AffineClosure.positive t15059 l15059
def l15060 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15061 := AffineClosure.positive t15060 l15060
def l15061 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15062 := AffineClosure.positive t15061 l15061
def t15063 := AffineClosure.negative t15061 l15061
def t15064 := AffineClosure.negative t15060 l15060
def t15065 := AffineClosure.negative t15059 l15059
def l15065 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t15066 := AffineClosure.positive t15065 l15065
def t15067 := AffineClosure.negative t15065 l15065
def l15067 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t15068 := AffineClosure.positive t15067 l15067
def t15069 := AffineClosure.negative t15067 l15067
def t15070 := AffineClosure.negative t15058 l15058
def l15070 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15071 := AffineClosure.positive t15070 l15070
def t15072 := AffineClosure.negative t15070 l15070
def l15072 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15073 := AffineClosure.positive t15072 l15072
def l15073 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15074 := AffineClosure.positive t15073 l15073
def t15075 := AffineClosure.negative t15073 l15073
def t15076 := AffineClosure.negative t15072 l15072
def t15077 := AffineClosure.negative t15057 l15057
def l15077 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t15078 := AffineClosure.positive t15077 l15077
def l15078 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t15079 := AffineClosure.positive t15078 l15078
def t15080 := AffineClosure.negative t15078 l15078
def t15081 := AffineClosure.negative t15077 l15077
def l15081 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t15082 := AffineClosure.positive t15081 l15081
def t15083 := AffineClosure.negative t15081 l15081
def t15084 := AffineClosure.negative t15056 l15056
def l15084 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,1,1]
def t15085 := AffineClosure.positive t15084 l15084
def l15085 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t15086 := AffineClosure.positive t15085 l15085
def l15086 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15087 := AffineClosure.positive t15086 l15086
def l15087 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t15088 := AffineClosure.positive t15087 l15087
def t15089 := AffineClosure.negative t15087 l15087
def t15090 := AffineClosure.negative t15086 l15086
def t15091 := AffineClosure.negative t15085 l15085
def t15092 := AffineClosure.negative t15084 l15084
def l15092 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15093 := AffineClosure.positive t15092 l15092
def l15093 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t15094 := AffineClosure.positive t15093 l15093
def t15095 := AffineClosure.negative t15093 l15093
def t15096 := AffineClosure.negative t15092 l15092
end W113Vega13.C00

namespace W113Vega13.C00.N15050
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15050
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15050.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x163256fc,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13402012c0209020306]⟩,⟨2,0xfa0ca93,0x110101021001,[.raw 2 0x35ddf7d 12 0x1320201370133012f020908]⟩,⟨2,0x16b10d7,0x110121000110,[.raw 2 0x35ddfd7 30 0x193401af2f192c012a012903270196241e1f281d281801fa150133020304]⟩,⟨2,0x943dfd1,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013302]⟩,⟨2,0x1459a4f,0x1001020110001,[.raw 2 0x1f7f5fd 31 0x133020a37143614352d2f0f2e01270c1f061e0a1d021a0e1804120411551b]⟩,⟨2,0x9d31d7a,0x1001020111001,[.raw 2 0x1f7f57d 30 0x133020304193401af2f192c012a012903270196241e1f281d281801fa15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15050.length) := [(62945,0,0),(0x1e598,0,1),(0x1e5e9,0,2),(0x1e9c7,0,3),(0x1f024,0,4),(0x1e84f,0,5),(0x1e942,0,6),(0x1ea59,0,7),(0x1e70a,0,8),(0x1ea1d,0,9),(0x1e981,0,10),(0x1eb42,0,11),(0x1e5bc,0,12),(62368,1,1),(0x1e8a2,1,2),(0x1ecec,1,3),(0x1ec33,1,4),(0x1e9ba,1,5),(0x1e91a,1,6),(0x1eb2e,1,7),(0x1e8d1,1,8),(0x1eb1a,1,9),(0x1ea45,1,10),(0x1ec28,1,11),(0x1e767,1,12),(62802,2,2),(0x1eca0,2,3),(0x1e988,2,4),(0x1e9aa,2,5),(0x1e92e,2,6),(0x1ea5f,2,7),(0x1eafe,2,8),(0x1ea5c,2,9),(0x1ea1c,2,10),(0x1ea59,2,11),(0x1e8db,2,12),(62484,3,3),(0x1e55f,3,4),(0x1e9ac,3,5),(0x1ea36,3,6),(0x1e869,3,7),(0x1ebfb,3,8),(0x1e839,3,9),(0x1e902,3,10),(0x4c26167d,3,11),(0x1ecb7,3,12),(0x9330490,3,24),(0x1bdbe21b,3,29),(0x2bb88ee0f,3,34),(0xb162024,3,39),(62687,4,4),(0x1e919,4,5),(0x1e95e,4,6),(0x1e62e,4,7),(0x1e8d2,4,8),(0x1e7d1,4,9),(0x1e878,4,10),(0x1e75e,4,11),(0x1ebc6,4,12),(62686,5,5),(0x1e9f8,5,6),(0x1ea78,5,7),(0x1e9ba,5,8),(0x1e9f8,5,9),(0x1e9c2,5,10),(0x1ea0e,5,11),(0x1e9d8,5,12),(62645,6,6),(0x1e9f1,6,7),(0x1e96b,6,8),(0x1e9e0,6,9),(0x1ea15,6,10),(0x1e9d7,6,11),(0x1e92a,6,12),(62642,7,7),(0x1ea1c,7,8),(0x1e93e,7,9),(0x1e9ea,7,10),(0x1e86f,7,11),(0x1eb40,7,12),(62891,8,8),(0x1ea00,8,9),(0x1e9ee,8,10),(0x1e9a2,8,11),(0x1e8c0,8,12),(62564,9,9),(0x1e9ad,9,10),(0x1e92d,9,11),(0x1eaee,9,12),(0xb54878a,9,29),(0x27cf1d6c1,9,36),(0x10adf52,9,39),(0x61a3e011,9,46),(0x19f8babf5,9,47),(0x7a425ca2,9,51),(62581,10,10),(0x1e8db,10,11),(0x1eacb,10,12),(62504,11,11),(0x1ec3c,11,12),(62332,12,12),(0x1376cb1,17,29),(0x1dccad53,17,34),(0xae2b04,17,39),(0xabb37ac,17,53),(0x39eea55,18,24),(0x7bc0cfd,18,29),(0x1408c10a,18,34),(0x271d78fc,18,46),(0x4c7ad24d,18,47),(0x22661c7c,18,51),(0x20375df1,18,52),(0x2310bae3,18,55),(0xc2c7c87,19,47),(0x20bf1c43,19,51),(0x3d58adb,19,52),(0x12ee5013,22,29),(0x38200a4,24,28),(0x15aa7fc,24,29),(0x1d6e1f86,24,34),(0x13b7f2d0,24,35),(0x12ea9fe,24,39),(0x2a91a31,24,50),(9344,24,53),(0x3e77f2c2,25,34),(0xfdd66a,25,36),(0x1d4700f1,25,47),(0x144e82b2,25,51),(0x1693eab9,27,34),(0x1046efbe,27,47),(0x588d480,27,51),(0xc917e53,28,29),(0x7ed62e,29,39),(0x204c1853,29,44),(0x2e2a9df6,29,48),(0xad4071,29,54),(0x2fbbe1,32,39),(0xc4a19b3,32,53),(0x25b55d6,34,39),(0x7787143f,34,44),(0x8c6bd581,34,47),(0x61a7fbad,34,53),(0x368a3ee7,34,54),(0x58fe1d2a,35,36),(0x1ad516a9,35,47),(0x1482b63b,35,53),(0x2578572,36,43),(0x1b84485c,36,54),(0xff612,39,39),(0x5b58894,39,44),(0x56ca671,39,48),(0x18fc879,39,53),(0x5fdb9a,39,55),(0x3351674,42,47),(0x3fb246,42,51),(0x7b90d9f3,44,46),(0xb271bdb,44,47),(0x3ac70e97,44,52),(0x41dfd5b,44,55),(0x61bbbcb3,46,53),(0x6805705e,46,54),(0x70a811ec,47,54),(0x50a3c5ba,48,51),(0x118bc9bd,49,51),(0xbd1b4161,52,53),(0x34355bbc,52,54),(0x3b3f74,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x329bbcb,![1,4,2,0,0,-1,0,0,0,1,-4,2,3]),(0x1f0f79,![40,4,-34,-35,2,7,5,3,-35,2,4,3,5]),(0x28622,![26,-40,-17,-8,-37,2,5,25,35,-20,28,-26,-23]),(0x2d864,![38,40,15,-34,-39,8,3,-25,0,-10,-8,-25,35]),(0x63dd2,![30,11,16,30,-18,-27,-40,10,-12,31,22,8,-7]),(0x125118,![31,14,2,-40,-35,-6,9,3,28,-28,-1,-26,32]),(0x202373,![16,-22,-21,8,-23,16,-15,-1,4,-11,40,1,-24]),(0x6258ce,![11,-8,-29,3,-2,6,2,-1,5,40,-4,-5,23])]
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
theorem conclusion : AffineWireTree.Solves t15050 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15050

namespace W113Vega13.C00.N15052
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15052
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15052.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x4b1feabb663343777e323a,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0xe3c2e12ee7d4916e572b0,0x110101001012,[.raw 2 0x35ddf77 25 0x138020304053705340a330a310a2c0220041a021802121413]⟩,⟨2,0x24b2f087a42c627c84fe3c,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013302]⟩,⟨2,0x341f92aeee0e2ced81401a,0x1010010000112,[.raw 2 0x1df7fd7 23 0x134020a380537052c0a23021d021a0418021214030a13]⟩,⟨2,0xdca23dc54aeeb4704f96c,0x1010010001112,[.raw 2 0x1df7f57 23 0x1340203040a380537052c0a23021d021a041802120a11]⟩,⟨2,0x30e12ef803e16153ed9518,0x110021000011,[.raw 2 0x35fdff5 28 0x1380133012f020308012a01290128012701261421141a461801af11]⟩,⟨2,0x28482af0193f6f849a9e08,0x111021000011,[.raw 2 0x357dff5 25 0x13702010405350534052e052c14240a23021908180a031413]⟩,⟨2,0x18de1c11e6cd0f5c56f042,0x1020010000111,[.raw 2 0x1ff7fd5 27 0x1340214380f37192e01276e230620041e1a1d081c1c183c034b17]⟩,⟨2,0xd4ff3c6e5f81bf477295fe,0x120101000011,[.raw 2 0x37ddff5 25 0x1380205370534052f0a2e14230220041d021a081804160f15]⟩,⟨2,0x29540ecd1a37caf600f69c,0x1010020000111,[.raw 2 0x1dfffd5 21 0x134020a3805330a2f0a23021d0618021214030511]⟩,⟨2,0x268ff4e9bc2da7c33eff0,0x110101200110,[.raw 2 0x35ddfd7 25 0x1e3805340a2f192c28230221021d0c14041128130133020304]⟩,⟨2,0x2d4a90e9f2343a38824408,0x1000120111100,[.raw 2 0x1fdf55f 25 0x5350534052e052c14240a23021908180a0314130137020104]⟩,⟨2,0x3725371099149425e5816,0x1001020110001,[.raw 2 0x1f7f5fd 30 0x1330205381e361e35372f192e0127121f0a1e0a1d16180c113201018219]⟩,⟨2,0x36e2ef4afa7e01642d3660,0x1001010110002,[.raw 2 0x1f775ff 6 0x13302013002]⟩,⟨2,0x109f6d0b1286a9f9333290,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013102]⟩,⟨2,0xb51f3aac3c8f28334ffdc,0x100101210100,[.raw 2 0x37ddddf 10 0x12c02012b0222020306]⟩,⟨2,0xe7dce3cc44a4e91a20faa,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x31cb01e5dc6ec31925fb78,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x17ef72d94f582406377740,0x120101110000,[.raw 2 0x37dd5ff 23 0xf380533052f052e14230220021d06180a110131020304]⟩,⟨2,0x62fb8e49c5333e273a4dc,0x101121111000,[.raw 2 0x375d57f 21 0xa3805330a2f0a23021d0618021214030511013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15052.length) := [(0x2668badfa86c23f2ae0e44,3,40),(0xf5f785e761d06d8b76c92,3,41),(0x1b34e69bd9f261066eae28,13,13),(0x12230089049035f2c5cd00,13,14),(0x46e08c8dc1cbca8cbbaa28,13,17),(0x15e8e6542ab47309003810,13,26),(0x9514f15e97aca6a456110,14,14),(0x58399f339e1f7d2b45b88c,14,26),(0x760bb777cb7cadbc10f96,14,39),(0x3d059f46cc6aa6beb891dc,14,53),(0x1bf3b161feb4c67495c3a4,15,24),(0x6b31bc51ae6dc2436f67c,16,17),(0x1c924b9e99be4f90b18b38,17,19),(0x4245e3d87e77529af37448,18,47),(0xd02de283cc055ffdbaa9d0,19,46),(0xb8d44bbcc16b2baf7353dc,20,24),(0x5d944a6acb8f8fbba1a41c,20,32),(0x101aa1c06030f9128f5b8c,20,54),(0x176a24a968cc29a91fa98,21,25),(0x65755834c4258a17526dc,21,29),(0x25a8ac82596b3d8319608,21,39),(0x2a98ac1c1f33fcaae2b9ec,22,25),(0xe21dcc6546754f78bc83dc,22,53),(0x2e164cef834f8127a25778,23,34),(0xf3a4873171157489c0c8,23,46),(0x52748c1400b503e4859f58,23,51),(0xdc00cc524e31729afa770,23,55),(0x1821352c963b5ecaf580bc,24,32),(0x2bba32023c2cf9af547c38,24,38),(0x330487154e1a2c0fb84f4,24,40),(0x2c1062f2a99de56f0a418,24,41),(0x2bdeac538875c7c382a620,25,29),(0x725b9ed12abc356bfb80,25,39),(0x305354a8dd7c11926bda20c,26,35),(0xb4d5d3ed6c4f3cfef2702,26,39),(0x1021a2237cb2ee25119d7b0,26,46),(0x31bc3823cd9a1eb8ade084,28,29),(0x24ef33197b4cefe36564e4,28,47),(0x4292ae7f58bade087e700,29,30),(0x2d930d3bd80e70d825f984,29,32),(0x2365a2517fdb29f0bc2d74,29,33),(0xeeb533fcf45c990eb96a,29,40),(0x7968d79b48aa68901402e,29,41),(0x54cb1280a8c2523e9cc3b4,29,54),(0x621e418cd10005840ddc8,30,32),(0xa23dc91f6c9fcfc0d12a94,30,35),(0x14d65e82d145bbf7194b4b0,31,46),(0x5b74a7e8214d850094463a,31,55),(0x2158de294a181239492bd4,32,32),(0x2a2c9b88b04bbc897daa5c0,33,35),(0x53649a2fc68fdd3f7c658,33,39),(0xc57a85cf8a986adcecf306,33,46),(0x79f546647f63f2bf967c92,33,47),(0xda14fbbf33567effe707f4,33,53),(0x4cc8effca382ace7895b4,34,38),(0x31956f3dad89e80ba95742,35,38),(0x1881c9befe0b1179fada96,35,40),(0x8732f46e07d5a62cc9c422,35,41),(0x1b193984c1796385f161f0,38,46),(0x57f204607b2e993baf54c9,38,56),(0xf51b7a231cee9d8091ccb,39,47),(0xc1ff08195046dad78bee4,39,48),(0x21a50f0a118732b76d4e5,39,52),(0x189b54627d087d9bf05ca4,39,55),(0x5f792952873395beeeb7,40,54),(0xb315c36e185d1c06b2cdb,40,55),(0x389998cd51481347647d6,41,46),(0x611477cdaac984da287fb,41,55),(0x18b3a710543246d0a9851e,42,47),(0x40ab4b4a25827d1aeaa09,42,52),(0x307669d93733a12b7a8f20,53,53),(0x170e6187a5a75e2fbed915,54,55)]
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
theorem conclusion : AffineWireTree.Solves t15052 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15052

namespace W113Vega13.C00.N15053
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15053
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15053.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x66a61020cadea8c2385b88a,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013302]⟩,⟨2,0xd09f9ac92204d05ed0024e0,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13402012c0209020306]⟩,⟨2,0x5a29e59e9cf54194fda8d54,0x1020010000111,[.raw 2 0x1ff7fd5 27 0x134020f370a360f2e0127462314220a20161d1018041228033717]⟩,⟨2,0xc1d526e854b04933c9cc51e,0x110101020011,[.raw 2 0x35ddff5 23 0xa3505340a2e052c2824142302210e1d04192813013802]⟩,⟨2,0xc6aad13d33f2e021126f6c,0x110121000011,[.raw 2 0x35ddff5 10 0x1370224020106013802]⟩,⟨2,0x47096952c169f713803635e,0x111021000011,[.raw 2 0x357dff5 10 0x1370201040138022404]⟩,⟨2,0x10260f293879e1da57423e,0x110121000110,[.raw 2 0x35ddfd7 30 0x193401af2f192c012a012903270196241e1f281d281801fa150133020304]⟩,⟨2,0x2540ca51c5d5cfbde992330,0x110121001110,[.raw 2 0x35ddf57 29 0x19361935282f142e052c01270e1f061e081d1018081128016419013302]⟩,⟨2,0x10529efa264a9181dcfe608,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x1330219361935282f142e052c01270e1f061e081d1018081128016419]⟩,⟨2,0x3ba74c05370ce2fd3ad985e,0x1001020111001,[.raw 2 0x1f7f57d 30 0x133020304193401af2f192c012a012903270196241e1f281d281801fa15]⟩,⟨2,0x219cd09a6327b14df1e6d1c,0x1001010121100,[.raw 2 0x1f7775f 23 0x138020a3505340a2e052c2824142302210e1d04192813]⟩,⟨2,0x20b4e540b7bb9355206292c,0x110121000001,[.raw 2 0x35ddffd 10 0x1370224040138020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15053.length) := [(0xed6e21dd90f97b99513ad30,1,18),(0x149ccb3c033fb6247e383340,1,19),(0x15a635385bd53bb5812f6d0,1,42),(0x17b7a87cc1d461a131b162,9,39),(0x11fa90c85d1221bbc858474,13,34),(0x779d714bd145964085c2b74,14,53),(0x10d765b77a49d009f3ceb65c,16,35),(0x1b54ac35b955022c95d1b4a,16,48),(0x2cb17224ba74559e73afa2c,17,24),(0xac56efa77a28623bbf642a4,18,46),(0x109215e7f954d578a4a5a06,18,53),(0x3bc8a690a702ec8f5290250,19,19),(0x32450423eb72915213d6e18,19,25),(0xf5fdad168eddfdb0bcffafc,19,35),(0x19b063100f5c7d5f31d46938,19,43),(0xc0ccfa60070fab2dbb10ce6,19,46),(0x1a8196d2f53d2a8f2bcb8744,19,52),(0x1247acf4e14f04a402b46686,19,53),(0xeada48c8299e49851c169c0,20,54),(0x1e080beb9c4201826d8444e,20,55),(0x19dc87b163cf63d24fb7f42,21,47),(0x264c4de8ccdefc5207cba52,21,53),(0x18a709daa62874e64484294,22,34),(0x1165b9f262fecc193981bad4,22,36),(0x18c6cc3808fb31e2e693df9a,22,53),(0x2bb1494f99e1311e53e24ee,22,54),(0x3adde05912d11b7156700d0,24,24),(0x1359f707d7319fc4f0b60e8,24,39),(0xeded21754619d344b3a8500,24,44),(0x72059e33abf84e8679d3f86,24,55),(0x703fead636a03e737481e98,25,29),(0x2f0524392b57fcaf66fab3c0,25,35),(0x2aa529beeb830a42c535820,25,52),(0x5dc4d483a289a6af0b636e8,25,55),(0x9976b5bfde8a19faab4eed6,26,46),(0xd0c11577115c7adc1b89e00,26,47),(0x6177ce95a088ca5f470dc,27,39),(0x14f3e91182a81cfd2dc6280,28,29),(0x93034c2d8e79d28a186288,28,34),(0x84bb96a6a5aa18becb96c1a,28,47),(0x24f89aa00069986ac4da6a4,28,54),(0x7a9c44fdb8967fef7e34f58,29,29),(0x36f264beb0f6857a7004268,29,30),(0x1031a021dae22d02422e1814,29,32),(0x15c29e8aed19a4205452d37c,29,35),(0x116a03303760a188ef8e4fe,29,39),(0x1f297288a5158a6fb86b42,29,42),(0x32bf34c265aa495a9d2c04e,29,44),(0xff26dfb733379105dce53d0,29,48),(0x51c8ade59a89f841c17396a,29,54),(0x17e7188d45e91de278be7084,30,35),(0xd74bef4960f8399bb83fe6,30,47),(0x27c8d20c418413e4d0ee1d1e,31,46),(0x26f4e728b64eacc6fca4b208,32,34),(0x4ace9abee93abbd58e19bac,32,44),(0x1263223d93ba605d9d343ef0,32,54),(0x32cf6b919cd0ac523c1ee5cc,33,34),(0x8a422a923a26646db48b9a0,33,47),(0x292abd133b7ec4f9fdbc4e,34,38),(0x197a58259d84cd706f5ec1e,34,39),(0x1e26f3820d5e389c5864570,34,40),(0x2c9089333c4f3a57aee426a,35,53),(0x1c14c9710d1d45e27f5897,39,39),(0x50a5f411bce714e15f6c304,39,44),(0x2c4aa9a42f361833f82a4cc,39,48),(0x6d0e7656ecf4e3de021a9c,39,54),(0x1113157f65a8018caff52d6,39,55),(0x23ca1b7e33c67906246fe21,41,55),(0xc5ee8fe21c49a7e8f31273,42,47),(0x7d84c4dd606ae3303e6f47,42,52),(0x22db7feb304d0ea8cf5e7,42,53),(0x217f26a2ee3f23053eb96e70,44,46),(0x1e2a7d613f018b708d7b652e,45,53),(0x195d5416d1387c2dddd54383,46,48),(0x8d365c606eff813937a307b,46,54),(0x38fb034e74318bfe2a7ef83f,47,48),(0xe5c6965f77b25eff2fdcf14,52,52),(0x2b446b40fc3916e5a01b052e,52,54),(0x5fbec2c6002d76cd137d1cd,54,54),(0x25ead1af991040d6a2e7ee9d,54,55)]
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
theorem conclusion : AffineWireTree.Solves t15053 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15053

namespace W113Vega13.C00.N15054
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15054
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15054.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1d207,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013302]⟩,⟨2,91706,0x1001020111001,[.raw 2 0x1f7f57d 30 0x133020304193401af2f192c012a012903270196241e1f281d281801fa15]⟩,⟨2,0x3cb23,0x110101021001,[.raw 2 0x35ddf7d 21 0x1320205360534052f0a23021d0219061814010f11]⟩,⟨2,0x407af,0x1001020110001,[.raw 2 0x1f7f5fd 25 0x13302322f142e01270a241a1f081e0a1d12183c0328017315]⟩,⟨2,0x324b1,0x1010010000211,[.raw 2 0x1df7ff5 10 0x13402012c0209020306]⟩,⟨2,70268,0x110121001110,[.raw 2 0x35ddf57 25 0x322f142e01270a241a1f081e0a1d12183c0328017315013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15054.length) := [(6835,0,0),(12372,0,1),(12072,0,2),(11870,0,3),(12414,0,4),(11478,0,5),(12413,0,6),(12556,0,7),(12221,0,8),(12137,0,9),(12139,0,10),(11772,0,11),(13020,0,12),(0x44c7e,0,47),(7304,1,1),(13116,1,2),(11997,1,3),(12212,1,4),(12158,1,5),(13076,1,6),(12284,1,7),(12271,1,8),(12119,1,9),(10140,1,10),(12614,1,11),(13513,1,12),(0x488b7,1,18),(6147,2,2),(12281,2,3),(12218,2,4),(12666,2,5),(12795,2,6),(12237,2,7),(11970,2,8),(12240,2,9),(11965,2,10),(12410,2,11),(12479,2,12),(6289,3,3),(12498,3,4),(12653,3,5),(12133,3,6),(12282,3,7),(12340,3,8),(12284,3,9),(12607,3,10),(12740,3,11),(11822,3,12),(0x894525,3,34),(0x30de6,3,39),(0x1f7153,3,51),(0xf6e01,3,53),(0x184f1c,3,54),(6782,4,4),(13017,4,5),(11964,4,6),(11924,4,7),(11939,4,8),(12271,4,9),(11457,4,10),(12346,4,11),(11784,4,12),(6616,5,5),(11921,5,6),(11810,5,7),(12436,5,8),(12562,5,9),(12014,5,10),(12769,5,11),(11440,5,12),(6284,6,6),(12468,6,7),(12587,6,8),(12315,6,9),(11779,6,10),(12370,6,11),(12958,6,12),(6239,7,7),(12580,7,8),(12370,7,9),(12773,7,10),(12342,7,11),(12558,7,12),(6023,8,8),(12182,8,9),(12880,8,10),(12351,8,11),(12384,8,12),(6134,9,9),(12698,9,10),(12379,9,11),(12088,9,12),(0xd719b,9,29),(0x52ef67,9,36),(0xecf63,9,46),(0x86cf1,9,53),(0x1d284a,9,54),(7500,10,10),(11903,10,11),(11733,10,12),(6327,11,11),(12386,11,12),(6659,12,12),(17557,17,34),(0x33534,18,24),(0x3a9b1,18,29),(0x251fb,18,34),(0xabf3f,18,46),(0xb93c8,18,47),(0x4bed3,18,51),(0xa1ed6,18,52),(34078,18,53),(0x320d8,18,54),(0x23df1,21,29),(0x211b3,23,29),(15107,23,39),(49526,23,46),(0x68e68,24,34),(0x29464,24,54),(14584,25,39),(53152,25,46),(1231,25,47),(0x10772e,25,51),(99002,25,52),(0x85493,25,54),(10697,26,53),(0x3678f,26,54),(0x18973,27,29),(26298,27,39),(74977,27,46),(42705,27,47),(0x22270,27,52),(81623,27,54),(26785,28,29),(0x115fb6,29,35),(32169,29,43),(0x1e62e,29,44),(0x55358,29,48),(10401,31,39),(0x3bba6,31,52),(28809,34,39),(0x25bb7,34,44),(0xc7c7d,34,46),(0x2042f0,34,47),(0x1124cf,34,50),(0x20dd5f,34,54),(0x1a46db,35,36),(42145,35,39),(89721,35,46),(0x2107b,36,44),(0xdf30a,36,48),(1222,39,39),(97318,39,44),(26000,39,48),(14565,42,47),(29349,42,52),(0x48a5f,43,47),(0x555be,43,51),(0x90c34,43,53),(0x27e7e,44,46),(0x5adc9,44,54),(0x11faef,46,48),(0x8e58d,47,48),(1386,47,52),(0x158c0f,48,51),(0x68620,48,53),(0xc1f99,49,53),(85061,53,53),(0x7bd7f,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(211,![6,33,1,4,4,-6,10,2,-1,-7,-40,13,21]),(159,![9,-11,37,-4,3,-31,-23,-4,40,11,-10,0,4]),(1338,![37,-8,2,-40,26,-15,-10,6,-25,-35,-2,-5,-9]),(2038,![2,40,17,-15,3,2,13,-7,-7,-3,-36,-3,13]),(50275,![0,1,-4,-3,-1,4,2,2,-2,-2,1,-1,-1]),(49,![31,3,-1,-17,-27,-40,10,16,7,-5,17,-14,28]),(892,![37,-1,-14,-18,40,-19,-3,-25,-8,-9,1,3,-25])]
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
theorem conclusion : AffineWireTree.Solves t15054 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15054

namespace W113Vega13.C00.N15055
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15055
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15055.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xc5eb425,0x120101011001,[.raw 2 0x37ddd7d 14 0x1320201350131012f022202030a]⟩,⟨2,0x7f09df7,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013502]⟩,⟨2,0x6a842bf,0x2010010000111,[.raw 2 0x3df7fd5 10 0x134020135020b020306]⟩,⟨2,0x73ca540,0x2010010001111,[.raw 2 0x3df7f55 10 0x1340203040135020b04]⟩,⟨2,0x6f32cba,0x1001020110001,[.raw 2 0x1f7f5fd 25 0x13302322f142e01270a241a1f081e0a1d12183c0328017315]⟩,⟨2,0x3e75fa8,0x1001020111001,[.raw 2 0x1f7f57d 30 0x133020304193401af2f192c012a012903270196241e1f281d281801fa15]⟩,⟨2,0x7200a1e,0x121101011001,[.raw 2 0x375dd7d 16 0x13202090401350134012f022202030a]⟩,⟨2,0x49402f7,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013302]⟩,⟨2,0x2d7f66e,0x1001101210001,[.raw 2 0x1f5ddfd 14 0x1350133013006012f0222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15055.length) := [(0x25eab,0,0),(0x4c2ca,0,1),(0x4c449,0,2),(0x4c152,0,3),(0x4c0ae,0,4),(0x4c471,0,5),(0x4c244,0,6),(0x4c1ca,0,7),(0x4c76d,0,8),(0x4be79,0,9),(0x4c326,0,10),(0x4c1e0,0,11),(0x4bec7,0,12),(0x6b4c6105,0,29),(0x261f2,1,1),(0x4c0ac,1,2),(0x4befc,1,3),(0x4c036,1,4),(0x4c23b,1,5),(0x4c4f6,1,6),(0x4c29f,1,7),(0x4c264,1,8),(0x4c55e,1,9),(0x4c19e,1,10),(0x4c08c,1,11),(0x4c36b,1,12),(0x1f477f97,1,27),(0x8d8e3b1c,1,44),(0x261a0,2,2),(0x4c69c,2,3),(0x4c2f8,2,4),(0x4c2b9,2,5),(0x4be16,2,6),(0x4c3b4,2,7),(0x4bf72,2,8),(0x4c002,2,9),(0x4c313,2,10),(0x4c29d,2,11),(0x4c381,2,12),(0x2672c,3,3),(0x4c79e,3,4),(0x4c079,3,5),(0x4bafd,3,6),(0x4c1ee,3,7),(0x4c29c,3,8),(0x4c1b6,3,9),(0x4c330,3,10),(0x24e754a32,3,11),(0x4bedb,3,12),(0x3b12d95c,3,24),(0x14537e340,3,34),(0x108fe7834,3,52),(0x2691d,4,4),(0x4b88c,4,5),(0x4bfb5,4,6),(0x4be45,4,7),(0x4c813,4,8),(0x4c683,4,9),(0x4c3a3,4,10),(0x4c61c,4,11),(0x4b571,4,12),(0x264f3,5,5),(0x4c118,5,6),(0x4c403,5,7),(0x4bcf6,5,8),(0x4bd40,5,9),(0x4c173,5,10),(0x4c245,5,11),(0x4cb4a,5,12),(0x265dd,6,6),(0x4c0cf,6,7),(0x4c299,6,8),(0x4c975,6,9),(0x4bea4,6,10),(0x4c08c,6,11),(0x4c600,6,12),(0xa8eab1d,6,29),(0x2622e,7,7),(0x4c045,7,8),(0x4bedd,7,9),(0x4c442,7,10),(0x4c112,7,11),(0x4c3ab,7,12),(0x26050,8,8),(0x4c9c9,8,9),(0x4c168,8,10),(0x4c457,8,11),(0x4c141,8,12),(0x2629d,9,9),(0x4c1d6,9,10),(0x4c17d,9,11),(0x4bc1d,9,12),(0x26217,10,10),(0x4c118,10,11),(0x4c02f,10,12),(0x261f0,11,11),(0x4c025,11,12),(0x99cd41a,11,18),(0x2dfce04c,11,26),(0x7d29c51e,11,34),(0x99085a34,11,35),(0x1e5467a6,11,44),(0x7821b38f,11,53),(0x265ce,12,12),(0x1230caf,14,29),(0xde69101,18,24),(0x170edf07,18,29),(0x76ccd0,18,46),(0x2f91e3d0,18,47),(0x29a4d27f,18,51),(0x2f75be0,19,46),(0x8d3460,19,51),(0x12eadd0c,22,47),(0x1c8e4e8,22,52),(0xba89548,24,31),(0x9de6717,24,34),(0x132f5b1,24,47),(0xa1330d5,25,29),(0x29687545,25,51),(0xc1bc7f,25,52),(0xe5888,26,39),(0xcbd517a,26,46),(0xacc7181,26,47),(0x2e63436b,27,47),(0x61e509a,27,51),(0x1683a4c2,27,52),(0x399a34e,29,33),(0x8279c64,29,44),(0x5989f2b,29,48),(0x4918129,29,50),(0xcbcfbcd,29,52),(0x170c892,29,53),(0x28bd026e,31,34),(0x47e826,31,39),(0x2d6a096f,31,46),(0x20631a52,31,47),(0x430e318,31,52),(0x3218e25b,34,36),(0x394e116,34,39),(0x328649d0,34,43),(0x231ca9b1,34,47),(0xc1deefbb,34,52),(0x4004e34f,35,36),(0x1473ca04,35,51),(0xe4599eb,35,52),(0x2e5668e,36,44),(0x11337465,36,47),(0x31bb156,36,53),(0xe239d,39,44),(0x1ced8fc,39,48),(0x3f870180,43,52),(0x1c56fc34,44,51),(0x4ca53f1,45,51),(0xd57331f,46,48),(0x64b69430,47,48),(0x3cc05aba,47,51),(0x1c8b9c9c,47,52),(0x612eaa93,48,51),(0x1f7b3c70,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xd01af,![1,-15,14,30,40,-30,-32,11,-11,6,16,-1,-26]),(0x189185,![11,-14,-4,-1,22,-11,8,-10,2,-40,-10,12,20]),(0xd5210,![3,-10,-18,23,6,-3,-11,23,-11,6,25,-22,-40]),(0x1464c8d,![4,0,-1,2,1,-2,-1,-1,-3,-1,1,2,2]),(0x399ca,![40,2,-7,24,12,-18,-11,-12,-32,-7,8,25,17]),(51679,![3,-21,-22,-19,40,-4,28,4,-12,-5,-26,-3,-7]),(0x6cf45,![20,-8,-7,-40,-22,28,-19,26,-28,-37,8,-23,19]),(0xee762,![13,-13,9,34,31,-3,-40,-8,2,-14,8,25,-24]),(0x132615,![40,-15,-19,-18,22,-6,-17,23,-38,20,-7,-17,12]),(87539,![3,-2,16,14,-1,-12,-19,-4,-15,40,5,19,3]),(0x50496,![4,23,-1,-9,-34,-9,-10,40,-8,10,32,-31,-24]),(0x3597b,![6,6,-19,-28,40,-31,16,-9,20,28,1,-6,-36]),(0x2f1c8,![40,-8,-27,-9,10,1,-11,1,-24,-1,4,-8,18])]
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
theorem conclusion : AffineWireTree.Solves t15055 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15055

namespace W113Vega13.C00.N15062
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15062
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15062.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x99037cfe4db5be65556,0x110101000112,[.raw 2 0x35ddfd7 10 0x1380201040133020304]⟩,⟨2,0x13d9def343e1cb81a912,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013302]⟩,⟨2,0x96e90d91f27f739ae3a,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1310224022306013402]⟩,⟨2,0x9ac5e204b42b226c460,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,0x1acce50e54e62b61d52,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404013402]⟩,⟨2,0x27f41e108bf690b369aa,0x110020001101,[.raw 2 0x35fff5d 32 0x13a0205350f2f1e2e0f2c042764240621061e2c1d5219341806140c1001af1b]⟩,⟨2,0xe446ead6dcc3c48b288,0x110001020011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x24711cd98bcba3e031f0,0x120001010011,[.raw 2 0x37fddf5 34 0x13502323a01af386433322e322b0328042703261420141c5a183216018c14048d1b]⟩,⟨2,0x145e2b796a9fed6de94,0x1001020110001,[.raw 2 0x1f7f5fd 19 0x1330205340a2f052e061f021802140a01140f]⟩,⟨2,0x4d2ffcdaeaa3759c60,0x1001110121100,[.raw 2 0x1f5775f 22 0x12a01290128012701261421141a461801af11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15062.length) := [(0xd032a1e3fcdbe990da0,3,39),(0x25d6078813eac0bf4aec,13,58),(0x86ebb7f7c2af3c49504,14,53),(0x5d20334d70a0a90d652,14,58),(0x93f7444e9458998bcbe,15,53),(0x578f3a839bdafd84c70e,16,56),(0x2465439e26d118afa61a,16,57),(0x18e27ad3a414ff780cd4,17,19),(0x3a1b3c6263e0b73b1a88,17,47),(0x24ea98a773aa42ff3796,17,57),(0x42e842096d4d151e878c,18,34),(0x2cc3373e09ad28ff8ad6,18,46),(0x39d367a35f610a09e0f6,18,58),(0x54f39dcf6c6ffa5b608,19,22),(0x6c8f3231b449754588,19,24),(0x14d365014970726cf7bc,19,34),(0x6ce158ca8f5c7376f5e,19,46),(0x1bd929ac67e7695ad088,19,49),(0x26a1a726ec55884b866,20,39),(0x10a3051cb6d4bf1602cc,20,43),(0x31729ddd991dff89a4e2,20,56),(0x39519e56c915dc9e8be0,21,36),(0x27f64eb3d4da3722f64,22,29),(0x5e862d8b0c2c20e3781c,22,34),(0x6df77f9eb17a558dba8,22,36),(0x2d869d08044e017da28,22,39),(0x1c46cf55e460348fc72a,22,47),(0xcb825a59d417716a7d4,22,53),(0x41c1d659890201da1924,23,36),(0x7eed70a3ed28fb0976,24,39),(0xeb910fb47a6946445d2,24,47),(0x15af7dce8acc0611e05e,24,56),(0x8b4c78eb3a4a9511030,25,29),(0x9067bffb4a462c35a140,25,34),(0x1a7fc3a55a25a35d9fdc,25,36),(0x76a26a1ce8b86d2f4b7c,25,43),(0x44ae624b83b5bfd58d8,25,46),(0x236fce69a24b7841b0e6,25,51),(0x34ca9a349f0ad29778,25,56),(0x1e1c4e7a54e1a3a3384,26,39),(0x3b3bf492e810368194da,26,46),(0x6fd7d1c342b34fac05e,26,47),(0x1f8ddd57529be80ec280,26,53),(0x1de27a92232bc9a9c46c,28,36),(0x376a13feba570c6070f8,29,35),(0x2201488424e6dcfded32,29,43),(0x79f8dce72dfb1c4a61b4,29,55),(0xfd094d4ebd08e236844,29,56),(0x1e58125917a3af0ea834,30,36),(0x316ca571995d0c0a9f26,30,43),(0x4b87bdff8515772194,31,39),(0xd1de49e79046d1f33c4,32,36),(0x20813921e22dbf28e828,32,47),(0x3e64e278491149232016,33,47),(0x15a082d4c66d7731361e8,34,57),(0x658060fcbaf35a94bce4,35,51),(0x416def95785f804ec26c,36,43),(0x58c2225c525b37dc9a,38,47),(0x26423a8d08f9b50ed0,39,39),(0x6828fa0d6bbe6942d1,39,52),(0x686d39c45ec682ecaaa,39,55),(0x31484e84f861efe3686,39,58),(0x3a865543c73edc3b93,40,52),(0x4145ee0f60fed13419,40,58),(0x236dbbb211823701233,41,43),(0x6acb5e57307d7902516,41,53),(0x45c026f6587dc0ec159,41,56),(0x1ee6b15918d2aa957dd,42,53),(0x15a986c38eeaca5be76f,43,43),(0x5119d9e1c7e00e1d5ee3,43,51),(0x988906c6b93b5114732,46,48),(0x484c26e13104a3758ee0,46,55),(0x408afda1c48717aa70e9,49,49),(0x6e730462fbfe738b301a,49,57),(0x90b6d73df918f2061a6f,51,52),(0x34d6660b16f3f823cb00,51,55),(0xd47a946ebad8ece70d1,51,56),(0x17a65d4dc3c574ad3a25,51,58),(0x3a4b2c29de4a8df8a408,52,52),(0x502ed75dbd50c3579628,53,53),(0x91f3b752d5146aee9c1d,53,57),(0x61ac580b89337572be03,58,58)]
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
theorem conclusion : AffineWireTree.Solves t15062 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15062

namespace W113Vega13.C00.N15063
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15063.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x124393664624f25c,0x110020001111,[.raw 2 0x35fff55 38 0x1390201fa3a643801af3402933302932f192e01af2b0428012702ac240a2078181e1703f41b]⟩,⟨2,0x3eef76864043ec,0x110101000112,[.raw 2 0x35ddfd7 10 0x1380201040133020304]⟩,⟨2,0x1861bf7a2b4db0a4,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013302]⟩,⟨2,0x1f377c0569be1f48,0x110010001112,[.raw 2 0x35f7f57 10 0x13902013a0137013306]⟩,⟨2,0x23d6f58121d34484,0x110001020011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0xc5525e07d1d8f3c,0x1001020111001,[.raw 2 0x1f7f57d 30 0x13302030408812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0xa71d3f43db33c80,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1310224022306013402]⟩,⟨2,0xb8a5f4581fb06bc,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,0xe244ff91348b334,0x120001010011,[.raw 2 0x37fddf5 23 0x135020538053705340a33052f052e0218021606140f13]⟩,⟨2,0x488ade2a3bbb050,0x1021110101100,[.raw 2 0x1f5775f 23 0x538053705340a33052f052e0218021606140f13013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15063.length) := [(0xcddf53e4dbdde8e,3,39),(0x143a0784ac3a7dcec,3,51),(0x22d8c3e8d2b9f210,11,17),(0x44f2a15b09a3cf18,12,17),(0x21c21bbe2166a538,16,53),(0x43183239d809dc02,16,56),(0x145385e8ba55d094,16,57),(0x1cf37da1dfc7638,17,39),(0x998183dabea8ba64,17,57),(0x2cfd321cffe6388,18,29),(0x511c3ba4a7e94f90,18,34),(0x10cfb7c603b59814,18,46),(0x65112113ef043f8,19,19),(0x3d1871c1ede99280,19,34),(0x47d55b60d23cb5e4,19,49),(0x1c97f2dfe3481fb0,19,53),(0x4bf3ae38bdc654b0,19,58),(0x1555969a02e75fc0,20,43),(0x21b33eb6509f1cfc,20,56),(0x284f65d974848d90,20,57),(0xf9d5f45d88778e68,22,34),(0x2fb99a9da5a6ea48,22,36),(0xb3a10707987e48d8,22,47),(0x43c99a7464b988ec,22,57),(0x2504b8d965169808,23,36),(0x22721c6332278710,24,56),(0x6a829a5232fe238,25,29),(0x4c33777c0e871e60,25,34),(0x6154240cff45200,25,36),(0x3991a8fb498d1248,25,47),(0x73643940a434f6d4,25,51),(0x185e680487b8ab2c,25,56),(0x52aca8fe143fa254,26,46),(0x1e8b50bdeba48c44,26,47),(0x14feb9c1be49c328,28,36),(0x38f52bb7c268ebdc,28,43),(0x74e2bc3d9448e2a8,29,35),(0x3d6e5848daa0ef0c,29,55),(0x3eca2c3dace33734,29,56),(0x1004feea0859c29c,29,57),(0x4fe5e3409d1ef1a8,30,36),(0x21a4254d6261338,30,43),(0x1b74e232d97dceb2,31,56),(0x6f01a7264d03f1c,32,43),(0x3c07ef7be384070,32,47),(0x4bf52bcaa2809344,33,47),(0xa41c3bc83d7e0ef8,34,43),(0x36552354bb23a8d4,34,48),(0x8df2a6a4f2c8cae4,35,46),(0x119c7925ef93423cc,36,43),(0x35f63d76d1e90fb4,36,55),(0xd40c6ee4c1e4aa2,36,56),(0x6356820f7e398,39,39),(0x4a803b55ead677c,39,44),(0x41b1a5e8590bb6e,39,47),(0x181bfec6b757f20,39,48),(0x414b9b7db12aef7,39,55),(0x4cfe5b8a39d5cd6,39,58),(0xb011d441f29644,40,52),(0x27116de7b2dd96a,41,53),(0xf3c5e5bc1dc0839c,43,43),(0x15954812f09a1654,43,51),(0x3e4272f536c1084e,46,48),(0x8e48fcac81e74756,46,55),(0xddaee4cf91d7794,47,47),(0x1a22471647dbc532,47,48),(0x62ae0f8043b69714,47,58),(0x39017c181e5cb90c,48,57),(0x3001f885c5f4d0d8,49,49),(0xc0f4322daae38c48,49,57),(0x81c3cd1638779578,49,58),(0xcfb4a71c6aa604c,51,52),(0xa7b8ec06ae1a4846,51,55),(0x3c515b63035fd4f4,51,58),(0x1a3e68322ddc33f2,52,52),(0xcf789487ce2ee1a8,53,53),(0x917d81e910b71846,53,54),(0x30d3001bb472bfea,53,57),(0x5065626b95c166,54,58),(0x8b0401e5c5bebe37,56,57),(0x6809369f9fc8021c,56,58),(0x6f54d69e19b4774a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t15063 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15063

namespace W113Vega13.C00.N15064
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15064.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,90524,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013302]⟩,⟨2,0x4bf03,0x120101011001,[.raw 2 0x37ddd7d 14 0x1320201390131012f022202030a]⟩,⟨2,0x34a71,0x110210001111,[.raw 2 0x35f7f55 8 0x136020304013902]⟩,⟨2,54229,0x1001020110001,[.raw 2 0x1f7f5fd 19 0x1330205340a2f052e061f021802140a01140f]⟩,⟨2,23926,0x110012001111,[.raw 2 0x35f7f55 23 0x537053505330f2f041f021a0216021214031413013902]⟩,⟨2,94226,0x1001101210001,[.raw 2 0x1f5ddfd 29 0xf390538053705330a24021d021a0219021602121415012f0222020306]⟩,⟨2,0x1e87b,0x1001110121100,[.raw 2 0x1f5775f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,71804,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,13532,0x1021101010001,[.raw 2 0x1f5ddfd 14 0x1390132013106012f0222020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15064.length) := [(12429,0,0),(24081,0,1),(26420,0,2),(23857,0,3),(23543,0,4),(24983,0,5),(23170,0,6),(26391,0,7),(24577,0,8),(25523,0,9),(23700,0,10),(23908,0,11),(24854,0,12),(11950,1,1),(25687,1,2),(24160,1,3),(23648,1,4),(25045,1,5),(24072,1,6),(25594,1,7),(24924,1,8),(25260,1,9),(24103,1,10),(24007,1,11),(24783,1,12),(11032,1,39),(0x1bd8d3,1,56),(11683,2,2),(24200,2,3),(25931,2,4),(23989,2,5),(24670,2,6),(23731,2,7),(23717,2,8),(24055,2,9),(24788,2,10),(25520,2,11),(24258,2,12),(12218,3,3),(24544,3,4),(24785,3,5),(25359,3,6),(24115,3,7),(25006,3,8),(24592,3,9),(24671,3,10),(24559,3,11),(24490,3,12),(0x1e8150,3,24),(0x826c3,3,29),(0x360a1f,3,34),(0x21f702,3,46),(0x1373d3,3,51),(0x6111e4,3,54),(11543,4,4),(25260,4,5),(24061,4,6),(25720,4,7),(25071,4,8),(25347,4,9),(24307,4,10),(23753,4,11),(25065,4,12),(12138,5,5),(24810,5,6),(24054,5,7),(24371,5,8),(24188,5,9),(24784,5,10),(24946,5,11),(24411,5,12),(12551,6,6),(24421,6,7),(25184,6,8),(24527,6,9),(24879,6,10),(24201,6,11),(24752,6,12),(12024,7,7),(23758,7,8),(24200,7,9),(24649,7,10),(25389,7,11),(24313,7,12),(12242,8,8),(24120,8,9),(25047,8,10),(24937,8,11),(24507,8,12),(12109,9,9),(24719,9,10),(25041,9,11),(24409,9,12),(12252,10,10),(24292,10,11),(24574,10,12),(12019,11,11),(24792,11,12),(95804,11,24),(0xaed3c,11,26),(0x415dd,11,44),(0x115b37,11,49),(0x5cafa,11,57),(12190,12,12),(0xd3abd,12,56),(4432,16,49),(0x1ec4b,16,56),(3691,17,39),(48448,18,29),(88367,18,34),(0x1cae6,18,47),(0x2dcfb,18,49),(0x8c0cf,18,53),(0x44d21,19,34),(36491,19,47),(20213,19,53),(0x63f38,20,47),(0x2001f,22,47),(0x229ff,22,51),(94633,22,54),(0x732a3,23,47),(0x17bd35,24,36),(0x1b052,24,47),(0x400c9,24,55),(0x4a143,26,34),(0x2785a,26,46),(63294,26,47),(0x5964e,26,51),(0x52295,26,54),(0x3fce3,29,36),(0x187df,29,44),(42529,29,48),(0x2f5d1,29,53),(0x3b205,29,55),(0x7e1f4,31,34),(0x65fad,31,47),(0x42d77,31,51),(91937,31,53),(0x218d7,34,39),(0x18faf1,34,54),(0x12eb30,36,47),(0x25d34,36,49),(0xa155d,36,51),(0x1a2df9,36,53),(0x39b7c,36,55),(0x9d280,36,56),(16733,39,49),(98952,43,43),(0x9a816,43,49),(0x7a3b1,43,51),(0x52127,43,53),(0x75f99,44,46),(0xbf750,46,52),(0xb7118,46,55),(0x242b33,47,48),(0x10be6f,47,49),(0x115191,47,54),(0x7192c,49,51),(9119,49,54),(0x1d710,49,56),(0xcf6eb,51,51),(0x190189,51,53),(0x128604,51,55),(0x2ed53,52,57),(0x48421,53,53),(0x14c8a3,53,54),(0x2446c,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(72794,![1,-1,-3,1,-1,0,0,3,0,1,1,-2,-4]),(781,![16,-3,-18,-10,-40,19,5,-11,-16,12,26,8,27]),(267,![40,11,17,-21,2,-3,-30,23,-17,9,-14,3,0]),(4749,![1,15,8,40,-6,-7,-18,6,-8,-10,13,-3,11]),(0x33d1f,![2,0,1,-1,-2,-1,-1,-1,4,-2,2,-1,-1]),(991,![35,29,-40,1,39,-18,13,-33,-18,-21,12,25,-10])]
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
theorem conclusion : AffineWireTree.Solves t15064 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15064

namespace W113Vega13.C00.N15066
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15066
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15066.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,43411,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,0x36019,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1390135013106013402]⟩,⟨2,0x301d9,0x110101021001,[.raw 2 0x35ddf7d 10 0x1320201380131012c06]⟩,⟨2,0x2e4be,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013302]⟩,⟨2,22156,0x1001020111001,[.raw 2 0x1f7f57d 32 0x138013701330608812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,88605,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013102]⟩,⟨2,0x26a7c,0x1001110121100,[.raw 2 0x1f5775f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,79576,0x110001020011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15066.length) := [(3641,0,0),(6293,0,1),(5485,0,2),(7195,0,3),(6187,0,4),(5123,0,5),(5721,0,6),(5220,0,7),(6765,0,8),(3378,0,9),(6887,0,10),(6259,0,11),(6117,0,12),(3230,1,1),(6790,1,2),(5912,1,3),(6288,1,4),(5240,1,5),(6016,1,6),(5635,1,7),(5712,1,8),(5753,1,9),(5326,1,10),(6114,1,11),(7152,1,12),(0x78213,1,44),(3321,2,2),(6716,2,3),(6226,2,4),(5710,2,5),(6203,2,6),(4819,2,7),(6911,2,8),(5197,2,9),(5438,2,10),(6872,2,11),(6388,2,12),(2961,3,3),(4510,3,4),(5442,3,5),(5451,3,6),(6849,3,7),(6210,3,8),(6148,3,9),(6568,3,10),(4852,3,11),(6866,3,12),(0x6da12c,3,34),(3000,4,4),(6012,4,5),(6154,4,6),(6273,4,7),(4786,4,8),(8025,4,9),(5438,4,10),(5518,4,11),(6418,4,12),(3341,5,5),(5957,5,6),(6694,5,7),(5501,5,8),(6999,5,9),(5786,5,10),(5660,5,11),(5271,5,12),(3012,6,6),(6173,6,7),(5519,6,8),(6656,6,9),(5516,6,10),(5852,6,11),(6206,6,12),(2737,7,7),(6488,7,8),(5120,7,9),(6363,7,10),(6877,7,11),(4689,7,12),(3418,8,8),(5535,8,9),(6680,8,10),(4967,8,11),(6444,8,12),(3019,9,9),(4559,9,10),(7660,9,11),(4778,9,12),(3664,10,10),(5288,10,11),(5358,10,12),(2556,11,11),(7118,11,12),(3498,12,12),(37768,14,47),(0x4791e,17,47),(89554,18,34),(0x20b81,19,47),(0x2b127,19,53),(0x54668,20,55),(25149,21,47),(0x1dcc1,22,36),(0xc233e,22,47),(0x4ecee,22,49),(0x21aba,23,34),(0x52338,24,36),(0x20fed,24,47),(77654,24,55),(0x6b076,24,57),(0x3a835,25,34),(87052,25,44),(0xb2e3a,25,49),(0x9d87f,26,34),(3904,26,39),(72449,26,47),(18384,26,49),(0x66e10,26,57),(0x3f87f,27,36),(0x480bf,27,47),(0x6114c,28,34),(0xd1683,29,35),(94076,29,44),(0x2865e,29,48),(35461,29,53),(0xa98ea,29,55),(0x23872,31,34),(0x7b392,31,46),(0x663a0,31,47),(46184,31,49),(97477,33,47),(94924,34,35),(0xe171a,34,45),(0x6d465,34,52),(0x17405d,34,53),(0x24a9e2,34,55),(0x48b5d5,35,36),(0x3bc17,35,49),(0x1c801a,35,57),(3613,36,39),(0x765f0,36,44),(0x275766,36,47),(0x87309,36,49),(0x118440,36,52),(0x860a4,36,55),(0x105124,36,57),(3224,39,51),(10300,39,53),(4171,39,54),(0x1eb77,43,44),(0x1760c8,43,51),(0x157b1e,43,53),(0x3534f,44,56),(0xd6da5,46,48),(0x5e829,46,54),(0x4d5b7,46,55),(0xdcf46,47,49),(0xf1681,47,55),(0x26b03,49,51),(0x26d7f,49,53),(0xb18be,49,56),(0x153fd6,49,57),(0x11b82f,51,53),(0xcbe5d,53,56),(0x25bde,55,55),(50846,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(743,![5,-25,-27,-3,-16,19,-5,16,7,4,34,-17,-40]),(0x1aa59,![1,0,-1,-4,-1,1,2,1,1,-1,-1,-1,2]),(1258,![13,-40,-6,10,-2,-7,5,16,-37,-11,1,12,22]),(1242,![40,7,19,19,-27,-25,-14,0,31,-39,26,-20,19]),(439,![40,22,-35,-19,34,-16,9,-33,-21,-12,20,10,-12]),(74632,![0,1,-3,-4,0,2,3,1,-1,1,-4,2,3]),(172,![40,-17,-38,29,-15,-12,-5,23,-33,-37,19,12,22]),(45230,![2,1,-4,-1,-2,2,1,-2,0,4,4,1,-4]),(111,![22,7,-40,-13,-25,23,13,-21,4,35,39,9,-40]),(673,![25,-5,23,-25,-33,-8,-11,32,-10,35,7,-40,21])]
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
theorem conclusion : AffineWireTree.Solves t15066 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15066

namespace W113Vega13.C00.N15068
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15068
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15068.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2776e,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013302]⟩,⟨2,0x36e48,0x110101021001,[.raw 2 0x35ddf7d 10 0x1320201380131012c06]⟩,⟨2,0x3a7a2,0x1201101010001,[.raw 2 0x1f5ddfd 12 0x13a0201380137012f022208]⟩,⟨2,45550,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1310224022306013402]⟩,⟨2,0x2012b,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,0x245d4,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x133020f380a34282f0f2e01270a2406211a1f021e041d0a1804145f19]⟩,⟨2,13642,0x1021110101100,[.raw 2 0x1f5775f 28 0x1939019637019633192f192e02270326322214185a1401fa15013502]⟩,⟨2,26496,0x120001010011,[.raw 2 0x37fddf5 28 0x135021939019637019633192f192e02270326322214185a1401fa15]⟩,⟨2,7985,0x110001020011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15068.length) := [(11661,0,0),(23590,0,1),(23603,0,2),(23110,0,3),(23403,0,4),(23823,0,5),(23785,0,6),(23278,0,7),(23758,0,8),(23742,0,9),(23534,0,10),(23402,0,11),(23636,0,12),(11816,1,1),(23806,1,2),(23823,1,3),(23712,1,4),(23442,1,5),(23421,1,6),(23539,1,7),(23429,1,8),(23487,1,9),(23376,1,10),(23708,1,11),(23697,1,12),(0x50a19,1,24),(11989,2,2),(23433,2,3),(23752,2,4),(23522,2,5),(23515,2,6),(23199,2,7),(23455,2,8),(23534,2,9),(23307,2,10),(23631,2,11),(23805,2,12),(11052,3,3),(23171,3,4),(24141,3,5),(24216,3,6),(22744,3,7),(24190,3,8),(24069,3,9),(23762,3,10),(23144,3,11),(23454,3,12),(0xb14fb,3,49),(0x22e3d3,3,53),(11721,4,4),(23732,4,5),(23716,4,6),(23279,4,7),(23654,4,8),(23664,4,9),(23509,4,10),(23477,4,11),(23707,4,12),(11660,5,5),(23286,5,6),(23948,5,7),(23314,5,8),(23346,5,9),(23540,5,10),(23718,5,11),(23522,5,12),(11644,6,6),(23969,6,7),(23316,6,8),(23345,6,9),(23544,6,10),(23744,6,11),(23513,6,12),(11615,7,7),(24010,7,8),(23897,7,9),(23814,7,10),(23218,7,11),(23334,7,12),(11668,8,8),(23356,8,9),(23606,8,10),(23740,8,11),(23492,8,12),(11703,9,9),(23552,9,10),(23728,9,11),(23563,9,12),(11839,10,10),(23550,10,11),(23410,10,12),(11736,11,11),(23602,11,12),(11851,12,12),(0x10094a,12,58),(56084,17,56),(38660,19,51),(74791,24,36),(27594,24,47),(17161,24,54),(0x25af2,24,58),(0xb71cd,25,34),(0xedd78,25,47),(0x77be6,25,58),(0x98782,26,34),(0x3167b,26,47),(0x2b767,26,49),(0x5a69c,27,47),(0xe256d,29,35),(4582,29,39),(0x30ef6,29,44),(0x23506,29,52),(0x777a4,29,55),(0x1e88d,29,57),(0x5f59c,31,34),(0x1e991,31,46),(0x4d847,31,47),(75988,31,57),(0x59984,34,35),(0x659d98,34,36),(0x3907fc,34,47),(0x186ba,34,48),(0x170e28,34,53),(0x65aca3,34,55),(0x341844,34,56),(0x38b97e,35,51),(0x8ff99,35,53),(5657,35,54),(31220,36,36),(15349,36,39),(0xc6e3f,36,44),(0x27066,36,46),(0x221345,36,47),(0x225ec7,36,57),(10061,39,51),(861,39,52),(590,39,54),(2642,39,58),(7453,42,47),(0x23e55,43,55),(0xae211,43,57),(0x7a393,44,47),(0x3ac87,44,56),(0x27b21,46,53),(0xdd857,46,54),(0x1655bf,46,55),(0x18b668,47,48),(0x516eb,47,52),(0x14fe5a,47,55),(0xf0156,49,49),(0xd15e2,49,51),(0x188380,49,53),(0xf6c56,49,55),(86378,49,58),(0x17d1da,51,53),(34417,51,55),(0xc90ef,51,58),(0x22f84,52,57),(0x79dde,53,53),(0x55ff3,53,56),(0x3ea8f,53,57),(41667,54,55),(44238,54,57),(0x9c4e3,55,55),(0x2a518,55,57),(0xe737f,56,58),(0x89681,57,58),(0xdbe08,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a340,![0,2,4,0,1,-1,-1,-3,-1,0,-2,1,2]),(499,![2,22,40,-4,14,-5,-6,-27,-11,-3,-23,10,24]),(37141,![1,-1,0,4,1,-2,-2,2,-2,-1,0,1,0]),(197,![14,-7,2,40,11,-17,-18,24,-18,-15,-4,12,1]),(41,![40,-10,8,2,-28,-12,-11,-18,-2,23,28,1,14])]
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
theorem conclusion : AffineWireTree.Solves t15068 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15068

namespace W113Vega13.C00.N15069
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15069
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15069.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,16233,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404013402]⟩,⟨2,0x2ae18,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013302]⟩,⟨2,0x19e5e,0x110121001110,[.raw 2 0x35ddf57 30 0xa3a2d380a34642f2d2e0427142412214c1f0a1e121d2418029819013302]⟩,⟨2,49344,0x1001020111001,[.raw 2 0x1f7f57d 32 0x138013701330608812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x30e40,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,0x30920,0x121101010001,[.raw 2 0x375ddfd 35 0x3239029337193402ac33642f4b2e03270226642201a01d28180a11039019013a020c04]⟩,⟨2,24972,0x1101101210001,[.raw 2 0x175ddfd 30 0x4bf3301af2e01af2c172a02295a21461d461301e6125a1108fe15013a02]⟩,⟨2,81983,0x10010201110,[.raw 2 0x3df7f57 30 0x13a0204bf3301af2e01af2c172a02295a21461d461301e6125a1108fe15]⟩,⟨2,7283,0x110121000110,[.raw 2 0x35ddfd7 32 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a941301380137013306]⟩,⟨2,0x1993a,0x1001110121100,[.raw 2 0x1f5775f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,34505,0x1021110101100,[.raw 2 0x1f5775f 31 0x193a19390196377d331931192e02270326192532221e185014029319013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15069.length) := [(1391,0,0),(3772,0,1),(4891,0,2),(4388,0,3),(5775,0,4),(2886,0,5),(3236,0,6),(5217,0,7),(3540,0,8),(5153,0,9),(2521,0,10),(5460,0,11),(4908,0,12),(2342,1,1),(4391,1,2),(3684,1,3),(4445,1,4),(4210,1,5),(3852,1,6),(4449,1,7),(3400,1,8),(4377,1,9),(2781,1,10),(4974,1,11),(5398,1,12),(0x1e0d35,1,47),(1331,2,2),(3391,2,3),(3970,2,4),(5049,2,5),(4251,2,6),(4156,2,7),(3133,2,8),(2400,2,9),(4138,2,10),(3943,2,11),(4531,2,12),(2166,3,3),(2939,3,4),(4445,3,5),(4367,3,6),(3037,3,7),(5124,3,8),(2509,3,9),(5711,3,10),(2766,3,11),(2924,3,12),(0x27032b,3,34),(0x653ad,3,51),(1080,4,4),(4983,4,5),(3969,4,6),(2492,4,7),(4729,4,8),(3130,4,9),(6038,4,10),(1539,4,11),(2915,4,12),(1706,5,5),(3461,5,6),(5051,5,7),(3429,5,8),(5277,5,9),(2424,5,10),(5501,5,11),(5188,5,12),(2331,6,6),(3253,6,7),(5271,6,8),(4579,6,9),(4036,6,10),(4197,6,11),(3550,6,12),(1673,7,7),(4377,7,8),(3206,7,9),(5548,7,10),(2075,7,11),(3543,7,12),(1859,8,8),(4057,8,9),(3245,8,10),(5376,8,11),(3976,8,12),(1582,9,9),(5168,9,10),(2737,9,11),(3119,9,12),(1316,10,10),(5987,10,11),(4021,10,12),(855,11,11),(3474,11,12),(0x6da91,11,51),(2721,12,12),(74180,12,47),(0x54a4e,12,49),(0x14aa2b,12,54),(0x29afc,13,47),(79324,14,51),(0x62e50,16,47),(0x40030,16,55),(95866,17,36),(0x3cd4b,19,47),(0x82ddb,20,47),(0x26a54,22,47),(86722,23,47),(19207,24,46),(58633,24,49),(0x5ef8c,24,54),(11513,24,55),(6446,25,29),(40242,25,34),(1795,25,39),(99987,25,46),(81930,25,54),(0x77cab,26,34),(0x7e97d,26,46),(89999,26,47),(77870,26,49),(0x3aad2,26,54),(0x6bff6,29,53),(0x23fad,30,47),(0x4da06,31,46),(0x1a55b,31,47),(52793,33,47),(0x36bc98,34,36),(0x5dfd8,34,43),(0x194015,34,56),(0x7fdfa,34,58),(0x210bd,36,39),(0xb60bf,36,44),(0x127a5a,36,46),(0x1b0f4,36,52),(0x3bb29,36,57),(0x1823c8,36,58),(12901,39,55),(12909,39,58),(3551,42,56),(0xe5e3c,43,51),(0x93a91,43,53),(0x69630,44,49),(0xb3266,44,54),(60163,46,51),(0x16bf64,46,55),(0x1d5d9,47,56),(0x12c4e0,49,49),(0x407b9,49,55),(0x1a7ca4,49,58),(55765,51,51),(0x812eb,51,53),(0x6e200,51,54),(0x11029f,51,56),(0xc90e5,53,54),(0x282ae7,54,55),(0x61921,54,57),(0x8335c,54,58),(0xf4281,55,56),(0x70c4f,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(218,![1,-17,-40,5,-25,10,14,19,4,7,17,-13,-22]),(56,![30,-33,16,15,23,-33,-40,32,-27,-10,22,-19,-19]),(214,![4,6,38,3,-36,-2,-13,-32,40,1,33,-38,-15]),(1007,![8,13,16,0,-7,-1,6,2,1,-5,-25,24,40]),(93093,![0,1,2,2,1,1,-4,0,-1,-4,1,0,0]),(47585,![4,0,-1,0,-3,2,1,0,-3,-1,1,-1,0]),(638,![40,3,-9,-5,-25,18,7,2,-26,-7,6,-12,0]),(1694,![1,0,-4,0,4,0,2,-2,-2,-2,-1,4,-1]),(357,![18,-40,-8,29,-20,14,-10,27,-30,3,12,4,-29]),(823,![9,-12,-38,-38,23,-10,35,-5,-8,40,-12,13,-33]),(11,![25,11,-32,-30,-28,33,7,-25,11,-35,37,-40,-18]),(764,![20,21,-3,-31,0,24,-19,22,-40,4,-18,2,28])]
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
theorem conclusion : AffineWireTree.Solves t15069 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15069

namespace W113Vega13.C00.N15071
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15071
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15071.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,98590,0x110101021001,[.raw 2 0x35ddf7d 25 0x13202283719310a2f142c02210220081a0218021404113715]⟩,⟨2,0x3b3ad,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802013402]⟩,⟨2,0x382a9,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,90166,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013302]⟩,⟨2,13195,0x101102111000,[.raw 2 0x375f57f 10 0x134020138012c012b06]⟩,⟨2,0x39fab,0x1001020111001,[.raw 2 0x1f7f57d 32 0x138013401330608812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,48190,0x110121001110,[.raw 2 0x35ddf57 29 0xa3814371e34322f142e01270a240821221f021d0a1808147319013302]⟩,⟨2,39713,0x1001120111001,[.raw 2 0x1f5f57d 25 0xf3805360f340f330a24021d02180217021402121415012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15071.length) := [(12599,0,0),(24540,0,1),(24525,0,2),(23819,0,3),(24771,0,4),(24010,0,5),(25404,0,6),(23307,0,7),(24586,0,8),(24617,0,9),(24969,0,10),(24961,0,11),(24152,0,12),(0x4c6fa,0,55),(12739,1,1),(25029,1,2),(23541,1,3),(22847,1,4),(23688,1,5),(24776,1,6),(26101,1,7),(24156,1,8),(24931,1,9),(25205,1,10),(24469,1,11),(24566,1,12),(12540,2,2),(23556,2,3),(23031,2,4),(23370,2,5),(24595,2,6),(26317,2,7),(24320,2,8),(24872,2,9),(25065,2,10),(25011,2,11),(24650,2,12),(12541,3,3),(25461,3,4),(25873,3,5),(24626,3,6),(23747,3,7),(25258,3,8),(24350,3,9),(23881,3,10),(25207,3,11),(23398,3,12),(0x645675,3,34),(12517,4,4),(25213,4,5),(24786,4,6),(24545,4,7),(25389,4,8),(24286,4,9),(23854,4,10),(25112,4,11),(24120,4,12),(13095,5,5),(24398,5,6),(24211,5,7),(25030,5,8),(23924,5,9),(23343,5,10),(24463,5,11),(24498,5,12),(12057,6,6),(24371,6,7),(24071,6,8),(24362,6,9),(24068,6,10),(23838,6,11),(25856,6,12),(11839,7,7),(23918,7,8),(24778,7,9),(25323,7,10),(24087,7,11),(24101,7,12),(12260,8,8),(24227,8,9),(23989,8,10),(24225,8,11),(24901,8,12),(12219,9,9),(25138,9,10),(24510,9,11),(24155,9,12),(13058,10,10),(23926,10,11),(23756,10,12),(11749,11,11),(26222,11,12),(0x35b70,11,24),(0x446ac,11,44),(12356,12,12),(746,17,24),(0x1a4c5,18,47),(0xa4411,18,55),(0x47da8,22,36),(0x1055f5,22,47),(0x38fbe,22,55),(35364,24,24),(0xd3a6c,24,34),(3265,24,39),(0x1e199,24,47),(4231,25,39),(0x296b7,25,47),(0x250b5,25,49),(0x9f2a2,26,46),(0x9cded,26,49),(0x77407,26,55),(0x78bde,27,36),(3744,27,39),(93634,27,46),(0x493c8,28,34),(13341,29,32),(0x21086,29,34),(0x648d6,29,35),(0x4f28a,29,43),(0x24d8a,29,49),(0x36417,29,51),(0x8f712,31,34),(0xa8022,31,46),(83702,31,47),(0x792e3,31,49),(0x31169,32,34),(0x3a215,33,34),(0x43c5f,34,48),(0x3016f4,34,49),(0x2dd4d,34,50),(0x872c7,34,56),(0x50826,35,36),(0x11ac03,35,54),(0x8736a,35,55),(0x22ff1,36,43),(0x3ff5e,36,47),(0x32abc6,36,48),(0x93f8c,36,49),(0xe8ac0,36,52),(15012,39,44),(15641,39,47),(2439,39,52),(728,42,47),(21705,42,55),(82557,43,43),(0x133bff,43,51),(0xa509a,43,54),(78261,44,46),(0x3e7a8,44,49),(0x34215,44,54),(0x1d6d6f,44,55),(0xdc5b0,44,56),(0x7bd52,46,48),(0xdf46e,46,52),(0x15a869,47,48),(0xc3367,47,52),(0x22de1a,48,49),(6127,51,51),(0xc76ed,51,53),(67726,51,54),(0x5cdd9,51,55),(0x8909e,53,56),(0x171ca7,55,56),(0x5615e,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(97887,![1,2,1,0,0,-1,0,0,0,0,-4,3,2]),(682,![12,-18,-28,1,-24,-2,8,40,10,-1,-4,16,-5]),(753,![40,26,-20,-33,20,-6,-18,-1,-27,-20,15,16,-32]),(751,![24,5,5,-15,-3,-6,-36,28,-16,32,-3,-40,37]),(22934,![0,0,1,-1,-1,0,2,0,0,-1,-3,2,4]),(1120,![1,3,10,-12,-9,-2,18,-4,2,-6,-28,15,40]),(309,![22,34,-40,-6,-28,34,21,5,-11,-15,-2,-12,-6]),(1769,![40,-12,-12,-10,12,-20,9,-22,-1,-1,12,7,1]),(1535,![25,2,1,36,5,-7,-30,14,-16,-10,-3,-40,39]),(1653,![7,38,33,-37,-34,-40,-2,26,-21,16,34,-8,1])]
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
theorem conclusion : AffineWireTree.Solves t15071 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15071

namespace W113Vega13.C00.N15074
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15074
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15074.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x97f715db70fd0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,0xf709a7a7b16bc,0x210010001111,[.raw 2 0x3df7f55 8 0x13a020138020c04]⟩,⟨2,0x2a1e23fa23408,0x110020001111,[.raw 2 0x35fff55 35 0x13a0201af381933192f192e192c01c82b01280127032602ac240a203c195a1802de1b]⟩,⟨2,0x7edeba55fcb18,0x110101000112,[.raw 2 0x35ddfd7 8 0x139020133020304]⟩,⟨2,0x521649fac4228,0x110101021001,[.raw 2 0x35ddf7d 25 0x13202283719310a2f142c02210220081a0218021404113715]⟩,⟨2,0xb4c7e1b1fa04,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0xba763185b0814,0x1001020111001,[.raw 2 0x1f7f57d 30 0x13302030408812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x9ee54f2ce418,0x1010010201111,[.raw 2 0x1df7f55 12 0x13102240223020308013802]⟩,⟨2,0x1eb95379b73a8,0x102101110000,[.raw 2 0x37dd5ff 8 0x138020131020304]⟩,⟨2,0x9810a0984af94,0x110001020011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15074.length) := [(0x5ed212c7dbf0f0,2,46),(0x160930b611f584,3,47),(0x3f9385b25ef3c,3,51),(0x2bd58b681ca418,12,17),(0x19f6f33d60f70c,12,53),(0x131c29861e4f4,13,58),(0x10be1a254e1034,14,55),(0x793fb087c6f70,17,49),(0x179b9ac2f37b8,17,55),(0x6c7003a3463a0,18,18),(0x28956a6c83af38,18,55),(0x72837e316b094,18,56),(0x8ba9e98d724a0,19,49),(0x8cfb4811ddf18,19,53),(0x1fe9b4db16b2c,19,55),(0x105b395473a412,19,57),(0xcdb5da329a84,20,43),(0x64298ae7428c4,20,47),(0x594f8d8cbbd10,21,36),(0x4d761292c0a950,22,34),(0x1db71139079d00,22,36),(0x1e6bae5dc7ae1c,22,43),(0x5cf12a766b168,22,46),(0x4eb2e867387dd0,22,47),(0x1a0c0b190bef88,22,51),(0x6005216363490,23,34),(0x9f7f2a4f594,24,39),(0x641506f835d7c,24,49),(0x4ac673b0a8180,25,55),(0x59482beea43ec,26,46),(0x119f96810cdde8,26,47),(0x15c8339b2ab834,26,49),(0x72f2627ff14a4,26,55),(0x25405e549c320,27,58),(0x64bd57e8886a0,28,34),(0x52cfa060f7f08,28,43),(0x218287cfd986e0,29,35),(0x105cb0722a75a8,29,43),(0x164e9180a131e8,29,51),(0x76b5a2cd6c43e,29,57),(0x95639829c9c60,29,58),(0x1ccea513ed18d8,31,36),(0x289422907fcc1c,31,47),(0x294cc022328838,33,34),(0x982599308a458,33,49),(0x67c9adf2dcf4c,34,43),(0x80de4677bc7510,34,48),(0x43e47bb94cb0a0,34,50),(0x380737e73970e8,35,46),(0x65b5a492757658,35,55),(0x4fc678e1d48774,36,43),(0xc6228ff310d44,36,50),(0x637c1d1b223c20,36,51),(0x70fb62ce8316,39,48),(0xb583607c3e24,39,56),(0x1fb7e558f0464,39,57),(0xe57f127b7736,40,58),(0x260cc50a9e15e0,43,43),(0x5fd7ea9af2587a,43,50),(0x2de854d68a6682,43,51),(0x109d2d77e7eda0,44,46),(0x2a4e450cb17776,44,55),(0x6f8ae223a5baea,46,48),(0x4fc26173d4a5d,46,57),(0x20dee80d9f2d70,46,58),(0x501605dd0b059c,47,48),(0xfd9e3181689e4,47,58),(0xd2353d8b08d6a,48,56),(0xee3f801798d26,49,49),(0x70f74ab4cbb373,49,57),(0x2b734aef5f617a,50,50),(0x11492c8d50f9c4,51,53),(0x551e72befdd9d8,51,58),(0x1db7c03a82aa08,53,53),(0x116c8ab6f6b206,53,55),(0x3888f5df69e1a,54,57),(0x5997b1c281dde,54,58),(0x1f32a6abc4ff6a,55,57),(0x6016f7671ac450,56,57),(0x2d135585c8a12,56,58),(0x50ab2185572cb6,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15074 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15074

namespace W113Vega13.C00.N15075
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15075
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15075.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4b7b6b19d664,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d02013a020304]⟩,⟨2,0x23fd1a9206c8,0x110101000112,[.raw 2 0x35ddfd7 8 0x139020133020304]⟩,⟨2,0x1d248e20d63a,0x1001020110001,[.raw 2 0x1f7f5fd 29 0x1330214371434322f142e01270a240821221f021d0a18081414037319]⟩,⟨2,0x109535605640,0x1001020111001,[.raw 2 0x1f7f57d 30 0x13302030408812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x81d33031c51a,0x120101011001,[.raw 2 0x37ddd7d 14 0x13202013a0131012f022202030a]⟩,⟨2,0x21ae61b34c80,0x1001010111002,[.raw 2 0x1f7757f 8 0x133020304013902]⟩,⟨2,0x66b88557ed0,0x110210001111,[.raw 2 0x35f7f55 8 0x136020304013a02]⟩,⟨2,0x22345c387316,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,0x1ee630b55028,0x1010010201111,[.raw 2 0x1df7f55 12 0x13102240223020308013802]⟩,⟨2,0x12adcb913ca,0x1012010001111,[.raw 2 0x1df7f55 8 0x131020304013802]⟩,⟨2,0x309f53974362,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13a020304012d02]⟩,⟨2,0x12e02181b44,0x1010210001111,[.raw 2 0x1df7f55 10 0x1310224020306013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15075.length) := [(0x230fb6968f212,0,55),(0x102db8eab3c820,3,34),(0x3d01eec1e3032,3,46),(0x7dea37815a228,3,55),(0x192ab9fcd5260,11,17),(0x485e075e5e04,11,26),(0x9ce8e7519aec,11,44),(0x15411f62ac8b4,11,49),(0x1a05ad814a2f6,11,57),(0x56b1e1a594c2,11,58),(0x2b0c91d16398,12,18),(0xeefce1a985bc,12,34),(0x27f19d9abec2,14,49),(0x18501b654ef0,16,24),(0x4067e6e83440,16,34),(0x34b56e13f044,16,49),(0x3421269f5ad0,18,46),(0x1addac956f60,18,49),(0xc9b774f7134,18,51),(0xd60887ec50fc,18,53),(0xd9fbb31afea8,18,55),(0x2f179d068590,20,47),(0xb7d684ddcf08,22,34),(0x4336ea5acefe,22,47),(0xb65783c01a52,22,54),(0x143dcd2b577c,24,34),(0x55b8c4501540,24,36),(0xfd863f76da4,24,47),(0xb284992154b4,24,53),(0x9aaa8da3a854,24,54),(0x8cf8db21d6b0,26,46),(0xade8c81fa46e,26,49),(0x8af068b41282,26,53),(0x54df93eb5ba,26,54),(0x3e4e17fd91e,26,55),(0x39017026d0f4,27,47),(0x29040ffcc448,29,36),(0x329867ae7766,29,47),(0x8ff3bfaf574c,29,51),(0x116245ac9fc8,31,34),(0xb0eb3e730dea,31,47),(0x142b7429d200,31,51),(0xd1c5c1d915f8,31,54),(0x365d5108c5b6,32,54),(0x28774d299db0,34,39),(0x3dd8c8b8ab382,34,43),(0x1cc692d9a646,34,46),(0x398d25b34c8c,35,55),(0x9f56b1609af8,36,36),(0xcebe9cfb0110,36,53),(0x7e9ae2c0f5c0,36,55),(0x139182afd049a,36,58),(0xcec495fa7,39,39),(0x8cc0cc62d94,39,51),(0x10f4ebf40682,39,58),(0x1c99d55f5e2d2,43,43),(0x10785092ac871,43,47),(0x650fa7047d12,44,53),(0x9d4b03e16ed2,44,54),(0x165153981cd10,44,55),(0x2c3bf52283700,46,48),(0x7ed443dcb6bc,46,58),(0xe2acadd1d15b,47,49),(0xd359840238fa,47,54),(0xb601323aa8c9,47,57),(0x3e856f85268,48,49),(0x168664c6608bb,48,55),(0x2ec47f5e9c1c3,49,57),(0x156b1f014f9ed,50,50),(0x209e1b1c3ff93,51,51),(0x1b5b6f8201e8d,51,53),(0x6e3e952d423f,51,54),(0x1df461d27f49,51,56),(0x1bed30963bb12,53,53),(0x2223d9f182175,53,54),(0x5756d0b2c9be,53,57),(0x1a2e81d1236e,56,56),(0x25ee07432d489,56,57),(0x80bbf6e1c327,56,58),(0xbbd84a4f482a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t15075 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15075

namespace W113Vega13.C00.N15076
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15076
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15076.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,9359,0x110101002111,[.raw 2 0x35ddfd5 6 0x13002013902]⟩,⟨2,43905,0x110121000111,[.raw 2 0x35ddfd5 21 0x1e36192f052c052b012a0a21021f0a173c11013902]⟩,⟨2,88275,0x110101021001,[.raw 2 0x35ddf7d 25 0x13202283719310a2f142c02210220081a0218021404113715]⟩,⟨2,45299,0x1001020111001,[.raw 2 0x1f7f57d 32 0x139013301300608812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,21054,0x1012010001111,[.raw 2 0x1df7f55 10 0x1390131013006013802]⟩,⟨2,28113,0x1001010112000,[.raw 2 0x1f775ff 6 0x13902013002]⟩,⟨2,40116,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013102]⟩,⟨2,0x246df,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,15926,0x1001010121100,[.raw 2 0x1f7775f 17 0x1390202041e3501293c240a210c1d550b]⟩,⟨2,58652,0x101101210000,[.raw 2 0x375ddff 14 0x13802013901310130022402230a]⟩,⟨2,33839,0x100101111200,[.raw 2 0x37dd57f 10 0x1390130012c06013102]⟩,⟨2,0x279a0,0x110101020011,[.raw 2 0x35ddff5 17 0x1e3501293c240a210c1d550b0139020204]⟩,⟨2,29355,0x110120001111,[.raw 2 0x35dff55 14 0x13901360130060139012c012b06]⟩,⟨2,93830,0x1010010201111,[.raw 2 0x1df7f55 14 0x13901310130022402230a013802]⟩,⟨2,69266,0x1001120111001,[.raw 2 0x1f5f57d 25 0xa390536053305300a24021d02180217021602120f15012f02]⟩,⟨2,76476,0x1001120111000,[.raw 2 0x1f5f57f 25 0x233905380536052b1e24021f041d0618041404122815012d02]⟩,⟨2,35113,0x1010210001111,[.raw 2 0x1df7f55 12 0x13901310130022408013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15076.length) := [(3483,0,0),(5798,0,1),(6345,0,2),(6734,0,3),(7174,0,4),(6206,0,5),(6101,0,6),(6275,0,7),(7220,0,8),(6793,0,9),(6732,0,10),(6620,0,11),(6558,0,12),(0x87eb2,0,47),(0xb2a99,0,53),(0x14339b,0,57),(3768,1,1),(6829,1,2),(6420,1,3),(6628,1,4),(7062,1,5),(6771,1,6),(6285,1,7),(6384,1,8),(6403,1,9),(6672,1,10),(6248,1,11),(6018,1,12),(3404,2,2),(6839,2,3),(6467,2,4),(6734,2,5),(6289,2,6),(6592,2,7),(6309,2,8),(6506,2,9),(7253,2,10),(5991,2,11),(6344,2,12),(0x129502,2,57),(3461,3,3),(7310,3,4),(6361,3,5),(5956,3,6),(6155,3,7),(6678,3,8),(6453,3,9),(6566,3,10),(6536,3,11),(6707,3,12),(0x6968ec,3,34),(0x2e49cc,3,57),(3506,4,4),(6870,4,5),(5973,4,6),(5817,4,7),(6659,4,8),(6346,4,9),(7024,4,10),(5884,4,11),(6704,4,12),(3342,5,5),(6804,5,6),(6252,5,7),(6731,5,8),(6448,5,9),(5798,5,10),(7068,5,11),(6655,5,12),(3736,6,6),(6901,6,7),(6733,6,8),(6796,6,9),(6251,6,10),(6891,6,11),(6264,6,12),(3960,7,7),(5967,7,8),(6668,7,9),(6961,7,10),(6755,7,11),(6349,7,12),(3607,8,8),(6694,8,9),(6127,8,10),(6732,8,11),(7035,8,12),(3356,9,9),(6396,9,10),(6801,9,11),(6829,9,12),(2791,10,10),(7652,10,11),(7573,10,12),(2835,11,11),(5769,11,12),(0x4553a,11,57),(2906,12,12),(0x37c5e,12,18),(0x63621,12,25),(0x57e38,12,26),(0x5fdca,12,55),(0x4a1c9,18,53),(87165,18,55),(0x5ae72,20,36),(0x2cea1,22,36),(7531,22,47),(0x106cf2,22,49),(0x70a23,22,53),(0x3e50d,24,36),(2515,24,39),(74100,24,46),(1412,26,39),(72104,26,46),(0x293d0,26,47),(0x3e889,29,34),(35863,29,44),(41653,29,46),(41896,29,51),(0x31925,29,53),(0xa576e,31,34),(0x620c5,31,43),(0x883fd,31,46),(69451,31,49),(0x57f7f,32,36),(0x7260f,33,36),(0x4053ae,34,36),(0xa3791,34,47),(0x198fe0,34,48),(0x154797,34,53),(0xbfaca,35,49),(0x1840e1,35,54),(0x12d730,35,57),(0x38975,36,36),(0x2eda1,36,46),(0x22cce9,36,48),(0x270115,36,49),(0x12c41b,36,50),(0x2166f0,36,57),(15066,39,44),(0x120792,43,53),(0x411b5,43,54),(0x992ad,44,55),(0x323f8,44,57),(0xd1e07,46,48),(0x52afb,46,52),(14380,46,56),(0x294724,47,48),(0x69b09,47,49),(9364,47,54),(0xa0f38,48,53),(0x1b761,49,51),(0x9c050,49,53),(31441,50,53),(0x4576e,51,55),(77681,53,53),(0x33c55,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(921,![2,9,15,-4,11,-16,0,4,-8,-6,-40,36,31]),(656,![11,-40,-6,-6,3,-23,-6,13,15,14,7,10,2]),(969,![13,-3,17,28,32,-11,-40,-20,-8,-10,14,-13,11]),(107,![2,-5,-4,8,-8,-1,-8,40,-35,-22,7,4,-6]),(1352,![22,4,-40,-11,28,-4,15,-15,-15,-10,1,7,-7]),(47476,![0,0,3,0,2,-2,3,-1,-1,0,-4,1,4]),(237,![22,40,-3,20,-24,31,8,-6,-28,-20,-1,-19,19]),(553,![25,-8,-17,14,22,15,-6,-40,33,-3,-12,-4,4])]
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
theorem conclusion : AffineWireTree.Solves t15076 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15076

namespace W113Vega13.C00.N15079
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15079
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15079.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x27721d7d72cbbbf3a,0x1001010102110,[.raw 2 0x1f777d7 6 0x13802013202]⟩,⟨2,0x18932a0b20b888110,0x1001010101120,[.raw 2 0x1f7775f 15 0x138021e3501293c240a210c1d550b]⟩,⟨2,0x2159cafadaf60e614,0x1001020111001,[.raw 2 0x1f7f57d 32 0x138013301320608812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x3e643f92177b4857e,0x1001102111000,[.raw 2 0x1f5f57f 19 0xa360a24011d011b0118011401120a0f012d02]⟩,⟨2,0x1139f55508986d181,0x1001010110002,[.raw 2 0x1f775ff 6 0x13302013002]⟩,⟨2,0x13a30011c0fb7978d,0x1001010120001,[.raw 2 0x1f777fd 17 0x133020536052f0421021d021802100a0d]⟩,⟨2,0x78503b5a927c0bc8,0x1001120111001,[.raw 2 0x1f5f57d 23 0xa380f330a320a24021f021d0218021402120f13012f02]⟩,⟨2,0x272054bdf771cbb88,0x110012000111,[.raw 2 0x35f7fd5 19 0x12d020a360a24011d011b0118011401120a0f]⟩,⟨2,0x18dbd1bb57336c6b0,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,0x2f32b3f7305fc582,0x1021010000111,[.raw 2 0x1f77fd5 27 0x131022336143519342332232f01283c2446220a20021d0a145517]⟩,⟨2,0x341573872592834db,0x110101010021,[.raw 2 0x35dddfd 15 0x1e3501293c240a210c1d550b013802]⟩,⟨2,0xcebbd6447f63980b,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013802]⟩,⟨2,0x1c2d297088c883ca6,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1310201380132012c06]⟩,⟨2,0x5d00991679512d4e,0x1001110121100,[.raw 2 0x1f5775f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x9a075215529742b0,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380132012c06]⟩,⟨2,0x2dc006c2515c1ab8,0x2110110000111,[.raw 2 0x35d7fd5 10 0x1310224020b06013602]⟩,⟨2,0x1c43d0c22060668c,0x110101201110,[.raw 2 0x35ddf57 27 0x233614353c300a2f192c01270a2446220a1e021d0a145517013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15079.length) := [(0x7079bbece0d71a428,11,17),(0x263ec94044ce3d2a8,11,26),(0x6fff61e52d543d17a,11,44),(0x1a21ec46f11ffa5a26,11,55),(0x35459e4857e81f030,13,51),(0x5fe78ec5f508fdbda,14,49),(0x1952cfeea44695df7,14,51),(0x2346cc1c109b3abf4,16,24),(0x166646c76f773f6b2,16,49),(0x1436d0eb09b5d1789,16,56),(0x1c74d17204dd39bd2,17,44),(0x104dea786407314e18,17,53),(0x2dd0131af69876704,17,56),(0x6e140fd1fb3a31f0,18,19),(0x130a7f12ce438a2a4,18,24),(0x2b85393b011c3b2f0,18,29),(0xc61f13e1b3e4afbf4,18,46),(0x5f8d22405724ba354,18,51),(0x85e921b4e3c88cb12,18,56),(0x1163584ef1034da5c,19,55),(0x5125d65520f6c335c,19,56),(0x431777e4dc01cb4,20,54),(0x28dbde47b8b737fec,21,51),(0x70ffeadcaa8f1dd90,22,34),(0x5709b48665ac6db84,24,35),(0xbd6ac30c47f2931e8,24,36),(0x1626a670e7390f28,24,42),(0x569e6075bcdae28d0,24,44),(0x22d5614ba1f187860,24,45),(0xb4beba14d243f9da,24,48),(0x57ede6ce44a81112e,24,54),(0x7738035b53c1f0dc0,24,55),(0x2e5a80e266e5b290c,25,51),(0xc694d995d84622b2,26,36),(0x9911fd00e33c63542,26,46),(0x5fae692aa6df64c62,26,49),(0x4abe862fe23fcf14e,26,51),(0x69f78e01b341cbb98,26,53),(0x7f8259146d8383a30,26,56),(0x25d9e495f4c93074,27,27),(0x1100ea1619fcf64d98,27,47),(0xa7a04135efc4ad435,27,51),(0xb2a4099c623c37938,28,36),(0x17b9a6a148118fb0c,28,47),(0x75a8b6784c0c03c32,28,51),(0x4052f27eed7c2fdf4,29,29),(0x9aceca4d1daf96ed0,29,36),(0x3ac30c710edbe9d4,29,42),(0x731a55ccba7596fc,29,44),(0xb1a5d788f041972f4,29,55),(0x3749b379fb23f8dc8,31,34),(0xa9f24ccb002b0b81c,31,36),(0x3fe1de553ea82180e,31,49),(0x15d6b276658a5d42e2,33,36),(0x400df8ec53c040118,33,46),(0x22acfdc48e369301b,33,51),(0x191cec25beeb42762,34,38),(0x164cee8ecc3732308,34,39),(0x199a4f760ba39ed22,36,38),(0x5a935490b7a66d3e,36,40),(0x9f158b2eb430721,39,39),(0x14b28a28e84cc68e6,39,54),(0x54a88b71f539dfd3,40,43),(0x61e1bded3e2f7380,40,50),(0x528d90351e457bf30,44,46),(0x4cee4fadde1a14b41,45,49),(0x9476fa63406be3755,46,48),(0x746b8dc0d430d9ee9,46,55),(0x18d05d10c4d838129e,47,48),(0xc485beb1acdcce9c0,47,49),(0x3622d9b431efbe4b7,47,50),(0x351acf747c750d437,53,53),(0x23be0547cf8ff4dfc,54,54),(0x1121d6ad3375667f1f,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t15079 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15079

namespace W113Vega13.C00.N15080
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15080
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15080.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2e49ead6106344,0x1001010121110,[.raw 2 0x1f77757 17 0x536052f021d041a021802100a0d013802]⟩,⟨2,0x3aacef0a13ff48,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013302]⟩,⟨2,0x1b7c5c8c693162,0x1001010110002,[.raw 2 0x1f775ff 6 0x13302013002]⟩,⟨2,0xd7a4017f33ef8,0x1001020110001,[.raw 2 0x1f7f5fd 19 0x1330205340a2f052e061f021802140a01140f]⟩,⟨2,0x2bc85fcf944d0a,0x1001102111000,[.raw 2 0x1f5f57f 19 0xa360a24011d011b0118011401120a0f012d02]⟩,⟨2,0x8349703fa7f86a,0x110012000111,[.raw 2 0x35f7fd5 19 0x12d020a360a24011d011b0118011401120a0f]⟩,⟨2,0xac81dc80fbc666,0x120101010001,[.raw 2 0x37dddfd 17 0x138020536052f021d0218041602100a0d]⟩,⟨2,0x5af7b86fafcbdc,0x1001020111001,[.raw 2 0x1f7f57d 30 0x13302030408812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x3d5a8f0a0b0aaa,0x101101210001,[.raw 2 0x375ddfd 20 0x138013701340601360131012f0224022202030c]⟩,⟨2,0x175efc69bab982,0x121101010001,[.raw 2 0x375ddfd 20 0x138013401310601360131012f0224022202030c]⟩,⟨2,0x1bec0d523414c8,0x121101011001,[.raw 2 0x375dd7d 18 0x134013201310601360131012f022402220a]⟩,⟨2,0x38e5ea5a34577a,0x1001110121100,[.raw 2 0x1f5775f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0xe4b82eff46534,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,0x24cba3a8b52624,0x110110201110,[.raw 2 0x35d7f57 25 0x5350534052f1422041f0218021402100f1101380137013606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15080.length) := [(0x38066f5aeaeacac,3,56),(0x2b1602a568e84d0,11,17),(0x7364555a2a1d7c,11,26),(0x4e51070277893bc,11,33),(0x11936c40f80e41c,11,44),(0x505922c9276da8,11,49),(0x36907fe3168602a,11,53),(0x59340b86ee73a56,11,55),(0xf01dd6cecf5e0,14,34),(0x40b19dc3d57dfe,14,49),(0xddedac362730c2,14,51),(0x150ef6e6ab64d0,15,34),(0x100e964e29964c,16,24),(0xf7952221bcfc48,16,34),(0xf80cdee508f448,16,36),(0x98c3fc9226f8b8,16,49),(0xad23db5a046b98,17,36),(0x623fe27a8b6aec,18,46),(0x4290131aa36ec0,18,47),(0x38498ecc1939b2,18,49),(0xda1c17ad80d246,18,51),(0x1955639609f8e00,18,53),(0x6b8693ec1830ea,18,54),(0xae39fde8d5f1d2,19,54),(0x3925122d2ba474,19,55),(0x80d964fbe00f46,22,47),(0x31ab800e56dbbc,22,49),(0x53cdd5ca84e63c,24,34),(0x6f44fb41025fbc,24,36),(0xac7f1b44271cd6,24,44),(0x85a69404d945ee,24,47),(0xddbea8c24ac6c8,24,48),(0x60971c72566392,24,53),(0x70f214bda379f8,24,54),(0xb3dba5cc84e278,24,55),(0x2251eca43e69f8,26,49),(0x5a6703b08532f0,26,55),(0x20be20541f7c5c,27,47),(0x896dcebe0df6ea,28,51),(0x4e974d0c654f48,29,29),(0x66c83e6543f3c8,29,44),(0xe4f9fd2df13a7e,29,47),(0x72e392b77ba9b2,29,53),(0x14fffb38bb4314e,29,54),(0x25ff35ee81bb20e,29,55),(0x1e53ccb48c2740a,29,56),(0x9a51f00cd04ee8,31,34),(0x947829b7c60,31,39),(0x20a79a359322d1e,31,47),(0x436ae9795bef1c,31,49),(0x15993ff6ac8780c,33,36),(0x9059c956db2bd0,33,46),(0x337243ebe9abe0,34,39),(0x13f680454f6edb0,34,46),(0x161a4160f527ae8,36,52),(0x1daf5068bb109d2,36,54),(0x27deece7fae5b,39,39),(0x19227b22c9d2,39,42),(0x11b9f40ce6b489,39,54),(0x1a41b8a12c44ac,39,56),(0x3a81231000192,40,51),(0x7c245e7255e364,43,54),(0x19897b4eb30735d,45,49),(0xb29f7d7697fd1f,45,51),(0x10ba4c890def35,46,46),(0x10f97481342c73e,46,48),(0x9660ffb432de70,46,50),(0x5fe17be9cb701c1,47,55),(0x2eced3d4ac0b9d5,47,56),(0x5e8eeab1a9a356,49,53),(0xc57b73c843a43b,50,51),(0x28207e534f9cfc2,51,51),(0x650a53d26a3629,51,52),(0x4cbddeb071f6d,51,53),(0x8daca33ee6c0d2,51,54),(0x1ea9e09d4add7e4,52,56),(0xec4615573fb09d,54,55),(0x2aa2748c51f0b3,55,55)]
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
theorem conclusion : AffineWireTree.Solves t15080 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15080

namespace W113Vega13.C00.N15082
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15082
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15082.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x5a55649b1268401d0,0x1001120111000,[.raw 2 0x1f5f57f 23 0xa380a370a330a24011d011b0118011401120a13012d02]⟩,⟨2,0xb9d9406171173954,0x1001010201110,[.raw 2 0x1f77f57 12 0x138020132012c012b022208]⟩,⟨2,0x431e75257fcf7623de,0x1001010102110,[.raw 2 0x1f777d7 6 0x13802013202]⟩,⟨2,0x5716c3be6931870534,0x1001010101120,[.raw 2 0x1f7775f 15 0x138021e3501293c240a210c1d550b]⟩,⟨2,0x1635d77bdfd8ccfcde,0x1001010121000,[.raw 2 0x1f7777f 24 0x138013701330605355531552c03290a244021021d01aa0f]⟩,⟨2,0x3c9480fd8e7a247964,0x1001020111000,[.raw 2 0x1f7f57f 25 0x13801370133063c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1b294c5f095311c27a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,0x1a927b7e901bbd4b46,0x2011010000111,[.raw 2 0x3d77fd5 10 0x1310201360224020b06]⟩,⟨2,0x6c1bc18c7aeffdd4ce,0x110012000111,[.raw 2 0x35f7fd5 19 0x12d020a360a24011d011b0118011401120a0f]⟩,⟨2,0x34e4ebd92d6b86b9c,0x1021010000111,[.raw 2 0x1f77fd5 30 0x131025a373236193501290128322464221a20141e101c0619061001cd19]⟩,⟨2,0x8527143bc20c11db0c,0x1001102111000,[.raw 2 0x1f5f57f 19 0xa360a24011d011b0118011401120a0f012d02]⟩,⟨2,0x1dd386d0f6b0922bac,0x110101002111,[.raw 2 0x35ddfd5 10 0x1300201380137013306]⟩,⟨2,0xd065000947dcbd7c8,0x101101211001,[.raw 2 0x375dd7d 18 0x134013301300601360131012f022402220a]⟩,⟨2,0x4c42a1c0cd0093df46,0x1001010110002,[.raw 2 0x1f775ff 6 0x13302013002]⟩,⟨2,0xbf3cc4dc785851df6,0x101102111000,[.raw 2 0x375f57f 12 0x1340201360131012d022408]⟩,⟨2,0x3871485b9680849de2,0x110101010021,[.raw 2 0x35dddfd 15 0x1e3501293c240a210c1d550b013802]⟩,⟨2,0x1bad48dc1cc752fe0a,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1310201380132012c06]⟩,⟨2,0x286704da7dcb4c8abc,0x110101020011,[.raw 2 0x35ddff5 21 0x1e3501293c240a210c1d550b013801370133020208]⟩,⟨2,0x84a8de94f955c5fe,0x1020010100110,[.raw 2 0x1ff77d7 18 0x1360131012f022402220a01340132013106]⟩,⟨2,0x32c4a1807799abd2de,0x121101011001,[.raw 2 0x375dd7d 18 0x134013201310601360131012f022402220a]⟩,⟨2,0x113f789d5e61944c8,0x110110200110,[.raw 2 0x35d7fd7 33 0x3db2f042a012703f42409b022281e5a1d321b5a18281005bc1501360133013006]⟩,⟨2,0x11b571486353451e74,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201380132012c06]⟩,⟨2,0x28b7405f45150fd67c,0x110101201110,[.raw 2 0x35ddf57 27 0x233614353c300a2f192c01270a2446220a1e021d0a145517013302]⟩,⟨2,0x5e5a41ad98e6cb1c,0x120101111000,[.raw 2 0x37dd57f 30 0x5a373236193501290128322464221a20141e101c0619061001cd19013102]⟩,⟨2,0xbba7a3408e6da92b6,0x1010120001110,[.raw 2 0x1ddff57 16 0x1380137013102240801340133012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15082.length) := [(0xac7ab625afcfcafd0,11,14),(0x12d7edb24b479870688,11,17),(0xce0d2489b3eeeb4494,11,26),(0x8743b36452b8237c54,12,26),(0xf96b5de66c690af4b8,13,49),(0x137c49fa085abf76fc,13,53),(0x18cc611d5e90a46fe4,14,14),(0xfb8c5fcceb37a3cd2,14,51),(0x1baf0ddc7650883710,16,16),(0x21b70efc85c31abc218,16,48),(0x14e75e47a2631cd729e,16,56),(0x5bd9bfa20082c3488e,17,44),(0x13d426dd6cd53b2c268,17,46),(0x1d5fc3820c3af86bede,17,53),(0x16f1bff5a0b5f5cd6d6,17,56),(0x8ed3886da54a94320,18,19),(0x18d2b2960663591a2b0,18,51),(0x96bf6d925a3cc38344,18,54),(0x4198d177607ec8da,18,56),(0x1b8ce520906b23699c,19,19),(0x16109651447a1bcf48,19,29),(0x1470afcf980c1726b0,19,53),(0x1a607d52e9f2feb740,19,56),(0x7fa399ebf495ac6380,21,34),(0xe2e192ce79a27f05c,22,34),(0x3938cdee3c76fd78,22,42),(0xf10f5b1586a1c6bb7a,22,51),(0xd2efbc6f7c2e6bc4cc,24,44),(0x46e8d98c6e17ea29ee,25,49),(0x6dd80f0c5451f2dbc,26,46),(0xe427ebf43ae51ccac0,26,51),(0x9557faf02506607238,26,53),(0x12f4e5fd1d7e04b20e,27,42),(0x2871b075d7e7c5879c0,27,47),(0x1c18c6892ec87baf2c,28,36),(0xd1c2454768975a3504,28,51),(0x1b336e5464e95a046,28,54),(0x508214fd12972d50e4,29,29),(0xb29d6c9cf7d737072,29,42),(0x5dda5f9ff0c0496aea,29,44),(0x61d45114c99939dbfa,29,53),(0xee9b38d68c2fb13776,29,54),(0x90bccfc4c06896ccc8,30,49),(0x115b853360af1720c,31,36),(0xcf0f56f5e30c2a90,31,42),(0xa2a1bf5b7739c9f44,31,51),(0x14354f2b36ecdc7fbc0,31,55),(0x8bc4697226096eb6e8,32,36),(0xdb4f056ae7599bef98,33,36),(0xf0e743bec22daea4d2,33,46),(0x5ca2ac704adcdb5108,33,47),(0x72739b740b5ab215a0,33,53),(0x63b3a31de5ed08d33c,34,38),(0x278e9a928097f632cc,34,39),(0x4b53bcad646d99c16,34,42),(0x342d4f5fbcb3f5ffd4,36,38),(0x31903081c4a28f573e,36,39),(0x38ab0c2a651376ec64,36,40),(0x327a15c2e9b68f78ff,39,51),(0x572a5dc4588b9889dd,39,54),(0xac6446b87ef5becce,40,51),(0x5eea6981f1dbb8ab3,40,54),(0x19156e4762741aacd8,40,55),(0x6d318894510bbbc89,42,43),(0x1e9e890fe9851a7083,42,55),(0x1264b8ef7659c1204d,42,56),(0x9c1aca9943c4665ee0,47,49)]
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
theorem conclusion : AffineWireTree.Solves t15082 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15082

namespace W113Vega13.C00.N15083
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15083
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15083.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,59247,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013302]⟩,⟨2,0x2bc7a,0x120101010001,[.raw 2 0x37dddfd 17 0x138020536052f021d0218041602100a0d]⟩,⟨2,33493,0x110101020001,[.raw 2 0x35ddffd 17 0x138020536052f021d041a021802100a0d]⟩,⟨2,0x32e02,0x1001102111000,[.raw 2 0x1f5f57f 19 0xa360a24011d011b0118011401120a0f012d02]⟩,⟨2,0x321e8,0x110012000111,[.raw 2 0x35f7fd5 19 0x12d020a360a24011d011b0118011401120a0f]⟩,⟨2,44007,0x1001020111001,[.raw 2 0x1f7f57d 30 0x13302030408812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,5156,0x1001120111001,[.raw 2 0x1f5f57d 21 0xf330a24021f021d02180214021214030f11012f02]⟩,⟨2,58413,0x1001110121100,[.raw 2 0x1f5775f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,70775,0x1001010121110,[.raw 2 0x1f77757 17 0x536052f021d041a021802100a0d013802]⟩,⟨2,93358,0x121101010001,[.raw 2 0x375ddfd 20 0x138013401310601360131012f0224022202030c]⟩,⟨2,13000,0x110110200110,[.raw 2 0x35d7fd7 33 0x3db2f042a012703f42409b022281e5a1d321b5a18281005bc1501360133013006]⟩,⟨2,29552,0x2110110000111,[.raw 2 0x35d7fd5 10 0x1310224020b06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15083.length) := [(17806,0,0),(35267,0,1),(34887,0,2),(35016,0,3),(35553,0,4),(35889,0,5),(35194,0,6),(35732,0,7),(35473,0,8),(35505,0,9),(34679,0,10),(34420,0,11),(35250,0,12),(18474,1,1),(35425,1,2),(34632,1,3),(35086,1,4),(34750,1,5),(36771,1,6),(34612,1,7),(36032,1,8),(35954,1,9),(34705,1,10),(34825,1,11),(34081,1,12),(0xb5214,1,18),(0x2f375,1,19),(0x3f6ad,1,44),(0x8fe00,1,49),(17765,2,2),(35147,2,3),(34614,2,4),(34821,2,5),(35884,2,6),(35543,2,7),(35505,2,8),(35525,2,9),(35950,2,10),(35615,2,11),(33915,2,12),(17795,3,3),(34749,3,4),(35294,3,5),(35137,3,6),(35366,3,7),(35180,3,8),(35282,3,9),(36309,3,10),(35776,3,11),(35482,3,12),(0x447b88,3,36),(48257,3,44),(0x63638,3,49),(0x926b0,3,51),(0x1765a9,3,53),(17645,4,4),(36055,4,5),(35230,4,6),(36177,4,7),(35583,4,8),(35645,4,9),(34806,4,10),(34093,4,11),(34787,4,12),(18122,5,5),(34414,5,6),(35712,5,7),(35149,5,8),(35128,5,9),(34480,5,10),(34634,5,11),(36460,5,12),(18194,6,6),(34287,6,7),(35583,6,8),(35542,6,9),(35135,6,10),(35715,6,11),(34833,6,12),(18216,7,7),(35016,7,8),(34900,7,9),(34557,7,10),(35228,7,11),(35050,7,12),(17663,8,8),(35418,8,9),(34748,8,10),(35238,8,11),(35463,8,12),(0x8c00d,8,34),(17675,9,9),(34772,9,10),(35272,9,11),(35405,9,12),(18469,10,10),(37051,10,11),(36045,10,12),(18175,11,11),(34590,11,12),(20246,11,19),(0x84c02,11,26),(0x145d9f,11,34),(0x2f7e23,11,44),(0x18105d,11,48),(0x31da39,11,49),(0xcffd5,11,53),(0x127965,11,54),(18581,12,12),(69252,16,18),(0x26fae,16,34),(0x3df57,16,48),(0x81422,18,34),(9688,18,47),(0x33c4d,18,51),(0x7dbbf,18,54),(0xc27e3,18,55),(86391,22,36),(0xa592f,24,34),(0x11b357,24,36),(0x2c76d,24,44),(0x5a1fa,24,47),(97780,24,53),(0xa5ad5,27,47),(57107,28,51),(35428,29,29),(7446,29,42),(0x54c04,29,44),(54458,29,47),(17702,29,49),(0x259d6,29,51),(0x3d8b4,29,53),(0x1b9e3,29,54),(0x614bb,29,56),(0x3ec98,31,34),(0xbd6e9,31,36),(0x2eea9,31,47),(0x44f79,31,49),(0x4aad73,34,36),(99744,34,39),(57764,34,42),(0x670e5,34,46),(0x3c869,34,48),(63674,34,49),(0xb15c7,34,55),(0xef7cc,36,36),(0x2b5e87,36,47),(0x4bcfe,36,48),(0x235c11,36,54),(0x1ac4d1,36,55),(555,39,44),(30830,39,49),(4885,39,53),(57684,39,54),(966,42,55),(0x97c38,47,49),(0x123ce8,48,51),(0xd45ef,48,55),(0x165161,49,51),(0x543fc,49,52),(25461,50,51),(0x16809d,51,51),(0x9df32,51,52),(0x10be06,51,53),(0x8594d,51,54),(0x279d5,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(386,![15,18,32,14,40,-18,-16,-18,-19,-19,-27,30,30]),(436,![11,40,4,-22,13,-4,22,-2,13,13,-39,-23,-28]),(967,![1,-14,19,2,9,-5,-17,37,-9,-9,-5,10,-40]),(220,![20,-25,-25,-6,25,40,-31,25,-2,-2,-33,-38,29])]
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
theorem conclusion : AffineWireTree.Solves t15083 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15083

namespace W113Vega13.C00.N15088
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15088.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1bb43221aa984f582,0x1001010100112,[.raw 2 0x1f777d7 10 0x1390137013306013202]⟩,⟨2,0x409353bea89abcbf6,0x1001010102110,[.raw 2 0x1f777d7 6 0x13902013202]⟩,⟨2,0x470098aa346c3cc8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,0x1f434b7558586c8aa,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013902]⟩,⟨2,0x7e0162d54fb773c4,0x110101011002,[.raw 2 0x35ddd7f 10 0x1320201390137013306]⟩,⟨2,0x2f4443779593d28a0,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1310201390132012c06]⟩,⟨2,0x8a7cf38ac67cd250,0x110121010001,[.raw 2 0x35dddfd 28 0x2933302f73202932f0429012802ac240a1d321b3218039013013902]⟩,⟨2,0x2fc2041f12878584,0x1001020111001,[.raw 2 0x1f7f57d 32 0x139013301320608812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x6c62ecb8a7be7062,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013302]⟩,⟨2,0x3289771239fa07152,0x1001020110001,[.raw 2 0x1f7f5fd 19 0x133020539052f052e041f021e021d02180f0f]⟩,⟨2,0x180314f0f14624642,0x110121001110,[.raw 2 0x35ddf57 19 0x539052f052e041f021e021d02180f0f013302]⟩,⟨2,0x104e5a67a8ec8885c,0x110101021110,[.raw 2 0x35ddf57 21 0x539052f052e04210220021d02180a010f11013302]⟩,⟨2,0x10a07f3c8a64dcd54,0x1001010111002,[.raw 2 0x1f7757f 10 0x1390133013206013702]⟩,⟨2,0x1ae3677b36d0b7d12,0x100102111100,[.raw 2 0x37df55f 10 0x1390132012c06012b02]⟩,⟨2,0x659340d45d0a2600,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1310224022306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15088.length) := [(0x665ffa2d9d48037f4,13,57),(0x30ff123389f5f3c64,14,29),(0xc77f9b05e40695060,14,36),(0x25ef90ab3e40c0b32,14,54),(0x69172fed08b6260d2,14,56),(0xffef295ee56ff62c,17,19),(0x24beb54be4536fe34,17,34),(0xea615eacfb89fd304,17,36),(0x487544f8b31f702ce,17,46),(0x3cee6f7655e4beb2c,17,54),(0xace3d15ced3bcfde0,17,57),(0x39f5aec974ad9e1d8,18,29),(0x9cc9536bbe376da4a,18,46),(0x22d05edb2d59db886,18,47),(0xee62af2b9d05d9f20,18,51),(0x8b720444fb7805ea,18,54),(0x1e26954307b333d54,19,29),(0x114875134e03767e,19,44),(0x18dc402b09762cdbe,19,46),(0x72c52edae00d28288,19,47),(0xaac433a9e8feda9ce,19,49),(0x811c142fb00ab9028,19,57),(0x1e6a5c4213f6340a4,22,47),(0x1721940243856f8f0,22,51),(0x2b8245a371b1b16d4,22,56),(0x37d4124d525af8bac,23,54),(0x80788578d069f2338,24,34),(0x172a13964a9865e50,24,36),(0x2bbc484419ca97be6,24,55),(0x10ec6c353bff0e7ca,24,56),(0x1e9a1834cbfddaa64,25,29),(0x8ebcddeb6a796cc5c,25,44),(0x4014919a921342e52,25,46),(0x6da63bd25b1d590ac,25,49),(0x82a48b38ff54e6886,25,51),(0x54aaf497e35748e56,26,46),(0x4a7e21b955ddc914,26,49),(0x1c10777a1b5c1186a,26,51),(0x3dd257fed0e3d1450,26,54),(0x4a291119bfaad91f4,26,56),(0xa6997e526131b8fc6,26,57),(0x6f8bcab07a2a24ef8,27,36),(0x43a0c16d889cf0b62,28,54),(0x1a1982c81ff93c8bc,29,29),(0x6f0828d16f1089b66,29,43),(0x38e79ed1ccb10910,29,47),(0xce73ae66767ff50b2,29,57),(0x9082a950413f85736,31,46),(0x4125e99eac3e63bda,31,50),(0x17f058c605b2b41de,31,54),(0xda0e9eb9a75da4ca4,32,35),(0xc93536a75abf07a48,32,36),(0x19c7739401d07a1e2,32,55),(0x4a72ff25f0015e3c,33,44),(0x5a46107936a4090ec,33,46),(0x378ed75520e47e386,33,51),(0x78364862429d11b14,33,54),(0x70c3c44819b385df0,33,55),(0x148e01ffa4c77929c,34,38),(0x2978fbf3dd207cf170,34,53),(0x10711290aff0b3759,39,47),(0x163191504492a4687,39,53),(0x31e759af48c369a9,39,54),(0xcaa543388c2a6651,40,43),(0xcde6735f097308b,40,47),(0xd21554ab8771ef7a,40,50),(0xcb44d69d8c88dd11,42,47),(0x8b922dc14de36dd2e,43,43),(0x13caee13fa0002775b,43,53),(0xdd6b1630d84ecfa2e,44,46),(0x5227669774ac6dbd,46,55),(0x147540b6cd4eed32c,48,51),(0x198e5d9fe6b6f2313,49,55),(0xa820345b86afea75c,49,56),(0x4491678e75b2f6a92,50,50),(0x91612f8ba6674d894,52,52),(0x691e5c995453eb233,57,57)]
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
theorem conclusion : AffineWireTree.Solves t15088 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15088

namespace W113Vega13.C00.N15089
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15089
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15089.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3b256,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013302]⟩,⟨2,41246,0x110101000112,[.raw 2 0x35ddfd7 8 0x137020133020304]⟩,⟨2,0x3f895,0x110201010001,[.raw 2 0x35fddfd 8 0x139020135020104]⟩,⟨2,84560,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,99693,0x1001210101110,[.raw 2 0x1f77757 8 0x135020104013902]⟩,⟨2,0x269c7,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1310224022306013402]⟩,⟨2,48670,0x1001020110001,[.raw 2 0x1f7f5fd 19 0x1330205340a2f052e061f021802140a01140f]⟩,⟨2,65172,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15089.length) := [(4639,0,0),(7949,0,1),(7807,0,2),(8749,0,3),(9259,0,4),(9081,0,5),(9898,0,6),(9679,0,7),(9188,0,8),(8787,0,9),(8667,0,10),(10248,0,11),(9246,0,12),(4760,1,1),(10627,1,2),(9321,1,3),(8755,1,4),(9659,1,5),(8755,1,6),(8144,1,7),(10185,1,8),(9402,1,9),(10059,1,10),(7660,1,11),(0x26b80d,1,12),(0xf3bd8,1,17),(0xca85d,1,24),(0x528b1,1,25),(0x13616b,1,35),(0x3d11ac,1,47),(0x3e8362,1,49),(0xaddbf,1,51),(0x1669fa,1,53),(5540,2,2),(9777,2,3),(9246,2,4),(9607,2,5),(8335,2,6),(8043,2,7),(9671,2,8),(9602,2,9),(9628,2,10),(7584,2,11),(8805,2,12),(4145,3,3),(9088,3,4),(9490,3,5),(8989,3,6),(9100,3,7),(9095,3,8),(9530,3,9),(8828,3,10),(8560,3,11),(9358,3,12),(0x78b49e,3,34),(0x26680,3,47),(0x53039,3,49),(0x1afe3,3,54),(4158,4,4),(9776,4,5),(8945,4,6),(8946,4,7),(9739,4,8),(8912,4,9),(10474,4,10),(7831,4,11),(8283,4,12),(4230,5,5),(8945,5,6),(8696,5,7),(8867,5,8),(9220,5,9),(8778,5,10),(9858,5,11),(9694,5,12),(4687,6,6),(9787,6,7),(8725,6,8),(9030,6,9),(8927,6,10),(9674,6,11),(9290,6,12),(4971,7,7),(9134,7,8),(9093,7,9),(8534,7,10),(10120,7,11),(9156,7,12),(4173,8,8),(9462,8,9),(8414,8,10),(9357,8,11),(9887,8,12),(4690,9,9),(9195,9,10),(8598,9,11),(8806,9,12),(4113,10,10),(10123,10,11),(10239,10,12),(4283,11,11),(8175,11,12),(4006,12,12),(20900,12,49),(0x5e8bb,14,36),(36641,17,36),(0x1aee4,17,54),(0x24ab1,18,29),(3110,18,34),(46609,18,36),(89868,18,46),(0x54184,19,47),(0x665a0,20,47),(62564,20,53),(0x1f8a5,20,55),(0x75407,22,56),(35524,23,47),(5071,24,39),(0x2146d,24,47),(0x42e39,24,54),(15715,25,29),(0xe0274,25,34),(0x49ffe,25,43),(0x6feaf,25,46),(0x1fa8d,26,46),(0x37f03,26,54),(0x224e2,27,47),(0xc2b63,29,35),(0x25463,29,43),(77740,29,47),(0x56874,29,53),(0x2f53c,29,54),(0x6bef7,29,55),(58481,31,47),(0x62460,32,54),(0x8ba94,32,56),(0x2946e,33,47),(0xda145,34,48),(0x2c6aa3,35,43),(0x227d9e,35,54),(0x5bca2,35,56),(0xb232d,36,48),(0x36a2b,36,53),(0x22dc6e,36,55),(0x5f88c,36,56),(22521,39,44),(12874,39,47),(26385,39,49),(0x18ed9,39,53),(0x3fce1,43,47),(0xf1311,43,49),(0xb191f,43,51),(0x4db0c,43,55),(0x7c376,43,57),(0x1e94ed,46,48),(0x1d607f,46,53),(0x28c56,46,54),(0x6b64f,46,55),(0x56ded,46,56),(0x65ddd,47,48),(0x2682f,48,49),(0x7eb3e,49,54),(0x16b10c,49,56),(0x60590,51,54),(0x21dc6,53,56),(0xf34ba,55,56),(0x4193a,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(208,![7,-20,-22,0,-33,32,6,10,18,-14,38,-40,-40]),(1081,![18,-26,-40,1,-8,-8,20,33,-6,-2,-21,28,0]),(1401,![3,-22,20,-8,-25,3,-6,-17,27,0,40,-31,-17]),(959,![29,-28,-40,-19,3,6,10,0,-9,-27,20,17,-4]),(2134,![24,20,11,-40,0,15,-19,5,-30,6,0,-26,16]),(106,![36,22,-1,40,-7,-20,-16,4,-13,-4,19,-1,-5])]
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
theorem conclusion : AffineWireTree.Solves t15089 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15089

namespace W113Vega13.C00.N15090
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15090
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15090.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1f3a75b,0x110101000112,[.raw 2 0x35ddfd7 8 0x137020133020304]⟩,⟨2,0xad94817,0x1021010100110,[.raw 2 0x1f777d7 14 0x1380131012f022202030a013202]⟩,⟨2,0x118d8d98,0x120101011001,[.raw 2 0x37ddd7d 14 0x1320201380131012f022202030a]⟩,⟨2,0x2fed105,0x1001020110001,[.raw 2 0x1f7f5fd 19 0x1330205340a2f052e061f021802140a01140f]⟩,⟨2,0x60a659c,0x1001010111002,[.raw 2 0x1f7757f 8 0x133020304013702]⟩,⟨2,0x21c13dd,0x110012001111,[.raw 2 0x35f7f55 8 0x12d020304013802]⟩,⟨2,0x4230f0d,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1310224022306013402]⟩,⟨2,0x9928387,0x110121001110,[.raw 2 0x35ddf57 19 0x5340a2f052e061f021802140a01140f013302]⟩,⟨2,0x3a48767,0x110010201111,[.raw 2 0x35f7f55 10 0x12d0222020306013802]⟩,⟨2,0xc0e87d,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15090.length) := [(0x7ebaf,0,0),(0xfdbe7,0,1),(0xfd913,0,2),(0xfd817,0,3),(0xfd7fd,0,4),(0xfdec8,0,5),(0xfdad5,0,6),(0xfd48c,0,7),(0xfd9d8,0,8),(0xfdb5b,0,9),(0xfd8d8,0,10),(0xfdc0a,0,11),(0xfd6b9,0,12),(0x7ec03,1,1),(0xfda6d,1,2),(0xfd9eb,1,3),(0xfdb55,1,4),(0xfd6f9,1,5),(0xfd6f1,1,6),(0xfdb9d,1,7),(0xfda0d,1,8),(0xfd6ab,1,9),(0xfda67,1,10),(0x4ef71148,1,11),(0xfd877,1,12),(0x4652123a,1,14),(0x1b727827,1,17),(0x227b4143,1,35),(0xa8273f5,1,44),(0x62b5dd5f,1,49),(0x16810f5e,1,50),(0x1908ce72,1,52),(0xf9892c7,1,55),(0x7eb98,2,2),(0xfd8e4,2,3),(0xfd792,2,4),(0xfdbf8,2,5),(0xfd9cf,2,6),(0xfd9c7,2,7),(0xfd60a,2,8),(0xfdcdd,2,9),(0xfd93d,2,10),(0xfdb96,2,11),(0xfdbe0,2,12),(0x35066ed,2,54),(0x7ebfa,3,3),(0xfd71e,3,4),(0xfd941,3,5),(0xfdd65,3,6),(0xfd9e9,3,7),(0xfd805,3,8),(0xfdb99,3,9),(0xfd7fc,3,10),(0xfd69b,3,11),(0xfddc8,3,12),(0x1dd54fba,3,24),(0x238616b,3,26),(0x14e79e36,3,29),(0x245d48d79,3,34),(0x76bf211b,3,46),(0x22e5442f,3,49),(0x7eb39,4,4),(0xfdc94,4,5),(0xfdcaf,4,6),(0xfd837,4,7),(0xfd65b,4,8),(0xfdd34,4,9),(0xfd879,4,10),(0xfd9bc,4,11),(0xfdc76,4,12),(0x7eac3,5,5),(0xfd45f,5,6),(0xfdda2,5,7),(0xfda0e,5,8),(0xfd38d,5,9),(0xfdbb0,5,10),(0xfd5b0,5,11),(0xfd773,5,12),(0x7eacd,6,6),(0xfdcef,6,7),(0xfdaf2,6,8),(0xfd73d,6,9),(0xfdadb,6,10),(0xfdb96,6,11),(0xfd860,6,12),(0x7e990,7,7),(0xfdd0b,7,8),(0xfdba0,7,9),(0xfd7ae,7,10),(0xfdc5d,7,11),(0xfd691,7,12),(0x7e968,8,8),(0xfde57,8,9),(0xfd91c,8,10),(0xfd9aa,8,11),(0xfe0b4,8,12),(0x7e9b7,9,9),(0xfda53,9,10),(0xfd5d7,9,11),(0xfd6a7,9,12),(0x7ec54,10,10),(0xfd8be,10,11),(0xfd997,10,12),(0x7e7fd,11,11),(0xfdc92,11,12),(0x1d76f9a7,11,24),(0x6a8ff3b9,11,36),(0x4f709374,11,49),(0x7e9b2,12,12),(0x8d7376f,12,34),(0x15a9da96,12,54),(0x1bdeed18,14,34),(0x3c0616c,16,47),(0x98f6b7,17,34),(0x10647ea7,17,54),(0x2434d96,18,29),(0x1b8a405d,18,47),(0x3d944c4,19,51),(0x128ebef,20,54),(0x332cc3f,21,47),(0x174c733,21,54),(0x1db999f1,22,54),(0x6ae488d,24,48),(0x72ec27c,26,34),(0x9a5f1e9,26,46),(0x4d0527d,29,36),(0xf0fc5f5,29,44),(0x26813639,29,48),(0xfd7bb8b,29,56),(0x7b1a3bb,30,47),(0x12ec8b1e,31,46),(0x17ff3954,31,47),(0x5165ed7,32,54),(0x43831af,33,46),(0x11fed391,33,54),(0x9db0a24c,34,35),(0x31f49036,34,43),(0x3d06355f,34,47),(0x9235d302,34,48),(0x526e32ed,34,49),(0x97ec155a,34,53),(0x834cae1,35,47),(0x30af7253,35,49),(0x80806d42,35,51),(0x111341cb,36,44),(0x176e66f,39,47),(0x77b231,39,49),(0x4b1dc72,39,53),(0x206cb39,39,56),(0x72b5af,40,47),(0x10c2c18,41,47),(0x25d1286,42,47),(0xcc667aa,43,47),(0x6857b36d,43,49),(0x232cba98,43,51),(0x2b58555c,43,56),(0x14b164c4,44,46),(0x47222d5d,46,48),(0x1d930ef4,46,52),(0xa249bbeb,47,48),(0x60828072,48,49),(0xac9be25,49,54),(0x3c3a6728,51,55),(0x1915462b,54,55),(0x4256368b,54,56),(0x1000a788,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x247fe5a,![2,3,4,0,4,-1,0,-3,-2,-2,-3,3,3]),(0xdaa5a,![20,-19,19,14,27,-37,-25,19,24,-40,10,-17,-21]),(0xfc613,![7,-4,-15,18,6,-4,-28,18,-18,12,11,40,1]),(0x337a1,![32,11,4,-31,-1,40,-29,-10,-19,-15,12,-8,-27]),(0x2637d,![23,-6,-7,-17,-8,-15,1,35,-34,2,2,-32,40])]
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
theorem conclusion : AffineWireTree.Solves t15090 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15090

namespace W113Vega13.C00.N15091
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15091
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15091.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xe66cead,0x110101021001,[.raw 2 0x35ddf7d 12 0x1320201370131012c020108]⟩,⟨2,0x6c88c3b,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1310224022306013402]⟩,⟨2,0x568bb76,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013302]⟩,⟨2,0x4d24dfe,0x1001020110001,[.raw 2 0x1f7f5fd 30 0x133026e37782f0a2e07275a2430214e1f041e1a1d04191e18041002bb19]⟩,⟨2,0x782d5ca,0x110101021011,[.raw 2 0x35ddf75 12 0x13202010401370131012c06]⟩,⟨2,0x132e375,0x1001020111000,[.raw 2 0x1f7f57f 19 0x137021931052d192c01290a24141f021b3c0f]⟩,⟨2,0x2006b92,0x1001010121000,[.raw 2 0x1f7777f 31 0x137020a3301b9310a2f052e01b42c062928241423018c210a1d021302f217]⟩,⟨2,0x8a9dd5f,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,0x4d2c7a8,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013102]⟩,⟨2,0x3fd9bcc,0x100102111100,[.raw 2 0x37df55f 10 0x1370130012c06012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15091.length) := [(0x6725a,0,0),(0xcdc02,0,1),(0xcdbc4,0,2),(0xcdbc9,0,3),(0xcde14,0,4),(0xcddc2,0,5),(0xcda35,0,6),(0xcd8de,0,7),(0xcd74a,0,8),(0xcd4ac,0,9),(0xcde14,0,10),(0xcdb63,0,11),(0xcdcfc,0,12),(0x4ec7b63f,0,55),(0x6705c,1,1),(0xcde46,1,2),(0xcd879,1,3),(0xcdc62,1,4),(0xcdaf0,1,5),(0xcdd1d,1,6),(0xcdcb4,1,7),(0xcd712,1,8),(0xcdd02,1,9),(0xcd6e4,1,10),(0xcdf8d,1,11),(0xcde24,1,12),(0x3d166629,1,49),(0xf86ed5b,1,50),(0x1f01b36,1,51),(0x66f1a,2,2),(0xcda77,2,3),(0xcdbc4,2,4),(0xcdaa2,2,5),(0xcddc8,2,6),(0xcdbb5,2,7),(0xcda34,2,8),(0xcdb1e,2,9),(0xcd8ef,2,10),(0xcde58,2,11),(0xcdcc7,2,12),(0x6714c,3,3),(0xcdfad,3,4),(0xcdacd,3,5),(0xcda9d,3,6),(0xcd82c,3,7),(0xcded7,3,8),(0xcdaed,3,9),(0xcdc0e,3,10),(0xcdb07,3,11),(0xcdc62,3,12),(0x834bf6f2,3,34),(0x67142,4,4),(0xcdc9b,4,5),(0xcdbd0,4,6),(0xcd6be,4,7),(0xcd908,4,8),(0xcdab8,4,9),(0xcd74e,4,10),(0xcde39,4,11),(0xcdf04,4,12),(0x66ec4,5,5),(0xcdb5f,5,6),(0xcdb1d,5,7),(0xcda86,5,8),(0xcdb21,5,9),(0xcdcf7,5,10),(0xcda7a,5,11),(0xcdc96,5,12),(0x66fb2,6,6),(0xcdaa0,6,7),(0xcdce1,6,8),(0xcdb80,6,9),(0xcd881,6,10),(0xcdd80,6,11),(0xcdccf,6,12),(0x11307d3b,6,29),(0x67098,7,7),(0xcdba2,7,8),(0xcdf2a,7,9),(0xcde0d,7,10),(0xcdab4,7,11),(0xcd96c,7,12),(0x67295,8,8),(0xcdcc1,8,9),(0xcdea1,8,10),(0xcd8a9,8,11),(0xcd959,8,12),(0x671d9,9,9),(0xcd8c9,9,10),(0xcdc6b,9,11),(0xcdb4b,9,12),(0x672f4,10,10),(0xcd633,10,11),(0xcd6f5,10,12),(0x6700c,11,11),(0xcde72,11,12),(0x8369eb91,11,55),(0x66f12,12,12),(0xb7ad5f1,17,36),(0x2c3e4f72,17,54),(0x87c86d4,18,29),(0x235b193,18,46),(0x487ada7,18,55),(0x171381ee,19,55),(0x20d5d45,20,48),(0x61cedb4,23,54),(0x43c3411,24,54),(0xc24c841,25,29),(0x94db7a2,25,43),(0x8388ac0,25,47),(0xb34383e,25,49),(0x15c83ca1,25,54),(0x7a3c90d,26,54),(0x19116a4,27,54),(0x16b51367,29,35),(0x22b5ca56,29,43),(0x13628b78,29,44),(0x61d5d86,29,45),(0xc1cc91e,29,46),(0x2df5ad38,29,48),(0x13569ad9,29,50),(0x1708a13,29,51),(0x18d8afe4,29,54),(0x45e6eca1,31,34),(0x3864afcc,31,46),(0xcb4fa1a,31,47),(0xdffdf52,31,54),(0x723b2d5,32,36),(0x798a5fa,33,54),(0x2d3a874d,34,47),(0xf17f9854,34,48),(0x18618275,34,50),(0xb94527f0,35,36),(0x586e2c7,36,39),(0xffeed77,36,43),(0x18346634,36,44),(0x436f4d2,36,52),(0xd29943,39,48),(0x19add704,43,44),(0x109d645,43,46),(0x394b7667,43,47),(0x6a759b4,43,49),(0x410af508,43,51),(0x29bcd93,43,54),(0x803dd14,45,49),(0x3402ae61,46,48),(0x2f6e4d4,46,53),(0xd325a867,47,48),(0x7cc79fd,47,49),(0x7df9b23b,47,51),(0x33664799,47,53),(0x95d867fb,48,49),(0x5d2e3b3,49,49),(0x122ddb3c,51,55),(0xd1bbf6,52,54),(0x2c224026,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(30738,![2,26,15,8,18,-19,1,-6,-14,5,-40,30,23]),(30962,![40,-2,1,10,16,3,-13,-13,-27,-33,17,0,2]),(0xbca1db,![1,-1,-4,1,-3,1,-2,2,0,0,4,1,-2]),(0xf65b0,![40,5,-1,-21,2,-8,-11,3,-16,-12,11,-11,34]),(0x1514a0,![2,-15,-25,39,40,13,-29,-16,-10,26,-7,-17,18]),(0x2948428,![1,2,1,-2,2,1,2,-2,-3,0,-4,2,2]),(0xaa662,![10,23,14,-15,24,11,22,-19,-30,-5,-40,21,24]),(0x19c3b65,![4,0,-1,-2,2,4,-4,0,-3,-4,2,-1,-3]),(0x19d3e,![4,-25,-16,33,32,10,2,-40,29,-17,-4,6,3]),(0x325892f,![2,4,1,-2,3,1,-1,0,-2,-1,-4,0,0]),(0xc9fe10,![1,1,3,-2,-3,1,4,-1,2,1,-2,-3,0]),(0x1020fc,![40,-8,-10,-28,-14,-3,-11,16,-17,-2,24,-19,16]),(0x776f8,![25,-15,-40,20,30,16,0,-24,23,11,-18,-26,19]),(0x3fd7ee3,![1,2,1,-2,0,1,3,0,0,0,-4,-1,1]),(0x1d3c7b,![40,7,-7,-33,-10,9,-15,11,-22,-12,16,-12,16]),(0x8cda1,![25,-17,6,17,-1,-5,15,-24,33,-40,9,-15,11])]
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
theorem conclusion : AffineWireTree.Solves t15091 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15091

namespace W113Vega13.C00.N15094
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15094
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15094.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2938e,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013302]⟩,⟨2,0x2fd2c,0x120101010001,[.raw 2 0x37dddfd 21 0x13702013602350131012f012e0223022202010211]⟩,⟨2,35960,0x1021010101110,[.raw 2 0x1f77757 21 0x13602350131012f012e0223022202010211013702]⟩,⟨2,0x29303,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,34313,0x1001210101110,[.raw 2 0x1f77757 8 0x135020104013702]⟩,⟨2,62495,0x1001020111001,[.raw 2 0x1f7f57d 30 0x13302030408812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,3989,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013102]⟩,⟨2,70113,0x102101111000,[.raw 2 0x37dd57f 6 0x13402013102]⟩,⟨2,14065,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1310224022306013402]⟩,⟨2,38843,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,42877,0x120101111000,[.raw 2 0x37dd57f 23 0x137013601350134012f012e0224022302220213013102]⟩,⟨2,6623,0x1010210000111,[.raw 2 0x1df7fd5 8 0x131022404013402]⟩,⟨2,0x26665,0x110120001110,[.raw 2 0x35dff57 8 0x138020133020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15094.length) := [(1595,0,0),(2940,0,1),(3402,0,2),(3799,0,3),(3119,0,4),(3031,0,5),(2946,0,6),(3347,0,7),(3124,0,8),(2840,0,9),(3269,0,10),(3092,0,11),(3125,0,12),(0x1db696,0,46),(1642,1,1),(2960,1,2),(3041,1,3),(3435,1,4),(2955,1,5),(3187,1,6),(3213,1,7),(3195,1,8),(3332,1,9),(2662,1,10),(0x160c01,1,11),(3447,1,12),(0x7fe1a,1,14),(47333,1,44),(40539,1,47),(0x4ff0b,1,49),(0x2b4d1,1,51),(1468,2,2),(3371,2,3),(4193,2,4),(2739,2,5),(2844,2,6),(3785,2,7),(2551,2,8),(2627,2,9),(2455,2,10),(4014,2,11),(3366,2,12),(1307,3,3),(3728,3,4),(3433,3,5),(2961,3,6),(3028,3,7),(2405,3,8),(2688,3,9),(3443,3,10),(2598,3,11),(2681,3,12),(0x3f6e4b,3,34),(0x1b00f,3,55),(1907,4,4),(2470,4,5),(2749,4,6),(3068,4,7),(3074,4,8),(2760,4,9),(2740,4,10),(3595,4,11),(3722,4,12),(1648,5,5),(3343,5,6),(3344,5,7),(3451,5,8),(3275,5,9),(3444,5,10),(2957,5,11),(2970,5,12),(1700,6,6),(3007,6,7),(3408,6,8),(3482,6,9),(3251,6,10),(3018,6,11),(3079,6,12),(1293,7,7),(3154,7,8),(3058,7,9),(3580,7,10),(2433,7,11),(2953,7,12),(1550,8,8),(3505,8,9),(3053,8,10),(3188,8,11),(3040,8,12),(1871,9,9),(2967,9,10),(3354,9,11),(3276,9,12),(1766,10,10),(2883,10,11),(2633,10,12),(1585,11,11),(3609,11,12),(0x6b4b0,11,56),(1751,12,12),(0x292b5,12,19),(82492,12,44),(0xd0204,12,51),(0x25bb3,14,54),(0x7d473,17,56),(38609,18,26),(0x280bc,18,46),(7493,19,19),(17149,19,26),(11438,19,35),(0x2bb3e,19,44),(53835,19,47),(0x4b21c,20,47),(63717,21,47),(0x219ef,24,36),(0x63ce2,26,34),(0x22639,26,46),(0x61748,26,47),(58478,27,47),(0x49476,31,46),(0x2e6fc,31,47),(0x97bb0,32,36),(0x4859a,33,47),(69789,33,55),(0xdba90,34,35),(0x18dedd,34,48),(0x1b6001,34,53),(0x22b688,34,56),(0x1e219f,35,36),(0x2ae3f4,35,49),(0x25198,35,51),(0x1772f8,36,44),(0x95b73,36,46),(0x1321fe,36,47),(0x34a6a7,36,49),(0x46129,36,51),(0x1217a6,36,53),(0x134ef9,36,54),(36147,39,47),(4516,39,49),(24525,39,53),(3329,42,47),(5709,42,54),(0x273ba,43,44),(0xc11f8,43,51),(0xc14e6,44,46),(0x49f90,46,48),(0x36af1,46,53),(42811,46,56),(12584,47,48),(0x1086f9,47,49),(0xeb9e3,48,49),(62702,48,51),(0xd587d,48,56),(0x15ae7f,49,49),(0xa0f3a,49,53),(0x327c5,49,54),(0x82166,51,54),(0x1a18b,53,54),(0x79e8d,53,56),(0xa2494,54,55),(0x20d558,55,56),(0x2a113,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(769,![4,12,32,4,40,-22,-16,-4,-12,-13,-24,23,22]),(651,![26,-24,13,35,9,3,-18,16,-23,-40,24,-25,-23]),(607,![5,15,40,-20,-3,8,-4,-38,4,5,17,-33,-1]),(0x2b860,![2,0,-2,-4,2,2,0,0,-3,0,0,0,-1]),(2117,![16,-3,-18,-40,24,16,2,1,-25,-2,-5,-2,-14])]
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
theorem conclusion : AffineWireTree.Solves t15094 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15094

namespace W113Vega13.C00.N15095
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15095
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15095.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x457a4,0x120101010001,[.raw 2 0x37dddfd 21 0x13702013602350131012f012e0223022202010211]⟩,⟨2,0x24d6a,0x1001020111001,[.raw 2 0x1f7f57d 30 0x13302030408812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,12781,0x1001010110002,[.raw 2 0x1f775ff 6 0x13302013002]⟩,⟨2,0x18888,0x110101001112,[.raw 2 0x35ddf57 6 0x13002013302]⟩,⟨2,58215,0x1001210101110,[.raw 2 0x1f77757 8 0x135020104013702]⟩,⟨2,9961,0x1021010101110,[.raw 2 0x1f77757 21 0x13602350131012f012e0223022202010211013702]⟩,⟨2,13724,0x110201010001,[.raw 2 0x35fddfd 8 0x137020135020104]⟩,⟨2,0x1986f,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,21528,0x1001210101100,[.raw 2 0x1f7775f 8 0x135020137020104]⟩,⟨2,26518,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1310224022306013402]⟩,⟨2,98408,0x101102111000,[.raw 2 0x375f57f 14 0x1340201380131012f022402030a]⟩,⟨2,99471,0x110110201110,[.raw 2 0x35d7f57 23 0x53605340a2f2822061f021e021d041806101e13013802]⟩,⟨2,6438,0x110112001110,[.raw 2 0x35d7f57 29 0xf360f34322f142e01270a24201f021e041d1218061028017319013802]⟩,⟨2,12439,0x10110201110,[.raw 2 0x3dd7f57 16 0x1360135012f022402220a0138020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15095.length) := [(6995,0,0),(13713,0,1),(14620,0,2),(14355,0,3),(14240,0,4),(13771,0,5),(14055,0,6),(14073,0,7),(14221,0,8),(13653,0,9),(13961,0,10),(13661,0,11),(13891,0,12),(7312,1,1),(14618,1,2),(13695,1,3),(14048,1,4),(13981,1,5),(14260,1,6),(13681,1,7),(14517,1,8),(14325,1,9),(13386,1,10),(0x355a98,1,11),(14373,1,12),(0x104eff,1,47),(0xd8760,1,49),(94518,1,51),(0x89890,1,53),(0x150efa,1,56),(7608,2,2),(13817,2,3),(15143,2,4),(13403,2,5),(13682,2,6),(13549,2,7),(13837,2,8),(13821,2,9),(13198,2,10),(15133,2,11),(14772,2,12),(7145,3,3),(14251,3,4),(13962,3,5),(13836,3,6),(14232,3,7),(13639,3,8),(13755,3,9),(14396,3,10),(14242,3,11),(13914,3,12),(465,3,19),(0x4d36cf,3,34),(0x12227e,3,36),(65765,3,56),(7386,4,4),(13462,4,5),(14022,4,6),(13900,4,7),(13978,4,8),(13616,4,9),(13426,4,10),(14150,4,11),(14341,4,12),(7196,5,5),(14192,5,6),(14196,5,7),(14201,5,8),(14296,5,9),(14423,5,10),(13700,5,11),(13776,5,12),(7110,6,6),(14015,6,7),(13800,6,8),(14335,6,9),(13862,6,10),(14278,6,11),(14272,6,12),(7147,7,7),(13756,7,8),(14014,7,9),(14423,7,10),(13923,7,11),(13863,7,12),(7076,8,8),(14304,8,9),(14073,8,10),(14620,8,11),(14155,8,12),(7241,9,9),(13871,9,10),(13803,9,11),(14147,9,12),(7517,10,10),(13489,10,11),(13313,10,12),(6691,11,11),(14110,11,12),(87223,11,17),(0x701be,11,24),(0x10e98d,11,26),(99563,11,29),(0x1e8627,11,46),(0x369de,11,54),(36675,11,56),(7253,12,12),(0x8cd3b,12,49),(25802,14,49),(0x1a6bc,16,34),(0x28898,16,47),(0xad414,17,36),(12779,18,24),(92525,19,46),(0x35e5d,19,47),(0x7fabc,22,47),(0x3e9f0,22,49),(0xa91ef,24,36),(0x390d5,24,56),(76306,25,49),(0x370f2,26,36),(34293,26,49),(0x42721,29,34),(42606,29,35),(55587,29,46),(0x8c87d,29,47),(0x1b261,29,51),(94529,29,54),(0x663af,29,56),(0x89507,31,34),(0x6a28a,31,46),(0x7218f,31,47),(0x1b5bc,32,36),(77677,33,55),(0x40d88,34,36),(72941,34,39),(0x18de0,34,46),(0x19d21,34,47),(0x82244,34,53),(0x50e8c,35,36),(0x7eefb,35,53),(0x66550,36,46),(0x3f2f5,36,47),(0x111114,36,49),(0x10a3ec,36,54),(97136,39,53),(35995,42,47),(9501,43,47),(0x2a362,44,46),(0xd2c85,46,48),(0x85033,46,53),(0x5b674,47,48),(0x67f80,47,49),(0x9b1bb,47,53),(0x91303,48,49),(0x95780,49,49),(0x7ee35,49,53),(50009,49,56),(0x47431,51,51),(0x11637b,51,56),(0x978d8,53,54),(0x70419,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20378,![1,2,4,-1,2,-2,0,-1,0,0,-3,1,2]),(478,![5,16,40,-5,25,-18,0,-13,3,-4,-31,15,20]),(585,![25,-40,16,35,28,-20,-21,15,-22,-40,20,1,-15]),(1601,![8,12,16,-10,-10,4,-38,-18,40,-8,22,9,-20]),(345,![22,11,-25,-12,10,5,-14,-4,-22,7,8,40,7])]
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
theorem conclusion : AffineWireTree.Solves t15095 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15095

namespace W113Vega13.C00.N15096
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15096.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4776f,0x1001010102110,[.raw 2 0x1f777d7 6 0x13702013202]⟩,⟨2,0x298a9,0x110101012001,[.raw 2 0x35dddfd 6 0x13202013702]⟩,⟨2,28512,0x1001020111001,[.raw 2 0x1f7f57d 32 0x137013301320608812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,61319,0x110121001110,[.raw 2 0x35ddf57 19 0x537052f052e041f021e021d02180f0f013302]⟩,⟨2,15654,0x100102111100,[.raw 2 0x37df55f 10 0x1370132012c06012b02]⟩,⟨2,0x3720e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13102013402]⟩,⟨2,34885,0x1010010200111,[.raw 2 0x1df7fd5 10 0x1310224022306013402]⟩,⟨2,0x29bc7,0x1001120111001,[.raw 2 0x1f5f57d 23 0xa370a350f330f320a24041d021a021702101413012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15096.length) := [(1762,0,0),(2703,0,1),(3245,0,2),(3400,0,3),(2962,0,4),(3203,0,5),(3064,0,6),(2998,0,7),(2741,0,8),(2693,0,9),(3402,0,10),(3120,0,11),(3023,0,12),(0x12c621,0,46),(1732,1,1),(2594,1,2),(2919,1,3),(2911,1,4),(2784,1,5),(2997,1,6),(3403,1,7),(3674,1,8),(3624,1,9),(2555,1,10),(3541,1,11),(3160,1,12),(0x15f6d8,1,49),(40901,1,53),(1182,2,2),(3301,2,3),(2191,2,4),(3280,2,5),(3176,2,6),(3559,2,7),(3343,2,8),(3369,2,9),(3262,2,10),(3361,2,11),(2820,2,12),(0x7f55a8,2,36),(1645,3,3),(3096,3,4),(3150,3,5),(2978,3,6),(2982,3,7),(2754,3,8),(2788,3,9),(3279,3,10),(3022,3,11),(3103,3,12),(0xd84e9,3,34),(1095,4,4),(3096,4,5),(3211,4,6),(3682,4,7),(3704,4,8),(3678,4,9),(3020,4,10),(3536,4,11),(2878,4,12),(1641,5,5),(3164,5,6),(2865,5,7),(2801,5,8),(2777,5,9),(3426,5,10),(2729,5,11),(2942,5,12),(1575,6,6),(2903,6,7),(2946,6,8),(2980,6,9),(3188,6,10),(2804,6,11),(2994,6,12),(0x66f3c,6,51),(1400,7,7),(2870,7,8),(2862,7,9),(2827,7,10),(3018,7,11),(3321,7,12),(1564,8,8),(3182,8,9),(2619,8,10),(3000,8,11),(3293,8,12),(1576,9,9),(2651,9,10),(3054,9,11),(3293,9,12),(1757,10,10),(2696,10,11),(2910,10,12),(1671,11,11),(3395,11,12),(0x43855e,11,35),(0x14f1aa,11,43),(0xcf9ab,11,44),(0x25ac08,11,55),(1569,12,12),(0x69651,12,24),(0x4f49c,12,29),(0x580a3,12,54),(0x33dee,14,47),(63095,15,36),(16684,15,47),(0x4a279,17,47),(0x297dd,17,51),(0x5fab1,18,46),(0x45278,18,47),(0x93cfc,18,51),(0x1e373,19,29),(92423,19,44),(40448,21,51),(0x3a1eb,22,36),(0xf9a23,22,47),(0x1d6f8,23,46),(35208,23,47),(0xa19ab,24,34),(0x28b92,24,36),(30143,24,43),(0x923a4,24,55),(0x92a85,26,36),(0x55317,26,46),(91627,26,49),(0xa79fb,26,51),(0x4decc,27,47),(0x5ead7,27,51),(82023,28,47),(0x2ddfe,28,51),(23511,29,43),(0x24a6f,29,53),(0x12fc79,29,55),(0x225db,30,51),(0x68835,31,36),(0x1d74b,31,46),(0x23c6c,31,47),(3996,31,51),(0x252c6,32,47),(71171,33,47),(68925,34,34),(0xd307d,34,49),(0xc7fb5,34,50),(0x26aad7,34,53),(0x30f04f,35,49),(0x6f3bb,35,53),(0x1d9ba,36,38),(0xdb24d,36,49),(0x954ff,36,50),(0xa5d2d,36,54),(14753,38,51),(0x37c59,43,44),(0x23a8e,43,53),(0x68d05,44,46),(0x1916e0,44,55),(0xd7267,45,46),(0x1ed2f,46,46),(0x8433c,46,48),(0x456af,46,50),(0xfc5ae,46,53),(0x16f5a0,46,55),(0x43922,47,49),(0x1dab49,49,49),(0x5e900,49,54),(0x785ea,49,55),(0xcf6ae,51,54),(0x521b8,53,54),(0x3d0b44,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(575,![5,15,38,-1,40,-8,-9,-23,-23,-23,-5,-10,13]),(793,![20,-40,6,13,-15,27,12,-11,-25,-25,39,-28,-18]),(861,![40,-3,29,27,13,-8,-20,-4,-31,-31,6,20,17]),(25208,![1,3,0,-1,1,-2,3,0,1,1,-4,2,3]),(3622,![1,-1,-3,4,-1,3,3,2,-2,-2,-3,2,-4])]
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
theorem conclusion : AffineWireTree.Solves t15096 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15096

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve15096 : AffineWireTree.Solves t15096 goal := N15096.conclusion
theorem solve15095 : AffineWireTree.Solves t15095 goal := N15095.conclusion
theorem solve15094 : AffineWireTree.Solves t15094 goal := N15094.conclusion
theorem solve15093 : AffineWireTree.Solves t15093 goal := AffineWireTree.combine t15093 l15093 goal solve15094 solve15095
theorem solve15092 : AffineWireTree.Solves t15092 goal := AffineWireTree.combine t15092 l15092 goal solve15093 solve15096
theorem solve15091 : AffineWireTree.Solves t15091 goal := N15091.conclusion
theorem solve15090 : AffineWireTree.Solves t15090 goal := N15090.conclusion
theorem solve15089 : AffineWireTree.Solves t15089 goal := N15089.conclusion
theorem solve15088 : AffineWireTree.Solves t15088 goal := N15088.conclusion
theorem solve15087 : AffineWireTree.Solves t15087 goal := AffineWireTree.combine t15087 l15087 goal solve15088 solve15089
theorem solve15086 : AffineWireTree.Solves t15086 goal := AffineWireTree.combine t15086 l15086 goal solve15087 solve15090
theorem solve15085 : AffineWireTree.Solves t15085 goal := AffineWireTree.combine t15085 l15085 goal solve15086 solve15091
theorem solve15084 : AffineWireTree.Solves t15084 goal := AffineWireTree.combine t15084 l15084 goal solve15085 solve15092
theorem solve15083 : AffineWireTree.Solves t15083 goal := N15083.conclusion
theorem solve15082 : AffineWireTree.Solves t15082 goal := N15082.conclusion
theorem solve15081 : AffineWireTree.Solves t15081 goal := AffineWireTree.combine t15081 l15081 goal solve15082 solve15083
theorem solve15080 : AffineWireTree.Solves t15080 goal := N15080.conclusion
theorem solve15079 : AffineWireTree.Solves t15079 goal := N15079.conclusion
theorem solve15078 : AffineWireTree.Solves t15078 goal := AffineWireTree.combine t15078 l15078 goal solve15079 solve15080
theorem solve15077 : AffineWireTree.Solves t15077 goal := AffineWireTree.combine t15077 l15077 goal solve15078 solve15081
theorem solve15076 : AffineWireTree.Solves t15076 goal := N15076.conclusion
theorem solve15075 : AffineWireTree.Solves t15075 goal := N15075.conclusion
theorem solve15074 : AffineWireTree.Solves t15074 goal := N15074.conclusion
theorem solve15073 : AffineWireTree.Solves t15073 goal := AffineWireTree.combine t15073 l15073 goal solve15074 solve15075
theorem solve15072 : AffineWireTree.Solves t15072 goal := AffineWireTree.combine t15072 l15072 goal solve15073 solve15076
theorem solve15071 : AffineWireTree.Solves t15071 goal := N15071.conclusion
theorem solve15070 : AffineWireTree.Solves t15070 goal := AffineWireTree.combine t15070 l15070 goal solve15071 solve15072
theorem solve15069 : AffineWireTree.Solves t15069 goal := N15069.conclusion
theorem solve15068 : AffineWireTree.Solves t15068 goal := N15068.conclusion
theorem solve15067 : AffineWireTree.Solves t15067 goal := AffineWireTree.combine t15067 l15067 goal solve15068 solve15069
theorem solve15066 : AffineWireTree.Solves t15066 goal := N15066.conclusion
theorem solve15065 : AffineWireTree.Solves t15065 goal := AffineWireTree.combine t15065 l15065 goal solve15066 solve15067
theorem solve15064 : AffineWireTree.Solves t15064 goal := N15064.conclusion
theorem solve15063 : AffineWireTree.Solves t15063 goal := N15063.conclusion
theorem solve15062 : AffineWireTree.Solves t15062 goal := N15062.conclusion
theorem solve15061 : AffineWireTree.Solves t15061 goal := AffineWireTree.combine t15061 l15061 goal solve15062 solve15063
theorem solve15060 : AffineWireTree.Solves t15060 goal := AffineWireTree.combine t15060 l15060 goal solve15061 solve15064
theorem solve15059 : AffineWireTree.Solves t15059 goal := AffineWireTree.combine t15059 l15059 goal solve15060 solve15065
theorem solve15058 : AffineWireTree.Solves t15058 goal := AffineWireTree.combine t15058 l15058 goal solve15059 solve15070
theorem solve15057 : AffineWireTree.Solves t15057 goal := AffineWireTree.combine t15057 l15057 goal solve15058 solve15077
theorem solve15056 : AffineWireTree.Solves t15056 goal := AffineWireTree.combine t15056 l15056 goal solve15057 solve15084
theorem solve15055 : AffineWireTree.Solves t15055 goal := N15055.conclusion
theorem solve15054 : AffineWireTree.Solves t15054 goal := N15054.conclusion
theorem solve15053 : AffineWireTree.Solves t15053 goal := N15053.conclusion
theorem solve15052 : AffineWireTree.Solves t15052 goal := N15052.conclusion
theorem solve15051 : AffineWireTree.Solves t15051 goal := AffineWireTree.combine t15051 l15051 goal solve15052 solve15053
theorem solve15050 : AffineWireTree.Solves t15050 goal := N15050.conclusion
theorem solve15049 : AffineWireTree.Solves t15049 goal := AffineWireTree.combine t15049 l15049 goal solve15050 solve15051
theorem solve15048 : AffineWireTree.Solves t15048 goal := AffineWireTree.combine t15048 l15048 goal solve15049 solve15054
theorem solve15047 : AffineWireTree.Solves t15047 goal := AffineWireTree.combine t15047 l15047 goal solve15048 solve15055
theorem solve15046 : AffineWireTree.Solves t15046 goal := AffineWireTree.combine t15046 l15046 goal solve15047 solve15056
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
    have v14847 : Valid t14847 x := by
      refine push_valid 38 t12105 ⟨negLinear l12105, true⟩ x v12105 ?_
      change 0 < evalLinear (negLinear l12105) x
      rw [evalLinear_neg, e12105]
      exact neg_pos.mpr (hneg 4921 (by decide))
    have e14847 : evalLinear l14847 x = signedMass w 3407 := eval_mask w 3407 l14847 (by decide +kernel)
    have v14848 : Valid t14848 x := by
      refine push_valid 38 t14847 ⟨l14847, false⟩ x v14847 ?_
      change 0 ≤ evalLinear l14847 x
      rw [e14847]
      exact hpos 3407 (by decide)
    have e14848 : evalLinear l14848 x = signedMass w 5767 := eval_mask w 5767 l14848 (by decide +kernel)
    have v14849 : Valid t14849 x := by
      refine push_valid 38 t14848 ⟨l14848, false⟩ x v14848 ?_
      change 0 ≤ evalLinear l14848 x
      rw [e14848]
      exact hpos 5767 (by decide)
    have e14849 : evalLinear l14849 x = signedMass w 3417 := eval_mask w 3417 l14849 (by decide +kernel)
    have v14850 : Valid t14850 x := by
      refine push_valid 38 t14849 ⟨l14849, false⟩ x v14849 ?_
      change 0 ≤ evalLinear l14849 x
      rw [e14849]
      exact hpos 3417 (by decide)
    have e14850 : evalLinear l14850 x = signedMass w 3406 := eval_mask w 3406 l14850 (by decide +kernel)
    have v15046 : Valid t15046 x := by
      refine push_valid 38 t14850 ⟨negLinear l14850, true⟩ x v14850 ?_
      change 0 < evalLinear (negLinear l14850) x
      rw [evalLinear_neg, e14850]
      exact neg_pos.mpr (hneg 3406 (by decide))
    exact solve15046 x (fun j => hw.nonneg _) (weights_mass w hw) v15046
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := W113Vega13.PhysicalCase.solution
