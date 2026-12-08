import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
def t11715 := AffineClosure.positive t11714 l11714
def l11715 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t11795 := AffineClosure.negative t11715 l11715
def l11795 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t11796 := AffineClosure.positive t11795 l11795
def l11796 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t11797 := AffineClosure.positive t11796 l11796
def l11797 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11798 := AffineClosure.positive t11797 l11797
def l11798 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11799 := AffineClosure.positive t11798 l11798
def l11799 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t11800 := AffineClosure.positive t11799 l11799
def l11800 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t11801 := AffineClosure.positive t11800 l11800
def l11801 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11802 := AffineClosure.positive t11801 l11801
def t11803 := AffineClosure.negative t11801 l11801
def t11804 := AffineClosure.negative t11800 l11800
def t11805 := AffineClosure.negative t11799 l11799
def t11806 := AffineClosure.negative t11798 l11798
def l11806 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t11807 := AffineClosure.positive t11806 l11806
def l11807 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t11808 := AffineClosure.positive t11807 l11807
def l11808 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11809 := AffineClosure.positive t11808 l11808
def t11810 := AffineClosure.negative t11808 l11808
def t11811 := AffineClosure.negative t11807 l11807
def t11812 := AffineClosure.negative t11806 l11806
def l11812 : Linear 13 := ![1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t11813 := AffineClosure.positive t11812 l11812
def t11814 := AffineClosure.negative t11812 l11812
def t11815 := AffineClosure.negative t11797 l11797
def l11815 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1]
def t11816 := AffineClosure.positive t11815 l11815
def l11816 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11817 := AffineClosure.positive t11816 l11816
def t11818 := AffineClosure.negative t11816 l11816
def l11818 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t11819 := AffineClosure.positive t11818 l11818
def l11819 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11820 := AffineClosure.positive t11819 l11819
def t11821 := AffineClosure.negative t11819 l11819
def t11822 := AffineClosure.negative t11818 l11818
def l11822 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t11823 := AffineClosure.positive t11822 l11822
def t11824 := AffineClosure.negative t11822 l11822
def l11824 : Linear 13 := ![1,-1,-1,-1,1,1,1,1,-1,1,-1,-1,-1]
def t11825 := AffineClosure.positive t11824 l11824
def t11826 := AffineClosure.negative t11824 l11824
def t11827 := AffineClosure.negative t11815 l11815
def l11827 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t11828 := AffineClosure.positive t11827 l11827
def l11828 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11829 := AffineClosure.positive t11828 l11828
def l11829 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11830 := AffineClosure.positive t11829 l11829
def t11831 := AffineClosure.negative t11829 l11829
def l11831 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t11832 := AffineClosure.positive t11831 l11831
def l11832 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,1,-1]
def t11833 := AffineClosure.positive t11832 l11832
def l11833 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,-1,1,1]
def t11834 := AffineClosure.positive t11833 l11833
def t11835 := AffineClosure.negative t11833 l11833
def t11836 := AffineClosure.negative t11832 l11832
def t11837 := AffineClosure.negative t11831 l11831
def t11838 := AffineClosure.negative t11828 l11828
def l11838 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t11839 := AffineClosure.positive t11838 l11838
def l11839 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t11840 := AffineClosure.positive t11839 l11839
def t11841 := AffineClosure.negative t11839 l11839
def t11842 := AffineClosure.negative t11838 l11838
def l11842 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t11843 := AffineClosure.positive t11842 l11842
def t11844 := AffineClosure.negative t11842 l11842
def l11844 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11845 := AffineClosure.positive t11844 l11844
def t11846 := AffineClosure.negative t11844 l11844
def t11847 := AffineClosure.negative t11827 l11827
def l11847 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t11848 := AffineClosure.positive t11847 l11847
def t11849 := AffineClosure.negative t11847 l11847
def l11849 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t11850 := AffineClosure.positive t11849 l11849
def l11850 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t11851 := AffineClosure.positive t11850 l11850
def t11852 := AffineClosure.negative t11850 l11850
def t11853 := AffineClosure.negative t11849 l11849
def l11853 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11854 := AffineClosure.positive t11853 l11853
def t11855 := AffineClosure.negative t11853 l11853
end W113Vega13.C00

namespace W113Vega13.C00.N11802
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11802
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11802.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5bad53951ae91590a,0x1001020111000,[.raw 2 0x1f7f57f 21 0x1350205340a2c052b0a240a22061f021b020d1411]⟩,⟨2,0x5058dcc916056ba34,0x1001010121000,[.raw 2 0x1f7777f 22 0x135024134412c022914240a233021041d020d018211]⟩,⟨2,0x591b504a41e93fa36,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12d0205340a2c052b0a240a22061f021b020d1411]⟩,⟨2,0x3c2b57a0a3edd0ba6,0x1000100121100,[.raw 2 0x1fdf75f 17 0x13102053505330a23041f041d020d0a0d]⟩,⟨2,0x1b54308402369b9ae,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13102012b020b04]⟩,⟨2,0xb707c4f1d49ab66e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x24aeb4b9fe243fc0,0x2100100111100,[.raw 2 0x37df55f 8 0x131020b04012b02]⟩,⟨2,0x5c714554c184b3d64,0x1001010100210,[.raw 2 0x1f777f7 8 0x12f020130020004]⟩,⟨2,0x10686ba49b112a28a,0x120100111100,[.raw 2 0x37df55f 8 0x130022204012b02]⟩,⟨2,0xc9e97a1ffd401622,0x110121000111,[.raw 2 0x35ddfd5 21 0x5340a2c052b0a240a22061f021b020d1411013502]⟩,⟨2,0xb55f8db2ec149b90,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13402012c020304]⟩,⟨2,0x15b5b191759ffd976,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12d0205340f2c0a2b1e231422081f020d140f]⟩,⟨2,0x126726588c5cf7f5e,0x1011010001211,[.raw 2 0x1d77f75 8 0x134020304012c02]⟩,⟨2,0x463774cf0d722c7e,0x110011200111,[.raw 2 0x35f5fd5 19 0x5340f2c0a2b1e231422081f020d140f012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11802.length) := [(0x31d96fd381296657a8,3,13),(0x1b0a45cec9793cd6d4,12,33),(0x369b6b9191a230054,13,14),(0x32a0986ffaeb503f4,13,18),(0x2ff8a9a89bec80f4a,13,45),(0x3013577855f755324,14,16),(0x325d584a2fb86975c,14,19),(0xc937b95bcac27b40,14,25),(0xbd5de5cc3f14c2a8,14,29),(0x8c14c7a2de3781aa8,14,35),(0x3cf011ff75a5bb036,14,43),(0x263124602c01c5aa4,15,35),(0x65076831d6335b49a,15,45),(0x12bb7fc343722ebe6,15,53),(0x4d23e0039bfbf5e74,16,33),(0x56ad6a5cef34b2978,16,49),(0x1c9a0a9255d74134,16,50),(0x10b7387380159354a,16,52),(0x90f312b0e613cff44,16,53),(0x20b70889f0b45b5cc,17,34),(0x720ed2c2c56eea0c,17,35),(0xb242939dcbcf66988,17,36),(0xb70d10755894d48,18,25),(0xe08d93de72035ea96,18,49),(0x142da981e8df397f8,19,29),(0x2af14983e7914698,19,33),(0x1c2366af3800f8d9e,19,49),(0x3046790dabfb6b518,21,45),(0x8600baadd2855ee24,22,36),(0x1f702f8fef8ee37b6,22,49),(0x31b03e01453f8ae12,24,47),(0xb187a0a7f858a410,25,29),(0x150858b57b1487c48,25,31),(0x5c863399f9d589024,25,45),(0x22554d7ad18d9b98,25,52),(0x1e9e36196bb3816f0c,26,35),(0xa1a910144ff3ee04a,26,45),(0x37b9eec6c4bab4598,26,53),(0xe41dce914c8e4d278,27,34),(0x3fc2edbf384c7e264,27,35),(0x28e18eecde7e66c2,27,40),(0xacb4269943ffbb1a,27,42),(0xb7685d0f76cb4c8,28,34),(0x335797d392446ce5f4,28,36),(0x36a56a5f01c1fc60,28,42),(0x819fbb4ca792aea34,29,29),(0x1b86bb3ac93f8c654,29,44),(0x4d230928a63729124,31,31),(0x6b083b2f1c70a5e0,31,32),(0x3be29de4d1e4c11e3c,31,36),(0x1fccc9d85c3775b6,31,40),(0x257616cb2af1264a,31,44),(0xda6b4bdb1c9d61522,31,53),(0x484275be9ca2c93f94,33,35),(0x1ba6d69089d681bda0,33,36),(0xcef0b389eaf342ed8,33,49),(0xa80a535e87acd83e,34,42),(0x29cdfac52c7e52e38,35,38),(0x5da58e941272d03b8,35,40),(0x2ee77a4afe1cab478,35,42),(0xd0f9ea2b4062267e,36,38),(0xb359c7fffc8c4b92,38,45),(0x10e3b9be7680a5a65,39,44),(0x26e5fe15581d9f57,39,49),(0x6269b74ce8803d7,39,52),(0x92b9e40c5f090a,40,43),(0x2dc3441d5625352,40,50),(0x7ac3f431c2b3e760,41,45),(0x2ddc56611f49b377,41,52),(0x35ec484672df4f06c,41,53),(0xffbbe05c71d9cd16,42,47),(0x50d0cfad2390244d,42,52),(0x3aea1da7be95347e,42,53),(0x1ca87d314e8c51ce0,43,43),(0x26b0e60b3dcc4ecaaf,45,51)]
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
theorem conclusion : AffineWireTree.Solves t11802 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11802

namespace W113Vega13.C00.N11803
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11803
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11803.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x52d44,0x1001010111002,[.raw 2 0x1f7757f 6 0x13202013502]⟩,⟨2,10693,0x2100100111100,[.raw 2 0x37df55f 8 0x131020b04012b02]⟩,⟨2,0x56413,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13102012b020b04]⟩,⟨2,0x24be7,0x1001010100210,[.raw 2 0x1f777f7 10 0x12f0201350132013006]⟩,⟨2,0x1e6b0,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12d0205350533052c052b0a240a22061f021b020d1413]⟩,⟨2,21645,0x1001100211000,[.raw 2 0x1f5fd7f 19 0x12d020535053314243223041f041b020d140f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11803.length) := [(33276,0,0),(66575,0,1),(66856,0,2),(67492,0,3),(66372,0,4),(66594,0,5),(66950,0,6),(67119,0,7),(66594,0,8),(66443,0,9),(66715,0,10),(66567,0,11),(66922,0,12),(33107,1,1),(66821,1,2),(67067,1,3),(66211,1,4),(66892,1,5),(66867,1,6),(67262,1,7),(66810,1,8),(66736,1,9),(66872,1,10),(66434,1,11),(66565,1,12),(33301,2,2),(66322,2,3),(66882,2,4),(66832,2,5),(66502,2,6),(66599,2,7),(66770,2,8),(66779,2,9),(66567,2,10),(66629,2,11),(66532,2,12),(0x3ab99c,3,3),(66726,3,4),(66986,3,5),(66456,3,6),(67685,3,7),(67008,3,8),(66029,3,9),(66075,3,10),(0x20ba89,3,11),(66292,3,12),(0x76eea,3,16),(0xb758be,3,36),(32060,3,39),(47877,3,40),(0xb234c,3,43),(33204,4,4),(66712,4,5),(66844,4,6),(66740,4,7),(66745,4,8),(66842,4,9),(67021,4,10),(0xc1773,4,11),(66582,4,12),(0x47677f,4,45),(33250,5,5),(66761,5,6),(66595,5,7),(66503,5,8),(66562,5,9),(66591,5,10),(66777,5,11),(66972,5,12),(33276,6,6),(66687,6,7),(66794,6,8),(66664,6,9),(66595,6,10),(66667,6,11),(66538,6,12),(33636,7,7),(66626,7,8),(66063,7,9),(66160,7,10),(66362,7,11),(66886,7,12),(0x35a1b,7,31),(5406,7,39),(33266,8,8),(66589,8,9),(66635,8,10),(66771,8,11),(67027,8,12),(33514,9,9),(66898,9,10),(67098,9,11),(66794,9,12),(0x330497,9,35),(33370,10,10),(67032,10,11),(66773,10,12),(0x42dfd,10,45),(33440,11,11),(66511,11,12),(0x70746,11,13),(0x3cb70,11,29),(0x3d8b64,11,48),(0x235c8f,11,50),(0x4af68,11,52),(33076,12,12),(0x1acd4,13,31),(0x2f49e,13,34),(0x1c90d8,13,35),(0x945f1,13,43),(0x5cede,13,45),(0x1f62b,13,53),(0x2e1d9,15,45),(0x37926,16,50),(0x2d169,18,51),(6392,23,35),(86156,24,35),(0xb9526,24,45),(16566,25,34),(39157,25,35),(0x5ad5c,25,45),(98559,25,53),(0x5f61c,26,35),(3300,26,40),(48845,26,45),(0xf349e,28,36),(98517,29,29),(3644,29,40),(0x32489,29,47),(0x474e9,30,35),(0xd0019,31,36),(76730,31,44),(0xf5742,31,51),(0x737af,32,45),(0x20937,32,47),(0x241cc,33,43),(0x2ed74f,34,36),(0x1ebfd,34,43),(0x4f17c,34,44),(0x45470,34,47),(0x54554,34,49),(54058,35,38),(0x19c1b,35,39),(76528,35,43),(0x4308aa,35,48),(0x737a9d,35,50),(0x8fcac,36,44),(0x3a10a2,36,48),(0xb7a22,36,50),(0x213e90,36,53),(0x1b9af,37,47),(15317,39,48),(13033,39,50),(22928,40,44),(95676,40,47),(37192,40,50),(6491,40,51),(1908,41,45),(21556,42,47),(4117,42,51),(0x1bcfe0,43,48),(0x9db33,43,49),(0x12baf0,43,50),(0x26776,45,45),(0xea649,45,50),(0x108f4b,45,51),(0x1fa5ec,47,47),(61360,47,52),(0x558b2,50,53),(0x20cc32,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(746,![2,40,3,12,28,-23,-1,-27,-23,-14,-21,18,35]),(7,![39,29,-25,-40,26,16,-27,-3,16,-4,-21,-10,-31]),(1495,![16,10,-4,40,-5,3,0,32,3,-23,-17,-20,-1])]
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
theorem conclusion : AffineWireTree.Solves t11803 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11803

namespace W113Vega13.C00.N11804
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11804
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11804.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x54fbb,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13102012b020b04]⟩,⟨2,27956,0x1001010200110,[.raw 2 0x1f77fd7 10 0x12f020134020a020006]⟩,⟨2,0x420ec,0x1001010100210,[.raw 2 0x1f777f7 8 0x12f020130020004]⟩,⟨2,85459,0x110101211001,[.raw 2 0x35ddd7d 10 0x134020a020006012f02]⟩,⟨2,0x30099,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12d020533052c052b0a240a22061f021d020e0f11]⟩,⟨2,54377,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020131020b04]⟩,⟨2,8660,0x110101011201,[.raw 2 0x35ddd7d 8 0x130020004012f02]⟩,⟨2,8124,0x1001010200111,[.raw 2 0x1f77fd5 8 0x12e020134020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11804.length) := [(38070,0,0),(75916,0,1),(76211,0,2),(76059,0,3),(75971,0,4),(76253,0,5),(76189,0,6),(76141,0,7),(76214,0,8),(76165,0,9),(76246,0,10),(75996,0,11),(76072,0,12),(0x2ec03,0,34),(0x1dc1e1,0,35),(0x14bab6,0,49),(67133,0,50),(99029,0,52),(39122,1,1),(75624,1,2),(76759,1,3),(77373,1,4),(74812,1,5),(75410,1,6),(75820,1,7),(75234,1,8),(75894,1,9),(74842,1,10),(77266,1,11),(77081,1,12),(38136,2,2),(76061,2,3),(75934,2,4),(76388,2,5),(76285,2,6),(76019,2,7),(76125,2,8),(76136,2,9),(76390,2,10),(76070,2,11),(76227,2,12),(0x65b240,3,3),(76512,3,4),(75654,3,5),(75934,3,6),(0x3e110,3,7),(75723,3,8),(76013,3,9),(75727,3,10),(76623,3,11),(76596,3,12),(0x57414,3,13),(0x9d7e3,3,16),(0x8aa37,3,43),(38438,4,4),(75242,4,5),(75729,4,6),(75730,4,7),(75439,4,8),(75939,4,9),(75395,4,10),(76983,4,11),(76897,4,12),(0x7fe51,4,52),(38544,5,5),(76551,5,6),(76677,5,7),(76971,5,8),(76323,5,9),(76960,5,10),(75054,5,11),(75063,5,12),(38176,6,6),(76199,6,7),(76369,6,8),(76234,6,9),(76528,6,10),(75788,6,11),(75930,6,12),(38475,7,7),(76960,7,8),(76256,7,9),(76408,7,10),(75158,7,11),(74931,7,12),(0x4cadf,7,13),(0x3e864,7,29),(45318,7,45),(0x14eee0,7,47),(0x4d4b6,7,50),(38550,8,8),(76319,8,9),(76703,8,10),(74953,8,11),(74835,8,12),(38092,9,9),(76303,9,10),(75893,9,11),(75878,9,12),(38436,10,10),(75360,10,11),(75529,10,12),(38793,11,11),(77733,11,12),(0x6caec,11,34),(0x7bd4d,11,45),(0x304264,11,48),(0x1e00b5,11,50),(0x634f6,11,51),(38959,12,12),(46346,13,13),(32334,13,29),(9683,13,43),(0x38394,13,45),(0x46396,13,50),(0x2c83a,14,34),(0x14717c,14,35),(0x3e781,14,43),(0x1e54b,14,52),(68425,16,29),(9495,22,52),(0x42ace,24,34),(0x3492e,24,52),(25463,25,43),(0x1de90,26,43),(0x5032f,27,34),(0x3809f,27,52),(0x19c3b,28,36),(0x279e9,28,52),(0x2bfa4,29,34),(0x9554b,29,36),(0x6eb7c,29,43),(0x21a96,29,45),(0x44928,29,50),(0x58c34,29,52),(0x80575,31,34),(0x207491,31,36),(0x2ea46,31,48),(0x340ae,31,49),(0x39219,31,50),(0xcd6d2,31,51),(0x106bc4,32,36),(0x3e88e,33,36),(0x3cb6c,33,52),(0x1f592b,34,48),(0x895dc,34,50),(0x65417,34,51),(0x3766f,35,40),(0x131945,35,49),(0x87fd4,35,50),(0x10f2fb,36,45),(0x1db131,36,48),(0x79c04,36,49),(0x33c196,36,50),(62755,40,49),(13701,40,50),(23244,41,50),(0x28e84,43,43),(0x2507a,43,47),(0x2e7af4,43,48),(0xefd2a,43,50),(0x188e7d,45,45),(0x1a02e9,45,47),(0x222a8b,45,51),(0xc5744,47,47),(0x51929,47,51),(0xef710,48,52),(0xb9ace,49,49),(0x25933,50,52),(0x87eb8,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(539,![4,-40,5,-15,-27,32,12,22,30,7,25,-38,-38]),(151,![6,-40,19,-4,-14,8,16,-31,-17,1,21,17,34])]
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
theorem conclusion : AffineWireTree.Solves t11804 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11804

namespace W113Vega13.C00.N11805
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11805.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x630da320a99eb00a,0x1001010112001,[.raw 2 0x1f775fd 10 0x1320201330130012f06]⟩,⟨2,0x1ebc9de6c57668614,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13102012b020b04]⟩,⟨2,0x3314357905fbe4ce,0x1001010211001,[.raw 2 0x1f77d7d 23 0x132020a330f2f052c052b0a240a220620021d020e0f13]⟩,⟨2,0x3e02893a94858804,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013102]⟩,⟨2,0x8359a8a5202b5ec6,0x1001010100120,[.raw 2 0x1f777df 8 0x12f020133020404]⟩,⟨2,0x3be42f2b8713ce8a,0x1001010100210,[.raw 2 0x1f777f7 8 0x12f020130020004]⟩,⟨2,0x14e0e68d767ef542,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020130022204]⟩,⟨2,0xa824530907ce10a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x26db3c250e07e5c4,0x110101200110,[.raw 2 0x35ddfd7 23 0xa330f2f052c052b0a240a220620021d020e0f13013202]⟩,⟨2,0x10d42ea309e7847e,0x110101011021,[.raw 2 0x35ddd7d 8 0x133020404012f02]⟩,⟨2,0x22edb9136357ceb2,0x110101211001,[.raw 2 0x35ddd7d 27 0xf33053201280a240a23142204210c20021d04191e002d17012f02]⟩,⟨2,0x38c3691818137d48,0x1001012110001,[.raw 2 0x1f775fd 14 0x132012c012b0601330130012f06]⟩,⟨2,0x3fc71faaa47185f2,0x110102001110,[.raw 2 0x35dff57 14 0x1330130012f060132012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11805.length) := [(0x132c0016f7d72eac,0,42),(0x16b8f3ffb4d0eb288,11,26),(0x317d3645a741f5b0,11,33),(0xd94f79136beed498,13,13),(0x271b151db4f783150,13,35),(0x63041686bb024a44,13,45),(0x7871210a5cae96c6,13,50),(0x1b20f0e22679e5f02,13,51),(0x852a83c4b7f66044,14,14),(0x32cd0e8f11e2b7804,14,35),(0x127f983518ee7f56,14,43),(0x176cd70631e2dbc70,14,50),(0x13af7786b11fced06,15,49),(0x1d15dbad0259e5b16,15,51),(0xb94f5c0bb0dccdc,16,26),(0x1cdfe035829487f4,16,33),(0xf611e6c98c193da,16,48),(0x2268b5c9596005be,19,49),(0x305c002b52be6db0,21,27),(0x10b776808b930dee8,21,36),(0x49de10f801a9d418,22,31),(0x4ddcdba27e68c4c,22,40),(0x141f04f60a4f98c06,22,47),(0xc8473832bf75d89a,22,50),(0xcefc286722baea0,23,24),(0x34bf718877214da4,24,24),(0x2acd8b706db7189c,24,27),(0x2fc3c89a3565c954,24,28),(0x2e9bc069e00dc0260,24,34),(0x47f8656dc8c343f40,24,36),(0x12f5ade36a9ae03a,24,40),(0x3a353e8fdda2874c,24,44),(0x16498e5b8b1dbdf96,24,45),(0x2cec90d54788c108,25,29),(0x21c41f99ab153c988,25,45),(0x9a448139779f9f28,26,45),(0x19063ef5f710730e,26,49),(0x4b616d00e9115e1e,26,50),(0x11bad0884cd460c16,26,51),(0xbcb20cd74295318,27,32),(0x28d21cd26d6d233b0,27,36),(0x6a64717bc7bbd08,27,40),(0x148c90ba45ada2a74,28,36),(0x41fca3c8abc17d4c,28,47),(0x4091fabf4ed3d6e8,29,30),(0x5809d7fb775bf2a,29,40),(0x4a1e5c241e140db4,29,44),(0x20d55cd4e352b2cd4,29,45),(0x17d404f00476ca2,30,45),(0x6d06f57ff9a1e3ec,30,47),(0x418eb947c1fb81e,31,42),(0xc607144ec26511b4,31,45),(0x3ab33c206ebafe7e,31,47),(0xae255261d8cc974,31,49),(0x602e827e0b5ef890,32,36),(0x127f983518ee7f56,32,43),(0x2254bbd5dae874b0,33,47),(0x6b4f3f14e4c597dc,33,51),(0x2ac54cd4cbaaf42e,34,38),(0x6429bb8fbc35c9de,35,39),(0x5735e4c7820eaa5e,35,40),(0x78fbcd05de0afebc,35,41),(0x4a83b33ab6fa661d,39,47),(0x58505377cd65feb9,39,48),(0x693d7eb406ff0c,40,47),(0x18795d9c76dfd953,40,48),(0x218d1c34528ce686,40,50),(0x19ac5bf7d79d8c5d,41,48),(0x103393358ba4fedd,42,44),(0x44c703f64a75a3,42,49),(0x175810b0880655b9,42,50),(0x388b62a71fa277b2,44,45),(0x8ffe41aac20103a19,48,51),(0x1b7fae1f2511f251e,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 88
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11805 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11805

namespace W113Vega13.C00.N11809
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11809.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5d0ce,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13102012b020b04]⟩,⟨2,9454,0x2100100111100,[.raw 2 0x37df55f 8 0x131020b04012b02]⟩,⟨2,0x19d98,0x1001010111201,[.raw 2 0x1f7757d 8 0x135020004013202]⟩,⟨2,0x34b81,0x110101000210,[.raw 2 0x35ddff7 8 0x132020135020004]⟩,⟨2,94097,0x1001010100210,[.raw 2 0x1f777f7 8 0x12f020130020004]⟩,⟨2,50050,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12d0200040132020704]⟩,⟨2,175,0x1001210111001,[.raw 2 0x1f7757d 10 0x12d0207020006013202]⟩,⟨2,59421,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12d020533052c052b0a22061f021b020d0f0f]⟩,⟨2,47683,0x1001210111000,[.raw 2 0x1f7757f 10 0x12d0207040132020004]⟩,⟨2,4911,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020131020b04]⟩,⟨2,31258,0x1001100211000,[.raw 2 0x1f5fd7f 21 0x12d020533052c052b1e230a22061f021b020d0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11809.length) := [(3890,0,0),(11594,0,1),(7294,0,2),(10578,0,3),(10765,0,4),(7972,0,5),(10836,0,6),(6061,0,7),(7975,0,8),(7780,0,9),(10233,0,10),(9948,0,11),(9783,0,12),(0x44c147,0,34),(41043,0,40),(0xdfd56,0,45),(4675,1,1),(8732,1,2),(8768,1,3),(9981,1,4),(8927,1,5),(7433,1,6),(8893,1,7),(8992,1,8),(8829,1,9),(9141,1,10),(8228,1,11),(9149,1,12),(4005,2,2),(9133,2,3),(9727,2,4),(9008,2,5),(10861,2,6),(8541,2,7),(9090,2,8),(8808,2,9),(9375,2,10),(10700,2,11),(8757,2,12),(0x462d59,3,3),(9465,3,4),(9041,3,5),(7861,3,6),(0x477cf7,3,7),(8963,3,8),(9391,3,9),(8816,3,10),(0x20b6c6,3,11),(9185,3,12),(0x5288b,3,25),(0x2f970f,3,36),(0x140298,3,43),(0xcc7e7,3,47),(4426,4,4),(8594,4,5),(7478,4,6),(8932,4,7),(8586,4,8),(9249,4,9),(8978,4,10),(7742,4,11),(9904,4,12),(64752,4,40),(0x220a83,4,45),(4889,5,5),(9658,5,6),(9899,5,7),(9757,5,8),(9038,5,9),(8825,5,10),(8923,5,11),(7920,5,12),(3304,6,6),(11845,6,7),(9633,6,8),(10572,6,9),(7981,6,10),(7608,6,11),(9095,6,12),(4186,7,7),(9876,7,8),(7621,7,9),(9300,7,10),(9869,7,11),(7706,7,12),(0xcf7dd,7,50),(4853,8,8),(9007,8,9),(8787,8,10),(8919,8,11),(7904,8,12),(4119,9,9),(9586,9,10),(10019,9,11),(9114,9,12),(4458,10,10),(8621,10,11),(9554,10,12),(4171,11,11),(10015,11,12),(62733,11,14),(18270,11,18),(3111,11,40),(0x14fabf,11,48),(0x3394a,11,49),(27561,11,52),(0x3ec19b,11,53),(5394,12,12),(0xdd8fb,13,35),(10698,13,40),(0x2af89,13,43),(0x20952,13,45),(0xef40b,14,35),(4916,15,18),(0x2d384,15,31),(0x23953,15,45),(0xd3d08,16,35),(0x38a83,23,34),(78868,23,45),(0x51476,24,34),(646,25,40),(8630,26,40),(31142,27,34),(18702,27,36),(0x1e513,27,45),(0x3ef8d,28,34),(0x4bf50,28,36),(0x4be4a,29,35),(0x1ebd9,29,36),(7951,29,40),(99195,30,36),(0x4dd25,31,35),(0x5c5dc,31,36),(0x93c3c,31,48),(0x89525,31,51),(0xae3c3,32,45),(0xa8916,33,35),(0x2eb73,34,44),(0x8a409,34,51),(0x407836,34,53),(44083,35,39),(19503,35,40),(59277,35,41),(0x697f8,35,43),(0x1b2f0d,35,48),(0x7df4f,35,50),(0x28282b,36,48),(0x3fae9,36,50),(22084,40,45),(10933,40,51),(0xab994,43,48),(0x1e15f9,43,53),(0x3f997,45,48),(0x1a35e0,45,51),(0x2c10b,45,52),(0x161f60,45,53),(89075,47,48),(0x448b2,47,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(125,![23,40,-29,7,30,-2,-8,-17,-2,-15,8,-14,-15]),(512,![40,-28,-10,-27,18,3,-22,23,3,12,-5,8,-3]),(1010,![40,11,1,7,21,-22,-20,-11,-22,-6,-1,-7,34]),(501,![19,-26,40,3,-38,7,-23,22,7,12,-14,-19,9]),(423,![9,17,-14,-1,12,-31,-8,-37,-31,25,19,28,40]),(541,![22,-1,19,-12,-18,-6,-40,31,-6,33,-9,-18,15]),(70975,![4,3,-3,1,3,-2,-2,1,-2,2,-1,0,1]),(498,![40,31,-30,7,26,-18,-16,14,-18,22,-11,0,9]),(299,![40,-19,30,-10,-10,12,-32,21,12,-13,-16,-37,-4]),(5797,![0,2,-3,1,-1,2,-1,1,2,0,3,-2,-4])]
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
theorem conclusion : AffineWireTree.Solves t11809 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11809

namespace W113Vega13.C00.N11810
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11810
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11810.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xda1f0b63c0d20e0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13102012b020b04]⟩,⟨2,0x31a8363ba451fa,0x1000210110100,[.raw 2 0x1ff75df 12 0x13302070401350209020306]⟩,⟨2,0x62dc7b2a1a5862,0x110101011201,[.raw 2 0x35ddd7d 8 0x130020004012f02]⟩,⟨2,0xf7ce7b18cef568,0x110101010021,[.raw 2 0x35dddfd 10 0x135020404012f020304]⟩,⟨2,0xe20e26dc8b7e52,0x110101011021,[.raw 2 0x35ddd7d 10 0x1350204020306012f02]⟩,⟨2,0x210d71b6d20fb6c,0x111201000011,[.raw 2 0x357dff5 10 0x1350209040131020704]⟩,⟨2,0x17c40c035ebc55e,0x1001210111001,[.raw 2 0x1f7757d 10 0x12d0207020006013202]⟩,⟨2,0x2fba311dbeee9f2,0x1001210111000,[.raw 2 0x1f7757f 10 0x12d0207040135020204]⟩,⟨2,0x1cdbe85018e8780,0x110101001021,[.raw 2 0x35ddf7d 10 0x135020304012f020404]⟩,⟨2,0x1c5b13b307b6a86,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013102]⟩,⟨2,0x4bbdbb47303f2,0x110101211001,[.raw 2 0x35ddd7d 16 0x1350130012d0223020702000c012f02]⟩,⟨2,0x4b027e18d977eee,0x1001010100120,[.raw 2 0x1f777df 10 0x12f0201350204020306]⟩,⟨2,0x35ac498fa30006a,0x110201000111,[.raw 2 0x35fdfd5 10 0x135020204012d020704]⟩,⟨2,0x82dfa8384fb3f0,0x110211000111,[.raw 2 0x35f5fd5 17 0x5351e341e2c0129161f0a073c0d012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11810.length) := [(0x3a192caa3b356dc0,3,13),(0x3239eb623963194,3,15),(0x5a8bb1042b782f0,3,16),(0x7767312f01cb558,3,17),(0x6f9a07dfe7a886c,3,22),(0x1a62ad4d9373c8f4,3,26),(0xd821f1d7a83824,3,38),(0x8970ab3980baa4,7,28),(0xe9c1ffa87e40b14,7,32),(0x6911ef86331526,7,38),(0x14e47fd9ec080f4,7,40),(0x173bf8962c906d8,11,13),(0x1bad6b333aa16e8,11,14),(0x1bad6b333aa16e8,11,26),(0xd578e958917787c,11,33),(0x146db6d1b8d774,11,49),(0x5998479c2d76fe0,13,13),(0x4213e54eefa180,13,40),(0x12ad5696c96b7da,13,53),(0x3f789b6e69ccd0,14,14),(0x1d3cf169f6462f70,14,35),(0x7bac55035d66480,15,49),(0x145d5b1d5c7a580,16,31),(0x32e963c96731dc0,16,35),(0x407518ea4aafd40,16,48),(0x2d7b8bcea032b2e,16,49),(0xdd6b5999d50b74,18,48),(0x28b7e3c184a30de,18,49),(0x32e963c96731dc0,19,35),(0x34b4c14fbce976c,22,31),(0x20bed63e98c2b46,22,47),(0xec111609ac64388,24,24),(0x3e694009e892cc8,24,30),(0x2945fc2b29122b8,24,32),(0x5240a5c9ed8580,24,40),(0x89959238b5f566e,24,45),(0x316640ae8e7b9700,24,53),(0x370d57aa2d2fc10,25,29),(0x13c5b23b9ede7a,25,40),(0x767fdc1e68b69d2,25,45),(0x329e6350ad5f1cc,25,48),(0xfe57a1f33d01a6c,26,35),(0x37d9349cd75bfe,26,40),(0x1bea21de06951e4,26,45),(0x67b24c9091bcce,27,47),(0x8ea1d01f229113a,27,53),(0x1194596fe6e2e,29,40),(0x28f942d756f28c2,29,44),(0xa6b1a13cf7cef8a,29,45),(0x65446ffcb4eb012,29,53),(0x76d43c10d9adad6,30,48),(0x358df5d816ef7c,31,31),(0x60f702a6a9c8488,31,32),(0x3821241613701d8,31,50),(0x13d0164c6f5f734,31,51),(0x1483138f7efc2a52,32,45),(0xecb2c78e73b865a,32,53),(0xfae41f33d84d0fc,33,35),(0x23267a7b9a59bbf2,33,53),(0x17879ada2979a52,35,38),(0x19ab9af4bb5c74a,35,39),(0xa6da29db80bc7c,35,40),(0x3b7df211e01faba,35,41),(0x3a7be384295125a,35,42),(0xed199df6e6f14,39,47),(0x50f5c95ffd74a,40,40),(0x2d4da900db8a8e,40,48),(0x346489fdc13787,40,52),(0x8c404cf070f927,42,47),(0x18d8525d289e47b,44,45),(0x58dcf445195414,44,53),(0x1e2a6b02e12a3c16,45,48),(0x9d3208f7884b093,47,47),(0x3c1c55b9ef71a64,48,53),(0x1d0fc5bee026048,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11810 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11810

namespace W113Vega13.C00.N11811
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11811
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11811.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x53ee1,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13102012b020b04]⟩,⟨2,86031,0x1001010100210,[.raw 2 0x1f777f7 8 0x12f020130020004]⟩,⟨2,0x20a8f,0x1001010200110,[.raw 2 0x1f77fd7 10 0x12f020134020a020006]⟩,⟨2,0x19331,0x110101011200,[.raw 2 0x35ddd7f 6 0x13002012e02]⟩,⟨2,28248,0x110101011201,[.raw 2 0x35ddd7d 8 0x130020004012f02]⟩,⟨2,18814,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12d0200040132020704]⟩,⟨2,63416,0x1001210111001,[.raw 2 0x1f7757d 10 0x12d0207020006013202]⟩,⟨2,0x1a5a7,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12d020533052c052b0a22061f021b020d0f0f]⟩,⟨2,19827,0x110201000110,[.raw 2 0x35fdfd7 10 0x13202012d0207020006]⟩,⟨2,94952,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11811.length) := [(14015,0,0),(29993,0,1),(29361,0,2),(29113,0,3),(28859,0,4),(29308,0,5),(29247,0,6),(29239,0,7),(29589,0,8),(30014,0,9),(29659,0,10),(29366,0,11),(29114,0,12),(57831,0,15),(0x2e0f6,0,34),(78902,0,40),(95153,0,48),(0xbf881,0,51),(42773,0,52),(14038,1,1),(30073,1,2),(29337,1,3),(29293,1,4),(29610,1,5),(29602,1,6),(28691,1,7),(28662,1,8),(29016,1,9),(30141,1,10),(29170,1,11),(30326,1,12),(14438,2,2),(29150,2,3),(29784,2,4),(28981,2,5),(29071,2,6),(30164,2,7),(29808,2,8),(29734,2,9),(28640,2,10),(29581,2,11),(28959,2,12),(0xa3d8a,3,3),(29546,3,4),(29076,3,5),(29295,3,6),(0x6bbc2,3,7),(29516,3,8),(29855,3,9),(29458,3,10),(0x2be531,3,11),(29479,3,12),(0x154432,3,13),(77402,3,15),(24410,3,16),(0x2eadb8,3,36),(0x11986f,3,43),(14410,4,4),(29692,4,5),(29587,4,6),(28809,4,7),(29175,4,8),(29276,4,9),(29958,4,10),(29227,4,11),(29483,4,12),(22476,4,40),(0xea473,4,52),(14507,5,5),(29236,5,6),(29800,5,7),(29661,5,8),(29805,5,9),(29137,5,10),(29591,5,11),(29274,5,12),(14630,6,6),(29705,6,7),(29631,6,8),(29605,6,9),(29111,6,10),(29489,6,11),(29190,6,12),(14215,7,7),(28804,7,8),(29005,7,9),(30284,7,10),(29115,7,11),(29894,7,12),(17861,7,31),(0x16f55f,7,43),(27826,7,52),(14496,8,8),(29081,8,9),(29972,8,10),(29239,8,11),(29833,8,12),(14352,9,9),(29514,9,10),(29213,9,11),(29541,9,12),(14181,10,10),(29600,10,11),(28739,10,12),(14639,11,11),(29484,11,12),(0x9c109,11,26),(0x58fba9,11,35),(0x754d8,11,45),(0x96bb3,11,48),(14371,12,12),(89699,13,13),(61912,13,43),(89026,13,45),(8437,13,52),(0x68f19,14,35),(0x2ec14,14,45),(0x4c73c,16,35),(0x46874,24,31),(0x107df4,24,34),(0xb96a0,24,36),(0x3e22d,24,43),(0xf4b80,24,45),(0x50cda,24,52),(0x284be,25,34),(0x1ec08,26,34),(0x4de1f,26,43),(0x72191,26,45),(14805,28,36),(57635,28,51),(0x6eb24,29,34),(0x4ce33,29,36),(4354,29,40),(0x62e07,29,43),(0x9c1ac,29,52),(0x23619,31,31),(0x171c06,31,34),(0xefd72,31,35),(0x50d30,31,48),(0x7604a,31,49),(0x240b9,31,51),(0xe12e2,34,35),(0x291a2,34,43),(0x150322,34,48),(0x119448,34,51),(0x24ddb,35,36),(0x2dc46,35,40),(0x19f6dd,35,43),(0x26b358,35,45),(0x1e7edf,35,47),(0x6cf2e,35,50),(0x95bad,35,52),(0x1c48d4,36,48),(865,40,40),(3844,40,48),(2458,40,52),(0x1b0ada,43,48),(0x5c5ce,43,52),(0xa96a1,45,45),(33482,45,47),(0xa8a7f,45,51),(0x19a9a,47,47),(0x1cd02,47,50),(0x236924,48,52),(0x81a49,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(32164,![1,-4,0,-2,-2,2,2,3,3,1,0,-3,-4]),(372,![8,-40,32,7,-18,17,14,-38,-27,-19,37,-11,28]),(1414,![40,-14,-5,7,19,0,1,10,-2,-15,-14,2,5]),(344,![2,37,15,40,-23,30,6,-8,1,-40,-17,-13,-30])]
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
theorem conclusion : AffineWireTree.Solves t11811 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11811

namespace W113Vega13.C00.N11813
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11813.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4da52,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13102012b020b04]⟩,⟨2,24598,0x2100100111100,[.raw 2 0x37df55f 8 0x131020b04012b02]⟩,⟨2,0x2571c,0x110201000110,[.raw 2 0x35fdfd7 12 0x1320201340133012d020708]⟩,⟨2,33033,0x1001210111001,[.raw 2 0x1f7757d 12 0x1340133012d020708013202]⟩,⟨2,89074,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013102]⟩,⟨2,16238,0x120100111100,[.raw 2 0x37df55f 8 0x130022204012b02]⟩,⟨2,46101,0x110101011201,[.raw 2 0x35ddd7d 10 0x1340133013006012f02]⟩,⟨2,0x367f6,0x1001010100210,[.raw 2 0x1f777f7 10 0x12f0201340133013006]⟩,⟨2,96031,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12d0205340532052c052b0a22061f021b020d0a071413]⟩,⟨2,297,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020130022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11813.length) := [(2085,0,0),(6523,0,1),(5682,0,2),(4891,0,3),(5946,0,4),(5750,0,5),(5914,0,6),(4487,0,7),(5731,0,8),(6829,0,9),(5090,0,10),(7018,0,11),(4567,0,12),(0x14070c,0,36),(874,0,40),(2668,1,1),(5715,1,2),(6222,1,3),(5697,1,4),(5620,1,5),(5550,1,6),(6256,1,7),(5638,1,8),(5148,1,9),(6095,1,10),(5191,1,11),(6476,1,12),(2817,2,2),(5767,2,3),(5786,2,4),(5693,2,5),(5733,2,6),(5669,2,7),(5704,2,8),(5788,2,9),(5718,2,10),(5774,2,11),(5785,2,12),(2666,3,3),(5875,3,4),(5664,3,5),(5727,3,6),(5026,3,7),(5648,3,8),(6259,3,9),(5431,3,10),(6417,3,11),(5276,3,12),(0x534a0,3,43),(0x12898c,3,49),(2884,4,4),(5607,4,5),(5610,4,6),(5761,4,7),(5624,4,8),(5565,4,9),(5854,4,10),(5674,4,11),(6043,4,12),(91140,4,36),(2918,5,5),(5842,5,6),(5914,5,7),(5852,5,8),(5746,5,9),(5669,5,10),(5553,5,11),(5525,5,12),(2904,6,6),(5990,6,7),(5839,6,8),(5589,6,9),(5727,6,10),(5435,6,11),(5631,6,12),(0x137d81,6,51),(2455,7,7),(5887,7,8),(6617,7,9),(5123,7,10),(6535,7,11),(4570,7,12),(0x158df3,7,34),(73800,7,40),(0x6d702,7,43),(0x9cb62,7,45),(22465,7,51),(2914,8,8),(5740,8,9),(5655,8,10),(5533,8,11),(5519,8,12),(2453,9,9),(6147,9,10),(4787,9,11),(6447,9,12),(2762,10,10),(6338,10,11),(5411,10,12),(0x410afa,10,35),(2434,11,11),(6921,11,12),(0x6c946,11,25),(0x23970,11,26),(0x30b9c,11,33),(0x4cb906,11,35),(0x19dcc3,11,48),(2642,12,12),(0x27921,12,49),(0x198162,12,51),(57318,13,13),(0x43400,13,45),(0x7d709,13,51),(0xc6919,14,35),(0x18ac9,15,51),(0x35539,18,49),(0x4dfd6,22,47),(0x21b81,23,34),(2017,23,40),(0x1df21,23,51),(83516,24,31),(0x92c2c,24,34),(6052,24,40),(0x8668c,24,45),(48542,24,47),(46968,24,50),(1176,25,40),(65496,25,43),(13825,25,45),(0x844c6,26,36),(7030,26,40),(4916,26,50),(0x5cd78,29,35),(0x70d4d,29,36),(0x53837,29,45),(21244,30,51),(73227,31,31),(0x15730c,31,34),(0x1f696,31,35),(21458,31,47),(57593,31,51),(24106,32,34),(0x3738b,32,45),(0xa1d46,34,36),(0x7e11d,34,44),(0x213db,35,40),(0x96bb8,35,43),(0x186d83,35,45),(0x193498,35,48),(0xe2f0c,35,50),(0x1abbb7,35,51),(0x148ec1,35,52),(0x8dc356,36,48),(0x10959f,36,52),(37409,38,45),(59919,40,52),(0x19145,43,44),(0x1a381,43,45),(0xa6ab0,43,48),(0x2d18a,43,51),(0x2a706,45,45),(27720,45,47),(0xb508f,46,49),(0x30795,47,47),(0x5f3b3,47,49),(0x72027,47,50),(0x4b75e,48,50),(0x18f3a0,48,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(857,![1,17,6,11,16,-23,-21,-24,-23,-6,14,25,40]),(48784,![1,3,-4,0,4,0,3,-2,0,-4,0,-2,-1]),(28749,![4,-2,0,2,0,0,0,3,0,-3,2,-3,3]),(271,![40,-20,1,20,-5,-1,-5,31,-1,-28,16,-32,29])]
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
theorem conclusion : AffineWireTree.Solves t11813 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11813

namespace W113Vega13.C00.N11814
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11814
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11814.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x48afd,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13102012b020b04]⟩,⟨2,8148,0x110101011200,[.raw 2 0x35ddd7f 6 0x13002012e02]⟩,⟨2,0x21cf8,0x1001010100210,[.raw 2 0x1f777f7 8 0x12f020130020004]⟩,⟨2,83710,0x1001010100211,[.raw 2 0x1f777f5 6 0x12e02013002]⟩,⟨2,54119,0x2100100111100,[.raw 2 0x37df55f 8 0x131020b04012b02]⟩,⟨2,0x1f923,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12d0201320207020006]⟩,⟨2,0x3bc38,0x110201000110,[.raw 2 0x35fdfd7 10 0x13202012d0207020006]⟩,⟨2,43703,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11814.length) := [(20802,0,0),(41352,0,1),(41630,0,2),(41587,0,3),(42031,0,4),(42037,0,5),(42000,0,6),(41728,0,7),(42026,0,8),(42395,0,9),(42011,0,10),(42221,0,11),(41976,0,12),(0x8624d,0,15),(0x14c7f6,0,35),(0x228468,0,36),(0xe0d99,0,49),(21487,1,1),(43803,1,2),(41202,1,3),(41140,1,4),(41492,1,5),(41492,1,6),(41449,1,7),(41501,1,8),(42113,1,9),(41238,1,10),(41914,1,11),(41379,1,12),(20799,2,2),(41489,2,3),(42249,2,4),(41751,2,5),(42237,2,6),(41495,2,7),(41801,2,8),(40138,2,9),(42203,2,10),(40564,2,11),(41311,2,12),(20775,3,3),(42049,3,4),(42113,3,5),(42036,3,6),(41742,3,7),(42125,3,8),(42471,3,9),(42020,3,10),(42214,3,11),(41940,3,12),(20769,4,4),(41984,4,5),(41742,4,6),(42179,4,7),(41976,4,8),(42676,4,9),(41656,4,10),(42375,4,11),(41981,4,12),(20954,5,5),(41831,5,6),(41933,5,7),(41931,5,8),(42160,5,9),(41930,5,10),(42246,5,11),(42153,5,12),(20836,6,6),(41934,6,7),(41783,6,8),(42511,6,9),(41755,6,10),(42411,6,11),(42183,6,12),(20837,7,7),(41931,7,8),(42294,7,9),(42091,7,10),(42313,7,11),(42194,7,12),(10555,7,40),(20958,8,8),(42195,8,9),(41907,8,10),(42201,8,11),(42178,8,12),(20267,9,9),(42612,9,10),(40997,9,11),(41936,9,12),(20852,10,10),(42396,10,11),(42063,10,12),(0x2e51ad,10,35),(20534,11,11),(41791,11,12),(0x1933a,11,25),(0x4ea1a,11,26),(0x3a2b1,11,29),(14025,11,33),(0x620d50,11,35),(0x13c5e2,11,48),(0x10c378,11,49),(20893,12,12),(0x265ac3,12,35),(0x57deb,12,48),(26209,13,13),(35635,13,29),(72116,13,43),(7582,13,49),(0x5f774,13,52),(39751,14,22),(0x6963e,14,49),(0x50f2b,14,52),(23209,17,52),(32182,22,22),(0x2459a,22,47),(1720,23,40),(12296,24,31),(0x17e849,24,34),(88221,24,36),(14220,24,40),(0x309cd,24,45),(0x504eb,24,49),(3017,25,40),(69269,25,45),(68278,25,52),(0x24e6b,26,36),(17869,26,40),(0x2af4c,26,43),(0x2c680,26,50),(43576,26,52),(69553,27,34),(0x37d46,29,35),(65513,29,36),(31560,31,31),(0xcc17c,31,34),(0x21e7b,32,34),(0x28622,33,52),(24527,34,43),(0xba560,34,44),(0xb3a84,34,48),(0x152a26,34,50),(0x4b783,35,35),(79000,35,40),(0x1fee21,35,43),(0x1004da,35,45),(0x17cec4,35,48),(0x8f347,35,50),(0xa816b,35,51),(0xbbc46,36,44),(0x879b5a,36,48),(0x7e558,36,51),(1262,40,40),(2899,40,43),(955,40,49),(0xb2a92,43,45),(0xac458,43,48),(0x7cd0a,44,45),(0x4d236,44,52),(0xc80ee,45,45),(0x5981f,45,47),(0x14edab,45,48),(0x1c143,45,49),(49654,47,50),(0x7298c,47,52),(0x1bd5cb,48,52),(0x7eb66,49,51),(0x1fe33,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(40750,![1,3,0,1,3,-2,-2,-3,-2,-1,1,3,4]),(271,![5,29,-1,13,26,-25,-19,-32,-25,-10,11,30,40]),(735,![7,17,-40,7,19,6,15,5,6,-40,17,-30,-4]),(499,![34,4,18,40,-14,-5,-9,28,-5,-13,-11,-5,5]),(0x19f9b,![4,-3,-3,-1,1,0,0,1,0,2,1,1,1])]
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
theorem conclusion : AffineWireTree.Solves t11814 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11814

namespace W113Vega13.C00.N11817
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11817
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11817.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xe1ac0b16dc8d7db40e,0x1001020111000,[.raw 2 0x1f7f57f 10 0x1330201310224020206]⟩,⟨2,0x1a1adf760a71b1f20a,0x1001020111001,[.raw 2 0x1f7f57d 14 0x13302000401310130012f022408]⟩,⟨2,0x7b3fda83312af39304,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020131020204]⟩,⟨2,0x19975058906e19a4da,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12d0201310224020206]⟩,⟨2,0x133b94a6771f691c1e,0x1001200111001,[.raw 2 0x1f7f57d 14 0x12d02000401310130012f022408]⟩,⟨2,0x42b83360974e6e2c32,0x1001010200110,[.raw 2 0x1f77fd7 16 0x12f0201310130012d0224022302000c]⟩,⟨2,0x1827f30d65efdde858,0x1001010100210,[.raw 2 0x1f777f7 8 0x12f020130020004]⟩,⟨2,0xb033ea63b2332601c,0x1001010100211,[.raw 2 0x1f777f5 6 0x12e02013002]⟩,⟨2,0x44f46d17a76274fa50,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x172b1aa1906a7ddd60,0x110101011200,[.raw 2 0x35ddd7f 6 0x13002012e02]⟩,⟨2,0x74dbcb6200e00e6e6,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020304]⟩,⟨2,0x25adc34c2ef8da629a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1330224020206013102]⟩,⟨2,0x17dcd42923d823d79e,0x1002100111001,[.raw 2 0x1fdf57d 12 0x12d02000401310130012f06]⟩,⟨2,0xbcbd97d54b83eb756,0x1001010200111,[.raw 2 0x1f77fd5 14 0x12e0201310130012d022402230a]⟩,⟨2,0x34bab5bf0e44babdf8,0x1001020100110,[.raw 2 0x1f7f7d7 14 0x12f02013301310130022402000a]⟩,⟨2,0x13c29eaceac8f15bb0,0x111021000011,[.raw 2 0x357dff5 10 0x1310201330224020206]⟩,⟨2,0x253af453fc7276d146,0x110121000111,[.raw 2 0x35ddfd5 10 0x1310224020206013302]⟩,⟨2,0x7d4669a18336db80c,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩,⟨2,0x23dcc49d6cb20d4496,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x6e272e11cce94cc58,0x110101211000,[.raw 2 0x35ddd7f 14 0x1310130012d022402230a012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11817.length) := [(0x2f8c37e798c24b13d4,0,40),(0x15fe260bac5732c9858,1,33),(0x1879aac02f2fdccb0ec,3,13),(0xd70b367e5f413f0088,3,16),(0x2121a8b127dced3f44c,3,33),(0x1810e2b4f8a7c275db4,12,26),(0x4ba67b2aaa7ac0bfb6c,12,33),(0x54e4de62e60b56568c,13,14),(0x202f4ce064789061b4,13,43),(0x22ca9c24f2ef4304f82,13,51),(0x1294a0f49f06dae047c,14,35),(0xf7ad759f80b2f1666e,14,43),(0xae3ab75664a1fd44ca,14,47),(0xf745e5c41af9b89498,14,49),(0x12b9ae8dbaf6fe3c344,14,50),(0xd8f712839dd46d9218,15,45),(0x9fecbaada50abeee8,16,22),(0x7642295bad3a812e76,16,51),(0x1d6cc9c0a163e0d029c,17,36),(0x33237e4a0f6ce19d22,17,50),(0x372ea3b94999cc150,18,43),(0xe11b723a79b464dc14,18,50),(0x465781d23422058884,18,51),(0x1e3401d59bfe06e2f8,19,33),(0xc4c3afa0aadfb93b2,19,51),(0x218d1265ac03450eb8,21,35),(0xd8814252ce248f521e,21,49),(0x5aa018956162f8130,22,22),(0x6bd104bc97d1ba734c,22,35),(0x3ad698551c5ec270e54,22,36),(0xffe12aaf6e7797e4,22,40),(0x2ef4662a7315a4aab0,22,46),(0xd34a598f3277f76024,22,50),(0x2278746e3d194d25758,24,34),(0x19e9a39dad78b885d68,24,45),(0xe4f8555db12077f94,24,47),(0x13e6edf3b7f90122f4,25,29),(0x2484af8ea04604827e,25,43),(0x23f538eda7ca04fbf8a,25,45),(0x27f968e74616deb9b70,26,35),(0x579a77db40388e87c2,26,51),(0x4362864e4afbd70db4,27,36),(0xa8568ba7fcb3c5d4dc,27,44),(0x41da6c919d58e75af8,29,29),(0x1f86884b00343f4348,31,31),(0x36212eab889ac42993c,31,36),(0x22b3fbd2afd2040c50,32,32),(0x52b76f58e35f5d5934,32,36),(0x83932963dfa82de26,32,40),(0x1a4ab18b314ba64b8,32,42),(0x5de01c2880c87e7d74,32,44),(0x6dc2ad49b9fae988c,33,33),(0x2981c580b869e22489c,33,35),(0x6f06a9be969a7fea0e,33,45),(0xda618bdb2f0cea572a,33,50),(0x1a4ef7478ec7422d0b0,33,51),(0x76ea70613f6e1d4f94,35,38),(0x11aca08d600109a45a,35,40),(0x4b3638ff5a2f2edfea,36,38),(0xe4f363f884ef44fe4,36,39),(0x1d974dd5d787410aaa,38,45),(0x5bc859c7d51ed70c1,39,47),(0xfc990e0e5f0367ce0,39,48),(0x34729f8fb72a0f9e4,39,50),(0x1c91c36822ea39148,39,51),(0x12e34a06e8433fd596,40,43),(0x18963739905a6da35d,41,45),(0x3d4e5bb2e45a7a66a,42,44),(0x7848f9c5d99510ae1,42,47),(0x2e790144a6eaf0409b,42,49),(0x150a57d4101e0288d35,47,47),(0x14759feac39b0d9276d,49,50)]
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
theorem conclusion : AffineWireTree.Solves t11817 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11817

namespace W113Vega13.C00.N11820
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11820
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11820.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x51656852e90,0x1001010111002,[.raw 2 0x1f7757f 6 0x13502013302]⟩,⟨2,0x4256fd71ca0,0x2100100111100,[.raw 2 0x37df55f 8 0x132020304012b02]⟩,⟨2,0xe8b1e4e9ac,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020304013102]⟩,⟨2,0x5f3db5a1d84,0x1001020111001,[.raw 2 0x1f7f57d 12 0x1350201310130012f022408]⟩,⟨2,0x5bb8e935e54,0x120100111100,[.raw 2 0x37df55f 8 0x130022204012b02]⟩,⟨2,0x12a64294a6c,0x110101011200,[.raw 2 0x35ddd7f 6 0x13002012e02]⟩,⟨2,0x4068adbe4cc,0x1002010100110,[.raw 2 0x1ff77d7 10 0x12f020134020a020306]⟩,⟨2,0x9dc62c5a690,0x1001010200110,[.raw 2 0x1f77fd7 14 0x12f02013402240223020a02030a]⟩,⟨2,0x525c268eef4,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12d020133020704]⟩,⟨2,0x3a9225e4c74,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1350130012f022408013102]⟩,⟨2,0x2ecfb25110,0x112011000011,[.raw 2 0x35f5ff5 8 0x13102012d020204]⟩,⟨2,0x1a6d0eedbf8,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020130022204]⟩,⟨2,0x365b458524,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x171da12039a,0x110101200110,[.raw 2 0x35ddfd7 18 0x13301310130012f012d022402230e013502]⟩,⟨2,0x206fa74e3de,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302013502]⟩,⟨2,0x6e3996c720,0x110201000111,[.raw 2 0x35fdfd5 8 0x13302012d020704]⟩,⟨2,0x4c65ea09178,0x111021000011,[.raw 2 0x357dff5 12 0x1310201350130012f022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11820.length) := [(0x2009549d57d8,1,13),(0x6d79e59d310,1,25),(0xe9a085f174e8,3,3),(0x862ae3a51b78,3,13),(0x6e7f75a440bc,3,36),(0x1bea16b70d10,3,53),(0x51353d79dc04,4,45),(0x287a7ff67634,10,43),(0x185397790d9e,12,53),(0x1717e3844010,13,50),(0x1a4660e9fa0,14,50),(0x1ea90f56064,15,45),(0x8da97139e24,21,35),(0x31a55499c52,21,47),(0x5eb9c2a79100,22,36),(0x578b125042,22,40),(0x24d72e75fec,22,43),(0x1018817bd492,22,47),(0xa19f0476e9a,22,53),(0x2417404be558,24,34),(0x4430db8f839c,24,35),(0x47f09c3e1578,24,36),(0xfcd7eddd640,24,45),(0x77da563ff9a,24,52),(0x7bed511d64,25,35),(0x1615ed4d1a5c,25,45),(0x213089e0454,26,35),(0x6f8596d2aa6,26,45),(0xcb401bd76a,29,47),(0x64dc2479f0,31,32),(0x4b95c922adbc,31,36),(0x24a473549c78,31,47),(0x382c34babfb0,31,48),(0x28acfdaad098,32,35),(0x28fbdc61ce24,32,36),(0x130f4b2f436,32,40),(0x5bf510281c0,32,49),(0x54274c4f566,32,52),(0x12023aaaf570,33,35),(0x5bba95f1e7c,33,36),(0xf37aba09488,33,47),(0x16959485062a,33,50),(0x53f3354b3c38,34,36),(0x59aa9ccb7a,34,40),(0x1b8219239478,34,44),(0x1ec576ecf4a0,34,52),(0x261f77fe6e1c,34,53),(0x1277c553bc,35,38),(0x309c038fd0e8,35,43),(0x816d6fb7fd00,35,48),(0x257fd0955f86,36,45),(0x558f661164da,36,48),(0x12e4731371c,36,49),(0xa23ae127766c,36,52),(0x2f98da15764,39,47),(0x8c11b6e6d,40,40),(0xca139f3a20,40,52),(0x36a9d6e17272,43,43),(0xf04d3d92542,43,48),(0x1943db1fad0a,43,50),(0x3722a745ef74,43,52),(0x12f20bafb238,44,45),(0x2d60bdefe926,45,45),(0x3e456a7db345,45,47),(0xb77f409ba3da,45,48),(0x7e5f59e0a42,45,50),(0x12e21b0d22e8,47,47),(0x2201dd8f75ea,47,51),(0x183f9f99b460,47,52),(0xd4e4e8bd1a8,48,49),(0x4724b3f53fec,48,51),(0x297f81925ab6,49,52),(0x166dfa3f2068,50,50),(0x1d23c808448c,52,52),(0x21181c54df8,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11820 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11820

namespace W113Vega13.C00.N11821
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11821.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x30b10,0x110201000110,[.raw 2 0x35fdfd7 10 0x13502012d0207020006]⟩,⟨2,99996,0x2100100111100,[.raw 2 0x37df55f 8 0x132020304012b02]⟩,⟨2,59381,0x120100111100,[.raw 2 0x37df55f 8 0x130022204012b02]⟩,⟨2,32495,0x110101011201,[.raw 2 0x35ddd7d 8 0x130020004012f02]⟩,⟨2,43857,0x112101011001,[.raw 2 0x35ddd7d 10 0x134020a020306012f02]⟩,⟨2,64388,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013102]⟩,⟨2,3875,0x1001210111001,[.raw 2 0x1f7757d 10 0x12d0207020006013502]⟩,⟨2,80401,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020304013102]⟩,⟨2,52071,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020131020204]⟩,⟨2,21244,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12d020133020704]⟩,⟨2,11073,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013302]⟩,⟨2,0x2885d,0x1001010100210,[.raw 2 0x1f777f7 8 0x12f020130020004]⟩,⟨2,11818,0x1001010200110,[.raw 2 0x1f77fd7 14 0x12f02013402240223020a02030a]⟩,⟨2,85310,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020130022204]⟩,⟨2,63514,0x112011000011,[.raw 2 0x35f5ff5 8 0x13102012d020204]⟩,⟨2,5156,0x110201000111,[.raw 2 0x35fdfd5 8 0x13302012d020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11821.length) := [(5974,0,0),(15473,0,1),(15894,0,2),(0x121967,0,3),(15508,0,4),(16170,0,5),(14917,0,6),(13883,0,7),(15971,0,8),(15839,0,9),(15772,0,10),(15773,0,11),(14935,0,12),(0x59c713,0,35),(0x575102,0,36),(10221,0,40),(5898,1,1),(15291,1,2),(16276,1,3),(16339,1,4),(16474,1,5),(14270,1,6),(16538,1,7),(16799,1,8),(15572,1,9),(15527,1,10),(14998,1,11),(15876,1,12),(6416,2,2),(15561,2,3),(16648,2,4),(15799,2,5),(16756,2,6),(14827,2,7),(15733,2,8),(13787,2,9),(17146,2,10),(15823,2,11),(15003,2,12),(6925,3,3),(0x551be4,3,4),(15272,3,5),(15889,3,6),(16138,3,7),(14600,3,8),(15310,3,9),(15742,3,10),(16148,3,11),(14282,3,12),(0x28a9e,3,13),(0xd4c3d,3,22),(1129,3,26),(96965,3,43),(0x440122,3,48),(0x1e881c,3,50),(6888,4,4),(15059,4,5),(15559,4,6),(16141,4,7),(14863,4,8),(16342,4,9),(15382,4,10),(15145,4,11),(14337,4,12),(0xe329c,4,49),(0x37632,4,52),(7187,5,5),(15320,5,6),(16095,5,7),(14597,5,8),(15852,5,9),(15270,5,10),(15770,5,11),(16031,5,12),(6798,6,6),(16513,6,7),(15786,6,8),(16500,6,9),(14319,6,10),(16137,6,11),(15993,6,12),(6171,7,7),(15810,7,8),(14465,7,9),(15187,7,10),(14580,7,11),(16198,7,12),(0xd8db2,7,34),(7122,8,8),(15625,8,9),(15786,8,10),(15858,8,11),(15506,8,12),(7075,9,9),(16150,9,10),(15584,9,11),(15409,9,12),(6447,10,10),(14984,10,11),(16629,10,12),(56868,10,52),(6290,11,11),(16402,11,12),(0x23ded,11,26),(0x1a2709,11,48),(6107,12,12),(0x899f9,12,34),(45467,13,52),(17858,14,34),(40723,15,52),(0xbbcd1,22,35),(0x975f3,22,36),(0xb1c19,24,34),(0x32b7e,24,35),(0x88d67,24,36),(0xcbd93,24,45),(0x254e4,26,36),(17582,26,40),(44271,26,50),(0x2f1b0,26,53),(0xcb921,31,34),(0x5da21,31,45),(0x784d9,32,35),(0x132027,32,36),(0x27bb0,33,36),(56580,33,50),(68106,33,53),(0x7632f,34,44),(0xa8de9,34,47),(0xf90af,34,48),(0xa97de,34,50),(0x35e3c,34,52),(29941,35,40),(0x134211,35,43),(0x482a8a,35,45),(0x2c740e,35,48),(0x9bc97,35,50),(0x1a959a,35,52),(0x1573bb,36,45),(0x657a75,36,48),(0x1c8cef,36,52),(10062,40,43),(4590,40,45),(1364,40,52),(0x135e9e,43,45),(0x54872,43,49),(0x4ccf2,44,45),(0x85384,45,48),(0x1dee87,45,52),(0x354a7,47,48),(0x1873a4,48,49),(0x10c028,48,52),(0xafeed,49,52),(87357,50,50),(0x26750,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1165,![18,-40,14,-2,-20,9,1,13,8,5,5,-15,0]),(19985,![3,-1,2,0,1,-2,-1,-2,-2,0,1,2,4]),(199,![28,13,-17,0,2,4,32,-24,3,-18,-4,-40,10]),(1030,![32,-19,-40,-17,26,13,4,13,13,-30,8,38,-23]),(1999,![10,14,17,-40,-12,3,8,3,-23,-1,1,4,-13]),(604,![2,-40,-6,0,-7,15,-3,33,13,9,22,-19,-29]),(491,![25,-14,-33,5,25,-17,10,13,-18,-14,36,2,40]),(838,![34,-18,28,2,2,-12,-28,29,1,18,-40,-8,31]),(707,![33,40,2,-24,-33,-27,12,36,-26,10,13,16,-28])]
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
theorem conclusion : AffineWireTree.Solves t11821 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11821

namespace W113Vega13.C00.N11823
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11823
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11823.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xad9797575c7e80,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013102]⟩,⟨2,0x1bcfeff6bfa50438,0x2100100111100,[.raw 2 0x37df55f 8 0x132020304012b02]⟩,⟨2,0x4f53741be3420dc,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1fdad086b6464100,0x112011000011,[.raw 2 0x35f5ff5 8 0x13102012d020204]⟩,⟨2,0x669de74e2306380,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x98bf31bc2054ec8,0x120100111100,[.raw 2 0x37df55f 8 0x130022204012b02]⟩,⟨2,0x293b9fc3ba5fd9ca,0x110201000111,[.raw 2 0x35fdfd5 8 0x13302012d020704]⟩,⟨2,0x261fa6382740de6,0x110101211000,[.raw 2 0x35ddd7f 14 0x1310130012d022402230a012e02]⟩,⟨2,0xa5b31f22a3d00e0,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12d020133020704]⟩,⟨2,0x1453df20b0d2ae2e,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013302]⟩,⟨2,0xeccb21d9778a664,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020131020204]⟩,⟨2,0x4b53d7cc45807bc,0x1001010111020,[.raw 2 0x1f7757f 12 0x1350134012d020708013302]⟩,⟨2,0x2c4c21dc562c0dde,0x1001010200110,[.raw 2 0x1f77fd7 16 0x12f0201310130012d0224022302000c]⟩,⟨2,0x46d5195dcfde080,0x1001010200111,[.raw 2 0x1f77fd5 14 0x12e0201310130012d022402230a]⟩,⟨2,0x81b5dabe8159d7a,0x110101011021,[.raw 2 0x35ddd7d 12 0x1350224020a020308012f02]⟩,⟨2,0x248905b926081f2,0x110101011200,[.raw 2 0x35ddd7f 6 0x13002012e02]⟩,⟨2,0x1f8c735ca5cfeb78,0x101001010021,[.raw 2 0x377ddfd 23 0x135021934322404210219021702150e140410020f4113]⟩,⟨2,0x9acd2b9914797bc,0x110211000111,[.raw 2 0x35f5fd5 8 0x133020704012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11823.length) := [(0x6a5d7d9e7fc50400,0,31),(0x29f5cf1be06c495a,0,40),(0x9e8d49e5d9e0d2ee,0,50),(0xe83ea2dc8d5d2030,3,12),(0x97cefbd9c4eb4b4,3,15),(0x4f1e9990193c02c,3,18),(0x1dfda40862084b190,3,50),(0x1902ca96a7a10829e,3,52),(0x6c3b51710da72250,10,49),(0x1d1f08938a73f16,13,40),(0x1c7a01e0de9e81ec,13,53),(0x4f37a4ab89bdb68,14,34),(0x5eb4a741c798371c,14,36),(0xfbfe3d2c03883e,14,40),(0x10cd24c60827ee3fc,14,52),(0xdfa69e1ced8640c8,14,53),(0xbd62d97b71cfb0c,15,15),(0x59a349b622c9b1c,15,31),(0x2a81915e98020312,16,48),(0x3e6e68b02dae93c,16,52),(0x69583d29062d129c,17,36),(0x3c06ccfc1cc5d960,17,45),(0x40e13efc1430fa4,17,52),(0x542c11316b08c0d6,18,52),(0x2dc6dfdcebcb8148,18,53),(0x78968a46633e1640,21,35),(0xf550c025cb553a,21,43),(0x2656d31025501df8,22,35),(0x10ff4bf10db7e50f8,22,36),(0x8f4ecbdf3dcf258,22,52),(0x6dd3046ff8bac3c4,23,45),(0x38129385145fb578,24,35),(0x49696e27187597f6,24,45),(0x2e2b2abd594e90a4,24,47),(0x86c1c4b6515ac4a8,24,49),(0x38b62b7963338712,25,45),(0x8529866aafd8078,26,35),(0x656d50e6aa5ce4a,26,50),(0x3848820be4e19874,26,52),(0x742f7b1a396ee5c,26,53),(0x569dd7338fc4da7c,27,36),(0x7a43da0e02b2bb2,27,49),(0x6cf913c2bfa2d248,28,35),(0x25964679837baa12,28,43),(0x7cdf9a4b2b5bba2c,29,35),(0x2ba87643d6cd6450,29,47),(0x1c31d6fc7b95bbb0,31,33),(0x843c8ca5e5774cf4,31,34),(0x4f13ccf059b134c8,31,36),(0x39eb9ec4010afa62,31,48),(0x20c5133684d9bf30,31,50),(0x3036ebb4617c7f28,31,52),(0x122fb8a9e3a4e0b0,32,32),(0xc592b0fa271c5d38,32,36),(0x9ff47a085c31470,32,43),(0x1c5214f7eafda614,33,35),(0xf49e615803510fe0,33,53),(0x9975d075755065c,36,48),(0x967116ea121c26,39,43),(0x56f4a330589462,40,40),(0x131cb9ce6376cbde,40,48),(0x63e3dab37c4a86,40,50),(0xafc76102b656dec,40,53),(0xa7ea588079781d,42,43),(0x88be8f8b0db87aa3,43,43),(0x1f526f7ce2284e35,43,49),(0x4854fff6cb2470c,44,45),(0x829a83d0472a09aa,45,47),(0x1ab25abe8dd6a1154,45,48),(0x1198b29cbc0d7031,47,47),(0x1c9c8eb5c4da80ec,49,49),(0x8688c12cb6e4c3fd,50,50),(0x9db67a43f80d892c,50,53),(0x925767022fdd53ab,51,51)]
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
theorem conclusion : AffineWireTree.Solves t11823 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11823

namespace W113Vega13.C00.N11825
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11825
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11825.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x276f7,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013102]⟩,⟨2,55188,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013302]⟩,⟨2,27688,0x2100100111100,[.raw 2 0x37df55f 8 0x132020304012b02]⟩,⟨2,90760,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020304013102]⟩,⟨2,21816,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12d0205360534053305320a24041f041b020d1411]⟩,⟨2,2146,0x1001200111001,[.raw 2 0x1f7f57d 14 0x12d02000401310130012f022408]⟩,⟨2,77796,0x1001010200110,[.raw 2 0x1f77fd7 16 0x12f0201310130012d0224022302000c]⟩,⟨2,33804,0x112011000011,[.raw 2 0x35f5ff5 8 0x13102012d020204]⟩,⟨2,0x278aa,0x1001010100210,[.raw 2 0x1f777f7 8 0x12f020130020004]⟩,⟨2,92736,0x211011000011,[.raw 2 0x3d75ff5 8 0x131020132020304]⟩,⟨2,58427,0x120100111100,[.raw 2 0x37df55f 8 0x130022204012b02]⟩,⟨2,35759,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020304]⟩,⟨2,0x1f1ea,0x110201000111,[.raw 2 0x35fdfd5 8 0x13302012d020704]⟩,⟨2,25038,0x110101011201,[.raw 2 0x35ddd7d 8 0x130020004012f02]⟩,⟨2,6737,0x110211000110,[.raw 2 0x35f5fd7 14 0x1310130012f022408012d020004]⟩,⟨2,21150,0x110211000111,[.raw 2 0x35f5fd5 21 0x5360534053305320a24041f041b020d1411012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11825.length) := [(1817,0,0),(7127,0,1),(7022,0,2),(0x3b4646,0,3),(4026,0,4),(5349,0,5),(4661,0,6),(6523,0,7),(6955,0,8),(6635,0,9),(5374,0,10),(5814,0,11),(5165,0,12),(0xa38d55,0,35),(0x7f1002,0,36),(0x9ffb6,0,50),(2228,1,1),(3621,1,2),(5137,1,3),(7681,1,4),(6041,1,5),(6350,1,6),(5336,1,7),(4293,1,8),(5472,1,9),(7497,1,10),(6509,1,11),(6220,1,12),(2088,2,2),(5086,2,3),(6614,2,4),(6539,2,5),(6873,2,6),(7121,2,7),(6201,2,8),(4979,2,9),(5996,2,10),(5166,2,11),(4741,2,12),(0x152663,2,36),(2124,3,3),(6170,3,4),(6269,3,5),(6177,3,6),(5583,3,7),(6642,3,8),(4966,3,9),(0x4cdf0a,3,10),(5464,3,11),(5371,3,12),(0x2e8ee,3,13),(16816,3,22),(0xd9598,3,26),(0x6956a,3,43),(0x79d36,3,45),(0x266214,3,48),(0x3485c4,3,50),(0xe94c4,3,52),(2282,4,4),(4837,4,5),(4843,4,6),(5399,4,7),(6244,4,8),(7198,4,9),(5630,4,10),(6210,4,11),(5597,4,12),(0x23a683,4,49),(2343,5,5),(5331,5,6),(7056,5,7),(6834,5,8),(6048,5,9),(5352,5,10),(5069,5,11),(6177,5,12),(2419,6,6),(6476,6,7),(6400,6,8),(5663,6,9),(5789,6,10),(5495,6,11),(6358,6,12),(0xd7fa8,6,45),(2452,7,7),(6079,7,8),(4963,7,9),(4299,7,10),(5140,7,11),(4866,7,12),(0x3d26b,7,45),(2325,8,8),(4972,8,9),(5510,8,10),(5488,8,11),(5772,8,12),(2163,9,9),(6863,9,10),(6006,9,11),(7381,9,12),(2540,10,10),(6480,10,11),(5751,10,12),(3033,11,11),(6500,11,12),(0x3ce03,11,33),(1855,12,12),(0x10be77,12,35),(0x5cece,14,35),(0x1d518,17,45),(0x2eaff,18,52),(0xa277c,22,36),(0x556fb,23,45),(0x211d3,24,35),(0x24ebb,24,36),(0x7f3aa,24,45),(0x18f85,24,47),(40212,25,45),(31590,25,49),(0x5fcd0,26,36),(589,26,40),(83424,29,36),(0x1df23,31,45),(71724,31,47),(0x7f8c8,33,36),(6115,33,50),(0x3cc941,34,36),(0x40580,34,44),(0x1c88e2,34,47),(73063,34,54),(0xe05c1,35,43),(0x209815,35,45),(0x5432c1,35,48),(0x10ba61,35,50),(0x412bb,35,53),(67695,35,54),(0x876225,36,48),(0x12dd62,36,54),(2446,39,52),(9674,40,52),(0x3d7db,44,45),(0x10eb22,45,48),(0xb3a20,45,50),(0x18236d,45,54),(0x294df,47,47),(0x6fce7,47,48),(0x10107c,47,52),(88988,48,49),(0x2175a8,49,54),(0x8169c,50,50),(0x6f5f7,50,54),(0x625da,52,53),(0xbc35f,52,54),(0x1bab7,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(617,![11,13,11,2,-3,-4,31,-40,-11,-8,-7,-16,26]),(252,![27,-16,-19,17,32,-15,4,29,-34,2,-1,18,40]),(666,![10,40,-22,0,18,-7,12,-23,-12,-11,-5,4,28]),(610,![11,5,32,1,-9,24,18,-36,-6,2,-40,0,-21]),(38065,![3,-4,-4,-2,3,3,2,0,-1,-2,1,0,-2]),(378,![32,-40,-36,-20,30,28,25,-4,-13,-17,11,1,-19]),(263,![12,9,-26,-10,-4,-31,19,2,23,40,-16,-8,-26]),(697,![4,-3,-3,40,1,-1,6,1,-34,24,10,8,-7]),(401,![11,-40,40,0,-23,31,12,24,28,-27,-36,-31,-29]),(146,![37,-17,8,0,19,-7,5,-13,-13,-29,7,-16,40])]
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
theorem conclusion : AffineWireTree.Solves t11825 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11825

namespace W113Vega13.C00.N11826
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11826
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11826.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,57375,0x2100100111100,[.raw 2 0x37df55f 8 0x132020304012b02]⟩,⟨2,0x1a1c3,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013102]⟩,⟨2,0x224e5,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020304013102]⟩,⟨2,50140,0x211011000011,[.raw 2 0x3d75ff5 8 0x131020132020304]⟩,⟨2,0x371cf,0x110201000111,[.raw 2 0x35fdfd5 8 0x13302012d020704]⟩,⟨2,71573,0x112011000011,[.raw 2 0x35f5ff5 8 0x13102012d020204]⟩,⟨2,14105,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013302]⟩,⟨2,5721,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020304]⟩,⟨2,2937,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020130022204]⟩,⟨2,41292,0x120100111100,[.raw 2 0x37df55f 8 0x130022204012b02]⟩,⟨2,73344,0x1001010200110,[.raw 2 0x1f77fd7 16 0x12f0201310130012d0224022302000c]⟩,⟨2,0x2d23c,0x1001010100210,[.raw 2 0x1f777f7 8 0x12f020130020004]⟩,⟨2,25413,0x110211000110,[.raw 2 0x35f5fd7 14 0x1310130012f022408012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11826.length) := [(4843,0,0),(8594,0,1),(9465,0,2),(0x454293,0,3),(8194,0,4),(9240,0,5),(7971,0,6),(8200,0,7),(8982,0,8),(8809,0,9),(8349,0,10),(9382,0,11),(9135,0,12),(0x95f9cc,0,35),(0xc8ae01,0,36),(0x214f5,0,54),(5303,1,1),(8125,1,2),(7529,1,3),(8124,1,4),(7435,1,5),(9397,1,6),(9928,1,7),(8930,1,8),(9470,1,9),(9243,1,10),(8204,1,11),(8487,1,12),(4856,2,2),(9239,2,3),(8013,2,4),(9549,2,5),(8184,2,6),(7939,2,7),(9082,2,8),(8972,2,9),(8213,2,10),(9268,2,11),(8826,2,12),(0xa9be3,2,36),(0x5c75f,2,54),(5068,3,3),(9910,3,4),(9809,3,5),(8431,3,6),(7311,3,7),(8386,3,8),(8019,3,9),(8735,3,10),(9635,3,11),(9716,3,12),(75303,3,13),(0x1b1c4,3,14),(0x1d03f,3,22),(0x98c9e,3,24),(63934,3,26),(0x52316,3,29),(0x53b44,3,35),(0x133686,3,43),(0x5302e1,3,48),(0x151f68,3,50),(5948,4,4),(8767,4,5),(9318,4,6),(8528,4,7),(7800,4,8),(7933,4,9),(9487,4,10),(9516,4,11),(9673,4,12),(0x8d3d5,4,49),(5170,5,5),(8178,5,6),(7900,5,7),(8974,5,8),(7943,5,9),(8543,5,10),(8902,5,11),(9405,5,12),(4937,6,6),(9277,6,7),(8648,6,8),(8980,6,9),(9382,6,10),(8313,6,11),(8537,6,12),(6130,7,7),(9516,7,8),(9615,7,9),(8869,7,10),(7582,7,11),(7273,7,12),(0xe45fd,7,45),(4670,8,8),(9143,8,9),(8521,8,10),(8375,8,11),(8296,8,12),(5155,9,9),(8338,9,10),(9084,9,11),(7576,9,12),(4777,10,10),(8451,10,11),(9284,10,12),(5142,11,11),(9155,11,12),(0x3fc4d,11,48),(5199,12,12),(0x2ca79b,12,35),(0x2d3b8,12,45),(10353,13,25),(0x31893,13,49),(39696,14,45),(0x2a820,18,52),(0x6c9a5,22,36),(0x572c7,23,35),(0x834f2,23,45),(0x440b7,24,45),(5963,24,54),(0x6006a,26,35),(0x38a61,26,36),(32401,26,49),(0x7aa76,26,54),(0x19143,31,34),(0x5f8b7,31,47),(17090,31,54),(0x19dfa,32,47),(0x4d97f,33,36),(0xaf258,33,49),(40127,33,50),(0xccba8,34,44),(0xb0349,34,47),(0x5c241,35,36),(46801,35,40),(0x8b4f3,35,43),(0xda165,35,45),(0x51d4ea,35,48),(0x44c07,35,52),(96065,35,53),(0x37140,36,43),(0x93fed1,36,48),(0x6d7ff,36,50),(0x1f8ba,36,54),(83038,43,45),(0xf78a4,44,45),(0x7bbf0,44,50),(0x9f8b5,45,47),(0x13599a,45,48),(0x34e4b,45,53),(0x3a073,46,52),(0x78e92,47,47),(0xa7166,47,48),(0xc34ef,47,52),(0x8a895,48,49),(0xcf091,48,54),(0x4f5f3,50,54),(64605,51,52),(0x52245,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1005,![12,26,7,9,2,-12,16,-40,-12,-7,-15,-1,30]),(242,![36,-10,30,3,-40,14,-38,-10,14,14,-29,21,-5]),(18,![5,21,-4,-17,-36,11,-6,14,11,-24,12,-40,19]),(310,![4,11,-21,1,40,-14,-8,26,-12,-10,7,9,14]),(73897,![2,4,0,0,0,-1,1,-3,-1,-1,-1,0,0]),(306,![7,-37,11,36,26,34,-12,-40,-10,-31,1,13,29]),(44794,![1,2,3,0,-4,2,0,-3,2,-1,-3,-1,-3]),(944,![7,15,-1,3,0,-14,0,-40,-14,-1,10,17,23]),(739,![1,9,1,-8,-8,-16,5,7,-16,40,-10,11,-14])]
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
theorem conclusion : AffineWireTree.Solves t11826 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11826

namespace W113Vega13.C00.N11830
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11830
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11830.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x10293200a6bbe36c21a,0x1001020111000,[.raw 2 0x1f7f57f 17 0x135021e3305311e2c01290a24161f3c0d]⟩,⟨2,0x7039d49bb8af43af9e,0x1000120111100,[.raw 2 0x1fdf55f 27 0x14350a3405330a300a2f052c1e24041f02190218020f1e17013102]⟩,⟨2,0x88477cb5e81fea915c,0x1001010121000,[.raw 2 0x1f7777f 22 0x135024133412c022914240a233021041d020d018211]⟩,⟨2,0x4cb64a5b41c7b1a068,0x1001020111001,[.raw 2 0x1f7f57d 14 0x13502000401310130012f022408]⟩,⟨2,0x284c68de0572b4671a,0x1001010200110,[.raw 2 0x1f77fd7 16 0x12f0201310130012d0224022302000c]⟩,⟨2,0x8c92cc98ec7ffdf53c,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020131020204]⟩,⟨2,0xfe2843626ca047d42,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12d021e3305311e2c01290a24161f3c0d]⟩,⟨2,0xe78b2597fb0620e490,0x1001020100110,[.raw 2 0x1f7f7d7 14 0x12f02013501310130022402000a]⟩,⟨2,0x25e01b9379b798ec1a,0x1001010100211,[.raw 2 0x1f777f5 6 0x12e02013002]⟩,⟨2,0x61039b1dfbd941ff8,0x1012010000111,[.raw 2 0x1df7fd5 12 0x133020132012d012c020b08]⟩,⟨2,0x1645e473b435714c46,0x102101110000,[.raw 2 0x37dd5ff 12 0x131012d012c060133020304]⟩,⟨2,0x4923009904b583536,0x1112010000111,[.raw 2 0x15f7fd5 12 0x133020b040132012d012c06]⟩,⟨2,0x245e6b41adc3d407a0,0x111021000011,[.raw 2 0x357dff5 27 0x1310214350a3405330a300a2f052c1e24041f02190218020f1e17]⟩,⟨2,0x5229400afa95e02e5e,0x120101111000,[.raw 2 0x37dd57f 14 0x1310130012d022402230a013302]⟩,⟨2,0x1c9b011535d3435ac6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1740e9257df4f5d122,0x2101111000,[.raw 2 0x3fdd57f 12 0x132012d012c060133020b04]⟩,⟨2,0x74a0700a21caad730,0x101101210000,[.raw 2 0x375ddff 16 0x131012d012c06013302240223020308]⟩,⟨2,0x11db4b375a34fcc386,0x120100111100,[.raw 2 0x37df55f 8 0x130022204012b02]⟩,⟨2,0x1864aa9ce9cb27e758,0x110211000111,[.raw 2 0x35f5fd5 17 0x1e3305311e2c01290a24161f3c0d012d02]⟩,⟨2,0x535f73e8096c3cff3a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11830.length) := [(0xfecde98750ebdeaec,1,33),(0x228beff5cceb3061928,3,13),(0xc56c86028a84fda0c4,3,16),(0x63b9423b7c5d65e93c,11,13),(0x2db5e05fa2f172141c,11,16),(0x21fecaf5264ade61adc,12,13),(0x6af93852382d0359b8,12,26),(0x4b230a73e676c37f960,12,33),(0xa684ba89422224814,13,14),(0xb3af60fabf1ea5f124,13,18),(0xc94aa56b243cd5011c,13,33),(0x179edc4f0dc46a1554,13,45),(0x1cc57ff67f4ae8fff22,13,53),(0x9cf79545c58d197448,14,14),(0x19b82b4f1aff2071c8,14,16),(0xb44c362a5ef62f4f5c,14,35),(0x1fba84234a29b555f6e,14,47),(0xe4ffa594aaf211e09c,15,35),(0x4107758357fd6340fc,15,45),(0x23d08db4398e692710,16,31),(0x2c11ec320315c5bfe0,16,33),(0x8e46a0ac6fd5c2f940,16,48),(0x8e46a0ac6fd5c2f940,16,52),(0x9994e45a8686c0ee12,16,53),(0x4e57dff47a31a2d8694,17,36),(0xb220b9bf0e4e715126,18,44),(0x7e257c372dc74dbb28,18,52),(0x3b1d4972e3141afdc2,19,52),(0x32c23eaba477672e24,19,53),(0x115917108e6ea0280f8,22,34),(0x624ef38128cfa5122b4,22,36),(0xa0bdddc7609cbeee7e,22,52),(0x3250e92e74653362dc,22,53),(0x248d92972c6d22da1dc,24,35),(0x39fbc7fdde2d205b9c4,24,36),(0x35e905a5855d71b5630,24,45),(0x1543775fb8d4cc22b4,25,29),(0x75c4b3ed37ef1f5894,25,45),(0xe34b3e9727077eb3cc,25,51),(0x19f74417c2a9f15a508,26,35),(0x4d635aa4daa5c51b12,26,45),(0x55dfefbf299f17d07e,26,52),(0x1a50e870b4312cf6498,26,53),(0x182bdea39ec066e7640,28,36),(0x1e65c977da0b7a628ac,28,44),(0xdfc7997b4d932ce50,29,29),(0x78411844b3ce912a1f0,31,36),(0x376585281eccef783a,31,53),(0x61e34ffd1bf2f92afe,32,52),(0x6f69c12f5300b51bac,33,33),(0x57e1ef3b0d443506690,33,35),(0x33ac97b269e70898ae8,33,45),(0x224d1f2dda7cf89518,34,40),(0x9a3be11d65fbf43f38,35,38),(0x3ad99195c28c46e880,35,40),(0x852799c61decd61156,35,51),(0x4ac93d89cd068e79a8,36,38),(0xc2b7c5f5a9eb551f6,36,39),(0x115b712afc6435d29d,38,45),(0x7c82af6427719b9d0,39,51),(0x1f9d12cbebf4faab2f,39,53),(0xce540470bfbbed95,40,40),(0x1d17bad696ae307c11,40,50),(0x2d4df76ad39083a9f7,40,51),(0x14eb8ff6ed2b55204d,40,53),(0x5e0a89dcab4761f8e8,41,45),(0x13000d7c92c0aa94b3,41,53),(0x2a73e8b035dcc9f169,42,44),(0x5ff9ee8ee26a87783b,42,49),(0x234c2293ff993cea4c,42,51),(0x3cd6393107c4333a5f3,44,45),(0x2852db252524251b3c,52,52)]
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
theorem conclusion : AffineWireTree.Solves t11830 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11830

namespace W113Vega13.C00.N11834
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11834
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11834.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1a5f3,0x1020100111100,[.raw 2 0x1fdf55f 14 0x1330130012d022402230a013102]⟩,⟨2,1605,0x1002100111100,[.raw 2 0x1fdf55f 27 0x537053505340a3305300a2f142d02210220041802111e17013102]⟩,⟨2,0x1b10e,0x1001010200110,[.raw 2 0x1f77fd7 27 0x12f02053605350532052d01281e24282306210220021d021c2317]⟩,⟨2,0x2b334,0x120100111100,[.raw 2 0x37df55f 8 0x130022204012b02]⟩,⟨2,63922,0x110101011200,[.raw 2 0x35ddd7f 6 0x13002012e02]⟩,⟨2,30898,0x110102011100,[.raw 2 0x35dfd5f 12 0x130020137012f012b022408]⟩,⟨2,0x2953a,0x112011000011,[.raw 2 0x35f5ff5 27 0x131020537053505340a3305300a2f142d02210220041802111e17]⟩,⟨2,0x1ae75,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013502]⟩,⟨2,6666,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020130022204]⟩,⟨2,12593,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360130012b06012f02]⟩,⟨2,0x2b61e,0x1001010100210,[.raw 2 0x1f777f7 10 0x12f0201360130012b06]⟩,⟨2,31322,0x110201000111,[.raw 2 0x35fdfd5 8 0x13502012d020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11834.length) := [(10370,0,0),(19954,0,1),(19555,0,2),(19416,0,3),(19954,0,4),(20281,0,5),(20146,0,6),(20120,0,7),(20336,0,8),(20287,0,9),(19774,0,10),(20729,0,11),(20568,0,12),(10559,1,1),(20269,1,2),(20700,1,3),(20828,1,4),(19783,1,5),(20004,1,6),(20024,1,7),(19792,1,8),(19843,1,9),(19760,1,10),(20501,1,11),(20554,1,12),(0xebac3,1,48),(10501,2,2),(21046,2,3),(20075,2,4),(19982,2,5),(20461,2,6),(19843,2,7),(19874,2,8),(19977,2,9),(20621,2,10),(19322,2,11),(19835,2,12),(0xa19447,2,36),(0x586a2,2,45),(0x1b1a7e,3,3),(20494,3,4),(19784,3,5),(20298,3,6),(19886,3,7),(19765,3,8),(19815,3,9),(20460,3,10),(19487,3,11),(0xe7ba2,3,12),(0x4b3f7,3,13),(0x133446,3,48),(0x16a64b,3,51),(0x107389,3,52),(10442,4,4),(19881,4,5),(19868,4,6),(20362,4,7),(19962,4,8),(19963,4,9),(19950,4,10),(20533,4,11),(20172,4,12),(0x40097a,4,36),(0x176eb1,4,45),(10163,5,5),(20123,5,6),(20253,5,7),(20315,5,8),(20296,5,9),(20223,5,10),(20144,5,11),(20045,5,12),(10245,6,6),(19782,6,7),(20146,6,8),(20069,6,9),(20218,6,10),(19873,6,11),(20304,6,12),(10306,7,7),(20285,7,8),(20250,7,9),(20166,7,10),(20337,7,11),(19796,7,12),(0xc004b,7,36),(0x17ac39,7,45),(0x16bc36,7,50),(10157,8,8),(20313,8,9),(20210,8,10),(20249,8,11),(20110,8,12),(10120,9,9),(20177,9,10),(20214,9,11),(20043,9,12),(10298,10,10),(19493,10,11),(19606,10,12),(0x4cb756,10,36),(0x121d66,10,56),(10601,11,11),(20787,11,12),(10499,12,12),(0x64bf4,12,48),(55060,13,13),(32171,13,51),(0x41e8c,13,56),(69146,15,56),(84144,17,45),(52047,19,45),(20813,20,56),(79109,21,56),(0x1b79e,22,56),(0x6c6de,24,35),(0xc2a28,24,36),(0xb775a,24,45),(0x571c9,24,56),(0xc0329,25,45),(95362,25,51),(0x32ad8,25,54),(80038,25,56),(48235,26,45),(75864,26,56),(60770,27,36),(7580,27,50),(23638,28,45),(67357,29,45),(81111,30,45),(0x30104,33,36),(0x11f280,34,50),(0x651a9,34,54),(0x307b4,34,55),(0xabcb9,34,56),(89354,35,40),(0x20b1fb,35,44),(0x23370f,35,48),(0x12f060,35,51),(0x295268,35,52),(82992,36,40),(0x290bdd,36,48),(0x279c9,36,50),(0x78a93,36,51),(0x14d735,36,52),(0x18e76d,36,54),(11077,40,50),(5754,41,50),(13716,42,50),(0x3dd6b,44,45),(0x1a9a9,46,50),(0x10a6e8,47,47),(0x2a56a,47,48),(0xc5c65,47,50),(0x8694b,47,53),(0xb9536,47,54),(0x1486c0,48,55),(0x3b099,49,50),(0x45ef4,49,54),(0x4357a,50,51),(0x1ca96,51,52),(0x4399b,51,56),(0x41f8e,54,54),(0x35bd0,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(974,![5,-40,-2,-20,-29,15,5,6,13,13,18,-19,-21]),(519,![16,-3,12,1,-30,-1,32,-40,-3,-3,-10,-6,38]),(306,![30,-3,-39,-40,-1,7,-9,9,9,9,-22,38,20]),(24291,![3,-1,-3,3,1,4,0,-1,-3,-3,3,1,0])]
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
theorem conclusion : AffineWireTree.Solves t11834 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11834

namespace W113Vega13.C00.N11835
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11835
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11835.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x9a4a133,0x1002100111100,[.raw 2 0x1fdf55f 27 0x537053505340a3305300a2f142d02210220041802111e17013102]⟩,⟨2,0x31f185a,0x1020100111100,[.raw 2 0x1fdf55f 14 0x1330130012d022402230a013102]⟩,⟨2,0x460ed79,0x120100111100,[.raw 2 0x37df55f 8 0x130022204012b02]⟩,⟨2,0x3d95590,0x1001010200110,[.raw 2 0x1f77fd7 29 0x12f0223381e370a360a3505340228142302210820021f02160a104619]⟩,⟨2,0x41ac148,0x1001010100210,[.raw 2 0x1f777f7 10 0x12f0201360130012b06]⟩,⟨2,0x26b960f,0x1001010100120,[.raw 2 0x1f777df 10 0x12f020138020b020306]⟩,⟨2,0x226fd17,0x1100102110100,[.raw 2 0x17df5df 8 0x12c020c04013202]⟩,⟨2,0x674a85,0x110101011021,[.raw 2 0x35ddd7d 10 0x138020b020306012f02]⟩,⟨2,0x957875,0x112101011001,[.raw 2 0x35ddd7d 14 0x13601310130012d012b0a012f02]⟩,⟨2,0x180dc17,0x110211000111,[.raw 2 0x35f5fd5 17 0x1e3305311e2c01290a24161f3c0d012d02]⟩,⟨2,0x19f938,0x1002100111000,[.raw 2 0x1fdf57f 27 0x12d0205370a330f310530052f052c0220021f021b021a020e1917]⟩,⟨2,0xa94d37,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12d021e3305311e2c01290a24161f3c0d]⟩,⟨2,0x46b751b,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013502]⟩,⟨2,0xa4fc7fa,0x112011000011,[.raw 2 0x35f5ff5 27 0x131020537053505340a3305300a2f142d02210220041802111e17]⟩,⟨2,0x285469a,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020130022204]⟩,⟨2,0x469173f,0x110101010021,[.raw 2 0x35dddfd 10 0x138020b04012f020304]⟩,⟨2,0x43113fe,0x110201000111,[.raw 2 0x35fdfd5 8 0x13502012d020704]⟩,⟨2,0x25a302,0x2101111000,[.raw 2 0x3fdd57f 12 0x132012d012c060133020b04]⟩,⟨2,0xae4190,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11835.length) := [(61820,0,0),(0x1e603,0,1),(0x1e165,0,2),(0x1e059,0,3),(0x1de7c,0,4),(0x1e048,0,5),(0x1e058,0,6),(0x1e1c8,0,7),(0x1de49,0,8),(0x1de59,0,9),(0x1deeb,0,10),(0x1e1fb,0,11),(0x1e33c,0,12),(61011,1,1),(0x1d8e6,1,2),(0x1e2a9,1,3),(0x1e5e7,1,4),(0x1e066,1,5),(0x1ddc9,1,6),(0x1e339,1,7),(0x1e05f,1,8),(0x1e08e,1,9),(0x1df52,1,10),(0x1debe,1,11),(0x1e555,1,12),(61502,2,2),(0x1e274,2,3),(0x1e7d1,2,4),(0x1e038,2,5),(0x1dc6b,2,6),(0x1df83,2,7),(0x1e0d2,2,8),(0x1e0e9,2,9),(0x1de80,2,10),(0x1e82a,2,11),(0x1e1d3,2,12),(0x324ee961,3,3),(0x1e126,3,4),(0x1df1a,3,5),(0x1de39,3,6),(0x1e0f9,3,7),(0x1e03f,3,8),(0x1e002,3,9),(0x1de46,3,10),(0x1e390,3,11),(0x233833fd,3,12),(0xde44365,3,15),(0x9367c45,3,16),(0x4f787114,3,47),(0x50402bc6,3,48),(0xccefc10c,3,52),(60665,4,4),(0x1df49,4,5),(0x1e2a0,4,6),(0x1de32,4,7),(0x1dfae,4,8),(0x1df65,4,9),(0x1dfc5,4,10),(0x1dfe1,4,11),(0x1deb8,4,12),(0x96276bc2,4,36),(61453,5,5),(0x1e124,5,6),(0x1e0bd,5,7),(0x1dfcc,5,8),(0x1dfdc,5,9),(0x1e244,5,10),(0x1dedd,5,11),(0x1e116,5,12),(60985,6,6),(0x1e69a,6,7),(0x1e0bb,6,8),(0x1e0d3,6,9),(0x1e349,6,10),(0x1dfe5,6,11),(0x1dcac,6,12),(0x2d46470e,6,45),(60471,7,7),(0x1dfe1,7,8),(0x1e01a,7,9),(0x1ddcd,7,10),(0x1deb9,7,11),(0x1e73a,7,12),(0x268ffaf6,7,45),(61570,8,8),(0x1e0af,8,9),(0x1e1a9,8,10),(0x1e00d,8,11),(0x1de9a,8,12),(61544,9,9),(0x1e192,9,10),(0x1dfe5,9,11),(0x1debc,9,12),(61332,10,10),(0x1dd94,10,11),(0x1de6b,10,12),(61570,11,11),(0x1deed,11,12),(0x19945d01,11,48),(0xd162946,11,55),(0x31e5bfe5,11,56),(61279,12,12),(0xf9b897f,12,54),(0x1f8df68,13,50),(0x321f258f,14,35),(0x450d413,14,45),(0x961d0fe,15,50),(0x2b9a4a3,16,55),(0x4dc36d5,18,35),(0x1a4e1282,20,36),(0xb9f9fd3,21,36),(0x638370e,22,35),(0x26f3f4e9,24,36),(0x2b238971,24,45),(0x10d6a9ea,25,34),(0x166916d8,25,45),(0x2cf8c38,26,36),(0xb8d2a28,31,35),(0x41c683d8,32,36),(0x65a3289,33,55),(0x24e3bc5b,34,55),(0x7e0a635,35,38),(0x1924b29,35,42),(0x1b049ec,35,48),(0x34b201d,35,51),(0x64740343,35,52),(0x61c28eed,35,54),(0x4cc6f4d3,36,44),(0xec1043e1,36,48),(0xf9ca9fd5,36,51),(0x4a38ac5a,36,52),(0xa6350fff,36,54),(0x6f82579d,36,56),(0x221c00,39,52),(0x4fab051d,44,45),(0x9af1e96,44,53),(0x12b4e292,44,54),(0x152cc14f,45,47),(0x4238db2d,45,48),(0x32988d13,45,50),(0x11913650,45,52),(0x2a579f09,47,47),(0x23074d50,47,48),(0x51319433,47,52),(0xaf459e2,48,53),(0xba84e77,48,54),(0x150e0003,48,55),(0xd5b294c,49,56),(0x41122a25,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(28842,![9,-3,-12,3,24,-2,-30,40,-2,-2,-1,2,-15]),(0x47a5a,![13,10,-19,13,-6,-8,6,8,-8,-8,24,-40,18]),(0x6e6db,![3,-29,-16,-5,-1,12,-34,40,6,6,27,-4,-37]),(0x9a804,![15,-6,-24,7,24,-16,-14,9,-6,-6,17,29,40]),(4854,![36,2,-7,-26,-17,13,11,14,-16,-16,9,-40,24]),(0x4fb83,![13,-22,35,1,-16,0,24,-36,0,0,-7,-40,12]),(0x38340ad,![1,4,-1,-1,2,-2,4,-4,-2,-2,2,2,1]),(0x1618ca,![13,-38,-34,12,40,9,-1,-19,9,9,-18,6,21]),(0x25652,![6,-12,36,-2,7,-4,-7,-8,-4,-4,-14,40,-4]),(92527,![26,-40,-1,-2,8,-1,-15,34,-1,-1,6,-36,-3]),(0x31f96,![31,28,-17,27,18,-12,-20,23,-12,-12,-12,19,40]),(0x102cc7,![1,-23,40,25,8,1,-6,-23,1,1,-21,3,16])]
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
theorem conclusion : AffineWireTree.Solves t11835 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11835

namespace W113Vega13.C00.N11836
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11836
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11836.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1ce8b,0x1002100111100,[.raw 2 0x1fdf55f 27 0x5360a340a3305320a300f2f142d0220021d021804112317013102]⟩,⟨2,0x1de87,0x1020100111100,[.raw 2 0x1fdf55f 17 0x13701340130012d0223020a020d013102]⟩,⟨2,0x24b9a,0x112011000011,[.raw 2 0x35f5ff5 27 0x1310205360a340a3305320a300f2f142d0220021d021804112317]⟩,⟨2,8041,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020130022204]⟩,⟨2,34045,0x120100111100,[.raw 2 0x37df55f 8 0x130022204012b02]⟩,⟨2,50042,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013502]⟩,⟨2,5289,0x1002100111000,[.raw 2 0x1fdf57f 27 0x12d020536053305320f310530052f052c0220021b021a040e1917]⟩,⟨2,99349,0x110201000111,[.raw 2 0x35fdfd5 8 0x13502012d020704]⟩,⟨2,0x18f6e,0x1001010200110,[.raw 2 0x1f77fd7 27 0x12f02053605350532052d01281e24282306210220021d021c2317]⟩,⟨2,0x1e006,0x1001010100210,[.raw 2 0x1f777f7 10 0x12f0201360130012b06]⟩,⟨2,62057,0x1102100110100,[.raw 2 0x17df5df 12 0x133012d012c020b08013202]⟩,⟨2,13735,0x1001200111001,[.raw 2 0x1f7f57d 16 0x136012d012b0601370132012c020b08]⟩,⟨2,14045,0x12011001011,[.raw 2 0x3df5f75 12 0x132020133012d012c020b08]⟩,⟨2,15927,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360130012b06012f02]⟩,⟨2,23983,0x110101011200,[.raw 2 0x35ddd7f 6 0x13002012e02]⟩,⟨2,57006,0x110211000111,[.raw 2 0x35f5fd5 29 0x32371936193501fa33323102932c0929012801d21f0a1904bf15012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11836.length) := [(1881,0,0),(2863,0,1),(2429,0,2),(3114,0,3),(4028,0,4),(3489,0,5),(3237,0,6),(3428,0,7),(3477,0,8),(3211,0,9),(3161,0,10),(3188,0,11),(3584,0,12),(1757,1,1),(4896,1,2),(3383,1,3),(2733,1,4),(2981,1,5),(4454,1,6),(1327,1,7),(2909,1,8),(3196,1,9),(3168,1,10),(3257,1,11),(4041,1,12),(2322,2,2),(3618,2,3),(2097,2,4),(2831,2,5),(3260,2,6),(3695,2,7),(2811,2,8),(3552,2,9),(3266,2,10),(4386,2,11),(2591,2,12),(58893,2,35),(1814,3,3),(3340,3,4),(3159,3,5),(3060,3,6),(3482,3,7),(3183,3,8),(3343,3,9),(3149,3,10),(3455,3,11),(3904,3,12),(0x36351,3,25),(0x62f21,3,26),(0x13e7f9,3,44),(0x2601db,3,45),(0x1aaa62,3,48),(0x292ec3,3,52),(0xf2631,3,54),(0x4a526d,3,55),(2341,4,4),(3303,4,5),(3303,4,6),(3038,4,7),(3331,4,8),(3089,4,9),(3097,4,10),(3180,4,11),(4792,4,12),(1788,5,5),(3161,5,6),(3767,5,7),(3600,5,8),(3352,5,9),(3269,5,10),(2888,5,11),(2788,5,12),(2848,6,6),(693,6,7),(3149,6,8),(2920,6,9),(2770,6,10),(3140,6,11),(3555,6,12),(0x23b3e,6,45),(3140,7,7),(3765,7,8),(3757,7,9),(3639,7,10),(2840,7,11),(2720,7,12),(0x63943,7,36),(0x5b359,7,45),(1818,8,8),(3366,8,9),(3260,8,10),(2891,8,11),(2765,8,12),(1685,9,9),(3333,9,10),(3356,9,11),(2882,9,12),(2036,10,10),(3399,10,11),(2787,10,12),(1975,11,11),(3982,11,12),(74303,11,25),(0x4acb1,11,26),(0x1c4ea6,11,48),(0xf5069,11,50),(0x35032,11,54),(0x10af63,11,55),(2982,12,12),(0x181669,12,54),(0x81a3e,14,35),(0x34e34,14,45),(0xe211f,17,35),(0x1f673,18,55),(0x73173,21,35),(0x492fd,23,35),(0x5223e,23,45),(0xa95f5,24,45),(0x4a9c5,25,36),(0x2f113,25,45),(0x1a9a1,25,55),(0x560da,26,35),(0x4626f,29,36),(0x71840,31,35),(15759,35,38),(81237,35,40),(0x1ad7d9,35,48),(0x7ca24,35,50),(0xb9b21,35,52),(0x13677e,35,54),(76064,36,40),(0x321a70,36,44),(0x783bfc,36,48),(0x69fa6,36,49),(0x20a420,36,50),(0x612d3e,36,51),(0xe8af0,36,52),(0x48d3b3,36,54),(2394,39,54),(7577,40,50),(382,40,54),(12765,40,55),(0x270b89,44,45),(0x19cea,44,54),(0x107c95,44,55),(0x34a74,45,48),(0x45fae,45,50),(0x37434,47,47),(0x38ae4,47,48),(0x6a42e,47,52),(0x12da74,47,54),(0x2a5f59,47,55),(0x320b2,49,50),(0x83ba1,50,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(547,![9,-21,-23,-9,9,5,-40,38,5,5,25,8,-25]),(664,![18,3,-9,-2,21,-12,-8,-2,-12,-12,11,10,40]),(0x3cc62,![1,-1,1,-2,1,0,1,-2,0,0,-1,4,-2]),(312,![4,-40,30,3,-7,2,4,-19,2,0,3,-27,15]),(287,![12,-24,-18,4,13,10,-25,40,10,3,-12,-13,8]),(235,![2,-3,-11,-12,-17,11,10,3,11,-1,9,-25,-40]),(402,![17,-5,-40,-7,30,5,27,-30,5,-8,-7,-10,15]),(9635,![0,4,-1,-1,1,-1,2,-2,-1,-1,-1,2,2]),(797,![4,40,-10,-5,7,-8,19,-24,-8,-6,-8,20,18]),(712,![15,15,-40,-1,5,0,3,21,0,-2,11,-8,-23]),(1765,![9,5,17,-15,-15,4,12,-2,4,7,-21,18,-40]),(0xd284c,![0,0,0,1,0,-1,0,0,-1,2,0,0,0])]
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
theorem conclusion : AffineWireTree.Solves t11836 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11836

namespace W113Vega13.C00.N11837
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11837
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11837.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xbd83043,0x1002100111100,[.raw 2 0x1fdf55f 15 0x1340130012f012d0209020b013102]⟩,⟨2,0x6aaadcc,0x1020100111100,[.raw 2 0x1fdf55f 12 0x13601340130022208013102]⟩,⟨2,0x5f0dba,0x1001010200110,[.raw 2 0x1f77fd7 16 0x12f02013402310130012d022402230c]⟩,⟨2,0xf150c2,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12d021e3305311e2c01290a24161f3c0d]⟩,⟨2,0x22f0771,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013502]⟩,⟨2,0x925095c,0x110201000111,[.raw 2 0x35fdfd5 8 0x13502012d020704]⟩,⟨2,0x260f6b,0x1102100110100,[.raw 2 0x17df5df 12 0x133012d012c020b08013202]⟩,⟨2,0x745fd5,0x110101211001,[.raw 2 0x35ddd7d 16 0x13402310130012d022402230c012f02]⟩,⟨2,0x15fad03,0x121011000011,[.raw 2 0x3775ff5 12 0x13102013601340130022208]⟩,⟨2,0x361c68f,0x112011000011,[.raw 2 0x35f5ff5 15 0x1310201340130012f012d0209020b]⟩,⟨2,0xd2f6286,0x1001010100210,[.raw 2 0x1f777f7 10 0x12f0201340131013006]⟩,⟨2,0x2f19cbb,0x112101011001,[.raw 2 0x35ddd7d 12 0x13402310130012d08012f02]⟩,⟨2,0x903927,0x12011001011,[.raw 2 0x3df5f75 12 0x132020133012d012c020b08]⟩,⟨2,0x10b3494,0x110211000111,[.raw 2 0x35f5fd5 17 0x1e3305311e2c01290a24161f3c0d012d02]⟩,⟨2,0x55b2cdb,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020130022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11837.length) := [(0xdc4cc,0,0),(0x1b88d8,0,1),(0x1b944f,0,2),(0x1b8a3a,0,3),(0x1b8792,0,4),(0x1b8d3c,0,5),(0x1b8ad0,0,6),(0x1b8a11,0,7),(0x1b8d57,0,8),(0x1b8f59,0,9),(0x1b8afe,0,10),(0x1b8688,0,11),(0x1b8c54,0,12),(0x2a6ec7fe4,0,36),(0xdc35d,1,1),(0x1b8e21,1,2),(0x1b8c50,1,3),(0x1b89de,1,4),(0x1b8dbf,1,5),(0x1b877d,1,6),(0x1b914b,1,7),(0x1b8def,1,8),(0x1b8ecb,1,9),(0x1b8d5c,1,10),(0x1b8bf8,1,11),(0x1b8bea,1,12),(0xdbddb,2,2),(0x1b8a5e,2,3),(0x1b8fd5,2,4),(0x1b8b01,2,5),(0x1b90f1,2,6),(0x1b8a7c,2,7),(0x1b8ba7,2,8),(0x1b8e47,2,9),(0x1b90a1,2,10),(0x1b8b41,2,11),(0x1b8b03,2,12),(0x1a178ed8,2,36),(0xdc783,3,3),(0x39f0cf68,3,4),(0x1b8c13,3,5),(0x1b8d1c,3,6),(0x1b8d59,3,7),(0x1b8bf5,3,8),(0x1b8bc2,3,9),(0x1b8cab,3,10),(0x1b9275,3,11),(0x1b8b28,3,12),(0x467774b,3,13),(0x6bb5520,3,15),(0x15e558cb,3,26),(0x8354cfbe,3,34),(0xe353b733,3,45),(0x163d5461,3,47),(0x1206fe848,3,48),(0x90971616,3,51),(0x609fb4e1,3,52),(0xdc4f2,4,4),(0x1b8da6,4,5),(0x1b8962,4,6),(0x1b8fc1,4,7),(0x1b8d9e,4,8),(0x1b8daa,4,9),(0x1b8ba2,4,10),(0x1b8ed6,4,11),(0x1b8966,4,12),(0xdc599,5,5),(0x1b8dd0,5,6),(0x1b8a9b,5,7),(0x1b8b62,5,8),(0x1b8ccd,5,9),(0x1b8c70,5,10),(0x1b8a24,5,11),(0x1b8ec6,5,12),(0xdc243,6,6),(0x1b93e0,6,7),(0x1b8da7,6,8),(0x1b8d10,6,9),(0x1b8cc8,6,10),(0x1b8beb,6,11),(0x1b8e8a,6,12),(0xdc2ae,7,7),(0x1b8a8a,7,8),(0x1b8bc1,7,9),(0x1b8aa1,7,10),(0x1b8d8c,7,11),(0x1b8b5f,7,12),(0xc18d27a2,7,45),(0xdc5c8,8,8),(0x1b8c08,8,9),(0x1b8c55,8,10),(0x1b8a79,8,11),(0x1b8e72,8,12),(0xdc38e,9,9),(0x1b8b8f,9,10),(0x1b8efe,9,11),(0x1b8c6c,9,12),(0xdc523,10,10),(0x1b8cd8,10,11),(0x1b8c24,10,12),(0xdc870,11,11),(0x1b8f21,11,12),(0x258dba52,11,26),(0x138c6ed,11,33),(0x31d1ae0,11,36),(0x2ee04447,11,48),(0x18c838d6,11,50),(0xdc12f,12,12),(0x1f243b72,12,35),(0x1e533acf,14,35),(0x24648b2,14,45),(0x10ad88a8,15,35),(0x1c8a24d,18,34),(0x1543fd,18,48),(0x23b109a,18,54),(0x1b7b1ac,21,35),(0x1db4c1ad,24,36),(0x1b2bdfc1,24,45),(0x81e302f,24,54),(0x133ce2e1,25,34),(0x4ec92b9,25,54),(0x1f2b371c,26,36),(0x7b196e9,26,54),(0x2ffa1ddb,31,35),(0x38d31966,31,36),(0x265f8ab,31,45),(0x4a5d5ae,31,47),(0x937591b,33,35),(0xca70c1ad,34,36),(0x2787ec03,34,44),(0x156133d0,34,50),(0x3bfa8a6,35,38),(0x6628c97,35,40),(0x447c9b,35,43),(0x67a8be65,35,48),(0x108a131a,35,51),(0xc04a0810,35,52),(0x2ac08b3e,35,53),(0x155789da,36,44),(0x2794fc619,36,48),(0x42b0f964,36,51),(0x16568efc,36,52),(0xe7dd07,40,45),(0x798741ae,44,45),(0xd71ac1b,45,48),(0x5c355eee,45,52),(0x54494cbd,45,54),(0x29ced49e,47,47),(0x1e8e1f9e,47,48),(0x4736d0b5,47,52),(0x705374c,47,54),(0x1bf3ccb1,49,54),(0x2354f13,50,54),(0x49cfb3c,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x42c7f,![20,6,32,-9,-6,13,-8,6,8,-40,-7,17,-14]),(0x1b80ecd,![0,3,1,0,-1,0,2,-4,0,0,-2,1,1]),(0xf7cae,![21,4,-21,2,25,-12,-1,7,-12,-12,8,13,40]),(0x179128,![13,-4,-40,-16,6,6,22,-8,6,1,6,20,-32]),(0x282ee,![14,26,13,-2,23,-14,25,-40,-14,-14,-12,-2,35]),(0x19905,![40,23,-39,-1,3,1,-4,10,1,1,-6,1,-6]),(0x271bad,![3,3,-4,0,2,-1,4,-4,-1,-1,1,0,-1]),(0xc0cc3,![25,30,-39,2,18,-11,40,-37,-11,-10,8,1,-8]),(0x74052,![17,-14,-40,1,12,-1,-18,31,-1,1,21,1,18]),(0xd2e82,![31,13,-5,11,14,-15,22,-40,-15,-5,2,23,19]),(0x51e0e,![21,-7,-40,-11,5,3,-1,14,3,6,5,-5,2]),(0x3048b,![30,4,19,-30,-18,6,3,-20,6,-6,-5,-40,-3])]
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
theorem conclusion : AffineWireTree.Solves t11837 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11837

namespace W113Vega13.C00.N11840
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11840
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11840.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x29feb,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013102]⟩,⟨2,9045,0x110101011201,[.raw 2 0x35ddd7d 8 0x130020004012f02]⟩,⟨2,0x1fd2d,0x110201000110,[.raw 2 0x35fdfd7 10 0x13602012d0207020006]⟩,⟨2,83916,0x110201000111,[.raw 2 0x35fdfd5 10 0x136020004012d020704]⟩,⟨2,21793,0x110101211001,[.raw 2 0x35ddd7d 16 0x1310130012d0224022302000c012f02]⟩,⟨2,77714,0x1001010200110,[.raw 2 0x1f77fd7 16 0x12f0201310130012d0224022302000c]⟩,⟨2,14926,0x1001210111000,[.raw 2 0x1f7757f 10 0x12d0207040136020004]⟩,⟨2,59212,0x120100111100,[.raw 2 0x37df55f 8 0x130022204012b02]⟩,⟨2,47036,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12d021e3305311e2c01290a24161f3c0d]⟩,⟨2,59197,0x1020100111100,[.raw 2 0x1fdf55f 14 0x1330130012d022402230a013102]⟩,⟨2,0x259d2,0x1001010100210,[.raw 2 0x1f777f7 8 0x12f020130020004]⟩,⟨2,41373,0x112011000011,[.raw 2 0x35f5ff5 8 0x13102012d020204]⟩,⟨2,83072,0x121011000011,[.raw 2 0x3775ff5 14 0x1310201330130012d022402230a]⟩,⟨2,35539,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020130022204]⟩,⟨2,7365,0x2101111000,[.raw 2 0x3fdd57f 12 0x132012d012c060133020b04]⟩,⟨2,3384,0x102101111000,[.raw 2 0x37dd57f 12 0x131012d012c020308013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11840.length) := [(5112,0,0),(10380,0,1),(9530,0,2),(10304,0,3),(10958,0,4),(10071,0,5),(10719,0,6),(10151,0,7),(10199,0,8),(10289,0,9),(10712,0,10),(10576,0,11),(0x468aa,0,12),(0x353ce7,0,35),(0x6678eb,0,36),(0x21458,0,52),(4579,1,1),(11230,1,2),(10258,1,3),(9196,1,4),(10956,1,5),(9793,1,6),(11159,1,7),(10947,1,8),(10690,1,9),(9982,1,10),(9852,1,11),(9674,1,12),(4592,2,2),(9830,2,3),(10468,2,4),(10080,2,5),(11160,2,6),(9841,2,7),(10527,2,8),(10351,2,9),(10104,2,10),(10286,2,11),(8984,2,12),(0x4b3740,2,36),(5010,3,3),(10280,3,4),(10268,3,5),(10600,3,6),(10425,3,7),(10379,3,8),(10479,3,9),(10438,3,10),(10242,3,11),(0x290e2e,3,12),(0x42fb8,3,15),(0x9abee,3,26),(0xcfa14,3,36),(0x1347b6,3,44),(0x16d2dd,3,45),(0x377f0d,3,48),(0x3048a6,3,51),(0x25ef0,3,53),(5038,4,4),(10492,4,5),(10059,4,6),(10845,4,7),(10397,4,8),(10576,4,9),(10822,4,10),(10176,4,11),(10388,4,12),(5066,5,5),(10602,5,6),(9896,5,7),(10156,5,8),(10218,5,9),(10281,5,10),(10448,5,11),(10452,5,12),(4908,6,6),(10792,6,7),(10304,6,8),(10377,6,9),(10092,6,10),(10335,6,11),(10959,6,12),(4544,7,7),(10025,7,8),(10011,7,9),(10905,7,10),(10577,7,11),(10751,7,12),(0x4bf5a,7,34),(0x9099b,7,45),(5041,8,8),(10172,8,9),(10198,8,10),(10404,8,11),(10674,8,12),(5093,9,9),(10261,9,10),(10479,9,11),(10763,9,12),(5256,10,10),(10463,10,11),(10608,10,12),(5099,11,11),(10002,11,12),(0x19388,11,25),(0x44463,11,26),(0x292c8,11,33),(0xb3b14,11,48),(0x96a4e,11,53),(4242,12,12),(0xf3475,12,35),(0x42048,14,45),(0x72dbe,15,35),(0x438b8,15,36),(0xc8fc0,18,35),(0xade81,22,35),(0x85168,22,36),(0x68a0f,23,45),(0x295a2,24,34),(0x72ad5,24,35),(0x76b54,24,36),(0xbadd6,24,45),(0x22993,25,34),(5560,25,40),(0x522f6,26,36),(0x1d718,26,53),(0x226e9,26,54),(0x19efa,29,52),(0x408a8,31,35),(0x2cc5f,31,36),(0x2c72e,31,45),(16018,31,53),(0x3e327,32,36),(0x1957fd,34,36),(0x1064f0,34,44),(0x69cfc,34,48),(0x35e82,34,53),(9682,35,40),(4901,35,42),(0xb34fd,35,45),(0x2b0b49,35,48),(0x23183,35,51),(0x62c80,36,36),(0x694fda,36,48),(3639,40,50),(0x8696e,44,45),(3376,44,50),(0x1f327,44,54),(0xa38fa,45,48),(0x4514c,47,48),(0xe42df,47,53),(0x2eb82,48,52),(0x1da2e,49,52),(0x297bb,50,52),(0x1caa9,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1012,![8,-40,6,-6,-20,12,-8,22,12,12,10,-13,-23]),(723,![1,-18,-17,-5,11,4,-7,40,5,4,-4,-2,-19]),(10457,![2,-2,3,1,-1,0,-3,2,0,0,0,0,4]),(273,![18,-19,33,9,-7,5,-27,22,-2,-2,-4,3,40]),(5191,![4,-3,-4,1,4,-2,2,-1,-2,0,3,3,3]),(520,![39,-31,-35,5,40,-19,24,-14,-16,1,32,32,30]),(680,![13,-36,-15,-1,16,1,-16,40,2,2,21,-1,-3]),(1806,![5,-5,40,20,-5,12,-23,10,-3,-3,-13,-7,7]),(163,![40,0,-16,-15,-30,25,7,7,13,13,-30,-27,-17])]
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
theorem conclusion : AffineWireTree.Solves t11840 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11840

namespace W113Vega13.C00.N11841
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11841
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11841.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x44de1da7ae,0x1001020111001,[.raw 2 0x1f7f57d 31 0x1360201a535733401a52c0229012701e6240a214c1f0a1e0a180a0d02ca17]⟩,⟨2,0x16d637e7222,0x1001010121001,[.raw 2 0x1f7777d 29 0x136022d351434142d2d2c3224142318210220041d02190210060d4619]⟩,⟨2,0x64ee0bce36,0x1001010200110,[.raw 2 0x1f77fd7 16 0x12f0201310130012d0224022302000c]⟩,⟨2,0x19e65cb410c,0x1001010100210,[.raw 2 0x1f777f7 8 0x12f020130020004]⟩,⟨2,0x7cf9431486,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12d021e3305311e2c01290a24161f3c0d]⟩,⟨2,0x9e78898e2e,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020131020204]⟩,⟨2,0x1351190b1e8,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1360130012f022408013102]⟩,⟨2,0x942533514c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13102012d020204]⟩,⟨2,0x294f2910c6,0x111021000011,[.raw 2 0x357dff5 12 0x1310201360130012f022408]⟩,⟨2,0x18b7a83fde,0x101101210000,[.raw 2 0x375ddff 16 0x131012d012c06013302240223020308]⟩,⟨2,0xdc619dac74,0x110211000111,[.raw 2 0x35f5fd5 17 0x1e3305311e2c01290a24161f3c0d012d02]⟩,⟨2,0x4ceef25c66,0x110101020110,[.raw 2 0x35ddfd7 29 0x2d351434142d2d2c3224142318210220041d02190210060d4619013602]⟩,⟨2,0x3dd42ee498,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11841.length) := [(0x610fbfb8b6,0,40),(0x3004c7133c,0,42),(0xc5f4ba300,0,43),(0x8696406cfcc,0,44),(0x10d12d1bbb38,3,3),(0x158f23f8a08,11,12),(0x2d179a61ac4,11,33),(0x55e6774f1b0,11,47),(0x1c60b9213b04,12,12),(0x46254e5b5b8,12,13),(0xd74b966502c,12,33),(0xaa68b84db54,14,35),(0xaa88a02e3a,14,52),(0xb41684ecf0,15,35),(0x335cb54f3e,16,53),(0x4d1d327d400,17,45),(0x765c505eba,17,47),(0x9bf1f68550,18,43),(0xa4a48d7bda,18,47),(0x2bb23bbb436,18,52),(0x3427190874,20,53),(0x31b424e042,21,45),(0x28e96ed48c,22,35),(0xf84326ee018,22,36),(0x4a841625b54,22,52),(0x558e872ec78,22,53),(0x60a32df0380,22,54),(0x971a39a509c,24,36),(0x197f58b6742,24,45),(0x38814c073e,24,53),(0x52ec44bb6c,25,29),(0x384cdfd11c8,25,45),(0x3afec3f1d4,25,54),(0x6878c41dc4,26,36),(0xbdbead3bb8,26,47),(0x22de25ba484,26,53),(0x1ac6211408,27,36),(0x738fd521ba,27,44),(0x2b6f49d8778,27,53),(0x642d547f310,28,36),(0x37157e2024,29,45),(0x7a379e7af8,29,53),(0x40578f3c24,31,35),(0x8a1cb9795e4,31,36),(0x63490ad942,31,44),(0xcf4eabd48e,31,47),(0x22c15d994a8,31,53),(0x1e3d75253e8,32,35),(0x5498f796de0,32,45),(0x1bdee2047d8,33,33),(0xccf4a782280,33,35),(0x24744b746ec,33,36),(0x16456532454,33,47),(0x36f9e5f530,34,40),(0xe913c0decde,34,44),(0x15de29989c8,34,54),(0x13d75005c4c,35,38),(0x748989ef1c,35,39),(0x13601fb4be,35,40),(0xb87299dbf0,35,48),(0x42178fd25e4,35,50),(0x202b59dc5bc8,36,48),(0x4be8161ab18,36,50),(0x18a92a63f0b0,36,54),(0x6bfc7f948,39,52),(0x20809ce6ed,40,49),(0x338ebb617b,42,44),(0x5900f05abc8,44,45),(0x5425959630c,44,50),(0x5ebd931e70d,44,51),(0x14ff676fe52,45,45),(0xf1730d40c50,45,53),(0x31342e27c57,46,46),(0x740e4b115fd,49,51),(0x33c14abcfa9,50,52),(0x14b14bb5318,50,54),(0x8604cd16a,51,51),(0xab5f638549e,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11841 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11841

namespace W113Vega13.C00.N11843
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11843
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11843.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,69827,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013102]⟩,⟨2,42821,0x1001010200110,[.raw 2 0x1f77fd7 8 0x12f020135020a04]⟩,⟨2,48701,0x112101011001,[.raw 2 0x35ddd7d 14 0x135013301310130012d0a012f02]⟩,⟨2,5665,0x11011000211,[.raw 2 0x3d75ff5 10 0x1330132012c06013602]⟩,⟨2,0x1ab38,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x1e3de,0x120100111100,[.raw 2 0x37df55f 8 0x130022204012b02]⟩,⟨2,20598,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,70878,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013102]⟩,⟨2,89963,0x110101011200,[.raw 2 0x35ddd7f 6 0x13002012e02]⟩,⟨2,6017,0x110101011201,[.raw 2 0x35ddd7d 10 0x1350133013006012f02]⟩,⟨2,0x18d53,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020131020204]⟩,⟨2,0x32c49,0x1001010100210,[.raw 2 0x1f777f7 10 0x12f0201350133013006]⟩,⟨2,0x190e7,0x110211000111,[.raw 2 0x35f5fd5 17 0x1e3305311e2c01290a24161f3c0d012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11843.length) := [(5266,0,0),(6281,0,1),(7727,0,2),(7737,0,3),(7528,0,4),(8779,0,5),(6317,0,6),(8450,0,7),(5966,0,8),(5919,0,9),(8771,0,10),(8173,0,11),(7943,0,12),(0x465d10,0,35),(0x9376d4,0,36),(0x1f6627,0,52),(3883,1,1),(7568,1,2),(6720,1,3),(6931,1,4),(7226,1,5),(7640,1,6),(7519,1,7),(8071,1,8),(8094,1,9),(6384,1,10),(6956,1,11),(6362,1,12),(4137,2,2),(8158,2,3),(6771,2,4),(8183,2,5),(6405,2,6),(8137,2,7),(6662,2,8),(6667,2,9),(7756,2,10),(7948,2,11),(7544,2,12),(4498,3,3),(7355,3,4),(8094,3,5),(6607,3,6),(7890,3,7),(6368,3,8),(6386,3,9),(8856,3,10),(7672,3,11),(8091,3,12),(0x356738,3,45),(0x2cdac3,3,48),(0x26c922,3,51),(4260,4,4),(6680,4,5),(7549,4,6),(7481,4,7),(7618,4,8),(7608,4,9),(7558,4,10),(7164,4,11),(7436,4,12),(433,4,40),(0x96f72,4,50),(0x13e738,4,52),(0x1431c5,4,53),(4284,5,5),(6449,5,6),(7968,5,7),(6215,5,8),(6250,5,9),(8296,5,10),(8130,5,11),(7922,5,12),(4331,6,6),(6070,6,7),(8292,6,8),(8351,6,9),(6752,6,10),(6718,6,11),(7504,6,12),(4408,7,7),(6682,7,8),(6653,7,9),(7539,7,10),(8083,7,11),(7033,7,12),(0x1974d5,7,36),(4283,8,8),(8563,8,9),(6067,8,10),(6871,8,11),(6798,8,12),(4292,9,9),(6074,9,10),(6830,9,11),(6777,9,12),(4665,10,10),(7828,10,11),(8715,10,12),(3777,11,11),(7171,11,12),(4036,12,12),(53067,12,48),(32477,13,48),(0x192ce,13,50),(0x1c933,13,53),(7421,14,33),(0x29f3b,23,45),(0x189a37,24,34),(8325,24,35),(0x941df,24,36),(0x3bcdf,24,45),(0x25154,24,52),(0x21f7c,25,45),(0x20d28,25,48),(10735,25,50),(0x1f651,26,31),(0x3b0e6,26,54),(0x369dd,29,36),(0x1a3b0,29,50),(0x264ab,29,52),(13646,31,33),(0x44528,31,34),(0x5c287,31,35),(0x2253a,31,36),(0x4b1b3,31,51),(0x2d999,32,35),(0x5fba3,32,36),(0x29483,33,36),(6276,33,40),(16006,33,53),(0x468eb,33,54),(0x2a7ba8,34,36),(10358,34,40),(0x67e8d,34,52),(0x189d6a,34,53),(34066,35,40),(0x88bcc,35,45),(0x13ab9f,35,48),(42905,35,50),(0xec4e3,35,51),(0x1790e6,36,36),(0x4ac4b,36,44),(0x6275b4,36,48),(0x27fcaa,36,50),(0x66bb3,36,51),(11430,40,50),(0xb1bdb,44,45),(0x19b2e,45,45),(0x42b62,45,48),(4844,45,52),(0x2b67b,45,53),(0x63a55,45,54),(0x23710,47,51),(0x1424cf,48,52),(0x1161e9,48,53),(0x57f7d,48,54),(0x2f07c,50,50),(0x24ccc,50,52),(0x1b8dc,51,52),(0x590c0,51,54),(0x599a9,53,53),(0x807b0,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(498,![4,18,-7,3,40,-27,-25,37,7,5,-23,17,-16]),(5326,![1,-3,0,-2,-1,2,-2,2,1,1,2,0,-4]),(1014,![40,-20,-21,-7,24,-4,7,-6,-6,-7,16,3,17]),(596,![18,40,-23,8,35,-34,-18,10,-4,-4,-17,38,25]),(294,![40,-15,26,32,-8,34,-34,27,-36,-36,35,19,14]),(385,![31,17,7,-40,-23,17,-11,19,2,2,-33,11,-28])]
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
theorem conclusion : AffineWireTree.Solves t11843 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11843

namespace W113Vega13.C00.N11845
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11845
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11845.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x4b8c92a3469fb4,0x1001020111001,[.raw 2 0x1f7f57d 21 0x137023c341e333730372f1e2c01297824161f7311]⟩,⟨2,0x19d95ea91729e0,0x1002010100110,[.raw 2 0x1ff77d7 14 0x12f020135013301310130012d0a]⟩,⟨2,0x4ac0a38c8902a0,0x1001010200110,[.raw 2 0x1f77fd7 8 0x12f020135020a04]⟩,⟨2,0x11edafc20f8a74,0x1001010100210,[.raw 2 0x1f777f7 10 0x12f0201350133013006]⟩,⟨2,0x16de27c299514,0x112101011001,[.raw 2 0x35ddd7d 14 0x135013301310130012d0a012f02]⟩,⟨2,0x506dafc53fbd64,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1370130012f022408013102]⟩,⟨2,0x1af2e48634654,0x120100111100,[.raw 2 0x37df55f 8 0x130022204012b02]⟩,⟨2,0x1cd3515f6abda4,0x21011000011,[.raw 2 0x3f75ff5 10 0x1360201300222020c06]⟩,⟨2,0x125c33ad0e276c,0x12011000011,[.raw 2 0x3df5ff5 12 0x136020130012e012d020b08]⟩,⟨2,0x1cecbba16e3ed4,0x11021000011,[.raw 2 0x3d7dff5 14 0x1360201370130012f0224020b0a]⟩,⟨2,0x1001f0e36e4724,0x11012000011,[.raw 2 0x3d77ff5 12 0x1360201350130012f020c08]⟩,⟨2,0x125287f05e7ed0,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020130012e012d06]⟩,⟨2,0x1c6d68079bd1a8,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12d021e3305311e2c01290a24161f3c0d]⟩,⟨2,0x9663d40c9f78,0x111021000011,[.raw 2 0x357dff5 12 0x1310201370130012f022408]⟩,⟨2,0x3ea184a63fb2c,0x1101210000,[.raw 2 0x3f5ddff 18 0x136012d012c06013302240223020b02030a]⟩,⟨2,0xf8d54a199d944,0x100102111100,[.raw 2 0x37df55f 10 0x1350130012f06012b02]⟩,⟨2,0x2395959c2370c,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020130022204]⟩,⟨2,0x783d10d7b6d80,0x1112010000111,[.raw 2 0x15f7fd5 12 0x133020b040132012d012c06]⟩,⟨2,0x12de788a5db54c,0x2101110000,[.raw 2 0x3fdd5ff 14 0x136012d012c060133020b020306]⟩,⟨2,0xc471d9f8139e0,0x110121000110,[.raw 2 0x35ddfd7 21 0x3c341e333730372f1e2c01297824161f7311013702]⟩,⟨2,0x1299156002a16c,0x2101111000,[.raw 2 0x3fdd57f 12 0x132012d012c060133020b04]⟩,⟨2,0x3b8a008f65a3c,0x100101111200,[.raw 2 0x37dd57f 10 0x1350130012f06013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11845.length) := [(0x5743371cd260e44,0,44),(0x28ef6a9ea646b0,3,15),(0xb1fe86bd00f6c8,3,26),(0x3996aaa29bf5920,3,48),(0xe6a67c49c89eb8,11,47),(0x17226cd8ceab0c0,11,52),(0x159219ada5bc930,12,13),(0x250cd139bc9fe90,12,33),(0x3b67968187cd60,13,33),(0x7fdd3b1e054220,13,35),(0xb674e534efeabc,13,55),(0x7398c608f19f0,14,14),(0xfcc797e4dcae10,14,35),(0x7c0ee41839ceac,14,43),(0xa3c611ee5f8b50,14,47),(0x1ea708b6c218c8,14,54),(0x5ce9ecfb90f1a8,15,34),(0xe651401cad73e0,15,35),(0xb3ba49c5ccbd20,15,36),(0x2661ee246432d8,16,47),(0x713dd6d315bab8,17,45),(0x2f4c4914c447c,18,44),(0x7ac99c93f30b0,18,52),(0xa57be6b36db080,22,35),(0x2024cdf15e5c320,22,36),(0x18e1030f99fc58,22,52),(0x8487b3ed59490,22,55),(0xb6d4380077d5a8,24,34),(0x2f07e862f5ec258,24,36),(0xe16312586de070,24,45),(0x20cb850ad8c3600,25,45),(0x163181677f280,25,51),(0x21bc8690f3f15c,26,26),(0x1f58258187fb34,26,33),(0x27146e5b0f5c30,26,45),(0xf5c6041a2dd3b0,28,36),(0x531bc62f3b164,29,44),(0x7bd61cfa4bd1b0,31,36),(0x531bc62f3b164,31,44),(0x3f1433618e80f4,31,47),(0x7bbdb93dbb8a20,31,52),(0x10865555ffa8890,32,36),(0x6935fd3c285018,32,45),(0x1e172ab444fbe98,33,36),(0x14746a21c401d46,33,47),(0x1fdfce21670428,33,48),(0x2e7c8fa26cefda,33,55),(0xfcaf354bae6104,34,52),(0x4664074e2d795f4,34,55),(0x15a1aa4bad26ac,35,38),(0x111f17bc6ef08a8,35,43),(0x40a598ddde5a358,35,48),(0x1d47ddbb344022c,36,48),(0x2704d4335de8298,36,51),(0x91b17a24e9b74,40,51),(0xe706192b3a16,40,54),(0x9af1b32263742,42,44),(0x4c0a30d95650b2,44,45),(0x7a997a289d7d24,44,53),(0xeb7d2936cb476a,44,54),(0xffbef4e5aa44a4,45,48),(0x1ccb5b24b1e9b24,45,52),(0xaf524c6079a398,46,52),(0x2e56b4262c3c3cb,47,47),(0x848fe3486d5ed0,48,53),(0x36977c205a1f08,49,52),(0x35485c5bb573d8,51,53),(0x18ff9fb4116969a,51,55),(0x18448a5f1d57fae,54,54),(0x743767161057a1,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11845 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11845

namespace W113Vega13.C00.N11846
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11846
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11846.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,80064,0x1002100111100,[.raw 2 0x1fdf55f 10 0x130012e012d06013102]⟩,⟨2,55074,0x1102100111100,[.raw 2 0x17df55f 12 0x130012e012d020b08013602]⟩,⟨2,73844,0x1001210111000,[.raw 2 0x1f7757f 12 0x12d02070401370135013306]⟩,⟨2,0x1cc88,0x110201000110,[.raw 2 0x35fdfd7 12 0x1370201350133012d020708]⟩,⟨2,60096,0x110101011200,[.raw 2 0x35ddd7f 6 0x13002012e02]⟩,⟨2,0x1be49,0x120100111100,[.raw 2 0x37df55f 8 0x130022204012b02]⟩,⟨2,0x31d35,0x21011000011,[.raw 2 0x3f75ff5 10 0x1360201300222020c06]⟩,⟨2,43073,0x1001010200110,[.raw 2 0x1f77fd7 31 0x12f020a370a3619350a330a2d02281e24322314220e210620021d0216411b]⟩,⟨2,18799,0x110101011201,[.raw 2 0x35ddd7d 10 0x1350133013006012f02]⟩,⟨2,61564,0x1001010100210,[.raw 2 0x1f777f7 10 0x12f0201350133013006]⟩,⟨2,1643,0x110201000111,[.raw 2 0x35fdfd5 12 0x1370135013306012d020704]⟩,⟨2,71357,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12d021e3305311e2c01290a24161f3c0d]⟩,⟨2,34372,0x110101211001,[.raw 2 0x35ddd7d 31 0xa370a3619350a330a2d02281e24322314220e210620021d0216411b012f02]⟩,⟨2,34440,0x112101011001,[.raw 2 0x35ddd7d 14 0x135013301310130012d0a012f02]⟩,⟨2,29446,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020130022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11846.length) := [(11769,0,0),(23847,0,1),(23858,0,2),(23695,0,3),(23581,0,4),(23692,0,5),(23606,0,6),(23515,0,7),(23704,0,8),(23582,0,9),(23629,0,10),(23523,0,11),(23629,0,12),(0x125f2d,0,53),(11451,1,1),(23569,1,2),(24074,1,3),(23702,1,4),(23591,1,5),(23433,1,6),(24422,1,7),(23385,1,8),(23453,1,9),(24258,1,10),(24348,1,11),(24218,1,12),(11650,2,2),(23677,2,3),(23923,2,4),(23508,2,5),(23718,2,6),(23865,2,7),(23438,2,8),(23642,2,9),(23845,2,10),(24045,2,11),(23827,2,12),(11360,3,3),(0x36b2de,3,4),(23797,3,5),(24087,3,6),(22858,3,7),(24158,3,8),(24194,3,9),(22928,3,10),(22728,3,11),(0x167f8a,3,12),(97500,3,15),(65266,3,26),(49350,3,33),(0x13a0a6,3,35),(0x56c27,3,36),(0x52522,3,44),(0x19925,3,45),(0x16b1e7,3,48),(0xb61da,3,51),(11667,4,4),(23803,4,5),(23775,4,6),(23336,4,7),(24004,4,8),(23880,4,9),(23320,4,10),(23102,4,11),(23168,4,12),(0x10e157,4,53),(11804,5,5),(23633,5,6),(23796,5,7),(23537,5,8),(23592,5,9),(23783,5,10),(23927,5,11),(23880,5,12),(11729,6,6),(23989,6,7),(23560,6,8),(23379,6,9),(24019,6,10),(24046,6,11),(24113,6,12),(11362,7,7),(24078,7,8),(24087,7,9),(22858,7,10),(22608,7,11),(22675,7,12),(0xb2a74,7,34),(45524,7,45),(11696,8,8),(23361,8,9),(24114,8,10),(24329,8,11),(24257,8,12),(11681,9,9),(24052,9,10),(24196,9,11),(24352,9,12),(11482,10,10),(22763,10,11),(22672,10,12),(11139,11,11),(22386,11,12),(0x14e07d,11,26),(0x2d0ff9,11,36),(0x23872c,11,48),(55431,12,12),(11349,12,33),(0x64359,12,35),(0x1a92aa,12,45),(55969,12,48),(0x1075fe,12,53),(11305,13,48),(24386,13,53),(0x2087f,13,55),(0x2ba3d,14,45),(0x2bb3d,15,53),(0x461e5,22,36),(0x134378,24,34),(0x77753,24,45),(0x958f1,25,45),(38746,25,55),(89867,26,36),(0x39f8f,29,52),(0x3934d,29,53),(0x31d78,31,34),(0x3a2a4,31,36),(0x2da20,31,45),(0x7639e,32,53),(26143,33,35),(0x47830,33,36),(88767,33,48),(30403,33,53),(0x3e3f8,33,55),(0x23452f,34,35),(0x4e4777,34,36),(0x9e5e4,34,50),(0xc6d8a,35,35),(0x63e33,35,45),(0x19483d,35,48),(0x201521,35,51),(0x1e64c8,35,53),(0x215096,35,55),(0xb333b,36,46),(0x37344,36,47),(0x604085,36,48),(0x47608,36,51),(5895,40,53),(23101,40,54),(0x1f428,44,52),(0x1dae6,44,55),(0x34193,45,47),(0x175241,45,48),(0xa0c6b,45,52),(0xf2761,45,53),(12970,50,51),(0x644ab,51,53),(0x36008,52,52),(0x25962,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(945,![8,-40,7,-8,-20,9,-3,18,10,10,4,-5,-11]),(50897,![2,-1,-1,0,-1,1,2,-4,-1,-1,4,-3,3]),(934,![3,-22,-8,32,15,-6,-13,32,-18,-18,29,40,40]),(1786,![28,-9,-40,-24,22,-9,25,0,-7,12,-3,22,-15]),(0x21499,![1,-1,0,1,1,2,0,-1,3,-4,-1,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t11846 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11846

namespace W113Vega13.C00.N11848
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11848.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,67032,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,5924,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x32aea,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020130022204]⟩,⟨2,66720,0x110101010021,[.raw 2 0x35dddfd 12 0x1340224020a06012f020304]⟩,⟨2,22879,0x100101211000,[.raw 2 0x37ddd7f 8 0x13302012e020a04]⟩,⟨2,2785,0x110101211000,[.raw 2 0x35ddd7f 8 0x133020a04012e02]⟩,⟨2,0x1a6a6,0x1002100111100,[.raw 2 0x1fdf55f 10 0x130012e012d06013102]⟩,⟨2,11151,0x1001010100120,[.raw 2 0x1f777df 12 0x12f0201340224020a020308]⟩,⟨2,90264,0x110101011200,[.raw 2 0x35ddd7f 6 0x13002012e02]⟩,⟨2,12995,0x110101011021,[.raw 2 0x35ddd7d 12 0x1340224020a020308012f02]⟩,⟨2,6041,0x110101011201,[.raw 2 0x35ddd7d 8 0x130020004012f02]⟩,⟨2,91604,0x1002100111000,[.raw 2 0x1fdf57f 10 0x12d0201310130012e06]⟩,⟨2,56903,0x112101011001,[.raw 2 0x35ddd7d 12 0x1310130012d020008012f02]⟩,⟨2,68942,0x1001010101120,[.raw 2 0x1f7775f 12 0x12f02030401340224020a06]⟩,⟨2,34775,0x1011012000111,[.raw 2 0x1d77fd5 10 0x130012e012b06013302]⟩,⟨2,42658,0x101001010021,[.raw 2 0x377ddfd 25 0x1340205320a2f052d052b14240221022002160210020f0f15]⟩,⟨2,15065,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020130012e012d06]⟩,⟨2,38136,0x110211000111,[.raw 2 0x35f5fd5 12 0x1310130012e022408012d02]⟩,⟨2,21008,0x1011010200111,[.raw 2 0x1d77fd5 8 0x12e020a04013302]⟩,⟨2,29326,0x1011010200110,[.raw 2 0x1d77fd7 10 0x12f020a040133020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11848.length) := [(7048,0,0),(13584,0,1),(12471,0,2),(11765,0,3),(12731,0,4),(13005,0,5),(13367,0,6),(13862,0,7),(13263,0,8),(13203,0,9),(13890,0,10),(13176,0,11),(13785,0,12),(0xccd2b,0,15),(0x158c39,0,35),(0x5a5b7,0,43),(0xf9628,0,48),(0x7020b,0,50),(0x9d111,0,51),(6996,1,1),(12318,1,2),(12156,1,3),(12542,1,4),(12381,1,5),(13511,1,6),(13755,1,7),(13800,1,8),(13754,1,9),(13289,1,10),(12157,1,11),(14354,1,12),(6845,2,2),(13844,2,3),(13714,2,4),(13563,2,5),(13411,2,6),(13019,2,7),(13057,2,8),(13047,2,9),(13817,2,10),(14019,2,11),(12066,2,12),(7324,3,3),(14070,3,4),(13183,3,5),(13470,3,6),(12781,3,7),(13328,3,8),(13333,3,9),(13465,3,10),(13727,3,11),(11958,3,12),(0x1010a4,3,45),(6903,4,4),(13528,4,5),(13132,4,6),(12973,4,7),(12999,4,8),(13025,4,9),(13411,4,10),(13913,4,11),(12401,4,12),(0xdd61b,4,31),(0x3810e9,4,36),(6903,5,5),(13393,5,6),(13193,5,7),(12816,5,8),(12818,5,9),(14168,5,10),(14358,5,11),(12082,5,12),(6564,6,6),(12973,6,7),(13162,6,8),(13189,6,9),(12668,6,10),(12969,6,11),(13403,6,12),(6719,7,7),(13161,7,8),(13183,7,9),(13008,7,10),(13010,7,11),(13829,7,12),(0x20fc2b,7,34),(0x41e20,7,36),(0x80ec9,7,45),(6761,8,8),(13555,8,9),(12553,8,10),(12414,8,11),(13930,8,12),(6782,9,9),(12551,9,10),(12457,9,11),(13959,9,12),(6386,10,10),(13917,10,11),(13083,10,12),(7426,11,11),(11797,11,12),(0x62783,11,26),(0x29d8f,11,43),(7416,12,12),(51688,12,45),(0x2f277,13,52),(79983,14,34),(0x392ad,14,43),(82633,14,45),(47958,14,47),(23880,15,24),(0x53f57,23,45),(0x19616,24,34),(0x4ce80,24,36),(0x22d4c,24,45),(14943,24,47),(0x6981e,24,52),(0x3f6c8,25,34),(0x3c63e,25,45),(0x1d070,25,52),(0x56af3,27,35),(0xd2035,27,36),(0x58ab5,28,36),(0x92768,29,36),(0x3ba07,29,52),(0x8b5c4,31,34),(69842,31,48),(0x304c1,32,36),(0x3f334,34,35),(34259,34,47),(0x1a074b,34,50),(0x31c8a1,34,51),(0x3e11b,35,44),(31639,36,38),(8982,36,40),(0x19d25c,36,48),(0x87013,36,50),(29744,40,43),(54955,40,52),(0xe348b,43,49),(0x19e982,43,52),(60371,44,50),(0xf3472,44,52),(0x2ded8,45,50),(0x7b4ce,45,51),(91194,45,52),(59125,47,47),(71989,48,48),(0xa0b7c,48,50),(0x277622,48,51),(0xb60a7,48,52),(0x58333,49,52),(0x4614c,51,52),(0xa4766,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(538,![5,21,-2,39,14,-31,-20,10,-14,-14,-12,31,40]),(56812,![1,-2,-2,-1,2,0,-1,4,0,0,1,1,-1]),(314,![34,26,-20,-40,-22,-4,-3,14,1,1,-1,-16,33]),(422,![25,-1,-22,13,34,-29,-40,33,-1,-1,17,24,29]),(61286,![3,2,2,1,0,2,-2,-1,-1,-1,-4,0,2]),(675,![27,21,16,13,-3,23,-22,-11,-14,-14,-40,-3,19]),(546,![10,-20,15,-3,9,30,-6,-1,-22,-22,20,40,-29])]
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
theorem conclusion : AffineWireTree.Solves t11848 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11848

namespace W113Vega13.C00.N11851
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11851.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,96583,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,80206,0x211011000011,[.raw 2 0x3d75ff5 6 0x13102013502]⟩,⟨2,52190,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,93545,0x110101011200,[.raw 2 0x35ddd7f 6 0x13002012e02]⟩,⟨2,71087,0x1001010100120,[.raw 2 0x1f777df 12 0x12f02013601350132022408]⟩,⟨2,63062,0x1001010101120,[.raw 2 0x1f7775f 12 0x1350132012f060136022404]⟩,⟨2,31695,0x110101011201,[.raw 2 0x35ddd7d 8 0x130020004012f02]⟩,⟨2,0x19765,0x1001010200110,[.raw 2 0x1f77fd7 12 0x12f02013601340133020008]⟩,⟨2,0x1c13b,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020131020204]⟩,⟨2,4741,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013102]⟩,⟨2,48426,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12d0201310224020206]⟩,⟨2,0x21edc,0x120100111100,[.raw 2 0x37df55f 8 0x130022204012b02]⟩,⟨2,43779,0x110101010021,[.raw 2 0x35dddfd 12 0x13602240401350132012f06]⟩,⟨2,2780,0x110101211000,[.raw 2 0x35ddd7f 10 0x1360134013306012e02]⟩,⟨2,9931,0x110101211001,[.raw 2 0x35ddd7d 12 0x13601340133020008012f02]⟩,⟨2,27426,0x112011000011,[.raw 2 0x35f5ff5 8 0x13102012d020204]⟩,⟨2,16280,0x110211000111,[.raw 2 0x35f5fd5 10 0x1310224020206012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11851.length) := [(4591,0,0),(7121,0,1),(7244,0,2),(8273,0,3),(8626,0,4),(8195,0,5),(9001,0,6),(7474,0,7),(7763,0,8),(7671,0,9),(8230,0,10),(8031,0,11),(8069,0,12),(64971,0,13),(0x7883c,0,15),(0x29dfe1,0,35),(7352,0,40),(4164,1,1),(8438,1,2),(7045,1,3),(7441,1,4),(8290,1,5),(7730,1,6),(7835,1,7),(8526,1,8),(8212,1,9),(7611,1,10),(7992,1,11),(7106,1,12),(4276,2,2),(8540,2,3),(7426,2,4),(7860,2,5),(7083,2,6),(8935,2,7),(7664,2,8),(8229,2,9),(8054,2,10),(7485,2,11),(8725,2,12),(0xb0960,2,51),(4238,3,3),(7605,3,4),(8645,3,5),(8456,3,6),(8144,3,7),(7457,3,8),(7275,3,9),(8466,3,10),(7729,3,11),(8586,3,12),(3736,4,4),(8842,4,5),(9213,4,6),(6886,4,7),(7829,4,8),(8077,4,9),(8187,4,10),(7278,4,11),(7613,4,12),(0x41744,4,31),(0x15611e,4,49),(0x1b229,4,50),(0x14eadb,4,51),(3509,5,5),(7262,5,6),(8728,5,7),(7847,5,8),(7937,5,9),(8019,5,10),(8604,5,11),(8707,5,12),(3987,6,6),(8314,6,7),(7895,6,8),(8066,6,9),(8065,6,10),(8524,6,11),(8252,6,12),(3688,7,7),(7708,7,8),(7466,7,9),(8325,7,10),(7504,7,11),(8450,7,12),(1609,7,29),(4151,8,8),(8531,8,9),(7666,8,10),(7899,8,11),(7422,8,12),(3893,9,9),(7673,9,10),(8576,9,11),(7238,9,12),(4098,10,10),(7953,10,11),(8390,10,12),(3473,11,11),(7573,11,12),(4289,12,12),(0xddc47,12,48),(30888,13,29),(1815,14,25),(30223,14,44),(0x1f8e9,14,48),(0x18f76,17,36),(23124,20,36),(0xf179b,24,34),(0x50a0f,24,35),(0x18efdb,24,36),(0x5d628,24,45),(99608,24,49),(0x61469,24,50),(0x563d6,24,51),(0x3923c,24,54),(46687,25,29),(0x33711,25,45),(40004,26,31),(14584,26,51),(0x6b290,26,53),(0x4a765,27,36),(9370,29,43),(0xbf017,31,34),(96162,31,36),(0x95fbe,32,36),(0xb081c,33,36),(2038,33,40),(21053,33,51),(0x77409,34,47),(0x39abc,34,50),(0x119726,34,51),(57152,34,52),(0x9a0a4,35,46),(0x16f971,35,52),(3222,36,44),(0x83975,36,45),(0x8af4b,36,48),(0x407a6,36,53),(18183,40,45),(14431,40,48),(0x325a3,43,48),(0xb79df,43,50),(34161,45,45),(99878,45,46),(0x470a8,45,47),(0x981f2,45,51),(0xb2828,45,53),(36963,46,50),(0x71c80,47,47),(0x1f9ec,47,50),(0x2148a,47,51),(0x16079f,48,51),(0x281d0,50,52),(68909,51,53),(0xfc9c6,51,54),(0x290a7,52,52),(0x21fea,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(646,![4,9,-12,7,40,-31,-27,39,6,6,-12,23,-5]),(519,![11,-31,-10,-39,2,22,-2,16,17,16,-2,-5,-40]),(68071,![1,1,1,-1,-1,-1,1,1,2,-4,1,1,-1]),(448,![7,17,-7,14,25,-40,-28,6,4,4,6,31,28]),(259,![20,-30,10,37,-1,12,14,9,-27,-25,21,-9,40]),(1042,![40,-17,-38,-7,29,-3,28,-18,3,4,0,8,-15]),(531,![6,16,-30,14,-9,-3,-6,12,-12,37,1,-40,10])]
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
theorem conclusion : AffineWireTree.Solves t11851 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11851

namespace W113Vega13.C00.N11852
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11852
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11852.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x7b857c0ea074,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0xd20af5c464b3a8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136020404013102]⟩,⟨2,0x814a1b577140ac,0x1001010200110,[.raw 2 0x1f77fd7 10 0x12f020133020a020006]⟩,⟨2,0x7291c07499d100,0x1001010200111,[.raw 2 0x1f77fd5 8 0x12e020133020a04]⟩,⟨2,0x3de3ecdac05718,0x112101011001,[.raw 2 0x35ddd7d 12 0x1310130012d020008012f02]⟩,⟨2,0x78996a15cb69b8,0x110101011200,[.raw 2 0x35ddd7f 6 0x13002012e02]⟩,⟨2,0x23e218b434f71c,0x110101011201,[.raw 2 0x35ddd7d 8 0x130020004012f02]⟩,⟨2,0x572c311efff978,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020131020204]⟩,⟨2,0xa8452d2312c2c0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013102]⟩,⟨2,0x2893bc661e738,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013102]⟩,⟨2,0x19ac5da6b97c04,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12d0201310224020206]⟩,⟨2,0xe589d089df38c,0x1001200111001,[.raw 2 0x1f7f57d 14 0x12d02000401310130012f022408]⟩,⟨2,0x4ce62e67add990,0x100102111100,[.raw 2 0x37df55f 8 0x133020204012b02]⟩,⟨2,0x65f1ee1f4452c8,0x1001010100210,[.raw 2 0x1f777f7 8 0x12f020130020004]⟩,⟨2,0x34620e3345d9e4,0x1002010100110,[.raw 2 0x1ff77d7 12 0x12f0201310130012d020008]⟩,⟨2,0xc1718903020c18,0x1000210101100,[.raw 2 0x1ff775f 22 0x13602012a01290128012701261421461d141a01af11]⟩,⟨2,0x817f85c9f0b848,0x111021000011,[.raw 2 0x357dff5 8 0x131020136020404]⟩,⟨2,0x422c8b944017f0,0x1001012100011,[.raw 2 0x1f777f5 10 0x133012e012b06013002]⟩,⟨2,0x5dc2b3a2fdff60,0x1021010100011,[.raw 2 0x1f777f5 8 0x12b022204013002]⟩,⟨2,0x15acf0c5d6986c,0x120100111100,[.raw 2 0x37df55f 8 0x130022204012b02]⟩,⟨2,0x25fa4f4ba4a56,0x111021010011,[.raw 2 0x357ddf5 8 0x131020404013602]⟩,⟨2,0x372d5f87df1b2,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013602]⟩,⟨2,0xc6c79d98b9378,0x100101211001,[.raw 2 0x37ddd7d 10 0x133020004012f020a04]⟩,⟨2,0x4400d645324ac,0x1001100211000,[.raw 2 0x1f5fd7f 12 0x12d02013102240223020208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11852.length) := [(0x1cdd853a2cbddc,0,40),(0x6dbd91b7ec7724,0,41),(0xf08ab23ace43c8,13,13),(0x3e36a413a0f390,13,26),(0x2328d1093cde9ec,13,50),(0xcce3c8c05f8040,13,51),(0x28f7af47e953dbc,13,53),(0x53a45249b6a448,14,14),(0x3aa24cd89f51710,14,35),(0x2d76ba9add1834,14,47),(0xae1927515bc8,14,50),(0x61ecf01f727c6c,14,54),(0x289f11fdc61bc4,15,45),(0x13bf74ac668d16c,15,50),(0x5673688230dacc,15,51),(0x2cc784d9d38fe14,15,54),(0x3e6676a856ab58,16,26),(0x95564e96df5d4c,16,48),(0xea57191cca3b28,16,53),(0x1e63e0a40c49620,21,54),(0x53b7dc6e405c20,22,33),(0xa8139a2bcf7110,22,53),(0xf0696568c96eea,22,54),(0x1e53c61232bdb60,24,34),(0xafd3f32ad0e6b50,24,36),(0x10dd19b5b99ba2a,24,45),(0x1a537bb285a7960,24,50),(0x2d388875cad0844,24,51),(0x79a8876868d140,26,26),(0x2ba0fc84f5d878,26,33),(0x163297e9a400,26,36),(0x3ade5939ce46eae,26,45),(0x9612fe16dc0f24,26,50),(0x256bfe0f159807c,26,53),(0x2a57340f80c1364,26,54),(0xfe24f4ffeded20,27,34),(0x2314ded2d6f2de,27,54),(0x40088a82c29190,28,29),(0xb98c4828a3a78,28,34),(0x13395fd6b7c0c8,28,45),(0x221923e63c84720,28,54),(0x2156493cce113c0,29,34),(0x9cbac135dc3518,29,35),(0x2377cdcfafecfd0,29,44),(0x37885961d07f17a,29,45),(0x3491db00672b6c0,29,50),(0xd3286ff3cf3384,29,51),(0x8e49d056d28ff8,29,54),(0x50cda1a42e7678,32,32),(0x7989566343d84,32,54),(0x7c861d66f37e38,33,33),(0x13614d41f4937b8,33,53),(0x44a1e0d47cda34,35,38),(0xf4ac3e39857b90,35,40),(0x32268f7be466fc,35,42),(0xbd38abfa5cfc58c,36,48),(0x51ee64f635af6b,38,45),(0x347f29869995e,38,51),(0x410b4b0b30b63,38,54),(0x3bb75121836e,40,40),(0xa51459a33950ce,43,48),(0x1736c7864cad65a,44,44),(0x141d92808c96f70,45,45),(0x764ac9a32a3ac2a,47,47),(0x38071a5069afa9c,47,50),(0x5781994d7db718c,48,51),(0x20603a450c7919c,48,52),(0xd21880b6c34d54,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11852 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11852

namespace W113Vega13.C00.N11854
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11854
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11854.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x71ce8fb8eeff400a08,0x1001010200110,[.raw 2 0x1f77fd7 10 0x12f020133020a020006]⟩,⟨2,0x1b7fd62355be5a1f926,0x1001020111000,[.raw 2 0x1f7f57f 21 0x136020535052e052c0a24041f021d020f020e0f11]⟩,⟨2,0x246292fbeb68da8128,0x1001010100211,[.raw 2 0x1f777f5 6 0x12e02013002]⟩,⟨2,0x11ce9b7114594ae40ae,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020131020204]⟩,⟨2,0x89cec43fee65c1568,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12d020535052e052c0a24041f021d020f020e0f11]⟩,⟨2,0x98f52fbdf9d5350cc0,0x1001020100110,[.raw 2 0x1f7f7d7 14 0x12f02013601310130022402000a]⟩,⟨2,0xeaf28de56fdf4c2c0,0x12011000011,[.raw 2 0x3df5ff5 10 0x13502012d020b020206]⟩,⟨2,0x5d86704db65819f234,0x11021000011,[.raw 2 0x3d7dff5 12 0x1350201360224020b020208]⟩,⟨2,0x29246294b8e35016ee,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020130022204]⟩,⟨2,0xe5a43d7998a8a262,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020133020204]⟩,⟨2,0xd2cf2469eb12a1df50,0x100102111000,[.raw 2 0x37df57f 8 0x13302012b020204]⟩,⟨2,0x321b92c3ec20e728ac,0x100102111100,[.raw 2 0x37df55f 8 0x133020204012b02]⟩,⟨2,0x936a44cff2508301f0,0x120100111100,[.raw 2 0x37df55f 8 0x130022204012b02]⟩,⟨2,0x1d55da64b7c604a248,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013302]⟩,⟨2,0xe1614bb8cfb26d1ac4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224020206013102]⟩,⟨2,0x9875d2a9c585c823a8,0x1001012100011,[.raw 2 0x1f777f5 10 0x133012e012b06013002]⟩,⟨2,0x3a1b6d1868e0225056,0x110101011201,[.raw 2 0x35ddd7d 8 0x130020004012f02]⟩,⟨2,0x427594204f260feb0,0x1001200111001,[.raw 2 0x1f7f57d 14 0x12d02000401310130012f022408]⟩,⟨2,0x486d529fb301de059e,0x110121000111,[.raw 2 0x35ddfd5 21 0x535052e052c0a24041f021d020f020e0f11013602]⟩,⟨2,0x1c601d0eb50a9302d6,0x10211000111,[.raw 2 0x3df5fd5 12 0x1350224020206012d020b04]⟩,⟨2,0xaef1a9f2b33a330c4,0x11010200110,[.raw 2 0x3d77fd7 16 0x1350130012f0222080133020c020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11854.length) := [(0x83e1b5fef1027572cc,0,40),(0x3b2989dcf6de5eec82,0,41),(0x1827b6f5a2559f816a,0,42),(0x6cee4176cb58bbd62c,3,13),(0x210d5aff3daccc9abc,11,13),(0x29934c487e9a56d18d8,11,16),(0xa0cb3f7fa75fbb0bac,11,19),(0x246ff3462270f9cb214,12,13),(0x6b0c5f8aa91f59b4dc4,12,26),(0x5d2c987cb79222da13c,12,33),(0x9a0057af087371b2c,13,18),(0x325a463ba2f1d91e3da,13,54),(0x22185c64a86e052fe5c,14,14),(0xa39ed696c7d9d4a,14,42),(0xab32cb4bcba6e2d3c8,14,47),(0x20313ddd007d2b5bd1e,14,49),(0x3b0f7c1a171938146c,15,22),(0x210d5aff3daccc9abc,15,35),(0x1168f85e403d5be0e3a,15,45),(0xe6d9c5078dae084cc,16,26),(0x343fbc6064b35c092c,16,33),(0xdc842eba33cdf60c5c,16,54),(0xb4e2730fc3e5698c0,17,34),(0x43fb67440f32ae87f34,17,36),(0xbeb94302b28cbba48e,18,54),(0x762f7e8815f263fa18,19,33),(0x9504676356214731d8,22,35),(0x8cd5a9fdedcbe62e108,22,36),(0xac8566ede0b96f5c7c,22,44),(0xc6fc28e2809767e4c2,22,54),(0x4a9b6a7f2848dea2ebc,24,34),(0x23adcc987756dded936,24,45),(0x8888a57bac8d06c720,24,47),(0x31faecfd20fc8e40264,24,51),(0x1fdc31c9a139d2ffe70,25,45),(0x1359daedfb1d8275244,25,54),(0x28719d139610e027bc,26,26),(0xb81fd43f80f2d3258,26,33),(0x5c03419feadca6e9684,26,34),(0xf1bc4298ef76e22918,26,54),(0x286ca9902bd5e0ad790,27,36),(0x82acdcfcec40872ce8,27,47),(0x46b01da7018ac5440e,27,53),(0x119f7423a05d357ba54,28,44),(0xcff3c16b54115d300,29,29),(0x6d4d280f8427584e70,29,44),(0x3b56d24139188958748,31,34),(0x71ce29aa4af3a9b8eb0,31,36),(0x2ada560381763e60d4,32,32),(0x2c4425db2a9553af47c,32,35),(0x11e44252c348cde88b0,33,33),(0x27d943005d6f8542b8,33,36),(0x23e85e9f060c67bc006,33,45),(0x2512e615e45f5b49142,33,51),(0x468d078dc7c7c9b4016,33,54),(0x75af37a47207549038,34,38),(0xf4e9f37c23e84d9ca,34,40),(0x7670d30e1de7154a64,35,40),(0x718e9494b81e1df240,36,38),(0x84eb28409e4c1fd60,36,39),(0x464be4d2a839576a49,38,45),(0x27ea01f528170bc0d,38,51),(0x1371cd5b0cfaa13332,40,51),(0x37262bae37a4153d2,40,53),(0x6bb23494ffc296007a,41,45),(0x361f0a863d48078fd5,42,44),(0x4f9dff376366b99cdb,42,53),(0x2b1001dc4dfa4c59fcb,47,47),(0x607b4c3635a6ae6958,50,54),(0xd4fb377278c55c0815,52,52),(0x1518e8621833e7bf47c,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11854 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11854

namespace W113Vega13.C00.N11855
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11855
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11855.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,77422,0x1102100111100,[.raw 2 0x17df55f 10 0x12d020b020206013502]⟩,⟨2,76194,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013602]⟩,⟨2,3062,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013102]⟩,⟨2,36541,0x112101011001,[.raw 2 0x35ddd7d 12 0x1310130012d020008012f02]⟩,⟨2,32238,0x110101011200,[.raw 2 0x35ddd7f 6 0x13002012e02]⟩,⟨2,45716,0x110101011201,[.raw 2 0x35ddd7d 8 0x130020004012f02]⟩,⟨2,0x25f4d,0x21011000011,[.raw 2 0x3f75ff5 10 0x1350201300222020c06]⟩,⟨2,32143,0x12011000011,[.raw 2 0x3df5ff5 10 0x13502012d020b020206]⟩,⟨2,34158,0x11012000011,[.raw 2 0x3d77ff5 10 0x135020133020c020206]⟩,⟨2,0x19d4d,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020131020204]⟩,⟨2,49599,0x1001010200110,[.raw 2 0x1f77fd7 29 0x12f02053605350533052d012814241e230a2208210220021c0a002319]⟩,⟨2,0x18ea4,0x1001010100210,[.raw 2 0x1f777f7 8 0x12f020130020004]⟩,⟨2,22010,0x1001010100211,[.raw 2 0x1f777f5 6 0x12e02013002]⟩,⟨2,0x1eb41,0x120100111100,[.raw 2 0x37df55f 8 0x130022204012b02]⟩,⟨2,20158,0x1120100111100,[.raw 2 0x17df55f 10 0x1300222020c06013502]⟩,⟨2,81670,0x110201000111,[.raw 2 0x35fdfd5 8 0x13602012d020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11855.length) := [(14333,0,0),(29271,0,1),(28745,0,2),(29060,0,3),(29066,0,4),(28619,0,5),(28676,0,6),(29074,0,7),(28858,0,8),(28880,0,9),(28773,0,10),(29045,0,11),(28865,0,12),(0xb0503,0,13),(0x1d00c,0,33),(0x1a46d1,0,34),(0x59e88a,0,35),(0x5a843e,0,36),(76410,0,50),(0x11626b,0,51),(83979,0,53),(13635,1,1),(28705,1,2),(28448,1,3),(28563,1,4),(29302,1,5),(29112,1,6),(29447,1,7),(28832,1,8),(28863,1,9),(29400,1,10),(28640,1,11),(28902,1,12),(14047,2,2),(28870,2,3),(29168,2,4),(28334,2,5),(29198,2,6),(29280,2,7),(28859,2,8),(28880,2,9),(29221,2,10),(28974,2,11),(29331,2,12),(0xeccb2,2,36),(0x10c9c6,2,51),(13965,3,3),(0xe685a,3,4),(28816,3,5),(29164,3,6),(28624,3,7),(29344,3,8),(29371,3,9),(28436,3,10),(28621,3,11),(28471,3,12),(0xd95f7,3,15),(0x1bd43,3,26),(0x23fd9e,3,36),(0x16a8a8,3,45),(14311,4,4),(29178,4,5),(28844,4,6),(28746,4,7),(28847,4,8),(28852,4,9),(28847,4,10),(28693,4,11),(28675,4,12),(0x506db,4,51),(14119,5,5),(29045,5,6),(28912,5,7),(29018,5,8),(29019,5,9),(28809,5,10),(29056,5,11),(29063,5,12),(14123,6,6),(29243,6,7),(28832,6,8),(28841,6,9),(28690,6,10),(29083,6,11),(28490,6,12),(13849,7,7),(28936,7,8),(28896,7,9),(28438,7,10),(28534,7,11),(28829,7,12),(0x13bacb,7,45),(14237,8,8),(28501,8,9),(29224,8,10),(28846,8,11),(29257,8,12),(14246,9,9),(29252,9,10),(28876,9,11),(29209,9,12),(14070,10,10),(28815,10,11),(28355,10,12),(14308,11,11),(28927,11,12),(0x8074b,11,13),(0x654ca,11,24),(0x13c737,11,26),(0xe263b,11,48),(14046,12,12),(0x2ef9c,12,26),(0x4ed00,12,33),(0x85d8e,12,36),(0x20e806,12,48),(0xd6f31,12,51),(15780,13,51),(20175,14,45),(0x1aec9,15,51),(14645,16,44),(0x2da1e,23,34),(35757,23,45),(0x87199,24,34),(0x67a3f,24,45),(0x7df80,25,45),(25569,26,33),(0x2791a,26,36),(0x657cb,29,51),(17211,29,53),(0x20059,31,45),(69435,33,33),(0x5660b,34,35),(0x592fd0,34,36),(0xc21c5,34,44),(0x13efdf,34,48),(0x2efcf,34,51),(93821,34,52),(0x94ba0,34,53),(43064,35,35),(77923,35,36),(0x72ce4,35,44),(0x9b6a2,35,45),(0x14c2a7,35,48),(0xcda7b,35,52),(0x89aba,36,36),(0x4d78af,36,48),(0x955c6,36,52),(1481,38,45),(4915,40,53),(0x1fba8,44,50),(0x895ac,44,51),(0x3530a,44,53),(0x61a92,45,50),(0xc2e6c,45,51),(0x329fa,45,52),(0x7df49,47,47),(0x1f847,47,48),(0x55ae8,47,52),(0x126d0c,48,51),(0xb598b,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(30561,![1,0,1,1,-1,1,2,-4,-1,-1,1,-2,2]),(1030,![13,5,10,6,-7,10,22,-40,-14,-14,6,-17,20]),(710,![14,-40,7,-22,-13,17,6,3,6,6,2,-10,-10]),(588,![0,30,25,-25,-6,0,-6,-32,21,21,-40,-5,-32]),(460,![1,-3,-40,-33,14,-37,37,-8,18,18,-3,-5,18])]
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
theorem conclusion : AffineWireTree.Solves t11855 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11855

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve11855 : AffineWireTree.Solves t11855 goal := N11855.conclusion
theorem solve11854 : AffineWireTree.Solves t11854 goal := N11854.conclusion
theorem solve11853 : AffineWireTree.Solves t11853 goal := AffineWireTree.combine t11853 l11853 goal solve11854 solve11855
theorem solve11852 : AffineWireTree.Solves t11852 goal := N11852.conclusion
theorem solve11851 : AffineWireTree.Solves t11851 goal := N11851.conclusion
theorem solve11850 : AffineWireTree.Solves t11850 goal := AffineWireTree.combine t11850 l11850 goal solve11851 solve11852
theorem solve11849 : AffineWireTree.Solves t11849 goal := AffineWireTree.combine t11849 l11849 goal solve11850 solve11853
theorem solve11848 : AffineWireTree.Solves t11848 goal := N11848.conclusion
theorem solve11847 : AffineWireTree.Solves t11847 goal := AffineWireTree.combine t11847 l11847 goal solve11848 solve11849
theorem solve11846 : AffineWireTree.Solves t11846 goal := N11846.conclusion
theorem solve11845 : AffineWireTree.Solves t11845 goal := N11845.conclusion
theorem solve11844 : AffineWireTree.Solves t11844 goal := AffineWireTree.combine t11844 l11844 goal solve11845 solve11846
theorem solve11843 : AffineWireTree.Solves t11843 goal := N11843.conclusion
theorem solve11842 : AffineWireTree.Solves t11842 goal := AffineWireTree.combine t11842 l11842 goal solve11843 solve11844
theorem solve11841 : AffineWireTree.Solves t11841 goal := N11841.conclusion
theorem solve11840 : AffineWireTree.Solves t11840 goal := N11840.conclusion
theorem solve11839 : AffineWireTree.Solves t11839 goal := AffineWireTree.combine t11839 l11839 goal solve11840 solve11841
theorem solve11838 : AffineWireTree.Solves t11838 goal := AffineWireTree.combine t11838 l11838 goal solve11839 solve11842
theorem solve11837 : AffineWireTree.Solves t11837 goal := N11837.conclusion
theorem solve11836 : AffineWireTree.Solves t11836 goal := N11836.conclusion
theorem solve11835 : AffineWireTree.Solves t11835 goal := N11835.conclusion
theorem solve11834 : AffineWireTree.Solves t11834 goal := N11834.conclusion
theorem solve11833 : AffineWireTree.Solves t11833 goal := AffineWireTree.combine t11833 l11833 goal solve11834 solve11835
theorem solve11832 : AffineWireTree.Solves t11832 goal := AffineWireTree.combine t11832 l11832 goal solve11833 solve11836
theorem solve11831 : AffineWireTree.Solves t11831 goal := AffineWireTree.combine t11831 l11831 goal solve11832 solve11837
theorem solve11830 : AffineWireTree.Solves t11830 goal := N11830.conclusion
theorem solve11829 : AffineWireTree.Solves t11829 goal := AffineWireTree.combine t11829 l11829 goal solve11830 solve11831
theorem solve11828 : AffineWireTree.Solves t11828 goal := AffineWireTree.combine t11828 l11828 goal solve11829 solve11838
theorem solve11827 : AffineWireTree.Solves t11827 goal := AffineWireTree.combine t11827 l11827 goal solve11828 solve11847
theorem solve11826 : AffineWireTree.Solves t11826 goal := N11826.conclusion
theorem solve11825 : AffineWireTree.Solves t11825 goal := N11825.conclusion
theorem solve11824 : AffineWireTree.Solves t11824 goal := AffineWireTree.combine t11824 l11824 goal solve11825 solve11826
theorem solve11823 : AffineWireTree.Solves t11823 goal := N11823.conclusion
theorem solve11822 : AffineWireTree.Solves t11822 goal := AffineWireTree.combine t11822 l11822 goal solve11823 solve11824
theorem solve11821 : AffineWireTree.Solves t11821 goal := N11821.conclusion
theorem solve11820 : AffineWireTree.Solves t11820 goal := N11820.conclusion
theorem solve11819 : AffineWireTree.Solves t11819 goal := AffineWireTree.combine t11819 l11819 goal solve11820 solve11821
theorem solve11818 : AffineWireTree.Solves t11818 goal := AffineWireTree.combine t11818 l11818 goal solve11819 solve11822
theorem solve11817 : AffineWireTree.Solves t11817 goal := N11817.conclusion
theorem solve11816 : AffineWireTree.Solves t11816 goal := AffineWireTree.combine t11816 l11816 goal solve11817 solve11818
theorem solve11815 : AffineWireTree.Solves t11815 goal := AffineWireTree.combine t11815 l11815 goal solve11816 solve11827
theorem solve11814 : AffineWireTree.Solves t11814 goal := N11814.conclusion
theorem solve11813 : AffineWireTree.Solves t11813 goal := N11813.conclusion
theorem solve11812 : AffineWireTree.Solves t11812 goal := AffineWireTree.combine t11812 l11812 goal solve11813 solve11814
theorem solve11811 : AffineWireTree.Solves t11811 goal := N11811.conclusion
theorem solve11810 : AffineWireTree.Solves t11810 goal := N11810.conclusion
theorem solve11809 : AffineWireTree.Solves t11809 goal := N11809.conclusion
theorem solve11808 : AffineWireTree.Solves t11808 goal := AffineWireTree.combine t11808 l11808 goal solve11809 solve11810
theorem solve11807 : AffineWireTree.Solves t11807 goal := AffineWireTree.combine t11807 l11807 goal solve11808 solve11811
theorem solve11806 : AffineWireTree.Solves t11806 goal := AffineWireTree.combine t11806 l11806 goal solve11807 solve11812
theorem solve11805 : AffineWireTree.Solves t11805 goal := N11805.conclusion
theorem solve11804 : AffineWireTree.Solves t11804 goal := N11804.conclusion
theorem solve11803 : AffineWireTree.Solves t11803 goal := N11803.conclusion
theorem solve11802 : AffineWireTree.Solves t11802 goal := N11802.conclusion
theorem solve11801 : AffineWireTree.Solves t11801 goal := AffineWireTree.combine t11801 l11801 goal solve11802 solve11803
theorem solve11800 : AffineWireTree.Solves t11800 goal := AffineWireTree.combine t11800 l11800 goal solve11801 solve11804
theorem solve11799 : AffineWireTree.Solves t11799 goal := AffineWireTree.combine t11799 l11799 goal solve11800 solve11805
theorem solve11798 : AffineWireTree.Solves t11798 goal := AffineWireTree.combine t11798 l11798 goal solve11799 solve11806
theorem solve11797 : AffineWireTree.Solves t11797 goal := AffineWireTree.combine t11797 l11797 goal solve11798 solve11815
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
    have v11715 : Valid t11715 x := by
      refine push_valid 38 t11714 ⟨l11714, false⟩ x v11714 ?_
      change 0 ≤ evalLinear l11714 x
      rw [e11714]
      exact hpos 4920 (by decide)
    have e11715 : evalLinear l11715 x = signedMass w 3416 := eval_mask w 3416 l11715 (by decide +kernel)
    have v11795 : Valid t11795 x := by
      refine push_valid 38 t11715 ⟨negLinear l11715, true⟩ x v11715 ?_
      change 0 < evalLinear (negLinear l11715) x
      rw [evalLinear_neg, e11715]
      exact neg_pos.mpr (hneg 3416 (by decide))
    have e11795 : evalLinear l11795 x = signedMass w 4774 := eval_mask w 4774 l11795 (by decide +kernel)
    have v11796 : Valid t11796 x := by
      refine push_valid 38 t11795 ⟨l11795, false⟩ x v11795 ?_
      change 0 ≤ evalLinear l11795 x
      rw [e11795]
      exact hpos 4774 (by decide)
    have e11796 : evalLinear l11796 x = signedMass w 3420 := eval_mask w 3420 l11796 (by decide +kernel)
    have v11797 : Valid t11797 x := by
      refine push_valid 38 t11796 ⟨l11796, false⟩ x v11796 ?_
      change 0 ≤ evalLinear l11796 x
      rw [e11796]
      exact hpos 3420 (by decide)
    exact solve11797 x (fun j => hw.nonneg _) (weights_mass w hw) v11797
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
