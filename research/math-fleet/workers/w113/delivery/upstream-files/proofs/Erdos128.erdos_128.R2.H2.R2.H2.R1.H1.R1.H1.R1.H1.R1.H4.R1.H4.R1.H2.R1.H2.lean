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
def t11856 := AffineClosure.negative t11796 l11796
def l11856 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t11857 := AffineClosure.positive t11856 l11856
def l11857 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t11858 := AffineClosure.positive t11857 l11857
def l11858 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11859 := AffineClosure.positive t11858 l11858
def t11860 := AffineClosure.negative t11858 l11858
def l11860 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11861 := AffineClosure.positive t11860 l11860
def l11861 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t11862 := AffineClosure.positive t11861 l11861
def l11862 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11863 := AffineClosure.positive t11862 l11862
def t11864 := AffineClosure.negative t11862 l11862
def t11865 := AffineClosure.negative t11861 l11861
def t11866 := AffineClosure.negative t11860 l11860
def l11866 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11867 := AffineClosure.positive t11866 l11866
def l11867 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t11868 := AffineClosure.positive t11867 l11867
def l11868 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t11869 := AffineClosure.positive t11868 l11868
def t11870 := AffineClosure.negative t11868 l11868
def t11871 := AffineClosure.negative t11867 l11867
def l11871 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,1,1]
def t11872 := AffineClosure.positive t11871 l11871
def l11872 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t11873 := AffineClosure.positive t11872 l11872
def l11873 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t11874 := AffineClosure.positive t11873 l11873
def t11875 := AffineClosure.negative t11873 l11873
def t11876 := AffineClosure.negative t11872 l11872
def t11877 := AffineClosure.negative t11871 l11871
def t11878 := AffineClosure.negative t11866 l11866
def t11879 := AffineClosure.negative t11857 l11857
def l11879 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t11880 := AffineClosure.positive t11879 l11879
def l11880 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t11881 := AffineClosure.positive t11880 l11880
def l11881 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11882 := AffineClosure.positive t11881 l11881
def l11882 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11883 := AffineClosure.positive t11882 l11882
def t11884 := AffineClosure.negative t11882 l11882
def t11885 := AffineClosure.negative t11881 l11881
def t11886 := AffineClosure.negative t11880 l11880
def t11887 := AffineClosure.negative t11879 l11879
def l11887 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t11888 := AffineClosure.positive t11887 l11887
def t11889 := AffineClosure.negative t11887 l11887
def l11889 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t11890 := AffineClosure.positive t11889 l11889
def l11890 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11891 := AffineClosure.positive t11890 l11890
def t11892 := AffineClosure.negative t11890 l11890
def t11893 := AffineClosure.negative t11889 l11889
def t11894 := AffineClosure.negative t11856 l11856
def l11894 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11895 := AffineClosure.positive t11894 l11894
def l11895 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t11896 := AffineClosure.positive t11895 l11895
def l11896 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11897 := AffineClosure.positive t11896 l11896
def t11898 := AffineClosure.negative t11896 l11896
def t11899 := AffineClosure.negative t11895 l11895
def t11900 := AffineClosure.negative t11894 l11894
def l11900 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11901 := AffineClosure.positive t11900 l11900
def l11901 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t11902 := AffineClosure.positive t11901 l11901
def l11902 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11903 := AffineClosure.positive t11902 l11902
def t11904 := AffineClosure.negative t11902 l11902
def t11905 := AffineClosure.negative t11901 l11901
def l11905 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11906 := AffineClosure.positive t11905 l11905
def t11907 := AffineClosure.negative t11905 l11905
def t11908 := AffineClosure.negative t11900 l11900
def l11908 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t11909 := AffineClosure.positive t11908 l11908
def l11909 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11910 := AffineClosure.positive t11909 l11909
def l11910 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11911 := AffineClosure.positive t11910 l11910
def t11912 := AffineClosure.negative t11910 l11910
def t11913 := AffineClosure.negative t11909 l11909
def l11913 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11914 := AffineClosure.positive t11913 l11913
def t11915 := AffineClosure.negative t11913 l11913
def l11915 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,1,1]
def t11916 := AffineClosure.positive t11915 l11915
def l11916 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t11917 := AffineClosure.positive t11916 l11916
def l11917 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11918 := AffineClosure.positive t11917 l11917
def t11919 := AffineClosure.negative t11917 l11917
def t11920 := AffineClosure.negative t11916 l11916
def t11921 := AffineClosure.negative t11915 l11915
def l11921 : Linear 13 := ![-1,1,-1,1,-1,-1,1,-1,-1,1,1,1,-1]
def t11922 := AffineClosure.positive t11921 l11921
def t11923 := AffineClosure.negative t11921 l11921
def l11923 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11924 := AffineClosure.positive t11923 l11923
def t11925 := AffineClosure.negative t11923 l11923
def t11926 := AffineClosure.negative t11908 l11908
def l11926 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11927 := AffineClosure.positive t11926 l11926
def t11928 := AffineClosure.negative t11926 l11926
def l11928 : Linear 13 := ![1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t11929 := AffineClosure.positive t11928 l11928
def l11929 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t11930 := AffineClosure.positive t11929 l11929
def t11931 := AffineClosure.negative t11929 l11929
def t11932 := AffineClosure.negative t11928 l11928
def l11932 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t11933 := AffineClosure.positive t11932 l11932
def l11933 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t11934 := AffineClosure.positive t11933 l11933
def t11935 := AffineClosure.negative t11933 l11933
def t11936 := AffineClosure.negative t11932 l11932
def l11936 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11937 := AffineClosure.positive t11936 l11936
def t11938 := AffineClosure.negative t11936 l11936
end W113Vega13.C00

namespace W113Vega13.C00.N11859
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11859
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11859.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x13ab1d6d362e60828,0x1001010121000,[.raw 2 0x1f7777f 22 0x133024131412c022914240a233021041d020d018211]⟩,⟨2,0xf86c67ce07e1ecb2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x18c5de82aaeb2142,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020132020204]⟩,⟨2,0x13347baf1328cc8d6,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12d0205321e311e2c01290a24161f3c0d]⟩,⟨2,0x25fb04cc78f6773ac,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩,⟨2,0x6ef4834d81f54e8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0x7e5c1e6e3e96cc3a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1330224020206013202]⟩,⟨2,0x4e4c3e989e81db7e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x250a8047876ed2aa,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013102]⟩,⟨2,0x1bbcf25a2a940800,0x111021000011,[.raw 2 0x357dff5 10 0x1320201330224020206]⟩,⟨2,0x135b742f10c52cd5c,0x1001020110100,[.raw 2 0x1f7f5df 14 0x1330131012c0601320224020306]⟩,⟨2,0x1f3e0566050f0ada,0x102101110000,[.raw 2 0x37dd5ff 12 0x132012d012c060131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11859.length) := [(0x1001aa81fa8c50f90,11,17),(0x38518ddc89d15cf4,11,18),(0x1b7e314612cfa42fc,12,18),(0x872745dd031169a9c,12,26),(0x25c01d1aabc552ab0,12,33),(0x9c9920405340a62c,13,13),(0xb9fe3def21f32e18,13,14),(0x83c3f6f6a14d36d4,13,33),(0x379208ce93c6aa5a,13,43),(0x27b6a25f476224b56,13,45),(0x281c141a9e13cd82e,13,48),(0xda1e0448eda3314,14,14),(0x21d35faf3fdbd3c4,14,16),(0xb0f79c145ca55db8,14,18),(0x183cff0b587462ea,14,39),(0x4a15008f0edda554,15,22),(0x54906f361fa5916a,15,45),(0xd4beb075f7c7690e,15,51),(0x4a15008f0edda554,16,31),(0x4270cbdadb1a74c0,16,33),(0x134facd457c4b600,18,33),(0x28a86dd2ecfc466c,19,33),(0x2f529d056011eea30,19,45),(0x23de1d62e8cd67ec,21,48),(0x5002e3d573afdb16c,22,36),(0x170cd85d69382a95e,22,51),(0x145283499d44a52c,23,48),(0x1135e963b7035ed8,24,24),(0x9e26dd0c11c65ca4,24,44),(0x2542eeed086e4974a,24,45),(0x3d1925714051cc4,25,29),(0xb8b6d6b7b69e0a70,25,45),(0x50e16783aef1cfc2,26,45),(0x5cc8ee3ab5e1e1de4,26,48),(0x1244190471d1ce3cc,26,51),(0x98d6c45cafda7140,27,32),(0x5391bb1b668df785a,27,48),(0x11ecd21976d4fd04a,28,44),(0x2471ff031cd0cda34,29,44),(0xe542ca08c47a5fc,30,49),(0xdfb7b812f5418d00,31,31),(0xee9af00221f12b2c,31,36),(0xbad42233d0ff29a,31,40),(0x13ba1007c5e433c2c,31,48),(0x7839cbf7089806a8,32,32),(0x49abe28abb5b7654,32,38),(0x7270a8302b84f148,32,44),(0x11f4a8179b51d0a4,33,33),(0x2051f2b43f9e9f9c4,33,45),(0x25a98c0df5b45bd84,33,48),(0x83e9c1bbe2c50d8e,36,39),(0x6e91f75338e42336,36,40),(0x623dde5a5b12b2e,38,45),(0xbc847c1a0d56fb0,38,47),(0x3ffec56d3361c7c,38,49),(0x334349e51cc44689,38,51),(0x2cd95c639b75643,39,43),(0x120237c135fdec75,39,44),(0x3ce0f3a6e7fa698e,39,48),(0x126d1a726e1f1503,39,50),(0x41da9cd86c133bf6,39,51),(0x59e7677a701ce1c,40,43),(0x2f106b911dd14fc0,40,48),(0xf925a92023a7d06,40,49),(0x1dbfc30fc1d4bcca,40,50),(0x41da9cd86c133bf6,40,51),(0x14c732aeef0fd06,41,43),(0x443334e99d7f79ea,41,45),(0x13b91da4af2fc4af,41,48),(0x2ab0fc83318bcdf4,41,49),(0xbbc6ccb19e79e83,41,50),(0x3f0c0aa210ad7354,41,51),(0x124242f7e3306a7d,42,44),(0xd5bf5ec86cd937e,42,49),(0xcb7f00611be8520,42,50),(0x142dc02c6d71a7037,43,50)]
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
theorem conclusion : AffineWireTree.Solves t11859 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11859

namespace W113Vega13.C00.N11863
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11863
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11863.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x15081985f4,0x1001010111002,[.raw 2 0x1f7757f 6 0x13602013302]⟩,⟨2,0x3109da932,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0x111dbd5404,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩,⟨2,0x59c6daace,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0xde90fac92,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404013202]⟩,⟨2,0x5cd1cba2c,0x111021000011,[.raw 2 0x357dff5 8 0x132020134022404]⟩,⟨2,0x41782eccc,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xaf2b908f6,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12d021e351e33053201290a24161f3c0d]⟩,⟨2,0x9768e02e,0x102101111000,[.raw 2 0x37dd57f 12 0x132012d012c020308013102]⟩,⟨2,0x7e970585c,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302013602]⟩,⟨2,0x646692a5e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x3ec8989c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11863.length) := [(0xe679ca82e8,3,3),(0xc9d34555b8,3,12),(0x4a8d9ef980,3,16),(0x15ce5035f0,3,25),(0x300a7d3860,3,36),(0x7dcd26e936,3,52),(0x3d297a5c90,3,54),(0x8f6c18884,4,45),(0x32a1f79968,7,32),(0xec93de47e,11,44),(0x6f6e4ee0fc,12,13),(0x3f3c1809f4,12,33),(0xa7f7330f0,13,33),(0x8a2d382f04,13,35),(0x1a28ea410,14,44),(0x896123b50,14,47),(0x4efcbe582a,15,45),(0x328f6311b0,16,35),(0x2369eda8,16,36),(0x225848ed4,17,47),(0x4279f3000,20,36),(0xaaf1ebd7b8,22,36),(0xd2f8a5804,22,52),(0x139eafb0c,22,54),(0x11c421cee4,24,45),(0x24f1dbf0b8,24,48),(0x54747fc9c,24,53),(0x2d7691a1ec,25,35),(0x880c72510c,25,45),(0x9922ecc938,26,35),(0xa005022a6,26,45),(0xd63da2468,27,47),(0x3cd200424,27,48),(0xff5af4e66,27,53),(0x68a3a904,29,44),(0x1a54d9d0be,29,48),(0x70b931480,30,32),(0x15928f7af8,31,35),(0xa12ad0e000,31,36),(0x1aaa40ddb8,31,48),(0x290d915790,31,53),(0x14b609e7d0,32,32),(0x1624605592,32,45),(0x1c1bbff95a,32,50),(0x11d701b286,32,53),(0xa7535d728,32,54),(0xb3746092c,33,33),(0x3585437640,33,36),(0x5dd58a3c1a,33,45),(0x32bcaa93a,35,39),(0xcbe0b976a,35,43),(0xb5a85aa56a,35,54),(0x5888d224,36,43),(0x8ac641b76,36,50),(0x5891891c2,38,48),(0xe0b0c150,39,53),(0x5b9617ce,39,54),(0x3a9d7fe,40,40),(0x11fd55bc2,40,50),(0x69991d46,42,53),(0x4883e71726,43,50),(0x4f75bbb821,44,45),(0x1ca892e20c,44,47),(0x5559f303,44,50),(0x75156a6e9c,44,51),(0x84b01b4b5a,45,45),(0xf262bed5e8,45,53),(0x22065e471e,47,49),(0xcff9a8db2,47,51),(0x3e168b0d40,48,50),(0x42f4bb9afe,49,53),(0x429eda4a9,50,50),(0x5c3d5203f7,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11863 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11863

namespace W113Vega13.C00.N11864
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11864.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,70744,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,68890,0x1001010110021,[.raw 2 0x1f775fd 10 0x1300204040136020304]⟩,⟨2,0x2b52c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩,⟨2,0x1bd0a,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,82428,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x25519,0x110101000120,[.raw 2 0x35ddfdf 10 0x1360201300204020306]⟩,⟨2,36529,0x110201000110,[.raw 2 0x35fdfd7 10 0x13602012d0207020006]⟩,⟨2,54059,0x1001210111001,[.raw 2 0x1f7757d 10 0x12d0207020006013602]⟩,⟨2,52192,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404013202]⟩,⟨2,93098,0x111021000011,[.raw 2 0x357dff5 8 0x132020134022404]⟩,⟨2,4425,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12d021e351e33053201290a24161f3c0d]⟩,⟨2,34061,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013302]⟩,⟨2,4147,0x110101001120,[.raw 2 0x35ddf5f 10 0x1360203040130020404]⟩,⟨2,1767,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013102]⟩,⟨2,25458,0x110211000111,[.raw 2 0x35f5fd5 17 0x1e351e33053201290a24161f3c0d012d02]⟩,⟨2,27963,0x1012010000111,[.raw 2 0x1df7fd5 12 0x131020132012d012c020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11864.length) := [(29737,0,0),(58962,0,1),(59967,0,2),(0x23f16a,0,3),(58959,0,4),(58772,0,5),(59301,0,6),(58881,0,7),(58693,0,8),(59262,0,9),(57977,0,10),(59845,0,11),(59411,0,12),(0xd1647,0,13),(0x1aa88,0,25),(0x10de71,0,52),(29992,1,1),(58974,1,2),(57941,1,3),(59295,1,4),(58415,1,5),(59623,1,6),(58133,1,7),(58405,1,8),(58827,1,9),(58899,1,10),(59563,1,11),(59665,1,12),(30277,2,2),(57982,2,3),(59961,2,4),(58533,2,5),(58177,2,6),(59052,2,7),(58459,2,8),(59207,2,9),(58895,2,10),(58713,2,11),(58202,2,12),(29241,3,3),(59976,3,4),(58973,3,5),(59368,3,6),(58757,3,7),(59074,3,8),(59991,3,9),(58930,3,10),(59138,3,11),(0x2bfce5,3,12),(0x254dd,3,13),(0x3813a,3,35),(0x882876,3,36),(12508,3,40),(0x135b3e,3,53),(29420,4,4),(58830,4,5),(59120,4,6),(58472,4,7),(58879,4,8),(59307,4,9),(57472,4,10),(59796,4,11),(59993,4,12),(29637,5,5),(59155,5,6),(59435,5,7),(59351,5,8),(59281,5,9),(59282,5,10),(58764,5,11),(58592,5,12),(29358,6,6),(59046,6,7),(59108,6,8),(57993,6,9),(60446,6,10),(58588,6,11),(59012,6,12),(30000,7,7),(59443,7,8),(59308,7,9),(59270,7,10),(58634,7,11),(57960,7,12),(29664,8,8),(59353,8,9),(59246,8,10),(58723,8,11),(58652,8,12),(29486,9,9),(59206,9,10),(58311,9,11),(58774,9,12),(29075,10,10),(59860,10,11),(59162,10,12),(0x16dcfa,10,36),(29496,11,11),(59398,11,12),(0x3d9f5,11,35),(0x18edd,11,36),(0x4c483,11,43),(0x3b579,11,54),(30214,12,12),(0x4937d,12,31),(0x71480,12,33),(0x19c301,12,50),(71280,13,13),(17221,13,33),(0x1945c4,13,35),(0x210bb,13,43),(0x2e5de,13,45),(0x60e94,14,48),(3913,15,40),(68954,16,35),(94011,18,45),(41381,22,35),(0xe8318,25,45),(0x1340ad,26,35),(0x19af8,27,48),(45325,28,36),(0x72340,30,35),(0x2c57f,31,36),(0x3f315,31,48),(0x8c837,32,35),(0x10cd71,32,36),(37364,32,48),(0x6de9c,33,35),(0x42ee1,33,45),(0x10a42d,34,36),(0x8f096,34,53),(20319,35,39),(18734,35,40),(0x132382,35,50),(0x4322b,35,52),(12458,36,40),(0x16d61a,36,45),(0x65d60b,36,49),(0x88a70,36,50),(0x54f13,36,54),(9551,38,48),(143,40,40),(25870,40,48),(381,40,52),(0x2ba6a,43,48),(0x848e5,43,50),(0x131a24,44,45),(85293,44,49),(0x77c19,44,54),(0x2b0a26,45,52),(0x4b9b4,45,53),(0x3dc1d,48,49),(0x287d5,48,50),(0x109e02,48,53),(0x6f701,48,54),(0x245c80,49,52),(0x4b26b,49,53),(0x405be,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(817,![14,26,-3,3,23,-17,3,-33,-17,-9,-8,20,40]),(122,![21,4,-15,0,28,-1,-27,1,-1,-15,40,-23,-9]),(549,![24,-16,40,1,21,-6,-23,3,-6,15,-22,0,-9]),(956,![4,-30,-23,-40,24,-6,19,-4,-5,25,3,9,-2]),(0x1961d,![2,-1,-1,-2,0,4,0,-2,4,-4,-3,0,0]),(550,![27,18,26,-40,-21,-9,19,14,-17,-30,17,20,-18])]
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
theorem conclusion : AffineWireTree.Solves t11864 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11864

namespace W113Vega13.C00.N11865
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11865
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11865.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x31795,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩,⟨2,0x265d4,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,95815,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,46524,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013302]⟩,⟨2,0x1dc1f,0x1000120111100,[.raw 2 0x1fdf55f 8 0x134022404013202]⟩,⟨2,45981,0x111021000011,[.raw 2 0x357dff5 8 0x132020134022404]⟩,⟨2,50472,0x1000210111100,[.raw 2 0x1ff755f 12 0x13402240401330132012d06]⟩,⟨2,65942,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,1673,0x110101011021,[.raw 2 0x35ddd7d 8 0x135020404012f02]⟩,⟨2,66339,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x18c7a,0x110201000111,[.raw 2 0x35fdfd5 8 0x13302012d020704]⟩,⟨2,34985,0x110211000111,[.raw 2 0x35f5fd5 17 0x5321e311e2c01290a24161f3c0d012d02]⟩,⟨2,9097,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11865.length) := [(1020,0,0),(2607,0,1),(5326,0,2),(4004,0,3),(7268,0,4),(3058,0,5),(2988,0,6),(3123,0,7),(3109,0,8),(4810,0,9),(2215,0,10),(4306,0,11),(6224,0,12),(0x186d71,0,47),(1037,1,1),(4905,1,2),(4287,1,3),(7069,1,4),(3411,1,5),(3069,1,6),(2268,1,7),(3460,1,8),(4337,1,9),(2656,1,10),(4823,1,11),(4871,1,12),(559,2,2),(2278,2,3),(3242,2,4),(3581,2,5),(4330,2,6),(3083,2,7),(3570,2,8),(3298,2,9),(5145,2,10),(3976,2,11),(3492,2,12),(0x104930,2,36),(830,3,3),(3348,3,4),(3790,3,5),(2942,3,6),(4621,3,7),(3737,3,8),(4978,3,9),(3357,3,10),(2532,3,11),(5200,3,12),(76508,3,15),(0x4cbe83,3,45),(0x59dc5e,3,49),(1612,4,4),(2658,4,5),(3462,4,6),(3789,4,7),(2627,4,8),(2222,4,9),(2725,4,10),(5000,4,11),(5558,4,12),(0x3fa55,4,45),(0x28ae2c,4,53),(2024,5,5),(4084,5,6),(4313,5,7),(4028,5,8),(4280,5,9),(4575,5,10),(3077,5,11),(2837,5,12),(681,6,6),(6149,6,7),(4037,6,8),(5864,6,9),(2127,6,10),(1238,6,11),(5128,6,12),(1063,7,7),(4321,7,8),(2404,7,9),(6120,7,10),(5443,7,11),(1164,7,12),(0x1d131c,7,45),(1988,8,8),(4309,8,9),(4549,8,10),(3036,8,11),(2841,8,12),(731,9,9),(5400,9,10),(5208,9,11),(1089,9,12),(1203,10,10),(1401,10,11),(4115,10,12),(1044,11,11),(7194,11,12),(0x191ac,11,33),(0x109293,11,35),(0x657bf,11,43),(0x5e660,11,53),(1812,12,12),(0x2e345,12,33),(0x8807d,12,53),(0x1a89ab,13,35),(0x21f7b,13,43),(0x1fb01,13,52),(0x1befa,13,53),(0x2bdf6,14,35),(0x2f1a0,15,53),(0xfd849,22,36),(0x12f470,24,35),(0xcc755,24,36),(0x69518,24,53),(0xd3f36,25,45),(0xfbcce,26,35),(0xc447b,27,35),(0x22c28,27,36),(0x37db8,28,36),(0x2ab81,31,35),(67681,31,36),(38620,31,47),(13565,31,48),(0xdb52f,32,36),(0x22ce8,32,45),(0x49352,32,47),(73512,32,48),(0x5a1d5,32,52),(0xce5b4,33,36),(0x24627,33,44),(0x83d52,33,45),(0x38a65,33,48),(0x29d53,33,52),(0x21208,33,53),(0xe6486,34,36),(0x1294c1,34,52),(66749,35,38),(0x10add4,35,44),(0x1afd80,35,47),(0xe7ecf,35,49),(0x79c28,35,52),(0xae4b9,36,49),(0xd046e,36,52),(0x1b530,43,48),(0x1c7bd7,44,45),(52352,44,47),(0xaf604,44,49),(0x15f653,44,53),(0x1eab83,45,52),(0x83521,47,51),(0x975a7,47,53),(0xa2e6c,48,49),(0x630dd,49,53),(0x5eadb,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(201,![20,31,13,-4,38,-17,-6,-35,-17,-16,-31,31,40]),(34627,![2,-3,-4,0,3,-1,0,3,-1,-1,3,1,2]),(196,![30,40,-30,-34,-35,1,-14,23,1,4,-11,-24,24]),(290,![13,-30,-1,-2,-39,19,-26,9,19,14,-7,-6,-40]),(20882,![2,0,2,-1,0,0,2,-2,0,0,-4,0,-1]),(277,![19,29,29,20,-26,-15,-8,40,-15,-6,-9,-7,8]),(135,![12,-9,-21,1,-16,23,-20,10,23,-1,-2,-40,-30]),(720,![10,-3,-40,2,16,-19,-1,18,-19,20,31,-9,12]),(0x30e7f,![1,2,2,1,-3,-1,-1,4,-1,-1,1,-1,1]),(2638,![39,27,-25,5,-24,-1,31,-21,-1,-40,28,28,-29]),(448,![21,17,-5,9,31,-28,5,14,-28,-7,3,20,40]),(1336,![9,-7,-40,11,18,10,-4,-20,10,10,-8,-9,5]),(682,![6,12,-26,-40,-17,-8,7,2,-8,14,21,-1,0]),(4216,![19,8,-11,25,-7,-1,40,-35,-1,-38,32,40,-38])]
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
theorem conclusion : AffineWireTree.Solves t11865 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11865

namespace W113Vega13.C00.N11869
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11869
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11869.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x143db8f7cc671cb3250f706764,0x12011000011,[.raw 2 0x3df5ff5 10 0x13602012d020b020206]⟩,⟨2,0x8b2212fba0da20938fd61ef36,0x11012000011,[.raw 2 0x3d77ff5 10 0x13602012c020c020306]⟩,⟨2,0x1b1a30ed54d15ec7d0b10a9c82,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x12c0fd00b35cf1e966b5f4b008,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013302]⟩,⟨2,0x173080c5a70c3e13af80ba460,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x7e25a8ec7b981e14aa6972bfa,0x1102100111100,[.raw 2 0x17df55f 10 0x12d020b020206013602]⟩,⟨2,0x121095afd4ac5b7c3b9970ff8,0x1001010111102,[.raw 2 0x1f7755f 6 0x13502013402]⟩,⟨2,0x19cec3ec201d7a78dbe9ca97e,0x1001010110120,[.raw 2 0x1f775df 10 0x12f0204040134020304]⟩,⟨2,0x996c24d020758375e2761bd74,0x1001010111120,[.raw 2 0x1f7755f 10 0x12f0204020306013402]⟩,⟨2,0x7fd105b80761e5043fb68408,0x1001010200110,[.raw 2 0x1f77fd7 31 0x12f02053705360f35193419300a2d022814241e230a22102112200a03411b]⟩,⟨2,0x232122d9ebb69daad5ed1abe6,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0203040134020404]⟩,⟨2,0x9e1b58b06f46a8c2926002eec,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x89b30968ffa03864f4d44f73e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x92ac9abcc01c1d999ea679ef0,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0x446df325f4ae7c2f2b8dca188,0x110101010021,[.raw 2 0x35dddfd 10 0x134020404012f020304]⟩,⟨2,0x91f837702e4ea785c35bd4ad6,0x110201000111,[.raw 2 0x35fdfd5 8 0x13302012d020704]⟩,⟨2,0x36d2b401b2af14d3949932452,0x110211000111,[.raw 2 0x35f5fd5 29 0x19371936193402933102932c012a0929322401d21f0a0f04bf15012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11869.length) := [(0xec861d380b596a0e27cd787b44,3,15),(0xed4183f8889b49ff132816ca5c,3,26),(0x1793c980a52c628456dbfff048,3,29),(0x5d9d85cf38bad6f323faf42b68,3,33),(0x402a5491f3be98e2eeac761690,3,34),(0x186257ad8740f9fa37d89bdbbe,3,44),(0x2d959bcc47ca474146e2b8085a,3,49),(0x175de29c158ce5f531e04952446,6,45),(0x28e1af46997ad3d55861f26850,7,15),(0x3a7588d0144eabd413e6a4390,11,25),(0xd931e73db619178cd2f039c2b0,12,33),(0x3bced9fcac7d3ef780ffa93302,12,45),(0x62a0d01d178956ab0ac8279884,12,53),(0x65241631971a50f8eb26fc7f4,13,13),(0x2fd08d0bb612b4ba2087301588,13,35),(0x14edd0ec015f5da15eba1d134,13,40),(0x2292282d3df1c85202e52ff3e6,13,48),(0x2c5a978b5ef732635cbcabb888,14,35),(0x360e95a3a8b30982075816984,15,15),(0x73d5f9484a0f71a4df466feac,15,36),(0x27ed0aedc92ea18c61faa8c70,15,43),(0x1d4fcaecf97a1424e43430cc32,15,48),(0x2dc4ca5e1d7be8db1bbdd3fdd2,15,54),(0x2b379fba641dbad63df3828ec,17,44),(0x3cc01d6e1481a372dda634f02c,21,35),(0xb7540afe60a5a3e5b34d5968c0,22,36),(0x3f2f97522610fcd69acf60a4c4,24,45),(0x18a80c32ac99723c879c8ee15e,24,47),(0x49f28e5ff6a1a3cb685d49ce22,24,48),(0x54ce586e8b9b27465393594bb4,25,35),(0x5eb206fb65b63c624191e9fca0,25,45),(0x11af94a51a491b8064d52fb29e,25,52),(0x1ab72e5e177114652a6e39c774,26,35),(0x906dc1cd2d4e7ea17d34a763b0,27,35),(0x1f781a7c94261ea32e90b5ac84,27,36),(0x2e8362c4ee32743fa46993ee8,27,47),(0x584397275563676afa9ca8894c,29,36),(0x2dbbb5980c09c7bdb7694c66d2,29,55),(0x1f79ed0eb4601f4181d390deb8,31,34),(0x8ada6b516111a7bccfb9c9004,31,45),(0x275e0a6c1271ce9bbdf5d0d3e,31,47),(0x69449d22ecac117dab621d04e,31,52),(0x816ad323d55a4f68805c268a20,32,36),(0xa5d9e8e06427e3a5011ab97138,33,35),(0x43969aa7b08a063c14541fdcb6,33,44),(0x66d43e80581e8f8e64bd67bfb4,33,52),(0x199309788bff5abe1f17199390,33,55),(0x13d9e68d524b751fc306a7a280,34,47),(0x16a9d0f5e6eb035d7996ce9c7a,34,55),(0x1761d026f1f9945d0320aa6b75e,36,49),(0xa2ab1363affaa36d8ffe2bb6,39,44),(0xa28d5c541e5de557b5f60d66,40,47),(0x145eff6c4a627097f0c033d39,43,49),(0xc0eff5eafbf6cacb50cc103e42,44,45),(0x18b0bfe12e58c2dcacc2725bb9,44,47),(0x4a921dc5f1b37f1130210ea96f,44,52),(0x4ee6b48a7c0f2c384159475dbb,45,53),(0x827d77d5bced4f8221d6ca97ef,45,55),(0x133979864768aa359e82627c5b,47,48),(0x5d34a8f9fde7d43f7cfee78e21,47,49),(0x1ee1ca44f595d7baeff6ade229,47,53),(0x16fa048230197d569a6cef2b47,48,49),(0x57ff220c2e8406c099eae6699,48,54),(0x7df2afd676af9483f64c6a2741,49,54),(0x9959d7991aa982450249be2f31,49,55),(0x5890c044dd8071244b155c0638,52,54),(0x2f180c28707a5942b485000fff,52,55),(0x5f212fcde0021476967ae6948d,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b2986b41534c12010f213454,![4,0,4,0,-1,0,0,-2,0,-1,-3,1,1]),(0x25c88b48c8b6c89d066c20c,![4,-27,-22,9,40,13,1,-16,14,13,-30,-27,6]),(0x45669f861575bce6229aeeb8,![0,0,0,0,0,40,0,0,-39,-1,0,0,-1]),(0x1e5a24b27759ea2451db024c,![12,-24,-7,0,5,5,-29,40,5,-6,15,-11,-30]),(0x1b0b110a0a2481cbfba04e4bbc,![0,0,4,0,0,1,-1,1,1,-1,-4,2,-1]),(0x5937da653a87594e42dfb4e40,![3,1,0,0,-1,1,1,-2,1,-1,-2,-4,-3])]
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
theorem conclusion : AffineWireTree.Solves t11869 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11869

namespace W113Vega13.C00.N11870
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11870
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11870.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xba93be236e7aa5e4650,0x1102100111100,[.raw 2 0x17df55f 10 0x12d020b020206013602]⟩,⟨2,0xed39b789f065b33961e,0x1120100111100,[.raw 2 0x17df55f 23 0xa3705310a2d052c0a230421040f020d140b1413013602]⟩,⟨2,0x20a34d047b2a824e49ac,0x12011000011,[.raw 2 0x3df5ff5 10 0x13602012d020b020206]⟩,⟨2,0x47b2f023067139a32710,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x1177962acabc7cb39b6e,0x21011000011,[.raw 2 0x3f75ff5 23 0x136020a3705310a2d052c0a230421040f020d140b1413]⟩,⟨2,0x1dc36cdde3e5d58bea5c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0x6712082ccb120541d94,0x121011000011,[.raw 2 0x3775ff5 8 0x132020137020404]⟩,⟨2,0x167d53913bb8120a4456,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x1262a1def42631b594f6,0x1001010110120,[.raw 2 0x1f775df 10 0x12f0204040134020304]⟩,⟨2,0xc47fb5752015b8f8282,0x1001010111120,[.raw 2 0x1f7755f 10 0x12f0204020306013402]⟩,⟨2,0x3c780f426045ab592c0,0x1002100110100,[.raw 2 0x1fdf5df 12 0x131012d012c060132020304]⟩,⟨2,0x114a9d46ab01f22e0998,0x1001010210011,[.raw 2 0x1f77df5 14 0x13002040401370132012c020308]⟩,⟨2,0xf0278de5e2207027cc6,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013302]⟩,⟨2,0x1107ccc7952979d04582,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0203040134020404]⟩,⟨2,0x14599ac1f3369a98cdc,0x1001010200110,[.raw 2 0x1f77fd7 31 0x12f02053605350a34052d052c012814241e230a2208210220021c0a03231b]⟩,⟨2,0x79cfcf1d5aa6c63442a,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0x2110c1c4033394a33a0a,0x110201000111,[.raw 2 0x35fdfd5 8 0x13302012d020704]⟩,⟨2,0x1a788260857d12f4c84,0x110211000111,[.raw 2 0x35f5fd5 28 0x53605343c310530412c02290a24301f021b020f020d018217012d02]⟩,⟨2,0x3a60dcbe1a326883f6e,0x10101200100,[.raw 2 0x3dddfdf 16 0x1370136012c060130020b0204020308]⟩,⟨2,0x257ba6e7bf921c53932,0x10101201100,[.raw 2 0x3dddf5f 16 0x1370136012c0203080130020b020406]⟩,⟨2,0x31ad1c89906bedc11a12,0x110101201100,[.raw 2 0x35ddf5f 14 0x1370132012c0203080130020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11870.length) := [(0x3f7c2b183489e4c66884,3,13),(0x1882ab88e155a30212718,3,15),(0x1c7c0df974af003240fb0,3,33),(0x6a9e430e3829d1029bc,3,38),(0x15f74180c26d5061a59a,3,40),(0x3f6f6e01e943c121504,3,45),(0x3074b8ba913823023091a,3,55),(0x3c3c2e5aa865a2ba767c,11,13),(0xa8c73ad4fbfbe4dfae60,11,31),(0x12871d38d1d103d4a39ac,12,33),(0x114be1c8551cbc27ef50,13,14),(0x96a8149f5f59d281fbe0,13,35),(0x97d8de0716255bce8be0,13,52),(0x129b2cad9ce046e144de,13,55),(0x7e3d37dd348e4490bd0,14,15),(0xf370d503000963b2dfa0,14,35),(0x126dfc16fc3c90aae04,15,15),(0x61a3d189c449255987c,15,31),(0x6646f172e9c22b01dbf8,15,35),(0x3a8dd8d6283d66632354,15,47),(0x193ee77f036036d315fa,15,55),(0x9b93aad60b00c414642,16,44),(0x225e460fbf8256776078,18,44),(0x80de33c717338fe4e380,21,35),(0x33214e6780b7bc0f454c,24,24),(0x2e07b1ee17b6b361a196,24,45),(0xc93a1ac2fcd24b5de00c,24,48),(0x794a974a7897c6445b0,25,33),(0x7ea7f9ed3e339b8164e0,25,34),(0x2c059044cdfbed601b8,25,35),(0x135bc858b902a6ad6d00c,25,45),(0x57c39dcf77a6cbfd9e0,25,53),(0x6aa2bdf0d5523b2184a4,25,55),(0xd2d7cd85114bdb84c84,26,36),(0x8994605862b6a77afc0a,26,48),(0x2a7125c6ad1d3128f284,29,36),(0x3ad22d3b901e780363fc,29,54),(0xef03bddd6174785c73bc,31,34),(0x6a8c5f4a2de921081d98,31,45),(0x2a98e4844c8d67fe514c,31,47),(0x2d5c3169ccefac169a08,31,49),(0x88a04042c3405e3be1ca,31,52),(0x8cf8068090165e136c92,31,55),(0x18fe70d470e6ad407e65c,32,36),(0x6a713364e5a7a01a86c2,32,44),(0x551bcde4509b3c682608,33,35),(0x69c9582c74d626d13b88,33,36),(0x31c0428f2f485f245c58,33,48),(0x4871a1ab92dcf40c5b0,33,52),(0x646bd5efa38ccfb07e68,35,49),(0x3bfe211c84da3781ef94,35,53),(0x9e3a9ea43e8976dec88a,35,55),(0x598c7714c1358eaeea678,36,49),(0x18831dbee69e0e8497880,36,53),(0x388800496d80e56cae2,39,44),(0x18d94ec28ec825f2d82df,44,45),(0x20a7940b235a87f3d67e4,44,52),(0xc2c8aee39b3b39a96efa,44,55),(0x2744eae8552b8ac449ed,47,49),(0x8b7ab07c09faa8d5bd00,47,53),(0x7d837111482fad62982a,47,54),(0x345c6f961490b8d9c44,48,49),(0xfe600e78602a8c760be,48,53),(0x2e97846c0699da73a9cf,48,54),(0xf99a7ab8824067471d9f,52,54),(0xd1fdcaa86cd1aeb87a92,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x221eb0bfda06581c3fec,![4,2,-3,-4,0,-3,4,1,-3,0,3,3,-3]),(0x59407e6abb90e2718c,![7,-8,0,0,9,6,-38,40,6,-13,2,1,-32]),(0x52005ee73a6142723ca8,![2,3,2,0,1,0,0,-1,0,-1,-4,1,-1]),(0xbc6bf26292a6323d34,![11,-10,-22,4,40,-3,-2,-4,-3,11,-10,-1,8])]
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
theorem conclusion : AffineWireTree.Solves t11870 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11870

namespace W113Vega13.C00.N11874
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11874
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11874.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x22dbddab370,0x1001010111021,[.raw 2 0x1f7757d 10 0x1300204020306013902]⟩,⟨2,0x555d616bc060,0x1001010110021,[.raw 2 0x1f775fd 10 0x1300204040139020304]⟩,⟨2,0x37a634ffaf66,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xa8530ff3c07c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x51a48380bf86,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0x3b4549b3ebce,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x29ac9b118df6,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x175f7823a0da,0x110101011120,[.raw 2 0x35ddd5f 10 0x1390204020306013002]⟩,⟨2,0x5c50676a11fc,0x110101000120,[.raw 2 0x35ddfdf 10 0x1390201300204020306]⟩,⟨2,0x6814eba24bb8,0x110201000110,[.raw 2 0x35fdfd7 12 0x139020138012d012b020708]⟩,⟨2,0x4f35f01a9f4,0x1001010111120,[.raw 2 0x1f7755f 10 0x12f0204020306013402]⟩,⟨2,0x2338a09fec84,0x1001210110100,[.raw 2 0x1f775df 21 0x53105300a2c052b021d0618020f0f0f0134020304]⟩,⟨2,0x2b98b605bf46,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x12984ba0af62,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0203040134020404]⟩,⟨2,0x3f3446137962,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩,⟨2,0x2443dca5dc2e,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0x1008f28db5c,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013302]⟩,⟨2,0x220d91d52076,0x110201000111,[.raw 2 0x35fdfd5 8 0x13302012d020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11874.length) := [(0x54a011995844,3,13),(0xeeadc9e0ff4,3,18),(0x1e1041c498290,3,33),(0xac32d45614a0a,3,54),(0x5687ae78c6412,6,45),(0x164c8a1f5f724,7,32),(0x3ebc6cbcaff4,7,40),(0xd81d2d51c84,7,50),(0x977b49cdfbc0,13,13),(0x812f72f75c4,13,25),(0x36f5c3793b9c0,13,35),(0x58d7c770070e,13,43),(0x7f79368e6f8c,13,45),(0xce17576cbaf0,13,50),(0x266a09ff28cf0,13,52),(0x19ee23f6a7b94,14,54),(0x29587ee59bc4,14,56),(0x2b37b60a9a7c,15,24),(0x7ecd3903a0c,15,32),(0x1a195cffb8148,15,35),(0x8c794a6d367a,15,49),(0x2355c0bc070,16,31),(0x3f148d618c04,22,31),(0x6ef452865200,24,24),(0x96e53b972acc,24,36),(0x1040ae86fd84,24,40),(0x9a7a43ebce88,24,49),(0xea17eb1569ac,24,54),(0x1701bdd189010,25,35),(0x5e477b379a58,25,43),(0x1a4d50df525f2,25,45),(0x4babaed082c0,25,49),(0xd08101dc8270,26,35),(0x521a79e5b138,30,32),(0xcc5866ed8d08,30,35),(0x114bef45b81f0,31,34),(0x585661d6118,31,45),(0x1d728a3ccce74,31,49),(0x2d1d58c5b64,31,50),(0x1368cabb2ba78,31,52),(0xd58c6040e4f4,31,57),(0x30a719cd49ac,32,32),(0xf9adaf5c4d8,32,40),(0x103804578e92e,32,48),(0x13d010e8911e,32,50),(0x10b0a6723e8a8,32,52),(0x17042cbb7a8c,33,35),(0x798960af41c4,33,45),(0x2d2126aa232c,33,48),(0x19ee23f6a7b94,33,54),(0x508ce30ecbb0,34,44),(0x30b65be6ff6bc,36,49),(0x4227316f5fa,40,43),(0x1279e08abdb9,40,49),(0x4f8ca538e3a62,44,45),(0x79bb93805b79,44,49),(0x4d4e3a0ff1538,44,52),(0x1defef8cdafd7,44,56),(0x11180b4128c6,44,57),(0xec86df4ae84c,45,53),(0x233335f31ee81,47,47),(0xb5dda112673d,47,55),(0x2e1d2223ac3fb,47,57),(0x2a1711cd9b32d,48,49),(0x4015c5a56e99f,48,53),(0x7990b1425282,49,55),(0x272247cae091,52,53),(0x11d3ade506ca7,55,56)]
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
theorem conclusion : AffineWireTree.Solves t11874 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11874

namespace W113Vega13.C00.N11875
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11875.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x19dea6cc194,0x1001010111002,[.raw 2 0x1f7757f 6 0x13902013302]⟩,⟨2,0xda00ef3430,0x1001010110120,[.raw 2 0x1f775df 10 0x12f0204040134020304]⟩,⟨2,0x386e797cbc,0x1001010211001,[.raw 2 0x1f77d7d 27 0x13902693401822f012a0a213e200a1e0a1d0a150a130a1001b415]⟩,⟨2,0x1cd58f6dc94,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0x26056b3cc44,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x11d10f7113c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1a9b462c34,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x84d2098a8c,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x1a7791140f8,0x110101000112,[.raw 2 0x35ddfd7 6 0x13302013902]⟩,⟨2,0x5394c1d5a8,0x110101200110,[.raw 2 0x35ddfd7 27 0x693401822f012a0a213e200a1e0a1d0a150a130a1001b415013902]⟩,⟨2,0x8676c778fc,0x110101010021,[.raw 2 0x35dddfd 10 0x134020404012f020304]⟩,⟨2,0xc2337adbbc,0x1001010200110,[.raw 2 0x1f77fd7 26 0x12f02413919385a34032814212e200a1c14190a160a1001a515]⟩,⟨2,0x134c001c604,0x1001010100120,[.raw 2 0x1f777df 10 0x12f0201340204020306]⟩,⟨2,0x991e34e528,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0x64f21981bc,0x110201000111,[.raw 2 0x35fdfd5 8 0x13302012d020704]⟩,⟨2,0x14434b6db4,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩,⟨2,0x212571c1770,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11875.length) := [(0x8b146460fc8,3,25),(0xc2e4002c220,3,33),(0xbd8f7107bd4,3,45),(0x3b96f260c088,3,54),(0x49bd6253048,7,10),(0x1e9f6e61c48,7,15),(0x432e1a9c528,7,22),(0x1159f272fa30,7,32),(0xc633cb13108,7,34),(0x22fbd69674,7,40),(0x1992503f955c,7,50),(0x25ace5d6ac8,13,13),(0x416a560930,13,25),(0x5cb9f41d80,13,29),(0x1681a5c799c,13,45),(0x7847efa294,13,50),(0xd3f50568b68,13,52),(0x33277878730,14,36),(0x5ee9bf5705a,14,47),(0xace6924648,14,49),(0x16849406548,14,52),(0x54f3dacf198,14,54),(0x5e02f9ad90,15,31),(0x50b8f0e3f90,15,35),(0x36e79276a6a,15,47),(0x49692b434d0,15,57),(0x101c504bd148,24,36),(0x3b03efc10,24,38),(0x97c50767340,24,45),(0x24ec7b208be,24,47),(0x11b6eada66c,24,48),(0x7a5e1a29c28,24,52),(0x3cf46f1600,25,25),(0x9bf39ec3d8,25,33),(0x828b19cd150,25,35),(0x284bf78dac0,25,43),(0x94997534898,25,45),(0x85085edd04,25,50),(0x6bd46c54f0e,26,47),(0x3a130d53ac,29,44),(0x19d89842048,30,32),(0x67a80b95540,31,36),(0x51d433feaac,31,45),(0x1d704bdbaaa,31,47),(0x82af64f8f5c,31,49),(0x6ac53eae8a8,31,52),(0x15e2b97ee48,32,32),(0xc549237850,32,35),(0x605322f5228,32,36),(0x201f1e9ecac,32,48),(0x38add230b34,32,52),(0x76d81cf9234,33,54),(0xad1a3d74ea0,35,49),(0x32a8227ba794,36,49),(0x24a0da4a52,40,49),(0xe60bbaa59e,43,57),(0x7715c542084,44,44),(0x1e141a2f5dea,44,45),(0x43ad7cef4b7,44,47),(0x8ee540a6a04,44,49),(0xc0166f46f6e,44,51),(0xfc7a26b6632,44,52),(0xab2cd0030b8,44,56),(0x4a918d5ffbe,47,47),(0x3ee4c5c533,47,54),(0x1bf4f5f8f2e,47,55),(0x2344daa3fb0,48,49),(0x39fd0705b02,49,52),(0x16cfee57ad8,49,55),(0x2a55b1a34cc,50,57),(0xba8930f40d2,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t11875 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11875

namespace W113Vega13.C00.N11876
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11876
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11876.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x11a3a91a4a4a748,0x1001010110120,[.raw 2 0x1f775df 10 0x12f0204040134020304]⟩,⟨2,0x56bb406b38f134,0x1001010111102,[.raw 2 0x1f7755f 6 0x13502013402]⟩,⟨2,0xd16504045d5a44,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x497df7fcef7c0c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0x430e6c9b1775a4,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0203040134020404]⟩,⟨2,0x20ed6a1c6871bb8,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0xf56f54546c8a9c,0x1001210110100,[.raw 2 0x1f775df 33 0x323802f731643003a92c082902283224281d0a1902a2181e0f05ee170134020304]⟩,⟨2,0x6c52674eaeaf2c,0x1002100110100,[.raw 2 0x1fdf5df 12 0x131012d012c060132020304]⟩,⟨2,0xf85c6a5d831ff2,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013602]⟩,⟨2,0x120c49a239bd8d8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0xd50bc6cab727d6,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x86011f93ad8aae,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩,⟨2,0x872bbe6602ca2,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,0x2606fd76ad337d0,0x110201000111,[.raw 2 0x35fdfd5 8 0x13302012d020704]⟩,⟨2,0x677a687ece38ce,0x110211000111,[.raw 2 0x35f5fd5 17 0x5341e311e2c0129161f0a073c0d012d02]⟩,⟨2,0x1d1a22bc111dba2,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11876.length) := [(0x232dd46181a66f0,3,13),(0xbd1f253cd4d8000,3,33),(0x1ed3e790eae678,4,40),(0x1664a49b3603814,13,13),(0x4a14cd38875f8c0,13,35),(0x504309d7749b76,13,50),(0x2f11eb05972d96,13,53),(0xacfb656f4f95e4,14,33),(0xc910b0d3436f58,14,35),(0x3276ee30ab85642,14,54),(0x85f0137c12c76c,15,24),(0x6eb5c747029678,15,32),(0x43d6ae719875148,15,35),(0x62c0a7f65c0758,15,50),(0x1b5592b77cac9fe,17,54),(0xf2bed3e06383cc,18,33),(0xb6f7f6b00bd6e8c,21,35),(0x28533e64ac2ceb4,21,56),(0x570281ba4f396b8,22,36),(0x5e27d95d0b2572,22,44),(0x100308a7dbaddc4,22,55),(0x18181b2e8192b08,22,56),(0x3130aa6cb546cc,23,45),(0xd5a31b69ad70f2,23,56),(0x2966898759e1408,24,24),(0x20883b9f69f24e4,24,35),(0xca446fb8ccdf2,24,40),(0xb44b3e3480cd1c,24,45),(0xb4e03696a35720,24,48),(0x25a98a2537a894,25,25),(0x15c5f5a6bfeca40,25,29),(0x7fbb876d00c41a0,25,45),(0x5a25d011fc1e542,25,52),(0x43ef6f426db5c8c,26,35),(0x1c2b9a3d88ecb9c,27,52),(0x2cdc22548bc26c2,28,56),(0x41f1c4939c0082,29,48),(0x21819d36e26d156,29,50),(0xcef4d0fd9c719c,31,31),(0x19c28145ef9c1b8,31,32),(0x10372b84951d0f74,31,34),(0x107a843441cae16,31,47),(0xa5359ef92cc258e,31,49),(0x13350222e077644,31,52),(0x614ae6b3f6fc0c0,32,36),(0x53c931f4b76f82,32,40),(0x103fccf7176b7c6,32,44),(0x18ec8f47f281974,32,48),(0x4253129fd07b26,32,54),(0x1fb6e92875bc59a,32,56),(0x104c391694b14690,33,35),(0xc3d448d33b8594a,33,52),(0x7a34949b3fd311c,33,54),(0x33d0527539d361c,33,56),(0xd3ab7236e930810,34,55),(0x1a0720b46aad38,35,42),(0x3d79a54ce98dad0,35,49),(0x1d144bdb6f37c7a2,36,49),(0x362c83eddfefcf,38,56),(0x15d34b5910faf,40,40),(0x32f1943702b247,40,50),(0x2be318151825419,43,56),(0xc975f42063e7038,44,45),(0x84dee818ff8d19e,44,47),(0x109df3506a3917c6,44,52),(0x3f4470afbc97cb0,45,53),(0x5c3ef7276e0b103,47,47),(0x208cde3d692f7f6,47,54),(0xa4eadd74157edd7,48,49),(0x15644647f7be75a4,48,53),(0x8438219f688323,49,52),(0x19eb143789f60ed,49,54),(0x6a04206d3eb8067,49,56),(0x26e1becb691109d,50,50),(0x48a2a424bb9e60a,52,53),(0x5d6a284ee8d33a2,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11876 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11876

namespace W113Vega13.C00.N11877
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11877.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4fafc18c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x366e9e02,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013602]⟩,⟨2,0x4ef9e990,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0x2f34ebaa,0x1001010110120,[.raw 2 0x1f775df 12 0x12f02040401370136013206]⟩,⟨2,0xbbe6aaa,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x1be9716a,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0203040134020404]⟩,⟨2,0x1461bae4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1355b588,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013302]⟩,⟨2,0x48fcbfe2,0x110201000111,[.raw 2 0x35fdfd5 8 0x13302012d020704]⟩,⟨2,0x2459f95a,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11877.length) := [(0x5de83abe2,2,47),(0x344a09672,2,54),(0x8bbc94,3,32),(0x125d57048,3,45),(0x5f6af8f7e,3,54),(0x460f7c60,4,7),(0x15a6ef04,4,25),(0x3a2e5056,4,50),(0x18da9057c,7,24),(0x28dcf5b04,7,32),(0x755f93588,7,34),(0x5e9f76cca,7,49),(0x6bafcd04,13,13),(0x3bb4926c,13,32),(0x4cb58500,13,35),(0x194ee724,13,43),(0xadb50ce,13,49),(0x13cc20d3e,13,50),(0x101bc0dc,13,53),(0x239d2b28,14,35),(0x203781b8,14,47),(0x8e222d4a,14,54),(0x10c7d0674,14,55),(0x9914e7c,15,24),(0x196ff24,15,32),(0x11ab0e1c,15,35),(0x1488226e,18,44),(0xd6d9446,19,44),(0x18d278e34,21,35),(0xcaa7c74,24,25),(0x7b998fd8,24,36),(0x113b707d2,24,45),(0x101bc0dc,24,47),(0x14da90d6e,24,55),(0x842ad34,25,29),(0x13f100168,25,45),(0x21f5b6b4,25,49),(0x6d57449c,25,55),(0x411b8f0,26,35),(0x101bc0dc,26,47),(0x3b605a00,26,48),(0xa65084c,28,44),(0xd9d8c442,29,44),(0x11e2a18d0,31,34),(0x31882328,31,49),(0x8d5870e,31,52),(0x4bc7b28,32,38),(0x101bc0dc,32,47),(0x4013802c,32,54),(0x168d9a9a4,32,55),(0xef08b23c,33,35),(0x101bc0dc,33,47),(0x9a413418,33,48),(0xa10e0550,33,52),(0x1a9ee2032,33,54),(0x19b778c3c,33,55),(0x1606ff5c,35,41),(0x2a36a4fa,35,49),(0x7456fa62,36,49),(0x4b4178f,39,44),(0x229d8c0e0,43,55),(0x51ff56d0,44,45),(0x6fd1d480,44,48),(0x28f77d2b,44,52),(0x28456226,47,49),(0xddc13594,47,54),(0x42b422a,48,49),(0x11e4f57d0,49,52),(0xbc73e2c4,49,55),(0x274c5fc94,50,55),(0xddc13594,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11877 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11877

namespace W113Vega13.C00.N11878
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11878
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11878.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1942279944a,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x16bac7d63e8,0x110101000120,[.raw 2 0x35ddfdf 12 0x13502020401300204020306]⟩,⟨2,0x5a50d951e0,0x110201000111,[.raw 2 0x35fdfd5 8 0x13302012d020704]⟩,⟨2,0x94c3f2e90a,0x1001010110021,[.raw 2 0x1f775fd 12 0x13002040401350203020206]⟩,⟨2,0x5fd42fe6a0,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x110e61ca02,0x1001210110100,[.raw 2 0x1f775df 31 0x193501af31193001af2c042901280a1d0a190182180a0f02c5150134020304]⟩,⟨2,0x77f12a5848,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0x723c730dba,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013302]⟩,⟨2,0xe46c8c1c3a,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0x3682d3d2a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xb19422bd94,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11878.length) := [(0x89b227c630,0,13),(0x16703bec9d4,0,33),(0x1663edce38b4,3,12),(0x7b185edd5bc,3,15),(0x155cea0d258,3,18),(0x88c8d7c14fc,3,33),(0xbe5bfb3ec4,7,40),(0x9dea5e3a1b0,7,49),(0x33ac208b420,11,14),(0x99a69a2258,11,33),(0x1c3954b21de,11,44),(0x1112d1486f8,12,14),(0x14101d04dd0,12,26),(0x2f50d85318,12,33),(0x122ab4a26d8,13,13),(0x614a76da800,13,35),(0x5c14aa283a,13,50),(0x445903e2982,13,52),(0x1307840530,14,15),(0x357abc160,14,33),(0x38256beaed4,14,45),(0x396eb015ec,14,52),(0x159aa5172d2,14,53),(0x97691aa38,15,24),(0x4033900f90,15,32),(0x4354da7d664,15,35),(0x23f1c3c5570,15,49),(0xc630514ee0,18,33),(0xaae750692c,18,44),(0x1153196b340,24,24),(0x1dfacb2a8,24,40),(0xe4349e4936,24,45),(0x143a91b0222,24,53),(0x1dc67db5624,25,35),(0x502ee1767d6,25,45),(0x114d13d8fba,25,53),(0x8647123dcb8,26,35),(0x2800aab9dc,27,35),(0xcd55a8b9e8,31,32),(0x5c37c90fb38,31,34),(0xd721dd2e00,31,35),(0x6224465be2e,31,49),(0x122ec992586,31,52),(0x3b7cbe839d4,31,53),(0x32d3afd761c,32,35),(0x35f370b1a8,32,40),(0x163fa602e80,32,44),(0x16f282cf32e,32,48),(0x2db38db6350,32,52),(0x659973ee922,32,53),(0x42e8e6f318,33,33),(0xe73d87d9b0,33,35),(0x11d2f4a557c,33,44),(0x1c4a055daa,33,52),(0x93d2ad82dc0,34,44),(0x3040fc62436,35,49),(0xb775daec0ba,35,50),(0x61bea36d844,36,49),(0x2669a68896,40,43),(0x22f0efef562,43,48),(0x1d66852dc9,43,49),(0x84eb324310,43,52),(0x10c46296f55,43,53),(0x2ae2ccee37,44,44),(0x6772a68cc1e,44,45),(0x590849be488,44,49),(0x5bda4b09d63,44,51),(0x18dd80a69a7,44,52),(0x108c8d0e063,47,49),(0x2ac4e19e239,48,49),(0x2bb2e5b30ab,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11878 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11878

namespace W113Vega13.C00.N11883
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11883
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11883.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x95f5425049933b20644,0x1001020111000,[.raw 2 0x1f7f57f 21 0x1360205310530052c0a240220041f021b020d0f11]⟩,⟨2,0x985565da8769ff5c7a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x82c0f6ef3436f4fb0f8e,0x1000200111100,[.raw 2 0x1fff55f 17 0x13202053605300525041f041d021b0f0d]⟩,⟨2,0x7710b3c1143664a6f0bc,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12d0205310530052c0a240220041f021b020d0f11]⟩,⟨2,0x1ee0eafd115942f8edd4,0x1000100211100,[.raw 2 0x1fdfd5f 19 0x132020536053005251e23041f041d021b0f0f]⟩,⟨2,0x9477952e1046b26ab16,0x1000100121100,[.raw 2 0x1fdf75f 17 0x13202053605330a23041f041d020d0a0d]⟩,⟨2,0x7199e5b6052cad07bee0,0x1001010121000,[.raw 2 0x1f7777f 22 0x136024131412c022914240a233021041d020d018211]⟩,⟨2,0x73059e53040e3d1cb286,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x11d4e76a42a8c2e4dfe74,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩,⟨2,0x1dd2c351e6620db090cc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xd919558100654ef34da,0x2110010001111,[.raw 2 0x35f7f55 10 0x13402012d012c012b06]⟩,⟨2,0x2d7868f0f9c931ee75de,0x1011010001211,[.raw 2 0x1d77f75 8 0x131020304012c02]⟩,⟨2,0x4193fe7f7c8c7e7c6f2,0x2001101110000,[.raw 2 0x3f5d5ff 10 0x12d012c012b06013402]⟩,⟨2,0x74c4f8c75ab49536864,0x2100100111100,[.raw 2 0x37df55f 10 0x134012d012c06012b02]⟩,⟨2,0x1d2f21d9c4c44e4e6ce4,0x111011200011,[.raw 2 0x3575ff5 19 0x536053005251e23041f041d021b0f0f013202]⟩,⟨2,0x74963454d89823d7d98,0x111211000011,[.raw 2 0x3575ff5 17 0x53605300525041f041d021b0f0d013202]⟩,⟨2,0x9e4e30ce6abe2a131b6,0x110211000111,[.raw 2 0x35f5fd5 21 0x5310530052c0a240220041f021b020d0f11012d02]⟩,⟨2,0x95d669671ee98c2adda8,0x1001010211000,[.raw 2 0x1f77d7f 17 0x1360205320a300420021f021d020e050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11883.length) := [(0x7188f129b34d6afbccd4,3,41),(0x1c22629961259db353b8,13,13),(0x61d570c2945c44319198,13,18),(0xc50eafbb0de17a303f92,13,43),(0x35140c8b45fc25902df4,13,45),(0x68d659ffa3ad0c26bfce,13,48),(0x76185f61caece140a8d8,13,52),(0xd947a8cf4e835cf2608,14,14),(0x3314c234998744ed9a88,14,17),(0x5b5a288999397557418,14,18),(0x1ee42a24546e4e2ef2f4,14,19),(0x827a114f479777b6cac,14,29),(0x2ae888b9300724ce907c,15,22),(0x3b24ebb044fc532b0fda,15,45),(0x16e71eae777d6c042dc,16,31),(0x35eeb284ae445cf80db8,16,33),(0x2c3ee4fac55c277c63c8,17,17),(0x51923f5432f4afea349c,17,50),(0x17b8563a6d8c5b8f5441c,18,50),(0x7b5abc1504d197b3b6bc,18,52),(0x425193313c045faedc68,19,33),(0x4a1faeb4a10df415ef80,20,44),(0x137cba966c3f3f6551d20,22,36),(0x136ca51c7292bf11c7558,23,48),(0xac48e77f1df50518d70,24,44),(0x1acb87d48e37b319a404,25,29),(0x1a1fbea7f3f7a444f10,25,39),(0x38e5b5368bf12192c662,25,43),(0xb2eb8afa072251fe1f70,25,45),(0x15c7a3dc48f44b17db662,26,45),(0x1f3c5ba045dce19bdb046,26,48),(0x12bd81c4564fd6a033378,26,52),(0x7b054c3d9f4ee46e8aac,27,27),(0x321d8ac18da562dfaf30,27,28),(0x62f4afe58aec7a4b512,27,44),(0x226911e88f89676a6c1a4,27,48),(0x34bb1e05945b91752c4c,28,36),(0xecdbad73fccdac8a0942,28,44),(0x8db289db5b97c6b2b07e,28,51),(0x5651af1afe0a9eed09e0,29,29),(0xf234ef7c99baaffa634,29,41),(0xbcf164e9ff2f91b8f04,29,42),(0x9257a1f0f1ce3fa3e22,29,51),(0xbef5c321d91e12fd4d84,30,31),(0x182ba400f58aed4b16c8,31,40),(0x15a8d0d037037da0a0ac,31,45),(0x25c1029baa78cd6c0670,32,38),(0xacc823c307a999e1c08,32,40),(0x3719c1c98496d2135ca,32,42),(0x558df853376b430ff52,33,39),(0xf085ed7319f54c96fb44,33,48),(0xa9c1c025a67ce015324,34,42),(0xa62ed1bd7aa75a894a0,35,39),(0x1b3a36233a9147cd4ba2,35,41),(0x15c41750e46aa59ba2d6,36,39),(0x1ce2054ef42897e01247,38,45),(0x1cb4bcfd31156d054ef9,38,48),(0x145c330f4466799a0011,39,44),(0xd184dbaafc162faac8e,39,50),(0x2cf2c4ea209b4cbac508,39,51),(0x106ad565f1cd40d657ee,39,52),(0xfa0d2cb70c334ebeda1,39,54),(0x12a6014928114b68d70b,40,49),(0x138e4817dbfbe0dc527b,40,54),(0x90db872e5d7b33d47a0,41,43),(0x151fcb8f4c8593562864,41,45),(0x13e3d403de972d445a4e,41,48),(0x2ed88da69e45405b6d96,41,54),(0x1c474410529ebf8ddec1,42,47),(0x1785007e7ecf2d9f0ff1,42,48),(0xa16d67d4fd580529d78,42,49),(0x163b568124d8e5c6e759,42,54),(0xa9d306f3c29f2922f463,52,52)]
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
theorem conclusion : AffineWireTree.Solves t11883 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11883

namespace W113Vega13.C00.N11884
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11884
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11884.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x65d24eb482c14518,0x1001010111002,[.raw 2 0x1f7757f 6 0x13502013602]⟩,⟨2,0xf6eb789d654c45d8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x2349cd9088886b4,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b020134012d012c06]⟩,⟨2,0xbb3bcd74de8adb4,0x1001010111200,[.raw 2 0x1f7757f 8 0x133020304013602]⟩,⟨2,0x5da71e346f90968,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x10e533cf371174f4,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12d0205310530052c0a240220041f021b020d0f11]⟩,⟨2,0x2c7ea85b4ef0bc78,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013602]⟩,⟨2,0x17087f5035ae61a8,0x1001010110200,[.raw 2 0x1f775ff 8 0x133020136020304]⟩,⟨2,0x793b31ce66c6ca30,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩,⟨2,0x15995bdd12b6d948,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x146fe8df5321e9b4,0x2001101110000,[.raw 2 0x3f5d5ff 10 0x12d012c012b06013402]⟩,⟨2,0x141e92e3d40f20e4,0x110201000111,[.raw 2 0x35fdfd5 8 0x13602012d020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11884.length) := [(0x1d68fc0b0ea38f888,3,13),(0x1623691d2fddbade8,3,16),(0xee0bb71d1079bfd8,3,18),(0x2a4e0756505b1a848,3,25),(0x46296065d89136f2,3,39),(0x4447407fb0e995a2,3,40),(0x1257135c1e19e7d50,3,52),(0xaa1c33c93f7080e8,7,22),(0x6fcd068b848ad9c,7,40),(0x103153d0ec194dd8,11,14),(0x71db553b92455dd8,13,13),(0x46e5103fb7cef58,13,29),(0x3e3905649f9c38578,13,35),(0xd43bd452732314,13,39),(0x131fba25a0b74870,13,43),(0x17ff03a46511f0c0,14,14),(0x1d93a4faafad81594,15,45),(0x2f41510b3fe34200,16,31),(0x36bed5a1c4ffdd0,16,32),(0x25dc152afff1cf48,16,35),(0x7f7a070f28f4c30,18,25),(0xb07103d2aaaa184,18,44),(0x160e207a55554308,18,47),(0x46939b211110d68,20,32),(0x160e207a55554308,20,36),(0x2dc03106ac17c060,24,31),(0x6756bd0998623ac8,24,32),(0x1684029e1abc31f30,24,45),(0xbff639444c6493f0,24,48),(0x29f93194b3bb8180,25,43),(0x1c631cf8304f69208,25,45),(0x5bea97c71284df70,26,45),(0x1ba17fcc7c188db92,26,48),(0x3d8e1333252e1d8c,26,52),(0x42d0f0b16785b2f0,27,44),(0x5fd3c5f9453894b4,27,48),(0x1ec88d7354cfeb08,28,36),(0x97150e67055db098,28,51),(0x202d8039e8ddf500,29,29),(0x11095c9b864b73f08,29,36),(0x1fa43fbf8a0b8bc,29,39),(0x25426d5cd7d3754,29,40),(0x1e26ca62cb61e9f4,29,44),(0x6d3755bddd983254,29,45),(0x209527db05a19df8,30,31),(0x65eeb7efd5aa2770,30,32),(0x8f42027d3e12838,30,36),(0xb07103d2aaaa184,30,43),(0x31c1317e101ed2a2,30,48),(0x29b8c9c977b6e7d8,31,31),(0x118398c5bdb2248c0,31,36),(0x145e7bd87a8e712,31,39),(0x6fa2502665771aa,31,40),(0x6bfecb515d923e68,31,43),(0x609b0687f887f118,31,48),(0x6548d90f260605c4,31,50),(0x8d1616cb3b8a181a,31,51),(0x926e8ac6060d078,32,40),(0xbc93b154c5845640,32,45),(0x15f9d1cdfb3891ea,32,48),(0x14fa25e0e7a0d50,33,39),(0x1036ee32b47480bc0,33,45),(0x38b7dd116e7d05da,33,48),(0x219d3143ed658d00,35,39),(0x27be993cea0da4e8,35,40),(0x16d1cea797d88f2f4,35,52),(0x446b113eafd11d8,38,48),(0x323037a148400d25,39,51),(0x36b4bccbe4b3a8,39,52),(0x193e20617a4b4ad,39,53),(0x1732a0464c6c4a9a,40,51),(0x3c87edf202d3b61,40,53),(0xd41c5894fd8ae2c,41,45),(0x13bd6879d4144515,41,48),(0x473d46a3b0f0acc,42,47),(0x16f8b2b94abb920f,42,51),(0x37235131d5552794,44,54),(0x9c1b966a96579e1,51,54),(0xb2198b8cb87db954,52,52),(0x1b91a898eaaa93ca,52,53)]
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
theorem conclusion : AffineWireTree.Solves t11884 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11884

namespace W113Vega13.C00.N11885
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11885
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11885.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3051f24125cce338,0x1001010111021,[.raw 2 0x1f7757d 10 0x1300204020306013502]⟩,⟨2,0x126f01d4374153e90c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x77212111a55cf4fe8,0x1001010110021,[.raw 2 0x1f775fd 10 0x1300204040135020304]⟩,⟨2,0x52b9a3310b5ab518,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x31faa3e4ab1f92ea8,0x110201000110,[.raw 2 0x35fdfd7 10 0x13502012d0207020006]⟩,⟨2,0x5e5f15035471ab324,0x110101001120,[.raw 2 0x35ddf5f 10 0x1350203040130020404]⟩,⟨2,0x8902ce97201f1654,0x1001010110200,[.raw 2 0x1f775ff 10 0x1330201350203020006]⟩,⟨2,0x8ddaa595edb5d284c,0x1001010111200,[.raw 2 0x1f7757f 10 0x1330203040135020004]⟩,⟨2,0x233953ae0436cf948,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x20f3b6eb68834e44c,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12d0200040135020704]⟩,⟨2,0x355ff3d5a5c8aefc,0x1001210111001,[.raw 2 0x1f7757d 10 0x12d0207020006013502]⟩,⟨2,0x252556569e968c5b0,0x1001200111000,[.raw 2 0x1f7f57f 33 0x12d0232353233029331323002932c082902286424322301f01f141d0a0d04d819]⟩,⟨2,0xe60fca9abd24cd2c,0x110101011120,[.raw 2 0x35ddd5f 10 0x1350204020306013002]⟩,⟨2,0x83610590e7888f94,0x2110010001111,[.raw 2 0x35f7f55 10 0x13402012d012c012b06]⟩,⟨2,0x1de06667fbe61616c,0x1001010100021,[.raw 2 0x1f777fd 10 0x1300201350204020306]⟩,⟨2,0x5b68fbe2a5cfec514,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩,⟨2,0x1268ba37f00c3055c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0xb1eb2735acc771d4,0x1001100211000,[.raw 2 0x1f5fd7f 34 0x12d0232353233029331323002932c08290228642409e22301f01f141d0a0d04d819]⟩,⟨2,0xa71866c18ff69358,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11885.length) := [(0x1d1b44f1b3bcf69e90,3,13),(0x510e1cdca4cedbf6c,3,38),(0xb367d9b7d0e3a7e2,3,39),(0x151d7e7789e67584e,3,40),(0x1837a68104e9becc,6,39),(0xf1672ef2c63e0e5e,6,40),(0x7a71c413f5f5739b0,11,14),(0xaff1362ca75f179c0,13,13),(0x3bff126cdd1d6bf8,13,28),(0x5688b141545241f780,13,35),(0x12e4b6ec566ea17d4,13,43),(0x223f0f56e7c29efb8,14,14),(0x47f93a55609087660,14,52),(0x1b2df2e852db43e20,15,24),(0x2290bdd2016c1cab0,15,28),(0x3846f4990693b1840,16,31),(0x326e77bb8bed97520,16,32),(0x1f6188d3db800fc38,16,50),(0x52282e18d7cbfbf18,17,45),(0xa573466216b56a30,18,18),(0xd3174527a14674628,18,52),(0x3f49532bcf9fbe48,20,32),(0x764aa296c4dfdc8f4,20,51),(0x7b4360a52695bbd70,21,48),(0x655f35b2f2ec28c80,22,31),(0xab43422c6e0690c14,22,52),(0x28b81c3e44dbf700,23,40),(0x65c76a7cec55485c0,23,45),(0x888a2256788cefcc8,23,48),(0x2c4ff14bdc02486b0,24,24),(0x12168cf9e0c69895a8,24,34),(0x49559ace037c24dec,24,50),(0x3ac687de8039ac3c0,25,29),(0xe3f51d2da8d79da,25,40),(0xbe0030373d8cd8dc,25,43),(0x98c7236a4e49d4c80,26,45),(0x1f1b9dc18b70d2d6c0,26,48),(0x9c8a70d34afb55d00,26,52),(0x95a588b2f5edd9378,27,48),(0x70413ff8710b7872,28,40),(0x1de7607f38e2ece03c,28,51),(0x3a10684580726676,29,40),(0x20ff3b4e8bb0d2268,30,32),(0x89b4317928327d2d8,31,31),(0x16c329f2753381580,31,32),(0x20e079fbfb4b60ff8,31,40),(0x1eccaa06594b22e4,31,42),(0x65c76a7cec55485c0,31,50),(0x378a5c3a7571e62118,31,53),(0x288a9e7b0d89f094,32,39),(0xe14d893940c50832,32,40),(0x66f781da43121efb8,32,48),(0xd0876612c0afac94,33,40),(0x333002675435388848,33,45),(0x3e5f1d2e5625602c0,33,52),(0x43448df11fcd99dc4,35,39),(0x518348ccbe7fff050,35,41),(0x39b753e973e005046,38,45),(0x103c99e9a721badf4,38,47),(0x24b15813638cea3db,38,48),(0x780d42c994e402bb,38,51),(0xbc3a7513053a8a2,39,43),(0x10efad9d0dd592ab7,39,51),(0x10a56984a238b6fcf,39,53),(0xf1c31c41bc0fe068,40,43),(0x2492f82b6d23600fc,40,51),(0x401cb81c175701e92,41,45),(0x8ebd124106bf2c0,41,48),(0x25438e0ba8f71df4,41,51),(0x3fb99e5eb8663902,42,44),(0x168bac2735073d02,42,48),(0x1a29b703074fdc2fe,42,51),(0x8994cc4ee4238bc40,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t11885 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11885

namespace W113Vega13.C00.N11886
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11886
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11886.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x7d420,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,13052,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x1d248,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x1ea62,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12d0205310530052c0a240220041f021b020d0f11]⟩,⟨2,0x3737d,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩,⟨2,2812,0x1012010001111,[.raw 2 0x1df7f55 10 0x1310203040134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11886.length) := [(1712,0,0),(2878,0,1),(2015,0,2),(2744,0,3),(3745,0,4),(2326,0,5),(3413,0,6),(2834,0,7),(2260,0,8),(2340,0,9),(1856,0,10),(3004,0,11),(3315,0,12),(1464,0,39),(0xc1b76,0,47),(0x39210,0,48),(1537,1,1),(2573,1,2),(2783,1,3),(3021,1,4),(2474,1,5),(3113,1,6),(2514,1,7),(2386,1,8),(2756,1,9),(1980,1,10),(3010,1,11),(3097,1,12),(1486,2,2),(2733,2,3),(2074,2,4),(3152,2,5),(2099,2,6),(2809,2,7),(3222,2,8),(2963,2,9),(3819,2,10),(2495,2,11),(2277,2,12),(1363,3,3),(2722,3,4),(2736,3,5),(2738,3,6),(2712,3,7),(2770,3,8),(2736,3,9),(2729,3,10),(2760,3,11),(2703,3,12),(0x1481b0,3,13),(0x340dc,3,16),(0xd82d8,3,18),(0x9f771,3,20),(0x10976b,3,29),(0x1e58e7,3,31),(0xd669a,3,33),(0x2e41dc,3,36),(0x1b761f,3,37),(714,3,39),(0x1745f3,3,43),(0xea7db,3,45),(1961,4,4),(2153,4,5),(3540,4,6),(2769,4,7),(2179,4,8),(2197,4,9),(1193,4,10),(3131,4,11),(3492,4,12),(0x2485d,4,45),(1537,5,5),(2184,5,6),(2779,5,7),(3177,5,8),(2866,5,9),(3463,5,10),(2491,5,11),(2287,5,12),(1813,6,6),(2653,6,7),(1911,6,8),(2647,6,9),(1950,6,10),(2990,6,11),(3313,6,12),(1434,7,7),(2838,7,8),(2580,7,9),(2760,7,10),(2628,7,11),(2692,7,12),(0x1e7c5,7,29),(0x121071,7,35),(0xa7eef,7,49),(1790,8,8),(2642,8,9),(3398,8,10),(2572,8,11),(2252,8,12),(0xa367d,8,52),(1597,9,9),(3398,9,10),(2586,9,11),(2417,9,12),(2109,10,10),(2172,10,11),(1797,10,12),(1495,11,11),(3009,11,12),(0x996816,11,35),(39062,11,49),(0x3caa3,11,50),(1632,12,12),(0x20279,13,29),(0x26217,13,48),(4306,18,48),(7115,18,52),(0x59044,26,45),(0xd9fba,26,48),(0x5b1fa,29,36),(2584,29,40),(87798,29,43),(0x3fa73,29,48),(0x274e9,29,52),(33713,30,49),(0x4c39c,31,31),(35122,31,32),(0x182f7b,31,34),(0x1bcd5,31,47),(0x519b3,31,49),(0x1496b9,31,50),(0x9d3ab,31,51),(0xff7de,31,52),(0x1ca03,32,34),(0xa7f11,32,51),(51404,32,52),(8152,33,39),(13920,33,40),(0x6a117,33,48),(16347,33,52),(0x14464b,34,36),(3393,34,38),(23806,34,40),(0x759ff,34,45),(0x1c55ad,34,50),(0x22f642,34,52),(12967,35,38),(76869,35,39),(53317,35,40),(0x389840,35,43),(0x20e9c,35,45),(0x36939,35,49),(0xb64d1,36,52),(2037,39,50),(31377,39,51),(8467,39,52),(21541,40,51),(0xce77f,43,51),(0x6eaf0,44,49),(0x5e6ea,44,52),(0x253358,45,50),(0x252219,45,51),(0x121100,45,52),(0x23cb7,47,49),(0xc19e2,48,49),(0x61462,48,50),(0xeb9b6,48,51),(0x322b9,50,52),(0x707d0,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(10666,![1,-2,3,0,-4,0,2,-4,-1,3,-4,3,2]),(97,![26,11,-22,0,36,-17,21,1,-15,-17,-40,12,23]),(1208,![8,3,-33,0,40,0,-10,29,6,-20,1,11,-4]),(1335,![13,-6,-16,0,7,-10,37,6,-40,17,13,-9,9]),(830,![6,-11,40,0,-24,3,-1,-7,5,5,-31,-4,-5]),(329,![9,-40,6,0,3,15,-23,28,29,-25,22,-18,-9])]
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
theorem conclusion : AffineWireTree.Solves t11886 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11886

namespace W113Vega13.C00.N11888
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11888
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11888.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3bd1ac441b86818,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0xcf44679c326da5a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x70371012d7d0dbe,0x1001010100120,[.raw 2 0x1f777df 8 0x12f020133020404]⟩,⟨2,0x4686af70cc314,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x3274a6638188802,0x1001210111000,[.raw 2 0x1f7757f 12 0x12d02070401330131012c06]⟩,⟨2,0x118862449ffb7d6,0x110101011021,[.raw 2 0x35ddd7d 8 0x133020404012f02]⟩,⟨2,0x3fd04d33ff174ba,0x110201000111,[.raw 2 0x35fdfd5 12 0x1330131012c06012d020704]⟩,⟨2,0x562a08b7a1e1f4,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0x1acd997af5fa54,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11888.length) := [(0xdc6ea42d5c9d728,3,43),(0x125a8951e16bc1cc,7,28),(0x914c5a2dfde6484,7,29),(0x44bc5a14882bbb8,7,32),(0x74c4793f61066,7,40),(0x160a16d33fcf64,11,13),(0x2952eacc17a4db8,11,14),(0x2ce5959cdf3ad346,11,50),(0x74d2640ec65f7b8,13,13),(0x1bd31bfed69ff864,13,45),(0x185b2cdc008c303a,13,52),(0x2a4546402286f700,14,35),(0x14ea5a682df0e3a,14,47),(0x843c88f37edc58,15,24),(0x2c142da67f9ec8,15,34),(0xb87fe811b587554,16,52),(0x1f7597bd81ec5c,17,45),(0x1bf08c8f74fcc3c,17,47),(0x5c81f9162ef1bb4,17,51),(0xaf76f4b2d7a0ca8,18,35),(0x5a74c0a28e513e,22,48),(0x182fb390c4d9fd8,24,24),(0x7226658273da9bc,24,30),(0x1d852b18482283a4,24,36),(0x64d78d19479332,24,40),(0x15f40c0312442e30,24,45),(0x5e90ae04445c270,24,48),(0x160a16d33fcf64,25,35),(0xa3e6bd96886bfc8,25,45),(0x14196b4cf9de844,25,52),(0xa4a9885c4db3ecc,26,35),(0x6892e96b7320f1c,26,48),(0x7ed1920324ef1be,26,51),(0x7d9f015b9d3de0,27,32),(0x88a18032f8ce8a8,27,36),(0xce1beef5da95c0,27,47),(0x158d3eb83e8be70,27,48),(0x10d6615e919a960,28,36),(0x1e40741dbffd10c,29,32),(0xf4bd117b7af193c,29,36),(0xda1e109604bf0,29,40),(0x3b5c27308955e06,29,44),(0x7fc1e740b61d1ee,29,45),(0x6a5321da215a188,29,51),(0x24c2e007d2ac1c0,30,32),(0x62d15caaf889f1a,30,49),(0xc5a71a196215a0,31,32),(0x6c60c18cb683b18,31,35),(0x2b682ae21cce8a8,31,47),(0x3e1d55e79e05e60,31,49),(0xed1cdb4727a02d6,31,50),(0xfbe9f0917ae354,32,32),(0x23d0651747b1028,32,34),(0x93697790e3fcdbc,32,36),(0xd49b58a214c1c,32,40),(0xec7a214e57a6f62,32,48),(0x13d5be972b7dbeea,33,51),(0xdc64e4407e19e8,34,44),(0x3092078d8bc75712,34,50),(0x218cbd147435ecc,35,39),(0x1475ddb3636495e,35,40),(0x381da5759485f36,35,41),(0x12ed3bca47fcc4a,35,42),(0x148cc280c7865e88,36,49),(0xa766a05cd12,38,38),(0x210f223cdfb716,38,43),(0x186665c51fe880f,38,45),(0x99fce35c46553f,39,52),(0xfff850ccfdedb5,40,52),(0x1c035467bda1d4,42,47),(0x49042890d222af0,43,52),(0x30a755b3effb709,44,44),(0xf482df143f59795,44,47),(0x2d35c222ee0308f,44,49),(0x18d2d5497c42828c,44,51),(0x1fab6d4874d3550,45,45),(0xb1da0b0d52a261a,46,47),(0x15c70124f992a5bc,48,49),(0x3bd2c18c462c5bd,49,51),(0x1f1c22fd046b1615,50,50),(0x3a7027638b3eccc,52,52)]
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
theorem conclusion : AffineWireTree.Solves t11888 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11888

namespace W113Vega13.C00.N11891
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11891
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11891.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3a466e03453f98,0x1001010110120,[.raw 2 0x1f775df 8 0x12f020404013302]⟩,⟨2,0x1380c114c688de4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x75c2cb2e9e37c0,0x1001010101120,[.raw 2 0x1f7775f 21 0x12f0203040a360531052c0a23041f041d020d0a0f]⟩,⟨2,0x4c5fb9d6544d4,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12d0205310530052c0a240220041f021b020d0f11]⟩,⟨2,0x989dc265574b4,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩,⟨2,0x59bcb21ba82c24,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x79c483625b05e4,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩,⟨2,0x48646c45331978,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13402012a01290128012701261421461f141a01af11]⟩,⟨2,0x2c11d8073c2338,0x1001210110000,[.raw 2 0x1f775ff 10 0x1340207040133020204]⟩,⟨2,0x4471703dedd9ac,0x110101011021,[.raw 2 0x35ddd7d 19 0x53605330220021f021d021a020d0a0f012f02]⟩,⟨2,0x586fa5e11c6930,0x110201000111,[.raw 2 0x35fdfd5 12 0x1330131012c06012d020704]⟩,⟨2,0x5fac9e39e7ae8,0x110201001011,[.raw 2 0x35fdf75 17 0x1330205341e311e2c012916180a073c0d]⟩,⟨2,0xf5077fa1bd790,0x110101001021,[.raw 2 0x35ddf7d 8 0x13302012f020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11891.length) := [(0x154b8e57c728f60,3,13),(0x10eed6819e4600,3,26),(0x53e05cc76e7d34,3,38),(0x1bf81771f50a90,7,22),(0x5c3dca5364ee4,7,38),(0x3745c7acb1c1be0,11,33),(0x9c277c6a53a368,13,13),(0x54abe1ad618a48,13,28),(0x2b6a2af77a608,13,39),(0x96956a7ca7726,13,40),(0xfc68c31d4a9c,13,48),(0x1ca43315c428f0,13,53),(0x516a96dbae0870,14,14),(0x16c524828b4f20,14,31),(0x5dd57263f855008,14,35),(0x1a00b5dad6f4ae8,14,47),(0x4da8a4a3771ecc,14,48),(0x1a75b6862e7b368,14,54),(0x29a18751785e8,15,31),(0x12820ff4422c738,16,35),(0x4109a369274320,20,24),(0xfc8472e7793c0,20,44),(0x5f2f839e431510,21,35),(0x1f1dbee2218ad0,22,31),(0x198bb6c40daaf0,24,24),(0x975db05590f60,24,29),(0x9c1084bcc8ada0,24,30),(0x231abcb3006b4,24,39),(0x184de3022e6b94,24,40),(0x24082a37360b4,24,41),(0x1b167c306508c58,24,52),(0x17f64d760e3e3c0,24,54),(0x29a18751785e8,25,27),(0x5f74b4e68ac9f0,25,29),(0xc8f17ba5dfb228,25,35),(0x51ffeed8c833b8,26,31),(0x206cc8bc03f02c0,26,35),(0x49d42c77ca0a8c,26,47),(0x23819630f51d694,26,48),(0x134c235f4783db4,26,54),(0x29a18751785e8,27,31),(0x7a619a5b7696d0,27,44),(0x2177920a1136c4,28,44),(0xcb8a7925331518,29,43),(0x633e72deeef9b0,30,32),(0x2a6beba68ff070,30,44),(0x916a9ad71c9530,31,31),(0xaeeda7f03d4188,31,32),(0x17a6a8504c0c9b0,31,49),(0x6f8a34ef1188c,32,40),(0xdf27387f57bd18,32,48),(0x12196859a1a6818,32,52),(0x3f9d348f627618,32,54),(0x167be33d3853d50,33,54),(0x18a9c64e75b1c0,35,38),(0x49e0007441d108,35,39),(0x6edeeb3a3fe602,35,40),(0x21af73a5b7de2,39,44),(0xe33848aa0519,40,44),(0x113ebd9fa39d3,40,49),(0x38110cd15cbe4,41,49),(0x3e9c924def35c,42,44),(0xb6aa9a013bc84,42,49),(0x18e900a75f6e0ec,44,52),(0x2774b1f42af160,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11891 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11891

namespace W113Vega13.C00.N11892
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11892
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11892.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x10b2dcf822,0x1000210111100,[.raw 2 0x1ff755f 12 0x13202070401360134013306]⟩,⟨2,0x20f72ac873a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x8d27a01bdc,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x221adf89c8,0x111201000011,[.raw 2 0x357dff5 12 0x13601340133060132020704]⟩,⟨2,0x7f9ab690c0,0x1001210111000,[.raw 2 0x1f7757f 12 0x12d02070401330131012c06]⟩,⟨2,0x15f1224d664,0x1001010100120,[.raw 2 0x1f777df 8 0x12f020133020404]⟩,⟨2,0xe095e6914,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩,⟨2,0x2b6532fb64,0x1001210110000,[.raw 2 0x1f775ff 10 0x1340207040133020204]⟩,⟨2,0x1c858f03ba,0x110101011021,[.raw 2 0x35ddd7d 8 0x133020404012f02]⟩,⟨2,0x87b665d34,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xaf427fa5a4,0x110201000111,[.raw 2 0x35fdfd5 12 0x1330131012c06012d020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11892.length) := [(0x8f50c60692c,3,13),(0xc72f0c8fae,3,38),(0x2562194ef66,3,43),(0x188f8f59e20,7,22),(0x3e1bc9fb57c,7,24),(0xc2b3cb6198,7,31),(0x4d5288496b0,7,32),(0x28feeb55d6,7,38),(0x2eb7c0bc44,7,40),(0x3a30895a5c0,7,49),(0x50d50295826,11,50),(0x144965dab0c,13,13),(0x296e27d40,13,40),(0xa7caa64e4f8,14,35),(0xdc73351132,14,47),(0x10a11ce1898,15,50),(0x87a9f50650,16,35),(0x2cbdae56fc,18,35),(0x460ab2b2f0,24,24),(0xb08f090894,24,30),(0xa90e1ace14,24,36),(0x84ff3f4ce,24,40),(0x1c8d030bcbe,24,45),(0x1e081e34280,24,48),(0x1bee7401896,24,51),(0x2cd89d5bf48,24,52),(0x87a9f50650,25,35),(0x26610622ce4,25,45),(0x1063c1c0f50,25,52),(0x4571ed720fc,26,35),(0x4dd769fe90,26,47),(0x773ffd4920,26,48),(0x1fb5a58a2b2,26,51),(0x7117ff8560,29,44),(0x3396d33494,30,32),(0x2d5cd939edc,30,35),(0x335efc0b70,30,49),(0xf43ab7c292,30,54),(0x344a2fcb5c,31,31),(0x43cde4d4c4,31,32),(0xe996c3ad54,31,47),(0x402c92e6100,31,50),(0x20b960032,32,40),(0x84c56a5172,32,44),(0xcbfb869b8e,32,48),(0x12d6ef46c0c,32,51),(0x3c0fdec45b6,32,52),(0x4284df4a73a,33,51),(0x302b123922,33,52),(0x6ddd54759e6,34,50),(0x21fa49fca0,35,39),(0x641356d95e,35,40),(0x2a7590c2c6,35,41),(0x5bfc69e4fa,35,42),(0x3abe52ad75a,36,49),(0xa8ef286336a,36,54),(0x2f3945aed,39,49),(0xa04d6c60e,39,54),(0x18549b916dd,44,47),(0x40db4b66f0,44,49),(0x1ba390fa290,44,51),(0x8ee317a35,44,52),(0xbb12c61920,47,49),(0x35d0bc4bdcb,47,50),(0x4187f15f4d7,48,54),(0x52958743426,50,50),(0x3b0eadd2e0,51,53),(0x1899943f0c5,51,54),(0x40db4b66f0,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11892 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11892

namespace W113Vega13.C00.N11893
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11893
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11893.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4f1641e64022,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x13d44241f082,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x13d61f527730,0x1001010100120,[.raw 2 0x1f777df 8 0x12f020133020404]⟩,⟨2,0x10a3546c9aba,0x1001210110000,[.raw 2 0x1f775ff 10 0x1340207040133020204]⟩,⟨2,0x956ca93a7e4,0x1001210111000,[.raw 2 0x1f7757f 12 0x12d02070401330131012c06]⟩,⟨2,0xd95c66456e2,0x110101001021,[.raw 2 0x35ddf7d 8 0x13302012f020404]⟩,⟨2,0x5e81de37b3e,0x110101011021,[.raw 2 0x35ddd7d 8 0x133020404012f02]⟩,⟨2,0x744a2750dd2,0x110201000111,[.raw 2 0x35fdfd5 12 0x1330131012c06012d020704]⟩,⟨2,0x565dfa1e62,0x110201001111,[.raw 2 0x35fdf55 10 0x1330202040134020704]⟩,⟨2,0xc3941d2c44e,0x110211000111,[.raw 2 0x35f5fd5 25 0x5351e310530232c01290a241a1f021d020e020d4615012d02]⟩,⟨2,0x8369386e9d8,0x1001010201011,[.raw 2 0x1f77f75 26 0x1300203040a350a340a3341314b2c02290a233020060d018213]⟩,⟨2,0x24a9e486c22,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13102012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11893.length) := [(0xef4514a2acf8,3,13),(0xaaed26f6540,3,14),(0x14d774fed3e,3,38),(0x25790c6899c,3,40),(0x97767fe7b8,3,42),(0x4813534a6d44,7,24),(0x1a54892eddb0,7,26),(0x12a2a542cc,7,28),(0x4813534a6d44,7,32),(0x9fd443cc9fc2,7,49),(0xc64a96936514,11,33),(0x27b089ded524,13,13),(0x1526e1b157e8,13,35),(0x21ba8fd49cc,13,40),(0x2a67d3f79260,13,45),(0x3959275b724,14,31),(0x13918458c151c,14,35),(0x4bf10eac446e,14,47),(0xff4463406a8,15,53),(0x12a2a542cc,16,35),(0xa2ae6d488bc,24,30),(0x25454a8598,24,36),(0xf16d344e4a,24,40),(0xaa430a9cbfc4,24,45),(0x15077e95daea,24,48),(0x4197bf654634,24,51),(0x2b1a91c41400,24,52),(0x3082f5bd2754,24,53),(0x27a88483e104,25,29),(0x12a2a542cc,25,35),(0xff4463406a8,25,53),(0xf1e21f458924,26,35),(0xc64a96936514,26,36),(0x2c90e2432b9c,26,47),(0x3a8d4de8b56,26,48),(0x20189c1f8c3e,26,51),(0x5b5e30bbda2,26,53),(0x9bc7aa4e468,27,44),(0xffd9786a80e,27,53),(0x11cfd3936a7c,30,32),(0x95152a166,30,53),(0x250e85cdc432,31,49),(0x12a2a542cc,31,50),(0x2479bb38528a,31,53),(0x12a2a542cc,32,36),(0xa233a24e46c,32,48),(0x75a0874e7a30,32,51),(0x521f7e23d0bc,32,52),(0x1d796f7b09c,33,47),(0x8ab062a18d9c,33,51),(0x37841fb52824,33,52),(0x25f3dd72a37a,33,53),(0xe385da8fb3e,35,39),(0x127ff574416c,35,40),(0xeb3bd2fd8d4,35,41),(0x1263dac7968,39,44),(0x39206975432,41,53),(0x2975d33ed95,42,44),(0x771fb9e5cbd,44,44),(0x2a8c2935dec5,44,45),(0x34e4a1d6ef2e,44,50),(0x89a85b07d9,44,51),(0x281d52e96e74,44,52),(0x1d2aaeda138f,44,53),(0x83737507645,49,51),(0x15b8b33bb6d2,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11893 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11893

namespace W113Vega13.C00.N11897
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11897
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11897.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x11569e145115366d4b1f8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x34fa7e5905b2f0cbe06c,0x1000200111100,[.raw 2 0x1fff55f 17 0x13402053205300525041f041d021b0f0d]⟩,⟨2,0x22cfab7119b691f0c5ce,0x1000100211100,[.raw 2 0x1fdfd5f 19 0x134020532053005251e23041f041d021b0f0f]⟩,⟨2,0x98bc32d25850b4c44f98,0x1001010200110,[.raw 2 0x1f77fd7 10 0x12f020131020a020006]⟩,⟨2,0x1e6e45598162c48661ee,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013402]⟩,⟨2,0xc7a92e2456e98ea3b2f8,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩,⟨2,0x2c49e3bd57af90fde84c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x8a2653857f6837e2a6a,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x15ba5e7cf3fa8d57fcc0,0x110101211001,[.raw 2 0x35ddd7d 10 0x131020a020006012f02]⟩,⟨2,0xaca636072377385f7478,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,0x147ca5f6b598ee629ca0,0x111011200011,[.raw 2 0x3575ff5 19 0x532053005251e23041f041d021b0f0f013402]⟩,⟨2,0xbe657af218e79e502f82,0x1001010211000,[.raw 2 0x1f77d7f 17 0x1320205340a300420021f021d020e050d]⟩,⟨2,0x29963ae26e114cf6435e,0x110101200111,[.raw 2 0x35ddfd5 17 0x5340a300420021f021d020e050d013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11897.length) := [(0x564448ddc7d62c2233f6,0,40),(0x4c716e0cec95993c5e4d0,3,13),(0x21e5f0aaf8012508630,13,13),(0x1399eec5bcdb6b0e08f5c,13,14),(0x8cdebc2197a31e34a218,13,33),(0x921852442ff635a100d0,13,43),(0x83001bd046d9ff6f3b16,13,45),(0x1da5cb5d5ccaf0217a38a,13,48),(0x7c7f562afd08c223a470,14,14),(0xae85c682bfb14625460,14,16),(0x249f6817bb391fe22460,14,22),(0x8048f814b93ed676864a,14,48),(0x1a4af8b25c2cb69572e,15,39),(0x55d85776ee21b4254764,15,43),(0x32c82d0f42ad2a14695e,15,45),(0x5274142ef00e518f1a2a,15,48),(0xb2ce292767c6e993ae88,16,33),(0x1fe88c59b28c3d14a3858,16,50),(0x5d2aae7177e53a3cb7b8,18,31),(0x1fb459a11b8841ffbab4,18,49),(0x50ed37c1b281e1792d02,18,50),(0x76d36b3fc20282ab2de0,18,51),(0x2bd3e02546478e8f6d64,20,27),(0xf6e6ec81f5939f1e4b8,20,29),(0x35028c00996d8deac524,20,31),(0xd0804a10d8fe7aa8950,22,31),(0x37b7c8bcd8062546b22a0,22,36),(0x1fb459a11b8841ffbab4,22,44),(0x29d5b5d93e55a5ece164,23,29),(0x3dd57061da222eb103a4,24,29),(0x2aac6bb7a6f2bfdde96c0,24,36),(0x14aad2911c730b3e0915e,24,45),(0x641d0dad2398db42faa8,25,29),(0x55d85776ee21b4254764,25,43),(0x9b2b9f8710e79c7a314a,25,45),(0xe6ff8c7f3c8104565f4,25,52),(0x6d54a3aad9b3e2a405d0,26,31),(0x58261df2f38384b62d78,26,36),(0xc5833166a61ba57d63e,26,43),(0x1e839ce062938d028b462,26,45),(0x327baa54739bb956a55c0,26,48),(0x1289dfbe31ddcc986db6,26,49),(0xb3a4df44350d90ea2190,27,31),(0x9579a8621223a4913c84,27,32),(0xbe5d45126a4a9af2ff0,27,42),(0x83a3581851a2c6f3b4fa,27,45),(0x122a4fd8403267a98a3d0,27,48),(0x69f4fcb20b65e197c0d8,29,29),(0x1115007066ec3cc09f38,29,30),(0x704e7196124c23cd5f4,29,41),(0xf6979c62d5d54e2c480e,29,50),(0x189ac435ee173fd426a4,31,31),(0x170b33cde145ab29e22,31,39),(0x275e06bcb02532ed0aa,31,42),(0xdbdef3f17f12b2dca4a,32,38),(0x2218f04d628950545e34,32,40),(0x8fee35972333f1122da,33,39),(0x9c66d61a29b28607e88c,33,49),(0x192a7d12a31b1af62a6aa,33,51),(0x2d088da3c9a7432d5148,34,39),(0x1d7c191b92db2219c8ce,34,40),(0x101ba9e3800ad423133e,35,40),(0xf3b5fcd3ef50e8e5490,36,38),(0x60f4df328d472f0f116,36,42),(0x7bb42d82275e8542a69,38,43),(0xb290469dc91a7f119bf,38,48),(0x176767cc32f6976bb737,39,44),(0x26007d76b405363a7794,39,47),(0x2388a2019b41267122a6,39,50),(0x1066a0a53ef3e85f0839,39,52),(0x3e6d1200917e453925,40,40),(0x5fd06fd755a46497f6,40,44),(0x7fa03ac457978f607ff,40,49),(0x26c8c3e81b13897e83b9,40,50),(0x29ce0311d253f1eeb,41,45),(0x2186195ae9e172f94e2c,42,52),(0x129108c1f650646abf2b0,43,44),(0x2083a9682166e5c2e05e8,44,45)]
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
theorem conclusion : AffineWireTree.Solves t11897 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11897

namespace W113Vega13.C00.N11898
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11898
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11898.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1ab71349aad86eeca20,0x1001020111000,[.raw 2 0x1f7f57f 10 0x1320201340224020206]⟩,⟨2,0x2a83267024dcd81a5e,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x50c43bb9d2ce28a7ca,0x1001010200110,[.raw 2 0x1f77fd7 10 0x12f020131020a020006]⟩,⟨2,0x67eaac85431cd8c618,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020134020204]⟩,⟨2,0x73cf1e9c8f97202126,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12d0201340224020206]⟩,⟨2,0xa1d437422cefa6e5d0,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013302]⟩,⟨2,0x3560a6775e36612608,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x99a2743c17f58861b2,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,0xdc220c76d431f21ef8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xd6683422fe9f1eda6e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1320224020206013402]⟩,⟨2,0x865b33907ed27af0c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013402]⟩,⟨2,0x1fb661de8634d68dea8,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩,⟨2,0xb83ed218a94ce26ee,0x111021000011,[.raw 2 0x357dff5 10 0x1340201320224020206]⟩,⟨2,0x9aaa9c0c1508ecefe,0x100101211000,[.raw 2 0x37ddd7f 8 0x13102012e020a04]⟩,⟨2,0x80b3cfdfbde5a114b8,0x110121000111,[.raw 2 0x35ddfd5 10 0x1340224020206013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11898.length) := [(0x3b95a4d786e8cbb1de,0,40),(0x313ed5b491009be534,2,39),(0x70f1abd650b82b8c50,3,13),(0x677105c4a74c76d144,13,14),(0xfc80cf9e14dd373628,13,33),(0x22cef8dcb997aa6bc84,13,43),(0x19455abd4cd3641d9ca,13,45),(0xc18f2c62b7ecc51910,13,48),(0x46977e5794faa191020,13,50),(0xd8b862370ff2c8920e,13,51),(0x11d03b1b30d2fc61c00,14,14),(0xfb98eaa1adf9f55d98,14,47),(0x9e49d9ba0826f0e222,14,51),(0x4d2f49e9b3466da4a8,15,22),(0x55c6ea297970cebffc,15,31),(0x1452e4db2ca1c4a5d8e,15,45),(0x199042768b97f48790e,15,50),(0x748cc691c1ff507330,16,26),(0x7ba0c17f55bf47aa3c,16,33),(0x1075090bdcf67d4a8e,16,50),(0x33cd52da0c38ad7e0c,16,51),(0x143145320291b16cc8,17,29),(0x62bf989004398531fc,18,33),(0xf4c38ba24c68bf99b0,18,51),(0x63a7dc7c9bfade2d44,20,36),(0x418e3819094de82b06,20,44),(0x69e8f26b7b7ad0cd9c,20,47),(0x5eacc857dd2710d2fd8,22,36),(0x4f12afeb704f5fe5a8,22,44),(0x217336bef1c07b9580a,22,50),(0x1797b7d40298e07ecf0,24,32),(0x13a0e13e1a0e8b14dfc,24,34),(0x4088ff7dc3996175742,24,45),(0x33b08585d0fe821a18,25,33),(0x29822a97e1bf1904ce0,25,45),(0x50e7e3f252ba27600c,26,33),(0x414ccc7c7ed86c6f46,26,43),(0x1e7537fe695d4f64250,26,45),(0x5ebb11c4c4983635768,26,48),(0x128f424349effcab088,26,50),(0xff6d88161fffecf4fc,27,27),(0xbcd951f06a4ebc7154,27,44),(0x305d5e4c4c0345b5370,27,48),(0x90a0e804799d4810ae,28,44),(0x1b999359124f5d8380a,29,43),(0x9a6ef34f6be7d29da4,31,31),(0x816027ed5ec270a810,31,34),(0x1fa70202ca88c381290,31,36),(0x101fabbadd92979c494,32,32),(0x1ab58b0f045d0cde56,32,38),(0x47f91b0305c80160a,32,40),(0xb5ed51da8160ed4854,32,43),(0x7f9ab667f73da7f234,32,50),(0x8f93687b56ba3be8b4,33,33),(0x2847ee7fb4cdb6fc,33,39),(0x398dd2ca33a1397004,33,43),(0x15948c371c8a48aa1ac,33,45),(0x24d8b683f8182617980,33,48),(0x33830bb73a64baf4bbe,33,50),(0x51dcf229b5b260c2354,33,51),(0x5199b1287b1af531ce,34,38),(0xa58bf35bf6856127c,35,38),(0x1d2331a4707fd41ccc,35,40),(0x42e2f712627a27fdec,36,39),(0x4cda26b872133e35a6,36,40),(0x5e7b05f07c33f68a4,38,44),(0x127f903be46104deba,39,44),(0x134bd27a6cd19b692a,39,51),(0x59f9b157532ae814b,40,50),(0x29d9a1bb9420a4203f,41,43),(0x382904e5d8c7868f49,41,45),(0x15cd5c146c4facc59c,41,50),(0x3d7e3a7621445dfe4,42,44),(0x46e96438b7a9ec691fc,44,45),(0x191e61158ae3adb8e79,51,51)]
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
theorem conclusion : AffineWireTree.Solves t11898 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11898

namespace W113Vega13.C00.N11899
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11899.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x13afdb4b28e8c49e8dc,0x1001020111000,[.raw 2 0x1f7f57f 21 0x132020533052e052c0a24041f021d020f020e0f11]⟩,⟨2,0x322a223d0db178426c,0x11021000011,[.raw 2 0x3d7dff5 12 0x1330201320224020b020208]⟩,⟨2,0x407281fb7fde6a6b02,0x1002100111000,[.raw 2 0x1fdf57f 10 0x12d020133020b020206]⟩,⟨2,0x772f16f273135acb5a,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12d020533052e052c0a24041f021d020f020e0f11]⟩,⟨2,0x5b50f50459f4e40f40,0x1001010200110,[.raw 2 0x1f77fd7 10 0x12f020131020a020006]⟩,⟨2,0xc1b6a28d06523d4020,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩,⟨2,0x35215333893f53618c,0x111021000011,[.raw 2 0x357dff5 12 0x133020b0401320224020206]⟩,⟨2,0x107c21e90fe1e902a8,0x1001010200111,[.raw 2 0x1f77fd5 8 0x12e020131020a04]⟩,⟨2,0x6ba5ec64c9d08870e4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020131020204]⟩,⟨2,0xc8656cf479aab82a4,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013102]⟩,⟨2,0x7c800acc1d75556c30,0x1000120111100,[.raw 2 0x1fdf55f 12 0x13202240202060133020b04]⟩,⟨2,0x6195a2f9aba8402924,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,0x6a8f7a33f48c04805c,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩,⟨2,0x18c159ac8a518302d8,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0x4387e96b23ea4199c,0x110101211000,[.raw 2 0x35ddd7f 8 0x131020a04012e02]⟩,⟨2,0xe9c0286a6b72ed634,0x11010200111,[.raw 2 0x3d77fd5 12 0x13302220202060131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11899.length) := [(0x398668c66337d252c4,0,40),(0x40eef92475d75da030,11,18),(0x12799abbb69f1fd1f4,11,39),(0x1dcd823efd5debada50,12,13),(0x1fa6edfdc47de6fa6d8,12,26),(0x316ec43609e07fb1e0,13,13),(0x590a28114683252548,13,33),(0xb7ccf73128edf37ec4,13,43),(0x13ea7fd313453201654,13,45),(0x45d53ef8ea98aec858,13,48),(0x3130287b84e92f7cc98,13,50),(0xf56dc23df2f46ae008,14,14),(0x316553679017408920,14,16),(0x5ddf314cbde5386ea0,14,29),(0x1cd808615fd5de770,14,30),(0x116400c6e9e01fd900,14,47),(0xfa86cfa7b0870575a4,14,48),(0xb8487c23ffa040adf8,15,22),(0x9ff7d71e453b9da040,15,31),(0xb5bf371ffa7977490,15,32),(0x9fcf8ab67b73d1e6fc,15,45),(0x1302fd1fc052d528c24,15,50),(0x40e6233815e27e2ef8,16,26),(0x97248e38e26292aa88,16,33),(0xc1d7f32538337af98,17,29),(0xb6a6ccb6001c70b0c8,17,44),(0x7a0f38c4e99c83ee18,18,33),(0x63a8b94136bf572f0,19,33),(0xa851b9c2c223f8249a,19,45),(0xd675b1160b435831b4,19,50),(0x19a6ee1e11269b1cc38,20,36),(0xa29719c615e851fb18,21,51),(0x302b22dc11bb71b5980,22,36),(0x1e19a6f237dc25b6954,22,44),(0x14feda6633ff1a01670,22,50),(0xb16b0e967fad9996b8,23,34),(0x70c29ae670aebe198,24,29),(0x63296aea4440d26520,24,32),(0x14b8b330e0bb1bf228,24,33),(0x24aac9c0673e95cdf2a,24,45),(0x28c618d06588f651f8,25,33),(0x134d4b8affbfe70da4c,25,45),(0x2613adee0f9869ff60,26,26),(0xaf971016ae4cf0d3e8,26,33),(0x2260e10a30b8cf23376,26,45),(0x4f632220b61fa45450,26,47),(0x372f5b58a5ffe876e78,26,48),(0x114b3b00a4e46fb888,27,27),(0x153e916ba25b126e590,27,36),(0xe742a5060fe1acc080,27,44),(0x299c8305b40477d38dc,27,48),(0x647141b5ef90afedd8,28,36),(0x7326ab3c54b7f739c8,28,44),(0xcdd719fef0fd40b24c,29,44),(0x603f6793e3c233d754,29,47),(0x52f8384d610b275dc8,31,31),(0xde88d0808856aa1ef4,31,48),(0x8ca0a5e01f5ee14d50,32,32),(0x34b0eba2ec0c7a7c0,32,40),(0x1967bf7a13663d5e864,32,50),(0x23e055a9f708cc6868,33,50),(0x1ac517e30b1d735d34,34,38),(0x5c2993d61ee2c19f0,34,39),(0x15cf3d9f7f19e1adc0,35,40),(0x151e1f945adc67c844,36,39),(0x20de0147e3fe773370,36,40),(0x228e411c9108ddd8ea,38,44),(0x32291b8e65a900232,38,45),(0x586369d330d9a4b36,39,44),(0x3a24972c15b6d27c4,39,47),(0x2beb99889009e6ec61,41,45),(0x17d8a4483549cab754,42,51),(0xd26c0924db1d61ba1,44,45),(0x14b8aacd1aa4db4d1ea,47,47),(0x1ba5abdc813fe9246f0,51,51)]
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
theorem conclusion : AffineWireTree.Solves t11899 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11899

namespace W113Vega13.C00.N11903
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11903
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11903.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1aa53f2ab7b1071608,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13302012b020b04]⟩,⟨2,0x11408e40e5c55bdbfc,0x1001010111200,[.raw 2 0x1f7757f 6 0x13502013202]⟩,⟨2,0x3605cf07221a09b20,0x1001010200110,[.raw 2 0x1f77fd7 10 0x12f020131020a020006]⟩,⟨2,0x254ff7fc0f490ff6c,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013302]⟩,⟨2,0x516a9522451449330,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12d02053405300220041f021b020d0a0d]⟩,⟨2,0x1715053cf3de862ac,0x110101211001,[.raw 2 0x35ddd7d 10 0x131020a020006012f02]⟩,⟨2,0x7bbec80d53ec4b4ec,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x6d66c18ea4415fb08,0x110101211000,[.raw 2 0x35ddd7f 8 0x131020a04012e02]⟩,⟨2,0x1e72449f7db490f80,0x1001010200111,[.raw 2 0x1f77fd5 8 0x12e020131020a04]⟩,⟨2,0x35e0ec98ed98f2c4,0x110101000211,[.raw 2 0x35ddff5 6 0x13202013502]⟩,⟨2,0x7a924fc5bd7146bcc,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩,⟨2,0x254ff7fc0f490ff6c,0x110101210100,[.raw 2 0x35ddddf 17 0x53405300620021b020d0a0b0130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11903.length) := [(0xa9f167271aa942dbd0,3,13),(0x1a05cf611b210c120,3,14),(0x3b7b6141b58645aed0,3,15),(0x3a1315d7c139b48400,3,26),(0x669132588acf53070,3,33),(0x387647c0010dbe590,7,20),(0xa401ed67cd46e5768,7,28),(0xf7653a3fac8304860,7,29),(0x19db066b2a26d6cfc,7,40),(0x21ac93df947f97ba8,11,26),(0x7fc5389129e598738,11,33),(0xfbdad414fc2694e48,13,13),(0x1e3861821c7fad21d8,13,35),(0xb20f52a80f4ce5444,13,48),(0x48162f2a1977827b0,13,53),(0x4889b7ce25c95183c,14,14),(0x46b4dcdff87689608,14,31),(0x2f566c407173913068,14,35),(0x1edfb881355ac3f40,15,29),(0x197483cfa5ab28b2c0,15,45),(0x2a55fa47f87de3178,16,33),(0x1021c028a0591ab79c,18,51),(0x30f7219aa223a81a0,20,30),(0x1c9f564133205296a8,22,31),(0x16571d0bb880eb944c,22,52),(0xc3bfeaf34ec8d2fcc,24,24),(0xa9a3e31f1da408ae0,24,29),(0xbf15e0de24f8d29e0,24,45),(0xe17f76d6a3b90b598,24,48),(0x6355ce31827d0dcb0,24,49),(0x197483cfa5ab28b2c0,25,45),(0x10d649efca3fcbdd4,25,48),(0x2d03cac4ba2857eb74,26,45),(0x4c109c97a4271ca5c8,26,48),(0x6fa2ec6f367b8a104,26,49),(0x123669bbd21ce336d4,27,48),(0x186eae3b2206514d14,27,49),(0x1df7c94532b5ab14,28,40),(0x217912f698565b8c8,28,49),(0x27bbec13cdcb9f1e0,29,32),(0x2b8e4b642590e190,29,40),(0x107bf252f51d039b3c,29,43),(0x10aa9efaa9b5a5162c,29,45),(0x166bf4897ba353414c,29,49),(0xe417c0eeab9bbcdac,29,53),(0x178b961b3ed0d78cc,30,30),(0x62c5abbd04cb5e628,30,32),(0x6f700192e3066844,30,47),(0x134b073857f315e504,31,31),(0xdadcaea72e6d9fe0,31,32),(0x7284ae1509649ddc,31,40),(0x149861e871c0ef58c,31,51),(0x36350ec431acfc6d24,31,52),(0x18a86e3d67a355264,32,40),(0x11fed5fb5a5cc84cd4,32,45),(0x58f0c10bfd02c8b48,32,49),(0x155355d5c00362a302,33,48),(0x2d3910d2be00b620bc,33,49),(0x93305b35092325f3c,33,51),(0x38b3e33d2f0e50474,35,38),(0x9cc5cd74ec16adf8,35,39),(0x3674bcf8d102af1b4,35,40),(0x1057a708f68ffc73b,38,48),(0x9b236fa4569e914,38,49),(0xf96b0b284918cc7c,39,49),(0xe52a6a0245d24c5c,39,52),(0x2ebb654d8e13398ea,39,53),(0x9a11990ec6b3837,40,40),(0xf33c2ff87074e536,40,53),(0x18c6237a838d6c95c,41,48),(0xc1816b13762e1ccc,42,52),(0x142c807ebfff6145e6,45,52),(0xc0f641278d7748b50,51,51)]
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
theorem conclusion : AffineWireTree.Solves t11903 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11903

namespace W113Vega13.C00.N11904
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11904
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11904.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2e29196,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13302012b020b04]⟩,⟨2,0x53a7f8,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013302]⟩,⟨2,0xa3390c,0x1001010111120,[.raw 2 0x1f7755f 10 0x12f0204020306013502]⟩,⟨2,0xae41e6,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0203040135020404]⟩,⟨2,0x28478e,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013202]⟩,⟨2,0x8d2f82,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x106c5e8,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x455ed0,0x110101010021,[.raw 2 0x35dddfd 10 0x135020404012f020304]⟩,⟨2,0xc0f446,0x110101211000,[.raw 2 0x35ddd7f 8 0x131020a04012e02]⟩,⟨2,0x7fe65c,0x110101011021,[.raw 2 0x35ddd7d 10 0x1350204020306012f02]⟩,⟨2,0x527bb4,0x110201000111,[.raw 2 0x35fdfd5 8 0x13202012d020704]⟩,⟨2,0xfa860,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11904.length) := [(0x2b1499e,2,48),(0xafff6b8,2,52),(0x1537dab0,2,53),(0x83ae988,3,3),(0x69d2c6c,3,13),(0x731e99c,3,14),(0x949d7f8,3,15),(0x32d5ffc,3,26),(0x4d1b77c,3,33),(0x57ffb5c,3,51),(0x1d52a4,4,34),(0x72c978,4,40),(0x36a7f7c,4,45),(0x6bd92ae,4,53),(0x491e278,7,22),(0x1badde8,11,33),(0x1669854,13,13),(0x107f24,13,40),(0x2c1ed8a,13,49),(0x96d5c8,14,14),(0x70a378,14,31),(0x6eaf5dc,14,35),(0x2eeaa,14,43),(0x19c6a84,14,47),(0x2eeaa,14,49),(0x2333158,17,35),(0x54ba9e,22,24),(0xd7b4dc,22,31),(0x4aedbbc,22,35),(0x27bad50,24,24),(0x912684,24,31),(0x1f4ae6a,24,32),(0xf33b7,24,39),(0xf33b7,24,40),(0x5dd54,24,43),(0x16ae04a,24,45),(0x25dc837,24,49),(0x4003b75,24,53),(0xa74ff0,25,29),(0x5dd54,25,35),(0x662e3f4,26,35),(0x8ebc32,26,45),(0x3ffc2bc,26,49),(0x1a247d8,26,51),(0x2c1ed8a,29,49),(0xe146f0,31,32),(0x8a556,32,38),(0x211398,32,39),(0x211398,32,40),(0x3ffc2bc,32,49),(0x5088612,32,53),(0x17df720,33,34),(0x3d6ab20,33,53),(77308,35,38),(0x6f2094,35,39),(0x6f2094,35,40)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11904 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11904

namespace W113Vega13.C00.N11906
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11906
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11906.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x614ea79bb8dd3c9c2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13302012b020b04]⟩,⟨2,0xe94ce3dc8ecf8ca0,0x1001010200110,[.raw 2 0x1f77fd7 10 0x12f020131020a020006]⟩,⟨2,0x3c8cb9239f1cdc404,0x1001010111200,[.raw 2 0x1f7757f 6 0x13502013202]⟩,⟨2,0x21bc10f0d127ee4e4,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩,⟨2,0x2e38777bda7e63ee,0x110101211001,[.raw 2 0x35ddd7d 10 0x131020a020006012f02]⟩,⟨2,0x164c8d482de1806a,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013202]⟩,⟨2,0x173da6e8ca8548f6,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013302]⟩,⟨2,0xd2b4f999e3155cf8,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12d020132020704]⟩,⟨2,0xc32e28cd6cb0e4e8,0x111011200011,[.raw 2 0x3575ff5 15 0x5340f300620021b020d0a0b013302]⟩,⟨2,0x18fa250eddab7259a,0x110101211000,[.raw 2 0x35ddd7f 8 0x131020a04012e02]⟩,⟨2,0x5ac54a5b4547198,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0x1645c5cf0112e6966,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x8e20575e75a52448,0x110201000111,[.raw 2 0x35fdfd5 8 0x13202012d020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11906.length) := [(0x75c3407c2b86c6f0,0,40),(0x1ee5a512e45130e7dc,3,13),(0x5ecfe6a0462cffe74,7,20),(0x9b310a2f6df1fa36,7,40),(0x3a42781dcc72af0cc,13,13),(0xdab95daab4f9eaf38,13,35),(0xc5f77e64a036f772,13,48),(0x479b015efc3512646,13,52),(0x1010e70a95ba5a368,14,14),(0x747f5fb8a95bf948c,14,35),(0x1200b874e01c7dab4,14,51),(0x85359a1a3dc85da96,15,45),(0xef38c05dc645a148,15,48),(0x490031ef055f99d94,15,52),(0x1269b7ff42fd0873c,16,33),(0x4927dbb22b05038de,16,51),(0x13f0deb7db2b55374,17,49),(0x21d9afd3ea4163268,18,35),(0x3fbfe03f756622772,18,51),(0x16e04f663c8a0c2e2,18,53),(0x8141c1bbe7b93994,20,32),(0x2553c3e44c38e8f1c,22,31),(0x469329343257c1b54,22,36),(0x13f0deb7db2b55374,22,49),(0x279d246548865df6c,24,24),(0x249474850727daad0,24,29),(0x1a833972f7e50cab8,24,32),(0x30e2b038bd347e2e6,24,45),(0xc289800da1dae5aa,24,48),(0x9399c1e0327b79d6,24,49),(0x855d43dd636dc75e0,25,45),(0xef38c05dc645a148,25,48),(0x52b335d52684a8758,26,45),(0xe6b86c6c0b80f6852,26,48),(0x14caba12a1f12eb64,26,51),(0x429db2429741af0c0,26,52),(0x49a182d94f2b2988,27,32),(0x1611bb27a422ef7f6,27,43),(0x76db345728aa2d266,27,48),(0x2e1a395c75787691e,27,49),(0x3456e5b67143f6be,28,49),(0x2e084bfe277895216,29,43),(0x5f3515f4a257e5fd6,29,45),(0x967fb72b59ee116c,29,47),(0x89ca7844e6664988c,29,49),(0xa910dcf13d4868ac,29,53),(0x186288cd31d9cb29c,30,32),(0xa7f5b5164e3ff540,30,47),(0x298a0742475c75170,31,31),(0x156c6d35c744aee4,31,32),(0x2c23764f4845defec,31,34),(0x288a3cde1059048e,31,42),(0x6598baa1eb31306e8,31,51),(0xb9203caf15b403a4,32,32),(0x5cda09f704bed3b8,32,40),(0xda2c0d2cb7f949f6,32,52),(0x4d93a25e7d7eb3802,33,48),(0x597b31cb496db0490,33,49),(0x29214656f024dae0c,33,51),(0x146cc46dd91c2d5de,33,52),(0xce2413fdf900fed0,35,39),(0xd6525e99f1ff248c,35,40),(0x48c1dc5f48652ebf,38,48),(0x1b148ca988344f52,38,49),(0x53be3c571b9ff13,39,44),(0x1a991fb8acf100a8,39,47),(0x580e73e4e048767e,39,53),(0x60216ed40aab3d,40,40),(0x2b2591a146f5797b,41,48),(0x33e7a79f89a333209,44,52),(0xe99558065cde6ba08,45,53),(0x2be6e526caf0482c2,47,47),(0x632867de1d88439,51,52)]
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
theorem conclusion : AffineWireTree.Solves t11906 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11906

namespace W113Vega13.C00.N11907
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11907.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x41fcff10c,0x2000100111100,[.raw 2 0x3fdf55f 23 0x133020535053405310530052d052b020f060e020d1413]⟩,⟨2,0x2fd75314,0x1001010111120,[.raw 2 0x1f7755f 10 0x12f0204020306013502]⟩,⟨2,0x6b4c6b8c,0x2111011000011,[.raw 2 0x3575ff5 23 0x535053405310530052d052b020f060e020d1413013302]⟩,⟨2,0xa0918750,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013202]⟩,⟨2,0x131aa46e6,0x1001010100120,[.raw 2 0x1f777df 10 0x12f0201350204020306]⟩,⟨2,0x6f768562,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0203040135020404]⟩,⟨2,0x10e8076a4,0x110101010021,[.raw 2 0x35dddfd 10 0x135020404012f020304]⟩,⟨2,0xca38ddb0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x13170292,0x1001010200111,[.raw 2 0x1f77fd5 8 0x12e020131020a04]⟩,⟨2,0x19948ad38,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x5be9ff88,0x110201000111,[.raw 2 0x35fdfd5 8 0x13202012d020704]⟩,⟨2,0xd6a7acc,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩,⟨2,0xb762b5ee,0x110101211000,[.raw 2 0x35ddd7f 8 0x131020a04012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11907.length) := [(0x19eb15861e,2,53),(0xb9e443758,3,13),(0xc10be2550,3,14),(0x345cb03e8,3,15),(0x2040c0070,3,26),(0x15f1b7b824,3,51),(0xfba862f1c,3,52),(0x1809c8c64,4,34),(0x9f7f748a,4,40),(0xc37ad43bc,4,53),(0x3abc144dc,7,22),(0x210f3c160,11,33),(0x209448044,13,13),(0x163366d2,13,40),(0x1c96ff098,13,49),(0x15fdcf6bc,13,52),(0xd2306bdc,14,14),(0xca38ddb0,14,31),(0xbed2ace68,14,35),(0x26760e0a,14,43),(0x22b050a82,14,47),(0x13b4c3ff6,14,49),(0x23d15e2aa,14,51),(0x4e09a530,16,32),(0x3f31c5470,17,35),(0x1a20cef6,17,52),(0x1373f600,20,24),(0x1af171e4c,22,31),(0x938c5f8a0,22,35),(0x3c4adadc8,24,24),(0x3d13a7378,24,32),(0x24002e20,24,39),(0x25f22d20,24,40),(0x11004390c,24,43),(0x17c177078,24,49),(0xdd38ebee,24,51),(0x68df73c42,24,53),(0xd698d718,25,29),(0x1d31c5604,25,35),(0x1863039f0,26,34),(0x28224c1e0,26,35),(0x5811af49c,26,49),(0x35e3a4182,26,51),(0x368b13b7a,29,49),(0x146681630,31,32),(0x1a20cef6,31,52),(0xdb03e18,32,32),(0xb9136c6,32,38),(0x16703cc2,32,39),(0x1e3e007a,32,40),(0x5811af49c,32,49),(0x900ee3532,32,53),(0x18f717a74,33,51),(0x2f9483b8,33,52),(0x65a73a5fe,33,53),(0x2e7a1cd6,35,38),(0x7375a742,35,39),(0x7375a742,35,40),(0x5326c57a,35,42),(0xd10677b,38,51),(0x15a0bbe67,44,45),(0x118b9b900,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11907 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11907

namespace W113Vega13.C00.N11911
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11911
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11911.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x33985a271f48,0x1001010111002,[.raw 2 0x1f7757f 6 0x13502013202]⟩,⟨2,0x32a049fa0610,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013202]⟩,⟨2,0x2478b8ab464,0x1001210111000,[.raw 2 0x1f7757f 23 0x5340533053105300a2d0a24021f0618020d1413013202]⟩,⟨2,0x1c434110e5fc,0x111021000011,[.raw 2 0x357dff5 8 0x133020136022404]⟩,⟨2,0x11bfe751bc6c,0x1001010200110,[.raw 2 0x1f77fd7 12 0x12f02013501340232013108]⟩,⟨2,0x27688ff5ad34,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013302]⟩,⟨2,0x302d3497bc38,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013302]⟩,⟨2,0xf796e2675b8,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012d020204]⟩,⟨2,0x392f3baa1194,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020131020204]⟩,⟨2,0xa28e62e2c14,0x110101211001,[.raw 2 0x35ddd7d 12 0x13501340232013108012f02]⟩,⟨2,0x268951423950,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0x164bda476784,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e0201340132013106]⟩,⟨2,0x5335df52264,0x110201000111,[.raw 2 0x35fdfd5 23 0x1320205340533053105300a2d0a24021f0618020d1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11911.length) := [(0x390001e0bd18,3,13),(0x1e6f62a63f5e8,3,15),(0xc9930ab46d58,3,26),(0x29be572ce1f94,4,45),(0x11d631faf8890,12,13),(0x24c26c67dba50,12,33),(0xb6666c68c38,13,13),(0xbbfda5ca1368,13,35),(0x14bae0d5d70c,13,45),(0x1b50b9d03f70,13,48),(0x20f39752f5d8,14,14),(0x127d77386d170,14,35),(0x3b01f9912234,14,49),(0x1a4591c5f77e,17,49),(0x41f4aef06b28,20,36),(0x495f54dad0c,20,47),(0x70ab7469510,20,48),(0x2393c0d9467e8,22,36),(0x786f537c0c0,22,49),(0x495f54dad0c,22,53),(0x8e7352468918,22,54),(0x30116d052e0,24,24),(0x1035633515d0,24,32),(0x98415e92cec0,24,36),(0x81d5e7977400,24,45),(0x1c406e550418,24,48),(0x6fa2b3633538,24,50),(0xdaaf6c14ca84,25,45),(0x2f1743f8c530,26,33),(0x750bdbd50c94,26,45),(0x127d0ef8918fc,26,48),(0x3c47d3945564,27,44),(0x60e1dc45f230,27,48),(0x8ee06998214,29,47),(0xbeac832494d0,29,49),(0x2a612003e460,31,32),(0x2207a935d414,31,47),(0x1e626049cc18,31,48),(0x3c55874526e4,31,52),(0x48e1c8b24d28,32,32),(0xee010d8160,32,40),(0x4e24b4c62e2,32,49),(0xf2be8974754,33,33),(0x2c3be621e44c,33,47),(0x1b01f9861b48,33,48),(0x8a161d647fd6,33,49),(0x1bd0e31067040,35,35),(0x1fc65dd900466,35,49),(0xa7f0ad6ec4a4,35,51),(0x1478713633aac,35,53),(0x719ad4a9b88,36,40),(0x389cb90a148,36,42),(0x1282749f8cc28,36,50),(0x14350a797fa4,38,48),(0x291e2d4410a,39,47),(0x7a655eb5714,39,54),(0x3962ca44f5,40,40),(0x16148ad533ace,43,51),(0x115578d73a474,44,45),(0x3870fb0ebace,45,47),(0xd3cbe23ec579,45,49),(0x24e11b3473f82,45,54),(0x850dcceff583,47,47),(0x1ebfc806fe90,48,52),(0xa5c0427facc1,49,52),(0x1ca22bf7d764,51,53),(0x76e3bb1c23e6,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11911 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11911

namespace W113Vega13.C00.N11912
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11912
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11912.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xcef481bde78,0x1001210111000,[.raw 2 0x1f7757f 21 0x536053405310530052d021f0618020d0f11013202]⟩,⟨2,0x24330f1fdcc8,0x1001010111002,[.raw 2 0x1f7757f 6 0x13502013202]⟩,⟨2,0x1f874551b4b4,0x110101010021,[.raw 2 0x35dddfd 10 0x136020404012f020304]⟩,⟨2,0x108f5c688250,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0xe19307efe6a,0x1001010200110,[.raw 2 0x1f77fd7 17 0x12f0205360535193001280a210c201e0d]⟩,⟨2,0x1da0473e442a,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013302]⟩,⟨2,0xdcf48d79e5e,0x110101000112,[.raw 2 0x35ddfd7 6 0x13202013502]⟩,⟨2,0x356ec8265a4,0x110101011021,[.raw 2 0x35ddd7d 21 0x536053405310530052d0621021f020d0f11012f02]⟩,⟨2,0x7fa14faf086,0x110101211001,[.raw 2 0x35ddd7d 17 0x5360535193001280a210c201e0d012f02]⟩,⟨2,0x100e6383d56a,0x1001010110120,[.raw 2 0x1f775df 10 0x12f0204040136020304]⟩,⟨2,0x16c435432c66,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012d020204]⟩,⟨2,0xac58a05a23c,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12d020132020704]⟩,⟨2,0x4b5db297478c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020131020204]⟩,⟨2,0x40e252e992a,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,0x250aa886d11a,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0x657de87ff3c,0x110101200110,[.raw 2 0x35ddfd7 27 0x693601822f012a0a213e200a1e0a1d0a150a130a1001b415013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11912.length) := [(0x92d096ab4f4c,2,15),(0x29c39b5534be2,2,49),(0xab22fb27823c,3,15),(0x14e055a4efc4c,4,54),(0x29d3f08f337c,7,29),(0x576a90d4f218,7,47),(0x4d74afce54c,11,25),(0x41161b0dbcaa,11,43),(0xec2bd041d492,11,44),(0x44d69181bb5c,12,24),(0x1d135160a050,12,26),(0x6344840c3b3c,12,33),(0xfba7fa15dac,13,13),(0x1162606095e0,13,14),(0x72bf493205e8,13,43),(0xaf9c4968e3be,13,45),(0x1c45d8e397cc,13,48),(0xd9340ac6350,13,49),(0x47c123642ad6,13,51),(0x8bdb5f98686a,13,53),(0xe8a3cccc84be,13,54),(0x2f3c46e40540,14,15),(0xf80447451c0,14,26),(0xeaaa00cbf74,14,31),(0x33496c31c58,14,33),(0x258645bc8ba8,14,49),(0xcb7f5423a74,15,26),(0x85d96830a4c,15,31),(0x8d926f26bb0,15,33),(0x5ff7cfdbffe8,15,52),(0x178ed984b44c,17,44),(0x183268f9a6e8,18,44),(0x98dee05b538,18,53),(0x171f90fa69ac,22,44),(0x17d48a2a0938,24,36),(0x9953b0bc9c54,24,45),(0x31258e8fcc0a,24,47),(0x866bb71db54c,24,54),(0x402d6e5dda6e,25,45),(0x2d192554bbc,25,47),(0x1b473155f940,25,54),(0x74e726c9c340,26,53),(0x26898934ea20,28,44),(0xda1cb56c4fec,29,44),(0x3d12bddfe0e6,29,49),(0xb4fbd1c4c9e4,31,34),(0xb817bc2321c,31,45),(0x95facb823460,31,52),(0xca7c9711e912,31,54),(0x1fb30ec72670,32,33),(0x53b340f19b80,32,49),(0x4d9b9d575004,32,54),(0x314bd8c7600,33,44),(0x167d97902740,33,49),(0x418229c28836,33,54),(0x19feb44e6fda4,35,35),(0x4403b4945966,35,44),(0x6cbc93f3b986,43,47),(0x1158df431cd4,43,54),(0x1feede898540,44,51),(0xfe3938059c0c,45,49),(0x7fd7d1995a10,45,53),(0xd060f7334d65,47,47),(0xb73d3c4b6320,48,52),(0x15090f1a5022,48,53),(0x1c4de78b62b1f,49,52),(0x7c15a50f4a0b,51,52),(0x408853ef9662,52,52),(0x55859c6d4413,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x26982b42fcf4,![1,4,0,2,2,-1,0,-3,-2,1,-3,2,1]),(0x2421167fd590,![1,3,1,-2,-3,-4,2,1,0,0,2,2,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t11912 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11912

namespace W113Vega13.C00.N11914
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11914
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11914.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x162a9a1aaab8,0x1001210111000,[.raw 2 0x1f7757f 23 0x5340533053105300a2d0a24021f0618020d1413013202]⟩,⟨2,0x518b9ee93d98,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013202]⟩,⟨2,0x2802553364c,0x1001210111001,[.raw 2 0x1f7757d 25 0x5340533053105300a2d0a24021f0618020d28001415013502]⟩,⟨2,0x1a7f882ba538,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013302]⟩,⟨2,0x25d97682f43c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012d020204]⟩,⟨2,0xbb0d8d35df8,0x1001010110021,[.raw 2 0x1f775fd 10 0x1300204040135020304]⟩,⟨2,0x17360f93a4e8,0x1001012111001,[.raw 2 0x1f7757d 12 0x1360131012b020008013502]⟩,⟨2,0x270316860d38,0x111021000011,[.raw 2 0x357dff5 8 0x133020136022404]⟩,⟨2,0x129ff725eca0,0x110201000111,[.raw 2 0x35fdfd5 23 0x1320205340533053105300a2d0a24021f0618020d1413]⟩,⟨2,0x2e5600028020,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013302]⟩,⟨2,0x32c8cc43b8dc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020131020204]⟩,⟨2,0x65664b99cd4,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020133020204]⟩,⟨2,0x2e53936cf40,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,0x6c5bc75fc94,0x110101011120,[.raw 2 0x35ddd5f 23 0x5360f3505340531052d0421021f021a020d0f13013002]⟩,⟨2,0x221b576d9428,0x1001010200110,[.raw 2 0x1f77fd7 12 0x12f02013401320131020008]⟩,⟨2,0x3091a0364900,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0x707171d6430,0x1001010200111,[.raw 2 0x1f77fd5 10 0x12e0201340132013106]⟩,⟨2,0xaab678a3f0,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12d0200040135020704]⟩,⟨2,0x5d349564244,0x1011010200111,[.raw 2 0x1d77fd5 10 0x1340132012e06013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11914.length) := [(0x71b90bb096c8,3,13),(0x2465ddaded048,3,15),(0xabb02f4561c8,3,26),(0x11f791334e548,12,13),(0x2b7789bdd7250,12,33),(0x18a665147048,13,13),(0x1114d477f6df8,13,35),(0x5a68912c64d4,13,45),(0x3498c17da314,13,48),(0x63ecd98da020,13,54),(0x2348b967b038,14,14),(0x1c562e0cfe680,14,35),(0x3ae459c51778,14,48),(0x882a3a9e8030,14,49),(0x2cf869523904,15,48),(0x1697c515f3d8,18,54),(0x2cf869523904,21,48),(0x1579e88269d0,22,31),(0x33fb262a04478,22,36),(0xdad30aea7000,22,54),(0x32fa1891ffd8,24,24),(0x855ea5060a48,24,36),(0x3dc56ca8b0,24,40),(0x27ae8d316f9c,24,45),(0x22a250b5cde4,24,48),(0x4d45006425fc,24,53),(0x1804ec12d0744,25,45),(0x19b0958e2a64,26,33),(0xb871f20159b0,26,35),(0xa724f2575c60,26,45),(0x1443b9a6e4da6,26,48),(0x7bf98c0e4294,27,48),(0x13a7c139b724,28,44),(0xd089ec05471c,29,49),(0xdd7c6b8f25f8,31,35),(0x337cb5d0f31c,31,53),(0x75fd11855d30,32,32),(0x9c932a7ba1d8,32,48),(0x36db7d6a851c,32,49),(0x1d53663cba20,33,33),(0x22bacff4d790,33,45),(0x7e6c7f5e472c,33,49),(0x1afffcb4d7b38,35,35),(0x13442ebe353b0,35,49),(0x1814213752380,35,51),(0x17360f93a4e8,36,40),(0x1396ee3238ae8,36,50),(0xe4e51c1d45c,38,48),(0x7cea050e9d,40,40),(0x509b34f17a,40,44),(0x247c8211d64,40,52),(0x2e86829569b,40,54),(0x1e7a6998ba53c,43,51),(0xfc535025685e,44,45),(0x67ef976b62ac,44,48),(0x855e8e40138,45,45),(0x700bf4c25d56,45,47),(0x1328980898d10,45,49),(0x33fbb92c08bd2,45,54),(0xa0f629f53695,47,53),(0x18c427d107f5,48,53),(0x9ff95c447a6e,51,54),(0x48d114b63c52,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11914 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11914

namespace W113Vega13.C00.N11918
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11918
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11918.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x16f808a2f594,0x1001210111001,[.raw 2 0x1f7757d 23 0x536053405310530052d021f0618020d1e000f13013502]⟩,⟨2,0x28ab76d3cb38,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x18cacbf16dde,0x1001210111000,[.raw 2 0x1f7757f 21 0x536053405310530052d021f0618020d0f11013202]⟩,⟨2,0x514f731ce870,0x1001010111120,[.raw 2 0x1f7755f 21 0x538053405310a2f0421041a02180a0c0f11013602]⟩,⟨2,0x180b66255a30,0x1001010100120,[.raw 2 0x1f777df 21 0x12f020536053405310530052d0621021f020d0f11]⟩,⟨2,0x3eb9dbe60c08,0x110201000111,[.raw 2 0x35fdfd5 21 0x132020536053405310530052d021f0618020d0f11]⟩,⟨2,0x39172725948,0x110201000110,[.raw 2 0x35fdfd7 23 0x135020536053405310530052d021f0618020d1e000f13]⟩,⟨2,0x13ed6aa7af8,0x110101000120,[.raw 2 0x35ddfdf 21 0x13502053405310a30052d0221021f041a020d0f11]⟩,⟨2,0x247785581be,0x110101010120,[.raw 2 0x35ddddf 10 0x1350204040130020304]⟩,⟨2,0x22aa57868684,0x110101011120,[.raw 2 0x35ddd5f 21 0x538053505340531052f082102180a0c0f11013002]⟩,⟨2,0x550cc256c7d6,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0x6bd393b5938a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x10e43b078e70,0x110101010021,[.raw 2 0x35dddfd 10 0x136020404012f020304]⟩,⟨2,0xf1502d8fde6,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013302]⟩,⟨2,0x75f5a0bfb52c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012d020204]⟩,⟨2,0x19a6100be54,0x110211000111,[.raw 2 0x35f5fd5 8 0x132020704012d02]⟩,⟨2,0x2de1cd897150,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11918.length) := [(0x1f3fb2d7699f4,3,12),(0x5cc8e8bb4be0,3,15),(0x3745f3bb679b8,3,33),(0x8a8609921c94c,3,55),(0x123387581fdf4,11,33),(0x1e29b62cfb804,12,33),(0x4b3b16ebdfac,13,13),(0x44d54616fc0c,13,14),(0xd9a0f36916d0,13,45),(0xbc11f4b8535e,13,54),(0x1970d3446c09c,14,36),(0xae71cf22be3e,14,48),(0x94c3792674c,15,31),(0x5dd5744546b8,15,35),(0x7715dcca2088,15,43),(0x2e20a7fb9a5a,15,56),(0xebb510fab19c,15,57),(0x65e0439c84d2,17,55),(0xcf718a48848,18,55),(0x2407c02ee51e,21,56),(0x19007001d368,22,31),(0x2735bed675034,22,36),(0x8e133e70094c,24,24),(0xb33b02e530,24,40),(0x4a031660689c,24,45),(0x32db1c26efce,24,54),(0x21061ad687768,25,45),(0x2dce7d88841a,25,54),(0xddd70be3d08,26,26),(0x421bf6c44d04,26,33),(0x1f1fc50160b94,26,35),(0x3404ca4bb4d4,28,36),(0x1f3907f892b0,31,34),(0x19f09338ee59a,31,52),(0x173955cbba4c,31,53),(0x20e082f282692,31,54),(0x1db9018be738,32,32),(0x167562d7b0d54,32,35),(0x33f796a43514,32,44),(0x2ac9f6d8d34,33,48),(0x17f4b6dd9a43e,33,49),(0xb3c160aaf886,33,54),(0x1d8208533b3a8,34,44),(0xe11bbbdc6aa,34,56),(0x6e05eaece466,35,52),(0x487ead012b78,35,55),(0x1e34874881f5c,35,56),(0x24b50d4ff9430,36,45),(0x355d4296120,40,43),(0x2a641ec80d5,40,44),(0xf3c4df974d5,40,52),(0x10e6d41d3bb21,43,48),(0xd1f0aa649f4d,43,52),(0x16e5209b604c,43,55),(0xf062588f65f,44,45),(0x663744a2d044c,44,54),(0x162b6d7e676f6,44,56),(0x46b63fbeb4dca,45,49),(0x149a8a36bca2e,47,47),(0x1402a47a32ea8,48,56),(0x49ca9fae6c874,48,57),(0x2e9ccd3ad8626,49,52),(0x2d1146178829d,49,53),(0x5b4f426e027a,49,55),(0x2872a565215d9,49,57),(0x8dba2c9317c2,51,52),(0xbf20c6d438b,51,55),(0x170994a693c46,52,56),(0x3509de606a257,54,56),(0x1a7f9d18065be,54,57),(0x8af9d719cd26,55,56),(0x71ddf553eb67,55,57),(0xb249c1b5145a,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5026f2252c68,![2,-1,-2,-3,3,0,4,-2,-1,2,-3,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t11918 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11918

namespace W113Vega13.C00.N11919
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11919
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11919.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x326eca6a71b6daacce8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x45e2f75c5819de36aa4,0x1001010111120,[.raw 2 0x1f7755f 21 0x538053405310a2f0421041a02180a0c0f11013602]⟩,⟨2,0xfcdcdf27add404df18,0x1001010100120,[.raw 2 0x1f777df 21 0x12f020536053405310530052d0621021f020d0f11]⟩,⟨2,0x6150e98d5f6d1e9a5ee,0x110201000111,[.raw 2 0x35fdfd5 21 0x132020536053405310530052d021f0618020d0f11]⟩,⟨2,0x19bcb04443960419c98,0x110101010021,[.raw 2 0x35dddfd 10 0x136020404012f020304]⟩,⟨2,0x91da93435de3119904,0x1001010200111,[.raw 2 0x1f77fd5 23 0x12e0219390a3623343c31012901280a2118200a167813]⟩,⟨2,0x6eff6ce87a2836048c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013302]⟩,⟨2,0x94e56c58365c011772,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12d020132020704]⟩,⟨2,0x56f760e2d2d3691c64,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1749ffb9c006fc01c2e,0x110101011120,[.raw 2 0x35ddd5f 21 0x538053505340531052f082102180a0c0f11013002]⟩,⟨2,0x688304046983c928502,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x61f33b5ef95578de7e4,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0x4b580be8d8d984917cc,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012d020204]⟩,⟨2,0x2a3b978ac4548bfeecc,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11919.length) := [(0x1018378e8793b91a05c8,0,13),(0x33f548aca59d6aeca768,2,15),(0x63698bb649305c4c6a46,2,48),(0x7e103a6a26545dc8172e,2,57),(0x9fa491dc06ca7bad3348,3,12),(0xa2adedecba32a114974,3,15),(0x2177ff5bc49a964b5c50,3,33),(0x75cb99e44182cd7485aa,3,55),(0x249b4a7c97727d30c538,4,14),(0x13a8612b25636f17e7b6,4,45),(0x70782337d6983dde89c,12,26),(0x5745837c75324df63fc,13,13),(0xe3750ded903c466cc8e,13,45),(0x5edfe124bc029275360,13,54),(0x1c16b83eb6ed8852f5c,14,33),(0x45b91bfc46ab2fdefc,14,34),(0x14b68ace3307ebe7d818,14,36),(0xe5057dcaf287ff9fda,14,54),(0x1a7f057ead5c048f536,14,55),(0x80af715551ee1480ef8,14,57),(0x167e6d719151a5f94ec,15,24),(0x13325c0dd75323938c,15,32),(0x15ccc2351657847da34,15,35),(0x54f3876eb0ad84992e0,22,31),(0x1d8f0158321bc76eef4,22,55),(0x21501b1c881363ff444,24,24),(0xb008878930ce1129872,24,45),(0x12367b60d270db2a962e,25,45),(0xe8bf860f0765cf148b4,29,49),(0x182a75f9a15f7af03a20,31,34),(0x30f7749d9a766b361a8,31,35),(0x1aa0ebc6868f337a90a2,31,52),(0xfdb76b97eb2c49c717c,31,54),(0x39412f023ec73d28854,32,32),(0x59a5071bf2e389cd74,32,40),(0x677444ea024f2335ea6,32,49),(0x87f97b914fbb53cc00,32,55),(0x8c11db1bab838751054,32,57),(0x227539c843e3dca39ba,33,48),(0x21e472bf5f2b744d153e,33,49),(0xfb18f0e1eccecb70314,33,54),(0x124b1eeaafb44f3ec,33,57),(0x367521eeb518aa5e5e0,34,35),(0x367fe584b7dacb3a182,35,51),(0x28d59d168de83ea1645c,35,55),(0x10a2d0020c843a6e1130,36,52),(0x6e5199810548e06fe1,40,52),(0xaf098f8ad06c133395,40,55),(0x32091821bd568712b0a,43,48),(0x1117ef048e5a8de0098d,43,51),(0x249b054049218d8262eb,43,54),(0x129124169334c58716f1,43,55),(0x2dbbcd4ab742c61ce,43,56),(0x16b075df53bbb8880d90,44,45),(0x24f706301304ef95403f,44,51),(0x2598c68e7ed9bd2e6f84,44,54),(0x19c90e0cf8d4e0c42592,45,49),(0x125d79e30bc0b6c304a7,45,55),(0x6364f6fb1f2d68302d6,48,52),(0x1edf4a6253f58b5c26e9,49,52),(0xac5f7fd99841deaecf9,52,57),(0x111acac16306020c6b5b,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3a477c6a2ff97b97498,![3,3,4,2,2,2,-2,-2,-4,-1,0,0,-1]),(0x728569e79c5e03036,![0,0,4,4,-2,-3,-3,2,3,2,-3,-1,2]),(0xd3b5eed629ca63978,![25,25,13,-25,-25,-40,20,8,0,-3,13,23,-3]),(0x42216b4f5524ea49926,![1,1,3,1,-1,-4,1,-1,2,-2,2,4,-2]),(0x10e9cfb84e79695b1e,![3,3,-40,15,-7,-13,1,19,-11,8,40,-14,8]),(0xc8bdf57ad8124696a,![12,12,17,4,-14,-40,13,-2,20,-14,19,25,-14])]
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
theorem conclusion : AffineWireTree.Solves t11919 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11919

namespace W113Vega13.C00.N11920
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11920
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11920.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x10702740a7df4,0x1001210111000,[.raw 2 0x1f7757f 21 0x536053405310530052d021f0618020d0f11013202]⟩,⟨2,0x410395897848,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x1a8cfadb0d488,0x1001010111120,[.raw 2 0x1f7755f 21 0x53405310f2f0421021a0218020d0a030f11013602]⟩,⟨2,0xa0c5ebd51b4c,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x436ea1761cf4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013302]⟩,⟨2,0x75c6819e8224,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12d020132020704]⟩,⟨2,0x1c70f6b19e88,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020133020204]⟩,⟨2,0x2f94fd477e640,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012d020204]⟩,⟨2,0x6c5c9137e1d0,0x110101010021,[.raw 2 0x35dddfd 10 0x136020404012f020304]⟩,⟨2,0x1cddf4c40dda8,0x110101011120,[.raw 2 0x35ddd5f 21 0xa3505340531052f06210218020d0a030f11013002]⟩,⟨2,0x6e438f16b860,0x1001010110021,[.raw 2 0x1f775fd 10 0x1300204040135020304]⟩,⟨2,0x453cc8200028,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012b02]⟩,⟨2,0xf00985ca770,0x110201000111,[.raw 2 0x35fdfd5 21 0x132020536053405310530052d021f0618020d0f11]⟩,⟨2,0x27600f78e8654,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020131020204]⟩,⟨2,0x263c2821e0144,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0x50efc27685e4,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11920.length) := [(0x2168a7c3e35cac,2,48),(0x7068d2d7d5d58,2,49),(0x3598ba10090ab8,2,54),(0x82991c0c32368,3,13),(0x9e20c3a850e8,3,15),(0xb0cb3531eaf0,3,26),(0x146b8145247458,3,33),(0x306d7ded7786f8,3,53),(0x2edc9d9376bccc,3,55),(0x232da4f4d60620,3,56),(0x12e3db43172c98,7,54),(0x7e8c628dca260,11,33),(0x1f5e9680d2580,13,13),(0x9f5567097920,13,14),(0xdbd4ea109c08,13,29),(0x6fcb41680f38,13,33),(0x6cc4b5a993798,13,45),(0x74f90293be28,14,15),(0x6a9eba724b78,14,33),(0x7d3a14a655448,14,36),(0x8c794d2c18f4,14,49),(0x43f18b0bef9b8,15,35),(0xcb673a1ec07c,17,55),(0xc91e8a1b0298,18,55),(0x1653883cbd288,22,31),(0x3b5a1771701f8,24,24),(0x2f84f1c42a99e,24,45),(0x90eda33935d8,24,47),(0x34c9fc0dd4730,24,53),(0x4a6abee317fa0,24,56),(0x2704851031e0,25,29),(0x8ca78abd794a6,25,45),(0xc91e8a1b0298,26,56),(0xd5a37f4db360,28,44),(0x52a2ac40152e8,29,49),(0x7ab35947446a0,31,34),(0xed2cf4ebb1e40,31,52),(0x9f044bbdde984,31,54),(0x27e50a46a6168,32,32),(0xe404eb116a28,32,35),(0x16c005b4c261a,32,45),(0x2515840aa8110,32,53),(0x67933d7285e8,32,56),(0x4a20358acc388,33,48),(0xd518d2a8bcb24,33,49),(0x44520a18902f0,33,56),(0x2a3485cd674d8,34,35),(0x168aa821255db8,35,55),(0x141ca76919dc,40,43),(0x4516c1551960,40,52),(0x8b66aae9df1d4,43,52),(0x164695249264d4,43,54),(0x7ecfb4a2f34bc,43,55),(0x1c4e7fd1d9ace,44,45),(0x1378cc5198019e,44,51),(0xf9fbf62dcb02e,44,54),(0x15a374cb11b905,45,49),(0x2e4bb44e11351,45,55),(0x4eca58a42dad0,48,52),(0x194bec793d854,48,55),(0x1226368a9c47dc,49,52),(0x2280213ba7662,49,55),(0x4a920230d39f0,49,56),(0xf3dc3fa537b8,51,55),(0x2c02079551822,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x12282f4af8af8,![0,0,4,-1,-1,1,-1,0,0,0,-3,1,0]),(0x28e4ed01b44c8,![0,0,1,4,-1,-2,-2,3,0,0,3,1,0]),(0x4291c05093c08,![0,0,2,-1,0,-4,3,-3,4,-3,2,4,-3])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11920 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11920

namespace W113Vega13.C00.N11922
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11922
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11922.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xea775ae4d6,0x110201000111,[.raw 2 0x35fdfd5 21 0x132020537053305310530052d0618020f020d0f11]⟩,⟨2,0x3763131cd2,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x1b54d5e3356,0x110101000120,[.raw 2 0x35ddfdf 29 0x1350205380f370f341e312830142d081f041d1e1a060f0c0d0a005519]⟩,⟨2,0x10699c6a280,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x24d8b77f73e,0x1001210111000,[.raw 2 0x1f7757f 21 0x537053305310530052d0618020f020d0f11013202]⟩,⟨2,0x193be47b33e,0x1001010111120,[.raw 2 0x1f7755f 19 0x538052f0221021a02190218020f0a0f013602]⟩,⟨2,0x1420efb6b4c,0x110101011120,[.raw 2 0x35ddd5f 17 0x5380535042102190218020f0a0d013002]⟩,⟨2,0x1ea84f81112,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0x2bf3052fc0c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012d020204]⟩,⟨2,0x87cbe62274,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013302]⟩,⟨2,0x201e6c634,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12d020132020704]⟩,⟨2,0x3fad5c2edf2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020131020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11922.length) := [(0x1149764a3794,0,13),(0x2998bf69f9c,0,25),(0x727a867560c,0,49),(0x1fbbe36d156e,2,48),(0x3a76ea3937bc,2,49),(0x6dd92894c54,3,15),(0x8ae340349dc,7,14),(0xbcf29c12128,7,45),(0x242e4b83d536,7,52),(0x585917431c0,11,13),(0x41e753e8298,11,26),(0x14f32c4bc24,11,33),(0x66e92257fa4,12,13),(0xfdd90aad458,12,26),(0x5d28691e55c,12,33),(0x1593322d688,13,35),(0xed526731e,13,40),(0x2885b06aa96,13,45),(0xb1afbbf982c,13,56),(0x376ca3e7b00,14,15),(0x135d673a018,14,24),(0xea7c9f67f50,14,36),(0x148ce9f170e,14,47),(0x6b57a0c34fc,14,48),(0x17db1cb2340,14,49),(0x6edc6471e8,14,56),(0x10f8772b51c,15,33),(0x382cf2ab5c,15,35),(0x36b80109ac0,15,52),(0x3c6cef96896,15,55),(0x20b1bfe3f20,24,24),(0x17a7a10e2e4,24,45),(0x32dcb66d090,24,47),(0xd3dd1b84ea,24,53),(0x5ab410a05b8,25,34),(0xd694b5b0c0,26,26),(0x313b742a4a0,26,35),(0x63dc8bd3704,26,45),(0x3321861187a,26,48),(0x27c73be98c,26,56),(0x50e7d4186fc,28,44),(0x6c1514b5fa,29,44),(0x10a2a6ae32fc,31,34),(0x2320b2b519e,31,45),(0xc66c11ec150,31,54),(0xdf6623d2,32,54),(0x2aea4cdcfd4,33,33),(0xb45751ddeac,33,35),(0x7ded492d24e,33,49),(0x18fe3c79f6a,33,56),(0x1aa1f0bce2cc,34,35),(0x1ac4c4075348,34,44),(0xbe257303e4c,35,35),(0x71d50fa18a0,35,51),(0xce0a2245556,35,56),(0x24efda293364,36,52),(0x1d4cacbd6d,40,52),(0x971056f8577,43,51),(0x9db28026757,43,52),(0x778c5107350,43,54),(0x65bd3045b2a,44,44),(0x7813719b3cd,44,45),(0x24f50168e37a,44,54),(0x109b7f6d445a,44,56),(0x1a265e86607a,45,49),(0xd9372d13522,48,52),(0x1bc14bb9796d,49,52),(0x7932a7e5b02,51,52),(0x1658cf22ff4,52,52),(0x33feef44783,53,55),(0x5094e2a8274,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x51b75960484,![0,0,4,3,-2,0,-2,1,0,-2,3,1,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11922 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11922

namespace W113Vega13.C00.N11924
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11924
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11924.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1527e06c95db22f4591e2e6a723818,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x28541509e4b55915bf72881a7b3ba0,0x1001210111000,[.raw 2 0x1f7757f 21 0x536053405310530052d021f0618020d0f11013202]⟩,⟨2,0x1e3c71a51574f4f536b733b700df66,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013302]⟩,⟨2,0x904ed9e2d4979a79d3c8cba372300,0x1001010111021,[.raw 2 0x1f7757d 21 0x53405310a30052d0221021f041a020d0f11013502]⟩,⟨2,0x36ecf77368ea79fc2fd426a3cd43c8,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012d020204]⟩,⟨2,0x198d1851a73d996f6ae5b6233af23c,0x110101000120,[.raw 2 0x35ddfdf 21 0x13502053405310a30052d0221021f041a020d0f11]⟩,⟨2,0xa61bd7e0fc51dbe68b00c57bebb66,0x110201000110,[.raw 2 0x35fdfd7 25 0x135020a390f3805340f3305310530232d081f020d0a001e15]⟩,⟨2,0x23d98cbb9fae47f2406e2a6b0819ec,0x1001010200110,[.raw 2 0x1f77fd7 27 0x12f0205380537053605311e30022814230a2212210e20021c3c17]⟩,⟨2,0xb272d0562698f9dbd62be99ea25aa,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩,⟨2,0xb9e0acc796328da6f2d1cdaf03812,0x110101010021,[.raw 2 0x35dddfd 10 0x136020404012f020304]⟩,⟨2,0x938eea3f7f547bb8cc68419712f84,0x1001012111001,[.raw 2 0x1f7757d 10 0x1390131012b06013502]⟩,⟨2,0x4472210728530c93fc72a1eeed336,0x1001010110021,[.raw 2 0x1f775fd 10 0x1300204040135020304]⟩,⟨2,0x677c4d1faeb3227e952d70276c380,0x110201000111,[.raw 2 0x35fdfd5 21 0x132020536053405310530052d021f0618020d0f11]⟩,⟨2,0x1187e7ccb33b443d3ca47864c7217c,0x110101011120,[.raw 2 0x35ddd5f 21 0xa3505340531052f06210218020d0a030f11013002]⟩,⟨2,0x2858f9497e1a09fef0faf23d19b6ec,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0x111c1a1fa449123b74c64ccc6c9f82,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3e67e9085740d9cda981a861c1a91c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2cb0e2b91945b8940c3f1092bbe18,0x110101211001,[.raw 2 0x35ddd7d 27 0x5380537053605311e30022814230a2212210e20021c3c17012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11924.length) := [(0xb6391cc93e954f7baa22c8290df128,3,15),(0x217b322a05c2dd2d139632432758478,3,56),(0xe7409868168b748269ca228d6b38c,4,40),(0xc4828097bb5cae800a128ea9355516,7,45),(0x92767174f9b31d0881cff3ba83358,11,52),(0x4f97358e6413e93c92a5984e617a62,11,55),(0xe7375e2d0bea012638f94940a8c040,11,57),(0xc63dc1b7ac2bd2128a37f6c2b6d1e4,12,26),(0x3cb1fabc107817e4688ef016fd0214,12,33),(0xff1752b647cd2331d397866371814,13,13),(0x2b524958fa4b6c5449a37509d7b5b8,13,14),(0x7e77e76cbe2352822be866c0475e32,13,45),(0x7993c28c59648e6465b445d692b3d0,13,48),(0x84436fc7a7a8a685e3b36a2e77109a,13,51),(0x3a1e5c4d58b2b6e39aaff92168e7c,13,52),(0x6622ce77a1eaf0ef19ef324c4f7acc,13,55),(0x65dcc12ae5af6cc556a53a23e78554,14,15),(0x11753e7524f8e1970a6890d0c485c,14,26),(0x69aabe93be576c6829243db7f9568,14,33),(0x55697f508816565ced6dc1949edb08,14,36),(0xe7210d232cb462a52d58df3c2be440,14,49),(0x3160848a87546a06fcb5b8a2e4d6bc,14,55),(0x27a5f38b226f2a03b53e648d57c394,15,24),(0x28c42dc3d95ea43b12f7fa74636ca0,15,33),(0x84d735a0bebd3934ba4f9a703db360,15,52),(0x44bc8b86a5fe42f6668e460aba34f8,15,55),(0x2e1ca933d7ca66a9bfe0947f35ed94,15,57),(0x2aa5797e163b48b91969b43f1daba,16,52),(0xd7f161d87b97e468e9c0372f25ace,18,57),(0x6be685e50b470f762a1969c7981ce6,24,45),(0x604f7b8285c52841d068aca2e4603e,24,48),(0xb186c53a90a55b8f4a782899efe48e,25,45),(0x9b040332071b08afa59e10830ad3a,25,48),(0x605e5248dd7031eb6245a8e872213c,26,35),(0x4bebc4b61645a2aeaf1a8362efcbb2,29,44),(0x3b977f4f4b590008e385c94e042700,29,49),(0x2c23996a17b1769c009b9767a73ae,29,55),(0x1a23786dcdfa00d5092bf3b0ac4ccd8,31,34),(0x6d795c78490b9238565fbe07d3daf0,31,45),(0x497a7e09dde95435f7765f3e288018,31,52),(0x4531d6363c0d8e1be5b6fa5f758c68,31,53),(0x13aa322a72b413b5205728b4274e0e,31,54),(0x7d877db234e0a733d136d83349b810,32,49),(0x5f4df3781b3aed93464be4f59da74a,32,54),(0xa2b63c67cfe949f4e1727d6bdc5dc0,33,49),(0x12dfc974e9d9d485644678d4a09a2e,33,54),(0x1c7ab1ea6e6b2ac8f9a7ee32a55a132,34,44),(0xbdca7d6ede1b57b545b27d1b1cc7d8,35,44),(0x16ddd8eaa89687ca306812ee518d2,40,52),(0xa4f1ccd80b47ecdfa04b5f729f6339,43,51),(0x1dbf01d426d9140579208f1a3682fb5,44,45),(0xc17d84b537674528ab7e04982e5cc4,44,51),(0x19978214861b5f3a37082a5671f0db7,44,54),(0xaf4903af5b06be31273ebcbbdd589e,45,49),(0x13f496969e2cc336726327e4e320cc3,45,57),(0x1cfa7bc28f5f5cf2c39acc571f268f1,48,52),(0x6e6ec9dd9d8043f8dfcfbd4815ffc4,48,57),(0x1c3099c9a132c4eb261d4d123b1bb6d,49,52),(0x8b7fed3f7ae6cb2f0aa0105a4b2a4a,49,57),(0x5af6aee7f91b8bc990f991cf125ce4,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x64bc83f4f5e048166e2ba02246e8,![1,2,-3,1,0,2,0,0,-4,-2,4,1,-2]),(0x387ec13e17d28dbfbbc07b3363f740,![3,0,-1,0,0,-1,2,0,-2,-2,4,3,-2]),(0x2293bf24ec41d15db1fe98e3c1cb44,![4,4,0,-3,-3,-2,0,2,-1,1,-1,-3,1]),(0x257dd34a50692b3a83386d4a017d60,![0,2,-1,-4,-1,1,-1,2,-4,2,0,0,2]),(0xa1ae821dd47087b543d306ed4628,![4,24,40,8,-23,12,-18,-1,-6,-13,-8,-6,-13]),(0xe66cb02fc18ad04be25c161323b64,![1,-4,3,-4,3,3,3,-3,1,-2,-4,3,-2]),(0x8292f6111e02f3c4b2f842f2e3f4,![40,8,-1,6,4,-24,13,-4,8,-17,16,2,-17]),(0x6681329a2c9d32ed86bf1b37c148,![6,40,-10,16,28,-16,-1,-31,-18,14,-27,21,14]),(0x9faf9f8f5a153990b34f9a52878,![5,-5,40,11,2,2,-4,-4,3,-7,-9,13,-7]),(0xb01eec3fdeb092af24b47f1ecefc,![28,19,20,-29,-21,-10,-9,40,-34,22,-5,2,22])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11924 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11924

namespace W113Vega13.C00.N11925
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11925
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11925.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x3f737d8c115d8fdbc,0x1001210111000,[.raw 2 0x1f7757f 21 0x536053405310530052d021f0618020d0f11013202]⟩,⟨2,0x46584b0aab0cc0e14,0x110201000111,[.raw 2 0x35fdfd5 21 0x132020536053405310530052d021f0618020d0f11]⟩,⟨2,0x326648f1f6c113ea0,0x1001010111120,[.raw 2 0x1f7755f 21 0x53405310f2f0421021a0218020d0a030f11013602]⟩,⟨2,0x7a8fe4c4af12cf1e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0xe07323bc81ac60dc,0x1001010111021,[.raw 2 0x1f7757d 21 0x53405310a30052d0221021f041a020d0f11013502]⟩,⟨2,0x47205540e8f53564e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013302]⟩,⟨2,0x68d61e79490f8208,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12d020a38053505330532041f021e021b020d1911]⟩,⟨2,0x2b8464bcc770f3624,0x1001010100120,[.raw 2 0x1f777df 19 0x12f0205370531052d0a220421021f040d0f0f]⟩,⟨2,0x1e60256a15423622c,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x2798e7903a028bf80,0x110101000120,[.raw 2 0x35ddfdf 21 0x13502053405310a30052d0221021f041a020d0f11]⟩,⟨2,0xab7745cc26e0eb32,0x110101010120,[.raw 2 0x35ddddf 10 0x1350204040130020304]⟩,⟨2,0x9fd3593e001607c8,0x110101010021,[.raw 2 0x35dddfd 10 0x136020404012f020304]⟩,⟨2,0x22bbf8bde052bcc16,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩,⟨2,0x6dc5606039cc086a,0x110101011120,[.raw 2 0x35ddd5f 19 0x53905340531052f06210218020e0a0f013002]⟩,⟨2,0x4ea1738213b13040c,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0x107adab95a1b3c178,0x110101011021,[.raw 2 0x35ddd7d 19 0x5370531052d0a220421021f040d0f0f012f02]⟩,⟨2,0x1f3dbe9ecd0b2216,0x10101211100,[.raw 2 0x3dddd5f 14 0x1370134012c0202080130020b04]⟩,⟨2,0x709ebb8fcfc3969a2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x57c7e1f7f81233c08,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012d020204]⟩,⟨2,0x4556f0a91f2d181ec,0x100102111000,[.raw 2 0x37df57f 8 0x13102012b020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11925.length) := [(0xb864a00eeed130944,2,15),(0x2df2c3b518fc83f3d4,3,15),(0x1d17be85e625bd3222,3,56),(0x5d93d65e9db17cd6,4,40),(0x480089bd93714a28bc,7,45),(0xc5ae7c489071f36c,11,32),(0x3d1c7d95e21b9c3a0,12,24),(0xb420cde1f1abc273c,12,26),(0xae86f8947e9df32c,13,13),(0x6ddb23ec99d9cf82,13,40),(0xeb70315a65c2ec814,13,43),(0x1993642401315e85a,13,48),(0x15fda77646f7a26556,13,51),(0x16f0f1ed503e6ee68,13,52),(0x4b9f150362ad2929e,13,55),(0x8b05ca9f193f56158,14,15),(0x16993682ed7390f78,14,26),(0x494cbc3bb8a06db8,14,33),(0xa81b0ef245fa02558,14,49),(0xa456da9d7d10accbe,14,56),(0x1a6f789bff3d7ad5e8,14,57),(0x1d4bf2bea54c1c40c,15,24),(0x2d98152058d7d5c30,15,26),(0x78b0e3561e0fc85b4,15,33),(0xcc0c9bc1d6f177a16,15,52),(0x64cefab2c3f7fd3a8,18,52),(0x87e69e8d5544288a0,22,35),(0x632259a219977242,22,49),(0x1533a90984d3f49658,24,45),(0x5d18c812e078c3d3a,24,47),(0x7d46646432cd22e84,25,34),(0xe5422eb3bd5497d58,25,45),(0x3e5e890a13f99e65a,25,48),(0x61e81121a16177c2,25,57),(0x163f585a6a0c6b4f30,26,35),(0x3a41a056b6e8f05c,26,47),(0x53562cfb5af41d51c,26,57),(0x6aed7bc4de0e14b6a,28,44),(0x64407e1a48a562e28,29,35),(0x61e81121a16177c2,29,43),(0x8c810cf1eb789f7b6,29,44),(0x6f9e85566e59c52f4,29,49),(0x22972f5aa66145d558,31,34),(0x6dcdc7b3a69ebe46e,31,45),(0x4b954d97823a789d8,31,54),(0x19e0dc8a9fec9e691e,32,49),(0x18642bb390bbd8b60,32,54),(0xc1e7c2c5a470c10e2,32,57),(0x2b7129e63cae2c14,33,40),(0x902240319466990e2,33,49),(0xc0ffb95ed97201de0,33,54),(0xaafb9265b763e6050,33,55),(0x42491fe9f56702f48,33,57),(0xd14def8d10785d78a,34,44),(0x2fb15746b0265adab6,44,45),(0x1ae3d705bd9e59f36c,44,54),(0x13d477aa76b78c7697,45,49),(0x1a76cafdb3e30df0de,48,52),(0x37cddd65d5dd604d24,49,52),(0xf4c42ad41373ab65,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9654f1b857f72f0,![1,1,-40,18,4,-25,-3,3,19,12,13,-27,12]),(0x62208871bd43f5668,![3,3,-1,2,4,-2,1,-4,-2,2,-4,2,2]),(0x1b9c3c5f580efb324,![2,2,3,4,0,0,-2,0,-2,-2,3,1,-2]),(0x272321faa30d85234,![3,3,2,-4,-2,0,1,0,-1,-1,-2,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t11925 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11925

namespace W113Vega13.C00.N11927
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11927
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11927.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4d20fa07f4c8,0x1001010111200,[.raw 2 0x1f7757f 6 0x13502013202]⟩,⟨2,0x19e14f2b7898,0x111021000011,[.raw 2 0x357dff5 8 0x133020135022404]⟩,⟨2,0x8be385dd758,0x1001010200110,[.raw 2 0x1f77fd7 10 0x12f020131020a020006]⟩,⟨2,0x1c6fbf6c699c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135022404013302]⟩,⟨2,0x22be2c5b0c34,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1350132012d06013302]⟩,⟨2,0xba9b786fea0,0x111201000011,[.raw 2 0x357dff5 12 0x1330132012d060135022404]⟩,⟨2,0x1a61408e699c,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013202]⟩,⟨2,0xec576f4a73c,0x1001010200111,[.raw 2 0x1f77fd5 8 0x12e020131020a04]⟩,⟨2,0xc128cbd5a90,0x112011000011,[.raw 2 0x35f5ff5 10 0x1330201350132012d06]⟩,⟨2,0x12bbe89d9094,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩,⟨2,0x55aa777a740,0x100102111100,[.raw 2 0x37df55f 21 0x53505340a31052c0420021f021a02111911012b02]⟩,⟨2,0x4d56646eb8ac,0x1011012000011,[.raw 2 0x1d77ff5 21 0x12b02053505340a31052c0420021f021a02111911]⟩,⟨2,0x2c42ebf82a88,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0x99c2380d3ec,0x110101211001,[.raw 2 0x35ddd7d 10 0x131020a020006012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11927.length) := [(0x17a8a3ea08040,3,13),(0x2204601043238,3,15),(0xe18d63ada1b0,3,26),(0xa1f2ca472b60,3,33),(0x81d26f4b96a0,3,47),(0x78a5199aaab0,4,45),(0x9cc5d30f6528,12,13),(0xd1e30c7a3b10,12,33),(0x369472817c20,13,13),(0x367f078adb28,13,35),(0x4e14df3befec,13,45),(0x6a5dbfe72764,13,48),(0xc3133e517498,14,35),(0x15c08d5d55e4,14,49),(0x5fd73302ff20,14,53),(0x74a12b45f240,15,36),(0x17fd92312368,16,53),(0x608223e130ec,17,52),(0x576e33aa6970,18,35),(0x3e3b46257c8,18,52),(0x3e68dd1ed668,20,36),(0x1520cd383720,22,31),(0x356b25fa1a48,22,35),(0x21ded7b9946d8,22,36),(0x44c297fa99b8,22,49),(0x1fa34048eefc,22,52),(0x5d0cb6aefdb0,22,53),(0x1f42e9896670,24,24),(0x17fd92312368,24,43),(0xd350fd4388f8,24,45),(0x142b6af0a86c,24,47),(0xb221aaab1c0,24,51),(0xe0164efdf580,25,45),(0xc6a4492bd220,26,35),(0xc3c210f02fa8,26,45),(0xadf07c403c54,26,48),(0xdb5222d688,26,52),(0xe6481dc20a28,27,48),(0x149c4c25dfd0,29,48),(0x12229df3db2e8,29,49),(0x5d5e7746e1e0,29,53),(0x1915282d7e28,31,32),(0x2ffb246246d0,31,34),(0x1615ce75057c,31,47),(0x334be9e6c39c,31,50),(0x6779bd9b6028,32,32),(0x27d403ef08,32,40),(0x49819e7fc808,32,49),(0x5e61b6fb0114,32,51),(0x179fd9d3608c,33,33),(0xc5daeddff00,33,35),(0x6ecef6c3b660,33,45),(0x78a8bbb828c4,33,48),(0x647c819d4d6c,33,52),(0x81a532d558a0,35,35),(0x43712f39aec,36,40),(0x12392ec2edda0,36,43),(0x10408ab95f214,36,50),(0x4daa3823188,38,48),(0x2efbcc7779,40,40),(0x1d549d3b6d23c,43,51),(0xcc28c5866900,44,45),(0x84e405a6676a,44,51),(0x50892ba60932,45,47),(0xc20593c7ee52,45,49),(0x1b7085d581e84,45,53),(0x72b4be2fae69,47,47),(0x9b942f5db74,47,49),(0x1952a7817b7c,47,51),(0x1155b876c3a10,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11927 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11927

namespace W113Vega13.C00.N11930
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11930
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11930.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2dbf8854,0x1001010110120,[.raw 2 0x1f775df 10 0x12f0204040135020304]⟩,⟨2,0x39c1a8c6,0x1001010111120,[.raw 2 0x1f7755f 10 0x12f0204020306013502]⟩,⟨2,0x433eea46,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x48add1f8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013302]⟩,⟨2,0x6cc52580,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012d020204]⟩,⟨2,0xdf770d0,0x110101010021,[.raw 2 0x35dddfd 10 0x135020404012f020304]⟩,⟨2,0x23aa7bde,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x1dd40114,0x110101011021,[.raw 2 0x35ddd7d 10 0x1350204020306012f02]⟩,⟨2,0xce5b912e,0x1011012000011,[.raw 2 0x1d77ff5 17 0x12b0205340a310420021a0218020e0f0d]⟩,⟨2,0x15068680,0x110201000111,[.raw 2 0x35fdfd5 8 0x13202012d020704]⟩,⟨2,0x78f085f8,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0x3dc7a850,0x110101211000,[.raw 2 0x35ddd7f 8 0x131020a04012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11930.length) := [(0x24d0c5e1e,2,49),(0x156ba3720,3,13),(0x693a1806c,3,15),(0x2548e61f0,3,26),(0x3dbd9eb9c,3,33),(0x82b9c58,3,47),(0x6dd8782f8,4,48),(0x1216070cc4,7,10),(0x67bbf1c70,7,34),(0x3d2b1353e,7,51),(0x6588528bc,7,53),(0x3cf69780,7,54),(0x14bf305b0,11,33),(0x70e28b84,13,13),(0x2214ee50,13,14),(0xa5f982d8,13,43),(0x109b9131a,13,45),(0x553453c8,13,54),(0xa8311534,13,55),(0x4263cdf0,14,15),(0x1e7b6b8c,14,35),(0x5b4cfc88,14,47),(0xc59279b0,14,49),(0xe046a61e,14,52),(0x8a96479c,22,35),(0x2115510,22,44),(0x41d42c0e,22,52),(0x60242c94,24,24),(0xdcec2c96,24,43),(0x17ffb8fd0,24,45),(0x8bdd8e6c,24,47),(0xb6859b46,24,48),(0x247ecde5e,24,49),(0x142ed8eea,25,45),(0x5c5992bc,26,35),(0xf5a1636e,26,45),(0x264d45ec,26,47),(0xa627249a,26,48),(0xa5f982d8,26,54),(0x6de5537c,31,34),(0xc3bd0aa6,31,47),(0x96260a8e,31,53),(0xb78bb926,31,54),(0xbd27771c,32,32),(0xee53282c,32,49),(0x1192364e,32,51),(0x2265c00c6,32,53),(0x773813b0,33,45),(0x177b368c,33,49),(0xa4d05f62,33,52),(0xf74aef96,33,53),(0x3421f4902,35,47),(0x1bc8ca448,35,52),(0xa546cca6,35,54),(0x2443693c2,35,55),(0x2284e6f77,43,53),(0xbd9bf452,44,45),(0xb4721b1d,44,53),(0x12bdb2442,44,54),(0x3721f857c,45,49),(0x508f4e185,45,52),(0x1a4e6ccfb,47,52),(0x1353740c,49,54),(0x987c9e02e,49,55),(0xa9bdc2cb,52,52),(0x65b834ad,52,54),(0x23095838c,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11930 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11930

namespace W113Vega13.C00.N11931
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11931
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11931.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x585b31fa78,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x173575f9292,0x1001010111120,[.raw 2 0x1f7755f 10 0x12f0204020306013502]⟩,⟨2,0xde7f1aa3cf2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020404013302]⟩,⟨2,0x5de12d9c1d6,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013302]⟩,⟨2,0xb29b6ac72ce,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0203040135020404]⟩,⟨2,0x9b48683d1b4,0x111021000011,[.raw 2 0x357dff5 8 0x133020137020404]⟩,⟨2,0x9da4a20f3cc,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩,⟨2,0xcbd8afc8,0x111021010011,[.raw 2 0x357ddf5 8 0x133020404013702]⟩,⟨2,0x38755e92e56,0x110101010021,[.raw 2 0x35dddfd 10 0x135020404012f020304]⟩,⟨2,0x16c2acb471e,0x110101011021,[.raw 2 0x35ddd7d 10 0x1350204020306012f02]⟩,⟨2,0x4a9e6a060c4,0x1011012000011,[.raw 2 0x1d77ff5 17 0x12b0205340a310420021a0218020e0f0d]⟩,⟨2,0x2a98382766,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020133020204]⟩,⟨2,0x51677097aa8,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013202]⟩,⟨2,0x4956351e6a6,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0x51fef0a9ad6,0x110101210100,[.raw 2 0x35ddddf 23 0x5360533052f052c052b0620021d020f0f110130020304]⟩,⟨2,0xdb3ded7748,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x209c18abc22,0x110101211000,[.raw 2 0x35ddd7f 8 0x131020a04012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11931.length) := [(0x3ec1b0119a44,3,13),(0x594f65ba320,3,17),(0x2bf0645c1e,3,39),(0x42615734c6a,4,40),(0x743f41f2fb8,4,54),(0x1af2081f6548,12,33),(0x1110605acff8,13,13),(0x11935b580c,13,40),(0x3262e333fe46,13,45),(0x243d61ca8a9c,13,55),(0xb0ba79fc5b4,14,14),(0x4697a47f40e0,14,35),(0xdbb1f5cc96,14,47),(0xba8c090f1ea,14,49),(0x234f410c3e7a,14,55),(0x10169f4fd3cc,15,33),(0x1b863737c174,18,35),(0x8520d86f5ee,21,51),(0xb33e86a838,22,31),(0x434b615dda0,22,35),(0x46111e72900,22,51),(0x461c009fc6b4,22,55),(0xbc6e889795c,24,29),(0x11935b580c,24,40),(0xc41978da3c,24,41),(0x3f9d63257e94,24,45),(0x1dda7cc62b6c,24,48),(0x17518121e3d4,24,49),(0x1e306c5e5e24,24,53),(0x64fde82e787c,24,55),(0x8520d86f5ee,25,45),(0x9931f7d191c,26,26),(0x1d25cfd52a34,26,45),(0x14450a1b40aa,26,48),(0x28388e47917e,29,43),(0x1842b691d640,29,44),(0x1e6913747eb8,29,52),(0x1113754c0d8,31,35),(0x28d3317e0f2,32,38),(0x1c4a1ddf5d9e,32,45),(0xf2f6d122a22,32,53),(0x204549ff2a04,32,55),(0x702a0b60634,33,33),(0x1053787164a8,33,35),(0x1fd6fd60effc,33,45),(0xa9e61b3c4e6,33,52),(0x1b763eb992c,33,54),(0x1df6c23f27b8,33,55),(0x482d0691cc8,35,39),(0x1ee21ae4bf4,35,40),(0x184785b3cdd,38,51),(0x242105b037,39,51),(0x242105b037,40,51),(0x162bad77d0e1,44,45),(0x61d965a53ac,48,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t11931 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11931

namespace W113Vega13.C00.N11934
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11934
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11934.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7bdd3df7fda,0x11012000011,[.raw 2 0x3d77ff5 19 0x1380205340a310420021a0218020e1e0c0f0f]⟩,⟨2,0x64e260050f4,0x12011000011,[.raw 2 0x3df5ff5 10 0x13802012d020b020206]⟩,⟨2,0x1102397905ac,0x1001210111000,[.raw 2 0x1f7757f 21 0x538053105300a2d021f0418020f020d0f11013202]⟩,⟨2,0x4e00cecda32,0x1001010111120,[.raw 2 0x1f7755f 10 0x12f0204020306013502]⟩,⟨2,0x111b3407bb6,0x1001010110120,[.raw 2 0x1f775df 10 0x12f0204040135020304]⟩,⟨2,0x3df18d9661a,0x110101010021,[.raw 2 0x35dddfd 10 0x135020404012f020304]⟩,⟨2,0x4f511957a4c,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0203040135020404]⟩,⟨2,0x3df18d9661a,0x110201000111,[.raw 2 0x35fdfd5 21 0x132020538053105300a2d021f0418020f020d0f11]⟩,⟨2,0x107e5a72f952,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0xf792df92210,0x1011012000011,[.raw 2 0x1d77ff5 17 0x12b0205340a310420021a0218020e0f0d]⟩,⟨2,0x2ffafd4b0bc,0x100102111100,[.raw 2 0x37df55f 17 0x5340a310420021a0218020e0f0d012b02]⟩,⟨2,0x51f726c2a40,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013302]⟩,⟨2,0x3ea762ea8b6,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012d020204]⟩,⟨2,0x2cedb5bf200,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13002012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11934.length) := [(0x4270ed9c88bc,3,26),(0x1c1349866744,11,13),(0x4f6be6aca390,11,24),(0x3a2f4103c3fc,11,26),(0x3d02665403bc,12,33),(0x1027a5283600,13,13),(0xf4103d2c1c,13,14),(0x104feaa6918,13,40),(0x2cad42ad2b74,13,45),(0x5c8f05a5e24,13,48),(0x911d348739c,13,53),(0x621626544d6,13,54),(0x25e8be4f3c4,14,15),(0x1f1338c628,14,25),(0x787288b57fc,14,44),(0x135b7c3efe82,14,47),(0x17df2ccb5822,14,48),(0x2e19bce9d78a,14,49),(0x403fd3df2c8,15,15),(0x3fe17b290c0,15,20),(0xa69d7d4b68c,15,22),(0x4d8173c5594,15,24),(0x3aba601da70,15,31),(0xb0f617ebba,15,40),(0x201ce9f4c86c,15,53),(0x74ccd179b4a,15,54),(0x31e99cf0449a,15,55),(0x120c97a79aa8,15,56),(0x6f71f39dd44,17,35),(0x2af923d14d8,22,35),(0x2a7a83972764,22,36),(0xc0d1b9922a6,22,49),(0xe5861e248e4,22,52),(0x228c4f2f000,24,24),(0x1c4cace25f58,24,34),(0x54d070e7cfa8,24,45),(0x1a819e2a3caa,24,48),(0x19e6c2b09240,24,51),(0x4492ee7ccbe2,25,45),(0x237c53460f8,26,34),(0x949b2ece550,26,35),(0x4bce2be3c02,26,45),(0x497ed07cdf06,26,48),(0x112477f9e2d0,28,35),(0xf3b99ed8a62,29,44),(0x33703acef90e,29,49),(0x2f552b5a9cd6,29,52),(0x74ccd179b4a,29,56),(0x1be0e967f0d0,31,34),(0x1337181f810c,31,45),(0x71a88e8edf4,32,32),(0x2ac13d1fdf8c,32,35),(0x23da71b7fe84,32,49),(0x16111b297d6c,32,52),(0xbc2203986f4,33,33),(0x36dfa87bf660,33,35),(0xaf2dbdac022,33,45),(0xef4e1bf6302,33,53),(0x62499c383c48,34,44),(0x13f7a0991b4,35,39),(0xba841017c74,35,54),(0xc05a7e7d2a,41,56),(0x282628cfaa4b,44,45),(0x582fe51e6ce9,45,49),(0x49317de080bf,48,56),(0x346d6a9f50b8,53,56),(0x90ce94b880c3,56,56)]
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
theorem conclusion : AffineWireTree.Solves t11934 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11934

namespace W113Vega13.C00.N11935
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11935
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11935.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x12b0377c62b54,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013802]⟩,⟨2,0xb5ed3d0154a0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0x110062aa741dc,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x14665836c6d0a,0x1001210111000,[.raw 2 0x1f7757f 21 0x537053505310530052d0618020f020d0f11013202]⟩,⟨2,0x2edb0b728376,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802013302]⟩,⟨2,0xb1c8ac7ee0ac,0x110201000111,[.raw 2 0x35fdfd5 21 0x132020537053505310530052d0618020f020d0f11]⟩,⟨2,0x2d29b46570b52,0x1011012000011,[.raw 2 0x1d77ff5 17 0x12b0205340a310420021a0218020e0f0d]⟩,⟨2,0x142324003f4f8,0x110101010021,[.raw 2 0x35dddfd 12 0x13502040401380137012f06]⟩,⟨2,0x55fd6cb60b3a,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x12b34b24af78c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013302]⟩,⟨2,0x3d136b69f780,0x1001010111120,[.raw 2 0x1f7755f 12 0x1380137012f020408013502]⟩,⟨2,0x4ed0a36757ce,0x100102111100,[.raw 2 0x37df55f 17 0x5340a310420021a0218020e0f0d012b02]⟩,⟨2,0x283a30470f98a,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0x1331df299698,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012d020204]⟩,⟨2,0x81cf00d78302,0x1001010101120,[.raw 2 0x1f7775f 12 0x1380137012f060135020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11935.length) := [(0xbf9bda822a31a,2,48),(0x8b842db8f4128,2,49),(0x89e8c5fc5710e,2,52),(0xb6158e35ede9c,3,26),(0x12fc296b3fae0,3,33),(0x90699385144c,4,40),(0x1329d25dc88cb6,4,45),(0x3cb1e864ed93fc,4,53),(0xd4412365192a0,7,29),(0x7da8a168b7b30,7,45),(0x3d42ec86a8500,10,31),(0x18b1809f154d04,10,36),(0x11b2ab5f74c38a,10,49),(0x1fcd2bc3bf9d2,13,13),(0x25e9b1bd687a,13,40),(0x42334e9449284,13,45),(0x3ae6fd04d08e,13,54),(0x849e01bc723ea,13,55),(0x20bdf2f6e863a,13,56),(0x79c294a06280,14,15),(0x31f169541a3fc,14,35),(0x20707a6b58252,14,47),(0x8cfeaedb2010,14,49),(0x4ae9dc50cf6,14,52),(0x171e3b7c4e10a,14,54),(0x57157927d414,15,15),(0x2cbb917038f60,15,55),(0xa5b1d9906ac4,22,35),(0x9529328ee0158,22,36),(0x21966ec3dfc7a,22,49),(0xa1e7f2b87d3e,22,52),(0x113e0e928d10e,24,24),(0x3663846a02fc0,24,34),(0x1e87fe5347f8,24,40),(0x21c6e0bbb8004,24,45),(0x25a6a0afa7618,24,49),(0x94bd3e6456f14,24,51),(0x2fb47d6220738,24,54),(0x1b8f59fb2f0a8,25,45),(0x3eafb4cab97a,26,26),(0xcb1840b410094,26,35),(0x4d1f266d23104,26,45),(0x2d3deff13b9b0,26,56),(0xa01b45bc2c41c,27,35),(0x2e6cd830d365a,29,44),(0x2d9dfe8fce82a,29,49),(0x8c57182c2bd2c,29,52),(0x17c5486850790,32,32),(0x142cf18d024a,32,40),(0x2292cc329cdc,32,49),(0x5460199a07fc2,32,53),(0x1f86396c5393a,32,54),(0x206a33a7e440,33,33),(0x585e16053a8,33,36),(0x16db21b7a6746,33,53),(0x4531c4dc9e9b8,33,56),(0x72c7f36008a50,34,44),(0x163ea06da276d4,34,55),(0x1426830a7d16e,35,51),(0xd53d4ee87c845,44,45),(0x55dab3098eb88,45,49),(0xc78551590e6f8,53,55),(0xe631145c8718,55,55),(0xf8ddcd6f39c5b,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3bf0de428ed6c,![0,0,1,0,-1,0,-4,4,0,3,-2,-4,4]),(0x159ee960d2fe8,![3,3,0,-3,0,-1,-2,4,-3,0,0,2,2]),(0x302a5f22cf31a,![0,0,4,2,-3,0,-1,1,1,-3,3,1,-1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11935 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11935

namespace W113Vega13.C00.N11937
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11937
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11937.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x19388b74a6953ae,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x3746ec22bb64b2,0x1001010111120,[.raw 2 0x1f7755f 10 0x12f0204020306013502]⟩,⟨2,0x30ddf706f50356e,0x1011012000011,[.raw 2 0x1d77ff5 17 0x12b0205340a310420021a0218020e0f0d]⟩,⟨2,0x18b6cf6ff41463e,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020137020304]⟩,⟨2,0xe4a7fe6d645d18,0x110201000111,[.raw 2 0x35fdfd5 8 0x13202012d020704]⟩,⟨2,0x182d24da9759924,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013302]⟩,⟨2,0x5cb82c3e65366c,0x110101011021,[.raw 2 0x35ddd7d 10 0x1350204020306012f02]⟩,⟨2,0x77f1860efdd328,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013202]⟩,⟨2,0x64d0f34851ad3c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012d020204]⟩,⟨2,0xf0802fcde3cb8,0x110101211001,[.raw 2 0x35ddd7d 12 0x13801350131020a08012f02]⟩,⟨2,0x2a13dcc7710d130,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0xd560cc339d10e4,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x8e2b28cba89e08,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0203040135020404]⟩,⟨2,0x6625d80a065e78,0x1001010200110,[.raw 2 0x1f77fd7 12 0x12f02013801350131020a08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11937.length) := [(0x148b798c14db584e,2,48),(0x7dc81afa73f9208,2,53),(0x1466e99778f0faf4,3,33),(0x25944bf6276f3f74,3,55),(0x192a8cebcef7e13c,3,56),(0xb279349d0f6948,4,40),(0x1e10b84952ff604,4,43),(0x47f34b90292db50,4,48),(0x3768223f90b0ee92,4,53),(0x12c74c0151c0eec8,7,22),(0x63f5c086bb19260,7,29),(0x38cc41d905609a8,7,51),(0x4084b9bbe31b0d0,10,31),(0x947e1886485c6a8,10,49),(0x10eacd231fac296,12,56),(0x1df25faf1b18cc8,13,13),(0x3edef794a4e78a8,13,35),(0xfaa210dc98f6ae,13,43),(0x345fccdf9c6c64c,13,45),(0x217710828910694,13,54),(0xb8be8102f976a8,14,15),(0x396e80d5704af0,14,26),(0x1460d44672f3130,15,24),(0xaa519cc6b63708,15,54),(0x1b8535eb2098d14,15,56),(0x23b1d38a22b3bf0,22,31),(0x4988b4308a3b538,22,35),(0x20bc21ca5c271f8,22,36),(0x2f27dc4cc449bd0,22,52),(0x904d3684ad71fc,23,54),(0x1061b560a314274,24,24),(0x52a08d89f4be0,24,40),(0x60bf87a4b22e26c,24,45),(0x103d888e4e1e660,24,48),(0x5bf57ca75fb0c1e,24,54),(0x5cdb9faac6902a6,24,55),(0xbb66661aad1e7c,25,29),(0x1345fdc2a079180,25,43),(0x3f66e0e16c44abe,25,45),(0x152e8dae2ff952,25,54),(0x2252c5ecaf43694,26,35),(0xd8044d8b08baf0,26,43),(0x5265ccd67713330,26,45),(0x2bb58b14deee638,29,35),(0xa16490009fd13e,29,43),(0x92a2d2a3547265a,29,49),(0x7585c54385960bc,29,52),(0x2bf3566932e0554,32,32),(0x34115b0c7832030,32,34),(0x91da3ccf7aaafd0,32,53),(0x17c5b54f230439e,32,54),(0x256103f15f14b42,32,55),(0x4b254db7db6f06c,33,35),(0x3ea3327b509224,33,52),(0x6b711c0b201c1a,33,54),(0xf6a0f48278065e,33,55),(0x3cf1c70bd0d2600,35,35),(0x4a88f763a63d03e,35,56),(0x3ac9ebe719e380,38,54),(0x13ef375891870bd,43,43),(0x2057c00f52f1556,43,51),(0x35defee852dc55c,44,45),(0x11399e36ac4cec,44,54),(0x2e94c4473947fab,45,49),(0x6beb01bf7a9bf5e,45,56),(0x4178253c41c8823,47,48),(0x5a0420d71cf6b13,48,56),(0x8bf42e7bc25481b,49,54),(0x9b2a24a7d04c2b8,49,56),(0x11672bee32c1e200,52,55),(0x859ba9b310d6ae0,54,55),(0x2a9f0a002c3a192,54,56),(0x2adbf66bcbb80ae,55,55),(0x114303b0cb790f8f,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1e290afa97833b8,![0,0,0,1,-2,-1,1,-1,2,-3,4,0,-1]),(0x14a442a6d285a60,![0,4,1,2,0,-1,-4,0,0,-2,0,2,2]),(0x128978c1bff5a38,![2,-2,-2,0,2,-2,-1,4,1,0,2,0,1])]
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
theorem conclusion : AffineWireTree.Solves t11937 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11937

namespace W113Vega13.C00.N11938
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11938
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11938.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1268233cd,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x80b665ae,0x1001010111120,[.raw 2 0x1f7755f 21 0xa380536052f04200a1a0418020d0a0c1411013502]⟩,⟨2,0x481c36d3,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f0203040135020404]⟩,⟨2,0xf3433985,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012d020204]⟩,⟨2,0x194ef3301,0x1011012000011,[.raw 2 0x1d77ff5 17 0x12b0205340a310420021a0218020e0f0d]⟩,⟨2,0x7051fed,0x110101010120,[.raw 2 0x35ddddf 12 0x13802040202060130020304]⟩,⟨2,0x1076e1c8b,0x110201000111,[.raw 2 0x35fdfd5 8 0x13202012d020704]⟩,⟨2,0x791eb521,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013302]⟩,⟨2,0x44ffe9db,0x1001210111000,[.raw 2 0x1f7757f 8 0x12d020704013202]⟩,⟨2,0x5cdc29c,0x110101011120,[.raw 2 0x35ddd5f 23 0xa380536052f08210420021a0418020d0a0c1413013002]⟩,⟨2,0x2041bb83f,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013002]⟩,⟨2,0xc2449f9,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020133020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11938.length) := [(0x18ee6c6383,2,48),(0x250c61be4a,2,55),(0x19b9c0c993,2,56),(0xdb3cbbb3a,3,3),(0x311dbafce,3,13),(0x1a99ef6ec,3,14),(0x2e233ce78,3,15),(0x3bd2855bc,3,24),(0x802debcb4,3,26),(0xda7653e7a,3,33),(0x263becf79b,3,55),(0xd43372e31,4,45),(0x7b5a33f56,4,48),(0x1937089a85,4,53),(0x53b941d4a,7,22),(0xa39fe6e4a,10,31),(0x19a323a16,13,13),(0x1067831e,13,40),(0x11adfb3ec,13,43),(0x264aa5454,13,45),(0x1214075f5,13,49),(0x11585366a,13,51),(0x19a1bcdee,13,54),(0xe24c8ff0,14,15),(0x20d983b18,14,35),(0x3cb571dd,14,49),(0x109a1a04,15,24),(0x8ff7ddf4,21,35),(0x9c071934,22,24),(0x1f8e12388,22,31),(0x1af93000c,22,35),(0xcb009bc0,24,24),(0x3849af4c0,24,35),(0x5cece45,24,38),(0x20616298,24,40),(0x35303e1e2,24,45),(0x32982a0d8,24,54),(0xa96283e8,24,55),(0x4c0501f99,25,45),(0x71a284760,26,35),(0x162dba2e6,26,55),(0x3b97a7ecc,29,35),(0x1d9a5e79c,29,44),(0x2e5837691,29,49),(0x32982a0d8,29,52),(0xf9052400,32,32),(0x320f1d33,32,40),(0x5dd5d8f8,32,45),(0x32982a0d8,32,54),(0x162dba2e6,32,55),(0x1b9f73923,32,56),(0x2240044e,33,35),(0x72f310e8,33,52),(0xd2e3c4f2,33,55),(0x5954448ce,35,45)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b9926f48,![0,0,0,1,0,0,4,-4,0,-4,4,4,-4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11938 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11938

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve11938 : AffineWireTree.Solves t11938 goal := N11938.conclusion
theorem solve11937 : AffineWireTree.Solves t11937 goal := N11937.conclusion
theorem solve11936 : AffineWireTree.Solves t11936 goal := AffineWireTree.combine t11936 l11936 goal solve11937 solve11938
theorem solve11935 : AffineWireTree.Solves t11935 goal := N11935.conclusion
theorem solve11934 : AffineWireTree.Solves t11934 goal := N11934.conclusion
theorem solve11933 : AffineWireTree.Solves t11933 goal := AffineWireTree.combine t11933 l11933 goal solve11934 solve11935
theorem solve11932 : AffineWireTree.Solves t11932 goal := AffineWireTree.combine t11932 l11932 goal solve11933 solve11936
theorem solve11931 : AffineWireTree.Solves t11931 goal := N11931.conclusion
theorem solve11930 : AffineWireTree.Solves t11930 goal := N11930.conclusion
theorem solve11929 : AffineWireTree.Solves t11929 goal := AffineWireTree.combine t11929 l11929 goal solve11930 solve11931
theorem solve11928 : AffineWireTree.Solves t11928 goal := AffineWireTree.combine t11928 l11928 goal solve11929 solve11932
theorem solve11927 : AffineWireTree.Solves t11927 goal := N11927.conclusion
theorem solve11926 : AffineWireTree.Solves t11926 goal := AffineWireTree.combine t11926 l11926 goal solve11927 solve11928
theorem solve11925 : AffineWireTree.Solves t11925 goal := N11925.conclusion
theorem solve11924 : AffineWireTree.Solves t11924 goal := N11924.conclusion
theorem solve11923 : AffineWireTree.Solves t11923 goal := AffineWireTree.combine t11923 l11923 goal solve11924 solve11925
theorem solve11922 : AffineWireTree.Solves t11922 goal := N11922.conclusion
theorem solve11921 : AffineWireTree.Solves t11921 goal := AffineWireTree.combine t11921 l11921 goal solve11922 solve11923
theorem solve11920 : AffineWireTree.Solves t11920 goal := N11920.conclusion
theorem solve11919 : AffineWireTree.Solves t11919 goal := N11919.conclusion
theorem solve11918 : AffineWireTree.Solves t11918 goal := N11918.conclusion
theorem solve11917 : AffineWireTree.Solves t11917 goal := AffineWireTree.combine t11917 l11917 goal solve11918 solve11919
theorem solve11916 : AffineWireTree.Solves t11916 goal := AffineWireTree.combine t11916 l11916 goal solve11917 solve11920
theorem solve11915 : AffineWireTree.Solves t11915 goal := AffineWireTree.combine t11915 l11915 goal solve11916 solve11921
theorem solve11914 : AffineWireTree.Solves t11914 goal := N11914.conclusion
theorem solve11913 : AffineWireTree.Solves t11913 goal := AffineWireTree.combine t11913 l11913 goal solve11914 solve11915
theorem solve11912 : AffineWireTree.Solves t11912 goal := N11912.conclusion
theorem solve11911 : AffineWireTree.Solves t11911 goal := N11911.conclusion
theorem solve11910 : AffineWireTree.Solves t11910 goal := AffineWireTree.combine t11910 l11910 goal solve11911 solve11912
theorem solve11909 : AffineWireTree.Solves t11909 goal := AffineWireTree.combine t11909 l11909 goal solve11910 solve11913
theorem solve11908 : AffineWireTree.Solves t11908 goal := AffineWireTree.combine t11908 l11908 goal solve11909 solve11926
theorem solve11907 : AffineWireTree.Solves t11907 goal := N11907.conclusion
theorem solve11906 : AffineWireTree.Solves t11906 goal := N11906.conclusion
theorem solve11905 : AffineWireTree.Solves t11905 goal := AffineWireTree.combine t11905 l11905 goal solve11906 solve11907
theorem solve11904 : AffineWireTree.Solves t11904 goal := N11904.conclusion
theorem solve11903 : AffineWireTree.Solves t11903 goal := N11903.conclusion
theorem solve11902 : AffineWireTree.Solves t11902 goal := AffineWireTree.combine t11902 l11902 goal solve11903 solve11904
theorem solve11901 : AffineWireTree.Solves t11901 goal := AffineWireTree.combine t11901 l11901 goal solve11902 solve11905
theorem solve11900 : AffineWireTree.Solves t11900 goal := AffineWireTree.combine t11900 l11900 goal solve11901 solve11908
theorem solve11899 : AffineWireTree.Solves t11899 goal := N11899.conclusion
theorem solve11898 : AffineWireTree.Solves t11898 goal := N11898.conclusion
theorem solve11897 : AffineWireTree.Solves t11897 goal := N11897.conclusion
theorem solve11896 : AffineWireTree.Solves t11896 goal := AffineWireTree.combine t11896 l11896 goal solve11897 solve11898
theorem solve11895 : AffineWireTree.Solves t11895 goal := AffineWireTree.combine t11895 l11895 goal solve11896 solve11899
theorem solve11894 : AffineWireTree.Solves t11894 goal := AffineWireTree.combine t11894 l11894 goal solve11895 solve11900
theorem solve11893 : AffineWireTree.Solves t11893 goal := N11893.conclusion
theorem solve11892 : AffineWireTree.Solves t11892 goal := N11892.conclusion
theorem solve11891 : AffineWireTree.Solves t11891 goal := N11891.conclusion
theorem solve11890 : AffineWireTree.Solves t11890 goal := AffineWireTree.combine t11890 l11890 goal solve11891 solve11892
theorem solve11889 : AffineWireTree.Solves t11889 goal := AffineWireTree.combine t11889 l11889 goal solve11890 solve11893
theorem solve11888 : AffineWireTree.Solves t11888 goal := N11888.conclusion
theorem solve11887 : AffineWireTree.Solves t11887 goal := AffineWireTree.combine t11887 l11887 goal solve11888 solve11889
theorem solve11886 : AffineWireTree.Solves t11886 goal := N11886.conclusion
theorem solve11885 : AffineWireTree.Solves t11885 goal := N11885.conclusion
theorem solve11884 : AffineWireTree.Solves t11884 goal := N11884.conclusion
theorem solve11883 : AffineWireTree.Solves t11883 goal := N11883.conclusion
theorem solve11882 : AffineWireTree.Solves t11882 goal := AffineWireTree.combine t11882 l11882 goal solve11883 solve11884
theorem solve11881 : AffineWireTree.Solves t11881 goal := AffineWireTree.combine t11881 l11881 goal solve11882 solve11885
theorem solve11880 : AffineWireTree.Solves t11880 goal := AffineWireTree.combine t11880 l11880 goal solve11881 solve11886
theorem solve11879 : AffineWireTree.Solves t11879 goal := AffineWireTree.combine t11879 l11879 goal solve11880 solve11887
theorem solve11878 : AffineWireTree.Solves t11878 goal := N11878.conclusion
theorem solve11877 : AffineWireTree.Solves t11877 goal := N11877.conclusion
theorem solve11876 : AffineWireTree.Solves t11876 goal := N11876.conclusion
theorem solve11875 : AffineWireTree.Solves t11875 goal := N11875.conclusion
theorem solve11874 : AffineWireTree.Solves t11874 goal := N11874.conclusion
theorem solve11873 : AffineWireTree.Solves t11873 goal := AffineWireTree.combine t11873 l11873 goal solve11874 solve11875
theorem solve11872 : AffineWireTree.Solves t11872 goal := AffineWireTree.combine t11872 l11872 goal solve11873 solve11876
theorem solve11871 : AffineWireTree.Solves t11871 goal := AffineWireTree.combine t11871 l11871 goal solve11872 solve11877
theorem solve11870 : AffineWireTree.Solves t11870 goal := N11870.conclusion
theorem solve11869 : AffineWireTree.Solves t11869 goal := N11869.conclusion
theorem solve11868 : AffineWireTree.Solves t11868 goal := AffineWireTree.combine t11868 l11868 goal solve11869 solve11870
theorem solve11867 : AffineWireTree.Solves t11867 goal := AffineWireTree.combine t11867 l11867 goal solve11868 solve11871
theorem solve11866 : AffineWireTree.Solves t11866 goal := AffineWireTree.combine t11866 l11866 goal solve11867 solve11878
theorem solve11865 : AffineWireTree.Solves t11865 goal := N11865.conclusion
theorem solve11864 : AffineWireTree.Solves t11864 goal := N11864.conclusion
theorem solve11863 : AffineWireTree.Solves t11863 goal := N11863.conclusion
theorem solve11862 : AffineWireTree.Solves t11862 goal := AffineWireTree.combine t11862 l11862 goal solve11863 solve11864
theorem solve11861 : AffineWireTree.Solves t11861 goal := AffineWireTree.combine t11861 l11861 goal solve11862 solve11865
theorem solve11860 : AffineWireTree.Solves t11860 goal := AffineWireTree.combine t11860 l11860 goal solve11861 solve11866
theorem solve11859 : AffineWireTree.Solves t11859 goal := N11859.conclusion
theorem solve11858 : AffineWireTree.Solves t11858 goal := AffineWireTree.combine t11858 l11858 goal solve11859 solve11860
theorem solve11857 : AffineWireTree.Solves t11857 goal := AffineWireTree.combine t11857 l11857 goal solve11858 solve11879
theorem solve11856 : AffineWireTree.Solves t11856 goal := AffineWireTree.combine t11856 l11856 goal solve11857 solve11894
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
    have v11856 : Valid t11856 x := by
      refine push_valid 38 t11796 ⟨negLinear l11796, true⟩ x v11796 ?_
      change 0 < evalLinear (negLinear l11796) x
      rw [evalLinear_neg, e11796]
      exact neg_pos.mpr (hneg 3420 (by decide))
    exact solve11856 x (fun j => hw.nonneg _) (weights_mass w hw) v11856
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
