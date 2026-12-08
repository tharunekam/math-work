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
def t11939 := AffineClosure.negative t11795 l11795
def l11939 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12021 := AffineClosure.negative t11939 l11939
def l12021 : Linear 13 := ![-1,-1,-1,-1,1,1,1,1,-1,1,-1,-1,1]
def t12022 := AffineClosure.positive t12021 l12021
def l12022 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t12023 := AffineClosure.positive t12022 l12022
def l12023 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t12024 := AffineClosure.positive t12023 l12023
def t12025 := AffineClosure.negative t12023 l12023
def t12026 := AffineClosure.negative t12022 l12022
def l12026 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t12027 := AffineClosure.positive t12026 l12026
def l12027 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t12028 := AffineClosure.positive t12027 l12027
def t12029 := AffineClosure.negative t12027 l12027
def l12029 : Linear 13 := ![-1,1,1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t12030 := AffineClosure.positive t12029 l12029
def l12030 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t12031 := AffineClosure.positive t12030 l12030
def l12031 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t12032 := AffineClosure.positive t12031 l12031
def t12033 := AffineClosure.negative t12031 l12031
def t12034 := AffineClosure.negative t12030 l12030
def t12035 := AffineClosure.negative t12029 l12029
def l12035 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t12036 := AffineClosure.positive t12035 l12035
def l12036 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t12037 := AffineClosure.positive t12036 l12036
def t12038 := AffineClosure.negative t12036 l12036
def t12039 := AffineClosure.negative t12035 l12035
def t12040 := AffineClosure.negative t12026 l12026
def l12040 : Linear 13 := ![-1,1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t12041 := AffineClosure.positive t12040 l12040
def l12041 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t12042 := AffineClosure.positive t12041 l12041
def t12043 := AffineClosure.negative t12041 l12041
def l12043 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t12044 := AffineClosure.positive t12043 l12043
def l12044 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t12045 := AffineClosure.positive t12044 l12044
def l12045 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t12046 := AffineClosure.positive t12045 l12045
def t12047 := AffineClosure.negative t12045 l12045
def t12048 := AffineClosure.negative t12044 l12044
def t12049 := AffineClosure.negative t12043 l12043
def l12049 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,1,-1,-1]
def t12050 := AffineClosure.positive t12049 l12049
def t12051 := AffineClosure.negative t12049 l12049
def t12052 := AffineClosure.negative t12040 l12040
def t12053 := AffineClosure.negative t12021 l12021
def l12053 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t12054 := AffineClosure.positive t12053 l12053
def l12054 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t12055 := AffineClosure.positive t12054 l12054
def l12055 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,1,-1]
def t12056 := AffineClosure.positive t12055 l12055
def l12056 : Linear 13 := ![-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12057 := AffineClosure.positive t12056 l12056
def t12058 := AffineClosure.negative t12056 l12056
def t12059 := AffineClosure.negative t12055 l12055
def t12060 := AffineClosure.negative t12054 l12054
def l12060 : Linear 13 := ![-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12061 := AffineClosure.positive t12060 l12060
def l12061 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,1,-1,1,1]
def t12062 := AffineClosure.positive t12061 l12061
def l12062 : Linear 13 := ![1,1,1,1,1,-1,-1,-1,-1,1,1,-1,1]
def t12063 := AffineClosure.positive t12062 l12062
def l12063 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t12064 := AffineClosure.positive t12063 l12063
def t12065 := AffineClosure.negative t12063 l12063
def l12065 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t12066 := AffineClosure.positive t12065 l12065
def t12067 := AffineClosure.negative t12065 l12065
def t12068 := AffineClosure.negative t12062 l12062
def t12069 := AffineClosure.negative t12061 l12061
def l12069 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t12070 := AffineClosure.positive t12069 l12069
def l12070 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t12071 := AffineClosure.positive t12070 l12070
def t12072 := AffineClosure.negative t12070 l12070
def t12073 := AffineClosure.negative t12069 l12069
def t12074 := AffineClosure.negative t12060 l12060
def t12075 := AffineClosure.negative t12053 l12053
def l12075 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t12076 := AffineClosure.positive t12075 l12075
def l12076 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t12077 := AffineClosure.positive t12076 l12076
def t12078 := AffineClosure.negative t12076 l12076
def l12078 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t12079 := AffineClosure.positive t12078 l12078
def l12079 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t12080 := AffineClosure.positive t12079 l12079
def l12080 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t12081 := AffineClosure.positive t12080 l12080
def t12082 := AffineClosure.negative t12080 l12080
def l12082 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,1,-1,1]
def t12083 := AffineClosure.positive t12082 l12082
def t12084 := AffineClosure.negative t12082 l12082
def t12085 := AffineClosure.negative t12079 l12079
def t12086 := AffineClosure.negative t12078 l12078
def l12086 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,-1,1,1,-1]
def t12087 := AffineClosure.positive t12086 l12086
def l12087 : Linear 13 := ![-1,1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t12088 := AffineClosure.positive t12087 l12087
def l12088 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t12089 := AffineClosure.positive t12088 l12088
def t12090 := AffineClosure.negative t12088 l12088
def t12091 := AffineClosure.negative t12087 l12087
def t12092 := AffineClosure.negative t12086 l12086
def l12092 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t12093 := AffineClosure.positive t12092 l12092
def t12094 := AffineClosure.negative t12092 l12092
def l12094 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t12095 := AffineClosure.positive t12094 l12094
def t12096 := AffineClosure.negative t12094 l12094
def t12097 := AffineClosure.negative t12075 l12075
def l12097 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t12098 := AffineClosure.positive t12097 l12097
def l12098 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,1,-1]
def t12099 := AffineClosure.positive t12098 l12098
def l12099 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t12100 := AffineClosure.positive t12099 l12099
def t12101 := AffineClosure.negative t12099 l12099
def t12102 := AffineClosure.negative t12098 l12098
def t12103 := AffineClosure.negative t12097 l12097
end W113Vega13.C00

namespace W113Vega13.C00.N12024
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12024.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1122a471e08,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x9cdbb71718,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0xb3b962c254,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x793c69e3e8,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x45dfa24ac,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x4b7fec7974,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x36ba4bd836,0x1001210111000,[.raw 2 0x1f7757f 10 0x12d0207040130020204]⟩,⟨2,0x9885c3d2,0x110201000111,[.raw 2 0x35fdfd5 10 0x130020204012d020704]⟩,⟨2,0x1b61206c38,0x110211000111,[.raw 2 0x35f5fd5 10 0x1300207020206012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12024.length) := [(0x734f8f7f4fc,3,13),(0x293eea5745c,3,15),(0xa2fb0338bc,3,17),(0x21e4db5e0b0,3,25),(0x367fdf3f60c,3,33),(0xc5dd445d6,3,38),(0x17e67eda1b6,3,45),(0x2a401d14cd0,3,50),(0xd423f26fd84,4,45),(0x2beb6dfa486,4,48),(0xd2c0e897104,7,10),(0x468190f638,7,15),(0xff3af46e30,7,34),(0x2cdd85a5282,9,49),(0xa609755148,11,13),(0x793e10fdf8,11,29),(0x2087825ee0,11,32),(0x1b51f07445c,11,33),(0x7dba7c4984,13,13),(0x6a0a905283c,13,35),(0x42c824e9dc,13,45),(0x6fac380d44,14,14),(0x6b0c5d2736,14,49),(0x55fd4882dc,14,50),(0x47e7b926,14,51),(0xa25b334c0,16,32),(0x2ceb16c1d8,16,51),(0xafbdcc4b2,17,49),(0x2653f34abc4,18,35),(0xde36ff6fe4,21,35),(0x5c0372d6fc,22,31),(0x1596d9c9934,22,35),(0x974becc380,24,31),(0x11af1b012e,24,38),(0x20761196e,24,39),(0x1ad9b39c0,24,40),(0x2438ea25cd2,24,45),(0x8c452d7fe,24,47),(0x44f131057a,24,48),(0x8723223684,24,49),(0x195e4003e0,24,50),(0x174c50c3682,26,48),(0x195e4003e0,26,50),(0xe19e9cad8,27,31),(0x47c28a7e06,27,49),(0x27403f42ae4,29,48),(0x1d94ec681c0,29,49),(0x1d16bea9550,30,35),(0x28a8570d98,31,31),(0xc401f42610,31,32),(0x5c22309598,31,51),(0x5c5f316bc,32,39),(0x6c9b8359c,32,40),(0x18cba402872,32,45),(0xa9b2fd3c3c,32,46),(0x2399df12b1e,32,48),(0x935c62d5a,32,49),(0x3cc3f60197c,33,35),(0x82a79c4382,33,45),(0x47739e5c00e,33,48),(0x16670e96ce,35,39),(0x79eba615c,35,40),(0xba43b7680,35,41),(0x4e514987f8,35,42),(0x56d02f955,38,49),(0xdfcd31805,39,44),(0xd4e479bb7,39,51),(0x3cf5d30ae,40,51),(0x3696b6ca66,44,44),(0x107d94e2212,44,50),(0x3696b6ca66,49,49),(0xf8eece6525,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12024 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12024

namespace W113Vega13.C00.N12025
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12025
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12025.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x9bad3ac7,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x3987f6c0,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x376e2ffd,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x113fd219,0x1001210111000,[.raw 2 0x1f7757f 10 0x12d0207040130020204]⟩,⟨2,0x2316cdda,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x5ff36b50,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x2966cdc,0x110201000111,[.raw 2 0x35fdfd5 10 0x130020204012d020704]⟩,⟨2,0xb0f3ea7,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12025.length) := [(0xcf0204c,1,14),(0x891bc72a,2,14),(0xe80b771c,2,50),(0x464835528,3,13),(0x158fc69f4,3,15),(0xcb9c4e12,3,26),(0xcf0204c,3,28),(0x42bcb1d6,3,29),(0x20b6c0fcc,3,33),(0xe80b771c,3,45),(0x2ec7cb2,4,39),(0x437b320,4,40),(0x573c8463c,4,45),(0x23c0e5e82,4,48),(0x218d4b8ee,7,10),(0x930b44c2,7,13),(0x2dda533b,9,49),(0x8019bd12,11,33),(0x3e86827c,13,13),(0x66397c7a,13,34),(0x2a1b3af8a,13,35),(0x1b1cf0f5,13,45),(0x374c3943,13,51),(0x427d450a,14,14),(0x3cb5b4e,14,26),(0xf07841a,14,33),(0x1c071c20,14,35),(0x66397c7a,14,49),(0xa4e5431e,18,35),(0xc6e56b2e,19,35),(0x66397c7a,21,35),(0x46d2f2e4,22,31),(0x378430fa,22,32),(0x96f8bf4c,22,35),(0x5951b608,24,24),(0x152353,24,38),(0xb32b8ab,24,39),(0x543dfc62,24,45),(0x117f408b3,24,47),(0x66397c7a,24,49),(0x6e987286,24,51),(0x847c2c,26,39),(0x92113603,26,48),(0xaf720542,29,48),(0xa6465b03,29,49),(0x374c3943,29,51),(0x667d52b0,30,35),(0x99d1191c,31,32),(0x5e7d0e7,32,39),(0x56354bb,32,40),(0xcf7b5f8c,32,45),(0x86b34643,32,46),(0x7bc69e83,32,48),(0x8aca7a71,32,51),(0xaaeae16a,33,35),(0x543dfc62,33,45),(0x207556262,33,48),(0xa84eb9f4,33,51),(0x4f2619d,35,39),(0x19d48023,35,42)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t12025 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12025

namespace W113Vega13.C00.N12028
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12028
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12028.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x33279,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2d8ff,0x1001210111000,[.raw 2 0x1f7757f 10 0x12d0207040130020204]⟩,⟨2,0x2f1ee,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,66950,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x19675,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,3363,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12d0201300207020206]⟩,⟨2,60845,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2ae10,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12028.length) := [(4888,0,0),(9675,0,1),(10236,0,2),(10029,0,3),(10444,0,4),(10034,0,5),(9719,0,6),(9968,0,7),(9945,0,8),(10176,0,9),(9552,0,10),(10053,0,11),(9963,0,12),(66203,0,16),(4699,1,1),(10340,1,2),(10245,1,3),(10843,1,4),(10151,1,5),(9547,1,6),(9904,1,7),(9909,1,8),(10301,1,9),(9334,1,10),(10127,1,11),(9893,1,12),(4738,2,2),(9948,2,3),(9292,2,4),(9859,2,5),(10342,2,6),(9922,2,7),(9977,2,8),(9667,2,9),(10615,2,10),(9853,2,11),(9888,2,12),(36136,2,16),(0x32255,2,35),(4807,3,3),(9566,3,4),(9862,3,5),(10080,3,6),(10088,3,7),(10008,3,8),(9893,3,9),(0x56f032,3,10),(9882,3,11),(10084,3,12),(69612,3,15),(0x3e904,3,22),(0xd1106,3,33),(0x238d23,3,45),(0x244dd,3,47),(4272,4,4),(9670,4,5),(10658,4,6),(10054,4,7),(10023,4,8),(9442,4,9),(11036,4,10),(9690,4,11),(10020,4,12),(0x8c9bf,4,48),(4954,5,5),(10084,5,6),(9990,5,7),(9996,5,8),(9852,5,9),(10148,5,10),(9903,5,11),(10000,5,12),(4792,6,6),(9946,6,7),(9941,6,8),(10235,6,9),(9402,6,10),(10097,6,11),(9965,6,12),(4931,7,7),(9956,7,8),(9931,7,9),(9981,7,10),(9965,7,11),(9874,7,12),(4986,8,8),(9969,8,9),(9929,8,10),(9977,8,11),(9956,8,12),(4869,9,9),(10376,9,10),(9852,9,11),(9954,9,12),(4515,10,10),(0x4a504,10,11),(9983,10,12),(0x72a6a,10,31),(0x6845f7,10,36),(2432,10,52),(4963,11,11),(9957,11,12),(0x2c52a,11,22),(4929,12,12),(0x7a94f,12,46),(0x4dfcb,12,52),(79755,14,26),(0x7cd22,14,34),(0x19718,14,35),(0x71263,14,36),(0x71669,14,49),(4407,15,18),(22927,15,24),(78360,15,31),(0x1a693,15,35),(0x5ec12,15,45),(0x32e37,15,46),(0x56be6,15,51),(0x539e4,16,35),(72711,16,36),(80143,16,47),(85973,17,35),(0x20117,17,52),(25145,18,52),(0x4ab58,19,52),(0x296df,21,52),(0x3df4e,22,35),(0xe777c,22,36),(0x5d255,22,49),(0x2717e,22,52),(0xb3f51,24,45),(0x1f766,26,45),(80649,27,35),(0x5d7dd,28,35),(0x5e9f2,29,35),(0x396f7,31,45),(1513,32,32),(0x77b06,32,36),(0x7edef,32,44),(87981,32,45),(0x3e1bf,32,52),(0x163bbb,33,35),(0xef734,33,48),(0x3d821,33,52),(0x4ab664,34,35),(20761,34,39),(0x15cb60,34,43),(0x1730c1,34,48),(0xf3241,34,49),(0x423ca,34,51),(784,35,42),(0x372544,36,45),(0x13ab18,36,48),(0x54857,36,52),(9196,40,43),(0x13149d,43,49),(0x7547e,43,50),(0x58ba0,43,52),(0x96426,44,45),(0x1dd0d,45,47),(0x1de7d4,45,49),(0x16a665,45,52),(0x3286e,47,48),(0x2ec01,48,48),(0x24438,48,51),(0x8a746,48,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(69933,![1,0,-4,0,2,-1,-3,4,-1,0,2,3,3]),(46218,![1,3,2,3,1,-1,1,-2,-1,-3,-2,0,4]),(824,![12,27,-14,-19,-40,-10,17,6,2,-12,25,-8,6]),(27247,![4,0,1,2,1,-1,0,-1,-1,-2,-1,0,4]),(1302,![5,-9,25,0,7,17,10,-31,17,-23,-12,-15,-40]),(74,![16,12,-33,18,-28,-1,22,-11,-1,-19,40,-4,-13])]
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
theorem conclusion : AffineWireTree.Solves t12028 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12028

namespace W113Vega13.C00.N12032
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12032.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x9b632c9,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0xf4ecf66,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x638adac,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0xe4fbe5f,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x383f435,0x1001210111000,[.raw 2 0x1f7757f 10 0x12d0207040130020204]⟩,⟨2,0x7fdd785,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x28b900d,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12032.length) := [(0xc85cf,0,0),(0x1910bd,0,1),(0x190b5e,0,2),(0x191476,0,3),(0x190903,0,4),(0x190d80,0,5),(0x190639,0,6),(0x1907e0,0,7),(0x190d69,0,8),(0x190824,0,9),(0x190da9,0,10),(0x190883,0,11),(0x190903,0,12),(0xc6963d1f,0,35),(0x2128f75c,0,48),(0x401faf5a,0,49),(0x31f2c4a9,0,55),(0xc87d8,1,1),(0x1908c5,1,2),(0x19100f,1,3),(0x19100a,1,4),(0x1909d7,1,5),(0x190834,1,6),(0x1908b3,1,7),(0x190a04,1,8),(0x190b1b,1,9),(0x190ae6,1,10),(0x190dc4,1,11),(0x190f74,1,12),(0xc86c6,2,2),(0x190772,2,3),(0x190df3,2,4),(0x1909fd,2,5),(0x1910d5,2,6),(0x1908a8,2,7),(0x190a64,2,8),(0x190e1c,2,9),(0x190745,2,10),(0x190d41,2,11),(0x190b3c,2,12),(0xc81b9,3,3),(0x19115b,3,4),(0x1903c2,3,5),(0x190e25,3,6),(0x190da6,3,7),(0x1903c3,3,8),(0x191354,3,9),(0x190727,3,10),(0x19105b,3,11),(0x1913c8,3,12),(0x3873093e,3,45),(0xd154744d,3,47),(0xeb8ea481,3,53),(0xc8460,4,4),(0x190d8e,4,5),(0x1908cc,4,6),(0x1909a5,4,7),(0x190d17,4,8),(0x190787,4,9),(0x190c86,4,10),(0x1bb32218,4,11),(0x190a73,4,12),(0xe47999e,4,45),(0xb035d3c,4,48),(0xc8456,5,5),(0x190ea4,5,6),(0x190e72,5,7),(0x1908aa,5,8),(0x190efc,5,9),(0x190a02,5,10),(0x190e5d,5,11),(0x190e4c,5,12),(0xc86fb,6,6),(0x190831,6,7),(0x190ebd,6,8),(0x19085b,6,9),(0x190a92,6,10),(0x190912,6,11),(0x19070d,6,12),(0xc8654,7,7),(0x190ea1,7,8),(0x190b56,7,9),(0x190e53,7,10),(0x19086b,7,11),(0xa1a128d,7,12),(0x33f919da,7,45),(0xc8457,8,8),(0x190e95,8,9),(0x190a35,8,10),(0x190e5e,8,11),(0x190e4d,8,12),(0xc8316,9,9),(0x190e85,9,10),(0x19081f,9,11),(0x1908f6,9,12),(0xc8636,10,10),(0x190d32,10,11),(0x190c55,10,12),(0x2936e945,10,49),(0xc8480,11,11),(0x86718bcb,11,12),(0x672e9250,11,34),(0x7abf55fe,11,35),(0x50a62e23,11,47),(0x820e5ab8,11,52),(0x8221e787,11,53),(0xc8446,12,12),(0x8eec97,12,13),(0x1b4cff1,12,26),(0x1c59a265,12,31),(0x365a38f0,12,49),(0xcbe16e4,12,50),(0xd9c095,13,46),(0x253253fa,14,36),(0x6cc752a,14,49),(0x22cc744,15,26),(0x3a951b8,15,31),(0x2667b69a,15,35),(0x40b22e7,15,46),(0x193cb823,15,51),(0x775ae31,16,35),(0x18eb14d,21,35),(0xfe1b5a1,22,49),(0x1a8a4bcd,25,35),(0x47f7123,25,48),(0xaadbea4,26,35),(0x138f8b5d,26,45),(0x491a8f78,26,48),(0x1a65953d,31,35),(0x4231489,31,45),(0x4bcff508,33,35),(0x3ea2f736,34,49),(0x634d5e74,34,55),(0xb32134,35,41),(0x23a4804b,35,44),(0x736d0d96,35,46),(0x4e1b3203,35,48),(0xa90cc225,36,45),(0x8bad2630,36,47),(0x5ea0b504,36,52),(0x13cf300,36,53),(0x6b32e381,36,55),(0xf25aa49,43,49),(0x3bbe9976,44,45),(0x1b399866,44,47),(0xf40623d,44,48),(0x5ca30c8,44,52),(0x2cbd7c9,44,55),(0x13f50ee4,45,47),(0x999577a3,45,49),(0x37f7599,45,51),(0x253e02e8,46,47),(0x93b79d08,47,48),(0x10470287,47,49),(0xbf62f88,47,54),(0x3af3f0c,47,55),(0x94ffe7e0,48,48),(0xa82ec586,48,53),(0x572b07fe,49,53),(0x89e12a4,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x46c7f,![21,15,-30,15,16,-7,-40,14,-8,4,16,27,17]),(0x3f856,![5,4,-21,-29,25,-13,11,-13,-10,40,-24,-1,0]),(0x3d37824,![4,4,-3,-3,-3,0,3,-3,-1,-3,3,2,-4]),(0x17cbf5c,![0,4,1,2,2,-1,2,-4,-1,-1,-3,0,2]),(0x68aa71d,![2,2,-4,1,0,-2,-2,1,-2,2,2,1,3]),(0x1639db,![2,29,18,-40,-26,-11,15,14,-15,-1,0,3,6]),(0x438c7,![5,-6,-38,-11,-16,5,-26,40,5,-1,37,-7,-5]),(0x7a92c,![32,-7,-14,-40,30,-26,15,20,-26,22,-12,32,39]),(0x95c47,![32,23,-12,40,3,-11,-18,-9,-11,7,1,-4,9]),(0x32c26,![22,40,-19,7,33,-11,-16,-12,-11,3,-10,3,33]),(0x1a29a6,![20,6,-40,-26,-18,-13,5,37,-13,9,28,-11,-3]),(10969,![21,40,26,-14,-36,-3,3,-16,-3,-35,17,31,-10])]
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
theorem conclusion : AffineWireTree.Solves t12032 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12032

namespace W113Vega13.C00.N12033
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12033
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12033.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x404651bca248adc6a,0x1001010110002,[.raw 2 0x1f775ff 10 0x1370201300203020206]⟩,⟨2,0x8bde9309633b9594,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x1c4e8bc5f15eba5ba,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x1603f6f182a41a2e4,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x1e300647b56ff2702,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0x5151b7a5fa272e60,0x110101001112,[.raw 2 0x35ddf57 10 0x1300203020206013702]⟩,⟨2,0x27725edcb396ef12c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x2feca5181ab4f796,0x110101020110,[.raw 2 0x35ddfd7 10 0x1350224040137020304]⟩,⟨2,0x8df1d7f339c099cc,0x110101021110,[.raw 2 0x35ddf57 10 0x1350224020306013702]⟩,⟨2,0x5411e0405ef6ae1e,0x1001200111000,[.raw 2 0x1f7f57f 29 0x12d020a370a3505340a30052e052c14240a1f041b0219020f020e2319]⟩,⟨2,0x4070b022ac2bc592,0x100101210100,[.raw 2 0x37ddddf 30 0x12c02323755334b30052f502d012850230c1a301602122210100d01c819]⟩,⟨2,0x11d4f6d37f697b140,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x8428e57535bae88a,0x1001010120001,[.raw 2 0x1f777fd 10 0x1370201350224020306]⟩,⟨2,0x1233579446fdbfbd6,0x110211000111,[.raw 2 0x35f5fd5 29 0xa370a3505340a30052e052c14240a1f041b0219020f020e2319012d02]⟩,⟨2,0x188916e6e1cc90a6e,0x121001010011,[.raw 2 0x377ddf5 12 0x13701350130020308013402]⟩,⟨2,0x131a1d4f7fa908c2,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12033.length) := [(0x6ad93015f7e897f94,3,13),(0x421b9703daf5003d4,3,15),(0x8abe1b940a26f7bb0,3,33),(0x332894004a064ef08,11,26),(0x6702981d72be81bb4,11,33),(0x45f4ff389a4a6f430,12,14),(0x266faeb606f888060,13,14),(0xb91494a497bb9f1dc,13,35),(0x51cf44266ac8fa280,13,47),(0x964f55aaf730f6910,13,48),(0x3ca1c0a729a43728,13,51),(0x6a6ea788f4f4ee78,14,33),(0x5e7101543a7f045b8,14,36),(0x492ea88866643e1f2,14,54),(0x9416836760e95c834,15,35),(0x16e2ede8f4d0e5b4,15,39),(0x4367f1c5853e58c34,15,48),(0x137bc5690830faa5a,15,51),(0x26f78ad21061f54b4,16,34),(0x6c5c7f6a3b215a0f0,16,35),(0x13ed6d05fcfb4db68,16,52),(0x23ab8875fddc7ad68,17,33),(0x7afd178fc4c57914,17,45),(0x728b3eb90935d5a0,17,53),(0xfbfa72b374074108,17,54),(0x3580079b2adffaf8e,19,53),(0x1088ed286f76828ae,22,44),(0x17a98b43cdebd44ba,22,49),(0x4d4b021e0e66f78c8,23,45),(0x618534034174ec4,24,32),(0x32a78840db05f9654,24,45),(0x92c4c94affaed4ca,24,48),(0x294711cba57237928,24,52),(0xad704b71ead33c854,25,35),(0x455545f6f3c8c3882,25,48),(0x25895f1c3e379d9a0,25,53),(0x4188118d3af899408,25,55),(0x1a9405b3272fa88a,26,47),(0x3d12d404b9ee91958,29,48),(0x461199170e785b7fa,30,48),(0x3be29307ff42f53b6,30,55),(0x48d988ddaf30fcad6,31,48),(0x96b9f7742cc206756,31,52),(0x23ad1431343bc1c70,32,44),(0x3f623c5016841a338,32,45),(0xe58b57392d378a82,32,48),(0xd914d476138d5014,33,33),(0x68fe28f242c77ca88,33,45),(0x461255f9d962ecc6e,33,48),(0x27c45f89b5285a066,33,54),(0x6d391eaca2584c6a,35,41),(0x2a0518f95ef24f028,35,54),(0x161d449df3871587,38,45),(0x44e7993aff4a89bd,39,52),(0x57897317c7a9db01,39,53),(0x6235746aceb81842,40,55),(0x2bf0b1294b202da2,41,48),(0x180cf892de3f4bc5,41,55),(0xa646fc6b4b02e6bc,42,49),(0x344f38942309568c0,44,44),(0xfc783ca7061dcb9e,44,45),(0x1a394484774849f80,44,53),(0x6b04db2d9dcb8bb05,45,47),(0x20d1ce136573888c89,45,49),(0xa81d09dd49db373a8,45,54),(0x1983e59ccf3c243c1,46,53),(0x42fdb6dbf6ad85580,47,47),(0x3ed695f7f88e13027,47,54),(0x92fb6e9483c2c7c0e,48,51),(0x427c0677f6d96077c,50,51),(0xa5c8121ac01f431f,50,52),(0x65d26e633333e36e6,50,53),(0xcc92eee868e3ad67d,50,55),(0x914206ff101ed6030,51,53),(0x261808514591ac49,53,53),(0x149561fbab1a5763,55,55)]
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
theorem conclusion : AffineWireTree.Solves t12033 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12033

namespace W113Vega13.C00.N12034
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12034
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12034.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3548bed470,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0xec09ec4f64,0x12011000011,[.raw 2 0x3df5ff5 12 0x136020104012d020b020206]⟩,⟨2,0xf46de87680,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x1467ca5defc,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x14795c99f58,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x9968c1ea30,0x1021010111100,[.raw 2 0x1f7755f 27 0xf360f35053405310a2d0220061a0416080f0a0c0a031e17013002]⟩,⟨2,0x28643abf40,0x120101010110,[.raw 2 0x37dddd7 14 0x13502240401360222020c020308]⟩,⟨2,0x1293797040,0x1001012111000,[.raw 2 0x1f7757f 10 0x1310203040130020204]⟩,⟨2,0xd7d96352e0,0x1001210111000,[.raw 2 0x1f7757f 10 0x12d0207040130020204]⟩,⟨2,0x3928d873b8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12034.length) := [(0xd6029a1bff8,3,15),(0xe540966010,3,26),(0xa2b5fe203d0,3,33),(0xa92508464c0,3,45),(0x68290c90770,11,13),(0xa714a76a50,11,16),(0xd65b953530,11,26),(0x8fb132b9690,11,34),(0x2d5b07ce74,11,40),(0x77b8f574164,11,45),(0x2fa70ef6c90,12,14),(0x26ad49693d0,12,25),(0xd148156bb0,12,26),(0x37fc8c142b0,12,31),(0x601e630cf30,12,33),(0x7e535093c98,12,44),(0xf91ca15c40,13,16),(0xf9f80ff9d0,13,26),(0x7d76704b28,13,35),(0x9a8c6e5308,13,45),(0x4817d413dd8,13,48),(0xa6c6dd960,13,50),(0x10d38bb15ca,13,54),(0x38690032bd0,14,35),(0x47981615928,14,49),(0x3d79ffc400,15,16),(0x40ba94e410,15,25),(0x2aba41c6d0,15,26),(0x38552f2c80,15,31),(0x24d21bb970,15,46),(0x33e86412568,15,49),(0x4ec8e53834,15,50),(0xc4f0bc8634,15,51),(0x2364d303ec0,15,54),(0xcdea06a2b0,16,16),(0x55a514330,16,26),(0x309d71d9140,16,34),(0x464c3a432c0,16,54),(0x4dafca2888,17,44),(0xe3b08f9848,19,35),(0x2d9f3c58238,22,35),(0x20fb8dc9a28,22,49),(0x6a717329000,25,35),(0xee6ca22348,25,45),(0xae06ba27f0,25,47),(0x186e2eca968,25,48),(0x15da2107420,25,53),(0x2f49fa1dbbe,25,54),(0x21ebe8bb58,26,35),(0x10fcdb9fd88,26,45),(0x261ad4faba8,26,49),(0x59d7811c1f8,31,35),(0x3e0af7b2aa8,31,45),(0x14ef0cad8d0,31,53),(0xcf7a283f30,31,54),(0xb13b5c1f88,32,44),(0x2ea83a643f0,32,48),(0x6ccdbddab18,33,35),(0xf255f6318,33,45),(0x5e5c6cfeb38,33,48),(0x9bf11cec78,33,49),(0xa2e24b9bd68,35,35),(0x3e55d1c6d8,35,42),(0x315c2c7c218,35,48),(0xa738d7ec10,35,50),(0x1e373f3950,36,39),(0x6030794d558,36,52),(0x4946d4e74be,36,54),(0x3c27666939c,44,44),(0x5867c82b79,44,54),(0x20e4755c614,45,45),(0x3221a3b0238,45,47),(0x2007a14575b8,45,49),(0xcfaf81ab08,46,47),(0x22f1766d224,48,48),(0x6bb9d0e0a10,48,51),(0x19c5193a64,48,54),(0x4dbbd2866c4,49,53),(0x2a242f90709,50,54),(0x94bf701ee0,51,53),(0x16543810cd7,53,54),(0x75a35f212eb,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t12034 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12034

namespace W113Vega13.C00.N12037
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12037.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x62ea5f9cbf8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x31e4cde2bcc,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x4e76b51d232,0x12011000011,[.raw 2 0x3df5ff5 10 0x13702012d020b020206]⟩,⟨2,0x2adcb41d600,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x18309ce790e,0x11012000011,[.raw 2 0x3d77ff5 10 0x13702012c020c020306]⟩,⟨2,0xb823e052a2,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0xc6dae82360,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12037.length) := [(0x1c545ff46c9c,2,49),(0x20c0aceb17ba,2,53),(0x2cb7071b2c5a,2,54),(0x235b44411c6c,3,4),(0x213396b2f58,3,13),(0xbc1174e7472,3,45),(0x24a668200714,4,11),(0xbf65a3014a0,10,53),(0x68e9dced5a24,11,11),(0x3cd30abd690,11,13),(0x10f4b58d2e5c,11,24),(0x1a54108561f4,11,26),(0x25ebfee44c,11,29),(0xf01a2fd8f9c,11,44),(0x6fc71b767c88,11,45),(0x15ddb60d24ac,12,33),(0xd5edaedcb4,13,13),(0x1b0ab36a904,13,14),(0xa61b455b5c,13,26),(0x6442b97dd6,13,45),(0x3ea7fa87d44,13,51),(0x8d2d83cb50,14,16),(0x19dd6d23b38,14,26),(0x1df11630eb0,14,34),(0x16204123fa10,14,35),(0x12f3b4c881a0,14,36),(0x18aa3b251fe,14,46),(0x176e007328d4,14,49),(0x160f1c97c48,14,53),(0x396f0decdb4,14,55),(0x609ceca004,15,15),(0x21ff06e6f60,15,16),(0xa7222a4dc,15,22),(0x431afac55b4,15,35),(0xe5ea19c42a4,15,51),(0x38ba134ba4,15,52),(0x2eb60a41250,15,53),(0x3c8135d636,15,55),(0xa5a69bcfdc,16,32),(0x4abe5c22d84,16,34),(0x6f82acd0dc4,16,35),(0x26478700420,16,55),(0x668b3d108cc,21,35),(0x150d3256870,24,24),(0x35fbcef6afe,24,49),(0xea805d5701c,25,35),(0x7daf387694,26,26),(0xbb4a77fc15c,26,45),(0x26478700420,26,47),(0x5b70b507c34,29,44),(0x770e632c2d4,29,48),(0xd09f1261bc,31,35),(0x392e9e596a4,32,44),(0x1d92848d98a,32,48),(0x5c9b1d05af4,32,49),(0x5cd4aae4b02,32,53),(0x1cab1b8bf3c,32,54),(0x99c4e15e68,33,33),(0x256a5a8f467c,33,35),(0x56e886c2ae0,33,44),(0x8577a5973ae,33,45),(0x12412a1d99d0,33,48),(0x478fa86b7b8,33,53),(0x6dd72f6bbd8,33,54),(0x2c92da69391e,34,49),(0xbadbe6571ca,34,53),(0x1d010521657e,34,55),(0xbabc69f9f98,35,36),(0x20c8da3606,35,42),(0x193aad7cc15c,35,44),(0x12c7c61be734,35,46),(0x29137410f0bc,35,48),(0x57610d08dca,35,53),(0x3b286d50d324,36,45),(0x5882a41b37e7,45,49),(0xc33850a7b1,45,53),(0x6be6568b201,45,54),(0x4728f8ccf07,48,55),(0x402b53ec306,49,55),(0xc27952c372e,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6d9b8b58630,![1,1,-4,1,2,0,1,-2,0,0,1,-2,-2])]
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
theorem conclusion : AffineWireTree.Solves t12037 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12037

namespace W113Vega13.C00.N12038
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12038.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1142263435cc9e7f09f10,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x51deb6169873a714b114,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,0x3969e8969cafbdfdb0a8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x15f2dda93ede3d8fe9c2,0x1001010100112,[.raw 2 0x1f777d7 6 0x12e02012f02]⟩,⟨2,0x1f38b4cafcc816ce4260,0x1001210111000,[.raw 2 0x1f7757f 10 0x12d0207040130020204]⟩,⟨2,0x184408c77eaa81815a3c,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,0xd932783ccf67bbd4c3dc,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0xbcf525135699cfcb0088,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013702]⟩,⟨2,0x4910e14a8664c056f2d4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0x64f43cb9584e484a3c8a,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x26b90153fc09e0939ea6,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12d0201320224020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12038.length) := [(0x318bcee83190f9bf88154,2,16),(0x128a04e05035f8992ece0,2,48),(0x36f9dba3f815040064a0c,2,49),(0x59920aec09af302df6f60,2,53),(0xa522c5b55ceaadeaca4ae,4,45),(0x2f92159b7ea1c5ce0b096,4,47),(0x5dac6998736ce6bd2b0c6,4,54),(0xcc5580a9a3c379145e9c,7,45),(0x283969f0d4bb1f894e0f8,10,31),(0x2e1a53fcf4cb20ef20030,10,53),(0x3820bc5809f22b7c94910,11,24),(0x1f0cae127b8cd4f82fe60,11,26),(0x42fd74eef11946966ee,13,13),(0x6df0cb336d0ece03d850,13,24),(0x60e353441dc4b04a58d0,13,34),(0xe3740c2ed3db38ba9d78,13,35),(0xd7d02fd3c2d94d5dcbf0,13,45),(0x221d6186e458e65bdd7ba,13,50),(0x8f940b22bb3832540448,14,26),(0x33a1790a9f5f16e384e6c,14,49),(0x99252e693e924b23ad76,14,55),(0x135e2f5be376f6959b24,15,15),(0x10b78306be523fb131468,15,45),(0x119e71d9d3da2e7e0aca2,15,51),(0x3b02fadd624baf468f60,16,22),(0x1c25c1498615c81759b8,16,24),(0x213f954345424aafa8240,21,35),(0xa164a22ac5feab4dd42c,22,36),(0x3a80f7d0de8142b2906e,22,48),(0x171dc04d2ffb2c5826fa6,22,49),(0x174e850f07ca55f28282,24,24),(0x1b964ca8f208f467638fa,24,45),(0x1745263b0fe69f2bd8f08,24,49),(0x342f15bb0fd246fc8e7c,24,50),(0x1815237dbf0bbdc1b221a,24,51),(0x345a0c6426a8277b6d64,25,32),(0x1567e920d519676025a0c,25,35),(0xb88ab9679fb91736d34e,25,51),(0xf6e5142eb9e3e47a337e,26,47),(0x1cff3dcd74f03a0f6cc2,26,54),(0x3a25b4ed03b6887d4b02,26,55),(0x247212a740b30b2f7bfe2,29,48),(0x289adf17826be17dff4fe,29,49),(0xc9c8e4225ac42308fd6e,29,51),(0x90b4d3232594a1083760,30,35),(0x3d695e06d1ea72c77b88,32,33),(0x12b1319449e86c8be6b0,32,35),(0x96cd224a6ac915fbd3d4,32,36),(0xdca3bfbd72a7907c1bce,32,48),(0xaeb4411c0a458df10af2,32,49),(0x100b640d5834dedf38b9e,32,53),(0xba57dd9db41779b92b52,32,54),(0x1885176a4008dc7399fd6,32,55),(0x5b4659ef4407ba9304c70,33,35),(0xa3d4ede95f26eca2e9ec,33,45),(0x3fd21a59ed49e09c51f6,33,47),(0x459aff55a0e3635d4c2d2,33,48),(0x86307d91bc8054d6b242,33,54),(0x325502e96e67cd12dcae,34,50),(0x10eefea6c0dfdb67632f8,34,51),(0x659adec0b72c0ebf14,35,40),(0x6b5656eb34f7fe475610,35,41),(0x11588267dfa0d6db7864,35,42),(0x260589f13c47a401fde38,36,45),(0x1eb32fe13b39cb4c93818,44,45),(0x7d2ebb333c30778148f53,45,49),(0xb1b910196e35686969fa,49,51),(0xe243a2b894261ed802e8,51,52),(0x32e540c3c52b8d07d7031,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x59abe24d95baef40284a,![0,0,0,3,0,-1,-1,2,-1,-3,2,0,4]),(0x6c564d56c796c8bd52f8,![1,1,4,0,0,-1,2,-4,-1,-1,0,-1,2]),(0x1e65eeaf01d2f607c0a,![24,24,-40,19,27,-4,-8,-32,-3,-1,-10,5,14]),(0x9cf1211bc0ac4e65e6,![5,5,-1,-23,3,6,14,-24,7,10,-13,-14,-40]),(0xb0cb0e740bb23e7d8c,![16,16,7,-40,-3,-4,-17,5,-6,6,-9,10,17])]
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
theorem conclusion : AffineWireTree.Solves t12038 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12038

namespace W113Vega13.C00.N12039
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12039.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1d6400e3a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x290e08402,0x1001010110002,[.raw 2 0x1f775ff 12 0x136020c0401300203020206]⟩,⟨2,0x4fb174f0,0x1001010111002,[.raw 2 0x1f7757f 12 0x136020c0203060130020204]⟩,⟨2,0x21d5eb56,0x1001210111000,[.raw 2 0x1f7757f 21 0x53605310f2d041f02180210020d0f0f0130020204]⟩,⟨2,0x113793a14,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x16e396624,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x7ce70b0c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0x16953640e,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0xfba8de9a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1b9e27d0,0x110101000112,[.raw 2 0x35ddfd7 12 0x1300202040136020c020306]⟩,⟨2,0x5156ed8e,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12039.length) := [(0x2124fc900,1,29),(0x103c2fb10,1,32),(0x75aa3cd5a,1,45),(0x8be6254a,1,48),(0x4afda62b4,2,11),(0xfd2577830,2,44),(0xb2329a38c,3,15),(0x6e3ae2ac4,3,26),(0x1cb827a324,4,45),(0x2ba5131d4a,4,48),(0x19396f098,10,16),(0x17007992a,10,48),(0x974dac212,10,53),(0x6caccd47e,10,54),(0x5d1df943c,11,14),(0x9048efa0,11,24),(0x28dd0f90,11,26),(0x22b5e9bf06,11,45),(0x790af01a8,12,26),(0xdcf0c530,13,13),(0x2ab149214,13,14),(0x34cf35fc,13,29),(0x11f94f5b2c,13,35),(0x7d269116,13,45),(0xd778177a,13,47),(0x430c60938,13,48),(0xb00dbece,13,51),(0x1080786c8,14,16),(0x3ea3b660c,14,24),(0x1482496ec,14,26),(0xa4b038c4,14,31),(0x57e5f38a8,14,36),(0xf62a3c48,14,44),(0x56894134a,14,49),(0x990c9614,14,54),(0x33f3cbd0,15,15),(0x6a0ff500,15,16),(0x1d06a0474,15,35),(0x18b096208,15,51),(0x1484a39d8,16,20),(0x6020eb24,16,22),(0x4b8d7884,16,24),(0x72ba1fbc,16,32),(0x3a62f72b4,16,35),(0x35d0a17d8,16,45),(0x190124472,16,54),(0x43de1751c,20,49),(0x16d6b2e16,20,54),(0x23bff41ae,22,49),(0xa8a04a6c,24,24),(0x2f2f9ad72,24,45),(0x186e7a2a2,24,49),(0x269091af8,24,53),(0x43f5b091c,25,35),(0x472ea26f0,26,35),(0x4149ca17c,26,45),(0xdfd3f88,29,44),(0xf984997e,29,48),(0x44cdd1d0,30,35),(0x31290582,30,45),(0x22a6e149c,31,35),(0x19f77e9d0,32,44),(0x2560fbd62,32,49),(0x13f9d87b8,33,33),(0x781895fac,33,35),(0xbe8c17e44,33,45),(0xaf354a3fa,34,54),(0x17033fbaa0,35,44),(0x8c3670ac2,35,54),(0x32b3d2b0,39,54),(0x226ef885,43,54),(0x6225be64a,44,45),(0x507e8544d,45,45),(0x278c8908ba,45,49),(0x8f67b0e86,45,54),(0x93f690495,49,54),(0x814b9ce1,52,54),(0x4697947fe,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t12039 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12039

namespace W113Vega13.C00.N12042
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12042
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12042.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x9efb31256,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x173c54f99a,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x1698e9712,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0xa59cf79d4,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x416d63ccc,0x2100100111100,[.raw 2 0x37df55f 8 0x133020304012b02]⟩,⟨2,0x157e4f338,0x110201000111,[.raw 2 0x35fdfd5 10 0x130020204012d020704]⟩,⟨2,0x1c2c1058a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xfb68509f0,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020133020304]⟩,⟨2,0xad47d19a8,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12d0201320224020206]⟩,⟨2,0x695cd378,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020132020204]⟩,⟨2,0x8b9c2ac8,0x211011000011,[.raw 2 0x3d75ff5 8 0x132020133020304]⟩,⟨2,0x72216f0de,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x16698ba3ba,0x1001010111120,[.raw 2 0x1f7755f 6 0x13402013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12042.length) := [(0x157e4f338,2,39),(0x1fe17d3f27c,2,48),(0x11e66517784,3,4),(0x51e0bd6c1c,3,15),(0xc3f6fc7d70,3,33),(0x750ed2b242,4,45),(0x14f4e21b92c,10,36),(0x14c053e77ca,10,48),(0x32b2a07f28,13,43),(0x8142db9fc,13,50),(0xf6f47eddc,13,53),(0x1f7edd6c18,14,36),(0x14b8d53d20,14,49),(0x11c688e820,14,51),(0xe4d0b234c,15,15),(0x4b2e28fc4,15,22),(0x561db5f88,15,24),(0x39b0106b04,15,34),(0x11f1cb31a0,15,45),(0x1dc7d0a56e,15,53),(0x5bcbc5bc2,16,53),(0x3d8bb7c550,21,35),(0xad43bb9ea,22,35),(0x2c8f01314e,22,49),(0xead12d274,22,53),(0x6a4c7bf40,24,24),(0x331d4b8548,24,35),(0x2e02c2214,24,38),(0x956868396,24,45),(0x18300d848,24,51),(0x11718a49e,25,35),(0x9cf7ef207e,26,35),(0xc38b2afb8,26,45),(0x8fc356ec,26,53),(0x110795688,29,35),(0x338ca806dc,29,48),(0x40df7abb22,29,49),(0x688b059ca,29,53),(0x8a980c4b4,31,32),(0xadab4fd86,31,51),(0x115f5d4dda,32,35),(0x1ccd1c18,32,36),(0x7d2d0335e,32,44),(0x1642273bcc,32,46),(0x4a43295bc,32,48),(0x39aec5e080,32,49),(0x6d75d8c25e,33,35),(0x1258b9f112,33,45),(0xb5c5d9212,33,48),(0x71fda5ffea,34,50),(0x15d1a4345e,34,53),(0xabbc06a55,35,38),(0x77c8aa0fbf,35,43),(0x88176fe4,40,53),(0x12d47887a,41,53),(0x261631d2b0,43,43),(0x2d46ff913c,45,45),(0xb89468a85b,45,49),(0x280230d8e5,45,51),(0x4061e58edf,45,53),(0x37921affc1,46,51),(0x10d8cf821,47,53),(0x346eddf16,49,49),(0x554be4a43,49,50),(0x275e94c71e,50,50),(0x2cac3b2008,51,51),(0x93cd626d0b,51,53),(0x35a7d4a28d,53,53)]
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
theorem conclusion : AffineWireTree.Solves t12042 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12042

namespace W113Vega13.C00.N12046
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12046.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1f3c1420f80590,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x474cd56bc05440,0x1001010111120,[.raw 2 0x1f7755f 6 0x13402013002]⟩,⟨2,0x68b262e4f85ee6,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x39b688760729b6,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x2a08a5d48195b2,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x23cff349b36268,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020133020304]⟩,⟨2,0xecc8f1b0e95a6,0x2100100111100,[.raw 2 0x37df55f 8 0x133020304012b02]⟩,⟨2,0x29d76f69a1af86,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12d02053805350533061f021b02190f0d]⟩,⟨2,0x549c5148df114,0x110201000111,[.raw 2 0x35fdfd5 10 0x130020204012d020704]⟩,⟨2,0x7b5676c2a2dae,0x110211000111,[.raw 2 0x35f5fd5 17 0x53805350533061f021b02190f0d012d02]⟩,⟨2,0x2c2cb94ea97a28,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x125686f9b9d5fc,0x121001010011,[.raw 2 0x377ddf5 8 0x138020135020304]⟩,⟨2,0x1451d6391594f6,0x2101001010011,[.raw 2 0x377ddf5 8 0x136020135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12046.length) := [(0x334fe6a472b310c,3,15),(0x11e033f193a9b28,3,26),(0xc8a2c05260af30,3,32),(0x3638f557716f158,3,33),(0x71ab3abbb727f4,3,51),(0x93ee43240bb0,4,40),(0x236f294d05153c,11,26),(0xa2058d564f762c,13,35),(0x8371bb0708a72a,13,50),(0x3a9990f50e6140,14,35),(0x1406f3e84447ec4,14,36),(0x77aa7ee910c86,14,51),(0x4d11f471d3bb88,14,52),(0x22747084ca884e,14,53),(0x8c12a1dc974ba,14,55),(0xffb5aefbd3f58,15,15),(0xbe1cc0359064e4,15,34),(0x59280a600edd46,15,47),(0x201e49da95713c,17,44),(0x27457398210afc,17,51),(0x94b6dac0aaf8,18,32),(0x440eb848a2f54,18,33),(0xe1a74e5fd4350,18,56),(0x38af3da9ca0d18,21,35),(0x360bf3ce5c4e10,21,48),(0x538dc2e1a2b040,22,35),(0xcbc092731da514,22,48),(0xf74518fcac3936,22,49),(0xc046031e3fb682,24,45),(0x57f81cdbea50ae,24,49),(0x3d642dcb5d12,25,45),(0xc1615ee3b21be,25,47),(0x23dbced5affb9fc,26,35),(0x182c2bdc76437c,26,47),(0xc1babafb3f574,26,51),(0xf0fba5b500bc,26,54),(0x16b862b9949810,28,49),(0xdac9f9f963235e,29,48),(0x642c9a6f87a966,29,49),(0x20c382641af214,29,50),(0x3818669e2b7ef0,31,32),(0xe2a893e21b9b6,31,51),(0x3b7847d13cec82,31,53),(0x456feb7f2e8b94,32,44),(0x7aab34fc875fd0,32,45),(0x8ea949d6cc48ce,32,46),(0x4e617e1524f0e8,32,48),(0xf975805fcf4410,32,49),(0x9ff705c2800ac,32,54),(0x2516b30efaea068,33,35),(0x37ba0bb7c25ede,33,45),(0x17648fad02f5ffe,33,48),(0x33d0c024974b70,33,54),(0x2cd5568d28655a,34,50),(0xd1975e3dd1450,35,39),(0x843d384923a04,35,40),(0x18db1925071792,35,42),(0x17cd745bcf549,38,49),(0x472c8353562fd,38,55),(0x56f5b5f39838c,40,55),(0x8b6c4573adf92,40,56),(0xd75c19cc8f6163,43,43),(0x4fc15b8195f149,43,49),(0x2674cd483b5ad2,43,53),(0x3c19aaf1492eb9,44,44),(0x3b0dbc7ed6e3cb,45,45),(0x15a0939f31b5067,45,47),(0x2f928cdeb473938,45,49),(0x1784070c6af24c2,45,52),(0x6f7b1fee95d762,45,54),(0x7527b7f848b4e2,48,56),(0xf7190cc4b9dad4,49,56),(0x41046cc6e11a4,50,50),(0x1e3736d393d45b,50,52),(0x1f223a55f3abe4,50,56),(0xc3b57ba8f0c2e,53,53),(0x17e0410559b350a,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t12046 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12046

namespace W113Vega13.C00.N12047
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12047
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12047.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x8dac0b8c94,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x17e5fa45c6,0x1001010111120,[.raw 2 0x1f7755f 6 0x13402013002]⟩,⟨2,0x713168f8fe,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138020404013202]⟩,⟨2,0x3ddc25bfc,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0x27e0e9f5be,0x1001010100112,[.raw 2 0x1f777d7 6 0x12e02012f02]⟩,⟨2,0x49d55884cc,0x111021000011,[.raw 2 0x357dff5 8 0x132020138020404]⟩,⟨2,0xa3c98d56b8,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x4c5c718c14,0x110101000021,[.raw 2 0x35ddffd 6 0x13002013402]⟩,⟨2,0x58a6d76eac,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x63f2ef19f2,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x3fa17bcba4,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xde33b6242,0x110201010011,[.raw 2 0x35fddf5 10 0x1300204040138020904]⟩,⟨2,0xe42a4ef4c,0x2111001010011,[.raw 2 0x357ddf5 8 0x136020a04013802]⟩,⟨2,0x5f767d7fe6,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12d0205350530052c041f021b021a020d0f0f]⟩,⟨2,0x35af8c29de,0x1001210101100,[.raw 2 0x1f7775f 10 0x1380209040130020404]⟩,⟨2,0x25eef0e5f8,0x2101001010011,[.raw 2 0x377ddf5 8 0x136020138020a04]⟩,⟨2,0x182b6ecf84,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x13c2b42e44,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12047.length) := [(0x4f198db8b64,3,13),(0x36f0529698c,3,15),(0x3669bf64c30,3,33),(0x64b2dbfe10,13,15),(0x37fb15714c,13,22),(0xb5163003b0,13,35),(0xbfcfec856c,13,45),(0x11ebc3f52a6,13,47),(0xcc72966632,13,56),(0x276e4e13a0,14,14),(0x116d1b3b80,14,25),(0xa99ae18dc4,14,35),(0x810b9a8026,14,44),(0x8e971cac48,14,46),(0x1cbed87e190,14,49),(0x64e1c446f4,14,50),(0x2b13292c3a,14,53),(0x93040338c8,14,56),(0x6139c36cac,16,22),(0xbc2432c0,16,33),(0x8f6f734e44,19,32),(0x181d4046ef4,19,35),(0x1f77e4bf650,21,35),(0x6117a92af4,22,35),(0xa87181bd6,22,48),(0x55f87153ec,22,51),(0x14908d9e39a,22,55),(0xa0fb0ac1f6,22,56),(0x33f19fbd726,24,45),(0x1f77e4bf650,24,49),(0x235f1f2c99c,24,56),(0x18d17f7a9e,25,45),(0x44a11bcc78,26,32),(0x22fae7e1e38,26,35),(0x367d7514e,26,45),(0x5757ad85f0,26,47),(0x7de34f5806,26,48),(0x4200d7bd0,27,50),(0x20d5819cc8,29,45),(0x2babd6c2f8,29,47),(0x2a3b15330c0,29,48),(0x27622a7c250,29,49),(0x106ac0ce64,29,56),(0x3e49e46a4c,30,32),(0x4843867600,31,32),(0x30bac703a4,32,33),(0x72a78f5cc2,32,44),(0x1deae62f9b0,32,45),(0x1a88dfa71d4,32,56),(0x21e74485a8,33,33),(0x35afcda276c,33,35),(0xc93aec4b96,33,47),(0x2ebb23a7e4c,33,48),(0x7cce014d20,33,51),(0x1b84f57b864,33,56),(0x1f40484d40,35,39),(0x47213242fe,35,40),(0x117f168c2a,35,41),(0x12bf0e8b0,38,50),(0x45dfbe04c,39,50),(0xd82493ec05,45,45),(0x1f27b6c7fc7,45,47),(0xd9d5ae058d,45,49),(0x33c44182f4e,45,55),(0x1ebac04e72,50,50),(0x25fa9056733,52,54),(0x3a819aacebc,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12047 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12047

namespace W113Vega13.C00.N12048
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12048
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12048.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x18a24d27aae80,0x1001010111120,[.raw 2 0x1f7755f 6 0x13402013002]⟩,⟨2,0x659e7904be194,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0xe7f3935d3ed4,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x35bd48db1ffcc,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x4ecd44c0bdae4,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0xf80e6052dad30,0x110101000021,[.raw 2 0x35ddffd 6 0x13002013402]⟩,⟨2,0x49eeac8767b4,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020133020304]⟩,⟨2,0x301d4ff167c7c,0x120100111100,[.raw 2 0x37df55f 8 0x137020404012b02]⟩,⟨2,0x3d72c02d5d5ac,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137020404]⟩,⟨2,0x196453a40f3d4,0x1001010100112,[.raw 2 0x1f777d7 6 0x12e02012f02]⟩,⟨2,0x3fac8dce88b9c,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12d0205350530052c041f021b021a020d0f0f]⟩,⟨2,0x402f93387ecb8,0x1001210111000,[.raw 2 0x1f7757f 10 0x12d0207040130020204]⟩,⟨2,0xe91114bb805c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x133020304013202]⟩,⟨2,0x442a3214705c8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x18e99b49a4ed0,0x2101001010011,[.raw 2 0x377ddf5 8 0x136020135020304]⟩,⟨2,0x15bbfcb4bde0,0x112011000111,[.raw 2 0x35f5fd5 8 0x132020204012d02]⟩,⟨2,0x252c8507f00a4,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013702]⟩,⟨2,0x1612515879654,0x110101210000,[.raw 2 0x35dddff 14 0x13701310130020408012e020304]⟩,⟨2,0xde2a120eb9fc,0x110101211000,[.raw 2 0x35ddd7f 14 0x137013401310130012f0a012e02]⟩,⟨2,0xf8add390c65c,0x110100201100,[.raw 2 0x35dff5f 22 0x13702012a01290128012701261421141a461901af11]⟩,⟨2,0x3bb639f466c4,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x5373a555c2c,0x2101001011011,[.raw 2 0x377dd75 8 0x136020304013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12048.length) := [(0xe00a81db01b38,3,13),(0x5096c7dbadd0d8,3,15),(0x208722c583ad08,3,26),(0x121e7a40e70190,3,32),(0x4a2b6abe913798,3,33),(0xdb4f002f4128,3,41),(0xa37acebd92280,13,13),(0x8f46b8d918b8,13,15),(0x5b4ab603a09f8,13,24),(0x61bdc22f5af8,13,40),(0xfb83e638b47dc,13,45),(0x12b3ca153e922,13,54),(0x2a7ff9ad6d388,14,16),(0x1b4918648f878,14,46),(0x1107afe1b34f8,14,51),(0x1b8070fb367b0,14,52),(0x3041104d806b0,15,26),(0x3cb393f715240,15,47),(0x77659a0a3f44,15,50),(0xa2781935ce450,15,55),(0x7071107847d8,16,26),(0x12b234850bbd4,16,49),(0x252685121ee10,17,33),(0xd7a057b15966,17,54),(0x1fde47481e4c8,18,33),(0x105e3b50197fcc,18,49),(0x12f81e3d369b4,18,52),(0xad8084d5e4e48,19,49),(0x10c89171802308,20,49),(0x88ed40a0fa378,21,35),(0x4626b2159f70c,22,49),(0x4c4c3e356ca3c,24,45),(0x8ee99c7e7c108,25,43),(0x23f564c2b0b50,26,32),(0x4c34ce5858db88,26,35),(0x4e453e89e05dc,26,47),(0x1f7614aba29a4,26,49),(0x187f2beb4251cc,26,54),(0x433fb5d94a4b8,27,55),(0x8db2b20749404,28,49),(0x77659a0a3f44,29,45),(0x3cb393f715240,29,47),(0x2321c8a847cbf0,29,48),(0x1afa5b3619b47c,29,49),(0x1880cf9ae80c8,31,35),(0x48a0a2d182ea8,31,55),(0x1b73e7a4bb0b0,32,35),(0x14e9b95cf6d588,32,44),(0x2c2d164467904,32,45),(0x32724998ac400,32,51),(0x441f68eab7c8,32,54),(0x430dd61c1c6d10,33,35),(0x678decd679730,33,45),(0x441873b8adb208,33,48),(0x373c719a27be4,33,54),(0x543afcd5d69a0,33,55),(0xa8481765ec78,38,45),(0x17386f56c485,38,54),(0x1e59c9fb8a92,39,43),(0x3ab241f27280,39,49),(0x1e59c9fb8a92,39,52),(0x42a337b79550e,41,55),(0x194075b0f0c95c,45,45),(0x2f6c4b9908842,45,47),(0xc8bd3844162a8,50,50),(0x1538ca3c150a19,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t12048 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12048

namespace W113Vega13.C00.N12050
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12050
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12050.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x11b850e85988273c1b6,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0x143be6b0e37f504e9fe,0x1001200111000,[.raw 2 0x1f7f57f 28 0x12d023c373c3578334130022a1621761f481b3019020e160d039f17]⟩,⟨2,0x69001a68ac478eed4e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x133020304013202]⟩,⟨2,0x1563d9c8767163ccd1a,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020132020204]⟩,⟨2,0x1e47402a6e704939c4,0x2100100111100,[.raw 2 0x37df55f 8 0x133020304012b02]⟩,⟨2,0x193f8f08bdd9172cc6a,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x19cd2bfb3b12d828698,0x110211000111,[.raw 2 0x35f5fd5 28 0x3c373c3578334130022a1621761f481b3019020e160d039f17012d02]⟩,⟨2,0x1186e5072ab5423d76,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020133020304]⟩,⟨2,0x6664ebc29114be4b04,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x77eda3745be31631f6,0x211011001011,[.raw 2 0x3d75f75 8 0x132020304013302]⟩,⟨2,0x1bda0c3b301726512ac,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x457f071b20d848edd0,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x5e12a594dcd8b4beae,0x110201001011,[.raw 2 0x35fdf75 30 0x1300203041e37233541330531052e012a1a1d0e1b18194c180c0e01c317]⟩,⟨2,0x55effbdfada69c4e98c,0x120101000011,[.raw 2 0x37ddff5 32 0x1300201d237193301b92d072614210a1d141a0a1832160a15360e1e0d02cf19]⟩,⟨2,0x40a53200dcb954e936,0x1001012110000,[.raw 2 0x1f775ff 10 0x1310201300203020206]⟩,⟨2,0x6d4d9a7f830007910,0x1001210110100,[.raw 2 0x1f775df 30 0x1e37233541330531052e012a1a1d0e1b18194c180c0e01c3170130020304]⟩,⟨2,0x1f2bf6e4a48c19af1f2,0x1021010110100,[.raw 2 0x1f775df 25 0x143705350a330a310a2d061d02180416080e19130130020304]⟩,⟨2,0x55dc35bc45ede95e60,0x1020100110100,[.raw 2 0x1fdf5df 18 0x13701330130012d012b02020c0132020304]⟩,⟨2,0x5df693d8c0d7e1d8c8,0x110101210000,[.raw 2 0x35dddff 23 0x1e371e331e321e313c301e2d012916205511012e020304]⟩,⟨2,0xa6a92ded6d90bec5da,0x11011200011,[.raw 2 0x3d75ff5 18 0x13701320130012e012d02060c0133020304]⟩,⟨2,0xdc6e10c17829be109a,0x101101210000,[.raw 2 0x375ddff 18 0x132012d012c0601370130012e020c02030a]⟩,⟨2,0x20bde02e7222450e9e,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12050.length) := [(0x4dde376465c9c99c70,2,39),(0x9072c37bc8b30c5896,3,38),(0x33f0c4624300de567a8,13,13),(0x68dba42f1afcb74164,13,18),(0x517e340b19805043410,13,35),(0x9c8c8fed5ac4dd0138,13,47),(0x1acfc94f307e770d9c,14,14),(0x16a057f38d41fa441f8,14,16),(0x4b3d877d654ed65c68,14,22),(0x15b25de8ba1f50cc08c,14,25),(0xe0a87b9694bcb4fba,14,39),(0x1c6b29e71cda7030a,14,42),(0x62ed1a6644dafe151f0,14,46),(0x1767129f9427ab10328,16,33),(0x45696899f89677e2a60,16,55),(0x10feeabaff904198edc,17,17),(0x8805548df7253dc430,17,44),(0x3194f9d50cee3b279fe,17,45),(0x297131ad577442d6614,17,51),(0x1bf836eca122350c44c,18,51),(0x9efe0103cc6ff6ebda,20,55),(0xd06500d56d5013d304,21,35),(0x5280e23e08f1c182faa,21,49),(0x1fdde28568d389a0ee4,22,49),(0xf7b984456d8ca4fe46,23,51),(0x2327677449456d92280,23,55),(0x27d57454aa1ac516620,24,24),(0x10bf6d372a2b62d882,24,39),(0x2f6b815c880427c09a0,24,54),(0x2b52a1ffb24ad196058,24,55),(0xdc8ca369f96364386c,25,29),(0x91e99a5ba7aa172224c,25,45),(0x6db3e701a6666fe5fc,26,26),(0x12c3d90f743171009ee0,26,35),(0x3d3dbddfeaf53687ec2,26,51),(0x196be803f40fe205ad0,26,52),(0x37d19174144aa1b3628,26,55),(0x6a6eb863d4d3d4700f4,27,48),(0x611f1c1fe867ac87434,27,50),(0x196be803f40fe205ad0,28,49),(0x19b119722ee30c70ae8,29,35),(0x778564f515ab43473c8,29,49),(0x1897d4fbe049f578942,30,55),(0x26453108b24c2260d9a,31,48),(0x9f7f1b12f9bcf050ac,31,54),(0x2221e96d0487aeccf7c,31,55),(0x16f22cdb1566b54869c,32,33),(0x59303497e3bbacbb0c,32,44),(0x1187228ea3ebce4a0e28,33,35),(0x237e3067d93abb7496,33,45),(0x1f97614682ab78c9950,33,47),(0x845b4cf8b2f515c264,35,41),(0xec4652c8f5efcf7914,35,42),(0x14471da2e466a21cbac,38,45),(0x78345dcb195cdeaa3f,38,48),(0x4b1595131d5f0f430a,38,51),(0x28aca66cb9b3033c48,39,43),(0x528b3776a31f7a598d,39,44),(0x29de9109e96c771d45,39,45),(0x131ea9d2fb973e0fd,39,46),(0x4586184e5991989375,39,51),(0x4430f8df5d96bad5a1,40,55),(0x9e54845e6b071d1cb5,41,55),(0x647a378a9eb024ad7a,42,49),(0x6123ed593f80184aee,42,51),(0xe5200cd4efe59ed4b1,42,55),(0x277e473b3afcb6822ce,44,44)]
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
theorem conclusion : AffineWireTree.Solves t12050 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12050

namespace W113Vega13.C00.N12051
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12051
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12051.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1eba19451487c370,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x1a1db750c0f15302,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0x6e97df5c87fba26e,0x1001010111120,[.raw 2 0x1f7755f 6 0x13402013002]⟩,⟨2,0xc818db98d05be62,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x300417b4601ddcf0,0x211011000011,[.raw 2 0x3d75ff5 8 0x132020133020304]⟩,⟨2,0x1d94ab9fc4f7e152,0x110101000021,[.raw 2 0x35ddffd 6 0x13002013402]⟩,⟨2,0x43acbdb56997dd12,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0xa1a9ebbcd044a84,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x21a0a0f3cd18c2ac,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12d0205350530052c041f021b021a020d0f0f]⟩,⟨2,0xdbf5a0e5156b890,0x110211000111,[.raw 2 0x35f5fd5 19 0x5350530052c041f021b021a020d0f0f012d02]⟩,⟨2,0xe737a85430bf54,0x1101001210011,[.raw 2 0x177ddf5 21 0xa37052d052c1e230221021a0213040d1411013602]⟩,⟨2,0x39b731f3ecea7d2e,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x17d04e402c33a2dc,0x1101201010011,[.raw 2 0x177ddf5 23 0xf3705340533052f0221021d02190218020d1413013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12051.length) := [(0x8f51693c5cb3344c2,2,48),(0x1f1c986cdcc79ba98,3,13),(0x1988d85d5db5e5b10,3,15),(0x17514729de85d1cbc,3,24),(0x28b864b08cb88fabc,3,26),(0x24baa1cd621b43c30,3,32),(0x3d21350e4c5c69a9c,3,33),(0xa9209745ac1edb80,3,47),(0x1240e1fd1b1363e88,3,51),(0x720e01f4f7533888,3,53),(0x3d1b47c686ee0b7a8,3,54),(0xe48e7d403b0c0172,4,48),(0xddf61cd181c7dc8,4,55),(0x3692bd9af580d1000,9,49),(0x2fb4e2a67a07b1a0,11,26),(0xa188c885e44697c4,12,13),(0x20e6ea6413a0e880,12,47),(0x1306ee820c2e0448,13,13),(0x5888dd87f91a4c68,13,34),(0x1396c2b47aa0712,13,40),(0x5385bdc826d6350a,13,43),(0x97b407c8c6b244d0,13,45),(0x12265be2619bf29e,13,47),(0x220488674ba4a20,14,26),(0x506dea1a416e4e1c,14,35),(0x18a5f1b03d0c39e50,14,36),(0x1d8b8087e07d4da8,14,49),(0x6c0e1e90350f6b54,14,51),(0xa7a4305ed224a74,15,45),(0x25d6039939a0fd12,17,35),(0x6ba70119cf7ccd90,22,49),(0x6ba70119cf7ccd90,22,51),(0xe5bc6dbac6b2b948,24,45),(0xf73785f9ca39007,24,51),(0x2f9bad491b4afd9e,25,35),(0x437fe0450a38686ac,26,35),(0x357eeb143edf370,26,38),(0x15b85311fe554340,26,47),(0x5ce9e95c279587c0,26,49),(0x841e9db1a2803c95,26,51),(0x35d755730b7f91ae,27,35),(0x5ea6095efac0690,29,45),(0x7b959d8a81f5eaf0,29,48),(0x8c452c9d989e93d0,29,49),(0xc943b2cfcefb91a0,29,50),(0x1770000b2d73c7aa,30,35),(0xb9fd31c4faab10aa,32,36),(0x8da295565bdab34,32,45),(0x78d02012db1d8fb,32,46),(0xf59791de2634722b,32,49),(0x134a6b786de22ffd0,32,51),(0xc87f8dfc87691824,32,54),(0x765721e04864184d,32,55),(0x179677042df302cfc,33,35),(0x11d5caba4f3b2bf10,33,45),(0x14cb90542f3391b0,33,47),(0x9bb8a4fd354223d7,33,51),(0x47b131e9f27ed31e,35,38),(0x2b2df6d321bf0ff,35,39),(0x11356ab893c9428,35,42),(0x33b004f8d2526c6,38,45),(0x3589e1cefdcb3c8,40,52),(0x79e655c74cc91b88,43,50),(0xc5091c7755a818,44,45),(0x1120a1a84f082e3c4,45,45),(0x2850d4ca4ec0ed90,45,47),(0x2add773baaf70e0b2,45,49),(0x19b72b6390f1c6796,45,51),(0x15eb4c0d170935c8,47,47),(0x53ef1232120c9d30,47,49),(0x53ef1232120c9d30,47,51),(0xb48ffe027aab760,52,54),(0xddc03919e55e750a,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4b5046260efbe8,![14,-8,-23,25,20,11,14,-40,11,-38,20,14,-38]),(0x762776bffb21a0,![3,-12,-40,-32,0,2,-8,29,2,17,14,-8,-12]),(0xb41f1aa60492c0,![29,30,-35,0,6,-9,5,-40,-9,7,6,5,7])]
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
theorem conclusion : AffineWireTree.Solves t12051 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12051

namespace W113Vega13.C00.N12052
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12052
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12052.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x313337afcf6,0x1001010111112,[.raw 2 0x1f77557 20 0x12a012901280127012614215a1a01af0f013402]⟩,⟨2,0x3eb7afa01ca,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x474cc067a34,0x1001010111102,[.raw 2 0x1f7755f 17 0x534052f0a23041a0418020e0a0d013002]⟩,⟨2,0x10bbb0377e,0x110101010002,[.raw 2 0x35dddff 10 0x134020404012e020304]⟩,⟨2,0x24453c87856,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x91e777df98,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0x901572b17ec,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x16669762794,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x6d2d7f79b1c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x4513f8c0f18,0x211011000011,[.raw 2 0x3d75ff5 8 0x132020133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12052.length) := [(0x21c6300d4c70,2,16),(0x78f711e8b12,2,52),(0x76c7519d135b,3,3),(0xa8b78ee8b40,3,13),(0x1e3251b0e8c4,3,14),(0x283242a05900,3,15),(0x1bc07e079a40,3,24),(0x20918fd0f8e0,3,26),(0x21634ab5fc74,3,32),(0x5046462fdeb0,3,33),(0x5500a1dad558,3,51),(0x19c5d860bfa,4,39),(0x81193feccae6,4,45),(0x469dbb131538,4,48),(0x75252919df70,4,52),(0x2c153c038482,7,45),(0x1ad143347284,9,49),(0x871f5ec27b8,10,16),(0xf9ac0279380,10,31),(0x2a8c19dc5012,10,48),(0x25153f35f3c6,10,50),(0x1326b95b4f62,10,51),(0x151ce6ce634c,10,52),(0xf7285f82652,11,45),(0x3516e504598,12,13),(0x19830897a14,13,13),(0x348b3f3b8d8,13,26),(0x32239bf13b0,13,43),(0x3cbff1d118,13,49),(0x10fae12e5d3c,14,35),(0x1bf5842e2ea4,14,36),(0x14a36ef29ed4,14,49),(0x1353dbe5ab0e,14,51),(0x11330c293524,15,35),(0xab9bcaa6e66,15,45),(0x24db11e0ec0,16,24),(0x69638bb1adc,21,35),(0x80d866ebd56,22,49),(0xabec342cee0,24,24),(0x350442fc3a5c,24,35),(0x4e2501766c,24,39),(0xa8385a9cdc,24,50),(0xd63d7efb56c,24,52),(0x47242f63d4,25,32),(0x3c23b82e398,26,32),(0x3fa33b6e1b58,26,35),(0x711cdd818a6,26,49),(0xd0925cf15d0,29,49),(0x7182e894034,29,50),(0x1933e5245248,31,35),(0x34193b7c8cc8,32,35),(0x2175b1f13c5c,32,36),(0x31d4a4fa870,32,44),(0x96261173898,32,45),(0x10eba49c4294,32,49),(0x27e2acbe62a,32,51),(0x997674298e0,33,35),(0x92b5724d976,33,48),(0x12cb609a3ab0,33,51),(0x69409c9abb4,35,49),(0x203fdee35d26,35,51),(0x7f81a36cce2,43,50),(0xee387f3c1fd,44,45),(0x3c01db21e2c4,45,49),(0x2c9e3680ed9,45,50),(0x232b298c4f8e,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x43df3baeee4,![0,0,4,0,-1,1,1,-4,1,-1,-2,1,-2]),(0x9a6efd5bb29,![2,2,-4,-1,2,0,0,-4,0,0,0,0,0]),(0x1fe12438c,![33,33,19,-40,-27,-31,17,22,-31,3,13,17,2])]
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
theorem conclusion : AffineWireTree.Solves t12052 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12052

namespace W113Vega13.C00.N12057
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12057
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12057.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x6244c67268078e402c5510,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xc774c66fe3392539f6886,0x1000210111100,[.raw 2 0x1ff755f 10 0x1320207040130020904]⟩,⟨2,0x4107e021430cf387e2b84,0x111211000011,[.raw 2 0x3575ff5 10 0x1300209020706013202]⟩,⟨2,0xdfb510430a8c85a830a4,0x111201000011,[.raw 2 0x357dff5 10 0x1300209040132020704]⟩,⟨2,0x16e6bc6e76ab76364da5ca,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x1a78d535d7fb2e7be612c8,0x1001210111000,[.raw 2 0x1f7757f 10 0x12d0207040130020204]⟩,⟨2,0x13bb175cfb6631912dda40,0x110201000111,[.raw 2 0x35fdfd5 10 0x130020204012d020704]⟩,⟨2,0x198b46e61d8b99cfed0538,0x1001010110120,[.raw 2 0x1f775df 8 0x135020130020304]⟩,⟨2,0x4fc383c249ac337b3fb26,0x110211000111,[.raw 2 0x35f5fd5 10 0x1300207020206012d02]⟩,⟨2,0xe5157e9972ccdc15f7e88,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x1cc427be5e2f718658f60,0x1011021000011,[.raw 2 0x1d7dff5 6 0x12b02013402]⟩,⟨2,0x4a5839ae2606b34d4d118,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1010e012c6498d37dc6620,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0xc10e1392552ece7bc6dc,0x110101001021,[.raw 2 0x35ddf7d 8 0x130020304013502]⟩,⟨2,0x36165bd1d438203857704,0x110101021001,[.raw 2 0x35ddf7d 6 0x12f02013502]⟩,⟨2,0x2f4460564329712abba9e,0x1001010120110,[.raw 2 0x1f777d7 6 0x13502012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12057.length) := [(0x8b1910b9697cdc55426ae,2,39),(0x2ba9bbdc481ba4cb99b74,4,39),(0x20b42aaf67a3519dffd02c,13,13),(0xb855d4764de38c2cd558c,13,25),(0xfca459fecd7bdad17d9f20,13,35),(0x1700a2ee9db3253810e5332,13,45),(0xc9fb82452ab04e5c2db898,13,51),(0x2c093d4c3cf9168c0d4732,14,51),(0x3d5fae6455fbdafd79908,14,52),(0x12b901fe976e4f4cef5714,15,35),(0xd2f5319d735bfa724c594,16,24),(0x21e91176257647b8bd843a,16,50),(0x37e1a536b74c0550abc798,16,51),(0x2c534de9d04de12a2f52d4,17,35),(0x9b5a790ba5bf2604c5fb2,18,51),(0x2c1141db7b93e1675c5dc,22,30),(0x28df9f3a3bf344c0a30276,22,48),(0x3cfd20bf4bf48e42146d3a,22,51),(0x1160a4dede21b36f475988,22,52),(0x12f8365f9efa0be3784e38,23,32),(0x3e576b4e027373c1d6b308,24,24),(0x3356efc8730704dcc47500,24,30),(0xbf919705c2311a7e416ac,24,36),(0x18ce29ac1608bb4e30acc,24,40),(0xe21394bb22ae8bb9560818,24,45),(0xd73d08b3472282d4e4f12e,24,48),(0x11322e1776a0851b28939a,24,52),(0x127430a0ff9a53693affbc,25,29),(0xacf1ae6744aa83651d6d2,25,45),(0x5e3b89cf89ee04e285c8,25,49),(0xbd5e706b68f42decc85504,26,35),(0x4b035a0cdb7d4c2a7574,26,39),(0x601637e12268bce6db901c,26,45),(0xacd0304d750ad437a10a,29,39),(0x386baa7e25d5e4be68b08,29,45),(0x6fb2a6e6a6bfdc68b18c84,29,48),(0x29855abed4fc4e58fcbda0,29,52),(0x19842962464dd7a3114d32,30,43),(0xd26c156bd7c3ee91d9f90,30,47),(0xf62e8046c156cfc03601c,31,32),(0x19172e64b4b6b1bc89c5b4,31,49),(0x1bbfc7679985f42c7e9362,31,50),(0x21638450a5017db49c532,32,39),(0x49c93596e1bbcb582cd2,32,40),(0xc7c7355bcc165fc90b1d2e,32,45),(0x60eaf6ed8b341f1ea9674e,32,48),(0x4d23b0774d89022149f592,32,52),(0x14336c0b5114392bbba451c,33,35),(0x6384a93e36ca1e42fd9fc2,33,45),(0x1390858d213508581eb292c,33,48),(0x1ad616ed759bb3bfea4394,33,51),(0x105c0e6009f2af3788b82e,33,52),(0x7051d7680d80b21595be2,35,38),(0xab5f78cd1cad3fd192da0,35,39),(0x5deb57e52afa725be0094,35,40),(0x166b72abd817d650c44614,35,41),(0x208743d600681a7581b972,35,42),(0x455354dcfdad85527b087,38,43),(0x2b5e144af385e241159f7,39,49),(0x19900bf73ec2c17410a3e,39,53),(0x999aaa5977ec65093196,40,43),(0x477c5b682a593955d5e0f,40,51),(0x148db80dca7106ecef24f,40,53),(0x18b9a4eb5da42f885f421f,43,52),(0x457bee7e2ed5cc4bee3ed8,44,49),(0xf1978a907f3fcc045a3aa0,45,47),(0x4c20fa0de0094fd95e7eeb,46,50),(0x3fcce6a01dc3d52fbd24ae,48,53),(0x3da542d254a4ac493aee90,49,50),(0x2cd856ea0134858d6ed17c,49,51),(0x3822f3197ed0f1e7a4674a,50,50),(0x6cb3e1f03dc3e0f3bc958,50,52),(0x70a67efbe220bffd834dfa,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x126900b95898fdc19e6c,![22,-22,-4,0,-15,16,-13,19,16,-4,21,-40,-30]),(0x145323706c68005bfb60,![9,-28,-27,1,38,-12,-23,40,-12,-26,27,19,31])]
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
theorem conclusion : AffineWireTree.Solves t12057 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12057

namespace W113Vega13.C00.N12058
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12058
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12058.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3936cec31c35c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x16700c2f52d2,0x1000200111100,[.raw 2 0x1fff55f 10 0x1320201300209020706]⟩,⟨2,0x1eeae823f158,0x111211000011,[.raw 2 0x3575ff5 10 0x1300209020706013202]⟩,⟨2,0xe616c64ff77c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x2889b1263230a,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x4751ae9dac82,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x81669034acce,0x1001010110112,[.raw 2 0x1f775d7 8 0x12e020404013502]⟩,⟨2,0x9b97e97c822,0x1000100211100,[.raw 2 0x1fdfd5f 12 0x13202013002230209020708]⟩,⟨2,0x16553d243a4e,0x1001210111000,[.raw 2 0x1f7757f 10 0x12d0207040130020204]⟩,⟨2,0x2ff71d724ebe,0x110201000111,[.raw 2 0x35fdfd5 10 0x130020204012d020704]⟩,⟨2,0x110c354e5d66,0x111201000011,[.raw 2 0x357dff5 10 0x1300209040132020704]⟩,⟨2,0xf757411f8ac,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x494f8b31bc20,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x420bd8ce600,0x110101001002,[.raw 2 0x35ddf7f 8 0x13502012e020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12058.length) := [(0x515b68befc016,1,45),(0xef06a3d06792,2,39),(0x614a3e1d4c2,4,40),(0x1352d11676d70,10,15),(0x1e4b37febc710,13,13),(0x1615e44c3fed8,13,35),(0xe116c78b09eca,13,45),(0x9715b38fa9fde,13,51),(0x1344ccecf1c1e,13,53),(0xbeb621ec7a84,14,14),(0xb50ac3123dd48,14,35),(0x1788306dcfab6,14,44),(0xfa03fe09c2a0,14,51),(0x9bcf80a069f0,16,32),(0xefd3933b89b6,16,50),(0x230c39f30a9b8,16,51),(0x12142739ed144,17,50),(0xf4bc46adffe6,18,51),(0x1bbd8fc5287fc,19,35),(0x4d4b4459db5c,21,43),(0x12142739ed144,22,48),(0xfeb195924dfc,22,51),(0x3f1872d98194,23,32),(0x886e04d2c0a8,24,24),(0x15782e4ca8c98,24,30),(0x243602d7dbdb0,24,36),(0x5e7cf4291058,24,38),(0xaca377a00cc,24,39),(0x24505cb4c4fce,24,45),(0x12596a1b858cc,24,50),(0x683244cd199c2,24,53),(0xe7685c7f0dd0,25,29),(0xd862ae56adbc,25,32),(0x5483f48ff12a,25,45),(0x6a3c3e01f1d2,25,51),(0x8722dbaeb674,26,30),(0x70d95356cb20c,26,35),(0x464ad8e80ee,26,39),(0x305bb287ba07a,26,50),(0x20da80fd07142,26,53),(0xc71e139abf48,29,30),(0x217569f523c80,29,45),(0x586cff7c3584,29,48),(0x1f539a2e3c72c,29,52),(0xf0e77387a270,30,32),(0x2ff51938c280,30,45),(0x108faa1e3cf60,31,35),(0x7ad38ad6acb2,31,50),(0x105803ae0a39c,32,36),(0x117382116258,32,41),(0x428cee0f9517e,32,45),(0x188fb279c1a74,32,48),(0x4d4b4459db5c,32,52),(0x390083af56ce0,32,53),(0xae37ddbba1764,33,35),(0x20663728b77ba,33,45),(0x9ebb9ca4e1c44,33,48),(0x40c68d6f0048e,33,53),(0xab4b4d174b22,35,39),(0xd95b781d4d2e,35,40),(0xe4c4e2d3a252,35,41),(0x19cbf62d8873,39,50),(0x3101aa54bb40,39,51),(0x1827855c148cc,44,49),(0x1ab5e6d7826e8,45,45),(0x2ec0b6647ce61,45,52),(0x11878984f8b41,50,50),(0x3fecb785d7ad7,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12058 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12058

namespace W113Vega13.C00.N12059
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12059
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12059.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x5d0d0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x23c06,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,9608,0x1000210111100,[.raw 2 0x1ff755f 10 0x1320207040130020904]⟩,⟨2,27134,0x2000110111100,[.raw 2 0x3fd755f 10 0x1320207040134020b04]⟩,⟨2,62491,0x2111001000011,[.raw 2 0x357dff5 10 0x134020b040132020704]⟩,⟨2,85735,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x237f9,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,6339,0x1001210111000,[.raw 2 0x1f7757f 12 0x12d0207040131012c012b06]⟩,⟨2,0x21224,0x110201000111,[.raw 2 0x35fdfd5 12 0x131012c012b06012d020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12059.length) := [(2457,0,0),(4983,0,1),(4207,0,2),(4678,0,3),(5023,0,4),(4529,0,5),(5334,0,6),(3792,0,7),(4593,0,8),(4869,0,9),(4500,0,10),(5012,0,11),(4211,0,12),(1994,1,1),(4790,1,2),(4674,1,3),(4374,1,4),(4959,1,5),(5338,1,6),(4085,1,7),(4955,1,8),(4882,1,9),(4531,1,10),(4344,1,11),(3768,1,12),(11753,1,40),(0x86177,1,48),(2082,2,2),(4657,2,3),(4952,2,4),(4441,2,5),(4751,2,6),(6302,2,7),(4455,2,8),(5267,2,9),(5052,2,10),(4312,2,11),(4978,2,12),(0xed5ad,2,45),(2341,3,3),(4664,3,4),(4686,3,5),(4666,3,6),(4674,3,7),(4672,3,8),(4709,3,9),(4658,3,10),(4661,3,11),(4680,3,12),(0x1ad23,3,17),(73085,3,44),(0x170849,3,47),(0x130e20,3,52),(2207,4,4),(4870,4,5),(4469,4,6),(4095,4,7),(4938,4,8),(4028,4,9),(4898,4,10),(4651,4,11),(4428,4,12),(0x4d0870,4,45),(2260,5,5),(4957,5,6),(4620,5,7),(4504,5,8),(5023,5,9),(4503,5,10),(4916,5,11),(4735,5,12),(2106,6,6),(4266,6,7),(4908,6,8),(4231,6,9),(3876,6,10),(4230,6,11),(4479,6,12),(2461,7,7),(4663,7,8),(4906,7,9),(4424,7,10),(5213,7,11),(5249,7,12),(0x2fd87,7,29),(0x1f2931,7,32),(0x75fef,7,52),(2233,8,8),(5028,8,9),(4473,8,10),(4884,8,11),(4771,8,12),(2199,9,9),(4177,9,10),(4141,9,11),(4484,9,12),(2427,10,10),(5188,10,11),(5522,10,12),(1960,11,11),(4628,11,12),(0x2b6d5,11,32),(0x5a7c7,11,52),(2472,12,12),(0x2aa5c,13,13),(0xbadbb,13,35),(0xf0d2a,13,45),(0xc7f16,13,51),(29977,13,52),(0x2311d,14,35),(0x2d922,14,51),(47944,16,24),(0x6ba1a,16,35),(0x52e7c,16,51),(87,18,30),(0xd5447,19,35),(0x23a8f,19,51),(0x744a2,22,35),(11304,23,45),(9423,23,49),(99656,24,30),(0x6bdf9,24,31),(15432,24,39),(0x127d37,24,45),(47460,24,50),(4125,25,29),(5133,25,32),(0x4af58,25,45),(53310,25,49),(58178,25,52),(7716,26,39),(0x76d62,26,48),(0x2f331,26,51),(0x4a7a7,27,35),(0x21dd5,28,51),(41767,29,35),(1788,29,39),(0x90aa1,29,48),(48411,29,51),(8936,31,49),(3731,32,39),(0xca91c,32,45),(0xb00ae,32,48),(0x1b6a7d,33,35),(0x14b49d,33,48),(0x4ed9b,33,51),(0x159e1e,35,37),(23299,35,39),(35486,35,40),(0x930b5,35,43),(0x1b09a7,35,51),(0x90715,36,49),(5909,38,52),(38930,39,44),(1071,39,47),(35606,39,49),(23623,39,51),(46274,39,52),(1776,40,50),(0xa2689,44,45),(0x3b5d3,44,48),(2160,44,49),(47823,44,52),(0x234e7,45,50),(42365,46,50),(0x55f85,48,49),(0x1418e2,49,50),(0x3d76b,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(242,![20,-12,-19,0,-10,16,-5,20,16,-19,19,-40,-20]),(19,![9,4,17,0,-18,10,29,-12,10,27,-40,-16,-38]),(289,![6,-24,40,0,-25,13,1,-29,13,-5,-17,-2,-18]),(111,![11,26,8,0,-6,4,-40,-2,4,-30,-11,-1,21]),(971,![29,16,-33,0,8,4,14,-40,4,-13,-1,-3,-21])]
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
theorem conclusion : AffineWireTree.Solves t12059 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12059

namespace W113Vega13.C00.N12064
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12064
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12064.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x55d38,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,20384,0x1000210111100,[.raw 2 0x1ff755f 10 0x1320207040130020904]⟩,⟨2,37835,0x1001010111120,[.raw 2 0x1f7755f 8 0x134020304013002]⟩,⟨2,18957,0x111201000011,[.raw 2 0x357dff5 10 0x1300209040132020704]⟩,⟨2,839,0x111211000011,[.raw 2 0x3575ff5 10 0x1300209020706013202]⟩,⟨2,0x1a9b6,0x1001010110120,[.raw 2 0x1f775df 8 0x134020130020304]⟩,⟨2,49568,0x2111001000011,[.raw 2 0x357dff5 12 0x1350130012b060132020704]⟩,⟨2,74941,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,14395,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,98464,0x1001210111000,[.raw 2 0x1f7757f 12 0x12d0207040131012c012b06]⟩,⟨2,17675,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x19b33,0x110101001021,[.raw 2 0x35ddf7d 8 0x130020304013402]⟩,⟨2,49247,0x110201000111,[.raw 2 0x35fdfd5 12 0x131012c012b06012d020704]⟩,⟨2,51903,0x110211000111,[.raw 2 0x35f5fd5 12 0x131012c012b020708012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12064.length) := [(3362,0,0),(6056,0,1),(6729,0,2),(7683,0,3),(7958,0,4),(7577,0,5),(7778,0,6),(6707,0,7),(7524,0,8),(7612,0,9),(7012,0,10),(7235,0,11),(6942,0,12),(2710,1,1),(6470,1,2),(8274,1,3),(8811,1,4),(7517,1,5),(7724,1,6),(6276,1,7),(7526,1,8),(7643,1,9),(7356,1,10),(7859,1,11),(7229,1,12),(2872,2,2),(6715,2,3),(7616,2,4),(7318,2,5),(8900,2,6),(7742,2,7),(7333,2,8),(8532,2,9),(7540,2,10),(7987,2,11),(6006,2,12),(2925,3,3),(6193,3,4),(6720,3,5),(7948,3,6),(8688,3,7),(6733,3,8),(7454,3,9),(7978,3,10),(7497,3,11),(6878,3,12),(0x75979,3,13),(0x33a5f,3,14),(0x34d395,3,47),(0x4d3e6,3,50),(0x10dd94,3,54),(3118,4,4),(6490,4,5),(6545,4,6),(8266,4,7),(6427,4,8),(6396,4,9),(7935,4,10),(7114,4,11),(8220,4,12),(0x16066a,4,45),(3522,5,5),(7619,5,6),(7684,5,7),(7052,5,8),(7217,5,9),(7403,5,10),(6965,5,11),(7159,5,12),(2942,6,6),(6278,6,7),(7642,6,8),(6465,6,9),(6108,6,10),(6145,6,11),(7465,6,12),(2922,7,7),(7671,7,8),(6822,7,9),(6592,7,10),(6981,7,11),(7796,7,12),(0x3dcb2,7,29),(53112,7,32),(0x285a51,7,47),(0x8ba89,7,49),(0x397848,7,51),(0x1c7688,7,54),(3553,8,8),(7198,8,9),(7442,8,10),(7002,8,11),(7130,8,12),(3267,9,9),(6843,9,10),(6494,9,11),(7846,9,12),(0x35214,9,35),(3428,10,10),(7347,10,11),(7499,10,12),(3630,11,11),(8092,11,12),(12250,11,32),(0x223c0b,11,35),(3326,12,12),(70253,13,13),(0x103ef5,13,35),(5113,13,38),(4985,13,39),(0x2cb79,13,55),(13002,14,30),(47780,16,47),(59038,19,35),(0x5889e,21,35),(66423,24,24),(0x4edf5,24,30),(0x51447,24,50),(0xdce0a,24,51),(0xf7c98,26,35),(0x6f9d1,29,48),(0x3c1d4,29,51),(0x26449,29,55),(0x2e0c2,30,31),(0x524d3,30,35),(27583,30,55),(30017,31,31),(17518,31,39),(16805,31,49),(3517,32,39),(0x59cfa,32,45),(0xad650,32,48),(0x9ac6d,32,51),(80768,32,55),(0x109963,33,35),(31,33,39),(0x26f42,35,38),(7312,35,39),(65478,35,41),(79004,35,42),(0x14092a,35,52),(2691,39,52),(6577,39,53),(6135,39,54),(9083,39,55),(5490,40,52),(24170,43,43),(64691,43,49),(0x2ea70,43,52),(25454,44,45),(0x168e4c,44,48),(0x5d4d9,44,49),(0x228be,44,51),(37993,48,52),(0x18c7dc,48,54),(22614,48,55),(0xe0c41,49,50),(0x3faa8,50,53),(0x23cb3,51,52),(0x12c9a3,51,55),(54552,52,55),(0x461f8,53,55),(48034,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(259,![15,-21,19,-2,-40,18,36,-10,18,17,-29,-37,-33]),(77,![12,36,-12,-4,17,15,-31,8,15,15,-32,9,-40]),(168,![24,-17,-28,4,20,15,-4,32,15,-40,7,-39,0]),(324,![16,27,40,6,-25,-2,-36,-8,-2,-28,-10,-21,23]),(286,![17,31,-8,-40,-32,-15,17,40,-15,2,20,3,-6])]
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
theorem conclusion : AffineWireTree.Solves t12064 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12064

namespace W113Vega13.C00.N12066
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12066
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12066.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x672a647aa3845ddfb9e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x2209dafce7fd9e7e96,0x1000200111100,[.raw 2 0x1fff55f 10 0x1320201300209020706]⟩,⟨2,0x43b88dedf57e43ac8,0x2100100111100,[.raw 2 0x37df55f 8 0x132020b04012b02]⟩,⟨2,0x29adbc70559dad9469e,0x1001010110120,[.raw 2 0x1f775df 8 0x134020130020304]⟩,⟨2,0x2a1d42005174f634cc,0x1001010111120,[.raw 2 0x1f7755f 8 0x134020304013002]⟩,⟨2,0xac4abfba509bb15208,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x162c5ab61d8626d5912,0x1001200111000,[.raw 2 0x1f7f57f 32 0x12d02019b3801a0370a321430052e052c052a3821401f041b0215040e02c019]⟩,⟨2,0x32d3e89355d21e473e,0x1001210111000,[.raw 2 0x1f7757f 12 0x12d0207040131012c012b06]⟩,⟨2,0x1c55b1549826af35540,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x2a0d327b569d5453dc,0x111211000011,[.raw 2 0x3575ff5 10 0x1300209020706013202]⟩,⟨2,0x1024cd47b308a4128a8,0x110101001021,[.raw 2 0x35ddf7d 8 0x130020304013402]⟩,⟨2,0xf4c616fbfa94867c80,0x110201000111,[.raw 2 0x35fdfd5 12 0x131012c012b06012d020704]⟩,⟨2,0x10fabdc99b4c2ceba42,0x110211000111,[.raw 2 0x35f5fd5 32 0x19b3801a0370a321430052e052c052a3821401f041b0215040e02c019012d02]⟩,⟨2,0x550cd4b7aa4a201e64,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x13801350130060137020304]⟩,⟨2,0x57bf882e67d559e9b0,0x1001000211011,[.raw 2 0x1f7fd75 14 0x1380131012d0223080137020604]⟩,⟨2,0x19c52da31b29a7f6016,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x138020137020304]⟩,⟨2,0x23c1d3ad1a9dc2979c,0x1001021011011,[.raw 2 0x1f7dd75 8 0x138020304013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12066.length) := [(0xf8b983c45ee7082fdc,2,39),(0x12fc339382afe80cf80,3,38),(0x71fa22afc9de787fda,3,40),(0x6591d3633667c808e,3,42),(0x1d475cbcecc3753eeec,4,40),(0x5b421fe37d0d0e864fa,11,54),(0x1ad8662377215ac61924,13,35),(0x2ef91638bf79cf8311a,13,43),(0x3aa4547a02777e11814,13,45),(0x185b8bdcdd8cdeee852,13,47),(0x68e0ddd534ee351f360,13,53),(0x372ec820a3121a098d0,13,56),(0x38e26fa45c0792734e,15,47),(0xd94c5ed408fafd5b36,16,43),(0x25ed97bd4633abfd3d0,16,53),(0x17bc5c53f7f3f14e794,16,54),(0x7576ed29b94c8d54ec,18,52),(0x3fca66b35d7ee05fe98,19,35),(0x1a3fed652788e38ae18,22,55),(0x6fae2278e9764cbc70,23,32),(0x1a98fdb09074c408d28,24,30),(0xe841fb1d17800ffa3c,24,32),(0x1b79e8d49b6b585ad6e,24,45),(0x44aa6ea382fc8e1ed34,24,48),(0xcb931ee4171883e3890,24,51),(0x17f2b6e78c36e98b880,24,55),(0x23a2f5d32b63d5e25f0,25,32),(0x1496693707224c117e,25,51),(0xe5a10f3f6f86e5b83b0,26,35),(0x39897f1f8167edf7f98,26,50),(0x1cc0997983e2913b6c,27,30),(0x330126da35bbbf033c8,27,35),(0x310b22d82042c079be4,27,48),(0x3e0d4fe27deff16a2d4,29,35),(0x5268eb1722651d23c,29,40),(0x9c757c0db00ad9106,29,44),(0x272aa0c185f4a383582,29,45),(0x31d3688f10ad54291ee,29,48),(0x1afd6b4ab4ce6079a70,29,51),(0x584fd6a79425a95dabe,29,56),(0x120313a4b82eae62914,30,44),(0x24094c653d535891934,31,31),(0x47f26d6cb6223cd5bc8,31,55),(0x1d41f0bd5af7b4541e,32,39),(0xa4a8029f19481f57de,32,44),(0x88d1b7d09dc15263a08,32,45),(0x3939b737625fc20844,32,51),(0x11c84949b16d09188be,32,55),(0x7b910cb3c99352097a0,33,35),(0xd99fa9a3dfedbdab930,33,48),(0x64ddc1556a1bd4f946,35,38),(0x200c7613a2e10c7e70,35,39),(0x1874cbf2a4d95d446c,35,41),(0x2b6f19351f2e78867d6,35,42),(0xad1f499fd88ab0f2e8,38,45),(0x2a6d4d9659ac21279,39,43),(0x635dd74d2324a33707,39,49),(0x681d0a0e6ddf952ba,39,54),(0xbbf17b75f5474887e,40,47),(0xf1c9ad6d235b4b14,40,49),(0x44dd01510d0d2fe1be,40,54),(0x19fe89f00e1d4f778,40,55),(0x9e333b600088bb2cf22,43,52),(0x7a63cd12fb2c9ae84b,43,56),(0x30ef92dfdd033191141,44,44),(0xb2df63759bfb0f3b170,44,51),(0x6b45579f29f8f6cf907,45,47),(0x28e1bcf3cb6f60b504e,47,55),(0x53f94a2e83818a97bc6,48,54),(0xa7b6d84ae890a8b5bf5,49,50),(0x6cb084c38c6b2fed067,49,53),(0x3b720285f0e90db4691,50,50),(0xe0d224ae41a79db3e4,51,56),(0x8b874d70052bfda7720,55,55),(0x24a28f375f6cb0319a2,56,56)]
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
theorem conclusion : AffineWireTree.Solves t12066 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12066

namespace W113Vega13.C00.N12067
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12067.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x14cd816ab56ef,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x145f44fc556a,0x1001010111120,[.raw 2 0x1f7755f 8 0x134020304013002]⟩,⟨2,0x4c0b16ee3c50,0x1001010110120,[.raw 2 0x1f775df 8 0x134020130020304]⟩,⟨2,0x2ead38cef62,0x120100111100,[.raw 2 0x37df55f 10 0x1380134012f06012b02]⟩,⟨2,0x1d9c5ea84edf,0x120100101100,[.raw 2 0x37df75f 10 0x138020134012f012b06]⟩,⟨2,0x25ecc8523a3a,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x34f1844f68cc,0x110101001021,[.raw 2 0x35ddf7d 8 0x130020304013402]⟩,⟨2,0x2a35e09d4926,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x343a03d70d84,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12d0205370a240221021f021b0219020e0f0f]⟩,⟨2,0x151fae386242,0x1001210111000,[.raw 2 0x1f7757f 12 0x12d0207040131012c012b06]⟩,⟨2,0x2a6d639b32bc,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013802]⟩,⟨2,0x23f5557a87fe,0x1021011010011,[.raw 2 0x1f75df5 10 0x134012f012b06013802]⟩,⟨2,0x305dd6800758,0x110201000111,[.raw 2 0x35fdfd5 12 0x131012c012b06012d020704]⟩,⟨2,0x2ce7bd72533c,0x110201001111,[.raw 2 0x35fdf55 10 0x1310206040133020704]⟩,⟨2,0x186e3d8e5b62,0x110211000111,[.raw 2 0x35f5fd5 19 0x5370a240221021f021b0219020e0f0f012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12067.length) := [(0x3e47b5485ce08,3,13),(0x1ae8e48fc4dc,3,17),(0x1cfb82acfe442,3,26),(0x18c2d2c8dd88,3,28),(0x1bcc14c25d42,3,38),(0x1aa995ea6b1f,3,40),(0x2a6c0201b8ad,4,40),(0x338fc886afd4,7,28),(0x179b2ab05c08e,11,54),(0x235169b74b50,13,13),(0x5001c9f75c4,13,29),(0x5ea44a76f032,13,43),(0x23d52168988a,13,45),(0x120bae4b7a0be,13,47),(0xc8310c41c458,13,53),(0x47b828e8b825c,14,35),(0x1368910d7e8,14,43),(0x754cdf230f81,14,52),(0x9fc67c0d9d0e,15,35),(0x138f1a351e94,16,24),(0x30e5f5665b6e,16,35),(0x32c87360a4be,16,53),(0x33de025634ac,16,54),(0x32c87360a4be,18,52),(0x591941a7d998,22,35),(0xc73f60b85b8,23,32),(0x52b1346327de,24,30),(0x39804a298048,24,36),(0x311cdc141d5,24,39),(0x14c2ce3bf16ef,24,45),(0x976c2af6db86,24,47),(0x94c7acf27192,24,48),(0x1f25c6d6cccf4,24,51),(0xe3653c93aafa,24,55),(0x313775a0f4d8,25,25),(0x88754404cd28,25,29),(0x9a8521a35a32,25,32),(0x2d9d04bde3c0,25,33),(0x26c08f68edd12,26,35),(0x940bd36a70,26,39),(0x1540f9b1670f6,26,50),(0x6f05fbd32c,27,32),(0x81f0fbe4dbf8,27,35),(0x2426c4cf06c0,30,31),(0x95f8688378f8,30,44),(0x814bb4fb76ac,31,31),(0x20df3043617a,31,32),(0x6e7996e01cac,31,35),(0x3b16a2115f28,31,43),(0x806e59fa3154,31,50),(0x2297b2e713354,31,56),(0x3502cc59b36e3,32,45),(0x17dab0ef8fe2,32,46),(0x435d6a01eda6,32,48),(0x5a2a4f519f9a,32,55),(0x1c6ac906e1e91,32,56),(0x8af03e39dfa0,33,45),(0x1a983d169244a,33,48),(0x5cbca0de618,35,40),(0x5e55b2c9a8a6,35,41),(0xe03d0188a04,35,42),(0x9a3269d1599,39,52),(0xee37c27ca81,39,54),(0x48f1b136b86,40,52),(0xd47540cc019d,43,52),(0x5d11b80e7c3a,44,44),(0x2f836bc70bc0d,44,48),(0x2b5e565e7d3,44,50),(0x2a7cdf3925958,45,47),(0x9577fbbf269d,45,53),(0x283ae1080260b,48,54),(0x5580205a65c2,52,53),(0x5fc79d74640d,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12067 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12067

namespace W113Vega13.C00.N12068
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12068
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12068.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xecbfc38737460,0x2000100111100,[.raw 2 0x3fdf55f 24 0x1320237361e353731552b01270a160a120a0e2a0d01a013]⟩,⟨2,0x36068a3ec387c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x93e44bb83986,0x2100100111100,[.raw 2 0x37df55f 21 0xa360f3519320a31021f0213020f040d1e11012b02]⟩,⟨2,0x4e43267accb2a,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x95c4e99e02dde,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x40afb69130e3a,0x2111011000011,[.raw 2 0x3575ff5 24 0x37361e353731552b01270a160a120a0e2a0d01a013013202]⟩,⟨2,0x39d446be13d3a,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x352b668012908,0x110201011001,[.raw 2 0x35fdd7d 16 0x12f02013601340131012d012b02020c]⟩,⟨2,0x5d42a4a6397da,0x1001010110120,[.raw 2 0x1f775df 8 0x134020130020304]⟩,⟨2,0x1bd37be2b0060,0x1001010120110,[.raw 2 0x1f777d7 6 0x13402012f02]⟩,⟨2,0xcc855050dbd0,0x2011011000011,[.raw 2 0x3d75ff5 21 0x12b020a360f3519320a31021f0213020f040d1e11]⟩,⟨2,0x15142f88b62a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x24dc758a898e8,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12d0201300207020206]⟩,⟨2,0x531f486c3dc80,0x1001210111000,[.raw 2 0x1f7757f 10 0x12d0207040130020204]⟩,⟨2,0x2f5b83f8bca30,0x110201000111,[.raw 2 0x35fdfd5 10 0x130020204012d020704]⟩,⟨2,0x14363f98bd838,0x1001210100110,[.raw 2 0x1f777d7 16 0x13601340131012d012b02020c012f02]⟩,⟨2,0x5ba09aab744ce,0x2111001000011,[.raw 2 0x357dff5 12 0x1350130012b060132020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12068.length) := [(0x6bbce77d39ee68,3,13),(0x1483b4847b1760,3,26),(0xc253819162290,3,30),(0x2972379799d1e,3,38),(0xc2c09574bef2,3,39),(0x8da050f13399c,13,13),(0x27166fec85f24,13,22),(0xc7c532b86a20,13,26),(0x109b561972d48,13,29),(0xa26d1bce2d0,13,40),(0x18fe863566b44e,13,45),(0xb7500d411b0c,13,47),(0x7118df1e74ae0,13,53),(0x4012bf8bf4cf0,14,14),(0x56dd1a1cf4c5f8,14,35),(0x64163fab6130e,14,43),(0x28ce7602ea,14,48),(0x6a932ad65e732,14,50),(0x13e34ce5b10c5a,14,54),(0x109b561972d48,15,24),(0x15d7d1777921c,16,26),(0x730bdf6991c4,16,31),(0x264b3ab05ada0,18,53),(0x359df6c7d4b38,20,24),(0x654f304c10e7c,21,32),(0x47d5c6127bd0e,21,43),(0x678c9f787bf70,22,31),(0x126d56aecb0a0,22,32),(0x1f43c6c7be9b0,22,52),(0x253053e28e6f0,23,32),(0x1f43c6c7be9b0,23,52),(0x6098a9e578218,24,24),(0x1c81b7cc8b962,24,43),(0x306020b0fd8106,24,45),(0x1b257316f4f960,24,54),(0x144387c5b09cbc,25,29),(0x264b3ab05ada0,25,43),(0x54ae2f9779858c,26,35),(0x31d76027888bc4,26,50),(0x139637ce6cb966,26,54),(0x3a7884bc0672c,27,43),(0x3beb9dc99017c,28,32),(0x178a7c57204ca,29,53),(0x2984573f9f134,29,54),(0x4a598a4fe6fec,30,32),(0x3a67a06821f90,31,31),(0x4ec9e483e2862,31,49),(0x2022827ef31040,32,45),(0x264b7c66ae930,32,46),(0x19d73912537bd6,32,48),(0xf9206924cb2b2,32,49),(0xbf5161b7874ea,32,50),(0x1cd00e15f7f70a,32,54),(0x1adb5df226b68c,33,35),(0x17705ef7f0da,33,39),(0x6c1036296fe7e,33,45),(0x31c2f52fe9f6b0,33,48),(0x12f8c310ffaee0,33,49),(0x1b08f7fd64c0ee,33,53),(0x68311cf2d22fa,33,54),(0xf532f5142a72,35,38),(0x3aaedbd348ee2,35,40),(0x5ba7e9debbf08,35,41),(0x1192c91b227aa,35,42),(0x28dca22288823,39,52),(0x8c806c9b7bb5,39,53),(0xcde4f88ca9a5,40,47),(0x2da32606b1a65,43,52),(0x1aaaf804669844,45,47)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t12068 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12068

namespace W113Vega13.C00.N12071
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12071
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12071.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x814f334c70fb9a8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1de57dc17a4b23c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x132020137020704]⟩,⟨2,0xbc9dcb65cca7c8,0x1000210111100,[.raw 2 0x1ff755f 10 0x1320207040130020904]⟩,⟨2,0x43dd078589ac9d1,0x1001010110120,[.raw 2 0x1f775df 8 0x134020130020304]⟩,⟨2,0xb51f5572fe75d,0x1001010111120,[.raw 2 0x1f7755f 8 0x134020304013002]⟩,⟨2,0x214a455edefd8ca,0x111001020011,[.raw 2 0x357dff5 8 0x137020132020704]⟩,⟨2,0x3008b4cf680fff8,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x12b40b7c8033d6e,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x1ffc1c346ed127e,0x1001200111000,[.raw 2 0x1f7f57f 28 0x12d0255351e31372e552c012a0a212c1f161b160f0c0e160d01fa17]⟩,⟨2,0xb776533b832577,0x1001210110000,[.raw 2 0x1f775ff 10 0x1330207040131020604]⟩,⟨2,0x22d7282e4d81c57,0x1001210111000,[.raw 2 0x1f7757f 12 0x12d0207040131012c012b06]⟩,⟨2,0x26937b9196992a2,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x36edbd0beb9046,0x110101021001,[.raw 2 0x35ddf7d 6 0x12f02013402]⟩,⟨2,0x8d5f0cf51e307c,0x110201001011,[.raw 2 0x35fdf75 23 0x130020304053705350533052e052c0618020f020e0f11]⟩,⟨2,0x6055af8b806bbe,0x110101001021,[.raw 2 0x35ddf7d 8 0x130020304013402]⟩,⟨2,0x88ddc50535ab2a,0x110211000111,[.raw 2 0x35f5fd5 28 0x55351e31372e552c012a0a212c1f161b160f0c0e160d01fa17012d02]⟩,⟨2,0x1ab9216af21bdee,0x110201001111,[.raw 2 0x35fdf55 10 0x1310206040133020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12071.length) := [(0x1530befd4be8858,2,39),(0x50d8dd74f62da24,3,27),(0x6755414ac225a70,3,33),(0x16f355cf41852a8,3,38),(0x400c046ec8c260,3,39),(0x26aa5a283b27b85,3,41),(0x3a3ab49939dbc8,7,15),(0x28b4a0a43a7b096,7,38),(0xbbe9d7fc36cd9a,7,40),(0xdc9726218cd00be,7,47),(0xea88a153b0fab4a,7,49),(0x11947c46e44c8194,11,33),(0xbe7c8cbc7d9e1ea,11,55),(0x41bc7ad60a9dea0,13,13),(0x19ad732e128364,13,40),(0xefe4c02d4ebeaf8,13,45),(0x84f98ebca6aa62,13,47),(0x1e318933fcfef160,14,35),(0x20d1f7ce82dbe8,14,39),(0x10748fda9dcd316,14,54),(0x112a4b13b99d15e,15,47),(0x30d8742969b558,17,44),(0x6200fc93f4df0ec,18,50),(0x3643577fb06a92c,21,35),(0x2582c20d02bca4c,24,30),(0x654132857208374,24,36),(0x6815294ad839cc8,24,44),(0x20af3307f9be2e64,24,45),(0x2ae87dfd94b7e8a,24,48),(0xb84c603c51a1caa,24,51),(0x46dff15282ea320,24,53),(0x12b264dd322c9aa,25,51),(0x112de2c0fdfb6c8,25,55),(0x1cce8bc187fc9d8c,26,35),(0x829eb52e8b627ec,27,35),(0x6aa4add6fb5091c,27,44),(0xa457ad429454cce,27,53),(0x1382171d346886e,28,44),(0x112a4b13b99d15e,28,53),(0x9d0269ab87e822e,29,53),(0x6d4892238fd13a8,31,49),(0x59f5070310a648c,31,50),(0xa6f29173c4706,32,39),(0x827e6b0528716c6,32,45),(0xb099c03931b929c,32,48),(0x27c08d3de22ac570,33,35),(0x2e462c73b1a832a,33,45),(0x167f57221b41feae,33,48),(0x300e7cbbece7b2c,35,38),(0x3d4a14d70a9538,35,39),(0x6ca240b83c8843e,35,41),(0x6bf38d2e3fd5ca,35,42),(0x236ff8a9417519,38,53),(0x520a4a7d6c27c,39,44),(0x1a15e6ba16b18f,39,54),(0x52b5f041175072,39,55),(0xa904bcd02aae,40,55),(0x375ef4887646f71,43,54),(0x2fbd2261fdc2a15,44,44),(0x30c539c90305513,44,46),(0x375ef4887646f71,44,49),(0x1b35ccf1e715b93a,44,51),(0x5fc3c0900089278,45,47),(0x377e49e71f215b23,45,55),(0xb59737f2a09a94e,48,52),(0x191242ddc67b4c85,48,55),(0x9bcfa058690b8a1,49,50),(0x914b18197d5db48,50,50),(0x45878caeaf9b787,51,53),(0x42be31613c573f8,53,55),(0x14b4c07f51da6c7c,54,55),(0x2102ece0a855fc,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12071 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12071

namespace W113Vega13.C00.N12072
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12072.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xa7ffbbfbaa,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x12792e549cb7c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x971c7b11506,0x1001010111120,[.raw 2 0x1f7755f 8 0x134020304013002]⟩,⟨2,0x28e4d3e59512,0x1001010110120,[.raw 2 0x1f775df 8 0x134020130020304]⟩,⟨2,0xa5621dcc8b0,0x1001010100112,[.raw 2 0x1f777d7 6 0x12e02012f02]⟩,⟨2,0x44752c9cb8a6,0x1001010120110,[.raw 2 0x1f777d7 6 0x13402012f02]⟩,⟨2,0x1c9a4ff9cfc6,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x989412d1d50,0x110201011001,[.raw 2 0x35fdd7d 12 0x12f02013701340130020908]⟩,⟨2,0x10734a596b4a,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x2c35d2ff45ae,0x1001210111000,[.raw 2 0x1f7757f 12 0x12d0207040131012c012b06]⟩,⟨2,0x48d26ac00b4,0x1001210100110,[.raw 2 0x1f777d7 12 0x13701340130020908012f02]⟩,⟨2,0x36a8ce5322,0x110201010011,[.raw 2 0x35fddf5 12 0x1340130012f060137020904]⟩,⟨2,0x15b046cd81cc,0x2111001010011,[.raw 2 0x357ddf5 19 0xa3605330531052b04200216040d0f0f013702]⟩,⟨2,0x7dbe3dddf530,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x15d9ff151fa0,0x110201000111,[.raw 2 0x35fdfd5 12 0x131012c012b06012d020704]⟩,⟨2,0x102c09456948,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12072.length) := [(0xa2bdcbf1bcc,2,39),(0x11c0cdcb0b098,2,44),(0x37f72880bf018,2,48),(0xafc36b2abcc4c,2,55),(0x3269ddcd71d58,3,13),(0x1f936329e0abc,3,26),(0xd09bae54f6e4,3,31),(0x57943feeae78,3,38),(0x56f22a9312a0,11,26),(0x63507845212c,13,13),(0x3fc751b35ea,13,38),(0x985ffafc6212,13,45),(0x383bb35894d2,13,54),(0x2f39adfdb1bc,14,14),(0x339287452ed0,14,31),(0x38a97147443c8,14,35),(0x1b4042b5e64,14,39),(0x18a07b027996,14,54),(0xd23ce121212c,15,35),(0x410395a4e0c8,18,32),(0x85d57c31ecb4,19,35),(0x1292f0bb433cc,21,35),(0x20ab831a0e38,22,31),(0xaf82b46b904,24,24),(0xd3e3d5be5720,24,30),(0xa2cb8344994,24,40),(0x2aa87be3742c,24,44),(0x2e86b40e8d4ec,24,51),(0x2b7915498950,24,53),(0x691e70909096,24,55),(0x2a0c2d06a03c,25,29),(0xe628b3f94634,26,35),(0x770fe0d2a8a4,26,54),(0x306448b316cc,27,32),(0x516fda59034e,27,43),(0xa24c08b411b6,29,44),(0x4238ad90d8a,29,53),(0x4238ad90d8a,29,54),(0x1163a21d6a20,30,32),(0x4d8a96df4210,31,32),(0x516fda59034e,31,49),(0x56f22a9312a0,32,34),(0x2c23ee970e8,32,40),(0x97b88cd3b74c,32,45),(0x6dcb38830876,32,48),(0xbb8ba561ade,32,55),(0x29551da8eda64,33,35),(0x3ef0a2d96d6,33,39),(0xfca86f9c751a,33,45),(0x267cc4b033ba4,33,48),(0x41c8e62014d0,33,49),(0x6d41fb699e20,33,55),(0xd553fad1cd6,35,38),(0xd199e176056,35,39),(0x2c89cee05294,35,40),(0x468ec500a17e,35,41),(0xd704ea7d9c2,35,42),(0x17923ac00696,39,52),(0x11b38f7ae4bf,40,47),(0x1cebe4bd73014,45,47),(0x188fa61cfd407,47,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t12072 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12072

namespace W113Vega13.C00.N12073
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12073
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12073.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2eaa58,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0xc9db4,0x1001010110120,[.raw 2 0x1f775df 8 0x134020130020304]⟩,⟨2,0xa8414,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,2530,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,26128,0x1001210110000,[.raw 2 0x1f775ff 10 0x1330207040131020604]⟩,⟨2,0x8d1f4,0x1001210111000,[.raw 2 0x1f7757f 10 0x12d0207040130020204]⟩,⟨2,0x6726e,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x6f0ee,0x110201001011,[.raw 2 0x35fdf75 27 0x130020304053605350f330a2c021b041a0618020f040e020d1915]⟩,⟨2,0x38944,0x110101001021,[.raw 2 0x35ddf7d 8 0x130020304013402]⟩,⟨2,0x4c584,0x110211000111,[.raw 2 0x35f5fd5 28 0x55351e31372e552c012a0a212c1f161b160f0c0e160d01fa17012d02]⟩,⟨2,0x5be90,0x110201000111,[.raw 2 0x35fdfd5 10 0x130020204012d020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12073.length) := [(0x654c8,2,30),(0x1c9148,2,31),(0x9e200,2,39),(0x595eb6,2,44),(0x228a6c,3,13),(0x88b404,3,26),(0x3af5c0,3,29),(0x65680,3,33),(0x156062,3,38),(0x150040,7,29),(0x64c224,7,32),(0x47ce08,9,44),(0x50d69c,11,26),(0x50d69c,11,32),(0x18522c,11,33),(0x1de540,13,13),(0x7264c,13,24),(0x957a40,13,35),(0x10546e,13,45),(0x1b05f8,13,54),(0x80b94,14,31),(0x42b58,14,54),(0xa93e4,15,54),(0x50d69c,21,35),(0x107688,24,45),(0x2de6aa,24,48),(0x522c0e,24,51),(0x286b4e,24,53),(0x26a4b2,24,54),(0x86e68,25,29),(0xa93e4,25,54),(0x1ab530,26,35),(0x1a8f60,26,36),(0x1ccc94,26,50),(0x117cea,26,54),(0x150040,27,35),(0x1f8060,29,53),(0x31e098,31,35),(0x150040,31,50),(0x2993ca,31,54),(0x31cbf8,32,45),(0x1f276e,32,48),(0x2d84b2,32,51),(0x3c884,32,54),(0x6a2804,33,35),(0x150040,33,36),(0x8ecc86,33,48),(0x79108,33,54),(0x2abb8,35,38),(0xad2f8,35,41),(0x6b576,35,42),(0x9a6b4,44,50),(0x454ba6,44,51),(0x2242ff,44,54),(0xbc958a,45,47),(0xbc958a,45,52),(0x1a0ee6,50,54),(0x2242ff,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t12073 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12073

namespace W113Vega13.C00.N12074
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12074
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12074.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x4156d4c0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x588d4ac,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x35fa1b0,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0x2c308faf,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x35fa1b0,0x110201000111,[.raw 2 0x35fdfd5 12 0x131012c012b06012d020704]⟩,⟨2,0x1545a361,0x1001010110112,[.raw 2 0x1f775d7 8 0x12e020404013402]⟩,⟨2,0x149cdf6,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12074.length) := [(0x6998f0d0,2,30),(0xe2f3f38,2,39),(0x17f5bf9fc,2,50),(0x1e39b6eb6,3,3),(0x16e02b588,3,13),(0x14da4544,3,25),(0x9a3c7c2,3,29),(0x3b8ef90,3,30),(0x1b56ed,3,39),(0x44fd26e2,3,45),(0x9820c36,3,52),(0x32a4f10,4,13),(0xcc2eec4,4,29),(0x28581bf0f,4,51),(0x20edd64cb,4,52),(0x14da4544,7,22),(0x20fa984c,7,24),(0x780f8624,7,32),(0xa658056,11,32),(0x27c8b46,11,33),(0x208a25e4,13,13),(0x3b2915e,13,29),(0xa93481a,13,32),(0x2e558a4c,13,35),(0x7e5b2b,13,47),(0x137f21d8,14,14),(0xeb8d3c4,14,31),(0x12c581eca,14,35),(0x18de4e38,14,50),(0x2144cde,15,24),(0x63ff452,16,32),(0x63ff452,16,33),(0xb370be4,18,35),(0x2939bec,22,31),(0x159c8c3a,22,35),(0x4f49da,24,24),(0x1174de8c,24,30),(0x14da4544,24,36),(0x4cd565a,24,38),(0x532c02b,24,43),(0x35cd3b44,24,51),(0x4dcc0ea5,24,52),(0x6bf4360,25,29),(0x135e2456,25,32),(0xd4477fa,26,30),(0x5d199aee,26,35),(0x532c02b,26,44),(0x207e0b3d,26,50),(0x10d60bd6,30,32),(0x2881880,30,33),(0x37316fbe,32,34),(0xf47604,32,39),(0x8f270b,32,40),(0x5dbab1,32,41),(0x54939785,32,45),(0x22708ac4,32,52),(0x9daf2f06,33,35),(0x7af96a7b,33,48),(0x381c0254,33,52),(0x2d24a13,35,39),(0x86eb0b5,35,40),(0x1323c17b,35,41)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t12074 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12074

namespace W113Vega13.C00.N12077
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12077
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12077.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x543b1,0x12011000011,[.raw 2 0x3df5ff5 23 0x134020a310a2d052c0a2304180211020e020d0a0b0f13]⟩,⟨2,0x22696,0x1100102111100,[.raw 2 0x17df55f 10 0x12c020c020306013402]⟩,⟨2,1068,0x1102100111100,[.raw 2 0x17df55f 23 0xa310a2d052c0a2304180211020e020d0a0b0f13013402]⟩,⟨2,29879,0x11012000011,[.raw 2 0x3d77ff5 10 0x13402012c020c020306]⟩,⟨2,21681,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x24146,0x1001210111000,[.raw 2 0x1f7757f 12 0x12d0207040131012c012b06]⟩,⟨2,0x1ad3a,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x31be5,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12077.length) := [(17530,0,0),(34351,0,1),(33570,0,2),(34519,0,3),(34897,0,4),(34540,0,5),(33964,0,6),(35834,0,7),(34582,0,8),(34043,0,9),(35771,0,10),(35002,0,11),(34221,0,12),(17598,1,1),(34997,1,2),(34490,1,3),(34270,1,4),(34476,1,5),(35190,1,6),(34275,1,7),(34467,1,8),(34656,1,9),(34755,1,10),(35062,1,11),(35158,1,12),(0x39f4b,1,47),(17517,2,2),(34178,2,3),(34287,2,4),(34785,2,5),(35395,2,6),(34102,2,7),(34749,2,8),(34680,2,9),(35004,2,10),(33995,2,11),(35995,2,12),(0x25ed6c,2,36),(0x1c354,2,44),(0x16e2ac,2,51),(17019,3,3),(0x1f1033,3,4),(34928,3,5),(34290,3,6),(34774,3,7),(34898,3,8),(34598,3,9),(34933,3,10),(34144,3,11),(34857,3,12),(73833,3,24),(0x6b582,3,26),(0x1412ce,3,45),(17423,4,4),(34749,4,5),(34107,4,6),(34975,4,7),(34802,4,8),(34749,4,9),(34386,4,10),(34715,4,11),(34218,4,12),(0x200ca,4,31),(0x64401,4,48),(0x39c312,4,52),(17369,5,5),(34585,5,6),(34634,5,7),(34697,5,8),(34791,5,9),(34311,5,10),(34558,5,11),(34548,5,12),(18006,6,6),(33537,6,7),(34595,6,8),(34359,6,9),(35212,6,10),(33448,6,11),(35576,6,12),(17522,7,7),(34658,7,8),(34888,7,9),(33904,7,10),(35389,7,11),(33517,7,12),(17350,8,8),(34811,8,9),(34333,8,10),(34559,8,11),(34521,8,12),(17493,9,9),(34191,9,10),(35306,9,11),(34968,9,12),(17490,10,10),(33874,10,11),(33885,10,12),(0x6ce4e2,10,36),(18523,11,11),(0x498bc,11,12),(0x1c550,11,14),(0x6c245,11,26),(0x63781,11,35),(0x8cf2d,11,45),(0x2c0a1,11,47),(0xaf9f9,11,49),(17482,12,12),(0x5981bc,12,35),(0x9213f,12,36),(0x1e5f61,12,44),(0x1456ce,12,45),(0x14fa64,12,49),(0x32bac0,12,51),(23640,13,47),(0x3b97e,13,48),(0x89a78,13,51),(0x358c9,13,52),(0x79187,14,44),(0x39272,14,49),(0x25016,14,51),(17166,15,31),(50357,15,36),(0x25efd,15,51),(5427,16,26),(0x639c8,16,35),(6054,16,36),(28515,16,47),(57051,16,51),(0x23179,17,44),(45325,18,35),(67974,18,45),(0x81f62,21,35),(0x84326,25,35),(271,26,39),(0x1ff0e,31,35),(0x59710,31,45),(0x677fe,31,49),(51878,32,51),(0x28540b,33,35),(0x11b623,33,48),(31186,35,40),(29583,35,41),(34069,35,42),(0x37634,35,44),(0xe814a,35,48),(0xf0b3f,36,45),(0x1e8be8,36,49),(2313,38,49),(5110,39,49),(0x1cb4ed,44,44),(0x30065f,44,45),(51955,44,47),(0x293180,44,49),(0x2289a2,44,51),(0x5984c,45,46),(0x2e33d4,45,51),(0x23fac,47,48),(0x1aa69,47,52),(0x58461,48,49),(0x171cd7,48,52),(0x23c3da,49,51),(0xc816a,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(297,![20,-11,-27,0,13,2,-40,32,2,6,-9,31,-25]),(703,![16,7,23,10,-6,-4,4,-24,-4,19,-40,16,-18]),(353,![7,8,-19,-40,-14,9,-6,-18,9,7,-5,-3,3]),(90407,![1,0,2,2,0,-1,4,-4,-1,-1,0,-2,2]),(206,![8,-3,17,15,-5,-6,39,-40,-6,-13,-4,-16,22]),(296,![13,-15,-16,6,7,-1,1,14,-1,-27,40,-39,-11]),(741,![9,0,32,40,21,-23,-8,29,-23,-8,7,20,15]),(356,![31,36,-13,-25,-25,-18,11,-8,-18,-18,34,40,-2]),(29,![5,3,-34,5,4,-7,-6,1,-7,21,3,-7,40])]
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
theorem conclusion : AffineWireTree.Solves t12077 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12077

namespace W113Vega13.C00.N12081
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12081
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12081.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,75573,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,60159,0x1002100111100,[.raw 2 0x1fdf55f 10 0x137012e012d06013202]⟩,⟨2,0x24f34,0x112011000011,[.raw 2 0x35f5ff5 10 0x132020137012e012d06]⟩,⟨2,0x25a16,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137022204]⟩,⟨2,26847,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,34203,0x110101011200,[.raw 2 0x35ddd7f 6 0x13702012e02]⟩,⟨2,0x3170a,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,35343,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x1eda7,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,0x1f534,0x110201000111,[.raw 2 0x35fdfd5 12 0x131012c012b06012d020704]⟩,⟨2,5205,0x1001210111000,[.raw 2 0x1f7757f 12 0x12d0207040131012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12081.length) := [(6778,0,0),(14880,0,1),(13453,0,2),(13969,0,3),(14645,0,4),(14540,0,5),(14379,0,6),(15604,0,7),(14555,0,8),(15269,0,9),(15549,0,10),(14119,0,11),(13608,0,12),(7068,1,1),(13870,1,2),(14520,1,3),(14610,1,4),(14341,1,5),(14235,1,6),(14887,1,7),(14320,1,8),(14436,1,9),(14729,1,10),(14311,1,11),(14213,1,12),(24961,1,40),(0x95e12,1,44),(0x42922,1,50),(0x36c13,1,52),(7103,2,2),(14182,2,3),(14667,2,4),(15343,2,5),(13693,2,6),(15617,2,7),(15345,2,8),(13954,2,9),(15199,2,10),(14767,2,11),(13038,2,12),(0xa8500,2,45),(7152,3,3),(14417,3,4),(14584,3,5),(14401,3,6),(14883,3,7),(14580,3,8),(14668,3,9),(14837,3,10),(14285,3,11),(14200,3,12),(0x1312e7,3,44),(7836,3,54),(0x10faf5,3,55),(7466,4,4),(14119,4,5),(15095,4,6),(13888,4,7),(14159,4,8),(14899,4,9),(13785,4,10),(14577,4,11),(14263,4,12),(0x3005c,4,53),(7332,5,5),(14278,5,6),(13641,5,7),(14674,5,8),(13679,5,9),(13889,5,10),(14686,5,11),(14999,5,12),(7289,6,6),(15206,6,7),(14257,6,8),(14945,6,9),(14712,6,10),(14704,6,11),(13672,6,12),(0x1d09b,6,45),(6183,7,7),(13621,7,8),(14267,7,9),(12988,7,10),(14364,7,11),(16467,7,12),(0x3a000b,7,55),(7342,8,8),(13655,8,9),(13874,8,10),(14701,8,11),(14957,8,12),(7535,9,9),(14097,9,10),(14381,9,11),(14726,9,12),(6777,10,10),(14212,10,11),(16190,10,12),(7283,11,11),(13824,11,12),(52687,11,55),(6677,12,12),(0x3b6b07,12,35),(71550,13,48),(0x61dd7,13,51),(0x3d6b4,14,48),(5267,14,51),(0x69ef1,16,35),(0x18dbc,19,35),(0x642e7,22,35),(0x43643,23,35),(26265,24,30),(98115,24,36),(0x88aa0,24,45),(0x96a12,25,35),(0x6fed3,25,45),(1281,25,50),(4369,26,35),(11114,26,39),(0x8832e,26,48),(43917,26,51),(580,29,39),(0xea101,29,48),(32559,29,51),(0x78c76,29,53),(85155,30,44),(76736,30,47),(0x1b7f14,33,35),(0x6fd78,33,48),(28920,35,41),(0xd7593,35,47),(0x1f6986,35,48),(0xb4d58,35,53),(10806,35,54),(0x22af0a,36,49),(0x9fd75,36,54),(0xb0930,36,55),(14710,39,43),(29140,39,49),(6397,39,54),(0x41389,43,45),(0x498e3,43,51),(0xfbe97,44,45),(0xaf8e0,44,48),(28928,44,49),(0x1f26b,44,50),(0x9cc9b,44,55),(0x2ab2e,45,45),(0xcfdfc,45,47),(0x66de7,45,51),(0x1cb001,45,55),(0xb3fa1,47,48),(0x3737b,47,51),(12163,47,55),(0x46439,48,49),(0x34e4b,48,54),(0x7ece0,48,55),(0x11e824,49,51),(0x394a7,49,52),(0xb1322,49,53),(0x49b7f,51,54),(0xa1c03,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(798,![10,-26,-29,5,12,10,-25,40,10,-10,23,1,-33]),(21232,![0,0,1,-1,-2,2,2,0,2,1,-1,-4,-3]),(103,![2,5,-11,8,18,-15,-23,1,-15,-6,7,40,31]),(445,![37,-3,23,14,-5,-14,7,-40,-14,-14,-33,3,34]),(43179,![2,0,-2,-1,4,-1,-4,2,-1,-2,0,4,1]),(463,![11,7,-16,6,-37,2,-30,12,2,-13,31,-27,40]),(926,![17,11,-32,3,12,-29,21,9,-29,40,4,-11,9]),(55849,![1,0,4,2,-2,-3,-1,2,-3,1,2,3,-2])]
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
theorem conclusion : AffineWireTree.Solves t12081 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12081

namespace W113Vega13.C00.N12083
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12083
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12083.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,9528,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0x4e90b,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x20876,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,68059,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,0x23363,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x22d2e,0x110101011102,[.raw 2 0x35ddd5f 8 0x12f020204013702]⟩,⟨2,12971,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,19048,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020135012d012c06]⟩,⟨2,51249,0x1001210111000,[.raw 2 0x1f7757f 12 0x12d0207040131012c012b06]⟩,⟨2,97239,0x110201000111,[.raw 2 0x35fdfd5 12 0x131012c012b06012d020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12083.length) := [(3489,0,0),(6949,0,1),(7068,0,2),(7083,0,3),(6935,0,4),(6929,0,5),(7095,0,6),(6990,0,7),(6941,0,8),(6696,0,9),(7202,0,10),(7143,0,11),(6888,0,12),(0x148bb6,0,35),(3483,1,1),(6994,1,2),(7041,1,3),(6955,1,4),(6977,1,5),(6950,1,6),(7008,1,7),(6942,1,8),(6815,1,9),(7157,1,10),(7000,1,11),(7076,1,12),(0x6609d,1,36),(0x2df51,1,44),(43649,1,47),(0x8ec0f,1,55),(3804,2,2),(7043,2,3),(6524,2,4),(6937,2,5),(7826,2,6),(6624,2,7),(6935,2,8),(6729,2,9),(6995,2,10),(6550,2,11),(6897,2,12),(95330,2,48),(3553,3,3),(6981,3,4),(6880,3,5),(6977,3,6),(7063,3,7),(6882,3,8),(6706,3,9),(7204,3,10),(7223,3,11),(6892,3,12),(0x2471c3,3,49),(3631,4,4),(6913,4,5),(6393,4,6),(7266,4,7),(6967,4,8),(6923,4,9),(7238,4,10),(7431,4,11),(7085,4,12),(3505,5,5),(6967,5,6),(6957,5,7),(7034,5,8),(7158,5,9),(6890,5,10),(6767,5,11),(7130,5,12),(4084,6,6),(6402,6,7),(6933,6,8),(6716,6,9),(6927,6,10),(6166,6,11),(6932,6,12),(3650,7,7),(6923,7,8),(6949,7,9),(7125,7,10),(7480,7,11),(6943,7,12),(0x102764,7,56),(3509,8,8),(7124,8,9),(6858,8,10),(6737,8,11),(7124,8,12),(3628,9,9),(7031,9,10),(6340,9,11),(7748,9,12),(3302,10,10),(7755,10,11),(6083,10,12),(3941,11,11),(7026,11,12),(3265,12,12),(0x6de02,13,35),(30421,13,48),(0x9ddb4,14,35),(0x9633b,14,48),(0x62539,14,51),(0x22361,16,47),(0x2513a,16,53),(0x32aec,19,35),(54181,24,30),(0x4bf82,25,35),(12601,25,51),(0x192fa,26,35),(11844,26,39),(0x32f7c,26,45),(0x20f48,26,51),(0x7b9f3,29,48),(5209,30,30),(0x3b612,30,32),(0x627e6,30,43),(0x725e2,31,35),(0x278b9,32,48),(13411,32,53),(0xc7ed3,32,55),(0x9ac14,33,48),(0x1726b5,35,44),(0x459802,35,48),(0x5f282,35,50),(0x231a7c,35,52),(0x1a3b25,35,53),(0x1b203f,35,55),(0x15606d,36,43),(0x1a3ac7,36,45),(0x2eea41,36,49),(0x6c40b,36,54),(0x101a2b,36,56),(7852,39,49),(0x80390,43,53),(0x7e9e0,43,55),(44134,43,56),(0x84b34,44,44),(0x21467d,44,45),(0xddb50,44,48),(0x22c393,44,49),(0x21442b,44,51),(0x77fbd,45,47),(0x277128,45,51),(0x1b2e91,45,53),(0x1177d4,45,55),(0x13f208,45,56),(0x69285,46,51),(0x4c8d4,47,48),(0x3a5db,47,51),(0x1b93e,47,52),(0x57bac,47,53),(45387,47,56),(0xdb186,48,50),(0x127598,49,51),(0x24b1f,49,52),(0x1064c3,49,53),(0x35885,50,50),(0x451e6,50,53),(0x99f2f,50,56),(0x1e276,51,52),(0x317c8,51,55),(0x2f9a4,51,56),(0xb661b,53,53),(0x2a5ff5,53,56),(0x1c6ffb,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(56146,![1,-3,-1,0,-1,2,0,3,2,-1,2,-3,-4]),(730,![2,2,-26,5,22,-4,-40,22,-4,-5,13,37,-3]),(157,![4,8,3,3,6,2,6,-1,2,24,-39,19,-40]),(0x43ec4,![0,1,4,-1,-4,1,-4,2,1,-1,-2,1,0]),(1245,![19,7,25,19,-6,-14,26,-1,-14,-40,24,26,-27])]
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
theorem conclusion : AffineWireTree.Solves t12083 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12083

namespace W113Vega13.C00.N12084
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12084
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12084.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x9ac5e2e8b6,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0x99b2f6bccc,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0xdb9daa01fe,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0xa912b81ffe,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x3dc6a03ae,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x43b043e7ea,0x100102111100,[.raw 2 0x37df55f 8 0x138020404012b02]⟩,⟨2,0x3a14df2e8e,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0xc26d58af2,0x110101201100,[.raw 2 0x35ddf5f 10 0x138020a040137020404]⟩,⟨2,0x7537013bd8,0x1001010210011,[.raw 2 0x1f77df5 10 0x1370204040138020a04]⟩,⟨2,0xa5dd389e9e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020138020404]⟩,⟨2,0xa6c270a1ca,0x110101011102,[.raw 2 0x35ddd5f 8 0x12f020204013702]⟩,⟨2,0x221038ac94,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x4ae05223b2,0x121011000011,[.raw 2 0x3775ff5 6 0x13202013602]⟩,⟨2,0x4caa301a72,0x1001010100012,[.raw 2 0x1f777f7 8 0x13702012f020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12084.length) := [(0xa814a53890c,2,56),(0x14202134e04,3,24),(0x178cb79637cc,4,45),(0xb725f1ed818,4,47),(0x136458256d3e,4,48),(0x368b761008,7,32),(0x7ac505692fe,7,50),(0x3861667048,13,13),(0x2d056e9d8c,13,14),(0x39efb18f3b0,13,35),(0x1b9c96da892,13,51),(0x14a73847fb0,13,53),(0x8a124708c,14,14),(0x1088347d29a,14,44),(0x24eb827bfce,14,52),(0x39743f92b2,14,56),(0x53cb39da70,15,24),(0x11b90d18dbc,15,49),(0x1bc6f79dd9e,15,50),(0x9ff3f31ea,15,53),(0x1a1c8076cb2,15,54),(0x4bd0481ba8,16,35),(0xf51dfab3e8,22,36),(0xeafb49302c,24,24),(0x171cc68f52,24,38),(0x1f3545c6608,24,43),(0xb890186c28,24,45),(0x133cae08a4,25,29),(0x22e8f431efc,25,35),(0x89963ceea,25,43),(0x735c5af828,26,45),(0x62d9d55296,26,48),(0x140887a50c,26,49),(0x73c85ada8e,26,51),(0xd83eee0266,26,55),(0x32a42116240,29,48),(0x10ac810d992,29,51),(0x9ff3f31ea,29,53),(0xbb5d3103b2,29,56),(0x280150a544,30,32),(0x8b22be8dce,31,54),(0x1c9184e40,32,38),(0x1dcb28e48b6,32,45),(0x6403499d2a,32,47),(0x87c31433c2,32,48),(0x26bb49b51a,32,50),(0x28910a4db70,32,56),(0x2a00ff3be0,33,48),(0x651afe98c0,33,55),(0x152377c3960,33,56),(0x794d402c4,35,40),(0x55920eb428,35,41),(0x5d46fc02b48,36,54),(0x4c2320896b8,43,43),(0x5ca9bd221d7,44,45),(0x2141d2848a7,44,49),(0x32fa7a801ea,45,51),(0x35a9738daf2,45,52),(0x2d913d358a3,49,51),(0x317a67fc4b9,49,52),(0x563090c1a22,49,53),(0x1005ec0c2db,50,50),(0x5052954a47e,51,52),(0x6d5474884c9,53,54),(0xc1472eb991,54,55),(0x1ec2d22d0c9,54,56)]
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
theorem conclusion : AffineWireTree.Solves t12084 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12084

namespace W113Vega13.C00.N12085
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12085
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12085.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1ff5be4a8,0x100102111100,[.raw 2 0x37df55f 10 0x135012d012c06012b02]⟩,⟨2,0x7568fc7e,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0xff46b6b6,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x2a5bcb0d2,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020135012d012c06]⟩,⟨2,0x30ce3c95e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x2fdf9a37c,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x1c61179dc,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x52726486,0x201011000011,[.raw 2 0x3f75ff5 8 0x136020134020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12085.length) := [(0x1c7b855b6e,2,44),(0x268f149b4,4,35),(0x1a67cc67c2,4,43),(0x891f1095b6,4,45),(0x1e75635676,4,48),(0x1e3fecc9a,4,51),(0x1dcb194a18,4,53),(0x2232cc9724,7,10),(0x160668cf38,7,35),(0xa52d8dbbc,7,43),(0x233274bdb4,10,36),(0x17431531c,13,13),(0x133add8b4,13,15),(0x21b09124a,13,51),(0x1c4943dfe,13,54),(0x18f51774c,14,36),(0x19b5755e8,14,44),(0x5e2000248,14,52),(0x22ea0aca,14,54),(0x3d9647b60,15,24),(0x31d6c3f0c,15,35),(0x28c982018,15,45),(0x3615c2cea,15,49),(0x7dbe32e60,15,53),(0x25ed95ed0,17,54),(0x880b46dc,24,38),(0x74b184302,24,43),(0x3dbbee7f2,24,45),(0xa0cf8dbe2,24,54),(0x3f9e46e94,25,32),(0xd29534f40,25,35),(0x1c53c38c4,25,43),(0x387df3e84,26,35),(0x2d42c4e0e,26,48),(0x7d43d6342,26,52),(0x31bb503d8,26,54),(0x9d97eafbc,27,35),(0x917740d40,29,35),(0xb0cc842c4,29,36),(0x33d00374c,29,48),(0x758ca68b8,29,54),(0x57025bec4,32,32),(0xbbae1dfc,32,33),(0x4e0e1bb8c,32,36),(0xb3e7e9912,32,45),(0x22dc52f9a,32,48),(0xd985e5cea,32,49),(0x765b56758,33,35),(0x77219f5f4,33,48),(0x19170d1a8,33,51),(0x753fb5766,33,54),(0x7fd2ef248,34,35),(0x6b5caf5ec,34,53),(0x8cc4d403e,35,53),(0xb4c88e058,36,45),(0x11af37e220,36,49),(0xad226e08,38,54),(0xd33e633e1,43,43),(0x175db2aab,43,44),(0x23f200dc3,44,45),(0x628dd7c86,45,45),(0x11b1c81d7,45,49),(0x10f2437616,45,52),(0xca72776a4,45,54),(0xafe23061e,49,51),(0x31c541414,49,52),(0x5c832ba36,49,53),(0x36262d733,49,54),(0x8769c9cc,52,54),(0x725a367,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t12085 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12085

namespace W113Vega13.C00.N12089
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12089
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12089.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2cc30,0x1001210111000,[.raw 2 0x1f7757f 12 0x12d0207040131012c012b06]⟩,⟨2,67595,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x290c9,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,42633,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013502]⟩,⟨2,0x2946e,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,95798,0x112011000111,[.raw 2 0x35f5fd5 8 0x132020204012d02]⟩,⟨2,0x1de98,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,32489,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,19832,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,30303,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013402]⟩,⟨2,68279,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12089.length) := [(9485,0,0),(18866,0,1),(18780,0,2),(18933,0,3),(18968,0,4),(18908,0,5),(18965,0,6),(18934,0,7),(18927,0,8),(19075,0,9),(18938,0,10),(19031,0,11),(18880,0,12),(9575,1,1),(19395,1,2),(19020,1,3),(18889,1,4),(19056,1,5),(18774,1,6),(19086,1,7),(19021,1,8),(18459,1,9),(18831,1,10),(18454,1,11),(19448,1,12),(9918,2,2),(73343,2,3),(18801,2,4),(19062,2,5),(18695,2,6),(19253,2,7),(19024,2,8),(18060,2,9),(18794,2,10),(18105,2,11),(19790,2,12),(9658,3,3),(19014,3,4),(18962,3,5),(18852,3,6),(18886,3,7),(18998,3,8),(18729,3,9),(18865,3,10),(18700,3,11),(0x3152fb,3,12),(0x4829e6,3,24),(0xbbae0,3,32),(0x94c46,3,47),(0x317d86,3,52),(0x6ac313,3,54),(64207,3,55),(9494,4,4),(18910,4,5),(18934,4,6),(18927,4,7),(18926,4,8),(19012,4,9),(18875,4,10),(18948,4,11),(18892,4,12),(9459,5,5),(18905,5,6),(18932,5,7),(18910,5,8),(18772,5,9),(18903,5,10),(18824,5,11),(19023,5,12),(9516,6,6),(18878,6,7),(18927,6,8),(19215,6,9),(19025,6,10),(19228,6,11),(18685,6,12),(9515,7,7),(18975,7,8),(18583,7,9),(18917,7,10),(18690,7,11),(19176,7,12),(0x716ef,7,43),(0x418077,7,53),(0x18c3d6,7,54),(9463,8,8),(18809,8,9),(18931,8,10),(18830,8,11),(19062,8,12),(9924,9,9),(19138,9,10),(19843,9,11),(17913,9,12),(9512,10,10),(19191,10,11),(18754,10,12),(9907,11,11),(18065,11,12),(0x9c8e8,11,54),(9876,12,12),(0xcb11e,12,51),(0x388df,13,35),(0xced4b,14,35),(0x3148e,14,54),(0x6dcc5,16,35),(0x25be5,16,54),(0x62602,18,35),(0x6086c,19,35),(0x422fa,21,35),(0x48cf0,22,35),(17220,22,39),(8363,23,53),(22630,24,24),(4625,24,39),(83560,24,54),(31723,24,55),(0x1b199,25,53),(0x3f864,26,35),(39413,30,32),(0x19f95,30,43),(89850,31,55),(0xa20e3,32,36),(1581,32,39),(0x4c085,32,44),(0xe63d5,32,48),(0x37d22,32,51),(0x12188a,33,35),(44608,35,40),(0xb378f,35,43),(0x34b1d,35,54),(0x46f3a,35,56),(0x1a4cf3,36,43),(0x445b82,36,49),(0x30e57,36,53),(2728,39,43),(9643,39,47),(10940,39,53),(21260,40,53),(14721,40,54),(56781,43,43),(0x47229,43,51),(0x3241b,43,53),(0x24410,44,44),(0x4c008,44,45),(0x93b84,44,49),(0x1af0ff,44,53),(0xc2381,44,55),(0x54e96,45,51),(0x116feb,46,54),(0x5ea55,47,48),(0xb55df,47,51),(83114,47,52),(0x5bfdc,48,48),(0xd77e3,48,51),(0x342c4,48,52),(0x21e2ee,48,56),(0x2104b,49,51),(0x47900,49,52),(0xb54a2,50,54),(0x178022,51,53),(0x95e38,51,55),(0x78589,51,56),(0xaaf11,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(69776,![1,-2,-3,0,-1,2,-1,4,2,-2,3,-4,-3]),(20333,![1,3,1,0,0,1,2,-3,1,1,-3,-3,-4]),(45952,![1,2,0,0,0,0,-4,0,0,0,0,1,-1]),(140,![4,-21,-37,-9,3,-5,11,-13,-5,40,8,37,-38]),(1498,![5,-4,-18,40,15,4,-6,-12,4,2,-8,-7,7])]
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
theorem conclusion : AffineWireTree.Solves t12089 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12089

namespace W113Vega13.C00.N12090
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12090
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12090.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xfe9c1633c56e4a9c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0xebdc7fe424d92a,0x1001210111000,[.raw 2 0x1f7757f 35 0x3c3855361933553201dc2d02280a1f0a1e0a1a36180a10140301f5190131012c012b06]⟩,⟨2,0x5ea87733ff2d6b06,0x1002100110100,[.raw 2 0x1fdf5df 10 0x1350202040132020304]⟩,⟨2,0x97255165e22e6b38,0x1000120111100,[.raw 2 0x1fdf55f 23 0xf3805360a330531052d0420021a0218020f1413013202]⟩,⟨2,0x23c05354ed4ab96e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0xb1718b799073dada,0x111021000011,[.raw 2 0x357dff5 23 0x132020f3805360a330531052d0420021a0218020f1413]⟩,⟨2,0x15e6a0cd47f01a1ba,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0xc781c925ed60c18,0x112011000111,[.raw 2 0x35f5fd5 8 0x132020204012d02]⟩,⟨2,0x290e9b455ad5a2c4,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x8eafbd708360fa46,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xc2e5405e381d2ed0,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13502012a01290128012701261421461f141a01af11]⟩,⟨2,0x706286819ab4c7a4,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0xf4f9e2f40ac59286,0x110201000111,[.raw 2 0x35fdfd5 35 0x131012c012b063c3855361933553201dc2d02280a1f0a1e0a1a36180a10140301f519]⟩,⟨2,0x3505df13f7e4c62a,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x13606d06eae5927e,0x1001010100112,[.raw 2 0x1f777d7 6 0x12e02012f02]⟩,⟨2,0x2ad34b3a9a97baee,0x110201010011,[.raw 2 0x35fddf5 23 0x1e371e361e301e2f01290a210c1d730f01380209020306]⟩,⟨2,0x6379a29fb07520ea,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x5cb6f355e5981f92,0x1001010200011,[.raw 2 0x1f77ff5 32 0x138013501330132013102230c012a012901280127012614214620141a01af11]⟩,⟨2,0x5331e3484e11964a,0x1001010201011,[.raw 2 0x1f77f75 35 0x138013301320131012d02230c0538053605350a2c0820041d02160215020f020e1915]⟩,⟨2,0x1ccbea477ca2a1b9c,0x1001010100012,[.raw 2 0x1f777f7 18 0x138013501330132013102230c012f020204]⟩,⟨2,0x480fc33982035b02,0x110101210100,[.raw 2 0x35ddddf 35 0x538053605350a2c0820041d02160215020f020e19150138013301320131012d02230c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12090.length) := [(0xe9ff2152b9e9762e,2,39),(0x15792fac7fd0713d0,3,22),(0x1395dd051cdc37724,3,38),(0x2ad34b3a9a97baee,3,40),(0x40dd9f5e4bf31684,13,13),(0x18f12a96acbe82524,13,51),(0x10529c2878e81a828,14,14),(0x3da35fd59efff6b44,14,35),(0x379c113860dac2378,14,52),(0x16fcb282962dd23a,14,54),(0x14768c61288da4b36,14,56),(0x10b3e600db0b36c0e,15,49),(0x23f602d023df3b5fc,16,54),(0xb7e58de4741b5560,17,45),(0x1a708350c4e110e32,17,53),(0xc864c94a984e783c,18,35),(0x4fdc6865376bab80,19,53),(0x74a381b5a4947ed0,20,24),(0x7616e49ae16e5012,20,43),(0x1ec31f658c143f262,21,50),(0x48a4ab6113229fcc,22,22),(0x9ad490c58584f3f0,22,35),(0x16186da86e0cf873c,22,51),(0x348b7b5ae6086917a,22,54),(0x630b2b81359b36678,22,56),(0x5f5331f97fba7450,23,49),(0x24fe4cd3152bc1128,23,53),(0xabd9a4d8e90a5f04,24,24),(0xabc9c93bfae1adfa,24,31),(0xba9f35ef6dba648,24,40),(0xa9efd249b4743aeb,24,50),(0x7aa79d8e488ee5f95,24,56),(0x271e5ae6ae252b642,25,53),(0x601f072d4b56ad2be,26,35),(0x5b00270e8c5a89c02,26,45),(0x22a3e1ca6f69bf6cb,26,49),(0x28086972026b811f9,26,51),(0x11fb016811ef9dafe,27,50),(0x11fb016811ef9dafe,29,56),(0x5f5331f97fba7450,30,49),(0x5329b56392178860,31,32),(0x221e64dbc84094d98,31,49),(0x17f922f6a7e80ce5,32,39),(0x57b6e36d0abfcdc,32,40),(0x1ce46a6bc04dd90e1,32,47),(0x3f3e0d13dd05a40da,32,56),(0xe2b9571a90fb4b06,33,45),(0x4385469630d93b786,33,48),(0x102aad7c090ee837,33,49),(0x358245dec82193547,33,51),(0x22551d6e33763c6a2,33,52),(0x942927d0500c5994,33,56),(0x85b834ae31931613,35,39),(0x71ae208d22580a0d,35,40),(0x950306657435f26e,35,42),(0xdaea78b092b107ca,38,45),(0xc774f2fcc9be5dc,38,50),(0x55a257b337848b8d,38,54),(0x178b323133235251,39,43),(0x25c6d54e07c6f10d,39,53),(0x6de424df62606bd,39,54),(0x235a490d7ce18d86,40,43),(0x55d186051670a99a,40,54),(0x182aa7fcf1b082ee,42,53),(0x1ee32062a328bec85,43,43),(0x13f72776f70bdc38d,49,52)]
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
theorem conclusion : AffineWireTree.Solves t12090 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12090

namespace W113Vega13.C00.N12091
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12091
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12091.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x30dfd40dccf2524845688,0x1001210111000,[.raw 2 0x1f7757f 23 0x537053605300a2d0219061802100f0f0131012c012b06]⟩,⟨2,0x154e25d20993dd5929468,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x32bfeba7a8087b0ae7bb4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x355a36a6c2433efe016c,0x110211000111,[.raw 2 0x35f5fd5 25 0xf360531052e0a2c3224081f0c1b0415020f040e4115012d02]⟩,⟨2,0x61107fd0bcd0f08b7140e,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x27ee8f9115ba60754c9ea,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x29b736f659b68bb732e28,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13502012a01290128012701261421461f141a01af11]⟩,⟨2,0x2f86ce7b911b13e0b6610,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x103ad884398f6320024ce,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013402]⟩,⟨2,0xca22057956848e04a1a4,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x2fa2150dcf704e4bf7970,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2267acd0e270c7e1eda2,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0x14bdb546419af0410c8c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,0x1417c70d2b8b086ab9030,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013502]⟩,⟨2,0x60af63291887a2b5f113c,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12091.length) := [(0x1d7de1e26a800b3e0bbec,2,39),(0x1d23b3e2a332629173ad48,3,15),(0x6306a8373f9a51b0ab20,13,35),(0x96dc6520a1cf71a523786,13,51),(0x5d1a9457a85e7719eb7e4,13,54),(0x1978fc54b8d76142f555c,14,35),(0x49438b4502ab8e0fc280,16,43),(0x135bd86808bd400f612582,16,54),(0x1a345fbca6291857c5acc,17,45),(0x54e5380132818aff2de9a,17,53),(0x53b3180f9ad5163daa2ca,18,54),(0x1592ab604fc1a88890f40c,19,35),(0x147000338a99079b8d148,20,55),(0x199729b8c243885aa40198,21,35),(0x177c3751ab19e5862a2900,22,36),(0x1372647b42e13f85c8e6c,22,51),(0xd8038da8bfe8377f03734,22,54),(0x7f10c771bde9caae88ca4,22,55),(0xb9ae2f0a6f011871924,23,53),(0x2407012a788fa9831aa04,24,24),(0x4989f3d6fe709d3cb6b4,24,39),(0x120ffe4f15ce5e6882f68,24,55),(0x3588563a6537507f9a948,25,32),(0x1c260a13ab67d8fbd8db4,25,49),(0x11f43e7ae67260daa624aa,25,53),(0x4674f53ec81fcd1b3045c,26,35),(0xb1df9bab760418205a0,26,39),(0x1241f03221fd8e28f176,26,52),(0x3b52e1cc8097abde469e0,29,35),(0xc12d852f782377362b2d6,29,48),(0x3637722da37b4bbfa9c2c,29,53),(0x475dd97b9b3e132522dec,29,54),(0x2ca7135d5db1fd4f8e9cc,29,55),(0x3df24ae1091f5459aa88e,30,43),(0xa76b085195d8daa175e70,30,49),(0x5397d665eadf0c7c3618,30,53),(0x15d7dcfc77b2c77608928,31,32),(0x257f0c68c134644d988ee,31,53),(0x1be420f26fd66d28964544,32,36),(0x3d3f657ceee30ccb6d42,32,39),(0x394d7a386fee0e49affac,32,44),(0x38978fcd52c670681d87a,32,45),(0x3481d6b99439eeacc897e,32,48),(0x1702097bf2224b7ec11fc,32,51),(0x5c112cdd8e55a7f754376,32,55),(0x346c4487f4b1383e1efb5c,33,35),(0x1072568407d28420dc2e82,33,44),(0x40bc5ca168db64b257dea,33,45),(0x26e1609202aa709c45acae,33,48),(0x11b49f85f67168cc5333c8,33,51),(0x173efd6b6bf439c3ba544,35,39),(0xb41bd7cc57caf006c514,35,42),(0x11aed392c6f61d6d4e2168,36,49),(0x57922b5b8314a216641c,38,45),(0x140dc82a7491ea05bc815,38,53),(0xab6902b7a17d229b9217,39,43),(0x11beee481aaf92405bc33,39,53),(0x10964f46720fc199ec6a,39,54),(0x7b0e114f114ac76ad4ff,40,53),(0x7a1ac4b99cb686aacb4,40,54),(0xe37338c112827c7d5aa43,43,43),(0x10089eca6c966046ec3cc9,43,48),(0x2ac00c4950702838b6a4c,44,49),(0x3e903b461e9e3975fe13a,45,47),(0x1d7f2eead4c7316a808d90,45,51),(0xf1865ba25fcfeaed32eb4,45,52),(0x89a1eddfc048d10ff188c,45,54),(0x1ab49ee59af7484cfe63d2,49,52),(0x5791a67dd25edc8c985e7,50,54),(0x5edc4e9403bb546067638,51,53),(0x1d2257baecadcdfe43a32e,54,55),(0xe5078565e1500cac51b9,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3b529b09f66a6c3383bac,![0,0,1,0,0,-1,1,-3,-1,1,-2,4,2]),(0x86be4fc5de4d1411728c,![1,-2,0,0,0,-1,-3,1,-1,-2,2,0,4]),(0x11d4c4f2a926bb67a77c,![24,16,-14,-40,3,-12,5,-2,-12,1,2,-7,4])]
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
theorem conclusion : AffineWireTree.Solves t12091 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12091

namespace W113Vega13.C00.N12093
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12093
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12093.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,75261,0x1002100111100,[.raw 2 0x1fdf55f 17 0x5371e361e3501260a210c1a3c0d013202]⟩,⟨2,0x21b3e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,0x1fa73,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,21774,0x110101011200,[.raw 2 0x35ddd7f 6 0x13702012e02]⟩,⟨2,0x1c5aa,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,96781,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137022204]⟩,⟨2,0x31fb1,0x112011000011,[.raw 2 0x35f5ff5 17 0x1320205371e361e3501260a210c1a3c0d]⟩,⟨2,26266,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,89074,0x110201000111,[.raw 2 0x35fdfd5 12 0x131012c012b06012d020704]⟩,⟨2,0x18f8f,0x1001210111000,[.raw 2 0x1f7757f 12 0x12d0207040131012c012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12093.length) := [(4339,0,0),(8738,0,1),(8945,0,2),(8933,0,3),(8428,0,4),(9141,0,5),(9819,0,6),(8707,0,7),(9188,0,8),(9425,0,9),(8422,0,10),(7858,0,11),(8139,0,12),(4088,1,1),(7869,1,2),(8969,1,3),(8523,1,4),(9248,1,5),(9807,1,6),(9215,1,7),(9252,1,8),(9748,1,9),(8822,1,10),(8076,1,11),(8146,1,12),(0xd8dc9,1,31),(88358,1,43),(0x176c74,1,44),(0x52460,1,47),(76183,1,54),(4374,2,2),(8654,2,3),(7931,2,4),(9787,2,5),(10570,2,6),(7954,2,7),(9774,2,8),(9770,2,9),(7677,2,10),(7493,2,11),(7936,2,12),(4584,3,3),(0x45e311,3,4),(8613,3,5),(8937,3,6),(0xc0468,3,7),(8598,3,8),(9085,3,9),(8928,3,10),(8816,3,11),(8894,3,12),(0x65970,3,25),(0x873bb,3,26),(0x6548c5,3,36),(27471,3,47),(0x4018dd,3,55),(4418,4,4),(9256,4,5),(9217,4,6),(9411,4,7),(9255,4,8),(9261,4,9),(9266,4,10),(8224,4,11),(8079,4,12),(4251,5,5),(7634,5,6),(8282,5,7),(8478,5,8),(7826,5,9),(8690,5,10),(9971,5,11),(9816,5,12),(3917,6,6),(8200,6,7),(7654,6,8),(8105,6,9),(8131,6,10),(10409,6,11),(10622,6,12),(5058,7,7),(8313,7,8),(8850,7,9),(10003,7,10),(9469,7,11),(8950,7,12),(0x57938,7,45),(0x462977,7,55),(4236,8,8),(7848,8,9),(8710,8,10),(9977,8,11),(9813,8,12),(4201,9,9),(8752,9,10),(9902,9,11),(9864,9,12),(5087,10,10),(9290,10,11),(8873,10,12),(3434,11,11),(6867,11,12),(0x2a64c,11,55),(3673,12,12),(0x44f5c8,12,35),(0x7fb41,13,48),(0x26530,13,51),(0xe03cf,14,35),(0x186d8,14,48),(0x77a2a,14,51),(0x26d1b,15,51),(3648,16,43),(35025,16,47),(0x18e30,17,35),(0x68b43,18,35),(0x47cc7,19,35),(14327,20,35),(79324,20,36),(0x67460,22,36),(0x6fc6e,24,36),(0x44a68,25,35),(0x38b82,26,35),(0x6320f,26,36),(0x52056,26,48),(1040,30,30),(0x103b72,30,35),(0x336d8,30,43),(0x4c381,30,53),(19139,30,55),(0x229ee,31,36),(0x19b881,33,35),(0x11c2c2,33,48),(24670,35,41),(5209,35,42),(0x220cb7,35,51),(19341,36,39),(0x8ddbd,36,50),(0x193d8e,36,51),(0x35d35,36,54),(0x138913,36,55),(40626,39,49),(24909,39,53),(0x65b6e,43,45),(0x8ed75,43,53),(51955,44,44),(0x7ca27,44,48),(0xeea1d,44,49),(0xfa274,44,51),(0x2418e8,44,53),(0x1a7e16,44,55),(0x7d180,45,55),(0x11830b,47,48),(11218,47,51),(0x4b94f,48,49),(0xbbe38,48,50),(0x3cdb3,48,51),(0x1061f4,48,55),(0x14f424,49,51),(0x34e00,50,53),(0x418310,51,53),(0x8beec,51,55),(67804,53,53),(0x56b1e,53,54),(0x11e5db,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(140,![12,-6,-16,1,16,-11,-33,10,-11,-11,12,40,28]),(1091,![2,-9,-23,3,15,10,-6,25,10,9,-1,8,-40]),(3624,![18,28,-4,25,3,-40,27,33,-40,36,2,-6,5]),(745,![8,5,40,-3,-17,5,28,-34,5,5,-39,-22,-7]),(368,![11,30,40,0,12,-26,-31,-10,-26,-26,-3,31,34]),(3941,![2,-7,-7,40,21,-1,-3,-3,-1,5,-14,-11,14])]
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
theorem conclusion : AffineWireTree.Solves t12093 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12093

namespace W113Vega13.C00.N12095
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12095
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12095.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x338cd8fc74,0x1001010110002,[.raw 2 0x1f775ff 30 0x1380250360a330a3146300a2f01275a233a21261f061606120e0e01e119]⟩,⟨2,0x6e4d69864,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,0x970972d80,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0x2fc823a468,0x112011000011,[.raw 2 0x35f5ff5 21 0x1320205360535052d02210220021a0218020e0f11]⟩,⟨2,0x746d0f08c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xa069a6f40,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x5f8e7770c,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x89ca4ca14,0x110101001112,[.raw 2 0x35ddf57 30 0x50360a330a3146300a2f01275a233a21261f061606120e0e01e119013802]⟩,⟨2,0x117280f68c,0x1001210101100,[.raw 2 0x1f7775f 10 0x1360207040130020404]⟩,⟨2,0x84148ef88,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x7d074d704,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12095.length) := [(0x89ca4ca14,2,39),(0xaf89ca522c,3,13),(0x1139499428,3,15),(0xf2f3c7126c,4,48),(0x668b4a7cb0,7,22),(0xc13c0ce60,10,16),(0x2ef8b463c0,10,30),(0x2fc23f1078,10,31),(0x751717bbc8,10,36),(0x19a335dab0,10,55),(0x939f24fd50,10,56),(0xd33464fc0,13,13),(0x2c2ac5728,13,16),(0xd879220450,13,35),(0x71862f97a,13,45),(0x6e6aed9e4,13,47),(0x99cb68792c,13,48),(0xc7476b990,14,14),(0x914cf38a8,14,33),(0x1998c29910,14,51),(0x3217ec3b20,14,52),(0x4cb7d25218,15,35),(0xa90da8410,16,24),(0x3123e933c,17,51),(0x254563d7f0,22,36),(0xfb0fcfb10,22,55),(0x145d388af8,24,24),(0xa06c58a8,24,39),(0x1aee89910,24,40),(0x53d4f84e2c,24,43),(0xbd762644c,24,45),(0x59fe86800,24,51),(0x7d153a7e78,24,55),(0xda4712b7f0,25,35),(0x6d1bca5b24,25,53),(0x25efcc1888,26,35),(0x19196e968c,26,51),(0x16f19f3b68,26,53),(0x1e9e3b8c8,29,48),(0xba4a09574,29,50),(0xc628f1b78,31,43),(0x139cba7d40,32,32),(0x21e1703b60,32,45),(0x11ceea6c,32,51),(0xcd8ba4872,32,52),(0x2548576e9a,32,53),(0x2c1138648,33,33),(0x3d95293060,33,44),(0x39b34bd4c,33,48),(0x83b19bca0,33,49),(0x86fb606da0,33,51),(0x96089892e,33,52),(0x21686af84,35,41),(0x526f321934,36,49),(0x75ff61b8c0,43,43),(0xdd9ff891c,44,45),(0x3ffde67ea8,44,49),(0xaed5b9d997,44,53),(0xa3025fd868,44,54),(0x1b37e9f497,45,52),(0x12209b22e2,48,49),(0x2937990c9a,49,49),(0x2344af996d,49,52),(0x214d493f5e,49,55),(0x3910e8fb40,50,50),(0x1ddf13635f,50,53),(0x4c7c48a607,51,52),(0x9fbd684a31,51,53),(0xcdceb07a06,51,54),(0x1fc2bae46a,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12095 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12095

namespace W113Vega13.C00.N12096
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12096.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x7770e7ca9002,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13402013202]⟩,⟨2,0x660b7be5742c,0x1002100111100,[.raw 2 0x1fdf55f 21 0x5360535052d02210220021a0218020e0f11013202]⟩,⟨2,0x13920d5b77016,0x1001010110021,[.raw 2 0x1f775fd 8 0x137020404013802]⟩,⟨2,0x3085f5d4a1b8c,0x112011000011,[.raw 2 0x35f5ff5 21 0x1320205360535052d02210220021a0218020e0f11]⟩,⟨2,0x1dc305e53f37e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x248ea27b85ea,0x110201011001,[.raw 2 0x35fdd7d 12 0x12f0201380135012e020708]⟩,⟨2,0x5ae18e44f67c,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x2d5804775ff54,0x110101001120,[.raw 2 0x35ddf5f 8 0x138020137020404]⟩,⟨2,0x12631a9160ce,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013402]⟩,⟨2,0x8fe6a15b802a,0x2100100111100,[.raw 2 0x37df55f 6 0x13402012b02]⟩,⟨2,0xf3d71a5608e8,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xd7c6c3104728,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x24af513f55a,0x1001210110001,[.raw 2 0x1f775fd 12 0x135012f012e020708013802]⟩,⟨2,0x72b8f5d717f4,0x1001210111000,[.raw 2 0x1f7757f 12 0x12d0207040131012c012b06]⟩,⟨2,0x19ccbea62206,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x736ca28b46f6,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0xe215483007c4,0x1001010100021,[.raw 2 0x1f777fd 8 0x137020138020404]⟩,⟨2,0x330caac7c358,0x112011000111,[.raw 2 0x35f5fd5 8 0x132020204012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12096.length) := [(0x1c8b25c71c776e,2,55),(0xecea726c0e522,3,52),(0x7f506a655fd8,4,40),(0xc9ee97fb8257c,7,22),(0xbca9a010e4ea0,10,31),(0x26ebf3c25a5a0,13,13),(0x3c2d7662e730,13,15),(0x41ee652bdd34,13,16),(0x7ca75f8a30a80,13,35),(0xa5e9df49128,13,40),(0x342a8a8a5cd50,13,47),(0x43aa69b9190da,13,55),(0x35250e35392e,14,49),(0x4dda7f86f91d6,14,52),(0x3b263acca8ee0,14,55),(0x3cff60196864,14,56),(0x19b8f52354fc,15,22),(0x1f295e27b7458,15,24),(0xa5afa720c78e0,15,35),(0x9012362d3db2,15,43),(0xa59512fe7034,16,24),(0x1f3ce5fb6ce5c,21,35),(0x33dca8934d570,22,36),(0x16340a7bea02c,24,24),(0xd206d09eeb30,24,31),(0x3f2cc580bb9c,24,36),(0x2bf83fd2b212,24,40),(0x1b6f5c2ac3710,24,43),(0x4ea1a28630570,24,54),(0xe452927a2c9e,24,55),(0x68e2350d40ed8,25,35),(0xbbab5bcf56eea,25,53),(0xa68e6df7e4bfc,26,35),(0x30ff474ca7c2e,26,53),(0x23d9ccd3377c4,29,44),(0x2553486f4d00a,29,50),(0x14d8fec439bc4,31,43),(0x438b2330bac26,31,49),(0x620fe3cf16f60,32,35),(0x906eca70fea,32,39),(0x2ad535d76f68,32,40),(0x7471162eae22,32,44),(0xb713c33a916cc,32,48),(0x50d19c9b534bc,32,53),(0xa27ca18a8eee,32,55),(0x26caa868b80f4,33,48),(0x517c2676586a0,33,51),(0x693aee79adabe,33,52),(0x79b989704c72,33,54),(0x2d13823de858,35,41),(0x55a93182e968,38,56),(0x7ec99ad10fc1c,43,43),(0x1270229c52a26,43,50),(0xe1ef59c8c33e,44,49),(0xe9f10adcdfbc,44,53),(0x95698d03981ef,44,54),(0x14a2305d4574c,45,51),(0xf2cff340c269,47,47),(0x261682cdb3d03,47,52),(0x3886a56a06729,49,52),(0xd37631636b2e,50,53),(0x412b5dabf017,51,51),(0x261682cdb3d03,51,52),(0x5dfb0d56540ad,51,53),(0x594d4569dd37e,51,54),(0x6a87982c77347,52,54),(0x261682cdb3d03,52,56),(0xf2cff340c269,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t12096 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12096

namespace W113Vega13.C00.N12100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xb478495be9a7d3e6e8,0x100120111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x115dc6803e9a9a105f2,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0x10b4bbc2139640a4db2,0x100102111100,[.raw 2 0x37df55f 10 0x136012d012c06012b02]⟩,⟨2,0xb7f0cb9ec44782d8ca,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0xdd215c50ab2bf48328,0x120100111100,[.raw 2 0x37df55f 12 0x1360133012d020408012b02]⟩,⟨2,0x1fd066021db001f2938,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x424d1e9bf220ba6504,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0x1126067402631585b8,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b020136012d012c06]⟩,⟨2,0x18d33a545c9aede763c,0x110201000111,[.raw 2 0x35fdfd5 12 0x1300202040135012d012b06]⟩,⟨2,0x79bf6e1e3599288300,0x110211000111,[.raw 2 0x35f5fd5 23 0x53305240121031f011b02190118010e010d0a13012d02]⟩,⟨2,0xfc37a65e3d188fcc12,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b0201360133012d020408]⟩,⟨2,0x9e8a4ccf17859ff7f4,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0xa71233a5a16f096f54,0x110100201100,[.raw 2 0x35dff5f 26 0x1360133012d06012a01290128012701261421141a461901af11]⟩,⟨2,0x2cddae8374e9e010ec,0x1001210111000,[.raw 2 0x1f7757f 12 0x135012d012b060130020204]⟩,⟨2,0x114cef394f2ed08f8,0x1001011210011,[.raw 2 0x1f75df5 26 0x12a01290128012701261421141a461901af1101360133012d06]⟩,⟨2,0xf61553b6460cdee54,0x1001010100112,[.raw 2 0x1f777d7 6 0x12e02012f02]⟩,⟨2,0x3368b6ee46daf25a88,0x1021011010011,[.raw 2 0x1f75df5 12 0x12b02040401360133012d06]⟩,⟨2,0x9500d2f02f9a5cc64,0x1011010200011,[.raw 2 0x1d77ff5 12 0x12b0222040136012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12100.length) := [(0x37eb0187bda1a33d320,3,32),(0x4444136f68bd4df798,12,49),(0x1a9a1b11d0711a5f7c,13,13),(0x4337f7ff7e4f0f5f470,13,45),(0xe46c5628be469a4a14,13,47),(0x64c46569c8078605ac,13,49),(0x25f13ade620e04f4340,13,50),(0x338dce660964818020c,13,54),(0x3737acbae5f3e35ec16,14,52),(0x9791f52316fcb90924,15,49),(0x25f47160af7c55e9094,15,54),(0x4a990441dcf9cf9004,16,47),(0x974e770d51177dccf6,17,52),(0x4f119300515768889a,18,43),(0x1c1794f9674d5d24012,21,52),(0x483defeaf28c1587394,22,35),(0x6ab9dfb1e8d4142018,24,24),(0x4b1646115407a906578,24,45),(0x65d7fd98a1d94556740,24,52),(0x2dbcd72009b5a19e466,24,53),(0x10039ccfce32e66270c,25,29),(0x278a0f36a81bce537c,25,32),(0xb5c15e61eadea683444,25,35),(0x3cdb970d87877514604,25,51),(0x6f18ceed1bac2842f2,25,52),(0x549a50f12359c5792fc,26,36),(0x73cfe0d863dfdc3990,26,44),(0xbfa63aaf7029ada81a,26,52),(0xa6b1f443b65f71b028,26,54),(0x1991531dfc56dfc10e0,29,36),(0xc2f6190aeb39984200,29,44),(0xc1036a6b78aa638284,29,48),(0xaba8c7b62729a05370,29,53),(0x25c4298c26dd4a1bbdc,29,54),(0x110f862966d00a92804,30,35),(0x25a90fd950844919db8,30,51),(0x906c9e02ac3ab658e90,31,35),(0x1bd2cf2fd1804635e78,31,45),(0x1635ca54d03cdf9324a,31,51),(0x789dda70c87a270f66,31,52),(0x40d6c3ad0d1a51c840,32,35),(0xb5f94e6283c3bacef6a,32,45),(0x6526b0c7e50ff90a6ca,32,53),(0x13d22988c5e643dd8fec,33,35),(0x122d50d54ab47a47660,33,36),(0x10767e0d659d6c4dc8,33,39),(0x1ab8f8604634c3f4c08,33,44),(0x600abf701740cd8ef48,33,45),(0x137446ea4e2eb7d4d69e,33,48),(0x2509098556f5c5c044e,33,52),(0x4e2d59c279e6aefad42,33,53),(0x760d498d44a713ad832,33,54),(0x84329421ad5f5c133f0,35,36),(0x1c7e48f219791085bf6,35,51),(0xb26c5521a7c41476f,38,45),(0x1edb6b73201209479f,38,49),(0xdc459a507233f7e0b,39,43),(0xa4c9f2752c21443,40,47),(0x1f097dd1d28e7ee08e,41,47),(0x515578c6620cbb8c0d6,43,45),(0x8613d4fff4f111000ad,43,48),(0x4d09fb97f13c5175ad,43,51),(0x8fce9b0bf75c30ffcec,44,45),(0x6cd8559bb1bbb9ded66,45,47),(0xf2e9431bc94ead6553,45,54),(0x1c1599342ba1ff94a36,47,50),(0x4f8d89a6950256b4afa,49,54),(0xa2f8784c8a823032fe9,51,51),(0x99db31307dcb92c3aac,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x98c9abfedd7f8b50dc,![1,0,3,4,0,0,-2,1,0,-1,-1,-1,1]),(0x372948fedeb1451e0,![9,16,-3,-7,-12,20,25,-40,-16,13,-18,-13,-5]),(0x11aeaf959c032c05980,![1,2,1,0,2,-1,-2,-3,-1,1,-2,4,2]),(0x895127821dbd1c5fc,![2,-2,1,2,2,0,-4,4,0,-3,0,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t12100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12100

namespace W113Vega13.C00.N12101
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12101.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5470477bc8,0x110201001110,[.raw 2 0x35fdf57 14 0x1340201360135012f012e012b0a]⟩,⟨2,0x2f18a9a67c,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x3e05bbcd24,0x120100111100,[.raw 2 0x37df55f 10 0x1330204020306012b02]⟩,⟨2,0x4646937ac4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0x10165e57a6,0x1001210110001,[.raw 2 0x1f775fd 14 0x1360135012f012e012b0a013402]⟩,⟨2,0x22bae12864,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201330204020306]⟩,⟨2,0x92075875de,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x113919a024,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x9cc7b917c,0x1001210111000,[.raw 2 0x1f7757f 12 0x135012d012b060130020204]⟩,⟨2,0x620751aa4,0x120100101100,[.raw 2 0x37df75f 10 0x133020304012b020404]⟩,⟨2,0x18bbd1b1a8,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12d020132020204]⟩,⟨2,0x12d3a80710,0x110201000111,[.raw 2 0x35fdfd5 12 0x1300202040135012d012b06]⟩,⟨2,0x326cff1650,0x112011000111,[.raw 2 0x35f5fd5 8 0x132020204012d02]⟩,⟨2,0x43e2b669e6,0x1021011010011,[.raw 2 0x1f75df5 10 0x12b0204040133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12101.length) := [(0xe15f7b5a70,3,13),(0x15ecdbb42c,3,15),(0x86ead6f15c,3,24),(0x2a45ca687c4,3,33),(0x32401a1d10,6,54),(0x7ff8bd0b78,11,13),(0xde5d7bd2d4,11,33),(0x1e0c935d15c,12,26),(0x2bd2f32098,13,13),(0x93709487f8,13,14),(0x158a3832d2,13,45),(0x5ee700e11e,13,49),(0x129fed196,13,52),(0xd7c14907c,14,26),(0x55bf78dd58,14,44),(0xa5fc51fdf4,14,49),(0x5b4a8a2f0,15,24),(0x1441c2c388,16,32),(0x56770f2c88,21,35),(0x459f0635f8,22,53),(0x585573c514,24,24),(0x52b18a6a8,24,38),(0x49326924a,24,40),(0xfeba51de8e,24,47),(0xe43a59758,24,50),(0x1ec2e1430e,24,51),(0x1257fe7720,25,29),(0x2af4060fc9c,25,35),(0x1bb00539b36,25,47),(0x13184e53c04,25,50),(0x1aadfe0f3d6,25,52),(0xe3cf377892,25,54),(0xd98de63e0,26,31),(0x11846239f24,26,35),(0xddf88cfa4c,26,36),(0x89bf267228,26,44),(0xbbc68dd038,26,47),(0x1b9a4f898,26,53),(0xa1b314759e,29,44),(0x479bbb9454,30,35),(0x5b4a8a2f0,31,33),(0x4c01a56cc8,31,43),(0x2b795eb150a,31,51),(0x12cf3dbdf28,32,45),(0x1c2d4e5770,32,48),(0x32a466e8d4,32,50),(0xfe9cc6403a,32,51),(0x4b97698b14,32,52),(0xc0f75ef958,32,53),(0x3703bc8900c,33,35),(0x21275770810,33,48),(0xf04c9cd78a,33,52),(0x2253a9f4,35,41),(0x1fbe035ede,35,42),(0x42b8e52b2e2,35,51),(0xcae34de5f,40,47),(0xf3278009b,41,47),(0xae0d8f86ec,43,43),(0x10a40c78008,43,48),(0x1943fb3260b,43,50),(0xae0d8f86ec,43,51),(0x3a977859700,43,54),(0x28511ea270,44,52),(0x31f7899f0fd,44,54),(0x26f661a34bb,47,47),(0x28511ea270,47,53),(0x28511ea270,47,54),(0x13c29d4e6dd,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t12101 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12101

namespace W113Vega13.C00.N12102
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12102.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xbf0e3b64d3878,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x53e3983dad576,0x112011000011,[.raw 2 0x35f5ff5 19 0x1320205350533052d0221021a041802110f0f]⟩,⟨2,0x66163b4433aca,0x1002100111100,[.raw 2 0x1fdf55f 19 0x5350533052d0221021a041802110f0f013202]⟩,⟨2,0xae07b364d6da,0x120100101100,[.raw 2 0x37df75f 10 0x133020304012b020404]⟩,⟨2,0xb7f1ad46e77a2,0x120100111100,[.raw 2 0x37df55f 10 0x1330204020306012b02]⟩,⟨2,0x4bb3e04fdcfa4,0x110201000111,[.raw 2 0x35fdfd5 29 0xa35053305310530052e0a2c0a240421021f021b020e1e17012d020704]⟩,⟨2,0x2f50de3d6e0ae,0x110211000111,[.raw 2 0x35f5fd5 23 0x53305240121031f011b02190118010e010d0a13012d02]⟩,⟨2,0xfcf48e83df0c,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201330204020306]⟩,⟨2,0x100e8ca4fbdb2,0x1021011010011,[.raw 2 0x1f75df5 10 0x12b0204040133020304]⟩,⟨2,0x1408dd3867322,0x1001210111000,[.raw 2 0x1f7757f 29 0x12d0207040a35053305310530052e0a2c0a240421021f021b020e1e17]⟩,⟨2,0x221aff2b1e3a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0xfa1e8d92b34e,0x110101011002,[.raw 2 0x35ddd7f 6 0x12f02012e02]⟩,⟨2,0x5c62f2e212f68,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110133020304]⟩,⟨2,0x1026de983d1a0,0x100112111100,[.raw 2 0x37d755f 10 0x12c0207020306013502]⟩,⟨2,0x54ee29824808,0x120110111100,[.raw 2 0x37d755f 12 0x13302070204020308013502]⟩,⟨2,0xfdd4b6337e50,0x1001010100112,[.raw 2 0x1f777d7 6 0x12e02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12102.length) := [(0x1a9acd0919317a,0,52),(0x60d5c121876644,3,13),(0x6b5eda4ea5e248,3,24),(0x2aa7d0bdd1936c,3,25),(0x4b989cdb522d60,3,26),(0x47c1f05d63da74,3,32),(0x490fc8fcb769d4,3,33),(0x1a0e554c846f24,3,43),(0x4a9409a38d9b50,4,11),(0x2a54063f8ecbc8,7,47),(0xd9c338addfbe10,7,51),(0x14a1a73066cadc,11,13),(0x21058feae04980,11,33),(0x4143190a6b27de,11,53),(0x1bc2ea1217454,13,13),(0x1b2fc2eb26efc,13,14),(0x301660f900686,13,47),(0xf7efa591e27a6,14,49),(0x4ae0e436e577c,14,52),(0xcb99a8c5683c,17,53),(0x45eae17064af0,18,53),(0x6af778eb9aa6c,23,52),(0x8fecd0f65d124,24,24),(0x286178f916480,24,32),(0xb431ce4abb00e,24,52),(0x95caf54c2dd8,25,25),(0x50f0fea646060,25,26),(0x1850037a2701a6,25,44),(0xbaae0f35d2d18,25,47),(0x2f82dd6b003d4,25,48),(0x2586a1102934a4,25,50),(0x2378b1cfc52322,25,53),(0x1f99529b820734,26,35),(0x4b0d4220526948,26,36),(0x2156eadb02cd06,26,44),(0x2c8cfb065f64e,26,53),(0x14d9d929ec81a,29,44),(0x122962191a2370,30,35),(0x6d5506ac5bc8c,31,35),(0x51ca508e95cb8,31,48),(0x363f06a4e3e16,31,51),(0x128021b6487776,31,52),(0x8d7abed05fb6c,32,44),(0x25f03ca655ad40,32,45),(0x130707558caa98,32,51),(0x32c9e2dc0d9d44,33,35),(0x7ca876ee79060,33,44),(0x495da1d76449e6,33,48),(0x106ed044b28c28,35,44),(0x14d9f8985f17f0,35,46),(0x2a87d3050983c,35,48),(0x50a423932d9a00,35,49),(0x16fb5b9e1459ae,35,51),(0x1a8ab80f89fac3,43,49),(0x34209ee8cf441,43,50),(0x9adc4989b8f70,44,44),(0x3d120159d9e0d7,44,45),(0x12ae9fe565b4e0,44,51),(0x27673ca0969211,44,52),(0xe57ece6c49aa3,44,53),(0x291cf0066c06a6,45,47),(0x4cc94d9990ee1,47,52),(0xb18de9d0f43db,51,52),(0xbf374a1457f21,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x72fe17fc088b0,![2,3,0,2,-4,-2,-1,1,-2,1,2,-1,1]),(0xe6ab6b4c844,![26,-22,-26,-2,40,6,9,12,6,-33,6,32,-33]),(0x9492cc43168,![5,13,10,0,16,-18,-19,-17,-18,13,-12,40,13])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t12102 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12102

namespace W113Vega13.C00.N12103
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t12103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t12103.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x13c46b08,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012d020204]⟩,⟨2,0xe8c4e86,0x120100111100,[.raw 2 0x37df55f 10 0x1330204020306012b02]⟩,⟨2,0x1b432f78,0x1001010110002,[.raw 2 0x1f775ff 8 0x134020131020604]⟩,⟨2,0x2f0c655,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x4d25387,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201330204020306]⟩,⟨2,0xd2b3f01,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013002]⟩,⟨2,0xfa4870d,0x110201000011,[.raw 2 0x35fdff5 22 0x13002012a01290128012701261421141a461801af11]⟩,⟨2,0x83a3066,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12d020204013202]⟩,⟨2,0x68fdb08,0x110101000112,[.raw 2 0x35ddfd7 12 0x131012c012b060134020304]⟩,⟨2,0x1fb4e53,0x110101001112,[.raw 2 0x35ddf57 8 0x131020604013402]⟩,⟨2,0x7bb683e,0x110101201100,[.raw 2 0x35ddf5f 12 0x13302060203060134020104]⟩,⟨2,0x68e2dbf,0x1021011010011,[.raw 2 0x1f75df5 10 0x12b0204040133020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t12103.length) := [(0x4ecf0186,1,14),(0x6a09c08,1,26),(0x6a09c08,1,33),(0x1b427f05,2,44),(0xf9a7235e,3,3),(0x6f4d1696,3,13),(0x8aeade38,3,15),(0x217696e,3,22),(0xafd8c174,3,24),(0x213e87dc,3,26),(0x21e889d0,3,31),(0x983a0618,3,33),(0x3d12281,3,38),(0x10918614,3,47),(0xc7a7474e,3,50),(0x23733771c,4,35),(0x16243eb8b,4,45),(0x1844230cb,4,48),(0x38789ece,6,24),(0x3056e5d59,7,51),(0x5245e3fc,12,14),(0x50bfeec4,12,24),(0x5245e3fc,12,33),(0xe21c28c,13,13),(0x7945c14,13,26),(0x149178ff,13,45),(0x19db18b6,13,47),(0x1cd63dc,13,49),(0x149178ff,13,50),(0xa3c1a09,13,52),(0x892a130,14,14),(0x2358bb32,14,44),(0x2922f1fe,15,35),(0x1eddfc82,24,24),(0xb0bb57c,24,25),(0x239a7cb6,24,35),(0x185f538,24,36),(0x146aec7,24,39),(0x21f62e50,24,43),(0xc2fa9c,24,45),(0x1c96c36b,24,52),(0x47ed706,25,26),(0x55bf6d8c,25,35),(0x5669b404,25,45),(0x2d46c206,25,50),(0x30b9ac0,26,35),(0x5a8d840c,26,36),(0xb9bc458,29,44),(0x1d872da6,31,43),(0x108f141,31,51),(0x21eea4,32,39),(0x2358bb32,32,44),(0x2922f1fe,32,45),(0x377c5f56,32,48),(0x181ba1a3,32,51),(0x2655846,33,33),(0x2d46c206,33,44),(0x1cff78e3,33,48),(0xdf37d0cc,35,35),(0x1f2f8e5,38,43),(0x195e6a0,39,43),(0x195e6a0,40,43),(0x44645dcc,43,48),(0x1d056adc,43,50),(0x903fdce9,44,45)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t12103 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N12103

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve12103 : AffineWireTree.Solves t12103 goal := N12103.conclusion
theorem solve12102 : AffineWireTree.Solves t12102 goal := N12102.conclusion
theorem solve12101 : AffineWireTree.Solves t12101 goal := N12101.conclusion
theorem solve12100 : AffineWireTree.Solves t12100 goal := N12100.conclusion
theorem solve12099 : AffineWireTree.Solves t12099 goal := AffineWireTree.combine t12099 l12099 goal solve12100 solve12101
theorem solve12098 : AffineWireTree.Solves t12098 goal := AffineWireTree.combine t12098 l12098 goal solve12099 solve12102
theorem solve12097 : AffineWireTree.Solves t12097 goal := AffineWireTree.combine t12097 l12097 goal solve12098 solve12103
theorem solve12096 : AffineWireTree.Solves t12096 goal := N12096.conclusion
theorem solve12095 : AffineWireTree.Solves t12095 goal := N12095.conclusion
theorem solve12094 : AffineWireTree.Solves t12094 goal := AffineWireTree.combine t12094 l12094 goal solve12095 solve12096
theorem solve12093 : AffineWireTree.Solves t12093 goal := N12093.conclusion
theorem solve12092 : AffineWireTree.Solves t12092 goal := AffineWireTree.combine t12092 l12092 goal solve12093 solve12094
theorem solve12091 : AffineWireTree.Solves t12091 goal := N12091.conclusion
theorem solve12090 : AffineWireTree.Solves t12090 goal := N12090.conclusion
theorem solve12089 : AffineWireTree.Solves t12089 goal := N12089.conclusion
theorem solve12088 : AffineWireTree.Solves t12088 goal := AffineWireTree.combine t12088 l12088 goal solve12089 solve12090
theorem solve12087 : AffineWireTree.Solves t12087 goal := AffineWireTree.combine t12087 l12087 goal solve12088 solve12091
theorem solve12086 : AffineWireTree.Solves t12086 goal := AffineWireTree.combine t12086 l12086 goal solve12087 solve12092
theorem solve12085 : AffineWireTree.Solves t12085 goal := N12085.conclusion
theorem solve12084 : AffineWireTree.Solves t12084 goal := N12084.conclusion
theorem solve12083 : AffineWireTree.Solves t12083 goal := N12083.conclusion
theorem solve12082 : AffineWireTree.Solves t12082 goal := AffineWireTree.combine t12082 l12082 goal solve12083 solve12084
theorem solve12081 : AffineWireTree.Solves t12081 goal := N12081.conclusion
theorem solve12080 : AffineWireTree.Solves t12080 goal := AffineWireTree.combine t12080 l12080 goal solve12081 solve12082
theorem solve12079 : AffineWireTree.Solves t12079 goal := AffineWireTree.combine t12079 l12079 goal solve12080 solve12085
theorem solve12078 : AffineWireTree.Solves t12078 goal := AffineWireTree.combine t12078 l12078 goal solve12079 solve12086
theorem solve12077 : AffineWireTree.Solves t12077 goal := N12077.conclusion
theorem solve12076 : AffineWireTree.Solves t12076 goal := AffineWireTree.combine t12076 l12076 goal solve12077 solve12078
theorem solve12075 : AffineWireTree.Solves t12075 goal := AffineWireTree.combine t12075 l12075 goal solve12076 solve12097
theorem solve12074 : AffineWireTree.Solves t12074 goal := N12074.conclusion
theorem solve12073 : AffineWireTree.Solves t12073 goal := N12073.conclusion
theorem solve12072 : AffineWireTree.Solves t12072 goal := N12072.conclusion
theorem solve12071 : AffineWireTree.Solves t12071 goal := N12071.conclusion
theorem solve12070 : AffineWireTree.Solves t12070 goal := AffineWireTree.combine t12070 l12070 goal solve12071 solve12072
theorem solve12069 : AffineWireTree.Solves t12069 goal := AffineWireTree.combine t12069 l12069 goal solve12070 solve12073
theorem solve12068 : AffineWireTree.Solves t12068 goal := N12068.conclusion
theorem solve12067 : AffineWireTree.Solves t12067 goal := N12067.conclusion
theorem solve12066 : AffineWireTree.Solves t12066 goal := N12066.conclusion
theorem solve12065 : AffineWireTree.Solves t12065 goal := AffineWireTree.combine t12065 l12065 goal solve12066 solve12067
theorem solve12064 : AffineWireTree.Solves t12064 goal := N12064.conclusion
theorem solve12063 : AffineWireTree.Solves t12063 goal := AffineWireTree.combine t12063 l12063 goal solve12064 solve12065
theorem solve12062 : AffineWireTree.Solves t12062 goal := AffineWireTree.combine t12062 l12062 goal solve12063 solve12068
theorem solve12061 : AffineWireTree.Solves t12061 goal := AffineWireTree.combine t12061 l12061 goal solve12062 solve12069
theorem solve12060 : AffineWireTree.Solves t12060 goal := AffineWireTree.combine t12060 l12060 goal solve12061 solve12074
theorem solve12059 : AffineWireTree.Solves t12059 goal := N12059.conclusion
theorem solve12058 : AffineWireTree.Solves t12058 goal := N12058.conclusion
theorem solve12057 : AffineWireTree.Solves t12057 goal := N12057.conclusion
theorem solve12056 : AffineWireTree.Solves t12056 goal := AffineWireTree.combine t12056 l12056 goal solve12057 solve12058
theorem solve12055 : AffineWireTree.Solves t12055 goal := AffineWireTree.combine t12055 l12055 goal solve12056 solve12059
theorem solve12054 : AffineWireTree.Solves t12054 goal := AffineWireTree.combine t12054 l12054 goal solve12055 solve12060
theorem solve12053 : AffineWireTree.Solves t12053 goal := AffineWireTree.combine t12053 l12053 goal solve12054 solve12075
theorem solve12052 : AffineWireTree.Solves t12052 goal := N12052.conclusion
theorem solve12051 : AffineWireTree.Solves t12051 goal := N12051.conclusion
theorem solve12050 : AffineWireTree.Solves t12050 goal := N12050.conclusion
theorem solve12049 : AffineWireTree.Solves t12049 goal := AffineWireTree.combine t12049 l12049 goal solve12050 solve12051
theorem solve12048 : AffineWireTree.Solves t12048 goal := N12048.conclusion
theorem solve12047 : AffineWireTree.Solves t12047 goal := N12047.conclusion
theorem solve12046 : AffineWireTree.Solves t12046 goal := N12046.conclusion
theorem solve12045 : AffineWireTree.Solves t12045 goal := AffineWireTree.combine t12045 l12045 goal solve12046 solve12047
theorem solve12044 : AffineWireTree.Solves t12044 goal := AffineWireTree.combine t12044 l12044 goal solve12045 solve12048
theorem solve12043 : AffineWireTree.Solves t12043 goal := AffineWireTree.combine t12043 l12043 goal solve12044 solve12049
theorem solve12042 : AffineWireTree.Solves t12042 goal := N12042.conclusion
theorem solve12041 : AffineWireTree.Solves t12041 goal := AffineWireTree.combine t12041 l12041 goal solve12042 solve12043
theorem solve12040 : AffineWireTree.Solves t12040 goal := AffineWireTree.combine t12040 l12040 goal solve12041 solve12052
theorem solve12039 : AffineWireTree.Solves t12039 goal := N12039.conclusion
theorem solve12038 : AffineWireTree.Solves t12038 goal := N12038.conclusion
theorem solve12037 : AffineWireTree.Solves t12037 goal := N12037.conclusion
theorem solve12036 : AffineWireTree.Solves t12036 goal := AffineWireTree.combine t12036 l12036 goal solve12037 solve12038
theorem solve12035 : AffineWireTree.Solves t12035 goal := AffineWireTree.combine t12035 l12035 goal solve12036 solve12039
theorem solve12034 : AffineWireTree.Solves t12034 goal := N12034.conclusion
theorem solve12033 : AffineWireTree.Solves t12033 goal := N12033.conclusion
theorem solve12032 : AffineWireTree.Solves t12032 goal := N12032.conclusion
theorem solve12031 : AffineWireTree.Solves t12031 goal := AffineWireTree.combine t12031 l12031 goal solve12032 solve12033
theorem solve12030 : AffineWireTree.Solves t12030 goal := AffineWireTree.combine t12030 l12030 goal solve12031 solve12034
theorem solve12029 : AffineWireTree.Solves t12029 goal := AffineWireTree.combine t12029 l12029 goal solve12030 solve12035
theorem solve12028 : AffineWireTree.Solves t12028 goal := N12028.conclusion
theorem solve12027 : AffineWireTree.Solves t12027 goal := AffineWireTree.combine t12027 l12027 goal solve12028 solve12029
theorem solve12026 : AffineWireTree.Solves t12026 goal := AffineWireTree.combine t12026 l12026 goal solve12027 solve12040
theorem solve12025 : AffineWireTree.Solves t12025 goal := N12025.conclusion
theorem solve12024 : AffineWireTree.Solves t12024 goal := N12024.conclusion
theorem solve12023 : AffineWireTree.Solves t12023 goal := AffineWireTree.combine t12023 l12023 goal solve12024 solve12025
theorem solve12022 : AffineWireTree.Solves t12022 goal := AffineWireTree.combine t12022 l12022 goal solve12023 solve12026
theorem solve12021 : AffineWireTree.Solves t12021 goal := AffineWireTree.combine t12021 l12021 goal solve12022 solve12053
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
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
    have v11939 : Valid t11939 x := by
      refine push_valid 38 t11795 ⟨negLinear l11795, true⟩ x v11795 ?_
      change 0 < evalLinear (negLinear l11795) x
      rw [evalLinear_neg, e11795]
      exact neg_pos.mpr (hneg 4774 (by decide))
    have e11939 : evalLinear l11939 x = signedMass w 4796 := eval_mask w 4796 l11939 (by decide +kernel)
    have v12021 : Valid t12021 x := by
      refine push_valid 38 t11939 ⟨negLinear l11939, true⟩ x v11939 ?_
      change 0 < evalLinear (negLinear l11939) x
      rw [evalLinear_neg, e11939]
      exact neg_pos.mpr (hneg 4796 (by decide))
    exact solve12021 x (fun j => hw.nonneg _) (weights_mass w hw) v12021
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := W113Vega13.PhysicalCase.solution
