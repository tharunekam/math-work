import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1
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

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
def t0 := roots 4 true
def l0 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t656 := AffineClosure.negative t2 l2
def l656 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t754 := AffineClosure.negative t656 l656
def l754 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t862 := AffineClosure.negative t754 l754
def l862 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t934 := AffineClosure.negative t862 l862
def l934 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t935 := AffineClosure.positive t934 l934
def l935 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t936 := AffineClosure.positive t935 l935
def l936 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,1,-1,-1,1]
def t937 := AffineClosure.positive t936 l936
def t938 := AffineClosure.negative t936 l936
def l938 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,1,-1,1]
def t939 := AffineClosure.positive t938 l938
def l939 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,1,1,1,1]
def t940 := AffineClosure.positive t939 l939
def l940 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t941 := AffineClosure.positive t940 l940
def t942 := AffineClosure.negative t940 l940
def t943 := AffineClosure.negative t939 l939
def l943 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t944 := AffineClosure.positive t943 l943
def t945 := AffineClosure.negative t943 l943
def t946 := AffineClosure.negative t938 l938
def t947 := AffineClosure.negative t935 l935
def l947 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t948 := AffineClosure.positive t947 l947
def l948 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t949 := AffineClosure.positive t948 l948
def t950 := AffineClosure.negative t948 l948
def l950 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t951 := AffineClosure.positive t950 l950
def t952 := AffineClosure.negative t950 l950
def l952 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t953 := AffineClosure.positive t952 l952
def t954 := AffineClosure.negative t952 l952
def t955 := AffineClosure.negative t947 l947
def l955 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t956 := AffineClosure.positive t955 l955
def l956 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,-1,1,1,-1]
def t957 := AffineClosure.positive t956 l956
def l957 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t958 := AffineClosure.positive t957 l957
def l958 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,-1,-1,-1,1]
def t959 := AffineClosure.positive t958 l958
def l959 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t960 := AffineClosure.positive t959 l959
def t961 := AffineClosure.negative t959 l959
def t962 := AffineClosure.negative t958 l958
def l962 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t963 := AffineClosure.positive t962 l962
def t964 := AffineClosure.negative t962 l962
def t965 := AffineClosure.negative t957 l957
def l965 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,1]
def t966 := AffineClosure.positive t965 l965
def l966 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,1,1,-1]
def t967 := AffineClosure.positive t966 l966
def l967 : Linear 13 := ![-1,1,-1,1,-1,-1,1,-1,1,1,1,1,1]
def t968 := AffineClosure.positive t967 l967
def t969 := AffineClosure.negative t967 l967
def l969 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,1,1,-1,1,-1]
def t970 := AffineClosure.positive t969 l969
def l970 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t971 := AffineClosure.positive t970 l970
def t972 := AffineClosure.negative t970 l970
def t973 := AffineClosure.negative t969 l969
def t974 := AffineClosure.negative t966 l966
def t975 := AffineClosure.negative t965 l965
def l975 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t976 := AffineClosure.positive t975 l975
def t977 := AffineClosure.negative t975 l975
def l977 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t978 := AffineClosure.positive t977 l977
def l978 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t979 := AffineClosure.positive t978 l978
def t980 := AffineClosure.negative t978 l978
def t981 := AffineClosure.negative t977 l977
def l981 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t982 := AffineClosure.positive t981 l981
def t983 := AffineClosure.negative t981 l981
def l983 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,-1,1]
def t984 := AffineClosure.positive t983 l983
def t985 := AffineClosure.negative t983 l983
def t986 := AffineClosure.negative t956 l956
def l986 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t987 := AffineClosure.positive t986 l986
def t988 := AffineClosure.negative t986 l986
def t989 := AffineClosure.negative t955 l955
def l989 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,-1,1,1,-1,-1]
def t990 := AffineClosure.positive t989 l989
def l990 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t991 := AffineClosure.positive t990 l990
def t992 := AffineClosure.negative t990 l990
def l992 : Linear 13 := ![-1,1,1,-1,-1,1,-1,-1,1,-1,-1,1,1]
def t993 := AffineClosure.positive t992 l992
def l993 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,1]
def t994 := AffineClosure.positive t993 l993
def l994 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t995 := AffineClosure.positive t994 l994
def t996 := AffineClosure.negative t994 l994
def t997 := AffineClosure.negative t993 l993
def l997 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t998 := AffineClosure.positive t997 l997
def t999 := AffineClosure.negative t997 l997
def t1000 := AffineClosure.negative t992 l992
def l1000 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t1001 := AffineClosure.positive t1000 l1000
def l1001 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t1002 := AffineClosure.positive t1001 l1001
def t1003 := AffineClosure.negative t1001 l1001
def t1004 := AffineClosure.negative t1000 l1000
def t1005 := AffineClosure.negative t989 l989
def l1005 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t1006 := AffineClosure.positive t1005 l1005
def t1007 := AffineClosure.negative t1005 l1005
def l1007 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t1008 := AffineClosure.positive t1007 l1007
def l1008 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t1009 := AffineClosure.positive t1008 l1008
def l1009 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t1010 := AffineClosure.positive t1009 l1009
def l1010 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1011 := AffineClosure.positive t1010 l1010
def t1012 := AffineClosure.negative t1010 l1010
def t1013 := AffineClosure.negative t1009 l1009
def t1014 := AffineClosure.negative t1008 l1008
def t1015 := AffineClosure.negative t1007 l1007
def t1016 := AffineClosure.negative t934 l934
def l1016 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1017 := AffineClosure.positive t1016 l1016
def l1017 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t1018 := AffineClosure.positive t1017 l1017
def t1019 := AffineClosure.negative t1017 l1017
def l1019 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t1020 := AffineClosure.positive t1019 l1019
def t1021 := AffineClosure.negative t1019 l1019
def t1022 := AffineClosure.negative t1016 l1016
def l1022 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,-1,1,-1]
def t1023 := AffineClosure.positive t1022 l1022
def t1024 := AffineClosure.negative t1022 l1022
def l1024 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1025 := AffineClosure.positive t1024 l1024
def l1025 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t1026 := AffineClosure.positive t1025 l1025
def l1026 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,1,1]
def t1027 := AffineClosure.positive t1026 l1026
def l1027 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1028 := AffineClosure.positive t1027 l1027
def t1029 := AffineClosure.negative t1027 l1027
def t1030 := AffineClosure.negative t1026 l1026
def t1031 := AffineClosure.negative t1025 l1025
def l1031 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1032 := AffineClosure.positive t1031 l1031
def t1033 := AffineClosure.negative t1031 l1031
def l1033 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,1,1]
def t1034 := AffineClosure.positive t1033 l1033
def l1034 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1035 := AffineClosure.positive t1034 l1034
def t1036 := AffineClosure.negative t1034 l1034
def t1037 := AffineClosure.negative t1033 l1033
def t1038 := AffineClosure.negative t1024 l1024
end W113Vega13.C04

namespace W113Vega13.C04.N937
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t937
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t937.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,13951,0x210110101100,[.raw 2 0x3dd775f 8 0x130020133020c04]⟩,⟨2,0x348cc,0x101001020011,[.raw 2 0x377dff5 12 0x1330201320130012c020a08]⟩,⟨2,0x1f85d,0x102001010011,[.raw 2 0x37fddf5 10 0x133020134020a020306]⟩,⟨2,25405,0x102001011011,[.raw 2 0x37fdd75 10 0x1330203040134020a04]⟩,⟨2,32399,0x1000110120100,[.raw 2 0x1fd77df 14 0x1320131012c060133020a020306]⟩,⟨2,82203,0x100100120100,[.raw 2 0x37df7df 14 0x1330131012c060132020a020306]⟩,⟨2,33804,0x1012110100100,[.raw 2 0x1dd77df 10 0x134020a040133020304]⟩,⟨2,60380,0x1210110100100,[.raw 2 0x1dd77df 10 0x131020c040133020304]⟩,⟨2,6514,0x111001020011,[.raw 2 0x357dff5 12 0x133020a0401320130012c06]⟩,⟨2,16627,0x111001021011,[.raw 2 0x357df75 14 0x133020a02030601320131012c06]⟩,⟨2,34812,0x1002110100100,[.raw 2 0x1fd77df 10 0x134020133020a020306]⟩,⟨2,0x1da2d,0x1001100110200,[.raw 2 0x1f5f5ff 14 0x12d02090401320130012e020308]⟩,⟨2,11359,0x1001100111200,[.raw 2 0x1f5f57f 12 0x12c02090401320130012e06]⟩,⟨2,17083,0x111011001211,[.raw 2 0x3575f75 14 0x1320130012e020902030a012d02]⟩,⟨2,61139,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,0x21d4d,0x110110201110,[.raw 2 0x35d7f57 21 0x3730012b021e0c1d021a0a190c1032033c11012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t937.length) := [(10398,0,0),(20240,0,1),(20823,0,2),(20495,0,3),(20821,0,4),(20364,0,5),(20861,0,6),(20325,0,7),(21141,0,8),(20240,0,9),(21021,0,10),(20155,0,11),(20635,0,12),(0x737e6,0,36),(0xde126,0,45),(10627,1,1),(20011,1,2),(20614,1,3),(20415,1,4),(20818,1,5),(20343,1,6),(20981,1,7),(20009,1,8),(20572,1,9),(19895,1,10),(21643,1,11),(20479,1,12),(10563,2,2),(20621,2,3),(20728,2,4),(20389,2,5),(20690,2,6),(19974,2,7),(21138,2,8),(20737,2,9),(20992,2,10),(19810,2,11),(20506,2,12),(10311,3,3),(20497,3,4),(20645,3,5),(20552,3,6),(20627,3,7),(20577,3,8),(20614,3,9),(20631,3,10),(20539,3,11),(20658,3,12),(77739,3,16),(0x50365,3,31),(18584,3,50),(10280,4,4),(20516,4,5),(20629,4,6),(20606,4,7),(20443,4,8),(20842,4,9),(20880,4,10),(20377,4,11),(20509,4,12),(10282,5,5),(20664,5,6),(20731,5,7),(20662,5,8),(20384,5,9),(20519,5,10),(20816,5,11),(20767,5,12),(10379,6,6),(20750,6,7),(20570,6,8),(20414,6,9),(20902,6,10),(20104,6,11),(20827,6,12),(10388,7,7),(20688,7,8),(20063,7,9),(19982,7,10),(21272,7,11),(20684,7,12),(0x6ea90,7,52),(10129,8,8),(20992,8,9),(21164,8,10),(19626,8,11),(20821,8,12),(10368,9,9),(20311,9,10),(20748,9,11),(20183,9,12),(10496,10,10),(19662,10,11),(20704,10,12),(0x4b3da2,10,49),(0x1a3e1e,10,51),(0x191d7f,10,52),(10931,11,11),(20465,11,12),(0x13dcc2,11,46),(10443,12,12),(42542,12,43),(0x4a542,12,44),(0xe7c20,12,48),(0x35984,13,44),(0x85e58,14,36),(0x3c594,14,48),(0xac30d,16,46),(35319,18,40),(164,18,43),(0x1d7cf,18,44),(0x523b4,18,45),(49306,18,46),(0x2d77e,19,46),(1081,22,31),(13349,22,37),(2258,22,38),(2111,22,39),(0x54605,23,47),(40927,23,52),(0xfbe6c,24,47),(0x93842,24,48),(0x82fa3,24,49),(0x3fd21,25,46),(97897,25,52),(6676,29,39),(4315,29,49),(67265,30,46),(0x5a942,31,34),(6226,31,39),(0x57a95,31,46),(0x6e071,31,47),(0x68a2b,31,48),(65130,32,52),(0x17b646,34,51),(0xfa295,35,46),(0x17084a,35,52),(0x1f0e68,36,46),(0x1e3ebb,36,47),(0x5dfaa7,36,48),(0x253961,36,51),(0x15c111,36,52),(0x1b077,37,40),(7928,37,43),(21928,38,47),(6417,38,48),(2547,38,49),(2618,39,51),(0x352f9,40,52),(11449,43,46),(16193,43,48),(0x1d793,43,52),(0x144080,44,48),(98174,46,46),(0x21c72d,46,51),(0x83ef2,47,51),(0xc3501,47,52),(24189,48,50),(0x69446,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(10585,![1,-4,3,0,3,-3,-1,0,-1,-1,0,1,3]),(264,![7,-33,12,0,-3,-2,36,3,10,14,22,-40,-16]),(652,![16,2,-15,0,-16,18,17,40,-23,-24,12,-5,32]),(920,![17,18,-21,0,-23,18,-4,-6,19,36,10,-15,-40]),(1790,![18,-28,23,0,6,-5,8,-16,19,-3,27,-40,7]),(2144,![15,-2,2,0,-24,16,2,39,-40,12,21,-13,21]),(382,![19,-32,5,0,0,40,13,-19,-21,-8,-33,5,-16])]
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
theorem conclusion : AffineWireTree.Solves t937 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N937

namespace W113Vega13.C04.N941
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t941
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t941.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,68212,0x111001020011,[.raw 2 0x357dff5 14 0x1350133012e0601320130012c06]⟩,⟨2,0x3e6f9,0x101001020011,[.raw 2 0x377dff5 14 0x13302013501320130012e012c0a]⟩,⟨2,55776,0x1210110101100,[.raw 2 0x1dd775f 13 0x1370130012c01250209013302]⟩,⟨2,0x1961e,0x1001100111200,[.raw 2 0x1f5f57f 12 0x12c02090401320130012e06]⟩,⟨2,19589,0x1000100110200,[.raw 2 0x1fdf5ff 14 0x12d0201320130012e020902030a]⟩,⟨2,30758,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201320130012e020908]⟩,⟨2,26752,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,0x3e0bf,0x110110201110,[.raw 2 0x35d7f57 27 0x193419336e30022b041e0e1d041a0a190a170a1418107817012f02]⟩,⟨2,0x1c698,0x111011000211,[.raw 2 0x3575ff5 12 0x1320130012e020908012c02]⟩,⟨2,14427,0x1001110120100,[.raw 2 0x1f577df 30 0x1af3101af2f02ac2d072b0c290526781b321a02ca18460d07b615013402]⟩,⟨2,32507,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,21758,0x110001021011,[.raw 2 0x35fdf75 30 0x1340201af3101af2f02ac2d072b0c290526781b321a02ca18460d07b615]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t941.length) := [(1282,0,0),(4695,0,1),(5213,0,2),(0x49c92,0,3),(4013,0,4),(4464,0,5),(5354,0,6),(3474,0,7),(4308,0,8),(5213,0,9),(3485,0,10),(4477,0,11),(4260,0,12),(0x1045bb,0,48),(2378,1,1),(3062,1,2),(4321,1,3),(4272,1,4),(4653,1,5),(4427,1,6),(4001,1,7),(5251,1,8),(4536,1,9),(4824,1,10),(5140,1,11),(4017,1,12),(2167,2,2),(4341,2,3),(5079,2,4),(4044,2,5),(4543,2,6),(4517,2,7),(4414,2,8),(3904,2,9),(5094,2,10),(4269,2,11),(4499,2,12),(2218,3,3),(4392,3,4),(4393,3,5),(4376,3,6),(4374,3,7),(4423,3,8),(4423,3,9),(4389,3,10),(4400,3,11),(4420,3,12),(99974,3,27),(0xa9f60,3,28),(0xbe8ca,3,29),(0x26a41,3,38),(1470,4,4),(5031,4,5),(5621,4,6),(4812,4,7),(4006,4,8),(4946,4,9),(3990,4,10),(3422,4,11),(5033,4,12),(2092,5,5),(3674,5,6),(4041,5,7),(4523,5,8),(4053,5,9),(4267,5,10),(4967,5,11),(4202,5,12),(1380,6,6),(4976,6,7),(3878,6,8),(3559,6,9),(4651,6,10),(4111,6,11),(4020,6,12),(1844,7,7),(4633,7,8),(4803,7,9),(4421,7,10),(4774,7,11),(4052,7,12),(2210,8,8),(4561,8,9),(4217,8,10),(4136,8,11),(4056,8,12),(2168,9,9),(5098,9,10),(4056,9,11),(3771,9,12),(2137,10,10),(3784,10,11),(3977,10,12),(0x74339,10,48),(2302,11,11),(5053,11,12),(0xe64df,11,46),(2426,12,12),(0x35a00,15,48),(0x65ad2,16,46),(50841,16,49),(0x3294f,18,44),(0x237fe,18,45),(0x1ea5f,18,46),(0x1acdc,19,46),(0x90458,20,49),(0xcec97,20,51),(0x1d1d6,20,54),(83437,20,55),(98437,22,22),(88813,22,24),(0x4b259,22,31),(12331,22,39),(0x5d1d7,22,49),(0x5171a,22,50),(74969,22,55),(0x259c5,23,47),(57578,23,48),(69371,24,34),(0x34edc,24,46),(0x381a1,24,47),(841,25,39),(0x6db47,29,46),(0x31781,29,51),(83488,29,54),(15777,30,46),(0x269af,31,34),(0x97be4,31,46),(0x3ab36,31,47),(21482,31,54),(0x3f155,32,49),(13636,34,39),(23695,34,43),(0x400b3,34,51),(0x7b5ac,34,55),(2861,35,39),(0x1dddc5,36,46),(0x58477a,36,48),(0x2e1bed,36,51),(0x2b4950,36,54),(722,39,39),(47739,39,46),(23637,39,51),(38988,39,52),(45132,39,55),(0x78e7a,40,47),(0xa1433,40,51),(0x22215,40,54),(44987,41,46),(22982,43,49),(36939,43,54),(0x1c593,44,49),(0x2e51e,44,55),(0x63be2,45,48),(0x8b44e,45,55),(0x209abe,46,51),(0xaea84,48,54),(0x2abcb,48,55),(0xccad7,49,52),(0x101851,51,52),(0x234a28,52,55),(0x8e201,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(770,![12,-40,19,0,3,-10,28,15,-6,8,23,-33,-2]),(695,![7,-27,17,0,9,1,-3,2,-26,-39,-27,19,40]),(722,![16,-23,-26,0,40,-15,-7,-17,17,-10,21,23,-12]),(617,![40,-37,-12,0,-24,11,38,24,6,3,31,-26,14]),(776,![5,29,-40,0,-9,0,6,21,20,17,3,9,-37]),(201,![31,-15,5,0,9,16,0,-40,40,-13,-26,-9,-26]),(244,![36,7,-6,0,16,-6,-40,21,-11,-24,5,-6,1])]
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
theorem conclusion : AffineWireTree.Solves t941 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N941

namespace W113Vega13.C04.N942
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t942
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t942.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x30e064e3c44,0x1001102111000,[.raw 2 0x1f5f57f 14 0x137020c02030601320130012e06]⟩,⟨2,0xa31fe65a444c,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x137020c0401320130012e020308]⟩,⟨2,0x618455d9e0cc,0x1102111000,[.raw 2 0x3f5f57f 14 0x13702030401320130012e020c08]⟩,⟨2,0x517dd4de24d4,0x1210110101100,[.raw 2 0x1dd775f 8 0x130020c04013302]⟩,⟨2,0x6e02fcecd9d0,0x1001100111200,[.raw 2 0x1f5f57f 12 0x12c02090401320130012e06]⟩,⟨2,0x4094fdb2923c,0x1000110121100,[.raw 2 0x1fd775f 14 0x1320130012c0601350133012e06]⟩,⟨2,0x1314c19a8f2c,0x201001010011,[.raw 2 0x3f7ddf5 8 0x133020130020c04]⟩,⟨2,0xce1cd398985c,0x101001020011,[.raw 2 0x377dff5 14 0x13302013501320130012e012c0a]⟩,⟨2,0x6787b2f38048,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12c0205370534053305320a30052e021b02180216040e0f15]⟩,⟨2,0x39d3c04028c0,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x7d1346bfa580,0x110012000111,[.raw 2 0x35f7fd5 14 0x1320130012e060137020c020306]⟩,⟨2,0x72e7c650e94c,0x110110201110,[.raw 2 0x35d7f57 27 0x193419336e30022b041e0e1d041a0a190a170a1418107817012f02]⟩,⟨2,0x7f30866257e0,0x111001020011,[.raw 2 0x357dff5 14 0x1350133012e0601320130012c06]⟩,⟨2,0x233d1965602c,0x1110001000211,[.raw 2 0x15fdff5 21 0x12e020c040537053405330531021f061802160a0f]⟩,⟨2,0x1f086be1662c,0x1110010201111,[.raw 2 0x15f7f55 16 0x1320130012e0222020c02030c013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t942.length) := [(0x63c957d76cd48,0,52),(0x2359d4a24b520,3,15),(0x49b6f9afbb414,3,16),(0x5e4ca2f37c88,3,24),(0x145fec37b9cc0,7,22),(0x15cc510b82cdd0,12,12),(0x2ecfd0573a428,12,15),(0xe9e3b8c2c974,12,44),(0x43082f3d0378,13,22),(0x8ea3fc92304,13,54),(0x3decd0f7678,15,24),(0xdefe9a463836,15,48),(0xa115cac6728,16,16),(0x45afcfe6092f8,16,34),(0xd4b9134f954,16,43),(0x23957bae0fbbc,16,46),(0x104f91dd8de90,16,51),(0x51440c61b434,16,54),(0x541df91d3fba0,18,34),(0xccb503ef178c,18,44),(0xc9dc4ac99a78,18,46),(0xd8fa49b93364,18,47),(0x20e826f18674c,18,52),(0x2a82bce9b2fb8,18,55),(0xa68362e6a888,20,22),(0x11d62e2d09770,20,46),(0x1e6756f020590,20,51),(0x2e5f69f979e78,20,55),(0x36600f3d1ee,21,49),(0x3e10d7c2cc58,22,22),(0x39807428b0a8,22,24),(0x489cbaf36e98,22,29),(0x2735877ba310,22,31),(0x598b8df5010,22,43),(0x873258eea0b8,22,49),(0x12d1894ef3848,22,50),(0x54fd23a59ea0,22,51),(0xa959a325ce40,24,24),(0x196914eb8b204,24,44),(0x1b95ad9a94144,24,47),(0x8bfbd19742e,24,48),(0x21183abc35770,24,52),(0xce5f7c262654,27,46),(0x35cc13e622c8,27,52),(0x220216da48f98,29,34),(0x15a066e1d2f2,29,48),(0x46e4629ae2a4,29,51),(0x2da541daca848,29,52),(0x12c9bc5ee5d34,29,55),(0x55eb3d1eeb20,31,31),(0x5b769f6143f8,31,34),(0x1e1f391102080,31,36),(0x13dfb031cc11c,31,46),(0x2651e0ebc85a2,31,48),(0x18781d9e03d9e,31,49),(0x3db630779790,31,52),(0x178ea34ed77c,34,43),(0x21f7c8596c80,35,54),(0x307ed5bafd734,36,40),(0x8ecc2fa88cf68,36,51),(0x94f818c8a6a,39,51),(0x4e8d9706325,41,49),(0x15884b31ffbd,43,48),(0x27592502f2e3,43,49),(0x6051eed788c8,43,51),(0x298c5b0cfbb4,43,54),(0x7b05389bc734,44,48),(0x169202e586a4d,45,48),(0x5d1f5fb65ebe5,45,49),(0x1d1f5fe6fca12,46,51),(0x6a4766a3ca902,48,53),(0xb56bcd075ac8,49,50),(0x28c99bc728069,49,53),(0x344ab9a91db32,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t942 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N942

namespace W113Vega13.C04.N944
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t944
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t944.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x198e965f0840d10642b4,0x1000110121100,[.raw 2 0x1fd775f 14 0x1320130012c0601350133012e06]⟩,⟨2,0x3623461a2fbd1a7bc4e0,0x111001020011,[.raw 2 0x357dff5 14 0x1350133012e0601320130012c06]⟩,⟨2,0x78b1ebc2e520a77746e8,0x101001010021,[.raw 2 0x377ddfd 27 0x1330205370a360f350f340532142d01271424041f041604142317]⟩,⟨2,0x4697167a6391eebf750,0x111001021011,[.raw 2 0x357df75 12 0x13402090401320130012d06]⟩,⟨2,0x4155da9b7111746bc84,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013401320131020908]⟩,⟨2,0x312f8f6347440323a438,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201320130012e020908]⟩,⟨2,0x2e9f6e6ecbe87fb91ffc,0x111011000211,[.raw 2 0x3575ff5 12 0x1320130012e020908012c02]⟩,⟨2,0x24727709523d3162d748,0x110011000211,[.raw 2 0x35f5ff5 12 0x1320130012e06012c020904]⟩,⟨2,0x26067044857ff190b8fc,0x1210110101100,[.raw 2 0x1dd775f 13 0x1370130012c01250209013302]⟩,⟨2,0x43627dbf69a250435f00,0x1001100111200,[.raw 2 0x1f5f57f 12 0x12c02090401320130012e06]⟩,⟨2,0xd82dea9f89e37fe653c,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x40cc154c33eba3ea06ec,0x1010110101120,[.raw 2 0x1dd775f 27 0x5370a360f350f340532142d01271424041f041604142317013302]⟩,⟨2,0x78e60c28925f20245388,0x110110201110,[.raw 2 0x35d7f57 25 0x536053405330f30041e041d021a0218021406101e15012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t944.length) := [(0x3578bc3bff6c34d9f6728,3,27),(0x2218ac6ae6b77748c530,3,29),(0xca5abbd5b59e90330ab8,3,31),(0x63775b9be6b331a8210c,3,38),(0x7876d6f45d016ab7fe70,3,41),(0x641ce497b97733904b68,9,20),(0x163eecff2daff16325d0,9,24),(0x1a52304f04f5c941d9a,13,39),(0x780e8bb86dd859e54a74,14,47),(0x1ec4a0dd9fa066ce1c58,14,49),(0x182ed58b7072582c0744,14,54),(0x146f9b923ce19ed36a6,15,39),(0xd509611e7d00fed5c4c,16,39),(0x611705642780dae41e70,16,48),(0x22f2ee11382ef548cd6,17,39),(0x2a54e9088955043f8fe,18,39),(0xef627d4a17f9e609c3a8,18,44),(0x636bf652dcfe3b949e0c,18,46),(0x1f12333d06016dc95ad4,18,48),(0x8977ea4cb1eee92b0bac,18,52),(0x1ededc85c12e782724b0,18,54),(0x59a544c76d5002b98514,19,46),(0x3dc8539f659347c9fde0,20,29),(0x26efa4b21948f10e3768,21,49),(0x7190cfa06190220335f0,22,24),(0xa1bbfb17b1dff4ccfa0,22,27),(0x7679f277436bb3a1cbd0,22,31),(0x914b9993ca7e5c3e488,22,39),(0x16d580935d4987817378,22,40),(0xd9debdaab8e792b8262c,22,54),(0x258429d37536a7d44f28,23,46),(0x15b2f9ee8070e8e701564,23,47),(0x1dd5ed2a298c3d61e1c8,23,48),(0x41c642799a621638a2bc,24,47),(0x3a13f525a6d6245a7058,27,46),(0x75fcd2479303b9b59640,29,29),(0x9605427903262c39dda0,29,46),(0x8523272704eae14c3e08,29,48),(0x19d77036a57875704dea4,31,46),(0xcc6fed03a5b303240d90,31,47),(0xec85017a77a32a4265fc,33,48),(0xaf5631e4253648ac3810,34,51),(0x2fc1b08b2d9525f236350,35,55),(0x26dbd3ca4aff92dd88d14,36,46),(0x9afdde5aa0bab1864b07c,36,48),(0x1e07c84d55b1de8f07f2a,37,54),(0x1d218ac57193b8c212c,38,44),(0x62be3d88930c72463f4,38,47),(0x1f330290a9706b4a69,39,43),(0x6eba2007d8c79142586,39,45),(0x25060284be53670e2713,39,46),(0xc63799bb4efd4a13a8a,39,47),(0x4ba99b2dbc683d85e97,39,52),(0x9585c04bc8c44088915,39,55),(0xd1feec92d1e930a12d40,40,40),(0x1ab7dfc16246e1ef2f42,41,46),(0x6b5196941cdfdea420a,41,48),(0x84b156ca201427d2ac0,42,49),(0xf436171384b820e5d0,42,54),(0x85809878812f845e136,43,51),(0x2093f554d7ab04398b1e6,44,44),(0x42acd2f2078a161127cb4,44,48),(0x15a3e0d218f598212027c,44,55),(0x1238affef339a1349e5e2,45,45),(0x13df4f0a26ed45d84ced6,45,47),(0x6aa5e87b53cac60b44804,45,51),(0x15ddbabaf7303bef57498,45,55),(0x26d304c4a70088d1a806,46,51),(0x1d1c45a57038ba6c1542,47,49),(0xdcb3a1d040dc69a398e4,47,50),(0xfb6c13aeccb8c55fe108,47,55),(0xef3d28fb7141bb6b5dfe,48,53),(0x286be35b180e133d33fce,51,52),(0x7225ea3da5a18c7dc8bc,51,55),(0x3de3bb1f08830f8dcf91c,52,55),(0x20a66d9da001eeb222e6,54,54),(0x9185e2a4df9276634728,54,55),(0x1a64eb4d4827f641301b0,55,55)]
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
theorem conclusion : AffineWireTree.Solves t944 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N944

namespace W113Vega13.C04.N945
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t945
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t945.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3e9e589e33d3c0,0x1000110121100,[.raw 2 0x1fd775f 14 0x1320130012c0601350133012e06]⟩,⟨2,0x2f9569c5aae12a,0x1001102110000,[.raw 2 0x1f5f5ff 14 0x137020c0401320130012e020308]⟩,⟨2,0x983601b075a280,0x1001102111000,[.raw 2 0x1f5f57f 14 0x137020c02030601320130012e06]⟩,⟨2,0xc0912baeeb1000,0x1102111000,[.raw 2 0x3f5f57f 14 0x13702030401320130012e020c08]⟩,⟨2,0x730fb61279f4,0x1010110121100,[.raw 2 0x1dd775f 14 0x13501320130012e012c0a013302]⟩,⟨2,0x6530c00817e9c8,0x101001020011,[.raw 2 0x377dff5 14 0x13302013501320130012e012c0a]⟩,⟨2,0x9d5ec04349d75c,0x101001010021,[.raw 2 0x377ddfd 21 0x1330219363235192e012b01273224320c32033211]⟩,⟨2,0xdf46526cfc15f4,0x111001020011,[.raw 2 0x357dff5 14 0x1350133012e0601320130012c06]⟩,⟨2,0xe35e2398429ac0,0x1000100111200,[.raw 2 0x1fdf57f 23 0x12c020a3705360f3405330a30041b041802160a0e1913]⟩,⟨2,0x42ba248363b592,0x110012000111,[.raw 2 0x35f7fd5 14 0x1320130012e060137020c020306]⟩,⟨2,0x6730cac6c84352,0x110012001111,[.raw 2 0x35f7f55 14 0x1320130012e0203080137020c04]⟩,⟨2,0xdeda59b7757d24,0x1210110101100,[.raw 2 0x1dd775f 8 0x130020c04013302]⟩,⟨2,0x292740176bb17c,0x1110120100,[.raw 2 0x3f577df 29 0x193714360f34053319310f2e061d041b20180216060d37170134020c04]⟩,⟨2,0x2b6e229ddbb362,0x1010110101120,[.raw 2 0x1dd775f 21 0x19363235192e012b01273224320c32033211013302]⟩,⟨2,0xac240dc2cd26e8,0x110001001211,[.raw 2 0x35fdf75 32 0x12e02030401af3101af2f02ac2d072b0c290526781b321a02ca18460d07b615]⟩,⟨2,0x2170efb843d7fa,0x1110001001211,[.raw 2 0x15fdf75 31 0x12e020c020306193714360f34053319310f2e061d041b20180216060d3717]⟩,⟨2,0x22692368de15b8,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t945.length) := [(0x29c5a7b45c2d2c4,12,13),(0x27bff54a7e8fe8,13,14),(0x3b0f620ef5a068,13,22),(0x491fad1c833344,14,14),(0x7774bd3be08c1c,14,50),(0x422cbb1c453c74,15,24),(0x22350764e33b492,15,48),(0x1b4af1ca81e260,16,16),(0x17d26ac37c13148,16,18),(0x35196ac72dbdc74,16,34),(0x1f011c7672f600c,16,44),(0x31b7d49721148cc,16,46),(0x4201e292030058,16,52),(0x2e24cf0da7d490,18,18),(0x82b7077dcdf618,18,22),(0x3279b01cde1764,18,25),(0x598988dc9a11e8,18,34),(0x2e9cfdb9bd9fe9e,18,44),(0x192eede11b5df3e,18,47),(0x3b82d3904693ee6,18,52),(0x14a848ebff808e0,18,54),(0x4097cc81b95b7ea,18,55),(0xa63fc0b690b5c0,20,22),(0x40592c5281930,20,29),(0x158948efbe87a6,20,39),(0xb1a73eed49f7c0,20,46),(0xdd80bf959b37a6,20,51),(0x24aac544f8f81d4,20,54),(0x32edbb25518eeb6,20,55),(0x30dbf99c39ea5c,22,23),(0x15ea9cd20a4a28,22,24),(0x138e3973ed26de,22,50),(0x10196a7a01ab658,22,51),(0x11524e11407dd36,22,53),(0x1f7a804b57c9db2,23,48),(0xfb1f0e7aead528,23,49),(0x11b172cbeeffd76,23,54),(0x6ccc34d765cecc,24,24),(0x2611650b329e3c,24,34),(0xdf6cc7acd3dfa4,24,35),(0x26b9fa353aec424,24,44),(0xf88fc9347dc234,24,48),(0x4765c805ada3d4,24,51),(0x2141f1824be0502,24,52),(0x191e8a2c7a463b2,27,46),(0x15ef81ba6bae5b8,27,54),(0x95416c89d3ccec,28,29),(0x1cb872a306f855c,28,36),(0xd6a7ccce5dda44,29,29),(0x57c1d8b60ec934,29,31),(0xbdab30cfe279a,29,39),(0x37c630fb14ce4,29,43),(0xf962ca0c6e446a,29,46),(0x39d90a8c8de6faa,29,52),(0x1d87583396f4b8e,29,54),(0x20f12229b58533c,29,55),(0x1af566d53dd6a4,31,31),(0x1b48ba302275452,31,46),(0x32ca2386cd7391e,31,48),(0xc32824d877d92a,31,52),(0x96e01682f4cfd,41,48),(0x40d9eb323a984,41,49),(0x4ec0914ba4b51e,43,49),(0x2f081f6170c5a8,43,51),(0x36c66846f5a45f,44,51),(0x22f6afab16b3f4e,45,49),(0x63407182677b4a4,45,51),(0x3d2ff98d1882d00,48,53),(0x11bc5fbece52f39,49,54),(0x11bc5fbece52f39,49,55)]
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
theorem conclusion : AffineWireTree.Solves t945 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N945

namespace W113Vega13.C04.N946
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t946
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t946.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xe11b067c33333e37634,0x101001020011,[.raw 2 0x377dff5 10 0x13302012c020a020706]⟩,⟨2,0xc47cb3cc558bd2609b2,0x111001020011,[.raw 2 0x357dff5 10 0x133020a04012c020704]⟩,⟨2,0x36eccd45262e4ef485e,0x110001021011,[.raw 2 0x35fdf75 30 0x1340201af3101af2f02ac2d072b0c290526781b321a02ca18460d07b615]⟩,⟨2,0x1c658a449c2f29633ce,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x559429b964afb8af434,0x110001001211,[.raw 2 0x35fdf75 32 0x12e02030401af3101af2f02ac2d072b0c290526781b321a02ca18460d07b615]⟩,⟨2,0x319c3fd707194bfc73e,0x210110101100,[.raw 2 0x3dd775f 8 0x130020133020c04]⟩,⟨2,0x77b7e9b1c811afd6aa0,0x1210110101100,[.raw 2 0x1dd775f 8 0x130020c04013302]⟩,⟨2,0x6b48ac64c8b184ac4d2,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x12d020904012e0207020306]⟩,⟨2,0x110eb9cfca76381c188,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c020904012e020704]⟩,⟨2,0x8fd084de4ddb5ec52c0,0x110110201110,[.raw 2 0x35d7f57 27 0x193419336e30022b041e0e1d041a0a190a170a1418107817012f02]⟩,⟨2,0x536d2426ecacb1b8200,0x1001110120100,[.raw 2 0x1f577df 30 0x1af3101af2f02ac2d072b0c290526781b321a02ca18460d07b615013402]⟩,⟨2,0x1bd15d4eaa6c5920f46,0x110120101100,[.raw 2 0x35df75f 6 0x13002013202]⟩,⟨2,0xe56e7473a87cc0412,0x100100121100,[.raw 2 0x37df75f 12 0x1330130012c060132020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t946.length) := [(0x137bc3decea1ad6829ec,0,46),(0xc423f0269fc106aaf94,3,16),(0x38955ac6c761e3951f54,3,31),(0x2fa28920c1b3812b9810,9,20),(0xb461fe7b94a84ad80000,9,36),(0x13598b0b4e57540f1c00,12,16),(0x45ec0dca5637df0a15c8,12,35),(0xbf0a3e746eff684bc0,12,39),(0x11f6ddf450abc68c2f7e,12,44),(0x1557cd73b958884534c,12,45),(0x14e759c297b90ec4928ec,12,52),(0xbf76e7234fe26d58c58,13,22),(0x1e2507abd6f473157e,13,39),(0x22f44cb82d4213e4086,13,49),(0x95854134942c39696f6,13,52),(0x1b4a5dece9ac27bd24c4,14,36),(0x15dd96ea9a6d0c68310,14,39),(0x1a381def8fe10da0548c,14,45),(0x706e3b7690d9f0b4ef6,14,47),(0x5c32f4dabf796b32e30,14,49),(0x224b4c599398f074c30,15,22),(0x1ed061c4ca5e8d2a3dea,15,48),(0x17af5c9a4e0131e0a0b8,16,48),(0x1a2e29823636c945a694,16,53),(0x14c39253153589bfe942,18,44),(0x225856b6a046bdd578ee,18,45),(0x1342d2e2dd5934d5bdc4,20,29),(0x7f18f8bd1d7ae014958,20,37),(0x1aaac6dcca9024bca06a,20,49),(0xb81534050e737e445d2,20,53),(0x8438fca1bb2e1616b42,21,49),(0x8cbbfffc5b00c78d11c,22,22),(0x8450607d46d601a8754,22,23),(0x40b61676977797370c0,22,25),(0x21967c18ec393112de4,22,31),(0x56fdd4ca407a7ca782,22,38),(0x1185bf928c6ef8550f0,22,39),(0xfded01fae24a34da748,22,52),(0x13f3725958f4ae199956,22,53),(0xcfc49e200184b3ab88,23,39),(0x1932c12dc0b17cd45f84,23,46),(0x326f9bbd31ba4b3c1536,23,47),(0x20435884c5fa650f9f7c,23,48),(0xb92d14005e8bfaae09e,23,49),(0x84810f1ec9cfe737f9c,24,24),(0x6067bbf44b82f2560b6,24,45),(0x35c765a98510028a7656,24,47),(0x79ff4521cf2ccd31e58,25,37),(0xb10df353a11bc2cd0d4,28,36),(0x20b42545ddc38ea502c,28,53),(0x5f4a01ea2113075475c,29,29),(0x6181dec01ffa0f99574,29,36),(0x11558068cd07a33e9424,29,40),(0xf7768dce22a950d12fe,29,46),(0x3e447be095f5b66d7588,29,52),(0x682bad23123c50abe2a,29,53),(0x343e87f84046477bbbee,31,47),(0x3012fe2af4ebce4f6058,31,48),(0x159aac6fabd2ace49390,33,53),(0x19b49bff4d30bc390f96,36,37),(0xb7194d602d049557fe,36,39),(0x569ab222f9bc251e7066,36,48),(0x18e2fa5ee4a73ca3ae22,36,51),(0x5aa78ada602638a3f9,37,39),(0x105b8afc6391cc09991c,37,50),(0x6a6f27561dd9b951db1b,37,52),(0x12ac5f8c4bb64f81cd9,38,49),(0xdc3fcf76ad88178d7d4,40,53),(0x44a8eadbdedcfe330c8,41,53),(0x1e264b89d90bf976c59,42,49),(0x3610b13a14b8161e8f5,42,53),(0x3307fd3671ad58b1cb6,43,53),(0x27bad3e69fe820079fb4,44,48),(0x3af7a8096e5d4ed50a8b,45,49),(0x5fad72946cdedc9e281b,48,52),(0x7afeb2f512e7ac07d6bd,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4be704c1df0a923d854,![2,-3,3,0,1,-4,1,4,-1,-3,1,0,4]),(0xd0cb3ea431d2f73e0,![34,10,-16,0,12,-11,-10,-9,14,-16,40,-2,-15])]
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
theorem conclusion : AffineWireTree.Solves t946 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N946

namespace W113Vega13.C04.N949
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t949
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t949.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,60477,0x201001011011,[.raw 2 0x3f7dd75 8 0x134020131020c04]⟩,⟨2,39210,0x101001012011,[.raw 2 0x377ddf5 6 0x13402013302]⟩,⟨2,78166,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013401320131020a08]⟩,⟨2,0x1c1c0,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x32523,0x101021010011,[.raw 2 0x377ddf5 10 0x1340132013106013302]⟩,⟨2,9435,0x111001021011,[.raw 2 0x357df75 10 0x134020a04012d020704]⟩,⟨2,0x1b5ab,0x1010120101100,[.raw 2 0x1ddf75f 10 0x1330201340132013106]⟩,⟨2,95480,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c020904012e020704]⟩,⟨2,0x31127,0x110110201110,[.raw 2 0x35d7f57 21 0x3730012b021e0c1d021a0a190c1032033c11012f02]⟩,⟨2,82940,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e020704012c020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t949.length) := [(7301,0,0),(14895,0,1),(15763,0,2),(15235,0,3),(16882,0,4),(14420,0,5),(14138,0,6),(14116,0,7),(15131,0,8),(15812,0,9),(16424,0,10),(15112,0,11),(15128,0,12),(7870,1,1),(14872,1,2),(15306,1,3),(14867,1,4),(14645,1,5),(15345,1,6),(15435,1,7),(15492,1,8),(15695,1,9),(16099,1,10),(15615,1,11),(15543,1,12),(7442,2,2),(15214,2,3),(14821,2,4),(15497,2,5),(16181,2,6),(15769,2,7),(15574,2,8),(14523,2,9),(14813,2,10),(15347,2,11),(15331,2,12),(7665,3,3),(15047,3,4),(15341,3,5),(15303,3,6),(15421,3,7),(15318,3,8),(15253,3,9),(15231,3,10),(15233,3,11),(15239,3,12),(0x298741,3,34),(0x16d178,3,49),(6732,4,4),(16501,4,5),(17511,4,6),(16862,4,7),(15585,4,8),(15106,4,9),(13364,4,10),(14060,4,11),(14154,4,12),(0x12b27f,4,52),(6878,5,5),(14755,5,6),(13980,5,7),(15660,5,8),(14906,5,9),(16516,5,10),(16180,5,11),(16152,5,12),(6325,6,6),(13274,6,7),(14556,6,8),(15380,6,9),(16136,6,10),(15912,6,11),(15862,6,12),(6703,7,7),(15639,7,8),(15572,7,9),(16678,7,10),(16000,7,11),(15998,7,12),(7304,8,8),(16283,8,9),(15799,8,10),(14167,8,11),(14157,8,12),(7559,9,9),(15772,9,10),(14938,9,11),(14908,9,12),(0x57bec,9,36),(22375,9,43),(7099,10,10),(14074,10,11),(14016,10,12),(3574,10,43),(0x1054ce,10,49),(0xa1e5d,10,53),(7952,11,11),(15900,11,12),(7936,12,12),(10360,13,49),(0x760b0,13,52),(0x52af7,14,34),(0x424c6,14,46),(64854,14,52),(0x25269,15,52),(29590,16,22),(0x741cc,16,46),(0x551fb,16,49),(0xbea88,19,52),(81198,22,25),(28818,22,35),(0x35382,22,36),(3640,22,39),(0x263c7,22,46),(24053,22,50),(12969,22,51),(0x36524,23,47),(0x366f6,24,34),(0x60368,24,51),(3681,25,39),(0x2d4a6,25,52),(10757,29,39),(0x2d287,29,40),(48742,29,44),(54451,29,46),(35437,29,48),(0xf5a84,29,49),(0x9cade,31,34),(0x72d46,31,46),(0x64ca8,32,52),(0x43282,32,53),(15834,34,39),(58258,34,43),(0x167f3a,34,51),(0x354bf0,35,49),(0x1858b6,35,53),(0x2a71d7,36,46),(0x6bbdc,36,47),(0x41a91f,36,49),(2952,39,43),(28490,39,46),(7805,39,49),(0x24ff3,40,40),(0x81a77,40,53),(3788,42,46),(10411,43,46),(98154,43,47),(14822,43,48),(54324,43,49),(8951,43,52),(0xcd160,44,49),(0x9a2e8,44,53),(0xbc6d5,45,45),(0x122198,45,52),(0xc409a,46,50),(0x1272f6,46,52),(0x789c7,46,53),(0x13729c,47,47),(0x2776cb,47,49),(0x12b3b2,47,50),(87106,48,51),(61160,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(141,![27,15,-14,-2,-40,29,24,27,10,-11,-39,-7,-7]),(425,![4,-12,23,0,-16,-7,7,-17,25,40,-1,-29,-29]),(19710,![3,-4,3,1,2,2,-2,-1,-2,-1,-3,0,0]),(8755,![2,0,0,4,0,-2,-1,1,2,-2,2,-1,-1]),(23266,![1,-1,0,0,1,-1,-1,-1,3,3,2,-4,-4]),(589,![13,-7,4,0,9,-11,-5,-6,29,29,23,-40,-40]),(32403,![1,-1,-1,0,-3,1,4,3,-1,0,-1,-1,-1]),(495,![11,-9,-6,-2,-27,12,40,35,-13,4,-10,-14,-14]),(239,![6,-40,18,-3,24,4,11,-15,-10,-16,-14,-5,-5]),(264,![9,-14,-19,0,-5,-33,31,-4,40,-21,16,15,15])]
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
theorem conclusion : AffineWireTree.Solves t949 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N949

namespace W113Vega13.C04.N951
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t951.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2f4f5d99496e352d73c0,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020f350f340a31052e0a28041f021d021c0618100d2315]⟩,⟨2,0x2d2161080a41df93b9c0,0x1000110120100,[.raw 2 0x1fd77df 12 0x1320130012d060134020a04]⟩,⟨2,0x1e3ff791c9eb1368731a,0x1010120101100,[.raw 2 0x1ddf75f 10 0x1330201340132013106]⟩,⟨2,0xd3a17bc6e425a8cbf6,0x1010110201100,[.raw 2 0x1dd7f5f 30 0x1330204bf3403903101af2f102b06290390235a1c5a195a130a0d06a015]⟩,⟨2,0x2b8336afd5258153f992,0x1001100111200,[.raw 2 0x1f5f57f 12 0x12c02090401320130012e06]⟩,⟨2,0xc2d5e9c4baae3f13570,0x110011000211,[.raw 2 0x35f5ff5 12 0x1320130012e06012c020904]⟩,⟨2,0x485a0380d68863603a4,0x110110201100,[.raw 2 0x35d7f5f 21 0x1300205340a2f052e052c021d0419021402100f11]⟩,⟨2,0xe16c27c32b510c26504,0x110120101100,[.raw 2 0x35df75f 6 0x13002013202]⟩,⟨2,0x10fe03707e28a09e458e,0x100100121100,[.raw 2 0x37df75f 12 0x1340130012d060132020a04]⟩,⟨2,0x66955bd8ce8307750e3e,0x2110110001110,[.raw 2 0x35d7f57 6 0x13602012f02]⟩,⟨2,0x785b56a97f9fa9c4f8,0x1110110001120,[.raw 2 0x15d7f5f 23 0x1360228351434142f012b1428081d021c0a1908124113]⟩,⟨2,0x2b1a623fca7025a03a92,0x111011000211,[.raw 2 0x3575ff5 27 0xf350f340531052f052e041f041c041b06180a0e020d2317012c02]⟩,⟨2,0x291d668b217c130eedfc,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x34d9074f803b36a51f4e,0x101021010011,[.raw 2 0x377ddf5 10 0x1340132013106013302]⟩,⟨2,0xd0949b9d999aa9f8d32,0x1010010200110,[.raw 2 0x1df7fd7 38 0x1360135012f0601d73401d231082b0420021f021e581c041b061a021854170413581203bd1b]⟩,⟨2,0x5749e6645a6d41cacca,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1360135012f020b08012802]⟩,⟨2,0x82a598604f38286db98,0x101101210001,[.raw 2 0x375ddfd 31 0xa340f31052f052d0528021d021b0219041214130136013501340133012f0a]⟩,⟨2,0x40a9c124576456bc0b74,0x101101211001,[.raw 2 0x375dd7d 38 0x1d73401d231082b0420021f021e581c041b061a021854170413581203bd1b01360135012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t951.length) := [(0x5165e1ec479935bb1ca,3,38),(0x5c83a19c1e9633b83854,9,24),(0x1c18799b0c2e3cdb3598,9,43),(0x18094b7dbb808acbb564,13,34),(0xe73942130d4c928336d4,13,52),(0x65e1db5a508951b836fe,13,53),(0x55f7c40837b82f0c1776,14,46),(0x8a79ea4fd2d0cf549b7c,14,47),(0x4629e2fde502e902d722,14,53),(0x8cbaa41a73dd1741c710,15,34),(0x337829ed76109eb508f0,15,44),(0x138043bf8cae38c9bf5ee,15,54),(0x800f2f2dfd5d39fc1fea,17,52),(0xb138d4794b953a7b1e4,18,44),(0x22a32290c6d6c36ebf1f6,18,46),(0x1c380b10053ef3a9e146,18,47),(0xc4914c4e0b7984e56308,18,48),(0x18f714f3fd243e3dcfe94,18,52),(0x2e4a4322fd1462a83b42,19,46),(0x2603fb2680e369f203a,21,52),(0x168b0926fc52f9843e50,22,24),(0xac92033209c179b7df46,22,53),(0x520b1c02ccc3d30c9ca4,23,47),(0x295a2df7e6d8aa74dee4,23,48),(0x3de27d0fd5982306a6ba,23,49),(0xe6315e4c5a822dc252,24,39),(0x5c61daf44edda70dda3e,24,40),(0x1061d117a3990bef9f028,24,47),(0xdd0f9a082ccc54c4a072,24,51),(0xa07c2743e1b6ef877f52,25,47),(0x1fc4e09d1a144e63967c,26,52),(0x15b31a3f15b0e844bae7c,28,36),(0x542a8e990a71f59de870,29,29),(0x9da942b632dafd9e2c8,29,31),(0x71b38506d26530fa802,29,38),(0x298384f97314b4790e2,29,39),(0xb5936339172650f72c86,29,48),(0xba734a6a4cc08291fd1c,29,51),(0x4bb8364d630da6a4a7d8,29,53),(0x16e2c02db2c375825fd5c,31,46),(0xab5ecf08e6e1dbdd118a,31,49),(0x39ef56af850cb766d44c,32,49),(0xee0e94149ff515988d48,33,52),(0xb813369bc623b50865a,34,38),(0x6efbd2a33c5e75ad442c,34,45),(0x555d9c1d411fdb086aa8,34,54),(0x1e276f1f0daf802376a,36,38),(0x2d82ebbcb225170fb62,36,39),(0x76515224636ecf146b,38,51),(0x3ae76da27cd839ee35,39,39),(0x2cd547cd50a892c8733,39,40),(0x691481ce7de7ec75f4,39,43),(0x1265721c93783644146e,39,45),(0x135c71201f19f36c587ca,40,49),(0xd84005051e9d7bd8aa4,41,46),(0x1661309a71d0821b7e2d,41,52),(0x915d6ff6bfdc7fa0b2e,41,53),(0x3b3e310128dac482f64,42,46),(0x20cf219a9404128a88,43,43),(0x9f656ae629b3276a4fa,43,49),(0xe38f058061354f29cdc,43,53),(0x6cab9652c8ae256efa17,44,45),(0x1e842a5c683280dc1f227,44,49),(0x965197c68f2a8297c48a,44,54),(0x28d19374511c0855b0154,45,45),(0x105b5848801f7ba4b3fbc,45,46),(0x134c0eb7f7cb828bf2d72,45,49),(0x3efd29074b396fc7ec153,45,52),(0x261741a7feef2b9ba524,46,46),(0xcaaec23221bce8fea652,46,54),(0x1be2629f98ae5d9d47292,47,50),(0x1227aeb6bf987ca4f2ac2,47,52),(0x33a8e69f67f0394625a0,50,53),(0x63e3442efa8065d60679,54,54)]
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
theorem conclusion : AffineWireTree.Solves t951 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N951

namespace W113Vega13.C04.N953
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t953.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x39475660f7cdece91d1ae,0x1010110201100,[.raw 2 0x1dd7f5f 30 0x1330202ac3605d53402ac310c2b052a112904d8233220321a7813088115]⟩,⟨2,0x14a2a2f536111044cabb2,0x1000110120100,[.raw 2 0x1fd77df 12 0x1320130012d060134020a04]⟩,⟨2,0x499ff34f7d148dc65958,0x1010120101100,[.raw 2 0x1ddf75f 10 0x1330201340132013106]⟩,⟨2,0x1e7b508845ae202d9cf96,0x1000100121100,[.raw 2 0x1fdf75f 33 0x12c025a3601b43501b4345a3101290226521f2e1d241c141a3e1801b40d03db19]⟩,⟨2,0x6ad61c8acb3b825fda0e,0x1010112100100,[.raw 2 0x1dd77df 41 0x4f13601963509e23306873205bc2e04a62d04291327162602f72504d82401a01f1e1d0af81b013402]⟩,⟨2,0xdf46cd969276842063a,0x100100111200,[.raw 2 0x37df57f 34 0x1340130012d067d367d3403a93301af32192e062b192801263c1d0a16780e02c517]⟩,⟨2,0xd65b3846e9f13d70c3f2,0x1101001011021,[.raw 2 0x177dd7d 35 0x134020c0403903501af31192d072b0229192802de24141f461d0a183c17501404d819]⟩,⟨2,0xd8a7c0143cd37d46ddf8,0x101101210001,[.raw 2 0x375ddfd 36 0x4136283441310f2d01290421061f061d0a1b0a180a131a12018219013501340133020c08]⟩,⟨2,0x30b0288438f0d38032590,0x101101211001,[.raw 2 0x375dd7d 32 0xa3641343c31022b061f021e1c1c021a0618141704131c120191190135020c04]⟩,⟨2,0x1c584daa5d2d72f6eec54,0x110110201100,[.raw 2 0x35d7f5f 21 0x1300205340a2f052e052c021d0419021402100f11]⟩,⟨2,0x1b5d6867789490be8ac6a,0x100100121100,[.raw 2 0x37df75f 12 0x1340130012d060132020a04]⟩,⟨2,0x23e016f92088c00d28d9a,0x101021010011,[.raw 2 0x377ddf5 10 0x1340132013106013302]⟩,⟨2,0x13a5123d3faee7e82aec4,0x210110100100,[.raw 2 0x3dd77df 8 0x131020134020c04]⟩,⟨2,0xc82bfba6b937564d8a4,0x110110200100,[.raw 2 0x35d7fdf 23 0x1310214340f330a2f052e052c021d0419021402100f13]⟩,⟨2,0x55d3a023b2fa62329054,0x111001021011,[.raw 2 0x357df75 12 0x134020a0401320130012d06]⟩,⟨2,0x64f6146ec5b8f1ab05d44,0x1001100111200,[.raw 2 0x1f5f57f 12 0x12c02090401320130012e06]⟩,⟨2,0x1a0025fae866038c9b596,0x111011020011,[.raw 2 0x3575ff5 33 0x5a3601b43501b4345a3101290226521f2e1d241c141a3e1801b40d03db19012c02]⟩,⟨2,0x4c1221d1840ec43ca05c0,0x111011000211,[.raw 2 0x3575ff5 32 0x643619354b346430192e032b0326141f3c1b0a1a1416320e280d02c51b012c02]⟩,⟨2,0x2e3d4c0b8a97e91394480,0x1110110200110,[.raw 2 0x15d7fd7 25 0x531052d022b022a02291810120f020d6e1101360134013306]⟩,⟨2,0x6a30f0a767ac33fe1f1c,0x1101211001,[.raw 2 0x3f5dd7d 10 0x128020135020c020b06]⟩,⟨2,0xfb4dd83ad3c430368a9c,0x1001001211011,[.raw 2 0x1f7dd75 23 0x14340f330a2f052e052c021d0419021402100f13013102]⟩,⟨2,0x40525b6dce6349c5a499c,0x1110110001112,[.raw 2 0x15d7f57 6 0x13702013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t953.length) := [(0x5a89abbf3af5faf7b5a,11,43),(0x13b89ad2cbcc7661c67cc2,11,44),(0x34ad71c2f4ffa904f5a6,12,39),(0x2dc7062338c597e1c7944,12,43),(0x12b46169d92fba060bd64,13,24),(0x366173c9e82de16d67a4,14,39),(0x14a523f147931d88e15b0,14,50),(0x30690bb63eee41bda4560,15,44),(0x3bac4004fd79d39802020,15,52),(0xcb2cbcaa7ea49d973fb76,16,55),(0x5e22f49b5a92cd89838b0,17,52),(0x8ee87eb17dc776c00af4,18,18),(0x1e0e36b20e0b49b92b3b4,18,31),(0x1377039cd58e511fb14a,18,38),(0xdf89c45e1eb677e15791c,18,45),(0xe2490370caf9bd4ae6e1c,18,46),(0xe00be6ce7d1c96914774e,18,49),(0x1c031fb497c8847a1aa14c,18,52),(0x8e852a38f1bfa14f013ce,19,52),(0x373541063fb7caec35b8a,20,51),(0xe86aa6e252ded821895a,20,53),(0x58c8dfb935effb5ea1f4c,22,24),(0x1cef436210648b4ec7194c,22,50),(0x6e472724a73410beb09a4,24,29),(0x106df03477e89e94652c4c,24,44),(0xbb81bbd01fa6e597d06ee,24,51),(0x3eff5dd44d51eb7a80dac,27,36),(0xd1b13a7b447c88480aa8a,27,54),(0x74cac5828bdb9a0275798,28,36),(0x857d1158f7ed36533ae9a,28,49),(0x68f2a84f668afaa3b2ba0,29,29),(0x5ec595e17bd513c69e798,29,31),(0x1fca542735b7b4f540108,29,32),(0x56f6cba226a12dc28dd6,29,39),(0x5b8d0d49d769855aa86,29,43),(0xb96fb9caaeaad6a222292,29,48),(0x748bffd59ff5642c7a82c,29,51),(0x7899aa6e4672aad22bf0a,29,53),(0x7bb95b2bf479713d73f4,31,31),(0x6aee064c0c9400b748040,31,46),(0x135641bcb6164c899dcf6,31,49),(0x7199d93375a22307cf328,32,36),(0xa5a2045b7c513c7ac94c4,33,52),(0x1fcdb2318b861d274e844c,34,53),(0xe0df2e6a37bb88ce7ece,36,38),(0x82d1db7dfaf3f86311e6,36,39),(0x1d66c9c6adbbe8ba2618,36,42),(0x1f2e9848ef0df97f4b89e0,36,46),(0xbfc764b50f5b01ae7682,37,54),(0x2d4061550e0655c67ff,39,42),(0x23f9b7766c5ac6527410,39,43),(0x118b0b6095e29b05eaee,39,45),(0x91731a35b794c3557cab,39,46),(0xd9885bc130c967404ce7,39,47),(0x4b1ca149c90e60d806fa,39,51),(0x3fafb87091afc6f1944a5,40,49),(0x30687f1ec996a785f4bfa,42,54),(0x7336aea5d8c6ac0031b,43,43),(0x34b42a8be7f5ef0991a7b,43,49),(0x899b5803856200e9a7c9,43,55),(0x7c6507174aa52af4bfee1,44,55),(0x25f308d3d70f23eb9c4376,45,45),(0x349107e948714861dd3e8d,45,52),(0x31a41b2af44b55638771c,46,49),(0x4b20dee773a981cfd8310a,46,55),(0x64c4156d6e5fce47bdf7ab,48,51),(0x1299129ff25e9d8e59d186,48,55),(0x9f9dd4d4cc0d873f49372,50,50),(0x13ff0160e96badd55e2ade,50,54)]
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
theorem conclusion : AffineWireTree.Solves t953 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N953

namespace W113Vega13.C04.N954
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t954
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t954.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x762e3c899205e61a2,0x1001100111200,[.raw 2 0x1f5f57f 12 0x12c02090401320130012e06]⟩,⟨2,0x7bd514cac102d9aa0,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12c02643619354b346430192e032b0326141f3c1b0a1a1416320e280d02c51b]⟩,⟨2,0x587e8bd7b43f06e68,0x121001010011,[.raw 2 0x377ddf5 19 0x5370534052e041d0216020f020d0f0f013302]⟩,⟨2,0x72d22ce7a59707eb8,0x1001102110000,[.raw 2 0x1f5f5ff 29 0xf371424021d021802140212020e140c0f110134013301320130012e0a]⟩,⟨2,0x140ed7c5bda90499ae,0x1020110101100,[.raw 2 0x1fd775f 19 0x1330205370534052e041d0216020f020d0f0f]⟩,⟨2,0x32f0f81dd2a53ebc8,0x1000110121100,[.raw 2 0x1fd775f 23 0x1320130012c0605370534052e041d0216020f020d0f0f]⟩,⟨2,0x23850461dad33b35a,0x1102110000,[.raw 2 0x3f5f5ff 29 0xa370a24011d011b0118011401120a0f0134013301320130012e020c0c]⟩,⟨2,0x768c8fc86b9428d7e,0x1102111000,[.raw 2 0x3f5f57f 29 0xf370a340a330a24021f021d0218021402120f1301320130012e020c08]⟩,⟨2,0x17af1963e99e563b2,0x1000100110200,[.raw 2 0x1fdf5ff 29 0x12d02053605351e340530052e01260a1f041b02180a16040e020d2d19]⟩,⟨2,0x8a11d8f35ca311bee,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x59bcef6d8bda9fe5a,0x101101210001,[.raw 2 0x375ddfd 36 0x4136283441310f2d01290421061f061d0a1b0a180a131a12018219013501340133020c08]⟩,⟨2,0x345328317e35362d8,0x101101211001,[.raw 2 0x375dd7d 32 0xa3641343c31022b061f021e1c1c021a0618141704131c120191190135020c04]⟩,⟨2,0x9c0e30856801131e,0x110012001111,[.raw 2 0x35f7f55 29 0x134013301320130012e0a0f371424021d021802140212020e140c0f11]⟩,⟨2,0x44a8dcccb393a0ba8,0x1101211001,[.raw 2 0x3f5dd7d 10 0x128020135020c020b06]⟩,⟨2,0x6fd5480ac5667dca8,0x1110001000211,[.raw 2 0x15fdff5 19 0x12e020c0405370530021f021d021a04180a0d]⟩,⟨2,0xf81eb8a4d24c92e3a,0x111001020011,[.raw 2 0x357dff5 23 0x5370534052e041d0216020f020d0f0f01320130012c06]⟩,⟨2,0x1f5a3500b8cc905e,0x1010010200110,[.raw 2 0x1df7fd7 32 0x135020c040a3641343c31022b061f021e1c1c021a0618141704131c12019119]⟩,⟨2,0x743a5e57487aaf920,0x1110010200110,[.raw 2 0x15f7fd7 10 0x135020c020b06012802]⟩,⟨2,0x4f3e52abdcdedf7ae,0x110112000111,[.raw 2 0x35d7fd5 30 0x531322e372d0229401f281b1419120f020d01d213013701340133020c08]⟩,⟨2,0x14211c57cd466abc8,0x110112001111,[.raw 2 0x35d7f55 27 0x12a0329012703261e2101921f1e1a0a160a1202d4130137020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t954.length) := [(0x9990fce77333c110,3,41),(0x40c2782ddfbfbffd2c,11,15),(0x4ac1fbff27e2bc194,13,14),(0x9aec9ca2b851d3308,13,22),(0xd696ce14bef6c332e,13,52),(0x72975b9c5dc0cb80,14,43),(0xef3105a89b6f9a28e,14,46),(0xa4f1d1bb170ba2738,14,50),(0x11988c7923ff2a1980,15,24),(0x8b7259dff9e83df12,15,48),(0x30dbe2fc49a947606,15,52),(0xac41f85b6ca2e4420,16,16),(0x44bdf372d27b28648,16,22),(0x182a839e815bf73c0,16,43),(0x1c837da61d87ab29e0,16,44),(0x115d302f0d415b18a2,16,48),(0x8ee3010cfca423354,18,18),(0xb9431fb35bfc0eec0,18,25),(0xae677edc491ce7294,18,31),(0x1bd986d48fecc3b9b,18,43),(0x1f53ff6c81fa1ead4c,18,44),(0x27eb2ab45c8feb37e0,18,54),(0x10bde908fbd77204aa,18,55),(0xa9b7baa86fbd219e8,20,22),(0xdd9c37027b125e7cc,20,34),(0x8c8b04e73dccb0cb,20,43),(0xc79489fc2d18170fc,20,52),(0x5a7bcc32a3ba8adc6,20,53),(0x3ced2df55208d08908,20,55),(0x1314394628fd64a60,22,22),(0x2bf419cc19dbce504,22,31),(0x2fb28f2f66797b9f0,22,37),(0x6e9f8375cff4bd760,22,50),(0x1b98de3706f4b988b2,23,49),(0xa7accdcb6ccc2a3d8,24,26),(0x1651cf6093cb49bf5,24,43),(0xb05911db58f0aefa2,24,44),(0x244d79e5ff905dab4,24,52),(0x405efa33e2f5346ac,24,53),(0x24fa974ad808292a66,24,55),(0xa558777accc72c892,26,52),(0x6bd8fd8f0cba946b,27,43),(0x1f36c890650bcfb538,27,46),(0x9c8756ed6af1bc68c,27,53),(0x14acb84d626f26221a,27,55),(0x23996d9a59a86cda60,28,36),(0x16545bff12703540ba,28,48),(0xdccb1c4626f9b59c,28,51),(0xaa65063b054104438,29,29),(0x4f2763c9efe70df90,29,31),(0xf2fe36c94184150ec,29,32),(0x110f56b596525fb08,29,33),(0x35e41f1259ba13b5,29,43),(0x2eeeb4ee527420206a,29,52),(0x29105f95b551aefbb6,29,53),(0xd84cf63ac7e9ae1e8,31,31),(0x17a85ef1e9e735ac,31,34),(0x3309bdf6e2a3fdbafc,32,36),(0x3d3b5d293e3f27854,32,49),(0x2ffd4f0854002c550,33,48),(0x11e16455a280db208e,33,52),(0x29f2ebf3d9f00ec38,36,38),(0xb6a426f295ed819a,36,39),(0x1aaad5edf77be9d4e,36,42),(0x1cf3474aa5402896f,38,52),(0x827904f231418a6,41,52),(0xccf750ed83c2df04,42,49),(0x27df986eae6bdd365,43,49)]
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
theorem conclusion : AffineWireTree.Solves t954 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N954

namespace W113Vega13.C04.N960
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t960.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x30fd7,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201320130012e020908]⟩,⟨2,0x1da9b,0x1000100120100,[.raw 2 0x1fdf7df 8 0x12d020136020904]⟩,⟨2,51847,0x201101111000,[.raw 2 0x3f5d57f 8 0x135020904013902]⟩,⟨2,91914,0x101101211000,[.raw 2 0x375dd7f 29 0x1350209040539053819371436373405311e2e012b041d0e1914165017]⟩,⟨2,24122,0x1210010000111,[.raw 2 0x1df7fd5 8 0x139020135020904]⟩,⟨2,0x2ab32,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13902012802]⟩,⟨2,50191,0x1001010121100,[.raw 2 0x1f7775f 37 0x138020902030619376436193519341933192f4b2e322c022b022901c8245a1d0a0d02ac1b]⟩,⟨2,54111,0x1010110201100,[.raw 2 0x1dd7f5f 14 0x1330201350132012e022202090a]⟩,⟨2,0x1a04d,0x110101020011,[.raw 2 0x35ddff5 37 0x19376436193519341933192f4b2e322c022b022901c8245a1d0a0d02ac1b01380209020306]⟩,⟨2,27695,0x110110201110,[.raw 2 0x35d7f57 29 0x193619354b30022b0129012732220a1f0a1d0a1a0a140a107d19012f02]⟩,⟨2,47667,0x101001210011,[.raw 2 0x377ddf5 14 0x1350132012e022202090a013302]⟩,⟨2,48819,0x110120101100,[.raw 2 0x35df75f 6 0x13002013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t960.length) := [(9826,0,0),(19650,0,1),(21349,0,2),(20547,0,3),(21047,0,4),(20124,0,5),(20618,0,6),(20835,0,7),(21634,0,8),(20826,0,9),(21464,0,10),(19990,0,11),(20643,0,12),(9735,1,1),(21733,1,2),(20597,1,3),(20949,1,4),(20103,1,5),(20257,1,6),(20267,1,7),(21442,1,8),(21022,1,9),(21176,1,10),(20602,1,11),(20913,1,12),(0x2fd2f,1,53),(9871,2,2),(21026,2,3),(20582,2,4),(21219,2,5),(21085,2,6),(20992,2,7),(20040,2,8),(20382,2,9),(20263,2,10),(20739,2,11),(20570,2,12),(10254,3,3),(20561,3,4),(20755,3,5),(20333,3,6),(20552,3,7),(20963,3,8),(20811,3,9),(20833,3,10),(20585,3,11),(20504,3,12),(0x1bdef8,3,16),(0x640e9,3,24),(0xf99db,3,29),(0x1c45f0,3,34),(0x8e2aa4,3,36),(0x32899,3,51),(0x30be1,3,53),(0x1a616c,3,55),(0xf8c45,3,56),(10180,4,4),(21325,4,5),(19989,4,6),(20438,4,7),(20917,4,8),(20959,4,9),(20675,4,10),(20933,4,11),(20288,4,12),(9636,5,5),(21834,5,6),(20941,5,7),(20198,5,8),(20282,5,9),(20617,5,10),(20490,5,11),(21495,5,12),(9463,6,6),(20051,6,7),(21861,6,8),(21491,6,9),(21253,6,10),(21056,6,11),(19989,6,12),(10119,7,7),(20850,7,8),(21120,7,9),(20619,7,10),(21347,7,11),(20792,7,12),(0x1b023,7,52),(9537,8,8),(20236,8,9),(19636,8,10),(21350,8,11),(21476,8,12),(10119,9,9),(20528,9,10),(20410,9,11),(20874,9,12),(0x18942,9,39),(0x1196a1,9,52),(0xeaf98,9,53),(9978,10,10),(21394,10,11),(21153,10,12),(0x21926,10,40),(9677,11,11),(20273,11,12),(0x10fe5d,11,53),(9985,12,12),(3110,16,43),(7193,17,43),(40935,17,53),(58341,18,46),(0x52a9a,18,53),(905,19,43),(0x237c7,20,34),(96154,20,54),(41986,22,29),(0x404b7,22,50),(0x58ef6,24,47),(0x407bb,24,53),(84747,24,56),(1849,27,47),(0x226ed,29,29),(0xfd081,29,34),(0x175b1d,29,36),(0x4601b,29,46),(0x2bcc1,29,51),(0xc9f20,29,53),(0x1878c,31,46),(56779,31,47),(0x188c4,31,53),(0x19d60d,34,40),(18775,34,43),(0x6eb6c,35,50),(0x15efb1,35,55),(0x266368,36,56),(13697,37,43),(44863,39,40),(1894,39,43),(72316,39,46),(29302,39,49),(26428,39,50),(23600,39,53),(2343,39,54),(37677,39,56),(0x1b68e,40,52),(92329,40,55),(0x210b5,40,57),(435,42,43),(22461,43,45),(11043,43,46),(16611,43,49),(5413,43,55),(16262,43,56),(55857,43,57),(0xf9e1c,44,56),(0x1fce0,46,46),(69442,46,50),(0xee0ef,46,55),(37270,47,49),(0x102c5e,47,50),(0x8535b,48,51),(0x46edf,48,52),(0x49c4e,48,55),(0xddc5a,49,52),(0x3fbbe,50,53),(0x2f829,53,53),(0xe5103,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(770,![2,-24,23,-2,-1,-14,-11,-26,-13,14,-15,40,24]),(274,![29,23,-19,-1,-21,40,-28,-11,-2,11,-9,22,-15]),(239,![23,24,-20,9,8,-12,34,8,-40,-16,-25,10,16])]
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
theorem conclusion : AffineWireTree.Solves t960 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N960

namespace W113Vega13.C04.N961
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t961
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t961.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x115f72a6603f167229c6e,0x1000100120100,[.raw 2 0x1fdf7df 8 0x12d020136020904]⟩,⟨2,0x1911f51b94f3c1b35dec4,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201320130012e020908]⟩,⟨2,0x520cc955cf7fdde8ab02,0x1001102111000,[.raw 2 0x1f5f57f 12 0x139020c0401320130012e06]⟩,⟨2,0x76fbc0ca025852821f04,0x1102111000,[.raw 2 0x3f5f57f 27 0x139021938193719330532322e142c0127121f0819120e120d5f17]⟩,⟨2,0x7c00485f3b7ceaacbd4c,0x1101211000,[.raw 2 0x3f5dd7f 42 0x1390204f13806d23701c836058a3109fb2e212a0c2901c82301fa1a0a1902d41602d41002ac0d12951b]⟩,⟨2,0x2eb708e8a252dd9f0fc,0x1001010121100,[.raw 2 0x1f7775f 37 0x138020902030619376436193519341933192f4b2e322c022b022901c8245a1d0a0d02ac1b]⟩,⟨2,0xc54ae0e269e9df80dee4,0x110101020011,[.raw 2 0x35ddff5 37 0x19376436193519341933192f4b2e322c022b022901c8245a1d0a0d02ac1b01380209020306]⟩,⟨2,0xba058ce0f24005bebb34,0x1110012000111,[.raw 2 0x15f7fd5 27 0x1938193719330532322e142c0127121f0819120e120d5f17013902]⟩,⟨2,0xadfc13ead536574a9726,0x110110201100,[.raw 2 0x35d7f5f 23 0x13002193719364b2f192c022b0227141d14190a166413]⟩,⟨2,0x29142698f7e8fb34f9ee,0x110120101100,[.raw 2 0x35df75f 6 0x13002013202]⟩,⟨2,0x726d4111ee5098c2d08a,0x1110010200111,[.raw 2 0x15f7fd5 42 0x4f13806d23701c836058a3109fb2e212a0c2901c82301fa1a0a1902d41602d41002ac0d12951b013902]⟩,⟨2,0x9403e76311371d76717a,0x101001210011,[.raw 2 0x377ddf5 14 0x1390132012e0222020b0a013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t961.length) := [(0x106744cb96b9da8bb6ce,0,39),(0x3a5e60ce2f5d68a689e0,3,15),(0xb98b6184e0773563661cc,3,16),(0x1133725f9167227680618,9,39),(0x21d45b0a5886691197f18,11,55),(0x146d7ff46c0d7a084fe6,13,46),(0x27fdca3402fdb438e95a,13,50),(0x3550525a0874761fa307c,13,55),(0x19fb96373a2e4e67fda56,14,46),(0x8d0b9b57d05b5654260e,14,47),(0x1b026f1941b950ce518dc,14,56),(0x3363c3af9a71172af8b4,16,29),(0x3f3d53cba9eb8b057730,20,22),(0x3e7a0eea180c8e653b0,20,34),(0x1e7c5842530f5120786a,20,48),(0x1a2c56d08d9c675c11660,20,49),(0x1793bc208c3c27b6e99f2,20,54),(0xf52a5d31db14762e9ed2,20,57),(0x4d6ffab04510748f62cc,22,29),(0x29695eee7974a3149fb70,22,34),(0x7611616de1592eac5fd4,22,49),(0x2c02880e1ab9ff7ad8d20,22,50),(0x3e5c030e78a57f9afa8,24,39),(0x30408e87410b4af5fb028,24,45),(0x26bec123203515826ca0a,24,46),(0x2593d5d76d26409e116ba,25,50),(0x19ab9d28b046fb8c55e4c,27,34),(0x5f476271784ba3d5796,27,39),(0x21891a2f68d44a39e6a28,27,46),(0xb4e4e224727b4f84c50,27,57),(0x55d28900bff7fb0f3010a,28,55),(0x802153f08b8ff4f8140c,29,29),(0xaffa31119db4107ada10,29,30),(0x3e610615a25b8da81614,29,32),(0x11c1f24b6e3439b98240,29,43),(0x2ca85ef5608543c8e8f06,29,46),(0x1acb251e28d793e4da506,29,49),(0x6f2e002147b827ab18e2,29,51),(0x1a7ef66bab50f15c15302,29,52),(0xa40eb2a695370f61b7f4,29,53),(0x2327967bfd03024dc0dda,29,54),(0xea38172b7b5224083ef8,31,34),(0x88eb9941ad8a7fcce6ea,31,52),(0xc12c4f7c4d5767b87f8e,31,53),(0x878d61b93c02eb43ea36,31,56),(0x8f9513cdd829ad7b4da4,31,57),(0x33bb2c70fe0d05146724,34,42),(0xa3b9946908bc640680e46,35,55),(0x12af861b0c38f5fed8bc,36,43),(0x864bd529bbaffba27fbea,36,54),(0x3b81f5194ac18b8b34a,38,45),(0x13eded4cd5a96c7af801,38,55),(0xca0465a8eea559936b4,39,40),(0x3d0796a3320b6583fd3,39,43),(0x9c86428b80f319f9e484,39,46),(0x103dcc3e41cf65e80dbd,39,50),(0x547a35c8d9344171c7a5,39,56),(0x1501129107a65c758c4,41,43),(0x2dca3942c0496eb28a81,41,57),(0x107c326647670f35d5f,42,43),(0x1983ae74fef2059a98f,43,43),(0x4be39bc1e896c3f7468d,43,46),(0x1f1effd717f7f6eb8cfd,43,47),(0x164d8f22baeb4e155b9e,43,52),(0x96844f997409bbcc6ae,43,53),(0xed73f34479a991f33835,43,55),(0x1cfb19af6f1529636945,43,57),(0x114c91a70560759d74dab,44,44),(0x9c1051a5f27432137b0d9,44,56),(0x1aba1cb25cec51d30061f,46,50),(0x13f616b1d002d7a41b73f,47,50),(0x680d31c4590c76f56080f,48,52),(0x14750e4e53a6579355044,49,49),(0x1174aa12a5f88fc60249a,49,57),(0x5aad8624015dd75dd6fb,51,51),(0x103099ce750efc39f0e0d,51,54),(0xc413e5be55ec00cc8e09,51,56),(0x2a01b4ccb9a4e28ac0f58,53,55),(0x1a585d55b115182cfbbaa,55,55),(0xc21fa4b4750079706eb7d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t961 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N961

namespace W113Vega13.C04.N963
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t963
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t963.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x39d3b3be23e580da3f16b674,0x1000210101100,[.raw 2 0x1ff775f 24 0x139020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x6d9d488464698fb0e1f0ace,0x1000100120100,[.raw 2 0x1fdf7df 8 0x12d020136020904]⟩,⟨2,0xb99905ee4ec30c4993a252,0x1001210101100,[.raw 2 0x1f7775f 35 0x13902090419376436193519341933192f4b2e322c022b022901c8245a1d0a0d02ac1b]⟩,⟨2,0xa7c006a1b321a855cac5d52,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d0201390136012e040908]⟩,⟨2,0x96f771c9da2d5c6abd171e6,0x1000200110100,[.raw 2 0x1fff5df 10 0x12d0201380132013006]⟩,⟨2,0x277785b013e6a368a5b7392,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13902482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x24c69fe7c1d19200cb7e8ba,0x110120100100,[.raw 2 0x35df7df 8 0x131020132020304]⟩,⟨2,0x1685eb9a375acf0c8f0fea0,0x101101211000,[.raw 2 0x375dd7f 34 0x13502090432372d367d341e320a31502e052d022b3222021d16192816020d01af1b]⟩,⟨2,0x550ddac49e4925a7b70fa8c,0x100101211000,[.raw 2 0x37ddd7f 30 0x135021934019631192f7d2d012b062a3c1d3c1a01b41632153c0d04d817]⟩,⟨2,0x54b877b5d9231e022a4f4b2,0x110102100100,[.raw 2 0x35df7df 23 0x1938193519341931192f192e012b012632110132020304]⟩,⟨2,0x4bee43334cc1840aa887dfc,0x110110200100,[.raw 2 0x35d7fdf 34 0x1310201af3819360293357d3201af2f01af2c062b01270a1a0a196e163c0d02c519]⟩,⟨2,0xaa133db610d62ba6b2122b0,0x100102111000,[.raw 2 0x37df57f 12 0x1350201330132012e020908]⟩,⟨2,0x390670f92a9e10b3c483798,0x111201001011,[.raw 2 0x357df75 23 0x13802053905360f320f31192d021f02190418020f2313]⟩,⟨2,0x3c71b6ca5480e2bca40d956,0x111101211000,[.raw 2 0x355dd7f 16 0x135020a02090601390132012e022208]⟩,⟨2,0x3020c241f2b23d5eed3b32a,0x1000010200111,[.raw 2 0x1ff7fd5 16 0x1390132012e0222080135020a020906]⟩,⟨2,0x691e540e7b5f92c9155362,0x1010010200111,[.raw 2 0x1df7fd5 34 0x32372d367d341e320a31502e052d022b3222021d16192816020d01af1b0135020904]⟩,⟨2,0x905d7c1badb85c01abcaed2,0x110201010011,[.raw 2 0x35fddf5 35 0x19376436193519341933192f4b2e322c022b022901c8245a1d0a0d02ac1b0139020904]⟩,⟨2,0x7584a2c6fcedfba4e6c438a,0x111001010211,[.raw 2 0x357ddf5 21 0x322e012b01260a1d0a1c0a1a0a180a0d3211013902]⟩,⟨2,0x76087a0242d796976f88f4c,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013902]⟩,⟨2,0x6ef93ff42bd7b50b2d95690,0x1001021011011,[.raw 2 0x1f7dd75 8 0x132020304013102]⟩,⟨2,0x5c073035f60cf5bef286f6,0x1001010200111,[.raw 2 0x1f77fd5 16 0x1390132012e022202090a0135020a04]⟩,⟨2,0x2e11b725aab686d079e9b3a,0x1011012000111,[.raw 2 0x1d77fd5 12 0x1330132012e020908013502]⟩,⟨2,0x7edefe9ad942f721798dd1a,0x1011210000111,[.raw 2 0x1d77fd5 17 0xa39052e041d02180216020d050d013502]⟩,⟨2,0x11ca88e16d310d928a4f81c0,0x110001001211,[.raw 2 0x35fdf75 32 0x12e02030401af3101af2f02ac2d072b0c290526781b321a02ca18460d07b615]⟩,⟨2,0x1564cd73b669e312cd41282,0x100201111000,[.raw 2 0x37fd57f 17 0x135020a39052e041d02180216020d050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t963.length) := [(0x1af70d0c826054ec510cda,3,38),(0x36bf7951c6ffd3221a0bbc0,3,39),(0x1692d7f1fc2cc0b58b2b9b14,13,14),(0x99b4ba3d961b2a9958704e,13,38),(0xa869e5582c04ece799ff0c,15,15),(0x30dabba843b1156b631f7348,15,55),(0x1202249df99edc9af07dc45a,15,57),(0x33a1e1447c75c6389c38d14,17,35),(0x4f8b8b848275c26471f9602,17,47),(0x1ad89c967543794bca3dc02,18,43),(0x3aa9d72179e667726d75d8,20,43),(0x40650feb0dd7c9eb6d7068f6,20,49),(0xe44b573f7ab3dbc1aee991c,22,22),(0xccd3f94992638e906d00954,22,23),(0x180f869804675f7aa793d04,22,26),(0x42efeb874a8102add70fa34,22,31),(0x17a301bc45669f825d511a,22,41),(0x14ac1a3a7d22a822a0bf412,22,42),(0x2718eb788319056d12246e6c,23,35),(0x1cfa12a44a4b86c0c82856e,24,38),(0x14667df4bacbe45b740df5c,24,39),(0x32739abefac3752bb0ee08e,24,43),(0x5dd87b1d9b45bbac7bb5df4,25,25),(0x3822c1447af15976a9144ec,25,47),(0x379017dd4ef5f69a24cad6c,26,26),(0x130385275a1230311f073adc,26,44),(0x1023f68017b12734804c4718,26,55),(0x9aa5307239a5e89444cc6cc,27,29),(0x47bf367073b7f1fa463eb5f0,28,29),(0x3f4044e4090a1f8c89387b6a,28,53),(0x59797af789e38fca769b40,29,29),(0x5b1744617b7dc99eda46d706,29,40),(0x8176c6ea6d2393922401250,29,43),(0x15561be40ba95800284f0eb6,29,49),(0x1ada97ae59a32ada86a4e930,29,56),(0xcc0d97ea8b19a3ced53bdc8,30,48),(0xe945b848b19e3b7b2223ab0,31,48),(0xa95535c0baea016f5037c8e,31,49),(0x30f6b39525c6fde71039ccc,31,54),(0x4564dc1247a62d77ec9561a,32,55),(0x6bb74fdba1fe5261e31be578,33,35),(0x761808a22fefe4dc37f47670,33,46),(0xd1518efce5524589135d2,34,43),(0x16049ea88293a146f565d2e,35,38),(0x2e4d6f87d18812638f4a03e,35,41),(0x7075ff6d44f8cd66f42fcd8,35,42),(0x5b285927403268eef74059,37,43),(0x25adff49619ec1c028dbd6,38,38),(0x1a54dd182b0f6aef6f511e0,38,46),(0x2134bb8747913dfb429ea56,38,47),(0x319e663e5709d95e8e79289,38,53),(0x1aafdf0100089e1b86d3e76,38,55),(0x62b88c10c94a595d6f6a6bb,38,57),(0xf92bbf80f33252d925c87d,39,40),(0x45ea1eb3708413edeffbe7,39,43),(0x3c9da6adb67a7f111f7a68e,39,46),(0xede7def6a81cbba9ad2bc9,39,54),(0x345b14a64ca43ee38337aab,40,41),(0x239190db1184ebe315eec9,41,43),(0x61659eb3b21d74688589896,41,46),(0x1e259395d4cfb1cbe21a0b5,41,47),(0x103d9aebbb7503223443559,41,57),(0x2677fb5ad3486a31a13180,42,43),(0x41a73eec88db09ea289b3bd,42,46),(0x2b6d16eea98ef87ebb546fb,43,45),(0x23b81625667e8ae29c1d1a9,43,47),(0x312a21b9178a70aa4326c29,49,49)]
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
theorem conclusion : AffineWireTree.Solves t963 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N963

namespace W113Vega13.C04.N964
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t964
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t964.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x9f8c3202a02cade52d7182,0x1000110121100,[.raw 2 0x1fd775f 31 0x193719361935193419331932192e052c012b021f02192018020f551b013902]⟩,⟨2,0x19f9ffb08fa3d8716aacc64,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201320130012e020908]⟩,⟨2,0x7862b125257bdd1e0352c0,0x1000100121100,[.raw 2 0x1fdf75f 15 0x12c0201390136013201310209020b]⟩,⟨2,0x936994585d2b243f62406e,0x101101211000,[.raw 2 0x375dd7f 34 0x13502090432372d367d341e320a31502e052d022b3222021d16192816020d01af1b]⟩,⟨2,0x360a445e9acfa70ea1216c,0x110110200100,[.raw 2 0x35d7fdf 37 0x131021939019638193602933501963201962f01af2c062b01270a1978160a12320d02c51b]⟩,⟨2,0x8a8177e1231e85b86d38a2,0x1020110101100,[.raw 2 0x1fd775f 6 0x13302013902]⟩,⟨2,0xa4ed7b26a8c13a3f3a038c,0x100102111000,[.raw 2 0x37df57f 12 0x1350201330132012e020908]⟩,⟨2,0x5142778eca987ef9d8ef26,0x111001020011,[.raw 2 0x357dff5 31 0x13902193719361935193419331932192e052c012b021f02192018020f551b]⟩,⟨2,0x964599624e1128d451bd6c,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,0x38bd2b3b91317aeb6133ae,0x111011001211,[.raw 2 0x3575f75 14 0x1320130012e020902030a012d02]⟩,⟨2,0x395e037680f28af8d5766,0x1011012000111,[.raw 2 0x1d77fd5 12 0x1330132012e020908013502]⟩,⟨2,0x80c0c5c213ea9034c1a638,0x110002000111,[.raw 2 0x35fffd5 12 0x12e02013501330132020908]⟩,⟨2,0x26065491b56e9aa4b299c0,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x7856b38f33ed6312d5e3ac,0x110001001211,[.raw 2 0x35fdf75 32 0x12e02030401af3101af2f02ac2d072b0c290526781b321a02ca18460d07b615]⟩,⟨2,0xfad92cee6f08c27485928,0x1010010200111,[.raw 2 0x1df7fd5 34 0x32372d367d341e320a31502e052d022b3222021d16192816020d01af1b0135020904]⟩,⟨2,0x16e67f78d84daddadcfbcf4,0x121001010011,[.raw 2 0x377ddf5 6 0x13902013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t964.length) := [(0x82cf45803fb3cc98872ce28,3,16),(0x8feca8dc0826b70ecbf318,3,38),(0x2aeca0253c34e11f182380,3,39),(0xf92159f451e5aacf73fe4,13,13),(0xede06c1d7ad30ebd2145e,13,38),(0x1ff32a5e42af9ee99d5f920,14,46),(0x1b6bff1dbcb0720fe2abdcc,15,55),(0x1188e6906c50d34e3be57ec,16,35),(0x46b8b5f2d675935ae6fdc,16,43),(0x15de84f972ca2882df39794,16,46),(0x1122eb68b41aadce66c38,17,43),(0xe484e2d6bcab2d0cd2abd0,19,53),(0x4fa6c3714294513ca9235ee,20,49),(0x18593c86bf627d4b961c24,22,22),(0x5ab353f26b0cc0f6ff3bb4,22,25),(0x12e690473b2839a81a4bf2,22,43),(0x1485f7f1baacb76970255e,22,49),(0x31461ed7abc06dc2c1bc180,22,50),(0x1f3a0c6d48991b07e5834e8,22,52),(0xdb8a587697f95d3c43fb42,22,55),(0x2e995908ff104763a733ece,22,56),(0x1a31eb26063bb84ba6be174,23,34),(0xe4b8c0424f0a4cf3bff56,23,47),(0x633f8765b7b8a9dda6f7e8,23,49),(0x2c55934461a6388064f2ac,24,24),(0x3771d7f1a7d64055d7fbd2,24,43),(0xd3f63566bfccfce051d120,24,44),(0x29f4e8c100dc634387b022e,24,47),(0x1ec11c27516d4b207118eca,24,53),(0x40c29e4f30232a57940280,25,25),(0x122ad4317aa88a6958a4306,25,56),(0x193a98226c856104b3b7278,27,53),(0x699481a97390be4b31b0aa,27,56),(0x154e1156106d69c814e630,28,43),(0x42810b795006848d6e962c,28,56),(0x14604c202d8b1069f4ca258,29,29),(0x2096e36bf3809412cb1184,29,43),(0x7d52e1e09ec49ddb7211bc,29,46),(0xa514a2c2751d3aaa3a0b74,29,53),(0xbca31b2903a86d8eb1340,29,56),(0xcb5012ea372ad604b0705c,29,57),(0x2a542fcabd7de003c8f8f6,30,56),(0x5bb08b51389a485193aabc,31,34),(0x357091838295f715041a584,31,46),(0xb00286a5c1286d03678458,31,49),(0x65e3ed5e25aaa37fed8e00,31,56),(0x12efd110e45f892f7508cb8,32,53),(0x2250fdf1d314d7340635b36,32,55),(0x3a0f77e50f9c4c6003bb60,34,43),(0x7d89ee6fdb8d534a691bc30,35,36),(0x632c459fb0568ab3913881a,35,52),(0x3697663b4093e1e520f258c,35,55),(0x9bf521b49ceae99976f13ae,36,48),(0xd4a8d94ff32dd2b80796a,38,44),(0x2a17588e2ca0b311add513,38,53),(0x74f8220b888b485d1a02,39,39),(0x36a3d0663458362f6cbca,39,43),(0x5c2c578063e456a43734f0,39,46),(0x3c4ca64a0c8d215d3d7601,39,50),(0x3b953bfbaf407008d9b034d,40,40),(0x12a4c8495bf3aadf7ce3e67,40,49),(0x545ea43e1c1ab422255a2f9,40,56),(0x2d9fa2908e9a8b288509d0,41,53),(0x1ffd1a6bd4b58a97cb59b3,42,46),(0x120d263af3bb45fd05797,43,43),(0x73f55cecfd4765d905537,43,49),(0x47d096ea6a1e008d790d6a,43,55),(0x73017dcc8205b42545085d8,45,46),(0x6db4a35130f6fe805a2cd9,46,55),(0x20697ce0139d4de47b0677b,47,50),(0x3f30915fb9fda7358b5a1b,48,52),(0x2610d1255c0f10ee0e8773a,49,51),(0x1961f4cd0a50bae0d99ee41,49,52),(0x241a782295ecad9a8fd9d18,49,56),(0x41ef5b4bb566eddae2bdd27,54,55),(0x266ef641cf389cd25a9124b,55,55)]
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
theorem conclusion : AffineWireTree.Solves t964 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N964

namespace W113Vega13.C04.N968
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t968
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t968.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x20d92,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c020137020b020006]⟩,⟨2,0x48453,0x1000100121100,[.raw 2 0x1fdf75f 17 0x12c0201390137013601320222020b020d]⟩,⟨2,50714,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d020137020b0203020008]⟩,⟨2,6094,0x111011020011,[.raw 2 0x3575ff5 17 0x1390137013601320222020b020d012c02]⟩,⟨2,0x1e906,0x101101211000,[.raw 2 0x375dd7f 14 0x13502090401330132012e022208]⟩,⟨2,58463,0x110110201110,[.raw 2 0x35d7f57 29 0x193619354b30022b0129012732220a1f0a1d0a1a0a140a107d19012f02]⟩,⟨2,13982,0x111011000211,[.raw 2 0x3575ff5 10 0x137020b020006012c02]⟩,⟨2,1433,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,14194,0x1011012000111,[.raw 2 0x1d77fd5 34 0x143a5039553701be330191327d2f052b1221181f0a1d0a172a16560e02fc1b013502]⟩,⟨2,0x1f8b2,0x110112000110,[.raw 2 0x35d7fd7 37 0x7d3a7d3701963519340196320293317d2d072b01270126781f0a1d3c0d03c21b012f020304]⟩,⟨2,9151,0x110112001110,[.raw 2 0x35d7f57 34 0x1af3a02c537193602c535082b0129022602981f461846103c0f3c0d06eb19012f02]⟩,⟨2,0x1a32b,0x1010010200111,[.raw 2 0x1df7fd5 14 0x1330132012e0222080135020904]⟩,⟨2,53705,0x101001210011,[.raw 2 0x377ddf5 14 0x1350132012e022202090a013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t968.length) := [(1721,0,0),(3620,0,1),(1642,0,2),(0x117a1e,0,3),(3412,0,4),(3937,0,5),(3756,0,6),(3446,0,7),(2929,0,8),(6064,0,9),(3852,0,10),(3073,0,11),(3344,0,12),(0x2d4631,0,34),(59026,0,43),(2174,1,1),(1848,1,2),(3532,1,3),(5088,1,4),(3364,1,5),(3081,1,6),(4880,1,7),(2403,1,8),(3064,1,9),(3302,1,10),(2621,1,11),(4528,1,12),(1905,2,2),(3371,2,3),(1636,2,4),(3692,2,5),(4235,2,6),(2194,2,7),(5031,2,8),(5036,2,9),(4050,2,10),(5351,2,11),(2016,2,12),(1683,3,3),(3350,3,4),(3377,3,5),(3443,3,6),(3369,3,7),(3364,3,8),(3507,3,9),(3414,3,10),(0x5ee52d,3,11),(3349,3,12),(31304,3,13),(0x25b26,3,15),(0x7e26e,3,16),(29641,3,29),(0x4981d5,3,36),(0xef151,3,45),(2376,4,4),(3523,4,5),(3458,4,6),(5010,4,7),(1727,4,8),(3884,4,9),(3288,4,10),(1957,4,11),(4008,4,12),(1654,5,5),(3218,5,6),(2892,5,7),(3357,5,8),(3127,5,9),(3286,5,10),(3420,5,11),(3764,5,12),(1642,6,6),(2537,6,7),(3438,6,8),(2710,6,9),(3043,6,10),(3739,6,11),(4001,6,12),(2597,7,7),(2653,7,8),(2170,7,9),(3558,7,10),(3049,7,11),(4452,7,12),(7717,7,43),(2423,8,8),(3355,8,9),(3763,8,10),(4268,8,11),(2049,8,12),(852,9,9),(2336,9,10),(2451,9,11),(4388,9,12),(1696,10,10),(3433,10,11),(3222,10,12),(1828,11,11),(2063,11,12),(46161,11,43),(0x1c62a8,11,53),(1628,12,12),(0xdb51e,13,34),(3208,14,43),(583,15,43),(68770,16,46),(0x2ed30,18,53),(0x78af7,22,34),(26652,24,43),(0x4565b,24,45),(0x1e8ae,24,46),(61304,24,47),(0x768b1,24,51),(0xb3e6c,24,52),(0xb7065,24,53),(0xde859,24,58),(3910,26,43),(0xac51a,29,34),(0x274215,34,36),(0x10f385,34,44),(0x22a3b0,34,46),(0x130c38,34,50),(0x40d20f,34,51),(0x622f8,34,54),(28118,35,43),(0xed972,35,58),(0x2aba8f,36,46),(0xc03f0,36,54),(0x255692,36,55),(0x1c6746,36,57),(5111,43,44),(38833,43,45),(45655,43,46),(85622,43,48),(18202,44,44),(0x252cb,45,47),(0xb5b66,45,53),(0xe89cc,46,50),(0x13c401,46,52),(0x6e40f,46,53),(0x23c93,46,56),(0x2afe00,46,58),(15304,47,47),(0x21b98,47,53),(99962,48,48),(0x3f6f0,49,49),(0x4b4e9,49,51),(35319,49,53),(0x1210e8,51,54),(0x70f26,51,57),(0x2c2b5,53,53),(0xd2e4f,53,57),(0x1c15f,53,58),(0x99bc9,54,58),(0x74fcb,55,56),(0x4515c,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(180,![16,-19,23,0,-36,3,3,-15,36,40,-10,-10,-39]),(1171,![24,-23,24,4,-4,-7,-7,-2,11,-40,15,-1,5]),(0x1f26b,![0,1,-2,-1,1,1,1,-2,2,-3,-1,4,-4]),(85082,![1,0,-1,0,1,-1,-1,3,3,1,2,-3,-4]),(1016,![2,35,-34,0,40,-4,-4,28,-32,-1,-15,-23,27]),(1,![26,2,28,1,4,-4,-5,0,1,-40,-20,-17,-3]),(863,![11,4,7,0,25,-12,-21,-15,-4,-31,-8,15,40]),(446,![8,16,-20,0,10,-3,-20,40,3,-12,20,-10,-4]),(248,![40,4,-25,0,14,13,-3,-15,-24,39,-4,-30,20]),(43332,![0,1,4,0,-1,0,-1,0,-1,-1,-1,-3,0]),(1464,![3,12,40,0,-13,3,-15,5,-14,-7,-6,-33,-2])]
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
theorem conclusion : AffineWireTree.Solves t968 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N968

namespace W113Vega13.C04.N971
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t971
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t971.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3717437a13f8d027d9fc,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013c02]⟩,⟨2,0x37d68ae88118ba73490e,0x2010110100100,[.raw 2 0x3dd77df 8 0x13402013c020304]⟩,⟨2,0xc8ee63d5bbfbe4c48be,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013c02]⟩,⟨2,0x1383f17521f89ab985cc,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12c025a3b0a382d3723362d300a2e052b4623201c0a1b12163c0e01f019]⟩,⟨2,0x626358f61d2cbb01729a,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12c02053b0537053605300a23041d021a040d1411]⟩,⟨2,0x52b22ccdbba967da900,0x1101001010021,[.raw 2 0x177ddfd 12 0x13c02013702240222020308]⟩,⟨2,0x997784dee7a6b4ba43fe,0x2101001010011,[.raw 2 0x377ddf5 6 0x13c02013302]⟩,⟨2,0x1ae56895f7011ac6c4c2,0x101101211000,[.raw 2 0x375dd7f 14 0x13502090401330132012e022208]⟩,⟨2,0x68591189dfd8e25aa508,0x1001100111200,[.raw 2 0x1f5f57f 34 0x12c0209047d3a4b38193732363235193419317d2e022b0227321f1e0e140d02de1b]⟩,⟨2,0x15133dddde15c4a91e0a,0x111011020011,[.raw 2 0x3575ff5 21 0x53b0537053605300a23041d021a040d1411012c02]⟩,⟨2,0x34ffaac4cc970a96f8b8,0x100101210001,[.raw 2 0x37dddfd 25 0x13b0135012f012e02240222020d013c01370133022202030a]⟩,⟨2,0x2d5858958b066c4a012,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12d020138020304]⟩,⟨2,0x22839153614e4259cac8,0x1010010200111,[.raw 2 0x1df7fd5 14 0x1330132012e0222080135020904]⟩,⟨2,0xf4dcf7ae033175ca874,0x110011000211,[.raw 2 0x35f5ff5 34 0x7d3a4b38193732363235193419317d2e022b0227321f1e0e140d02de1b012c020904]⟩,⟨2,0x836a447fda3b2310384,0x1011010200111,[.raw 2 0x1d77fd5 34 0x2933a02932d0b2b182a0b290b2601821d141a04ba161415140f6e0d0bc319013502]⟩,⟨2,0x7a340ac0d443f851fcfe,0x110112000110,[.raw 2 0x35d7fd7 14 0x13c01370130022408012f020304]⟩,⟨2,0xd6c648edf8f31fb68c,0x110112001110,[.raw 2 0x35d7f57 14 0x13c01370130022402030a012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t971.length) := [(0x29c2f505d93bc9f7b98e4,3,15),(0x14c591a9f9807fd13addc,3,16),(0x130902de4152642ed86bc,3,19),(0x32d0824ee68c89afa160,3,33),(0x8e1001e2bedc45955cf0,9,40),(0x567e906453c7379a0a13e,11,46),(0x36ef4b87e9742a048162,13,48),(0x76b7d96998de1b7450,13,49),(0xa518294708ee0e40fe74,15,48),(0x9dc329668a58e5023a0,16,46),(0x104f3331507358dad0056,16,58),(0xc0b26786b53472d66ac4,18,34),(0x90c0a8e373c10b09402,18,43),(0x1683dc94a35c736036a2c,18,46),(0x86dc957ab636475b1e3e,18,47),(0x1ffa8d8700dac657827ee,18,53),(0x228cf73931e3029e3152,20,55),(0x518f5adbcb95f8c8abd8,22,22),(0x4638506266fb68b1ceb0,22,24),(0x1fa5ea74e3cc0ef956310,22,36),(0x191be55daa5a6ba87fb8,22,52),(0x5784ae8d4dc04e3c86e6,22,59),(0x7f9ce89821ae2a884824,23,34),(0x284a0c12046de5ee57cc,24,24),(0x40d54168d184118b370c,24,29),(0x2338bb6110d3b39a70418,24,45),(0x2ed6dba038fcca226a7e,24,57),(0xcb7b9f46aa899522654,28,59),(0xf4350783ae268a3f8400,29,40),(0xc7920c86746203a4222c,29,49),(0x18f6f57619f8980a6687a,29,51),(0x643325ece5660fae66ae,29,52),(0x356897f69baa235394,29,53),(0x28e642c797336f4c16f4,29,55),(0x3244f0eab062a44f6a1e,29,57),(0x466edb7b39114543e4,31,36),(0xfb844e6e0c53ad5df44,31,51),(0x5956066b7b03826db9c,34,38),(0x1882f8c1360744c648ba,34,39),(0x28f588a1431d00d339112,34,47),(0x1c8350024ea8f4558344,34,53),(0xc892610653ef10f24672c,36,46),(0x7efa6654d2a17e29b67ce,36,48),(0x1a0bab10972379e8c894e,36,58),(0x572ccd0b36459da0f8,39,39),(0x18165aeae3ff7c9f6ad,39,43),(0xc84195098b2ecafd5a2,39,53),(0x902a819eb07eac5ddd4,39,55),(0x4a740096acae9821a694,40,40),(0xe3489c17ecc1e65c70e,40,43),(0x752a180d8dfef7e651ec,40,59),(0x48070563065e82031c,43,43),(0x2fce1eeb791cf57bd782,43,46),(0xed568d3bd0481a742f3,43,47),(0x18bb9445ec7ca0ee9ec4,43,48),(0x1becfbfc75c565bd4f6f,43,49),(0x2f5d5a62a62e6b560fc,43,53),(0x142dd32e2d72e5cf6223a,44,44),(0x19b1e5ee3e093e8ebec77,45,48),(0xf06285814cb9f878dca1,45,57),(0x1a3d29cc38c223734e195,46,59),(0x1934012ad6ea5e41df334,46,60),(0x130c69d7e63adffa66880,48,60),(0x1bb61a44239f1744380bf,51,57),(0x558ca936da5b2bbb0e22,51,58),(0x4937f8f9ec3eb4225ad,51,59),(0x38d733086dcecb967172,52,57),(0x4213a52c39baaec255410,53,59),(0x2ad4d448bc57760889662,53,60),(0xbff6233694b4e59e8d5d,55,59),(0xdb459e14e35261912c4f,56,56),(0x252e942509df573b24693,56,58),(0x15a8fc106e8990d10b755,57,57),(0xf9e104c4057a98957e52,58,59),(0x6247b24205a42bf0d2474,60,60)]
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
theorem conclusion : AffineWireTree.Solves t971 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N971

namespace W113Vega13.C04.N972
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t972
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t972.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1fef8f6824c50da8112154,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13c02192e102b012706d2230a20141a01be1301aa1201b40d078413]⟩,⟨2,0xbf37e1b8beec3486e79da,0x10120101100,[.raw 2 0x3ddf75f 8 0x13c020132020b04]⟩,⟨2,0x6ba1c3ad98d5a22f12d04,0x101101211000,[.raw 2 0x375dd7f 14 0x13502090401330132012e022208]⟩,⟨2,0x1e3b235a55e230356baac,0x1101001210011,[.raw 2 0x177ddf5 28 0x192e102b012706d2230a20141a01be1301aa1201b40d078413013c02]⟩,⟨2,0x23a10eca7569ae13521c8,0x1101001010211,[.raw 2 0x177ddf5 29 0x53a05392d2e052c032b0221021a12181a120411060e1a0d4b19013c02]⟩,⟨2,0x5383943a9c1f490bf89a2,0x1000100110200,[.raw 2 0x1fdf5ff 31 0x12d027d3b323732363230192e062b01273223281c1e16460e03f403029319]⟩,⟨2,0xdc29324b9f55a13b2fe22,0x111011020011,[.raw 2 0x3575ff5 21 0x53b0537053605300a23041d021a040d1411012c02]⟩,⟨2,0xbd759c2f3b44f822832e,0x1111012000011,[.raw 2 0x1577ff5 25 0x138020a3a28372835142e3c2c012b14280a20041f0e175f15]⟩,⟨2,0xef4aeed4497522c48273c,0x1001100110200,[.raw 2 0x1f5f5ff 31 0x12d020904193c323a193832361935322e012b0127141f1e0e01fa0301af17]⟩,⟨2,0x3c245e15fde08f6e7dd6a,0x102111100,[.raw 2 0x3fdf55f 25 0xa3a28372835142e3c2c012b14280a20041f0e175f15013802]⟩,⟨2,0x34e818dd4418e23f0f230,0x1011010200110,[.raw 2 0x1d77fd7 12 0x1370222020c060135020004]⟩,⟨2,0x25bdd7b9d9ec96c1e13b4,0x110110201110,[.raw 2 0x35d7f57 30 0x193b193619353c30022b32220e1e0e1d041a0a160a141810019119012f02]⟩,⟨2,0x46f742d1a0f2ca3ade8a6,0x110011000211,[.raw 2 0x35f5ff5 34 0x7d3a4b38193732363235193419317d2e022b0227321f1e0e140d02de1b012c020904]⟩,⟨2,0x9fdab45cc0f0a94438150,0x110112000110,[.raw 2 0x35d7fd7 12 0x1370224020b06012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t972.length) := [(0x53234539871ecac1418cb0,3,15),(0x16594774c1fd0dc501abe0,3,20),(0x1e17416389867e2c437300,3,22),(0x53a5dc3c281688ddb0398c,3,31),(0xd1c0f5f6250b1dd5f577e,3,41),(0x3265e3ada5855d3c39588,3,42),(0x446904a046e04c81ce1c28,11,16),(0xe70aecdc237dc2c798530,13,56),(0xff0f77a38d3ecf2f445b2,13,59),(0xac0a623ff8e112c5c82c,14,43),(0xf811ffeb23594c112e548,15,34),(0xd85f77e04042a80d2cdd0,15,36),(0x12ac060c1921d953592d32,15,44),(0x92a3ef68d9e8c7d44a8ec,16,34),(0x1d2201d4f24984a0d99f88,16,46),(0xd28d212a0637235e2f264,16,58),(0x10f87d0460433e0fe47e8,17,43),(0x260a078e644ceade71dbcc,18,18),(0x13556c2de532e9d8f7ca60,18,34),(0x35c849988e903213ec9de,18,43),(0xabfb6afa1ccf1f99bf62e,18,46),(0x1fd243066b964ccdf40158,18,47),(0x33a055e6966b3975f2202c,18,53),(0x29501722e43cf99e02c3a,18,58),(0x3a4df5f8afcf064b318e8,19,43),(0x153f791c4d13f06656c182,20,60),(0x18c008fe67bdaea715440,22,22),(0x55ac0fefa88ec28bc54a0,22,31),(0x733a7490eac36f054989c,22,50),(0xb9d2ebdbc86f99ac1fc3e,22,51),(0x593ec3d8baa80e1566624,22,56),(0x2c38b3cfec2039c87f34a0,23,34),(0xf54f754ffe0a076c1c42c,24,29),(0x12b620a70f7d040f8155da,24,44),(0x1021691bd086345a6cdc2a,24,45),(0xbad89d9913c0e9595bf86,24,58),(0x40151e875c2f94c1f8b3d0,25,34),(0x13680acaf4e79f81bf818e,25,50),(0xcf40ad14679b3ae9d37a4,25,56),(0x7712a8601912bf23a5fa,26,43),(0x1181333a9a79c2747e17c4,28,36),(0x164356bc640b677f06ba4,28,43),(0x1ffeb9d23a7e93726093c,29,29),(0x4ca3cc7f5c9d1420459ec,29,31),(0x805a1b6d4fdbe66b298c,29,39),(0x2de5430fd4204f23d55760,29,57),(0x1d577ab26ead24ac0dba22,29,59),(0x17f50ff31f748be1245944,29,60),(0x10b0fa6c602a624b0ad6,30,43),(0x26ea07b99dc00884e6cb72,31,46),(0xe3228bbc48961da0db354,31,60),(0x2529412721d2763d42d430,34,58),(0x78120736a63b671698b80,35,43),(0x493543adc575fc63c5954e,35,56),(0x1174ef77c052c8b593335c4,35,59),(0x12ad4ad897b7c0af0c4ad90,36,46),(0x6221f9c1d2ac3f90ccd880,36,48),(0x6c1dbec860ce0f1a5fea6a,36,57),(0x173a257e96b038f86385,39,43),(0x1d8ef558821d79e78d02c,39,47),(0x757199f4243936df8ed3,39,53),(0xfece4b1201025a97f3eb,39,55),(0x196085d49a79f1e30bc,42,43),(0x253e700beca28c9ca5c,43,43),(0x56c691d4d01f42e6a518,43,49),(0x1eeb43733566c386c278a,43,58),(0x331ea1a208d3dc37e78012,44,57),(0xbd37c69b0ff15c10ad2b8,45,48),(0x27f796dd6a233b4e7aba4d,46,59),(0x4bf75b367a895d46810098,47,59),(0x60265841d93afb86769015,51,57),(0x23f7c8bae1daec6806bcc8,51,60),(0x28f786263626d534a034ac,52,57),(0x137c7f6b1454c22835357c,53,53),(0x276098bd897770a683f770,54,56),(0xf797ec4acfeb3cb5ba526,56,58),(0x432b795bd8c97363fdedc,58,59),(0x2225f33c01ac5c7339baad,60,60)]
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
theorem conclusion : AffineWireTree.Solves t972 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N972

namespace W113Vega13.C04.N973
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t973
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t973.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x10c7b5bea8cd28025a46ae,0x1001100111200,[.raw 2 0x1f5f57f 49 0x193b1939052c012b021d161802160a1202113c137d3a4b38193732363235193419317d2e022b0227321f1e0e140d02de1b]⟩,⟨2,0x27ef9151288c65878bd42c,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c02053a05380537053605350530041d021a040d0a091415]⟩,⟨2,0x4df1f1e9a8bd28509d3f6,0x1010110201100,[.raw 2 0x1dd7f5f 31 0x133022d3a64386435192f042b0a283c2346221a1d081a08125a091e03781b]⟩,⟨2,0x2974df91e0e8f5651ea486,0x121101010001,[.raw 2 0x375ddfd 8 0x13902013b020704]⟩,⟨2,0x35eb4236c54ec9d9824aa,0x110011000211,[.raw 2 0x35f5ff5 49 0x7d3a4b38193732363235193419317d2e022b0227321f1e0e140d02de1b193b1939052c012b021d161802160a1202113c13]⟩,⟨2,0x37af1d22d0a4caa35ed76,0x1001100110200,[.raw 2 0x1f5f5ff 35 0x12d020904193b643a323819374b36323519304b2e012b0127321f320e03c20302c51b]⟩,⟨2,0xf193eb4cffe20ce2005c0,0x1000100110200,[.raw 2 0x1fdf5ff 33 0x12d02323a2d38373705360535022b161c181b021a02161a0e6e0b03ae0301aa1b]⟩,⟨2,0x612819e911a891fdf6556,0x101101211001,[.raw 2 0x375dd7d 12 0x128020b04013b0132013106]⟩,⟨2,0x5ceb9d715c497ee55e874,0x110110201110,[.raw 2 0x35d7f57 29 0x193619354b30022b0129012732220a1f0a1d0a1a0a140a107d19012f02]⟩,⟨2,0x27a1629fccafbea869cc20,0x110112000110,[.raw 2 0x35d7fd7 12 0x1370224020b06012f020304]⟩,⟨2,0xb76791073debb84dd746,0x110112001110,[.raw 2 0x35d7f57 12 0x1370224020b020308012f02]⟩,⟨2,0x20a74d02788063d11274c,0x111011000211,[.raw 2 0x3575ff5 27 0x193a19381e37012b021f0c1c0a1b021a0c0e3c0b28035517012c02]⟩,⟨2,0x278f88c71c9fae2287da,0x111011001211,[.raw 2 0x3575f75 33 0x323a2d38373705360535022b161c181b021a02161a0e6e0b03ae0301aa1b012d02]⟩,⟨2,0xae744d5f6e90be864ec28,0x1011010200111,[.raw 2 0x1d77fd5 34 0x2933a02932d0b2b182a0b290b2601821d141a04ba161415140f6e0d0bc319013502]⟩,⟨2,0xdce12929ead2af36ce86,0x1010012000111,[.raw 2 0x1df7fd5 12 0x1330132012e060135020904]⟩,⟨2,0xd1103e6e913ee38810f20,0x2111011000011,[.raw 2 0x3575ff5 6 0x13802012c02]⟩,⟨2,0x60c80146de7c19e083278,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13b01320131060128020b04]⟩,⟨2,0x3958d720b35fb8509d206,0x1110010200110,[.raw 2 0x15f7fd7 38 0x2f73b01c83a03f43801e135029331642d0b2b0127642246183c10640d02ac0b04f11b012802]⟩,⟨2,0x8a7f6d60b9a03de91cc74,0x1020010101110,[.raw 2 0x1ff7757 8 0x13b020704013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t973.length) := [(0x1fb7c7c606bccfbd5b1c,3,41),(0x8ee8eea5da9e44bccd1294,11,15),(0x7bfe605bad07f0f47aae9c,11,18),(0x11ea8bd2a7467ecf2bc5c8,11,43),(0xffb61da3ea31e8215b4fbc,11,44),(0x6c8ac011d7b403d26ef37c,13,34),(0x1f61fe646cbf06f28b45bc,14,56),(0x8c98e367cbdb1f8221188,15,36),(0xa5ad6ad4d3fd4b9a77d4,15,43),(0x41fe26f4404032edb7dfa8,16,46),(0xbc0c09ec00c63f73f46a4,16,58),(0x6d8bb31b8d2120d58a8f7e,16,59),(0x81ac4f39831d8efd768fc,18,18),(0x4cbde1c000ba40a80d16,18,38),(0x607144623ed55be6ce4f7c,18,46),(0x27dd5eefbb515d4a132fce,18,47),(0x45d2c040795ad01e129cac,18,53),(0x2fd01faae18db4c5d37756,18,59),(0x150d019d8770383f18a5b2,20,55),(0x4ce714a24e496c8a944156,20,58),(0x9950605ff14f32ac4adc0,22,50),(0xe293d83e015e36f800ed0,22,59),(0x18a1770eb6aea072117c38,23,59),(0x1503e2cba0587c31274f1c,24,24),(0x2f776a437991574b132688,24,29),(0x28a9422a70c35c0f62b8de,24,44),(0x470b0de05ddf0a9d6e4964,24,53),(0xc92fe64660b84fb33b050,25,34),(0x1f956b17fe82c654fa400a,25,56),(0x8b64b70951741d2c734dc,27,55),(0xb397a770a0ed3531f9f1c,29,29),(0x5ae40e1a11d0d1cbf51a0e,29,53),(0x17b81315abeab4c761d7de,29,54),(0x180799465f0215d05657fc,29,55),(0x503f7e434918b1fc76019a,29,57),(0x118ce6b28c80fe1965f89a,29,58),(0x633ab7ebda961f17cca04,31,31),(0xda5703845c146f8c587c,31,43),(0x1d307e76e1bab14cd9a67a,31,46),(0x39875fc0ea51ffb2d003e8,31,48),(0x33e7ba807d2963ce38221c,31,49),(0x33beca7396d41fa34145a2,31,59),(0x20dbdda9805127ad0d622,34,38),(0x25e4190269982b6fb80846,34,47),(0x29ce31989cd60e17c2d7a6,34,53),(0x34b9e281e74a2b2885b6aa,34,54),(0x4a9ac548662786b35500ea,34,58),(0x1b616f741c967d2a5d9f8e,36,38),(0x1539cbf29cf3e301d741b4,36,43),(0xf9cacd4902a79aa790e760,36,48),(0x22a586322d0141f601d2ef0,36,54),(0xdee638642785513470d1d8,36,58),(0x3006969fe30abcec8db5c2,36,59),(0x149dcfd7a6623ff7a2eb,38,43),(0x1cf31c7a0a745dff95c2,39,39),(0x2fed51715db960088bb41,39,55),(0x1860d3735796db345d512,42,46),(0x1838a69380536119b89d,43,43),(0x2c0b307b75b3ed4b61653,43,44),(0x8058d0b33837554a7035c,43,45),(0x5317ba3d502cc23011f9f,43,46),(0x6fb527ee7d6cc5e397a80,43,56),(0x64d24075cbfa11069162,43,57),(0x3257b3ab9477f7f8e4909,44,44),(0x5cf9dbc9209595c13aa3f,46,56),(0x14923f6cdc8a00db73045c,47,56),(0x2e884a9f968d8c5182205b,48,52),(0x37db12feccdd4be81c356a,49,52),(0x9ccf72d483bf2914fab48,49,53),(0x1a93e4be80af26d7f71bbd,49,55),(0xc1b5e5cb89a636be165,52,58),(0x124bfd5662b7f14ee599f79,54,56),(0x5c0d91a740cbc6fc28a515,56,59)]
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
theorem conclusion : AffineWireTree.Solves t973 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N973

namespace W113Vega13.C04.N974
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t974
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t974.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x41964bca4867f40a0,0x1001100111200,[.raw 2 0x1f5f57f 12 0x12c02090401320130012e06]⟩,⟨2,0x1e8ccbeea5df3fc70,0x1000100110200,[.raw 2 0x1fdf5ff 14 0x12d0201320130012e020902030a]⟩,⟨2,0x13be19cfc906a940a,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201320130012e020908]⟩,⟨2,0x2c0ff45ddb5341544,0x1000100120100,[.raw 2 0x1fdf7df 8 0x12d020136020904]⟩,⟨2,0x2053878d508f8069e,0x111011000211,[.raw 2 0x3575ff5 12 0x1320130012e020908012c02]⟩,⟨2,0x10ac372317118dc66,0x110110201100,[.raw 2 0x35d7f5f 32 0x1300264397d2f192c012b01270a210a20321d1e1914160a130a120a0d01c81b]⟩,⟨2,0x1bb455f7787e0821a,0x1011010200110,[.raw 2 0x1d77fd7 14 0x1380137012c0222080135020004]⟩,⟨2,0x53b101389c14a26be,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x411e1bfdbb7ddea56,0x1001010101120,[.raw 2 0x1f7775f 21 0x1390209040a36052f052e052d1424081d0210190f]⟩,⟨2,0x6e0aaa6a641a2276,0x2000100111100,[.raw 2 0x3fdf55f 6 0x12c02013802]⟩,⟨2,0xe99ea8cc19776a32,0x1010012000111,[.raw 2 0x1df7fd5 12 0x1330132012e060135020904]⟩,⟨2,0x302bac4a33e83d96,0x101102111000,[.raw 2 0x375f57f 12 0x13502090401330132012e06]⟩,⟨2,0x23d0ebfdb140f40ac,0x111101210001,[.raw 2 0x355ddfd 28 0x1e311e2f192d012a01290a200c1d2a1c0a1b0a1a0a0d018717013902]⟩,⟨2,0x2ab717ce8705d54ea,0x102111100,[.raw 2 0x3fdf55f 29 0x5390f3705360f350f2e0a2d0f2c0f280220021f041802172319013802]⟩,⟨2,0x218d7cc65e90664fe,0x1010110201100,[.raw 2 0x1dd7f5f 14 0x1330201350132012e022202090a]⟩,⟨2,0x2ae8f749dfb305610,0x110112000110,[.raw 2 0x35d7fd7 12 0x1370224020b06012f020304]⟩,⟨2,0x6f4132c8a056924b0,0x1000010201110,[.raw 2 0x1ff7f57 28 0x139021e311e2f192d012a01290a200c1d2a1c0a1b0a1a0a0d018717]⟩,⟨2,0x3f1504ab5a39c0d6,0x1001001210011,[.raw 2 0x1f7ddf5 32 0x64397d2f192c012b01270a210a20321d1e1914160a130a120a0d01c81b013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t974.length) := [(0x1fba1e9bde4b07edc,3,23),(0x83a9da98b7c0203a,3,38),(0xeee659ca6cf7f2130,11,15),(0x47ea79cb343c982a,11,43),(0xa18eeca41a43ae94,13,13),(0x157a736baa27b0cc,13,29),(0xb4822e78f80d60d54,13,34),(0x4a897e90a6d2713d4,13,36),(0x8849d3480a065cfdc,13,44),(0x1482726a8d1a38e2ec,13,56),(0x6e3db8613662e38b0,14,34),(0xcd7c3e8921696bbc4,14,57),(0x4db98c0c0ddc700c4,15,34),(0x1dc9d63be16ae79b0,15,36),(0x16b692d05fadd0a7cc,15,44),(0x3e0f060251c962084,16,24),(0x97042e0d91f63dbee,16,46),(0x39d443c9517116d8,18,24),(0x1a8668ef89de6a0b38,18,46),(0x1463f335b8cb249d5a,18,47),(0xc7df023a925fc9c40,18,48),(0x6ce8d45d8595f8b40,18,53),(0x11f17b7cf3a52cb66,20,53),(0xbc3355880345cabc,22,23),(0x32df02e8f3306fdbc,22,47),(0x296a42402cc51f830,22,49),(0x3e2d35fa07b3481e2,22,52),(0x373c4dc63de05fece,23,48),(0x3d208eb160633c850,23,51),(0x1f47bc3a050ca84e8,24,24),(0xfab20bf0089a078cc,24,29),(0x1bf9dbc218240072d4,24,34),(0x24e64a725bb535d2,24,41),(0x25223cb34d5ed6c62,24,44),(0x2eff57d1632d49a9c,24,51),(0xe136c743a7da7bd90,24,52),(0xb05352457bb7a19ea,24,53),(0x11ce0f9a3b68594930,24,57),(0xe554586965747cbc,26,36),(0xe6af7ca87ec7c8ca6,26,57),(0x5d9d296a3cc50fb1e,28,49),(0x11ab656de3bf33d88,29,31),(0x4ee2a3998fdaefa0,29,43),(0x280380f307e7273e2,29,45),(0x124e05b46a42e96576,29,46),(0x9e2574db974786a90,29,49),(0xdc50f032c0429ddd4,29,50),(0x2a385113fe901dac8,29,53),(0x54ee01308ee19ae68,31,34),(0x1a9a6cc41a44130f08,31,46),(0x582ca350642c9ad36,31,49),(0x404b702a691d8d18,36,38),(0x10b1b718945067628,36,43),(0x35f232800760e34a26,36,54),(0x11fc118c23ac3b91,38,56),(0x500a37b576208aec,38,57),(0x68360281fde009a6,39,57),(0x71c1288af670870d,42,49),(0x1915dfdc8677c68bb,43,45),(0xc9f2a7cd20d49a39,43,53),(0x1865c227e691c4945,43,56),(0x2b4d0342cf0830d0b,43,57),(0xe103473654fb3e672,46,46),(0x41458ab7d6c948837f,46,52),(0x80a0fcbd20f238fb,47,51),(0xaa55cc67ab7d11fc8,47,56),(0x1b09efe4dded9e5a60,48,51),(0x2a13f5690009104a5,49,51),(0x94db4a6c8bf9b1ac4,49,52),(0x21625614c871408b70,51,54),(0x17edb6522801a32456,52,55),(0x12bbcc56ecd9cc0382,54,56),(0x7bb8fd6e29d4e8c99,57,57)]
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
theorem conclusion : AffineWireTree.Solves t974 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N974

namespace W113Vega13.C04.N976
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t976.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,87712,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201320130012e020908]⟩,⟨2,0x1f06d,0x1100100111200,[.raw 2 0x17df57f 10 0x12c020b040137020004]⟩,⟨2,0x27260,0x1000100120100,[.raw 2 0x1fdf7df 8 0x12d020136020904]⟩,⟨2,0x27e47,0x1110010001211,[.raw 2 0x15f7f75 34 0x1390204a63801af3701af3503c22f0f2b0b2a642813266e1d6e1b2819461806b919]⟩,⟨2,83222,0x110110201110,[.raw 2 0x35d7f57 29 0x193619354b30022b0129012732220a1f0a1d0a1a0a140a107d19012f02]⟩,⟨2,87718,0x110112001110,[.raw 2 0x35d7f57 29 0x6439643732366435022b05270226019624321f1e1d1e18029317012f02]⟩,⟨2,8704,0x10110201110,[.raw 2 0x3dd7f57 14 0x13702240222020308012f020b04]⟩,⟨2,0x22252,0x1010110201100,[.raw 2 0x1dd7f5f 14 0x1330201350132012e022202090a]⟩,⟨2,49947,0x100101211001,[.raw 2 0x37ddd7d 12 0x13502000401370222020c06]⟩,⟨2,20659,0x110120101100,[.raw 2 0x35df75f 6 0x13002013202]⟩,⟨2,44393,0x1101001211001,[.raw 2 0x177dd7d 14 0x12f020b02030601370224022206]⟩,⟨2,26952,0x101001211011,[.raw 2 0x377dd75 16 0x1350132012e0222020902030c013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t976.length) := [(3503,0,0),(7042,0,1),(7050,0,2),(6940,0,3),(6969,0,4),(7046,0,5),(7038,0,6),(7085,0,7),(7012,0,8),(7027,0,9),(7074,0,10),(6985,0,11),(7050,0,12),(3477,1,1),(7062,1,2),(7118,1,3),(6971,1,4),(7028,1,5),(6990,1,6),(7023,1,7),(7174,1,8),(7069,1,9),(7160,1,10),(7109,1,11),(6926,1,12),(3502,2,2),(7193,2,3),(7045,2,4),(7007,2,5),(7051,2,6),(6945,2,7),(7142,2,8),(7093,2,9),(7022,2,10),(7117,2,11),(7042,2,12),(3383,3,3),(6968,3,4),(7026,3,5),(7055,3,6),(7074,3,7),(7009,3,8),(6854,3,9),(7040,3,10),(7037,3,11),(6925,3,12),(0x13d888,3,13),(83051,3,24),(0x30c76,3,48),(0x54423e,3,49),(0xb4dfa,3,50),(0x1e3274,3,51),(0x1bc460,3,57),(3477,4,4),(7061,4,5),(7025,4,6),(7108,4,7),(7073,4,8),(7054,4,9),(7155,4,10),(6988,4,11),(6979,4,12),(3528,5,5),(7059,5,6),(7048,5,7),(7032,5,8),(7037,5,9),(7032,5,10),(7051,5,11),(7063,5,12),(3498,6,6),(7064,6,7),(7012,6,8),(7025,6,9),(7044,6,10),(6991,6,11),(7061,6,12),(3532,7,7),(6985,7,8),(7050,7,9),(7009,7,10),(7024,7,11),(7109,7,12),(3481,8,8),(6980,8,9),(6918,8,10),(7007,8,11),(7030,8,12),(3451,9,9),(6991,9,10),(7018,9,11),(6997,9,12),(0x11970b,9,36),(85872,9,39),(7645,9,43),(3429,10,10),(7027,10,11),(7140,10,12),(0xdd0a4,10,24),(3509,11,11),(7063,11,12),(0x1ae35,11,39),(0x2b81c,11,43),(3488,12,12),(0xbe623,12,50),(14326,13,24),(2552,13,43),(44027,13,50),(0x31121,13,53),(0xc800b,16,56),(0x253c8,18,29),(0xbbfc3,18,53),(0x3171f,18,57),(0x22bc5,20,50),(0x20ec6,20,55),(0x1de12,22,34),(0x4bfdb,23,53),(27362,24,29),(0x37071,24,46),(0x67595,24,47),(41579,24,55),(0x137c54,24,56),(0x1a000,24,57),(0x3cabd,29,29),(57054,29,31),(0x537d3,29,34),(17877,29,43),(0xd8117,29,48),(0x21b6e,29,49),(0x7c749,29,53),(0xdfea7,29,56),(0x6e6c3,29,57),(0x118213,34,34),(0x36fb80,34,36),(28063,34,39),(16392,34,41),(25776,34,42),(0xbe1a2,34,49),(0x1ef262,34,50),(0xbfef1,34,52),(0x10ba5f,34,55),(0xa9d90,34,57),(0x1c9659,36,46),(0x242f56,36,47),(0x10a3f3,36,49),(0x6919d,36,54),(0x4ae6eb,36,55),(0x7a884,36,56),(0x1d2aa9,36,57),(6173,39,49),(17608,39,54),(99703,39,55),(0x1d45e,39,56),(27983,39,57),(49277,43,47),(0x1bd69,46,49),(0xb7dff,48,57),(0x41a45,49,51),(0x1d453,49,56),(0x49496,52,53),(0x8ed03,52,56),(0x7036f,53,53),(0x1f4f97,53,56),(0x12f15f,53,57),(0xc9716,56,56),(0x1f137a,56,57),(0xf8721,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(87775,![3,-1,3,-1,-4,1,1,-4,1,1,-3,2,1]),(1442,![0,29,-1,-17,24,0,3,-12,-21,-16,-40,-8,15]),(1356,![11,-4,-23,40,15,2,1,-5,-2,25,-10,0,24])]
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
theorem conclusion : AffineWireTree.Solves t976 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N976

namespace W113Vega13.C04.N979
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t979
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t979.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x23249640e261f7291396,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13b02192e102b012706d2230a20141a01be1301aa1201b40d078413]⟩,⟨2,0x971965ce1a78ac941a0,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x139020c04012e0207020306]⟩,⟨2,0x77716958ffc5fad78d2,0x1001102111000,[.raw 2 0x1f5f57f 12 0x139020c020306012e020704]⟩,⟨2,0x516e95219ea75673a60,0x1101102111000,[.raw 2 0x175f57f 14 0x135020c020906013b0132012e06]⟩,⟨2,0x3b3a6bdcc2f7b9d3234,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12c02013a013701320131012e0128020b020f]⟩,⟨2,0xc2b4394de13809153c6,0x1100100111200,[.raw 2 0x17df57f 10 0x12c020b040137020004]⟩,⟨2,0x1088092352ad24352922,0x1000100120100,[.raw 2 0x1fdf7df 8 0x12d020136020904]⟩,⟨2,0x68a3ee9084edf0b6a8c,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c020904012e020704]⟩,⟨2,0x28a9f95ec6f2daa3afc,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12e020c0207060139020304]⟩,⟨2,0x12c950e8ae565b25b582,0x1110210001111,[.raw 2 0x15f7f55 8 0x13a022404013902]⟩,⟨2,0x3d74e2904502c578370,0x110112000110,[.raw 2 0x35d7fd7 12 0x1370224020b06012f020304]⟩,⟨2,0xa374526d973a95d8dda,0x110110201110,[.raw 2 0x35d7f57 29 0x193619354b30022b0129012732220a1f0a1d0a1a0a140a107d19012f02]⟩,⟨2,0x773e868437d34d5a2c6,0x1101021010011,[.raw 2 0x177ddf5 8 0x132020b04013b02]⟩,⟨2,0x3f50d8e204a0a736b90,0x111011021011,[.raw 2 0x3575f75 8 0x136020904012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t979.length) := [(0x89660ff95d15962b13ec,3,13),(0x64065cb6f364794cf6b8,3,15),(0x42830953df66591a7590,3,16),(0x90fc6357a09876b4e54,3,20),(0x8b6872ce717580653a,3,39),(0x23f64b64e9cef42939f8,3,51),(0x8a4a77c808b63a2bf4a4,10,24),(0x1b51449818a85cecd3d8,11,43),(0x1ca84ec94eabb7d6aa0e,11,46),(0x26d1205d90464d8b6f2,12,43),(0x186bec8397f3714d544,13,16),(0x5ac4edc42affceffffbc,13,36),(0x212be170114099dc68f4,13,50),(0x29b7a5e409bd7a2bbffe,13,53),(0x4898c825cc194d18479e,13,58),(0x1ccb6afbd6205982246,14,43),(0x4cb84e8d5f4827d14764,16,34),(0x24f7f396ca4104cee918,16,36),(0x1ec79b7c25238044a6c6,16,54),(0x5180bcd9a5bdbb9ab1e0,16,56),(0x23f1269763025ba2cdb0,16,58),(0x1e92bcbf256e56596e6c,18,18),(0x3e913a79c74e9591b958,18,34),(0x411e47798115b6e6a92,18,43),(0x109f6e5537fec4e9a57a,18,53),(0x14c51bce0c83a4ca2d10,19,34),(0x6454c9b44aa56364f8cc,22,36),(0x67a3e8028e1d0dd026,22,39),(0xd0b6b5044cd57f6c704,22,58),(0x237a9929a1328259518,24,34),(0x61f0cc02c8a1a6a38220,24,35),(0x8ccd35eac854f717f8ba,24,44),(0x32fb5a2cd7a2ae92d352,24,46),(0x16c542cf8d25f5fe8eea,24,47),(0x1ed889f07d9353843f48,24,53),(0x77b7d0ed7d06b87273e,25,50),(0xc8084fb4dfc12ba53a6,27,46),(0x1c39517e496c48bfe8c,28,29),(0x1410f5240eede0adcb5c,29,29),(0x5d373cf5a3af474854c,29,32),(0x24ee66540dfe441ea0,29,38),(0x286946561d515a769c,29,39),(0x10dac29ac08f17ea4b38,29,46),(0x453aedcaebd2ea8d2818,29,48),(0xc833cd9666e29e0af08,29,49),(0x21603efa9f725aa64696,29,53),(0xa32e223421a757dd61a,29,55),(0x54fca12d704b14a456ec,29,56),(0x2e366a3563a4673ebff2,29,59),(0xc6883aa963f4d02d1c,31,58),(0x608044d61102951cd50,34,42),(0x282abd1a7c047f21d7a,34,43),(0x20d38c0905177f772e8,34,45),(0x14536d159e200ab472c92,34,50),(0x74e770c675297381ab3c,36,44),(0x228e6dfd619605321e6cc,36,46),(0x9b3de4eae863b1dde4f0,36,54),(0x28af03909e37dd052bb,39,46),(0x1c47b1b9bf4e216470f,39,47),(0x55f58347001cc801847,39,55),(0x416c14b9615052f4b80,39,56),(0xc4d087ae9292f77a42,39,57),(0x183c642a7aadf81606d,39,58),(0x80021679c9d8a3bf24,39,59),(0x2300f295bff628f1c4a,41,58),(0x25bd0ed02fc3ead923,42,43),(0x29500ef3a8d435dd9f,43,43),(0x2131ee4c95cf3f94d86,43,45),(0x29b1a55defbcab28083,43,50),(0x235e992ba67e9c40c597,45,53),(0x4464bb909de64d4ecc,45,56),(0x13386986c1dec2fd90f0,49,58),(0x429fe43b831e3408f4ee,50,50),(0x6927d475952ae25d232,51,59),(0x6fdbcd5bda1ab042d7da,53,53),(0x57a4329e05ec774b9f84,54,58),(0x478f5f911cc56d09ee78,58,59),(0xb560351f7009bf902d9e,59,59)]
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
theorem conclusion : AffineWireTree.Solves t979 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N979

namespace W113Vega13.C04.N980
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t980
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t980.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2de5cdcedd3164b50c9ca,0x1001102111000,[.raw 2 0x1f5f57f 12 0x139020c020306012e020704]⟩,⟨2,0x145e6ef1b6719b532389e,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013b02]⟩,⟨2,0x10472daeaccd703953c9c,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013b02]⟩,⟨2,0x6794db992f0ecab157b4,0x1102110000,[.raw 2 0x3f5f5ff 14 0x13902013a013501330132012e0a]⟩,⟨2,0x241708341e8a7044cf82a,0x1000100120100,[.raw 2 0x1fdf7df 8 0x12d020136020904]⟩,⟨2,0x12f9fa8a3780ce42cb4f8,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12c02013a013701320131012e0128020b020f]⟩,⟨2,0xe6901db40d125e22326c,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12e020c0207060139020304]⟩,⟨2,0x2eb30b20b9dad2fde094,0x1110012001111,[.raw 2 0x15f7f55 14 0x13a013501330132012e0a013902]⟩,⟨2,0x263fdd30c298041f6946,0x110120100100,[.raw 2 0x35df7df 8 0x131020132020304]⟩,⟨2,0x17ed82b4b344afdb65d4,0x110012000111,[.raw 2 0x35f7fd5 12 0x12e0207040139020c020306]⟩,⟨2,0x79e326051d8269a57c4e,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x12d020904012e0207020306]⟩,⟨2,0xde093025406f1bf3ba00,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c020904012e020704]⟩,⟨2,0x13e43ce28e33c6721fbe0,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,0xac02bfbcb0612296a79c,0x110110201110,[.raw 2 0x35d7f57 29 0x193619354b30022b0129012732220a1f0a1d0a1a0a140a107d19012f02]⟩,⟨2,0x10c55e4cbb88fc7174988,0x1101001020011,[.raw 2 0x177dff5 33 0x13b0202ca386e3702b13601fa341e310129221d2c1c0a1b4e182c16200f03d619]⟩,⟨2,0x1e29e7110462c5b820d92,0x1101001010021,[.raw 2 0x177ddfd 12 0x13b02013702240222020308]⟩,⟨2,0xd152950876fffb6cf5e6,0x2101001010011,[.raw 2 0x377ddf5 6 0x13b02013302]⟩,⟨2,0x15cb150e54013d2999762,0x1110210001111,[.raw 2 0x15f7f55 8 0x13a022404013902]⟩,⟨2,0x526c4d5de12545eafb56,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13202013002]⟩,⟨2,0xbe1b20e65266c123e5c2,0x110112001110,[.raw 2 0x35d7f57 12 0x13a01370135022408012f02]⟩,⟨2,0x5e0f223b9c59f9c6368a,0x1011010200110,[.raw 2 0x1d77fd7 12 0x1370222020c060135020004]⟩,⟨2,0x1775e5bcac61602470f2,0x1111010001211,[.raw 2 0x1577f75 29 0x13a0237393c380a370a3505320531412e412d0226141f141904177d19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t980.length) := [(0x10753e35e767461599f64,3,39),(0x10f7364c82a895947ae0a,3,41),(0x238365388adf3408ebde4,13,13),(0x3faeae377bc35c2b48ca8,13,24),(0x4da8821541eab37f907bc,13,58),(0x4f14ce64fd0e04fa55608,15,56),(0x67fca20b03e59408ea0,15,58),(0x1bb6e0622c459c9bdc0b4,16,34),(0x997b55aca064f02ae30bc,16,56),(0x9d4f42a9d3200cb3cdb04,16,58),(0x364df479729b7e243a474,18,34),(0x1d97a1442dfdd63238cce,18,46),(0x2178c7f42e092232d2b5e,18,47),(0x5026cf29184e36704cb2c,18,53),(0x8fda9d40f943b0b3aea4e,18,56),(0x1329bdde26299f7eb2958,18,59),(0x16cec0d80f96f2bec8f6c,22,23),(0x152767825e60e596c1c20,22,24),(0x884b263a78f1ca93a3708,22,36),(0x2fcccd1493f9c6f9db642,22,50),(0x3374761575aaec5089392,22,58),(0x2b8f4271f50c85d9e8d6c,24,35),(0x7c1cd225ec6573f1bf70a,24,46),(0xc70808717b4911ee847b6,24,47),(0xc5d91e2fded0df47c55b2,24,51),(0x275d327e807fd93403fb4,24,54),(0x127306839757bf6881e702,24,56),(0x47fd40a9dd43614d820f6,27,46),(0x4e798300351f2f7639c2,27,52),(0x29f0e48242f05eb51b170,27,55),(0x22f10b09b274dd15aceb2,27,57),(0x29b6c1cf87a2f5e62dfa0,28,29),(0x1d0bcad472c2cf8ea31e,29,38),(0x13d3ed9f194e0d324c7fa,29,46),(0x93a1feccfdf1314b002e,29,47),(0x1347696ad29f1e8a39758,29,48),(0x5a6114d761e9cce235348,29,49),(0x7c2dd8ac9a28fbfe73a4,29,54),(0x8d655a3921653292fb0b4,29,56),(0x174e1a1d3f49cdf01b6c4,31,31),(0x29d68028e22b56e8ced6,31,46),(0x720fbee2995635d803af4,31,49),(0x1355a90b68f8e0987a9b6,31,52),(0x1a3e7ed2cefd7b22573c8,32,49),(0x2638e381dc3eeb0c7a590,33,36),(0x2ca56991cccd736713de,34,38),(0x12531c7d50617d69a1a28,34,39),(0x8b952e1226257692e054,34,41),(0x1c47a3475ab13a99245f0,34,42),(0x1b78236766d55111cfaabe,36,46),(0x17a8e9ba7ec0228d99e78a,36,54),(0x2ae53b22f11f571e247,39,43),(0xab969ef01bf8f94f02f1,39,55),(0xc1f5c2c860e5f1954284,39,56),(0xf8fdbfa3dcccfda14e9,39,57),(0x111ab24350d7549023b8,41,48),(0x6ba176745e40c486d291,43,46),(0xeb1ecab67dc320e4f3bc,43,49),(0x48a3149b59bc042aa4df,43,52),(0x1a38acc236d84038cb630,43,59),(0x10797ee449fb5e935dfcdb,44,58),(0x3540b80b678871094f8cd,44,59),(0x3cfe64d4468a4311b6b13,45,56),(0x15d821fd417cbd0d25464,47,59),(0x2bf952610a9f0733984ab,48,54),(0x41e285ae2fdc97b83fff2,49,52),(0x554090a09a804461e35fd,53,53),(0x5907714315eb3c02471e5,54,58),(0x305ee962688e13f9f2c31,57,57),(0x9e16d0c7e0fe81e7d55e8,59,59)]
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
theorem conclusion : AffineWireTree.Solves t980 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N980

namespace W113Vega13.C04.N982
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t982
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t982.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x13eea562397894497a58714,0x101201010011,[.raw 2 0x377ddf5 11 0x193b012b01291907013302]⟩,⟨2,0x96c59a17ae757fb1a6e682,0x1100100110200,[.raw 2 0x17df5ff 23 0x12d020b040a3b0f370536052e052c021f021706161411]⟩,⟨2,0x2facbba97fab3ef7bfe8bf4,0x100121100,[.raw 2 0x3fdf75f 27 0x13802012a0329012703261e210a1f1e1a0a160a1201880d02d415]⟩,⟨2,0x69d48734121c1087026038,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c020a3b0a370a360a3105300a23061d041a0219080d2315]⟩,⟨2,0xe15db4f1fd458d59aaadec,0x100111200,[.raw 2 0x3fdf57f 26 0x13802042a012703261e210a1f1e1a0a160a126a0e1e0d02d415]⟩,⟨2,0xa00d56ab24d272c0e1eb3a,0x102101011001,[.raw 2 0x37ddd7d 10 0x13b0201370222020c06]⟩,⟨2,0x1497d11fe6cb99b8f9b25fc,0x101101021001,[.raw 2 0x375df7d 28 0x13b0203903a112b012901260a210a1901aa1601aa0f01a00d03a913]⟩,⟨2,0x14ec255ebb22fbf6345cfba,0x101201011001,[.raw 2 0x377dd7d 11 0x13b021933012b01291907]⟩,⟨2,0xee5ce05ce5e5f1334416e,0x1101201011001,[.raw 2 0x177dd7d 12 0x13b020c0401370224022206]⟩,⟨2,0x119dc7faa532e4f3c38f530,0x1010210101100,[.raw 2 0x1df775f 11 0x13302193b012b01291907]⟩,⟨2,0x7c42545c3e38a69aa257fc,0x110110200100,[.raw 2 0x35d7fdf 23 0x13102143a0536052f012b081602140a12080d28031913]⟩,⟨2,0x245d9bd2b783c8dbbe464e,0x1102111000,[.raw 2 0x3f5f57f 12 0x139020304012e020c020706]⟩,⟨2,0x12a4f77b49e7a97ed42d354,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13202013002]⟩,⟨2,0xab026c3b0c524e4f068d5c,0x1001011020011,[.raw 2 0x1f75ff5 10 0x132020138020b020a06]⟩,⟨2,0x4f208ebb3a40b15fe7ad8e,0x110102101100,[.raw 2 0x35df75f 31 0xa3b053a053805350f330a30052f192e01270620021c021602122d1b013202]⟩,⟨2,0x2025a92cd239d1cfa952ea,0x1001001210011,[.raw 2 0x1f7ddf5 30 0x7d3a1936322f192c062b01270a1d0a193c160a133212320d01c819013002]⟩,⟨2,0x17a0c20ab28968492034b6,0x1001001211011,[.raw 2 0x1f7dd75 23 0x143a0536052f012b081602140a12080d28031913013102]⟩,⟨2,0xba7b42cff7a14eb4adf8c4,0x101210000,[.raw 2 0x3fdddff 17 0x13a02011c011a01160110010e050b050d]⟩,⟨2,0x19d40c19e51e7db7a5a4,0x1110012001111,[.raw 2 0x15f7f55 12 0x12e020c0207020308013902]⟩,⟨2,0x772874993e954d6f0b53c2,0x201110000,[.raw 2 0x3ffd5ff 27 0x13a023c3b1934052d012b021f021d02180e160e10020e0c0d2317]⟩,⟨2,0x71614d8c574948a8d27e2a,0x1101001210001,[.raw 2 0x177ddfd 14 0x12f020b04013702240222020308]⟩,⟨2,0x15a0eb018af52da7e2d23e,0x1110002001111,[.raw 2 0x15fff55 38 0x12e020c02030601963b01af3a7d3719314b30042901273222281932180a160a0d640702931b]⟩,⟨2,0x33d9f7a1cdbd00dffb399a,0x1110001000211,[.raw 2 0x15fdff5 23 0x12e020c04053b053805370a30021d021a021904180f11]⟩,⟨2,0x6842a2dcdd48585f44ad2e,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x12f02193b19363730022b012932220c1e021d021a0a140c106e17]⟩,⟨2,0x1971918c0e8b6596df26f2,0x10210100110,[.raw 2 0x3df77d7 12 0x1370224022206013b020c04]⟩,⟨2,0xfb4c922f1f0041083cc7c,0x1010010100112,[.raw 2 0x1df77d7 12 0x1330132012e022208013b02]⟩,⟨2,0x12b6a5e76ccd8db09709cac,0x1010010201111,[.raw 2 0x1df7f55 16 0x1330132012e022202030a0139020b04]⟩,⟨2,0x7254507572faea48ad5f20,0x110112000110,[.raw 2 0x35d7fd7 40 0x1c83b01fa3a323701963401af31112b0c2701961f0a1d0a180a10280f01aa0d04d81b012f020304]⟩,⟨2,0x7883a4df4fd5a69207e07a,0x110112001110,[.raw 2 0x35d7f57 27 0x323b193a193719361933022b0227141f0a100a0f0a0d6417012f02]⟩,⟨2,0x800727a8d4f5f55b55352,0x1011012001111,[.raw 2 0x1d77f55 33 0x373b373750335032192f1e2e012714212016140e3c0c01a00301a019013a020b04]⟩,⟨2,0x3239e31c201c1cf2e9602c,0x1001002111001,[.raw 2 0x1f7f57d 40 0x12f02030401c83b01fa3a323701963401af31112b0c2701961f0a1d0a180a10280f01aa0d04d81b]⟩,⟨2,0x236b7e4a7500f17c383480a,0x100211100,[.raw 2 0x3fdfd5f 23 0x138020a3b05350f2e0f250a22061906160410040d1913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t982.length) := [(0x13c2af5acd55092251b7690,13,13),(0xa5145192f2e1a8a63fd4d4,13,31),(0x13f04fff2184e0cf8e96cc,13,39),(0x4135e8b0f48776f388a6c,14,14),(0xe6014095d53b1c533329b0,14,22),(0x3db0260b48641cbbea2c464,15,16),(0x22729d935e67e73aa9fed60,16,16),(0x19968f4b08aebb12ce44b00,18,18),(0xf3076bb06c7a57be832bb0,18,19),(0x2622db142223d7a5d2de80,18,43),(0x35f7fd5523e5f0fba44284,19,58),(0x3563aaeacdc022ec00ddaa6,20,55),(0x979092500f4f1147a9d794,22,22),(0x16b6bc970e8bb5974b94be4,22,24),(0x3729d241c8b8acaf9e45ec,22,26),(0x1f268a72ba956e7e4cb36c,22,27),(0x3db32561d75010c9bd918c,22,38),(0x76b25d13f2753a371aca52,22,41),(0x3e8969a0399bd42a5bd74,22,42),(0xc52b5d05ba36f247e3386,24,39),(0xe9b54ece07102ca6b58ba4,24,46),(0x1b8376f072c8e976c9b9918,24,47),(0x21f1e066a3cf6e63dd3b6be,26,47),(0x12abf4e530d99737a3661ce,27,46),(0x1785b9ba416c2ff503ad5fc,28,29),(0x3b24f5f137e81590814964,29,33),(0x1d36a9d9c0e20594d6b1748,29,54),(0x6819be230b7b0a51659b3c,31,49),(0x33d03499575f6bc01416382,32,59),(0xa72dd53279aa2846cdc638,34,38),(0xa32fb040b7d1c9fa04ebf8,34,42),(0x3258599b16e7e3bf7369c,36,41),(0x616dee92ce37d20c58e1d6,38,51),(0xc38191c8e2bfc2c4e2aa3f,38,52),(0x15a54f16c707171ffa6164b,38,58),(0x192a3c06b05551959e29953,38,59),(0x8a4bc4f61b939bd6730ea,39,43),(0x598ebf168d79772fd85c87,39,49),(0x85fd763e53ed732158eed2,39,50),(0x52c60e2052e6f17d57fc07,39,55),(0x79b8baf1b70cbbc6859fa6,40,43),(0x290f16a674bb3dbc6784c2,41,46),(0x3855c7f2aa5363ae7ecbda,41,47),(0x13be43cc5fa5a0a8762cc6c,41,50),(0xc1da7f23c2ebf2df2626c,41,54),(0xe4ba806f9f566f198cbf5a,41,58),(0xc05e097252d1797c289277,41,59),(0x4ed4a5280dde031af232a,42,43),(0xec195c483329eb5f97c35c,42,46),(0x1fa88a2d033b6f276f1428,42,49),(0x1c82355bf99e4af7807195,42,50),(0x5e1912c05470cdad344ab0,42,58),(0x77ea30dc0ab554f7a463c7,42,59),(0x7dd518bcba7e16c80f626,43,43),(0x1e1905503d945d5d376bd,43,46),(0x6e4103a3fee0d43c966175,43,47),(0x9a91b60960f0de9cc79bc5,43,51),(0x5b6016910cc1cbc48f47d,43,56),(0x8afffad59e0432cee57802,43,58),(0xc55aab70d36d68cb4fab12,43,59)]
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
theorem conclusion : AffineWireTree.Solves t982 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N982

namespace W113Vega13.C04.N984
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t984.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x344361284d67fde1ce,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x235f3e341ae80d8796,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c020904012e020704]⟩,⟨2,0x20179b27a9e8b3662c,0x1001102111000,[.raw 2 0x1f5f57f 12 0x139020c020306012e020704]⟩,⟨2,0x50ebe6d4492a5fca1a,0x110110201100,[.raw 2 0x35d7f5f 30 0x13002193b643a1936322f192c062b0127141d141932163c12280d01c819]⟩,⟨2,0x3b067ab1286526be7a,0x1000100120100,[.raw 2 0x1fdf7df 8 0x12d020136020904]⟩,⟨2,0x3d03691c761d5bb108,0x101101210001,[.raw 2 0x375ddfd 12 0x139020b020006013b020304]⟩,⟨2,0x147d09b4015fe5650,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12e020c0207060139020304]⟩,⟨2,0x1c53e55a7ffdffbdce,0x1010110201100,[.raw 2 0x1dd7f5f 14 0x1330201350132012e022202090a]⟩,⟨2,0x371e7f52c29a449f6,0x110012000111,[.raw 2 0x35f7fd5 12 0x12e0207040139020c020306]⟩,⟨2,0x1994e024fe4a4acf8,0x1111012000111,[.raw 2 0x1577fd5 28 0x42a012703261e210a1f1e1a0a160a126a0e1e0d02d415013a020304]⟩,⟨2,0x1ae6363d1fd9af1532,0x110112001110,[.raw 2 0x35d7f57 12 0x13c01370135020b08012f02]⟩,⟨2,0x47f7e61e45a23b6f10,0x1110210001111,[.raw 2 0x15f7f55 8 0x13c020b04013902]⟩,⟨2,0xacacee4c8d0457ece,0x111011021011,[.raw 2 0x3575f75 8 0x136020904012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t984.length) := [(0x3c5fdb9132b60a52e44,3,13),(0xcd2272a3982d9c0830,3,15),(0x232de219591dc5ce738,3,16),(0x2a7a3032ec7ac219a88,3,24),(0x36509124098e323ea70,3,48),(0x3616b5d13762ad06f66,3,51),(0x12e4ebdf4b9f2c30a14,3,53),(0x1bdb1fa89f28d077694,10,24),(0x6223e18b38d3b66ef4,11,18),(0x1649d60af92ee04dc8a,11,44),(0x293861ba76cc33b8544,11,45),(0x41bf72439649863b0f2,11,46),(0x7b017e9f48e73fd5fc,11,56),(0x21382a9775557f2782,12,43),(0xaa676517482ac803a6,12,50),(0x702c941f99a71d2aa4,13,16),(0x246cfb646f52e2fa9c,13,24),(0x3d82905ddaa182eed2,13,29),(0xad49f688a56cca5c,13,34),(0x3fa46391a1240e512,14,43),(0xe62ffd1e8b90ffe904,16,34),(0xc70e0e90960a1084ce,16,56),(0x607556bae7c0ce7ef0,18,18),(0xff4d53323d6deb488,18,31),(0xcdcb004206b48ef12,18,43),(0x28bd5e0fa4c0ecfed8,18,56),(0x116865289a8ad3a9ec,22,34),(0x226badbe18aad67178,22,50),(0x3d1dcaa71ef15d610a,22,58),(0xa36a488a5f3f285ee,23,58),(0xbf240e8f1f6b9c01ba,24,44),(0xa2d6029451649be9f0,24,46),(0x2d2537cdc7f3ac98f2,24,47),(0x4b5cd1af37a5f562ce,24,51),(0x14e4bfeb2f13ccb7116,24,56),(0x1ddd8c5ee4953546f6,24,58),(0xfb1ec0fd7d359456e8,24,59),(0x65642b8db360c6af70,25,34),(0x35edfb287488add966,28,29),(0x75bb7d065d0bcb634,29,29),(0x59de8d266318116031,29,46),(0xfe93810a3b7af0c9ad,29,48),(0x3c61af42ddda54affe,29,49),(0x9c43b4ccdcd972f5d9,29,53),(0x49de4c4326a7238621,29,55),(0x177ed1095ffd27a2306,29,56),(0x305f93352667af682,31,60),(0x6235dbc32fe46a8b0,34,41),(0x12cd372dffdd14ed90,34,43),(0x212eef7a85c9e94b166,34,50),(0x89e62b5e75bf5482ea,34,59),(0x103879954aec4a4765c,34,60),(0x60c8427dfa41e19b300,36,46),(0xd3c2230bd92c903ab,39,46),(0x578fc309aff529b13,39,49),(0x13baa5cfed325005a6,39,55),(0x196812fd7023dae24f,39,56),(0x249ef098c02f3409,42,43),(0xc0b29aa2c2414d27,43,43),(0x1d4c82a331061ffa1,43,45),(0xc73e317fcb5ebfc7b,43,60),(0x14f69ae2e8511f04998,44,53),(0x111b6a2d5d89ad958ff,46,49),(0x5420506da5a1ae2a6c,46,60),(0x367d4dab627b35ae,47,50),(0x19c387d7fc7bb9ea29f,48,48),(0x7e746f15c03ad478ea,48,51),(0xaf3a5d71c0d0fa75fe,49,60),(0x1647c802bee40c9ab14,50,50),(0x5693ca8a33f51bd3cb,50,58),(0x8bedb665dd3795ac54,53,53),(0x8cbfa0c4b42c727170,54,58),(0x238eb57d087378618ef,54,60),(0x8a5cf1faa3e165cfb7,55,58),(0x1d64a4f2cebf14bee04,56,58),(0x6098a868da8d6cb949,57,57),(0x1646b46e1e8ac89745,58,60),(0xc4434815436ead350b,59,60),(0x37081e55b432056407,60,60)]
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
theorem conclusion : AffineWireTree.Solves t984 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N984

namespace W113Vega13.C04.N985
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t985
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t985.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x335e977ce6384,0x1102111000,[.raw 2 0x3f5f57f 12 0x139020304012e020c020706]⟩,⟨2,0x7f74ac4c5f6f8,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x12d020904012e0207020306]⟩,⟨2,0x3002017b8581c,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c020904012e020704]⟩,⟨2,0x12f9b787117f60,0x1020110101100,[.raw 2 0x1fd775f 19 0x13302053c0538052e041d0216040d0a030f0f]⟩,⟨2,0x6883a9a648dac,0x101101210001,[.raw 2 0x375ddfd 23 0x53c05380531021d021b021904120a000f11013b020304]⟩,⟨2,0xd3b707889940,0x101101211001,[.raw 2 0x375dd7d 19 0x53c05300528021f021d021a04120f0f013b02]⟩,⟨2,0x721c32aea61c,0x1101210001,[.raw 2 0x3f5ddfd 12 0x139020004013b020b020306]⟩,⟨2,0x5b31aa16c7128,0x1101211001,[.raw 2 0x3f5dd7d 8 0x12802013b020b04]⟩,⟨2,0x81dbcc397365c,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12c02053c0536052e041b02180216020e0f0f]⟩,⟨2,0x7fd43f2e1830,0x121001010011,[.raw 2 0x377ddf5 19 0x53c0538052e041d0216040d0a030f0f013302]⟩,⟨2,0x36ef42e1a7e50,0x110012001111,[.raw 2 0x35f7f55 12 0x12e02070203060139020c04]⟩,⟨2,0xd3b5dc6e2e08,0x1110012000111,[.raw 2 0x15f7fd5 12 0x12e020c0207060139020304]⟩,⟨2,0xd554fa4499264,0x111001020011,[.raw 2 0x357dff5 21 0x53c0538052e041d0216040d0a030f0f012c020704]⟩,⟨2,0x88b2784bc5408,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x61275635314d0,0x110112000110,[.raw 2 0x35d7fd7 12 0x1370224020b06012f020304]⟩,⟨2,0x2cdf0d04601b8,0x110112001110,[.raw 2 0x35d7f57 12 0x1370224020b020308012f02]⟩,⟨2,0x674a66121e70,0x1010112000111,[.raw 2 0x1dd7fd5 27 0x64334b32322e192d012b012a141f141d0a17320c6415013c020304]⟩,⟨2,0x335e977ce6384,0x1010010200110,[.raw 2 0x1df7fd7 19 0x13b02053c05300528021f021d021a04120f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t985.length) := [(0x1c4275697b4160,0,18),(0x2a9df5880bdb0,0,27),(0x2c69214712dfd8,3,13),(0x1017cd4c51ff40,3,15),(0x83933d2dd6b10,3,20),(0xf849036f9a510,3,29),(0x131f5e23dce98,3,38),(0x10f220c0cd4d88,11,13),(0x15a14b8d9a7cb8,11,14),(0x4144ddce00d4d0,11,15),(0x80e75a02ff5e0,11,43),(0x72156c983598,13,22),(0x203eb18686358,14,14),(0xa13977a09f0b8,14,34),(0x163490a3896fec,14,50),(0x465d3d39a94d8,15,16),(0x6abb5135ddb48,15,24),(0x3b8a75338cf18,16,16),(0x8e1d3749d5ff8,16,22),(0x2244a752aec4,16,43),(0xf8fd00b5241d8,16,44),(0xcd89fd30ae738,16,46),(0x185381e438dd7c,16,56),(0xc183012a968b4,16,59),(0x94c0c4298b7f8,18,18),(0x40509d8278af8,18,31),(0x33978270d6bc,18,43),(0x1b334929a7fc68,18,46),(0xd038bf4be5e98,18,53),(0xb45653be7b51c,18,56),(0x118322066bd638,18,58),(0xe9c55196dd1c5,18,60),(0x86a4b12dd8668,20,22),(0x81e809e0d074,20,43),(0x1f00ebb02d33c,20,54),(0xdcf9c563bd95c,20,55),(0x55dd77f626b14,20,58),(0x20de103965f179,20,60),(0x22573c6db7a08,22,24),(0x16494613ceb88,22,27),(0x7e339b24b1ab8,22,29),(0x263ebc47b9d30,22,31),(0x2c69214712dfd8,23,34),(0x4eeae8ecc1910,24,24),(0x3fcaf8e066458,24,26),(0x784b42f995d4,24,43),(0x5a449a4bc6cbc,24,45),(0x1a1ed6f3789b70,24,56),(0x1822901085a1e9,24,60),(0xe9c6fe617a128,27,34),(0x2b827a2294a9e0,27,46),(0x1a6c4ed4a9dc84,27,58),(0x5831ca2459709,27,60),(0x6aa5756b09b28,28,36),(0xf710a033ec688,29,29),(0x33978270d6bc,29,43),(0x5c389e544b21c,29,46),(0x10e657a9f17320,29,54),(0x10ae9016c47740,29,55),(0x319b7c2a3c7288,29,56),(0xcf3ed72c4c781,29,60),(0xc79c9fcc10010,31,31),(0x112ac4e6847790,31,48),(0x3de09c57007820,32,36),(0x4a3a7ccb60cbde,36,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t985 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N985

namespace W113Vega13.C04.N987
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t987
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t987.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x223e8bb11a4dd359a32974,0x1000210101100,[.raw 2 0x1ff775f 24 0x137020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x4efac808b90b63b7bb842,0x2000110101100,[.raw 2 0x3fd775f 21 0x1370205360535052e052c021d0216060d0a030a11]⟩,⟨2,0x87576ed3590281165e826,0x1000100110200,[.raw 2 0x1fdf5ff 14 0x12d0201320130012e020902030a]⟩,⟨2,0x773a590d6446986f0218c,0x1000110201100,[.raw 2 0x1fd7f5f 31 0x13702482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117]⟩,⟨2,0x508d13be31b55bf389018,0x110110200100,[.raw 2 0x35d7fdf 37 0x1310202c53502ac32048d2f192c0b2b01270a216e1d018c160a1264100a0d07e80304bf1b]⟩,⟨2,0x2e2433971b9bafd8bd11c,0x110102100100,[.raw 2 0x35df7df 38 0x643601c83501c83401af317d2f02de2e3228082702263c201e1d0a1c141b04d81b0132020304]⟩,⟨2,0x49e07eec0c0236d497834,0x1000010200111,[.raw 2 0x1ff7fd5 16 0x1370132012e0222080135020a020906]⟩,⟨2,0x33616ec37e6c5e59f654a,0x1010010200111,[.raw 2 0x1df7fd5 14 0x1330132012e0222080135020904]⟩,⟨2,0x19154cb6e94e4fcbbe062,0x1001021011011,[.raw 2 0x1f7dd75 8 0x132020304013102]⟩,⟨2,0x5108f6db0a292ddb76a8,0x1001102110000,[.raw 2 0x1f5f5ff 18 0x13601350132020a0801320130012e020308]⟩,⟨2,0x1b97687cac280c0d5ebac,0x110101200100,[.raw 2 0x35ddfdf 40 0x643601c83501c83401af317d2f02de2e3228082702263c201e1d0a1c141b04d81b01320222020306]⟩,⟨2,0xdf8b13e52cd6df249e6e,0x1011010200111,[.raw 2 0x1d77fd5 30 0x1934019631192f7d2d012b062a3c1d3c1a01b41632153c0d04d817013502]⟩,⟨2,0x143322b01ea39f5f62dec,0x1011012000111,[.raw 2 0x1d77fd5 12 0x1330132012e020908013502]⟩,⟨2,0x3d721c68022bb4d6ea29e,0x1011210000111,[.raw 2 0x1d77fd5 17 0xa37052e041d02180216020d050d013502]⟩,⟨2,0x306f89d57336d211ae42,0x110002000111,[.raw 2 0x35fffd5 12 0x12e02013501330132020908]⟩,⟨2,0x94610c524ea75c5637f26,0x110001001211,[.raw 2 0x35fdf75 32 0x12e02030401af3101af2f02ac2d072b0c290526781b321a02ca18460d07b615]⟩,⟨2,0x64dfec5aa4b120dad048a,0x100102111000,[.raw 2 0x37df57f 12 0x1350201330132012e020908]⟩,⟨2,0x2d8c112ccb2926029a3a8,0x111001010211,[.raw 2 0x357ddf5 21 0x322e012b01260a1d0a1c0a1a0a180a0d3211013702]⟩,⟨2,0xb0cdd5a57bca54dc481e,0x111001210011,[.raw 2 0x357ddf5 31 0x482b012a24290dd62314200a1e05da1c141a0a160a1302fc0d0ea117013702]⟩,⟨2,0x401178168c7f6d64f77f2,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013702]⟩,⟨2,0x793e21622a09b37e9f092,0x2111001010011,[.raw 2 0x357ddf5 21 0x5360535052e052c021d0216060d0a030a11013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t987.length) := [(0x4f4d06bd6259f90543b0,3,38),(0x6f686f77b3f29018d08f0,3,39),(0x8f7269a590b99f1b9d6dc,3,42),(0x1d00121f01e7f927635bc,13,13),(0x1596a8df0bfe13db2f7a10,13,14),(0x7b145565c7dd6ea37fd8,13,43),(0x134703595214140827dba,13,47),(0x33e6c77e4e110c0ef9eb4,14,22),(0x30e66ce777ec6b37f5588,14,46),(0x46bb6cff81f4450e7e2ec,15,15),(0x45d43308d792d7356d1d8,15,26),(0x1952cd24732cde5495148,15,44),(0xb672171e4bc5d8720a4fa,15,46),(0xc58dc82ecb93bf83930c0,15,55),(0x3adaedc0267df4dee7d2,16,43),(0x4b59dc5256208b52a55a0,17,53),(0x51dbc94ba12eca55d505c,18,26),(0x270e3511df8ea892bd18,18,43),(0x4b8491c4d703f99c89b38,18,53),(0x481e545275001baa6d04,19,43),(0x17d9f0e4389813ff18e336,20,49),(0x7ef24a3317139a4b8a8aa,20,54),(0x465b472d9064fd05a0d80,22,22),(0x11f769d11a2ce5728e70,22,23),(0x97868f178bc418097660c,22,25),(0x124e13806d475b4b07ea8c,22,31),(0x5b7ba517e50d48842e4c,22,42),(0xfb1741e573ef4d3533f20,23,35),(0x1c0217d12b70829d872a4,24,24),(0x1c0092c54094baa30a526,24,38),(0x1a45eccc5050c128b1e42,24,39),(0x43bfe4bd58c15f293168,24,43),(0x8c8953eab41312700fe08,25,25),(0x79140585cf25bb6e17764,26,26),(0x28aa2ee26978e7ea1a48e6,26,44),(0x15414f69fce71a0871b0e,27,43),(0x244a2d2c19c090eef6d468,28,29),(0x64ffad7099321cdcee59c,28,53),(0x77b52d43521cecf749db8,29,29),(0x4710e2fca979aaccba82a0,29,40),(0x431695f094e3deabfccb4,29,43),(0x96e668a99aa0b9e0c39a0,29,49),(0x96e668a99aa0b9e0c39a0,29,54),(0x1952cd24732cde5495148,31,49),(0x6a449d9967e39292721d6,32,49),(0x35255a9ef64b5b856f45c,33,34),(0x2ed3d2f0dcd71163f60c2c,33,35),(0x4280d104595f3c54dca398,33,46),(0xb0313b3ba0516343c4220,33,48),(0xce3fb9af76b8105c050a6,33,53),(0x88664bd70ee375468a92,34,42),(0x38b3d5070baa58a885b4a,35,38),(0x37165d04af3a482cfc082,35,41),(0x43712d5e0fdd433a2c72c,35,42),(0x3be7dcfd66a16d176b645,38,46),(0x3abd424dcbaebf9091b52,38,53),(0x331282bb354c9089ddcb,38,55),(0x186dc23eaa1f0281df07e,39,40),(0x12ad644510ed574fbda3,39,43),(0x4110f3edf33af9da3f503,39,46),(0x7d927487b6939d69ff3e,39,47),(0xb98a7a8315de466d194d,39,50),(0xf084cf07ab24fe68937,40,41),(0xcd16158767d28273a0d,41,43),(0x5f87bc002891ee7f01a0b,41,46),(0x33df0ee22af4911dcb864,41,48),(0x275118637ec233a7ef53c,41,54),(0x151c3b1923dbd21abf97a,41,55),(0x21e1c266dd6aa47f2c96e,42,46),(0x37c2563d677471bab7a3,43,50),(0x3562d6fda7e062bf2142d,43,54)]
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
theorem conclusion : AffineWireTree.Solves t987 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N987

namespace W113Vega13.C04.N988
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t988
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t988.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x51e0c81e6f6b43c46,0x1000100120100,[.raw 2 0x1fdf7df 12 0x12d02013701320130020308]⟩,⟨2,0xe4649187f086daf2,0x1000110120100,[.raw 2 0x1fd77df 12 0x1320130012d060137020304]⟩,⟨2,0xaa90f52ee196e280e,0x1000110121100,[.raw 2 0x1fd775f 10 0x1320130012c06013702]⟩,⟨2,0x2cac9143c9683f8a2,0x1020110101100,[.raw 2 0x1fd775f 6 0x13302013702]⟩,⟨2,0x3ec2b23c391857ae6,0x1000100110200,[.raw 2 0x1fdf5ff 14 0x12d0201320130012e020902030a]⟩,⟨2,0x1036826cb92201a26,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201320130012e020908]⟩,⟨2,0x117bc21515e14bd8c,0x110100121100,[.raw 2 0x35df75f 10 0x1370130012c06013202]⟩,⟨2,0x7134dad80a0e1c6be,0x110110200100,[.raw 2 0x35d7fdf 37 0x1310202c53502ac32048d2f192c0b2b01270a216e1d018c160a1264100a0d07e80304bf1b]⟩,⟨2,0x2854c6dff91a763dc,0x110100120100,[.raw 2 0x35df7df 12 0x1370130012d060132020304]⟩,⟨2,0x622978fca0fecd78,0x110102100100,[.raw 2 0x35df7df 38 0x643601c83501c83401af317d2f02de2e3228082702263c201e1d0a1c141b04d81b0132020304]⟩,⟨2,0x307745deeeb50458,0x1001102111000,[.raw 2 0x1f5f57f 18 0x13601350132020a02030a01320130012e06]⟩,⟨2,0xfdc5fdeee28c840c,0x1001021011011,[.raw 2 0x1f7dd75 8 0x132020304013102]⟩,⟨2,0x2668d8f7a6da3c3b2,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,0x208fbf546c24808e4,0x101101210000,[.raw 2 0x375ddff 25 0x13701360235013201310209020d01330132012e022202030a]⟩,⟨2,0x1eadfb59404c3fef4,0x101101211000,[.raw 2 0x375dd7f 14 0x13502090401330132012e022208]⟩,⟨2,0x1dade88acb1777c10,0x110012001111,[.raw 2 0x35f7f55 18 0x1320130012e020308013601350132020a08]⟩,⟨2,0x763877368cbf6ecc,0x111011001211,[.raw 2 0x3575f75 14 0x1320130012e020902030a012d02]⟩,⟨2,0x222b304110393c3c,0x110002000111,[.raw 2 0x35fffd5 12 0x12e02013501330132020908]⟩,⟨2,0xd4dc6dd251e19d48,0x110002001111,[.raw 2 0x35fff55 14 0x12e020304013501340132020908]⟩,⟨2,0x834544c1d515f4b80,0x110001001211,[.raw 2 0x35fdf75 32 0x12e02030401af3101af2f02ac2d072b0c290526781b321a02ca18460d07b615]⟩,⟨2,0xaafc1a8a35fa3f290,0x121001010011,[.raw 2 0x377ddf5 6 0x13702013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t988.length) := [(0x1fe59bdd5b30f41a28,11,15),(0xa60327d6650e7e34,11,38),(0x1a23a9d812ba628c2,11,43),(0x3434a108350839b670,11,44),(0xdf2e1a4f40602a270,13,46),(0x52d836f4f389fc5ac,15,44),(0x812d13a97346930c4,15,46),(0x1be1203145da300f70,16,46),(0x110f49177ce31fa76c,16,48),(0x15dc5da2f12417d524,18,46),(0xa0cb8bce2ca0d29a4,19,53),(0x559b26044979779d8,20,34),(0xfbdd06a182ab4fd30,21,54),(0x3e2a0a3c13d45ff08,22,22),(0x96cb6b25c9e6b6f60,22,25),(0x2c58c003eaf05e338,22,29),(0xd95af6ab9d8e3d4b0,22,31),(0x12073eed7ce5ec2078,22,36),(0xa01296ebb91d205ec,22,50),(0xd0c47c3d4b0cb1638,22,54),(0x3a9ee7501dabd9bc8,23,34),(0x1d75ddefb25a7979e0,23,53),(0x1867e9792803714c20,24,34),(0x7b27c6596cda88c30,25,25),(0x3b7b8c1cdd4023438,25,54),(0xbd5d1eea48a2867e0,26,34),(0x496041925c8624f6c,26,44),(0xcededb54792921f7c,26,45),(0xc2bc867709aa03e18,27,53),(0x18e36f1d2c4c0c1290,28,54),(0x101e1d84f4fdc3f608,29,29),(0x265f08e59db0983070,29,34),(0xc1786631395a28fd6,29,40),(0x8b71124671e9fa1a,29,43),(0x5dd105d867b6f6bc8,29,46),(0x16a2c29de9814aa5e,29,48),(0xc223112bf754ace7c,29,53),(0x13bad1fb1b791169a0,31,35),(0x17357c2680341be574,31,40),(0xf694473c10531a1e,31,43),(0x23bd85ba3031a0652c,31,46),(0x31eddd33edb6e2ac,31,51),(0x9d49dd718ac388a98,31,52),(0xa4e85b16f752b9c28,32,54),(0xa6ddd1afee87704b4,33,46),(0x8cf60feceef910de8,33,49),(0x9b9cb71be29c89564,33,53),(0x525bd589c833af060,33,54),(0x4f86a61b8328b76e,34,43),(0x318ba04c7589cfee48,35,36),(0x10dacb7f0df1253fd4,36,48),(0xc452f1f941fd9af,37,43),(0x69c7fa280d4c1892,38,53),(0xa53ebf846a723a5,39,43),(0xd2680618fb5f13f8,39,50),(0x4cb066855dc71085c,40,40),(0x258829acf1cf3441e,41,46),(0x6ddd1b5ec875939e,41,48),(0x973cc4ed7ecef72c,41,53),(0xcb0a421e983bc5c2,41,54),(0x283558380b11e376d,43,48),(0x65e0e69a35dd52aa,43,49),(0x2d59c0a3be353656f,43,50),(0x221127c6ad99f77cf,43,53),(0x63937c4acd20de963,43,54),(0xdeb499c7b575e0c6b,44,44),(0x5b643774a2fa010eb,44,45),(0x5ec23820bcb2e27be,45,45),(0x1abab2835157130cbe,45,46),(0x2d2804e887c5b6d58e,48,51),(0x2b757c8ba217296aa0,49,51)]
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
theorem conclusion : AffineWireTree.Solves t988 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N988

namespace W113Vega13.C04.N991
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t991
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t991.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x27018ebd7540f2c3f249632,0x1000110121100,[.raw 2 0x1fd775f 27 0x1320130012c061437143605310f2f012b0e1d04120a0d140b3713]⟩,⟨2,0xe796103449f73c549dc4e0,0x1100100121100,[.raw 2 0x17df75f 35 0x12c020b047d377d36413401b4323731022b0221021f321d021b06190418141701be1b]⟩,⟨2,0x2ee6213e5a388e6905f952,0x110110001112,[.raw 2 0x35d7f57 19 0xa370a24011d011b0118011401120a0f012f02]⟩,⟨2,0x1f23ada7cdaccf00b84c1f4,0x110110201110,[.raw 2 0x35d7f57 17 0x5370a22041e021d021802100f0d012f02]⟩,⟨2,0x3199bc592d89531dd37c12e,0x1020110101100,[.raw 2 0x1fd775f 23 0x133021437143605310f2f012b0e1d04120a0d140b3713]⟩,⟨2,0x22168d494dabe872a1e2f22,0x110010001112,[.raw 2 0x35f7f57 21 0x137021934322f192c012b012a141d14170a126411]⟩,⟨2,0x39ebff6e514f4a818e1defa,0x120010001111,[.raw 2 0x37f7f55 35 0x1370202ac3603c23402c52f03c22c0129122701260a2101f01d3c170a14780d068719]⟩,⟨2,0x37f2bbad0370f5cb654ce4,0x1101011020011,[.raw 2 0x1775ff5 31 0x132020b043737373623340a30142d2d2c012b19281424121d0418060f5a19]⟩,⟨2,0x1438c1b7840a3407cd29f2e,0x111001020011,[.raw 2 0x357dff5 27 0x1437143605310f2f012b0e1d04120a0d140b371301320130012c06]⟩,⟨2,0x110c183ffce13275e4ea080,0x121001010011,[.raw 2 0x377ddf5 23 0x1437143605310f2f012b0e1d04120a0d140b3713013302]⟩,⟨2,0xe3bc7d196ff300c1f62852,0x11011020011,[.raw 2 0x3d75ff5 35 0x7d377d36413401b4323731022b0221021f321d021b06190418141701be1b012c020b04]⟩,⟨2,0x1c5152e142502579fe626de,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xd81c8b1872057dfe740b58,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x12f0205370a22041e021d021802100f0d]⟩,⟨2,0x172674d59872d2a6f4904d8,0x10100121100,[.raw 2 0x3ddf75f 31 0x3737373623340a30142d2d2c012b19281424121d0418060f5a190132020b04]⟩,⟨2,0x338eede13cd4b92992e778,0x1001001210011,[.raw 2 0x1f7ddf5 29 0x5360532282f052e052c012b0a1d0c19021604120a101e033719013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t991.length) := [(0x28608a8530203c2e6b773bc,3,38),(0x40b747b47a7dd84cca7a4,3,42),(0x130fda3b194b7e0e07f9134,11,43),(0x33950ade6a9ed5b713f4,13,13),(0x17b363a93d807a396b4790,13,39),(0x1bbd39d350c45c91e34f386,13,46),(0x71610113c47d5454ab906,13,54),(0x44d3c001ed1a40e37c768e,14,39),(0x6951b76103d482f010724,14,50),(0x2f6cf3098c17710b8f32ee0,15,55),(0xdb930ea9446d051941f950,16,16),(0x66a10fef9fd73630c81614,16,18),(0x44478b851269e0200e6b586,16,46),(0xd2049b244585a2d813fba,17,43),(0x40446cb6cd98f18413e427c,18,18),(0xdb32dde4c8be264f43b124,18,29),(0x1b223d91f964a90268e50a,18,43),(0x987f17043e2f257e5efbf2,18,45),(0x4b4389a9be128c20605a68c,18,49),(0x61b999411a8944b57dd104,19,43),(0x17c4907794d2d1c51a63202,19,49),(0xcf09c5ea829f438c40b340,20,24),(0x6ba13846c3a90c099cc7f1a,20,49),(0x645c6a5a09ad7f72b6e7588,20,55),(0x1bbb77eeca3ebb7d6913fe,21,39),(0xeafcfdaa71d237b4a2c0e0,21,50),(0x112d0fc29e008578ae6058,22,24),(0x271174c0b305cb9227ae96,22,39),(0xf4c578b244657911f28e82,22,52),(0xaf3c7efc6f55a2412dad1a,22,53),(0x2a164eaa42e3d9c003fcaec,23,25),(0x5eb6c60575f67c0a14dc05e,23,49),(0x2d14e47d0c6e401b6ecf5fc,23,54),(0x1018a42027196fcd685a000,24,24),(0x85d29e10541e628da0e1dc,24,28),(0x20aaae9a189d2ccda30a0c,24,29),(0x68e7ad479b5cf387f033c8,24,43),(0x1d906ef689927925632f158,24,54),(0x1345b1ff7cb6250fda5ab08,25,25),(0xbc8256939175f146fa37a6,25,47),(0x1b5ff75d368e7ebfda894a6,25,50),(0x771603018f751b203656f6,25,52),(0x60e130922ff0c8131a3a0aa,25,53),(0x2d08f2e70a9b63abaa467c,26,39),(0x22da7d33c04dd3b66a316ea,26,52),(0x8b44f7f74658e8eaea1e56,27,40),(0x34b811ce6bdd3c0a8d0d9be,27,54),(0x2c81ff32e948666d2ab8528,28,29),(0x6afa9c39f4e5d2f562893a,28,39),(0x47833dcda85757edb110c12,28,45),(0x4f199e14c0e7a68a7a819b0,29,29),(0x33e7f969d3c0cb6a3ec792,29,39),(0x4d3bde154e29af2b836994,29,43),(0x12cabe6ec30322f2b6dfb0,30,43),(0x35533fb38b93320bfe7d362,31,46),(0xbe567169eb12f38ae4deb1a,31,54),(0x412d61f145f408f38b01bc,32,36),(0x62b3556ee12c55208467f02,32,45),(0xb632d1442ff3be543cad6a8,33,55),(0x155605ed3c1b0b70150a6e,34,42),(0x52b869b1274a42d32f820a,36,38),(0x3b8ee3535bed82f40e2895e,36,42),(0xc6fa4be8295d17fdaedb9,38,39),(0x154e5a7e75069906b9daac3,38,44),(0x6cddc83d40b5465cec7212,38,54),(0xe308e8677f32bc5edeef5f,38,55),(0xc19900fdd393eb227dd,39,41),(0xf059f7a2183386f119783,39,43),(0x294ea29dc7cfc1ec4f283f,39,45),(0x37d569349d8bf92898f14d,39,47),(0x23e10a17a26d426e7e5c25,41,47),(0xcdcf05d5f280abeae2319b,41,54),(0x5556d887d176006c5e100d,41,55),(0x646d064bae7cb0a078c98c,42,55),(0x193fbf52bf3c0b93ed60c,43,43),(0xc91dff8dff10f837223d87,43,49),(0x204174afc7c04d1f8b731d,43,50)]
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
theorem conclusion : AffineWireTree.Solves t991 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N991

namespace W113Vega13.C04.N995
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t995
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t995.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xa7f9751,0x2010110100100,[.raw 2 0x3dd77df 6 0x13402013a02]⟩,⟨2,0x3d7f1cb,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,0xec2f15e,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0xa86ae4,0x110110201110,[.raw 2 0x35d7f57 21 0x3730012b021e0c1d021a0a190c1032033c11012f02]⟩,⟨2,0x5db0eb9,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,0x2ecc4b4,0x210110100100,[.raw 2 0x3dd77df 6 0x13102013a02]⟩,⟨2,0x1f51608,0x110120101100,[.raw 2 0x35df75f 6 0x13002013202]⟩,⟨2,0x12f616c,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c020904012e020704]⟩,⟨2,0x2f3c6c7,0x1001102111000,[.raw 2 0x1f5f57f 10 0x137020304012e020704]⟩,⟨2,0x4320ca8,0x2101001011011,[.raw 2 0x377dd75 6 0x13a02013402]⟩,⟨2,0x8a848d8,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0207040137020304]⟩,⟨2,0x21d7d79,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t995.length) := [(0xf5ddd,0,0),(0x1ebb30,0,1),(0x1eb9a0,0,2),(0x1ebb4b,0,3),(0x1ebe31,0,4),(0x1ebcaa,0,5),(0x1ebb63,0,6),(0x1eba11,0,7),(0x1ebc54,0,8),(0x1eb6c9,0,9),(0x1eba2f,0,10),(0x1ebcfd,0,11),(0x1ebc77,0,12),(0xc404bba,0,56),(0xf60fb,1,1),(0x1ebfd4,1,2),(0x1ebb4d,1,3),(0x1eb9bb,1,4),(0x1eb7b4,1,5),(0x1ebc65,1,6),(0x1eb96d,1,7),(0x1ebc4a,1,8),(0x1eb707,1,9),(0x1ebb6f,1,10),(0x1ebbd5,1,11),(0x1eb827,1,12),(0xf6110,2,2),(0x1ebb91,2,3),(0x1eb909,2,4),(0x1eb731,2,5),(0x1eb9d6,2,6),(0x1ebdcd,2,7),(0x1eb944,2,8),(0x1eb9dd,2,9),(0x1ebb2d,2,10),(0x1eba19,2,11),(0x1ebddf,2,12),(0xf5dce,3,3),(0x1ebb91,3,4),(0x1ebb2e,3,5),(0x1ebb8b,3,6),(0x1ebba3,3,7),(0x1ebae5,3,8),(0x1ebc44,3,9),(0x1ebbcd,3,10),(0x1ebbc9,3,11),(0x1ebba7,3,12),(0x1746658f,3,13),(0x1ae39b07,3,15),(0x3cef227,3,43),(0x1e7e10af,3,46),(0x3264d945,3,56),(0xf5c6c,4,4),(0x1ebe90,4,5),(0x1ebe75,4,6),(0x1ebd10,4,7),(0x1ebc95,4,8),(0x1ebff2,4,9),(0x1ebb16,4,10),(0x1eb972,4,11),(0x1eb75c,4,12),(0xf5f59,5,5),(0x1ebb2a,5,6),(0x1eba44,5,7),(0x1ebc95,5,8),(0x1ebb0c,5,9),(0x1ebb5b,5,10),(0x1ebc15,5,11),(0x1ebc5c,5,12),(0xf5e0a,6,6),(0x1eb799,6,7),(0x1ebe36,6,8),(0x1eb779,6,9),(0x1ebb56,6,10),(0x1ebd30,6,11),(0x1eb9db,6,12),(0xf6277,7,7),(0x1eb6a9,7,8),(0x1eb910,7,9),(0x1ebd2e,7,10),(0x1eb2ca,7,11),(0x1ec410,7,12),(0x7507529,7,43),(0x800b5072,7,46),(0x61e832ad,7,52),(0x1306fb44,7,53),(0xf6054,8,8),(0x1ebb15,8,9),(0x1eba77,8,10),(0x1ebb27,8,11),(0x1eb51f,8,12),(0xf5f3c,9,9),(0x1ebce8,9,10),(0x1ebfcc,9,11),(0x1ec1d2,9,12),(0xf5e7b,10,10),(0x1eba24,10,11),(0x1ebbe6,10,12),(0xf64e0,11,11),(0x1eb870,11,12),(0xc84cefd8,11,34),(0x3117d3b,11,43),(0xf607e,12,12),(0xe50f63,13,40),(0xf84278b,15,48),(0x2a98d6,16,43),(0xaf025c4,20,49),(0x38d7d24,22,49),(0x4e78becb,24,34),(0x5a8c7d88,24,36),(0x372774,24,43),(0x90e985e,24,45),(0x2161983,24,46),(0x2f150865,24,54),(0x10c61cd6,24,56),(0x7ebd61,24,57),(0x6d88da5,26,56),(0x2624d70,28,49),(0x2ac06264,29,36),(0x38d567b,29,40),(0xc21a21,29,43),(0x62871ea,29,46),(0x61cc615,29,48),(0x1cbd0545,29,49),(0x1c804c68,29,52),(0xa1abc48,29,54),(0x460ca94,29,56),(0xbccfee6,31,48),(0x153dce8d,31,49),(0x63f92c4,31,53),(0xdc21b410,34,36),(0xc16280,34,39),(0xcc35f0,34,43),(0x6f8543e2,34,48),(0xa1deba00,34,50),(0x19e220b8,34,54),(0x2be147ce,34,55),(0x3d451f65,34,56),(0x1954034,36,43),(0x4745ea10,36,46),(0x57df52fc,36,48),(0xa971d06a,36,54),(0x1caa534,37,43),(0x18d716e,39,46),(0x22b3116,40,49),(0xee056b,43,48),(0x278a034,43,53),(0x102b02f,43,56),(0x97789ed,46,53),(0x4f274276,46,56),(0x22e5734,48,53),(0x249f7733,49,51),(0x1a4ddb69,49,52),(0x351d0d30,49,53),(0x1865a33,50,52),(0xfebb51c,53,54),(0x1d2a74b9,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x36174e2,![1,0,0,0,-4,3,2,0,0,3,-3,1,-2]),(0x119977,![26,8,-11,-3,-2,8,9,25,5,-30,5,-40,-13]),(0x195311,![12,8,-6,1,-11,-15,-6,-13,13,22,40,-2,-25]),(0x1f0f2e,![12,-2,-5,-8,14,4,-1,-36,40,-22,-19,12,-13]),(0x12e44f,![9,-3,5,0,-30,2,18,16,-10,40,11,-17,-28]),(71367,![24,7,3,0,-22,4,1,11,-27,-4,-9,40,15]),(0x2c15147,![0,1,-2,0,0,0,3,-4,2,0,0,4,-4]),(0x153812,![2,-7,17,0,-3,1,-30,37,-15,2,1,-37,40]),(0xded07,![4,-40,-37,0,12,31,-2,2,1,21,3,9,13]),(0x1280767,![4,1,0,0,-4,1,1,3,-1,1,0,0,-1]),(0x50a7b,![40,14,-4,0,-38,14,14,27,-11,8,-5,2,-15]),(0x2806d,![29,4,-3,0,5,-18,-18,-8,21,-4,40,-30,-14]),(0x32434,![12,14,-16,0,5,11,11,-40,20,-15,-10,31,-30])]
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
theorem conclusion : AffineWireTree.Solves t995 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N995

namespace W113Vega13.C04.N996
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t996
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t996.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2dbd3,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,12032,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,22526,0x10110201100,[.raw 2 0x3dd7f5f 30 0x13a020304192e102b012706d2230a20141a01be1301aa1201b40d078413]⟩,⟨2,87773,0x1100100110200,[.raw 2 0x17df5ff 16 0x12d020b04013a0132012e020904030a]⟩,⟨2,21283,0x10110201110,[.raw 2 0x3dd7f57 28 0x5f3a0536022b021f141d021a121902171610028e036415012f020b04]⟩,⟨2,38897,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,51874,0x10110200100,[.raw 2 0x3dd7fdf 23 0x13a02032b4623041d061c0a1922120a10140d78035513]⟩,⟨2,14920,0x110110200100,[.raw 2 0x35d7fdf 27 0x1310219390f381936052f022b3224061d1a190a160e1278035017]⟩,⟨2,89129,0x20110100100,[.raw 2 0x3fd77df 26 0x13a0204d8390b2b01270a21781d0a1a7819781004a60304d813]⟩,⟨2,0x2fc39,0x10120101100,[.raw 2 0x3ddf75f 10 0x13a0203040132020b04]⟩,⟨2,0x1b9bb,0x1001100111200,[.raw 2 0x1f5f57f 29 0xa3a0f39053805360a2c012b041d0c180216021408122817012e020704]⟩,⟨2,0x1a95d,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0207040137020304]⟩,⟨2,43625,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0207020306013702]⟩,⟨2,12977,0x110011001211,[.raw 2 0x35f5f75 35 0x12e0207020306143a1439193805360a350531192f0a2d012b0c1d161802120211411b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t996.length) := [(10319,0,0),(20942,0,1),(21709,0,2),(21252,0,3),(21616,0,4),(21983,0,5),(20433,0,6),(21824,0,7),(20862,0,8),(21799,0,9),(20260,0,10),(21292,0,11),(22255,0,12),(10436,1,1),(21316,1,2),(21394,1,3),(21538,1,4),(21723,1,5),(20932,1,6),(21537,1,7),(21148,1,8),(21559,1,9),(20714,1,10),(21160,1,11),(21752,1,12),(10584,2,2),(21327,2,3),(20901,2,4),(20962,2,5),(21535,2,6),(21468,2,7),(21176,2,8),(21010,2,9),(21654,2,10),(21135,2,11),(21170,2,12),(10609,3,3),(21270,3,4),(21181,3,5),(21262,3,6),(21169,3,7),(21227,3,8),(21219,3,9),(21254,3,10),(21284,3,11),(21213,3,12),(47950,3,20),(0x48c2f,3,21),(0x17dba3,3,27),(33917,3,30),(0x62c0c,3,31),(26658,3,39),(43554,3,43),(10559,4,4),(20851,4,5),(21745,4,6),(20835,4,7),(21583,4,8),(20785,4,9),(21868,4,10),(21262,4,11),(20580,4,12),(0x18928e,4,36),(10298,5,5),(21906,5,6),(21065,5,7),(21428,5,8),(20518,5,9),(22159,5,10),(21256,5,11),(20507,5,12),(10342,6,6),(21173,6,7),(21253,6,8),(21868,6,9),(20410,6,10),(21313,6,11),(21734,6,12),(11070,7,7),(20712,7,8),(20852,7,9),(21335,7,10),(21279,7,11),(21786,7,12),(0xb8814,7,35),(89223,7,43),(0x1809c5,7,46),(0x2fe2f8,7,53),(0x163659,7,56),(10805,8,8),(21480,8,9),(21082,8,10),(21270,8,11),(20903,8,12),(10439,9,9),(22255,9,10),(21276,9,11),(20493,9,12),(10010,10,10),(21303,10,11),(22166,10,12),(10642,11,11),(21275,11,12),(0x3c7eb,11,15),(8599,11,17),(0x1ac32e,11,45),(0x7a055,11,56),(10533,12,12),(61261,13,24),(0x2cd84,16,48),(0x1ddbb,18,29),(0x77f2e,18,34),(32861,19,48),(59435,22,58),(37911,23,34),(2243,23,43),(26829,24,29),(0x17f264,24,34),(0xbd6a6,24,36),(5886,24,43),(0x37a44,24,45),(0xd1296,24,54),(0x1e62a,24,56),(1314,25,48),(0x2fc89,26,56),(0x1bc10,27,58),(0x22454,29,29),(0x514ca,29,34),(16073,29,43),(15472,29,44),(70108,29,54),(0x36721,29,56),(0x18773,29,57),(0x7710b,29,58),(0x2fac6,31,34),(0x60a5d,31,48),(0x2d15c,31,57),(0x4fde8,31,58),(0x145566,34,36),(7215,34,39),(0x7dfbe,34,48),(0x1feef9,35,50),(0x1fd4d6,36,40),(99168,36,43),(0xea39c,36,44),(0x81e9c,36,49),(0x15d222,36,54),(21606,37,43),(29632,39,46),(11635,39,57),(0x7206b,40,56),(19299,41,58),(21771,42,58),(24186,43,48),(46582,43,53),(53775,43,56),(0x501ad,46,53),(0x14e100,46,56),(51596,49,56),(29971,50,53),(36196,50,57),(0x28ff6,53,54),(0x9e047,54,56),(0x61cf5,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1d726,![2,0,0,0,-4,3,3,1,-1,3,-3,0,-3]),(1308,![3,13,-17,0,21,21,5,8,7,-40,-22,0,-5]),(1315,![19,4,8,0,-13,-3,-7,40,-24,-10,0,0,27]),(1090,![32,15,-14,0,-21,-29,28,-4,5,-27,40,0,-27])]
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
theorem conclusion : AffineWireTree.Solves t996 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N996

namespace W113Vega13.C04.N998
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t998
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t998.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x45d529773caa266e41dc,0x1100100110200,[.raw 2 0x17df5ff 16 0x12d020b04013a0132012e020902030a]⟩,⟨2,0x3c4fbea9cf370349ebe3c,0x20110101100,[.raw 2 0x3fd775f 23 0x13a02053805360535052e052c021d0212060d0a030f13]⟩,⟨2,0x647b6bbfea0832a55534,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13a02192e102b012706d2230a20141a01be1301aa1201b40d078413]⟩,⟨2,0x6cdb8e93f37c659b79d2,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13702012e0207020306]⟩,⟨2,0x15b75b9905c3cf0e0678,0x1001102111000,[.raw 2 0x1f5f57f 10 0x137020304012e020704]⟩,⟨2,0x113f8bcb7f0b6657f4aac,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x12d020904012e0207020306]⟩,⟨2,0xc62016717ad48827123a,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,0x23da98fdfb6d6bc158ea,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x51656723111bf45ba15a,0x10120101100,[.raw 2 0x3ddf75f 8 0x13a020132020b04]⟩,⟨2,0x1f4b5799931bb355278e,0x1101102111000,[.raw 2 0x175f57f 14 0x137020b020306013a0132012e06]⟩,⟨2,0x96703da9c3137c7e7c,0x110110201110,[.raw 2 0x35d7f57 26 0x19395030012b3222161e161d0c1a16100a0d640301a015012f02]⟩,⟨2,0x350b023d56e190ada8a2,0x110120100100,[.raw 2 0x35df7df 8 0x131020132020304]⟩,⟨2,0x3c6f47d82bdad8082884,0x1101001210011,[.raw 2 0x177ddf5 28 0x192e102b012706d2230a20141a01be1301aa1201b40d078413013a02]⟩,⟨2,0x57cb1cc5ccba26859eb0,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e020704012c020904]⟩,⟨2,0x1127f55f863cd36c65226,0x110002001111,[.raw 2 0x35fff55 10 0x12e0203040137020704]⟩,⟨2,0x404b2c07a9dec36d4f56,0x110001001211,[.raw 2 0x35fdf75 32 0x12e02030401af3101af2f02ac2d072b0c290526781b321a02ca18460d07b615]⟩,⟨2,0x38ff07e2d285bde07d8c,0x111011001211,[.raw 2 0x3575f75 12 0x12e02090207020308012d02]⟩,⟨2,0x6c92b3e73764b3f64066,0x10012000111,[.raw 2 0x3df7fd5 14 0x13a0132012e060137020b020306]⟩,⟨2,0xe97bfdc339e208e08c6,0x10012001111,[.raw 2 0x3df7f55 14 0x13a0132012e0203080137020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t998.length) := [(0x8c7abe8ab6bdf82994e80,3,33),(0x6c329eb8faad8519c0a2,3,38),(0xb4e54182cbcefbe7cb8e,3,39),(0xaac3d24f19b7a4df218a,3,42),(0x2582b954a0b62c78162f4,11,15),(0x10525a65c4c587f622350,11,26),(0xb7998aec46c8857b7d7c,11,43),(0xf3d16f003b8c64c45598,13,24),(0xbd02ae89c2d7018cc1f0,13,45),(0x878769166e174d81806a,13,46),(0x2f155c20f26ba3f36b114,13,50),(0x59a1a8819e90a8423e28,13,53),(0x22ff69ac408c47aba3528,15,34),(0x28401ad88192660401e30,15,45),(0x13a74aed6a1aa99f6d018,16,24),(0xd7dae3ff7b9d005f94c0,16,49),(0x15c40c869c0cc3ede0e18,18,18),(0xb7d44ff56e102c888408,18,29),(0x4637c0bb40ed27a916d20,18,34),(0x23b7acb9a6def3d042d84,18,54),(0x5ef8beecb288c8e751e48,18,57),(0x953070da0b09a16f01a0,20,58),(0x58111ca2dc44aa82636c,22,49),(0x36c4fd595493972358580,23,34),(0x113a9fff5833c61f22a40,23,46),(0x7cddba9a7aae9f66bf598,24,34),(0x3795c29726997dd3df74,24,43),(0x79013f0c1be09427319c,24,46),(0x11f7f679eb35ea4818c18,24,53),(0x7b7782c5998669d44cbf0,24,54),(0x395e931745b14efb19c0c,24,56),(0x1912ea10eec17f608edf8,25,57),(0xce84969a7dc6d9c9c6b8,26,48),(0xb02f2a93fd41e1a87dc0,26,53),(0xa50f4077c4e4c01e7b1c,28,57),(0x21519317ae8786ec656b4,28,58),(0x22d86079b63e7f7582f50,29,29),(0x145882a9ad74b2b98f14,29,39),(0x20f1d1173d3ebe508074,29,43),(0xa09f701a8c534cf9aac8,29,44),(0x586c6bb596da2ca41cfac,29,45),(0xa12a535c5e259cdb68e8,29,46),(0x148b49a4ed8817705f9c0,29,56),(0x20b80be3ef20ab7a1135c,29,58),(0xb49b2dddcef152944468,30,57),(0x188a5e5bc4985c2753858,30,58),(0xb114e5be3bdfe5b64d3b0,31,34),(0x686fe7657fd06c434eb18,31,46),(0x847a669519995ed29158,31,54),(0x43406eb1f3558d02a6dc,32,57),(0x39dcdf85cc25e0b717038,33,36),(0x1b88fa6c24c2efc6e7560,34,52),(0xa56e2d913de2cb639e44,34,56),(0x10fcb29fb4a1dd17b00e00,35,57),(0x68d94d44f026ae6ab5f0,36,43),(0x361573e86d10db6d82e24,36,44),(0x601e6655b6bc3f1d10004,36,54),(0xb7087894b86c015a558,39,40),(0x93f5c2026d5411a579d3,39,46),(0x728b81cd781514dbd46,39,54),(0x42e3a970920ed8afa14,43,48),(0x484ef2d1d566cc124ce2,43,53),(0x56707210393961dc1a78,43,56),(0x3fd33ade1fd5d32a82aea,44,44),(0x85cb490652d977ff68f8,46,50),(0x5558cecb2882f83d9465,46,53),(0x11baf684dbb59596800ca,46,57),(0x91270ae4b90b1b53e67fa,47,57),(0x120f504696c5581af3a1c,53,53),(0x38c64e9ac711b266bf052,53,54),(0x132bf2adcc9992699714e,54,56),(0x7f6366108fb89c983a148,57,57),(0xbc719bc02df2414189c38,57,58)]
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
theorem conclusion : AffineWireTree.Solves t998 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N998

namespace W113Vega13.C04.N999
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t999
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t999.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x26b62,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,0x22755,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x2dadf,0x2010110100100,[.raw 2 0x3dd77df 8 0x13402013a020304]⟩,⟨2,67879,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013a02]⟩,⟨2,57815,0x210110100100,[.raw 2 0x3dd77df 8 0x13102013a020304]⟩,⟨2,71597,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,16370,0x110120100100,[.raw 2 0x35df7df 8 0x131020132020304]⟩,⟨2,0x3463f,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0207040137020304]⟩,⟨2,1346,0x2101001010011,[.raw 2 0x377ddf5 6 0x13a02013302]⟩,⟨2,19036,0x2101001011011,[.raw 2 0x377dd75 8 0x13a020304013402]⟩,⟨2,26710,0x111011001211,[.raw 2 0x3575f75 12 0x12e02090207020308012d02]⟩,⟨2,13831,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13702012e0207020306]⟩,⟨2,24020,0x1001102111000,[.raw 2 0x1f5f57f 10 0x137020304012e020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t999.length) := [(14035,0,0),(28286,0,1),(28152,0,2),(28007,0,3),(27995,0,4),(27812,0,5),(27790,0,6),(27492,0,7),(28455,0,8),(27884,0,9),(28061,0,10),(27969,0,11),(27746,0,12),(14080,1,1),(27854,1,2),(27915,1,3),(28022,1,4),(27823,1,5),(28053,1,6),(27772,1,7),(28294,1,8),(28039,1,9),(28145,1,10),(27881,1,11),(27698,1,12),(13879,2,2),(27914,2,3),(28220,2,4),(28000,2,5),(28149,2,6),(28340,2,7),(27698,2,8),(27840,2,9),(28025,2,10),(28006,2,11),(28129,2,12),(14021,3,3),(28029,3,4),(28073,3,5),(27999,3,6),(28016,3,7),(28057,3,8),(28017,3,9),(28002,3,10),(27977,3,11),(28051,3,12),(0x87680,3,14),(26848,3,39),(20182,3,42),(0x14e142,3,56),(13379,4,4),(28530,4,5),(28339,4,6),(27502,4,7),(28025,4,8),(29127,4,9),(27235,4,10),(28563,4,11),(27700,4,12),(14009,5,5),(27824,5,6),(28146,5,7),(27706,5,8),(27526,5,9),(27948,5,10),(28135,5,11),(28504,5,12),(13895,6,6),(28159,6,7),(27905,6,8),(27676,6,9),(28202,6,10),(27794,6,11),(28150,6,12),(14057,7,7),(27504,7,8),(28908,7,9),(27639,7,10),(28344,7,11),(28197,7,12),(0x2fb219,7,53),(14497,8,8),(27762,8,9),(28507,8,10),(27603,8,11),(27352,8,12),(13465,9,9),(28936,9,10),(27046,9,11),(28262,9,12),(14027,10,10),(27926,10,11),(27379,10,12),(14099,11,11),(28546,11,12),(0x401bcf,11,34),(0x53b906,11,46),(14231,12,12),(9491,13,43),(0x39b03,13,44),(0x2ff66,13,53),(0x430ef,14,57),(21490,15,44),(0x1eaeb,16,24),(4655,16,43),(85283,16,48),(55185,18,29),(0x1d8b9,18,34),(0x1ac32,18,54),(0x270ac,19,57),(13442,21,57),(10254,22,48),(0x1387f6,24,34),(0x604b8,24,36),(0x4a647,24,46),(0x6dc8d,24,54),(0x46c80,24,56),(0x57f67,26,57),(73297,27,57),(0x7ce97,29,36),(0x2b8ce,29,46),(99608,29,47),(0xd47da,29,49),(0x27db3,29,51),(0x3120b,29,54),(0x388bb,29,56),(54736,30,57),(0x1d11d,31,46),(0x4a1fd,31,48),(0x1e2b9,31,54),(48756,31,57),(53814,32,57),(0x4ceaf,33,48),(0x1da6b,33,49),(25160,33,57),(0x1660d4,34,36),(17921,34,38),(42921,34,39),(0x3054a,34,48),(0x1616bf,34,50),(0x5537b,35,57),(90187,36,43),(0x133e6b,36,45),(0x73147,36,46),(0xb6140,36,48),(0x27b70,36,49),(0x259c45,36,54),(47956,37,46),(72566,39,46),(43088,44,58),(0x2cc55,45,45),(0x9c033,46,50),(0x1b268f,46,53),(0x72b84,46,57),(0xb8526,48,52),(0x7aa3d,48,53),(0x199ee7,49,51),(0x427f8,49,53),(25770,49,54),(0x107731,49,57),(0x67282,51,53),(0x2c995,53,53),(0x1d497,53,54),(0xa0d8c,54,56),(0x7bc43,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1424,![1,1,-6,0,37,-12,-11,18,-4,-40,21,-18,11]),(812,![40,-4,-33,0,-24,29,25,35,-6,-15,-4,-12,-13]),(2312,![16,15,-8,0,-4,-15,-3,-21,40,2,21,-21,-30]),(1743,![22,9,-2,0,5,15,-8,-34,14,-40,-29,31,7])]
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
theorem conclusion : AffineWireTree.Solves t999 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N999

namespace W113Vega13.C04.N1002
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1002
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1002.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,40345,0x10110201110,[.raw 2 0x3dd7f57 17 0x1938012b012732243222190b012f020b04]⟩,⟨2,94891,0x110110201110,[.raw 2 0x35d7f57 23 0x193a19381e30012b32220c1e021d021a16105513012f02]⟩,⟨2,37043,0x110112001110,[.raw 2 0x35d7f57 15 0x1938012b01273224320b190b012f02]⟩,⟨2,70857,0x2110110001110,[.raw 2 0x35d7f57 6 0x13902012f02]⟩,⟨2,211,0x1100100111200,[.raw 2 0x17df57f 13 0x12c020b041938012b012a1907]⟩,⟨2,17810,0x1000100120100,[.raw 2 0x1fdf7df 29 0x12d025f3a019138022b5a23021e021c021a2610160d640b6403019617]⟩,⟨2,0x2397a,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12c02283a28384130022b1e23061d041c0a19240d6913]⟩,⟨2,12869,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,18868,0x1000100111200,[.raw 2 0x1fdf57f 35 0x12c02048d38192e152b0126089a230a1e0a1c03b81b141a01dc0e0a0d089a0b0cf219]⟩,⟨2,71180,0x110110201100,[.raw 2 0x35d7f5f 29 0x1300205360532282f052e052c012b0a1d0c19021604120a101e033719]⟩,⟨2,0x1a8e7,0x1001102111000,[.raw 2 0x1f5f57f 10 0x137020304012e020704]⟩,⟨2,95672,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0207040137020304]⟩,⟨2,35076,0x110120100100,[.raw 2 0x35df7df 8 0x131020132020304]⟩,⟨2,37562,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13202013002]⟩,⟨2,0x1a61e,0x101201010011,[.raw 2 0x377ddf5 6 0x13a02013302]⟩,⟨2,19874,0x1001001211011,[.raw 2 0x1f7dd75 30 0x5360532282f052e052c012b0a1d0c19021604120a10018c033719013102]⟩,⟨2,38577,0x111011000211,[.raw 2 0x3575ff5 35 0x48d38192e152b0126089a230a1e0a1c03b81b141a01dc0e0a0d089a0b0cf219012c02]⟩,⟨2,46542,0x1021010000111,[.raw 2 0x1f77fd5 10 0x1350201360224020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1002.length) := [(5475,0,0),(9877,0,1),(8837,0,2),(9663,0,3),(9667,0,4),(9685,0,5),(9494,0,6),(9353,0,7),(9716,0,8),(10300,0,9),(9656,0,10),(10094,0,11),(8440,0,12),(5320,1,1),(9420,1,2),(9610,1,3),(9780,1,4),(9614,1,5),(9103,1,6),(9656,1,7),(8953,1,8),(9317,1,9),(9923,1,10),(9833,1,11),(9205,1,12),(5405,2,2),(9516,2,3),(9062,2,4),(9647,2,5),(9576,2,6),(9334,2,7),(10251,2,8),(9549,2,9),(8963,2,10),(8984,2,11),(9497,2,12),(4790,3,3),(9630,3,4),(9579,3,5),(9616,3,6),(9584,3,7),(9557,3,8),(9631,3,9),(9597,3,10),(0x53a90a,3,11),(9645,3,12),(0x350cc,3,17),(0x5bf5e,3,18),(0x15cce8,3,45),(0xbff71,3,46),(76397,3,48),(0xcd3ae,3,49),(0x24c0b,3,53),(0x11ace2,3,58),(4979,4,4),(9553,4,5),(9606,4,6),(9720,4,7),(9055,4,8),(9401,4,9),(9935,4,10),(9825,4,11),(10013,4,12),(4787,5,5),(9610,5,6),(9546,5,7),(9667,5,8),(9693,5,9),(9513,5,10),(9576,5,11),(9534,5,12),(4891,6,6),(9567,6,7),(9876,6,8),(9704,6,9),(9406,6,10),(9468,6,11),(9829,6,12),(4971,7,7),(9167,7,8),(9195,7,9),(10091,7,10),(9786,7,11),(9943,7,12),(0x43abf5,7,34),(5371,8,8),(10300,8,9),(8760,8,10),(9202,8,11),(8982,8,12),(5183,9,9),(9046,9,10),(9594,9,11),(8904,9,12),(5228,10,10),(9976,10,11),(9796,10,12),(4973,11,11),(9351,11,12),(0x54e67,11,29),(0xa490d,11,44),(0x1642c1,11,46),(0x1ab0cb,11,51),(0x16a77e,11,53),(0x1154b3,11,57),(5710,12,12),(13419,13,43),(17930,14,43),(0x9ea1b,16,56),(16704,18,44),(0x27444,18,54),(6192,20,43),(2629,21,43),(76783,23,54),(0x3734b,24,34),(328,24,43),(0x2e628,24,46),(15510,24,54),(10456,25,43),(0x20058,25,56),(1100,27,43),(63504,29,29),(0x1bb3d,29,44),(0xbcbd6,29,48),(0x4db48,29,58),(11187,30,43),(88052,31,54),(0x3c845,34,36),(81215,34,39),(0x327f9,34,48),(0xba17e,34,57),(0xe4a9c,36,46),(0x32b7c,36,54),(0x4fa00,36,56),(10098,39,46),(11312,39,54),(12014,39,56),(948,43,43),(322,43,49),(36440,43,52),(6304,43,54),(22252,43,56),(0xe0899,44,44),(0x1fefac,44,48),(0x11676a,46,48),(0x485ea,46,56),(0x126cd0,46,57),(0x16c2fe,46,58),(0x1114e4,48,57),(0x3e774,49,57),(0x6b4a3,50,53),(0xd5253,50,56),(0xd39e4,51,56),(72288,53,54),(0x198ab,53,57),(0xe45ef,54,57),(0x3aa7b,54,58),(0x123008,56,56),(0x13dd8e,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(28960,![0,2,-2,0,-4,3,3,3,-1,1,-2,-2,0]),(319,![20,-16,15,0,-17,4,6,-19,40,32,-29,-8,-35]),(892,![40,31,-24,0,6,0,-13,0,-16,8,15,21,-36]),(2302,![16,20,-17,0,25,-2,3,-29,-12,21,-40,-8,38])]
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
theorem conclusion : AffineWireTree.Solves t1002 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1002

namespace W113Vega13.C04.N1003
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1003
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1003.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x31144ebac7df4c9cd39d924,0x2110110001110,[.raw 2 0x35d7f57 6 0x13902012f02]⟩,⟨2,0x4aefb34794eb89b7b6e3a0a,0x110112001110,[.raw 2 0x35d7f57 15 0x1938012b01273224320b190b012f02]⟩,⟨2,0x13b31bfaf4fb5782892c25a,0x10110201110,[.raw 2 0x3dd7f57 17 0x1938012b012732243222190b012f020b04]⟩,⟨2,0xfa11f980b38845864a415e,0x1100100111200,[.raw 2 0x17df57f 13 0x12c020b041938012b012a1907]⟩,⟨2,0x71e56b92d0c0b981dd01e6e,0x1010010200110,[.raw 2 0x1df7fd7 13 0x193a012b012919070128020b04]⟩,⟨2,0x593d075988428b63da4555c,0x1000100120100,[.raw 2 0x1fdf7df 25 0x12d023738012b021e0c1d021a0a190a10020d6e0b3c033c15]⟩,⟨2,0x4f4aed057173adee4edd534,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12c021e3805311430012b021e0c1d021a0a190c0d3c0b3c15]⟩,⟨2,0x4140b0fdfe4895555d37072,0x120110101100,[.raw 2 0x37d775f 25 0x13002643a05363732052f022b02212c1d021612121e0c4115]⟩,⟨2,0xbea51c359fe6e3793b87da,0x1000100111200,[.raw 2 0x1fdf57f 35 0x12c02048d38192e152b0126089a230a1e0a1c03b81b141a01dc0e0a0d089a0b0cf219]⟩,⟨2,0x3144c6632321431b12bf4d8,0x1001102111000,[.raw 2 0x1f5f57f 39 0x13702030402933a02933804a63204bf3106eb2e0b2b012601f01f0a1a78190a0d08cc0b0baa19]⟩,⟨2,0x171eafa4ff131358a381eba,0x1021001010011,[.raw 2 0x1f7ddf5 25 0x643a05363732052f022b02212c1d021612121e0c4115013002]⟩,⟨2,0xd7340343e6a9df4c67d8ce,0x121101010011,[.raw 2 0x375ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013a02]⟩,⟨2,0x17ea54017a453e6104f9410,0x101101210011,[.raw 2 0x375ddf5 21 0x5311430012b021e0c1d021a0a190c121e11013a02]⟩,⟨2,0x87e1757adccaaf62cc87b6,0x1101001210001,[.raw 2 0x177ddfd 17 0x12f020b041938012b012732243222190b]⟩,⟨2,0x3f7ec44c1d919cad3f9221e,0x110012000111,[.raw 2 0x35f7fd5 39 0x2933a02933804a63204bf3106eb2e0b2b012601f01f0a1a78190a0d08cc0b0baa190137020304]⟩,⟨2,0x6f755ab8b0b5e866665c4e,0x1001001211011,[.raw 2 0x1f7dd75 27 0x2d3a05360532022b0221121d14190216161202105a033717013102]⟩,⟨2,0x4cf6ff651999cf468c23ac,0x1021010000111,[.raw 2 0x1f77fd5 10 0x1350201360224020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1003.length) := [(0x162f926d9552d7f39a0b4972,11,53),(0x3f7c848d0ac858e4759954,13,13),(0x10a2f5c0ac382453c90ca3c,13,29),(0xf98ecc844afcd0fb316580,13,34),(0x1878ddee6efb9d69cd95c8f0,13,57),(0xb768fc36260db401b381ac,15,43),(0x7a4b736cd1f6f0307a56d10,15,57),(0x6c597cfbb8ba97412c6ae8,15,58),(0x1def986474b856ff764566,16,43),(0x5715dfe155c12a2d753ac02,16,56),(0x124395db3a37884aade98cbc,16,58),(0x3ebbfeb43540836ab1877fe,17,45),(0x11bbd0ed0596b9d6cad948d8,18,18),(0x42d304a36ab0c54a8dd7de0,18,24),(0x9e8ba62037c6ab476dbfd2,18,43),(0x286fd4dc6519e148cc6faae,18,45),(0x816f7fe669838f24dd24d8,18,49),(0x7e827abc912e069c71a9d6,19,43),(0x501539731a9ef424269ab0,20,43),(0x38aba726df703b3b640d566,20,49),(0xbfaabad8701b8d45cc460f4,20,56),(0x624b2b89276b738bf7b7ffc,22,50),(0x49e71323f15e92ce90d4f4,23,43),(0xd3b0c5ff4eafd85ec78d27e,23,56),(0x21a06e4112d8cfc7825af48,24,28),(0x598107d5255ea52c81f6430,24,34),(0xa08624af66e5f34008f400,24,43),(0x92b64c2d2b0183b5e531728,24,44),(0x722b4c2ccfb17acab7a6fec,24,46),(0xa688884377181725b9cdb7e,24,48),(0xf0de990b072d3a6459d9f62,24,58),(0x1ef2f67da9262e2366ef3dc,25,25),(0x9b66b47e6f95c9cdcf92b48,25,50),(0xa8b52fe690a3ee72612fb0,26,34),(0x24200a132b37b16632cc34,26,43),(0x10609edb14388bd3a7ec908,26,56),(0x466507df3a2399d20598ff6,26,57),(0xc8d209ae4b8087382639008,26,58),(0x364a0fc3cbc6c7171b51178,28,36),(0x9b04558d0804987722f5c9c,28,49),(0x10d0d982164ea7440432425e,28,57),(0x675792f4894dd236f0b54c,29,29),(0x2e18f4fd24678b0cc78f81c,29,30),(0x42abf99be5233736a34612,29,38),(0x45a282e219b58a952bde,29,39),(0x15bbfebcf737d7453bc5116,29,54),(0x10fa7cd4f700e030cab1f8c,31,31),(0x17e73af5a1d1ba726f694ea4,31,48),(0x401fe00c6273f72b113e9d0,31,49),(0x1fc3394ff01d61c3f177d36,31,56),(0x5b802cfc6df5d219e9612f4,32,36),(0x664e0446d47e1973658cac,33,43),(0x37d664aa20d4bb44281637a,33,56),(0x398b22853b6a35db01c12e,34,38),(0x14a9b2f6629bf70803e14fc,34,39),(0x3909a66ec34a7e35b09c4ae,34,41),(0x8dc3f339761b871a3ffdfc,36,38),(0x76cf2b1d094fc31b96701,39,39),(0x247cf7b7c7bbd6450e3464,39,47),(0x2376996d0167125692371,39,49),(0xe9ecd84454f0999a0c2b47,39,58),(0x29211d4e045328c7e581ba36,40,49),(0x10d80e2e0bf0f6a875c3650,41,56),(0xf5ed585b655ee7fb5303f6,41,58),(0x3252292b0202b6e1d3db22,42,43),(0xb0da7a04c14c17ea6f3f5a,42,49),(0x16adec32cd38ad6af81f6,43,43),(0xea40eea3a42abac494f0b9,43,44),(0x29b971c0045f8ae0e856dcf,43,57),(0x2a5c82962ec91661da862097,44,48),(0x9467ab9befd3f7d87486adc,46,57),(0x9570845b812dbfc937c4e6e,48,51),(0xb50c8a86aacc53909bdf8d5,50,54),(0xb551d7870d8c7f682bfd35,54,57),(0xa4338d75baec8b7b5c768a,56,57)]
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
theorem conclusion : AffineWireTree.Solves t1003 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1003

namespace W113Vega13.C04.N1004
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1004
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1004.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,83157,0x1100100121100,[.raw 2 0x17df75f 13 0x12c020b041938012b01291907]⟩,⟨2,32031,0x1000100120100,[.raw 2 0x1fdf7df 25 0x12d023738012b021e0c1d021a0a190a10020d6e0b3c033c15]⟩,⟨2,67088,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12c020a394b385030032b021f041e221d041a1c190218280d01960b01aa19]⟩,⟨2,37763,0x1100100110200,[.raw 2 0x17df5ff 27 0x12d020b0401c838092b4b280427281f0a1c0a172816280e02ac13]⟩,⟨2,885,0x110110201100,[.raw 2 0x35d7f5f 29 0x1300205360532282f052e052c012b0a1d0c19021604120a101e033719]⟩,⟨2,0x1ba2b,0x1110110200110,[.raw 2 0x15d7fd7 23 0x531052d022b022a02291810120f020d6e110139020304]⟩,⟨2,0x1ec0a,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x133022339012b0a230a22021e0a1d0a19021204105a0b28033217]⟩,⟨2,37821,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13202013002]⟩,⟨2,51234,0x110110200100,[.raw 2 0x35d7fdf 30 0x1310205360532282f052e052c012b0a1d0c19021604120a10018c033719]⟩,⟨2,27551,0x111011020011,[.raw 2 0x3575ff5 31 0xa394b385030032b021f041e221d041a1c190218280d01960b01aa19012c02]⟩,⟨2,16610,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1370201320130012e020308]⟩,⟨2,0x1ae1c,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13702030401320130012e06]⟩,⟨2,0x26766,0x1110110000112,[.raw 2 0x15d7fd7 12 0x1350224020b060139020304]⟩,⟨2,50850,0x1001001210011,[.raw 2 0x1f7ddf5 29 0x5360532282f052e052c012b0a1d0c19021604120a101e033719013002]⟩,⟨2,9138,0x110012000111,[.raw 2 0x35f7fd5 12 0x1320130012e060137020304]⟩,⟨2,5426,0x111011000211,[.raw 2 0x3575ff5 39 0x4f13902de3804a630242b0b276e1f501c01fa1b501a1e1602ca0e01dc0d06d20b0e881b012c02]⟩,⟨2,72935,0x111011001211,[.raw 2 0x3575f75 35 0x7d3907b638262b172701e61f501c321b501a019616641201820e10e60b0af819012d02]⟩,⟨2,703,0x1011010001211,[.raw 2 0x1d77f75 17 0x1350203041939012b01263224320b190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1004.length) := [(4666,0,0),(8466,0,1),(7373,0,2),(8100,0,3),(9574,0,4),(8618,0,5),(7933,0,6),(8607,0,7),(7654,0,8),(7524,0,9),(7939,0,10),(7435,0,11),(7622,0,12),(3781,1,1),(9757,1,2),(8326,1,3),(7618,1,4),(7494,1,5),(8225,1,6),(7423,1,7),(9104,1,8),(8812,1,9),(8649,1,10),(8959,1,11),(8460,1,12),(3612,2,2),(8311,2,3),(7935,2,4),(8913,2,5),(9038,2,6),(9470,2,7),(7529,2,8),(8289,2,9),(8444,2,10),(8078,2,11),(8185,2,12),(4213,3,3),(8123,3,4),(8420,3,5),(8403,3,6),(8424,3,7),(8418,3,8),(8404,3,9),(8396,3,10),(8418,3,11),(8435,3,12),(0x7f6b3,3,13),(0x2776f,3,15),(34660,3,41),(4870,4,4),(8276,4,5),(7733,4,6),(7845,4,7),(8334,4,8),(7690,4,9),(7755,4,10),(7913,4,11),(8150,4,12),(4047,5,5),(8057,5,6),(7727,5,7),(9034,5,8),(8366,5,9),(8317,5,10),(8631,5,11),(8562,5,12),(4154,6,6),(8088,6,7),(8515,6,8),(8691,6,9),(8530,6,10),(8628,6,11),(8487,6,12),(3820,7,7),(9065,7,8),(8629,7,9),(8632,7,10),(8742,7,11),(8409,7,12),(0x201151,7,53),(3970,8,8),(7980,8,9),(8117,8,10),(7999,8,11),(8442,8,12),(4448,9,9),(8589,9,10),(8551,9,11),(8492,9,12),(4317,10,10),(8332,10,11),(8159,10,12),(4198,11,11),(8571,11,12),(0x72fa4,11,29),(0x21c29,11,43),(0x31512,11,44),(0x13eda6,11,45),(0xb573c,11,46),(4417,12,12),(0x292e8,12,43),(758,13,39),(20300,14,43),(15978,16,43),(0x3cd1a,16,53),(4624,18,43),(0x4f75e,24,34),(5776,24,43),(0x6078c,24,44),(12936,24,45),(0x6542b,24,46),(0x2aa60,24,54),(41974,24,57),(0x27e9a,29,29),(0x22b22,29,31),(0x3b000,29,36),(20376,29,43),(0x30bab,29,46),(0x771cf,29,48),(0xcec16,29,49),(0x275a4,29,56),(16677,31,43),(30956,31,46),(53780,34,39),(0x17481b,34,45),(0x451c3,34,50),(35766,34,54),(0xdcf09,34,56),(0xbdd05,35,53),(0x1c902,36,43),(0xe5eba,36,44),(0xb2f2e,36,46),(0x41ca0,36,48),(0x410da,36,53),(0x123cae,36,54),(0x140210,36,56),(0x16346e,36,57),(371,39,39),(2826,39,43),(4739,39,54),(37442,39,56),(45626,39,57),(39969,43,45),(23571,43,49),(40448,43,53),(0x33bf2,45,48),(41061,46,49),(0x11be64,48,48),(0xf6374,48,51),(0x3c3c3,49,51),(0x8cf9b,49,53),(0x1230de,50,53),(0xa1d6a,50,54),(0x19665a,50,57),(0x31a63,53,54),(0x94b0d,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(365,![21,-39,40,0,-2,-23,-14,-35,29,6,2,15,6]),(13364,![2,-1,0,0,1,2,-3,1,0,-4,-1,-3,3]),(41243,![1,0,1,0,-4,-3,1,4,-1,-1,4,1,3]),(979,![9,-23,20,0,-30,14,4,-40,34,12,2,15,-29]),(728,![28,2,-6,0,-11,-3,2,21,-13,-3,25,-21,-40]),(91365,![4,3,-3,0,1,2,1,-3,-3,4,-4,-1,0]),(37,![22,-11,2,0,26,12,-24,-8,18,-40,-19,-18,-4]),(8442,![1,3,-2,0,2,-4,2,-2,2,-1,1,3,-1])]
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
theorem conclusion : AffineWireTree.Solves t1004 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1004

namespace W113Vega13.C04.N1006
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1006
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1006.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,3405,0x1000100110200,[.raw 2 0x1fdf5ff 14 0x12d0201320130012e020902030a]⟩,⟨2,0x3353e,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201320130012e020908]⟩,⟨2,99619,0x1000010201110,[.raw 2 0x1ff7f57 26 0x137021e31372f012a01290a20161d201c0a1b0a1a0a0f018715]⟩,⟨2,0x2a499,0x1000010101120,[.raw 2 0x1ff775f 24 0x137020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x295ae,0x110110201100,[.raw 2 0x35d7f5f 32 0x1300264377d2f192c012b01270a210a20321d1e1914160a130a120a0d01c81b]⟩,⟨2,24974,0x110110201110,[.raw 2 0x35d7f57 17 0x5370a30021e041d021a02100f0d012f02]⟩,⟨2,85308,0x110011000211,[.raw 2 0x35f5ff5 12 0x1320130012e06012c020904]⟩,⟨2,90540,0x111011000211,[.raw 2 0x3575ff5 12 0x1320130012e020908012c02]⟩,⟨2,34201,0x1001100111200,[.raw 2 0x1f5f57f 12 0x12c02090401320130012e06]⟩,⟨2,18583,0x110120101100,[.raw 2 0x35df75f 6 0x13002013202]⟩,⟨2,3765,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13202013002]⟩,⟨2,86769,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1006.length) := [(1604,0,0),(2175,0,1),(1935,0,2),(2241,0,3),(1717,0,4),(2446,0,5),(2638,0,6),(2807,0,7),(2252,0,8),(1620,0,9),(2231,0,10),(1988,0,11),(1831,0,12),(0x123c6d,0,46),(1186,1,1),(2492,1,2),(2188,1,3),(2202,1,4),(2103,1,5),(1945,1,6),(2100,1,7),(2383,1,8),(2677,1,9),(2046,1,10),(2157,1,11),(2238,1,12),(1067,2,2),(2247,2,3),(2908,2,4),(1972,2,5),(2020,2,6),(2148,2,7),(2481,2,8),(1797,2,9),(2502,2,10),(1901,2,11),(2356,2,12),(1133,3,3),(2272,3,4),(2284,3,5),(2246,3,6),(2271,3,7),(2255,3,8),(2277,3,9),(2239,3,10),(2242,3,11),(2285,3,12),(0x5cc03,3,14),(0x1e76b7,3,15),(0x1c03c,3,26),(0x5fc74,3,30),(0xf1660,3,31),(74051,3,38),(12143,3,42),(0x36fc16,3,46),(0x3db2de,3,47),(88817,3,49),(0x1a0a69,3,54),(1266,4,4),(1970,4,5),(1318,4,6),(1680,4,7),(2047,4,8),(3121,4,9),(2026,4,10),(3243,4,11),(2818,4,12),(36016,4,36),(1282,5,5),(2815,5,6),(2526,5,7),(2140,5,8),(1914,5,9),(2293,5,10),(2034,5,11),(2074,5,12),(1555,6,6),(2596,6,7),(2121,6,8),(2439,6,9),(2067,6,10),(2072,6,11),(1860,6,12),(0xfa809,6,55),(1268,7,7),(2107,7,8),(2227,7,9),(2080,7,10),(2315,7,11),(2024,7,12),(0x296221,7,47),(0x2a6833,7,51),(0x19b7dd,7,53),(1308,8,8),(2927,8,9),(1987,8,10),(1750,8,11),(1951,8,12),(687,9,9),(2813,9,10),(800,9,11),(2001,9,12),(47423,9,39),(1027,10,10),(2975,10,11),(2462,10,12),(1581,11,11),(2911,11,12),(9039,11,44),(0x13a571,11,52),(1380,12,12),(0x73316,13,36),(601,13,39),(71100,13,40),(0x677b4,13,51),(81760,14,53),(42602,14,55),(0x34e72,15,44),(0x26d63,17,55),(4277,18,38),(91635,23,55),(0x5b85c,24,29),(0x4876f,24,34),(0x2c848,24,37),(0x5a406,24,51),(0x45d34,24,55),(0x48899,26,55),(49310,27,53),(0x4cb6e,29,31),(13870,29,38),(0x5bf2d,29,45),(0x215bc,29,46),(0x5b678,29,50),(0x56506,29,54),(0x3dd58,31,34),(0x2691e,31,46),(0x2b31f,31,53),(0x408a4,31,55),(41878,32,54),(11179,34,38),(0x49657,34,50),(0x2ce9b,35,36),(0x163a10,35,51),(0x126df6,35,54),(7580,36,43),(0xd48f6,36,46),(0x22e312,37,46),(4387,39,53),(5273,41,46),(4210,43,51),(10315,43,52),(26368,43,55),(0x7a213,44,48),(0xaae76,44,55),(0xc02ab,45,45),(0x128407,46,46),(0x5e9d9,46,47),(0x8936c,46,54),(0x604c1,47,47),(0xa1fd0,47,50),(0x14c8f8,48,51),(0x46cb3,48,54),(0x6c636,50,53),(0xef5fd,50,55),(66826,53,53),(0x4d676,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1000,![31,-4,-13,0,-40,19,36,21,8,2,-10,-34,-30]),(888,![7,-8,17,0,-24,6,-8,-6,-8,40,-19,24,2]),(177,![40,11,8,0,2,-19,-32,9,10,-10,-7,-1,-6]),(77,![20,-14,-10,0,-7,12,11,14,-27,-31,7,40,11])]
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
theorem conclusion : AffineWireTree.Solves t1006 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1006

namespace W113Vega13.C04.N1011
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1011
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1011.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x54bd7f107ee49cdb47e64,0x10120101100,[.raw 2 0x3ddf75f 8 0x13b020132020b04]⟩,⟨2,0x809171ae6489d41ae8d00,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13b02192e102b012706d2230a20141a01be1301aa1201b40d078413]⟩,⟨2,0xfbb8548ab8ef078dae0a8,0x10110101200,[.raw 2 0x3dd777f 29 0x13b0205370536052f412e032b0221041a18181a120611020e1e0d5519]⟩,⟨2,0x108a120bfc8444b5c8318c,0x1100210101100,[.raw 2 0x17f775f 23 0x139021e3b19331e321e2f012b0221221d021432033c13]⟩,⟨2,0x37fc243d1731e9a5eba4c,0x1101201010011,[.raw 2 0x177ddf5 21 0x19361932192c012b0127141d14120a0d4b11013b02]⟩,⟨2,0x2bafd490724a885d56a8,0x1101001210011,[.raw 2 0x177ddf5 28 0x192e102b012706d2230a20141a01be1301aa1201b40d078413013b02]⟩,⟨2,0x1487dac9aa6979ba7a672c,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,0x9e84f70a9f9924d9c678,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x12d020904012e0207020306]⟩,⟨2,0x62ee7148e6890f76ff54,0x1110010200110,[.raw 2 0x15f7fd7 8 0x138020b04012802]⟩,⟨2,0x393a3a7b4e1217c86f608,0x1020010100110,[.raw 2 0x1ff77d7 8 0x138020137020304]⟩,⟨2,0x7a8f63b4768f9305076f0,0x1020010101110,[.raw 2 0x1ff7757 8 0x138020304013702]⟩,⟨2,0x815c06331804ffa849c60,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,0x4909773d212c1661ad608,0x1101001010211,[.raw 2 0x177ddf5 29 0x5370536052f412e032b0221041a18181a120611020e1e0d5519013b02]⟩,⟨2,0x881a9d3f726f50144414,0x1110111200,[.raw 2 0x3f5757f 10 0x13a020904012e020c04]⟩,⟨2,0x157492f5f6f44d6fd6dc0,0x110111200,[.raw 2 0x3fd757f 10 0x13a02012e020c020906]⟩,⟨2,0x370c8d8a3185d264ea1e8,0x10011000211,[.raw 2 0x3df5ff5 14 0x13b0132012e06012c020b020906]⟩,⟨2,0x1b38be7021b0086d02afc,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e020704012c020904]⟩,⟨2,0x5925f9c7d936887dce954,0x110011001211,[.raw 2 0x35f5f75 12 0x12e0207020306012d020904]⟩,⟨2,0x49748a095e75e6f43a588,0x110001001211,[.raw 2 0x35fdf75 32 0x12e02030401af3101af2f02ac2d072b0c290526781b321a02ca18460d07b615]⟩,⟨2,0x5054ce28707ee6b04bfc4,0x121101011001,[.raw 2 0x375dd7d 8 0x137020304013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1011.length) := [(0x26e05eb0aa5e215fd06b88,3,14),(0x219e8b8568990e04d4ade8,3,31),(0x6ca6265e8bce48cba5680,3,38),(0xba3e4b8adc3cdb2cef2f0,3,42),(0x1c9947c9a79abc5e86a14,9,38),(0x2ec438121ac65efbaa3d4,9,39),(0xff49a936830dc93b12624,13,13),(0xec968befe22c700cb38,13,43),(0x17d336fea52304bca59e08,13,44),(0x66f0c221420710a314cc,13,53),(0x227c79b91fe63f38b8fd40,13,57),(0x28cd5c7efc056b743f400,14,14),(0x20f81fb13f174b05dde60,14,22),(0xa3e8a0829e776f75dd68,15,43),(0x3041d0531e198f1219bea0,15,44),(0xe3d38ef2f654a2125d424,18,18),(0x1a6d9575174a8866e730a,18,43),(0x35cf7709eb5eada3c63a6,19,43),(0x57dceb2cdc58e85b62ac8,19,57),(0x1f6a69babac2b83c36068,22,31),(0x237af2d9df7d92d354df34,22,50),(0x1122fb3787711e5ae4618c,22,53),(0x186f709ea9d1f32966cd9c,22,57),(0x317caf23d34a3d35500508,23,35),(0x306632fe5b213f906180,24,24),(0x61434eddb80884c7aeac8,24,28),(0x565a2e7bb32cc02ad0f0,24,43),(0x83dd8ab0ee60979a5a2f8,25,25),(0x21a91abbe3d44eb38d62b4,25,46),(0x3367009f42e06b91cb17cc,25,47),(0x162859f5ee55236ea14100,25,57),(0xd1221703833921849b08,26,44),(0x37bced4fd2b3d57af0804,26,57),(0x3f66f5ceddb354d5121a8,27,47),(0x53b98e2fec1ae5b3f4888,28,54),(0x10de1aafc92d8f2c851d24,28,55),(0xbb4d9dd0b80c9130873b8,29,29),(0x16063f3954bf2bf1695f58,29,40),(0x22d32e09a68fa2a03b2a8,29,43),(0x411c4a30f4aa71ebd73f0,29,45),(0x31d161be57fe1710cf4608,29,55),(0x15a458bc0704c0069bd34,29,59),(0x73b968acd305ef7854424,30,47),(0x2421708395f408c930a9e0,31,35),(0x4593b4a3379a5ccd7e1b34,31,46),(0x5e1d0df54a43f2757eabc,32,54),(0x29f20b8ceaa8715bf2210,34,38),(0x4efa3631f4959780495f4,34,43),(0x32465b25af8e611625714c,35,50),(0x7cc30d291c1671e5738ee4,35,54),(0x2c2d9fb560721f7648de,38,43),(0x2380b98c5a7b46f9ecbbc,38,47),(0x2ea765de5c04814f3dc2,38,53),(0x3c398d37b01fd3588d2,39,39),(0x1a05ba27f0dc6d9b7c54,39,43),(0x17ffcd9af42c26ce5e502,39,46),(0x9c2c9f91c75dd25582e,39,47),(0x11bc816dec11b4b8a670c,39,49),(0xc8883ccdb76e637465c8,39,50),(0x2ca7a851d381255146836,39,59),(0x18472d1f803c35cb6c2e92,40,40),(0x5a70f5eb520ff8cfdc3,41,43),(0xdafdb5352c1048623124,41,46),(0x888c9bcf93dd67b1d5f6,41,47),(0x25fd4f8dd54f2dc7b60c0,41,57),(0xc6fbb630e631175f6a1c,41,58),(0x1dce64a9c5aa48fef9c70,41,59),(0x354d761232e4331be76ce,42,46),(0x1404ab18f11089cf1f63a,43,45),(0x2aa64946e4ff355fd260c,43,53),(0x235e4c6111e88fdddb29b4,44,58),(0x1219b39d376b71c466d307,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1011 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1011

namespace W113Vega13.C04.N1012
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1012
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1012.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1b089,0x2010110101100,[.raw 2 0x3dd775f 6 0x13302013b02]⟩,⟨2,37185,0x1110010200110,[.raw 2 0x15f7fd7 8 0x138020b04012802]⟩,⟨2,0x22d59,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02012e02090207020308]⟩,⟨2,73398,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,22650,0x2010110100100,[.raw 2 0x3dd77df 8 0x13402013b020304]⟩,⟨2,66630,0x1020010100110,[.raw 2 0x1ff77d7 8 0x138020137020304]⟩,⟨2,67794,0x1020010101110,[.raw 2 0x1ff7757 8 0x138020304013702]⟩,⟨2,3802,0x210110100100,[.raw 2 0x3dd77df 8 0x13102013b020304]⟩,⟨2,19582,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013b02]⟩,⟨2,3266,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13b02013002]⟩,⟨2,36251,0x1201001011011,[.raw 2 0x1f7dd75 8 0x13b020304013102]⟩,⟨2,0x20ef8,0x2101001010011,[.raw 2 0x377ddf5 6 0x13b02013302]⟩,⟨2,48461,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c020904012e020704]⟩,⟨2,71799,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,828,0x110110201110,[.raw 2 0x35d7f57 21 0x3730012b021e0c1d021a0a190c1032033c11012f02]⟩,⟨2,17908,0x110120101100,[.raw 2 0x35df75f 6 0x13002013202]⟩,⟨2,33364,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e020704012c020904]⟩,⟨2,22218,0x121101011001,[.raw 2 0x375dd7d 8 0x137020304013802]⟩,⟨2,86548,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1012.length) := [(12140,0,0),(24142,0,1),(24366,0,2),(24721,0,3),(25697,0,4),(24935,0,5),(24006,0,6),(24847,0,7),(24889,0,8),(24810,0,9),(24295,0,10),(24296,0,11),(25087,0,12),(11722,1,1),(24666,1,2),(24757,1,3),(24919,1,4),(25325,1,5),(24836,1,6),(25355,1,7),(25379,1,8),(24046,1,9),(24757,1,10),(25050,1,11),(24151,1,12),(12383,2,2),(24733,2,3),(24111,2,4),(24742,2,5),(25020,2,6),(24803,2,7),(24816,2,8),(24682,2,9),(25007,2,10),(24902,2,11),(24555,2,12),(12305,3,3),(24722,3,4),(24627,3,5),(24619,3,6),(24612,3,7),(24615,3,8),(24627,3,9),(24624,3,10),(24645,3,11),(24622,3,12),(26741,3,42),(0xde8c2,3,52),(0x125f6a,3,54),(11868,4,4),(24578,4,5),(25625,4,6),(24842,4,7),(24396,4,8),(25201,4,9),(24788,4,10),(24635,4,11),(24578,4,12),(12057,5,5),(24753,5,6),(23972,5,7),(24121,5,8),(24627,5,9),(24987,5,10),(25184,5,11),(24912,5,12),(11850,6,6),(24573,6,7),(24713,6,8),(24586,6,9),(24049,6,10),(24194,6,11),(25045,6,12),(11882,7,7),(24036,7,8),(24599,7,9),(25080,7,10),(25159,7,11),(25026,7,12),(12110,8,8),(24709,8,9),(25055,8,10),(25048,8,11),(24868,8,12),(12128,9,9),(25133,9,10),(24824,9,11),(24339,9,12),(0xf366c,9,40),(12127,10,10),(23235,10,11),(24552,10,12),(12055,11,11),(24789,11,12),(12081,12,12),(3605,12,43),(0x7b235,13,57),(88240,22,53),(35386,24,29),(0x1fbf8,24,34),(90388,24,40),(1163,24,43),(3084,24,58),(0x24cfb,25,35),(0x7560e,25,46),(0x4e4a5,29,46),(82716,29,48),(0x771a2,29,49),(0x50085,29,58),(0x8432d,31,46),(0x1fa36,31,48),(39179,31,53),(200,34,39),(40126,34,43),(0x1c7614,34,46),(0xa519e,34,51),(0xb60d2,34,52),(0xfeb70,34,57),(0x12c3b0,34,58),(18427,35,39),(0x7a3a4,35,47),(0x1c424a,35,50),(0x3cd2fa,35,57),(0x1bcae,36,46),(0x951df,36,49),(18558,37,43),(1808,39,43),(16253,39,46),(22437,39,48),(573,39,49),(14849,39,53),(2159,39,58),(0x3bedf,40,46),(0x5e8e4,40,49),(52628,40,55),(16441,43,44),(2874,43,47),(35194,43,55),(45897,43,57),(39010,43,59),(0x8b1e5,44,57),(0xd3b5b,44,58),(0xc9d43,46,46),(0xc5aee,46,57),(0x52f69,47,47),(0x8ca4a,47,58),(0xad7ab,47,59),(79013,48,49),(0xa2f38,48,51),(46570,50,50),(0x4fa1d,50,56),(0x3c998,51,53),(0x11134e,51,58),(0x22d5a,52,58),(0x1fa6f,53,53),(0xa1b08,53,56),(0x5c915,56,56),(20338,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1261,![18,6,-3,0,-40,14,24,26,9,14,-18,-21,-17]),(1169,![0,8,-6,0,-1,8,6,1,-1,-14,-40,36,9]),(152,![26,-3,-9,0,37,-3,24,2,-40,0,-19,-26,3]),(350,![20,-40,-11,0,2,4,24,7,5,-23,25,26,-23]),(240,![26,40,1,0,-33,-31,25,-33,-32,6,28,26,7])]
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
theorem conclusion : AffineWireTree.Solves t1012 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1012

namespace W113Vega13.C04.N1013
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1013
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1013.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1f9e5,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x1b4a8,0x2000100110100,[.raw 2 0x3fdf5df 10 0x12d02013a0207020306]⟩,⟨2,31920,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12c02013a020704]⟩,⟨2,87320,0x1020010100110,[.raw 2 0x1ff77d7 8 0x138020137020304]⟩,⟨2,27654,0x1020010101110,[.raw 2 0x1ff7757 8 0x138020304013702]⟩,⟨2,43095,0x110110200100,[.raw 2 0x35d7fdf 28 0x1310202ac3a02ac2c0b2b01270a21781c0a1a01f01908fe0304d813]⟩,⟨2,19735,0x110120101100,[.raw 2 0x35df75f 6 0x13002013202]⟩,⟨2,43009,0x1110010200110,[.raw 2 0x15f7fd7 8 0x138020b04012802]⟩,⟨2,0x2bae6,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13202013002]⟩,⟨2,45701,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,53682,0x110110201110,[.raw 2 0x35d7f57 21 0x3730012b021e0c1d021a0a190c1032033c11012f02]⟩,⟨2,822,0x1001001210011,[.raw 2 0x1f7ddf5 32 0x5f3a052f5f2c042b02210220261c50190216021402130212020d01cd1b013002]⟩,⟨2,0x21fb6,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,87659,0x121101010001,[.raw 2 0x375ddfd 8 0x137020138020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1013.length) := [(770,0,0),(940,0,1),(1573,0,2),(2082,0,3),(2430,0,4),(2358,0,5),(1500,0,6),(1889,0,7),(2700,0,8),(1448,0,9),(2220,0,10),(2445,0,11),(1911,0,12),(795,1,1),(2807,1,2),(2047,1,3),(874,1,4),(2749,1,5),(1784,1,6),(2127,1,7),(2451,1,8),(2102,1,9),(1900,1,10),(1979,1,11),(1713,1,12),(908,2,2),(1992,2,3),(1885,2,4),(1582,2,5),(2161,2,6),(1912,2,7),(1924,2,8),(1705,2,9),(2065,2,10),(2018,2,11),(2322,2,12),(939,3,3),(2077,3,4),(1862,3,5),(1912,3,6),(1852,3,7),(1845,3,8),(1883,3,9),(1889,3,10),(1880,3,11),(1855,3,12),(19458,3,13),(0x976e4,3,14),(27859,3,16),(68744,3,22),(53001,3,31),(0x5a5eb,3,37),(0x141d83,3,54),(0x2dc5f,3,56),(322,4,4),(2985,4,5),(2282,4,6),(2915,4,7),(1743,4,8),(2508,4,9),(2300,4,10),(1643,4,11),(1649,4,12),(315,5,5),(1956,5,6),(1559,5,7),(1797,5,8),(2149,5,9),(2013,5,10),(2338,5,11),(1834,5,12),(136,6,6),(1703,6,7),(2004,6,8),(1472,6,9),(2454,6,10),(2753,6,11),(2851,6,12),(554,7,7),(1959,7,8),(1835,7,9),(1319,7,10),(1922,7,11),(2226,7,12),(0x3738c,7,53),(0xc61c7,7,58),(479,8,8),(2399,8,9),(1705,8,10),(1470,8,11),(2530,8,12),(154,9,9),(2338,9,10),(2095,9,11),(2015,9,12),(468,10,10),(1265,10,11),(1895,10,12),(57976,10,57),(492,11,11),(1758,11,12),(0x742a6,11,36),(73,12,12),(0x30754,13,36),(0x2a6de,13,57),(0x7d3b6,13,58),(2926,14,43),(17746,16,43),(0x30d02,22,35),(0x24087,23,35),(16079,24,24),(0x20c36,24,29),(0x3bf84,24,34),(34260,25,35),(0x31a3a,25,46),(945,27,43),(4768,29,43),(85845,29,45),(0x46e29,29,55),(0x5c7cd,31,35),(9075,31,43),(0x32bff,31,46),(0x21825,32,54),(5819,34,38),(0x1cb61,34,45),(0xc89ac,34,46),(43881,34,50),(0x10c315,34,52),(0x28992,34,56),(0x210f5f,34,57),(0x1ee80,35,56),(0x31a98,35,57),(0xdfc69,35,58),(0x78854,36,46),(0xc4d13,36,49),(24728,37,43),(515,39,43),(3409,39,53),(0xdda82,40,46),(0x1c2cf,40,55),(22003,43,49),(6006,43,52),(6516,43,53),(12525,43,54),(856,43,56),(59659,43,58),(0x32d4c,44,57),(0x2466d,46,46),(0x49736,46,54),(0x140a25,46,58),(0x1406ab,47,50),(0x5ad3b,48,48),(0x37401,48,51),(0x3e84e,48,53),(0x19c3e9,48,58),(0x99a8f,49,58),(0xf9c12,50,56),(0x372a8,53,56),(0x32340,53,57),(0x5957e,56,57),(0x28479,57,58),(63523,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(820,![13,-13,13,0,-40,21,33,19,-8,24,-10,-25,-27]),(7200,![0,1,-2,0,0,2,1,1,-1,-4,0,-2,1]),(566,![4,13,-17,0,-2,15,15,8,-7,-40,5,-19,10]),(885,![9,-2,5,0,-22,14,-27,7,-27,12,7,0,40]),(2102,![14,20,-8,0,-14,-27,0,32,-6,1,40,20,-16]),(1176,![40,33,-26,0,27,-38,34,-17,-35,36,-27,-19,20])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C04.N1013

namespace W113Vega13.C04.N1014
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1014
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1014.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,27147,0x110110201100,[.raw 2 0x35d7f5f 37 0x13002048d39048d2f192c152b01270a210a2001e6191416141301d21201c8100a0d08e51b]⟩,⟨2,32764,0x1000110120100,[.raw 2 0x1fd77df 14 0x1320131012c060139020b020306]⟩,⟨2,33433,0x1000100110200,[.raw 2 0x1fdf5ff 14 0x12d0201320130012e020902030a]⟩,⟨2,48080,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201320130012e020908]⟩,⟨2,95598,0x1000100120100,[.raw 2 0x1fdf7df 14 0x12d02013901320130020b02030a]⟩,⟨2,2328,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12c02013901320130020b08]⟩,⟨2,0x26fd4,0x1020110101100,[.raw 2 0x1fd775f 8 0x133020139020b04]⟩,⟨2,36883,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,19147,0x110110201110,[.raw 2 0x35d7f57 21 0x3730012b021e0c1d021a0a190c1032033c11012f02]⟩,⟨2,0x1b450,0x110110000112,[.raw 2 0x35d7fd7 12 0x1390136013006012f020304]⟩,⟨2,74245,0x1110010200110,[.raw 2 0x15f7fd7 8 0x138020b04012802]⟩,⟨2,47276,0x1021001010011,[.raw 2 0x1f7ddf5 8 0x139020c04013002]⟩,⟨2,69081,0x1001001210011,[.raw 2 0x1f7ddf5 37 0x48d39048d2f192c152b01270a210a2001e6191416141301d21201c8100a0d08e51b013002]⟩,⟨2,0x19532,0x110011000211,[.raw 2 0x35f5ff5 12 0x1320130012e06012c020904]⟩,⟨2,27979,0x110011001211,[.raw 2 0x35f5f75 14 0x1320130012e020308012d020904]⟩,⟨2,13057,0x111011001211,[.raw 2 0x3575f75 14 0x1320130012e020902030a012d02]⟩,⟨2,74589,0x121101010001,[.raw 2 0x375ddfd 8 0x137020138020304]⟩,⟨2,23267,0x111001020011,[.raw 2 0x357dff5 12 0x139020b0401320130012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1014.length) := [(8959,0,0),(16335,0,1),(16582,0,2),(16441,0,3),(17120,0,4),(16851,0,5),(16596,0,6),(16520,0,7),(15945,0,8),(16635,0,9),(16333,0,10),(16438,0,11),(17010,0,12),(8331,1,1),(16921,1,2),(16824,1,3),(16745,1,4),(16490,1,5),(16633,1,6),(16609,1,7),(17056,1,8),(16938,1,9),(16884,1,10),(16797,1,11),(16623,1,12),(8160,2,2),(16843,2,3),(16426,2,4),(17011,2,5),(16910,2,6),(17534,2,7),(16414,2,8),(16268,2,9),(17153,2,10),(16548,2,11),(16898,2,12),(8400,3,3),(16398,3,4),(16801,3,5),(16785,3,6),(16791,3,7),(16798,3,8),(16775,3,9),(16752,3,10),(16765,3,11),(16779,3,12),(0x2a097,3,14),(0xb8430,3,16),(0x68476,3,37),(31760,3,43),(0x2c4e5,3,54),(0xf18ae,3,56),(9099,4,4),(15998,4,5),(16515,4,6),(15688,4,7),(17636,4,8),(16888,4,9),(15975,4,10),(16718,4,11),(15470,4,12),(8557,5,5),(16816,5,6),(17003,5,7),(16093,5,8),(16718,5,9),(16960,5,10),(16690,5,11),(17422,5,12),(8190,6,6),(16824,6,7),(16157,6,8),(16464,6,9),(17077,6,10),(17045,6,11),(17759,6,12),(8097,7,7),(16696,7,8),(17518,7,9),(16307,7,10),(17034,7,11),(17166,7,12),(0x5b791,7,44),(0x83c8f,7,51),(0xd6fb2,7,53),(8598,8,8),(16082,8,9),(17270,8,10),(17203,8,11),(16798,8,12),(7988,9,9),(17470,9,10),(16771,9,11),(17464,9,12),(8043,10,10),(16811,10,11),(16323,10,12),(8187,11,11),(15954,11,12),(0xd7bcd,11,34),(0x19404a,11,46),(0xc7ba1,11,47),(0x1f6058,11,51),(0x6dbcf,11,57),(7918,12,12),(3368,13,43),(0x1f612,13,46),(50114,14,56),(0x1d7bd,16,46),(92874,17,46),(93013,24,36),(0x42c0f,24,45),(0x312d7,24,46),(91631,24,56),(0x782be,29,46),(0x8b665,29,49),(0x1afc0,30,46),(0x241f7,31,34),(0x2e592,31,46),(0x4258e,31,57),(42931,34,38),(12811,34,39),(49545,34,43),(79537,34,49),(95190,34,50),(0xcbc4c,35,36),(12151,35,39),(22937,35,43),(0x240bf,35,45),(0x2da26,35,52),(0x11eb94,35,54),(0x1a7ade,36,46),(58577,37,43),(11626,38,46),(5736,38,51),(155,39,39),(18104,39,46),(13410,39,48),(4931,39,57),(54775,43,46),(1783,43,47),(23296,43,51),(14700,43,53),(40638,43,54),(11071,43,56),(0x6b03d,44,49),(0x463a3,44,54),(0x4e136,45,48),(0x4b843,46,54),(0x74e55,47,50),(0x69bc7,48,52),(0x3f2d8,48,54),(0x1181cb,49,51),(0x487ca,50,53),(0x8b474,50,57),(0x2c45e,53,54),(0x42af3,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(155,![7,20,-22,0,-34,31,40,27,8,7,-25,-20,-39]),(701,![14,2,-22,0,4,8,-2,40,-35,-33,27,-13,21]),(22365,![2,-1,1,0,1,3,-1,-2,0,-4,-3,-1,0]),(1617,![11,-12,0,0,-2,0,19,10,11,12,2,-29,-40]),(2411,![23,-5,-4,0,-30,25,12,31,-40,-8,8,-16,23]),(227,![15,-40,-5,0,5,30,35,-35,10,-39,-22,16,1]),(0x26f2b,![3,0,-2,0,-1,-2,1,0,0,1,3,4,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t1014 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1014

namespace W113Vega13.C04.N1015
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1015
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1015.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x350ab,0x110120101100,[.raw 2 0x35df75f 6 0x13002013202]⟩,⟨2,24439,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13202013002]⟩,⟨2,0x38bdd,0x1000100111200,[.raw 2 0x1fdf57f 38 0x12c0201fa3801fa3502f732323102de3001fa2e052b192806270426039023321d0a1b03a91b]⟩,⟨2,0x2ad78,0x101201010011,[.raw 2 0x377ddf5 11 0x1938012b01291907013302]⟩,⟨2,98232,0x110110201110,[.raw 2 0x35d7f57 21 0x3730012b021e0c1d021a0a190c1032033c11012f02]⟩,⟨2,12192,0x1001100111200,[.raw 2 0x1f5f57f 12 0x12c02090401320130012e06]⟩,⟨2,97546,0x1001001210011,[.raw 2 0x1f7ddf5 37 0x5ee2f192c102b01270a2101961d0a1c01aa190a160a120196100a0d05bc0306a01b013002]⟩,⟨2,25256,0x101201011001,[.raw 2 0x377dd7d 11 0x138021933012b01291907]⟩,⟨2,54062,0x101101011002,[.raw 2 0x375dd7f 10 0x1380201350224022306]⟩,⟨2,63122,0x1010010100112,[.raw 2 0x1df77d7 10 0x1350224022306013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1015.length) := [(26423,0,0),(52588,0,1),(52790,0,2),(53415,0,3),(53201,0,4),(53050,0,5),(53437,0,6),(53401,0,7),(53302,0,8),(53335,0,9),(53589,0,10),(53387,0,11),(53429,0,12),(26650,1,1),(53332,1,2),(52987,1,3),(53055,1,4),(53170,1,5),(53239,1,6),(53153,1,7),(53124,1,8),(53379,1,9),(53437,1,10),(52841,1,11),(53113,1,12),(26502,2,2),(53108,2,3),(52613,2,4),(53466,2,5),(53081,2,6),(53459,2,7),(53298,2,8),(52929,2,9),(52701,2,10),(53605,2,11),(53579,2,12),(26546,3,3),(53417,3,4),(53000,3,5),(52998,3,6),(52989,3,7),(53028,3,8),(52996,3,9),(53069,3,10),(0x72857f,3,11),(52989,3,12),(0x6e972,3,13),(0x45035,3,15),(0x23300,3,38),(60220,3,43),(0x5e5a6,3,44),(0xe6a94,3,45),(0x372195,3,50),(25568,4,4),(53956,4,5),(54592,4,6),(54170,4,7),(53636,4,8),(54108,4,9),(52626,4,10),(52874,4,11),(52746,4,12),(26347,5,5),(52502,5,6),(52489,5,7),(52869,5,8),(52783,5,9),(53493,5,10),(53106,5,11),(53107,5,12),(25805,6,6),(52284,6,7),(52808,6,8),(51908,6,9),(53002,6,10),(54120,6,11),(53830,6,12),(26395,7,7),(52719,7,8),(52188,7,9),(53008,7,10),(53484,7,11),(53444,7,12),(5319,7,47),(26475,8,8),(52933,8,9),(53199,8,10),(53008,8,11),(52957,8,12),(26195,9,9),(53188,9,10),(53872,9,11),(53536,9,12),(0xa6b06,9,46),(26300,10,10),(53338,10,11),(52984,10,12),(0x18ee0f,10,50),(25813,11,11),(52062,11,12),(0x18ed47,11,46),(26159,12,12),(0x136e20,12,46),(0x6f4ff,12,48),(0xe1c65,12,49),(1740,13,43),(0x633df,13,51),(52700,14,46),(36381,15,46),(0x3fc7d,16,46),(11134,18,43),(73267,18,56),(0x53ff4,19,56),(0x6cbd9,22,35),(23190,22,43),(0xb3b9a,22,56),(3821,23,43),(1920,24,24),(0x342fc,24,45),(41964,25,43),(3871,28,43),(0x19094,28,56),(5328,29,39),(15366,29,43),(0x2fb85,29,46),(0x7c219,29,56),(76150,32,51),(0x691fa,32,52),(0x94ccc,32,56),(54470,33,46),(14410,33,56),(0x56b90,34,35),(40866,34,39),(0x23ffb,34,49),(0x11d0ff,34,56),(0x37ef82,35,36),(14482,35,39),(0x3ce157,35,47),(0x184604,35,51),(0x985a5,35,52),(0xd5a1b,35,54),(0x179e6d,36,56),(8877,38,44),(3489,38,50),(79,39,39),(2278,39,43),(10642,39,46),(19873,39,49),(6546,39,53),(80973,40,40),(0x30536,40,47),(27015,40,53),(58759,40,56),(822,41,43),(75491,43,46),(15451,43,47),(0x11dfb3,44,44),(0x20229,44,46),(0x117a0b,45,49),(0x4b166,46,54),(0x725b0,46,56),(0x363583,47,50),(0x196d4,47,53),(0x6cd70,47,55),(0x5728e,47,56),(0x3009a,50,53),(0x67a36,52,55),(0x41354,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(234,![15,23,-23,0,-38,21,-8,6,8,-9,-40,34,13]),(1062,![5,-1,4,0,-37,14,40,23,4,29,-7,-34,-26]),(105,![21,-18,18,0,13,-19,12,40,-12,-30,-29,-4,8])]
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
theorem conclusion : AffineWireTree.Solves t1015 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1015

namespace W113Vega13.C04.N1018
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1018
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1018.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,15978,0x1000110120100,[.raw 2 0x1fd77df 12 0x12d02070401330209020306]⟩,⟨2,92944,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040133020904]⟩,⟨2,7566,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x20a79,0x1001100111200,[.raw 2 0x1f5f57f 32 0x19343232322f372c022b0127161d2a180c1602110a0d6403018719012e020704]⟩,⟨2,0x1edd7,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813012e02]⟩,⟨2,0x19758,0x110100201100,[.raw 2 0x35dff5f 24 0x1320203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,81265,0x111001020011,[.raw 2 0x357dff5 10 0x133020904012c020704]⟩,⟨2,0x312d5,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,0x1c968,0x110110201110,[.raw 2 0x35d7f57 21 0x3730012b021e0c1d021a0a190c1032033c11012f02]⟩,⟨2,33543,0x110001020011,[.raw 2 0x35fdff5 24 0x13302012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,45274,0x110001021011,[.raw 2 0x35fdf75 32 0x13302030401af3101af2f02ac2d072b0c290526781b321a02ca18460d07b615]⟩,⟨2,40448,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1018.length) := [(5914,0,0),(13407,0,1),(10759,0,2),(12772,0,3),(13962,0,4),(11524,0,5),(11288,0,6),(13123,0,7),(12797,0,8),(13608,0,9),(14758,0,10),(14306,0,11),(13126,0,12),(6658,1,1),(14299,1,2),(12584,1,3),(10492,1,4),(13174,1,5),(13341,1,6),(12421,1,7),(11987,1,8),(12220,1,9),(12355,1,10),(11970,1,11),(11982,1,12),(0x7346d,1,50),(6857,2,2),(12562,2,3),(12849,2,4),(11973,2,5),(11561,2,6),(12379,2,7),(12860,2,8),(12610,2,9),(12758,2,10),(12514,2,11),(12586,2,12),(6315,3,3),(12735,3,4),(12648,3,5),(12661,3,6),(12665,3,7),(12623,3,8),(12641,3,9),(12621,3,10),(12646,3,11),(0x22f3d9,3,12),(0x11a062,3,15),(30996,3,21),(22667,3,22),(0x6b119,3,31),(0x2fc40,3,33),(0x21f864,3,45),(6050,4,4),(13820,4,5),(14415,4,6),(12674,4,7),(12708,4,8),(12056,4,9),(10877,4,10),(11952,4,11),(12722,4,12),(5935,5,5),(11616,5,6),(12830,5,7),(12864,5,8),(13016,5,9),(13299,5,10),(13461,5,11),(13155,5,12),(5714,6,6),(12707,6,7),(13055,6,8),(13115,6,9),(13600,6,10),(13523,6,11),(12927,6,12),(6231,7,7),(12769,7,8),(12813,7,9),(12670,7,10),(12364,7,11),(0x9056bf,7,12),(0x4f93d,7,22),(6296,8,8),(12336,8,9),(11850,8,10),(12603,8,11),(12965,8,12),(6264,9,9),(12671,9,10),(12478,9,11),(12538,9,12),(0x1ebb62,9,36),(27949,9,39),(47466,9,43),(6522,10,10),(12555,10,11),(12153,10,12),(10040,10,39),(5714,11,11),(11740,11,12),(0xac1a5,11,20),(70955,11,22),(0x12917c,11,36),(74705,11,43),(0x3d585,11,45),(0x16d319,11,50),(6227,12,12),(53256,12,14),(0xa9f7c,12,46),(29247,13,22),(20541,13,43),(4577,14,43),(0x7bf6a,15,50),(0x91288,16,46),(0x731dc,16,50),(3912,17,43),(4106,19,43),(7242,20,43),(0x1dd6a,20,48),(0x4459e,20,49),(4267,22,39),(0x290e1,22,46),(0x2b2d4,22,51),(0x5f0fd,23,24),(0xaf541,24,34),(0xcb916,24,36),(3586,24,39),(14311,24,43),(0x37bab,24,45),(0x87250,24,47),(0x7a92f,24,50),(0x2602f,24,52),(0x351f7,27,50),(1093,29,39),(0xa532e,29,50),(0x4b390,29,51),(0x50150,29,52),(29330,30,50),(0x21a7e,31,50),(0x4d89e,31,51),(19712,33,50),(41719,34,43),(0x28f5c0,34,51),(0x33257,35,36),(0x430e3d,36,46),(0x1677ed,36,50),(0x39ef45,36,51),(316,39,43),(14482,39,46),(63551,39,51),(274,43,43),(9430,43,45),(14997,43,49),(0x46667,44,52),(0x14aab3,47,52),(0x189be8,50,52),(0xea665,51,52),(90141,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(22118,![4,-3,2,0,-4,2,4,0,-1,-1,-3,-1,0]),(925,![37,-27,24,0,-40,25,36,0,-13,-13,-31,-12,-1]),(44760,![0,2,-2,0,-1,2,1,0,2,1,0,-3,-4]),(351,![28,17,-4,0,-35,0,-15,15,-19,14,40,12,5]),(26142,![2,-1,0,0,-1,2,1,-1,1,0,-1,-4,-3]),(1264,![24,-10,1,0,-7,18,15,-12,8,-5,-7,-40,-25]),(1024,![2,-6,8,0,-20,5,8,40,-14,-27,11,-5,6]),(806,![22,25,-18,0,-16,-8,6,-6,-12,9,40,14,-24])]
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
theorem conclusion : AffineWireTree.Solves t1018 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1018

namespace W113Vega13.C04.N1020
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1020
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1020.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xa9c84520aa53c8c0,0x1001110121100,[.raw 2 0x1f5775f 24 0x12a0229032614210a1f1e1a66180a140a12029813013302]⟩,⟨2,0x25c1f7f9ff35e2f0,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x9a7bc3bf0bda39c4,0x1200110101100,[.raw 2 0x1fd775f 8 0x135020133020904]⟩,⟨2,0xcd30528544c97ab0,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,0x10071874810a8cd0,0x110110201110,[.raw 2 0x35d7f57 19 0x53505340530021e041d021a02100f0f012f02]⟩,⟨2,0x850129771525850,0x1001100111200,[.raw 2 0x1f5f57f 10 0x12c020904012e020704]⟩,⟨2,0x10f20af9105ef0cb0,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xbbed6143eeccd250,0x110001020011,[.raw 2 0x35fdff5 24 0x13302012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1a59c5b25ee10e20,0x111001020011,[.raw 2 0x357dff5 25 0x133020904053505340533052d052c021f04180217020d0f13]⟩,⟨2,0x2bd024da630f63ac,0x1100110201100,[.raw 2 0x17d7f5f 17 0x135020534052f0220041d021902160a0d]⟩,⟨2,0x32dd970ba68ecf20,0x1101101210001,[.raw 2 0x175ddfd 21 0x5310a2f052d041b04130812020f020d1e11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1020.length) := [(0xc9523f3efd4143c0,3,16),(0x2472a31ad2918bac0,3,31),(0xe81a9d4cdd87a580,3,33),(0x339c3245134a34e0,3,41),(0xefe6756e91df560,7,39),(0xcf30d3a439cd9d6,11,43),(0x1096715c23dc5ea0,12,13),(0x132404a545da5dc40,13,13),(0x1dfcceadd23beac0,13,22),(0x28f0af9295855e62,13,43),(0x1c038276cd61fde20,13,50),(0x8425baa2f9c720f8,13,52),(0x138f79b7c096a520,14,14),(0x47be5f697ae1b380,14,22),(0xf274c0bc8d9e73a8,14,52),(0x1a50c2c0f993b97a0,15,50),(0x74b5fdc0cc52e878,15,53),(0x2171fd7d430507570,16,46),(0x1f58bc737499511c0,16,51),(0x1f821313fe743e504,16,53),(0x3aeebf5f950a0e78,17,53),(0x1e47ef19991c9fdc0,18,46),(0xbdd3da7600b0d00,20,24),(0x196170567b4009ae0,20,51),(0x2b55ca05b54e6d0e8,20,52),(0x38847d9612da3814,20,53),(0xa017a6c67540f20,22,24),(0x9a32ad49d62d6cd0,22,49),(0xde6236a6a6ffa950,22,53),(0x26419fd8b5f483b50,23,46),(0x11b4274147f9eb2c0,23,47),(0x48f137447b0b6e50,23,52),(0xe6c88533fb011940,24,24),(0x10025d7a3eece50,24,39),(0x518e0daa231c664,24,43),(0x825311810b45e70,24,45),(0x30b418dec3a60230,24,50),(0xdae50b7c002abf50,24,52),(0x43951453ceb15ca10,24,53),(0x7683ac69aaf4e8a8,25,52),(0x5cd1368f00c06428,26,53),(0x72ca32425e35ec0,27,39),(0x32019db87a28b190,27,47),(0x21e2bccc1a515c000,28,36),(0xdaa0df0b62e49d78,28,53),(0x100842a0f7ed7ed20,29,29),(0x2ffae449505fde0,29,39),(0x12bea80f92210cc6,29,43),(0x454067907fc7df470,29,50),(0x1fb2a5d1486f680f0,31,46),(0x95956c23a2dd27c0,31,47),(0xa6b838d558718c00,31,50),(0x17fd46154fb0e5450,31,51),(0xfa1488786e82efc8,31,52),(0x5d67a8a638254df0,33,46),(0x11e0957926579fa0,33,50),(0xbb424feee82ceb40,33,51),(0xe2cc5467467e41ac,33,53),(0x953d634224183fc,34,43),(0x60eac902b4ea7b1e0,35,36),(0x2fc1b95cd859ae,39,43),(0xf6b77ba956af148,39,49),(0x19a077c89b789980,39,53),(0x18380458c4366188,41,50),(0x36a6a8d9f1b753a8,42,46),(0x259333a8712a14c,42,52),(0xa6f17a0669a68d8,42,53),(0x1a3f9fe6bf56a5b,43,43),(0x223f0f222570686,43,45),(0x103a76ed9554d,43,47),(0x6f702a455bcd28f,43,49),(0x4c273868f7c085e4,43,50),(0x1d826bd7565320f8,43,51),(0xe3589ec2b516fa5,43,53),(0x28015da785be8ffd0,44,46),(0x7e39bc86cbb8b82c,45,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 87
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C04.N1020

namespace W113Vega13.C04.N1021
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1021.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1778035c33bf,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040135020b04]⟩,⟨2,0xb8aadaa39d8,0x1100110121100,[.raw 2 0x17d775f 10 0x12c020b020706013502]⟩,⟨2,0x1b49849a579d,0x1120110101100,[.raw 2 0x17d775f 8 0x130020c04013502]⟩,⟨2,0x12dd5e9c8ac6,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813012e02]⟩,⟨2,0x26630c46cddd,0x1001100111200,[.raw 2 0x1f5f57f 27 0x193519320a2c012b141802140c12020e020d1e0c3715012e020704]⟩,⟨2,0xee8635272c7,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,0x4782574bc361,0x110110201110,[.raw 2 0x35d7f57 29 0x32343730012b0a1f021e161d021a0a190a180a121610320b6e19012f02]⟩,⟨2,0x2e1160831d1a,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x83310ef398b,0x110011000211,[.raw 2 0x35f5ff5 27 0x12e020704193519320a2c012b141802140c12020e020d1e0c3715]⟩,⟨2,0x1b20f84af82e,0x111001020011,[.raw 2 0x357dff5 10 0x135020b04012c020704]⟩,⟨2,0x4682def4ca2,0x111011000211,[.raw 2 0x3575ff5 10 0x12e0209020706012c02]⟩,⟨2,0xc9b3ede862d,0x1101101210001,[.raw 2 0x175ddfd 21 0x5310a2f052d041b04130812020f020d1e11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1021.length) := [(0x1e24efd6e55a2,3,13),(0x21d6ab0a251e,3,14),(0xbe95ede25c4c,3,15),(0x8be55e7dabde,3,16),(0x73bd00cb8d70,3,18),(0x4a0d2c18ba90,3,23),(0x1af71b8f4045e,3,24),(0x109314943f056,3,31),(0x13b302ba45dc,3,42),(0x29cb2fc19372,3,48),(0xd7ecc23d45f0,7,20),(0x11b9b35c6619,9,43),(0x876de6a5bf83e,11,12),(0x2338c86905040,11,36),(0x1e86b9cd5c0e,11,43),(0x81c0d66f57c5,11,44),(0xb882f4531b07,11,53),(0x99197cc4adf4,12,24),(0x3cf1bf57ba00,12,31),(0x475609598b92,13,16),(0x19367dbd0c5a,13,22),(0xd7c736be14c,14,16),(0x4f20a7f5665,16,43),(0x1211d452ba4d8,16,46),(0x11444a7723c23,16,50),(0x987967eaecdb,16,52),(0xaec93f0faf2,18,18),(0x13337ba8c61a,18,29),(0x2f2267d4d83,18,43),(0x10a097df9a047,18,50),(0x848fb3b23a2d,18,51),(0x3d4fbf1b30e,20,24),(0x27c21aba4236,20,49),(0x69231e7a5a17,20,51),(0x489fc628641f,20,52),(0x5734cf8f9a2,22,31),(0x14b9895efb4e,23,24),(0x12c65013dd18a,24,34),(0x66290e942d28,24,36),(0x6020525138d,24,39),(0xc71b5be697d9,24,44),(0xc063bbbd0e7c,24,50),(0x7be5eb44d52,26,36),(0x275ce89b4e1,27,43),(0x105280174d31,27,52),(0x36d2af3d47fe,29,29),(0x28572f94e09,29,39),(0x2f2267d4d83,29,43),(0x10a097df9a047,29,50),(0x8b87b27f5d,31,39),(0x18492d93cfa4,31,46),(0x277408a45b2f,31,47),(0xfde4e72fb875,31,50),(0x11e3b7ebff3af,31,51),(0x1a4af65e77a1,31,52),(0xb7abba2bdc52,35,36),(0xc63caba155,36,38),(0xf0f329865129,36,46),(0x1e8d6221576a,36,47),(0xec86e410b910,36,50),(0x18af61a9f7035,36,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x358870798320,![4,-2,1,0,-4,1,4,1,0,-1,-2,-2,1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t1021 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1021

namespace W113Vega13.C04.N1023
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1023
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1023.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3bc73,0x110102001110,[.raw 2 0x35dff57 10 0x134020a04012f020704]⟩,⟨2,0x38dec,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,41516,0x110110201110,[.raw 2 0x35d7f57 21 0x3730012b021e0c1d021a0a190c1032033c11012f02]⟩,⟨2,34902,0x1001110101200,[.raw 2 0x1f5777f 8 0x13302012e020404]⟩,⟨2,0x4e62e,0x110100201100,[.raw 2 0x35dff5f 24 0x1320203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,57729,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,66991,0x110001010211,[.raw 2 0x35fddf5 8 0x12e020404013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1023.length) := [(5036,0,0),(10799,0,1),(11111,0,2),(0x17be6f,0,3),(11199,0,4),(10916,0,5),(10423,0,6),(10117,0,7),(10259,0,8),(11086,0,9),(0xece4d,0,10),(10835,0,11),(11325,0,12),(0x7632e,0,13),(0xa9a92,0,50),(5548,1,1),(11091,1,2),(10843,1,3),(10906,1,4),(10600,1,5),(10714,1,6),(10559,1,7),(10532,1,8),(10613,1,9),(10904,1,10),(10822,1,11),(10743,1,12),(5542,2,2),(10802,2,3),(10506,2,4),(10483,2,5),(10915,2,6),(10866,2,7),(10653,2,8),(10741,2,9),(10935,2,10),(10750,2,11),(10571,2,12),(5402,3,3),(10669,3,4),(10746,3,5),(10887,3,6),(10845,3,7),(10666,3,8),(10736,3,9),(10875,3,10),(10898,3,11),(0x76def3,3,12),(0x1ae13f,3,13),(0x44d5e,3,15),(0x2b724,3,22),(0x13ef4c,3,24),(0x8c117,3,31),(0xab8d4,3,33),(24033,3,43),(0x185a61,3,44),(0x779fad,3,50),(0x144ae2,3,52),(5378,4,4),(11057,4,5),(10887,4,6),(10936,4,7),(10955,4,8),(10350,4,9),(10680,4,10),(10642,4,11),(10401,4,12),(5357,5,5),(10866,5,6),(11195,5,7),(11220,5,8),(10318,5,9),(10974,5,10),(10973,5,11),(10604,5,12),(5346,6,6),(10539,6,7),(10499,6,8),(10928,6,9),(10858,6,10),(10832,6,11),(11101,6,12),(5097,7,7),(10432,7,8),(11512,7,9),(10379,7,10),(10710,7,11),(0x94f2f,7,12),(0xf8f8a,7,22),(0x20467f,7,36),(0x2b2d58,7,52),(5373,8,8),(11517,8,9),(10402,8,10),(10670,8,11),(11278,8,12),(5608,9,9),(10991,9,10),(10987,9,11),(10546,9,12),(0x515b7,9,52),(5258,10,10),(10586,10,11),(10973,10,12),(5332,11,11),(10848,11,12),(60380,11,20),(3241,11,43),(52628,11,44),(5174,12,12),(0x5ea15,12,24),(0x97ca2,12,35),(0x32ad41,12,46),(0x2481be,12,48),(18197,13,43),(55926,13,44),(0x404a1,13,46),(0x13e89b,13,50),(0x2fa90,13,51),(0x2d93d,14,50),(0x1cf7c,15,29),(33449,16,24),(0x49873,16,46),(80899,18,29),(5907,20,24),(0x28acd,22,24),(62110,22,35),(0xcfeff,22,46),(82060,22,52),(0x233ee,23,29),(0xcc6a6,24,34),(0x2ab0a9,24,36),(9824,24,43),(0x13bfce,24,50),(0xb262f,24,52),(0x395dd,29,31),(14496,29,33),(0x24361,29,36),(0x3ce51,29,44),(0x2e2c7,29,45),(0xab24a,29,46),(0x389f8,29,48),(0x5c35d,29,50),(77054,29,52),(0xbf456,31,50),(0x112f44,34,46),(0x5f507,34,47),(0x55fdc4,35,36),(39537,35,43),(74121,35,45),(0x13688b,35,51),(0x5dbd9,35,52),(0x45ab52,36,46),(18838,40,52),(3364,43,47),(28536,43,50),(0x14e42a,46,50),(0x2bb638,46,52),(5051,48,52),(0x37431a,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(816,![7,7,-17,0,30,21,-2,-15,-6,-40,-16,-1,-6]),(425,![12,-10,-14,0,7,-11,5,34,40,-12,5,-3,-19]),(64381,![1,1,-2,-1,-4,3,2,0,0,2,-2,-2,-3]),(1003,![9,-7,-13,-5,19,14,15,-10,2,-40,-9,-18,-5]),(287,![7,-25,-26,7,-15,-5,20,40,19,-13,15,24,5]),(404,![20,22,18,8,-27,-13,18,-7,-40,-27,21,15,-5]),(1211,![2,19,15,0,-34,6,-14,10,-10,40,8,-16,-17]),(29256,![3,1,-1,0,-1,3,2,-2,-1,-2,-4,-3,-2]),(545,![35,12,-10,-2,-6,27,17,-21,-5,-17,-40,-35,-18]),(49957,![4,0,-1,0,-4,-2,3,4,0,-3,3,2,-2]),(143,![40,5,-9,1,-37,-18,29,36,2,-33,27,23,-22])]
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
theorem conclusion : AffineWireTree.Solves t1023 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1023

namespace W113Vega13.C04.N1028
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1028
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1028.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4bd518ebf86af4faa,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201360131012e020908]⟩,⟨2,0x67d24c9a148c29358,0x20110101100,[.raw 2 0x3fd775f 35 0x1380201963602ac3201962f192e322c062b0127461d0a160a1201960d01fa0c02de19]⟩,⟨2,0xadde47f94dbb5c40,0x10110201100,[.raw 2 0x3dd7f5f 34 0x138023237192e1a2b012708fe230a20141c14191416028e1301fa1202840d0a9419]⟩,⟨2,0x2dd05a55b80b8250c,0x110110201110,[.raw 2 0x35d7f57 21 0x19363730012b32220c1e0c1d021a0c105511012f02]⟩,⟨2,0x115462e5704b3ec60,0x110110200110,[.raw 2 0x35d7fd7 15 0x1930012b0129190701360132012f06]⟩,⟨2,0x15f07cb679f8687bc,0x1001110101200,[.raw 2 0x1f5777f 29 0x13302143819370534142f232e012b0c2102200a1d021902180a0d3c19]⟩,⟨2,0x213157b126bf3a728,0x1001100110200,[.raw 2 0x1f5f5ff 35 0x193464337d327d2f01962d062b01273c1d46180a120a0e280d02ac1901360130012e06]⟩,⟨2,0xa91d4f8c4437a5aa,0x1001100111200,[.raw 2 0x1f5f57f 12 0x12c02090401360131012e06]⟩,⟨2,0xbcc3577470298d00,0x111011000211,[.raw 2 0x3575ff5 12 0x1360131012e020908012c02]⟩,⟨2,0x5bcfcf6c6d40a32e,0x11101020011,[.raw 2 0x3d5dff5 31 0x7338783678350534732f052b0221022001941d04170215021401fa19013702]⟩,⟨2,0x8727f3eff7ec813e,0x1101001210011,[.raw 2 0x177ddf5 34 0x3237192e1a2b012708fe230a20141c14191416028e1301fa1202840d0a9419013802]⟩,⟨2,0x5b4260c19073c9a4,0x1100010121100,[.raw 2 0x17f775f 31 0x137027338783678350534732f052b0221022001941d04170215021401fa19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1028.length) := [(0x47965cad4b652b0,0,39),(0x1425d608df7e88d2b0,3,31),(0x35bed47a7841f616,3,41),(0x3b54d9f9e073179172,9,51),(0x27ec024eed9db6acc,11,43),(0x7692a772788cc96a8,13,13),(0x97b387a219cacb80,13,43),(0x200bfd2a01acf1026,13,52),(0x394b1c03ddb3dd4c,13,54),(0x1a9f5e36bda65efa9e,15,50),(0x1cbac9462f5554b882,15,54),(0x1a1a20606582d266c,16,29),(0x9d4db9ce5897de90,16,43),(0x537a72f02f911806e,16,50),(0xc4922c63873bcf6da,16,55),(0xf96b7a2e986c60c26,16,56),(0x3892b0e49177730,18,40),(0x28f359c0eb24e484,18,50),(0x2618da66d9f8b46ac,22,31),(0x35b0c581f88be040,22,51),(0x2582aeb5f06cf0dc,23,56),(0x8d22831e280591eaa,24,44),(0x1558461cbb88fc0b2,24,47),(0xa6f255f5579c51a8,25,31),(0x11e5972b52d94ac0,25,34),(0xba5529c0d891c53f0,25,40),(0x895f7730e3dc26e2,25,43),(0x8327cbb0b53672ba6,25,49),(0x46f991bf9805449ce,25,55),(0x8cacc19987d056ef4,25,56),(0x15d58e7d2fb2d992f6,27,50),(0xf0b04aa230a2da078,28,36),(0x3047f54972ac63c38,29,29),(0x17299a2d8908299c14,29,36),(0x111c0cfb9cd9e086,29,39),(0x485af3531b1337d2,29,43),(0x1256fbd5c8b5c63a96,29,44),(0x1445bcb721b071aed6,29,50),(0x4ee12d95a913c289e,29,51),(0x179601d241d74d09a,30,50),(0x5feafa2d46209dc0,30,56),(0xd3aaa7656fcb66190,31,35),(0x39049d7730ed7bbe,31,39),(0x545746bd343d5ebfc,31,46),(0x55a720cdc8275afac,31,47),(0x34fb6603cd0d89b7e,31,54),(0x13011a1773d42b088,33,54),(0xdfb5e19d8b9c2660,34,34),(0x2b5944b9085696d8,34,43),(0x44fe3fc0d2aa58cb2,34,48),(0xdfb5e19d8b9c2660,34,49),(0x17c4ecc58a0897470,34,55),(0x3bf172e49b8804df82,35,51),(0x10ba35a00ff8e21b4,36,40),(0x6216716621ec3b1416,36,46),(0x3047b51b96b1e07c62,36,55),(0x10bc2e2da98627c,39,43),(0x88e99ba42e0d6f282,40,40),(0x13e328840bc29b51b,40,51),(0x1264e70cf087046,41,43),(0x5341118bfffb51db,41,50),(0xf7af78e4cfe0fe0,41,56),(0xc2302043872ecc72,42,54),(0x5a36f6f8e10f10e2,43,54),(0xb66b9860c439dc5,43,55),(0xda52d049366b628d9,44,44),(0x8945b3fac72917cd2,44,45),(0x90bdcef587e8709c6,44,55),(0x215bd753da9d04211,45,54),(0x1b1c7e01b129c8a910,45,56),(0x15445e143d404942cb,46,46),(0x2fafbc947ee078c31b,46,51),(0x1111df9bf40b6cdcf,46,53),(0x1053f28e84ff54e16f,47,51),(0x1d9a329420ee7ccc1a,47,55),(0xe8ef61accd15c13d,48,50),(0x1dfa5552e7bd89f688,50,55),(0x1adf2d79d7f964498,52,53),(0x8f3949ea556e539b,53,56),(0x1155476c276755b033,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1028 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1028

namespace W113Vega13.C04.N1029
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1029
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1029.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,80297,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013802]⟩,⟨2,0x40faa,0x210110101100,[.raw 2 0x3dd775f 6 0x13002013802]⟩,⟨2,0x4337e,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201360131012e020908]⟩,⟨2,66118,0x110110200110,[.raw 2 0x35d7fd7 15 0x1930012b0129190701360132012f06]⟩,⟨2,27519,0x110120100100,[.raw 2 0x35df7df 6 0x13102013602]⟩,⟨2,0x28731,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,8610,0x1001110101200,[.raw 2 0x1f5777f 31 0x13302193714361934372e0a2d012b04210a20041f0e1d02190218020d461b]⟩,⟨2,65197,0x2101001010011,[.raw 2 0x377ddf5 6 0x13802013502]⟩,⟨2,35708,0x110100200110,[.raw 2 0x35dffd7 15 0x1932012b0129190701360130012f06]⟩,⟨2,9390,0x110001010211,[.raw 2 0x35fddf5 31 0x193714361934372e0a2d012b04210a20041f0e1d02190218020d461b013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1029.length) := [(8023,0,0),(16274,0,1),(16553,0,2),(16226,0,3),(16616,0,4),(15631,0,5),(16302,0,6),(15950,0,7),(16699,0,8),(16804,0,9),(16812,0,10),(16853,0,11),(17043,0,12),(21290,0,39),(8098,1,1),(16123,1,2),(16997,1,3),(17322,1,4),(16067,1,5),(16032,1,6),(16574,1,7),(16265,1,8),(16416,1,9),(16482,1,10),(16211,1,11),(16345,1,12),(8032,2,2),(17010,2,3),(16930,2,4),(16600,2,5),(16648,2,6),(16256,2,7),(16173,2,8),(16245,2,9),(15902,2,10),(16167,2,11),(15975,2,12),(8082,3,3),(16093,3,4),(16388,3,5),(16267,3,6),(16338,3,7),(16355,3,8),(16319,3,9),(16316,3,10),(16292,3,11),(16365,3,12),(4453,3,20),(7442,4,4),(16671,4,5),(16855,4,6),(16860,4,7),(16059,4,8),(16326,4,9),(16453,4,10),(16690,4,11),(15829,4,12),(7381,5,5),(15692,5,6),(16404,5,7),(16706,5,8),(17288,5,9),(17914,5,10),(17141,5,11),(18030,5,12),(8140,6,6),(15625,6,7),(16528,6,8),(16639,6,9),(16716,6,10),(16559,6,11),(17270,6,12),(8806,7,7),(17103,7,8),(16633,7,9),(17069,7,10),(16048,7,11),(16333,7,12),(0x11f847,7,53),(8345,8,8),(16511,8,9),(16746,8,10),(16243,8,11),(16233,8,12),(0x12b22e,8,54),(8051,9,9),(16093,9,10),(16070,9,11),(15974,9,12),(7746,10,10),(15831,10,11),(15308,10,12),(8192,11,11),(16383,11,12),(7862,12,12),(0x2c416f,12,54),(6648,14,43),(0x4e069,15,50),(0x2d92c,15,54),(16576,16,43),(0x58672,16,50),(65314,16,54),(964,18,43),(0x385db,19,50),(24634,20,24),(22646,20,40),(0x265e3,20,48),(16138,22,29),(11270,22,43),(0x37d59,24,25),(0x452eb,24,34),(0x8108e,24,36),(8870,24,39),(0x1687ca,24,50),(53223,24,53),(0x79be1,24,54),(34118,26,50),(0xcfcba,27,50),(0x3a9da,27,54),(0x2f9ff,29,29),(0x16f41f,29,36),(1579,29,39),(0xd5ec2,29,46),(0x91091,29,50),(0xc5aa5,29,51),(0x86b02,29,54),(59571,29,56),(97776,30,54),(0x17d733,31,35),(4904,31,39),(3710,31,43),(0x52e45,31,46),(37340,31,47),(84935,31,54),(0x7efde,33,50),(0x65d01,33,54),(0x27a6c,34,35),(2862,34,38),(0x6b395,34,40),(9575,34,43),(0xd2d9e,34,55),(0x53f96,35,51),(0x1103a8,36,40),(1078,36,43),(0x4379a3,36,46),(0x343794,36,50),(0x11d156,36,52),(0xde8f0,36,54),(0xa4f8e,36,55),(27798,37,43),(11789,39,49),(0xcded6,40,51),(45660,41,50),(282,42,43),(547,43,46),(32767,43,51),(14015,43,56),(0x12e7e9,46,51),(0xe2ca5,46,56),(0xcb348,48,53),(0x5afdb,50,54),(0x57dda,51,52),(0x51dd1,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(47935,![0,1,-1,0,-3,4,3,1,0,0,-4,1,-3]),(214,![1,10,-14,0,-33,40,29,13,-3,5,-36,6,-33]),(50376,![1,-1,1,0,-3,-1,0,0,-1,4,1,1,1]),(91,![17,-22,8,0,-4,-8,30,-40,5,-2,-9,-15,2]),(928,![3,-8,0,0,5,4,10,-40,-17,-7,-25,20,19]),(704,![11,-8,-1,0,19,24,-1,-13,7,-16,-10,-40,-13]),(841,![23,2,-8,0,-3,40,14,3,-5,-22,-27,-14,-29]),(4556,![19,5,2,0,-40,-4,11,23,-13,3,26,4,-5]),(2265,![12,-2,-1,0,-5,0,16,-40,-28,8,-5,26,5])]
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
theorem conclusion : AffineWireTree.Solves t1029 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1029

namespace W113Vega13.C04.N1030
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1030
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1030.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,28424,0x110110201100,[.raw 2 0x35d7f5f 27 0x1300205370f36282f052c012b1423081d021c061902120a103217]⟩,⟨2,0x4039e,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12c0201360131012e020908]⟩,⟨2,81144,0x110100201100,[.raw 2 0x35dff5f 24 0x1320203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,77520,0x110011000211,[.raw 2 0x35f5ff5 33 0x1360131012e06193719364b32192f232c022b041d221804160a120411140d5f19]⟩,⟨2,0x1fff1,0x110110201110,[.raw 2 0x35d7f57 21 0x19363730012b32220c1e0c1d021a0c105511012f02]⟩,⟨2,15829,0x111201000011,[.raw 2 0x357dff5 12 0x137020b0401360130012d06]⟩,⟨2,75412,0x110110200100,[.raw 2 0x35d7fdf 27 0x13102143741361432192f142c012b5023081d021c08120a104117]⟩,⟨2,38686,0x110100100120,[.raw 2 0x35df7df 11 0x1932012b01291907013602]⟩,⟨2,60209,0x110120100100,[.raw 2 0x35df7df 6 0x13102013602]⟩,⟨2,56507,0x1001201010011,[.raw 2 0x1f7ddf5 12 0x1370136012d020b08013002]⟩,⟨2,20516,0x1001211010011,[.raw 2 0x1f75df5 14 0x13702360131012d020b0a013202]⟩,⟨2,3092,0x1001001210011,[.raw 2 0x1f7ddf5 27 0x5370f36282f052c012b1423081d021c061902120a103217013002]⟩,⟨2,83273,0x1000200110100,[.raw 2 0x1fff5df 12 0x12d02013701360130020b08]⟩,⟨2,65263,0x1000200111100,[.raw 2 0x1fff55f 12 0x12c02013701360131020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1030.length) := [(2534,0,0),(6592,0,1),(5867,0,2),(5567,0,3),(6267,0,4),(5339,0,5),(5733,0,6),(5332,0,7),(5562,0,8),(4440,0,9),(5398,0,10),(5493,0,11),(5365,0,12),(0x1b2142,0,35),(11953,0,39),(0x88c09,0,47),(3126,1,1),(5474,1,2),(5472,1,3),(5450,1,4),(4900,1,5),(5957,1,6),(5379,1,7),(5323,1,8),(5409,1,9),(5926,1,10),(6229,1,11),(5144,1,12),(2683,2,2),(5522,2,3),(6150,2,4),(5531,2,5),(5558,2,6),(5483,2,7),(5534,2,8),(5332,2,9),(5500,2,10),(5480,2,11),(5513,2,12),(2824,3,3),(5586,3,4),(5654,3,5),(5636,3,6),(5628,3,7),(5678,3,8),(5622,3,9),(5679,3,10),(5657,3,11),(5599,3,12),(0xaec1b,3,13),(0x716f5,3,15),(33339,3,27),(10660,3,38),(1929,4,4),(5590,4,5),(5534,4,6),(5834,4,7),(5400,4,8),(7076,4,9),(5810,4,10),(5917,4,11),(5687,4,12),(0x196bbc,4,36),(2956,5,5),(5272,5,6),(5805,5,7),(5747,5,8),(6188,5,9),(5604,5,10),(5376,5,11),(6085,5,12),(2875,6,6),(5501,6,7),(5659,6,8),(5513,6,9),(5891,6,10),(5930,6,11),(5488,6,12),(2837,7,7),(5723,7,8),(5596,7,9),(5499,7,10),(5416,7,11),(5785,7,12),(0x31e5a7,7,48),(95528,7,50),(0x21bb3c,7,51),(0x23b1ca,7,55),(2845,8,8),(5850,8,9),(5673,8,10),(5649,8,11),(5631,8,12),(2315,9,9),(5031,9,10),(4770,9,11),(5883,9,12),(0x45f77,9,51),(0xba0f3,9,55),(2808,10,10),(5695,10,11),(5346,10,12),(2899,11,11),(5221,11,12),(0x10e845,11,13),(0x132bce,11,44),(0x110498,11,46),(0x588882,11,50),(0x131c6a,11,55),(2940,12,12),(20356,12,43),(0x23af9,13,13),(46943,13,31),(13505,13,43),(0x350de,13,50),(0x6f634,15,50),(0x3e065,16,24),(0x47a8f,16,46),(0x61f78,16,50),(10568,18,18),(0x20808,18,24),(234,18,29),(0x2e88d,18,40),(7243,18,43),(0x1b480,18,47),(49813,20,54),(0x73989,21,54),(0x1c282,24,34),(0x111f6b,24,36),(0xc5bea,24,50),(0xd624e,24,54),(25574,27,54),(0x9006c,29,36),(622,29,39),(0x8282e,29,50),(0x693c0,29,51),(0x513e2,29,55),(0x57dce,31,35),(13854,31,48),(0xa7189,31,50),(0x41ec6,31,54),(73216,32,34),(22541,33,54),(0x1ce35,34,43),(0x1d3b66,35,36),(0x2066f7,35,51),(0x202979,36,46),(0x11e646,36,47),(0x9e6ab,36,50),(0x14f519,36,52),(26137,37,43),(60349,38,50),(5332,38,55),(1279,39,43),(10620,39,46),(5736,39,52),(0xb29bf,40,55),(14484,43,47),(38655,43,51),(33913,43,55),(0x121f3f,46,46),(0x2f310b,46,51),(0xc2bff,46,55),(0x21bc82,48,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(668,![9,-4,-4,0,-23,40,38,8,-10,-12,-30,-14,-35]),(52190,![1,-1,0,0,-1,1,-1,3,-4,-3,4,-1,2]),(1250,![24,-9,5,0,-40,-4,0,6,-4,39,11,14,2]),(5234,![22,40,-1,0,-7,-29,19,-12,-4,-27,16,28,-25])]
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
theorem conclusion : AffineWireTree.Solves t1030 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1030

namespace W113Vega13.C04.N1032
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1032.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x389b67627fb0,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x12d02013702090206020308]⟩,⟨2,0xc311c3f53780,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c0201370209020606]⟩,⟨2,0x215dcb83a988,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,0x883ae8a3dad0,0x1110010000112,[.raw 2 0x15f7fd7 8 0x137020c04012802]⟩,⟨2,0x70c62a997f58,0x110110000112,[.raw 2 0x35d7fd7 21 0xf370533052d021f041d021702100f0f012f020304]⟩,⟨2,0xb0d174bf6994,0x110100200100,[.raw 2 0x35dffdf 33 0x1360203271e210a200a1e0a1c281a7e191e170a160a120a101e0d03e00302ed1b]⟩,⟨2,0x124173237898,0x110100200110,[.raw 2 0x35dffd7 15 0x1932012b01291907012f0207020306]⟩,⟨2,0x2395ec48344c,0x110100201110,[.raw 2 0x35dff57 21 0x2832012b081d021c08190a1028032d0f012f020704]⟩,⟨2,0x2e76a02a5a40,0x1001110101200,[.raw 2 0x1f5777f 27 0x1330203903703902f102b012a01aa2101aa200a1a01aa0d06b911]⟩,⟨2,0x2dfefab48418,0x110001010211,[.raw 2 0x35fddf5 27 0x3903703902f102b012a01aa2101aa200a1a01aa0d06b911013302]⟩,⟨2,0x395f136d208,0x1001101110002,[.raw 2 0x1f5d5ff 23 0x1935322f192d012b012a141d14170a1264110137020304]⟩,⟨2,0x1b235c50be60,0x1001011210011,[.raw 2 0x1f75df5 24 0x3290127022614210a1f1e1a66190a150a12029813013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1032.length) := [(0x2a20a06c1570,3,15),(0x2fec66bda178,3,17),(0x21390369fa1d8,3,19),(0x42d7c20a7bc,3,42),(0xc26b833c91d0,7,20),(0xdcaf664b6a318,7,53),(0x9d66a92a1d24,9,39),(0x2284460106278,11,44),(0x5e0e8c0db030,12,38),(0xbae93cc3ea4,13,43),(0x37bbe96d03c60,13,44),(0xbf18f4324700,13,46),(0x1a89f37236ed4,13,50),(0x10e6e6b115c2c,13,54),(0x14d1d236c60,14,43),(0x4df911562248,14,50),(0x1b7c2c8c4d198,14,55),(0x2c6e95a071e0,15,29),(0xb2f6d26e980,15,43),(0x2f39255084c0,16,29),(0x19411822405c,16,43),(0x74721f7a3a04,17,50),(0x73e5b912a710,18,29),(0x3b7c1149f0,18,43),(0x32b0aa0e6ce8,18,46),(0xef0da4a034c0,18,47),(0x97923897c6bc,18,50),(0x1580f6321e79e,18,55),(0x6f071d4cc20,19,43),(0xb34a3b782790,20,40),(0x1446aa6c2b90,22,31),(0x70f7041de14,23,43),(0x20e31463b600,24,50),(0x1e69f45a7fb80,24,54),(0x981e6729310,25,25),(0x181e88092450,25,40),(0x21c223f5e68,25,43),(0x118d47de6c218,25,47),(0x282915fc3c8,26,43),(0x1d0e48dbb550,27,29),(0x18f7d474bf960,28,36),(0x7e6146378220,29,29),(0x2ad2d99e8c30,29,31),(0xe9aff397940,29,38),(0x9397fced1688,29,48),(0xf6083adbb30,29,50),(0x1dfe12d54a3e0,29,54),(0x2ce363e8d95ec,29,55),(0xed2c39a2138,31,43),(0x46361e73d724,31,55),(0x3805d0b784830,32,36),(0x8bea88e9828,36,38),(0x4b9d9e1a3fc68,36,40),(0x3a06ed78275f0,36,47),(0x21a462927ac,38,44),(0xc7dc08d9c22,38,50),(0x2789ffba54,39,39),(0xb2342f1ab92,39,40),(0x5944005537a8,39,46),(0xe775458bc7a,39,51),(0xbf3e1d4cf70,39,53),(0x128c5d824316,39,54),(0x3dc79f93234,39,55),(0x1a81625f1727,42,55),(0x324990c17526,43,45),(0x14dabbe84df1,43,55),(0x2c1a89c1ae0d8,44,44),(0x56ded8c174dcc,44,50),(0x23f3f90b050e8,44,55),(0x2b6bfb47ea9f,45,55),(0x702010053a84,46,46),(0x33dfc1d20b94e,46,55),(0xddd147809ef8,48,53),(0x4f7f6c219842a,50,50),(0x29499fec1cd0a,50,54),(0x375309dfa8354,50,55),(0x31e35aaa56d0,51,51),(0x486f7859d04fb,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1032 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1032

namespace W113Vega13.C04.N1035
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1035
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1035.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x24d7d8bf2ccca40,0x110121100,[.raw 2 0x3fd775f 31 0x13902070405371932142f052e052c012b0a1d02160212180d280c28033719]⟩,⟨2,0x2a7152d25c8739e,0x100121100,[.raw 2 0x3fdf75f 27 0x13902012a0329012703261e210a1f1e1a0a160a1201880d02d415]⟩,⟨2,0xa91735d5bdcabf0,0x1001210101100,[.raw 2 0x1f7775f 19 0x133020539052e1e240a23061d040d0a03140f]⟩,⟨2,0x2db52b18189417c,0x100111200,[.raw 2 0x3fdf57f 26 0x13902042a012703261e210a1f1e1a0a160a126a0e1e0d02d415]⟩,⟨2,0x7f4abcdb84f5834,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13702012e020704]⟩,⟨2,0x50be3256d97434e,0x110100201100,[.raw 2 0x35dff5f 24 0x1320203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0xc15d470c979fd12,0x110110201110,[.raw 2 0x35d7f57 21 0x3730012b021e0c1d021a0a190c1032033c11012f02]⟩,⟨2,0xb7c20d00125d478,0x110100200100,[.raw 2 0x35dffdf 25 0x1360205370221041e041a0a19021702160212040d28032315]⟩,⟨2,0x2cf2262f9608ec0,0x1001100110200,[.raw 2 0x1f5f5ff 33 0x19360f33192f052d142c012b0a1d0e1802140212020e080d3719012e0207020306]⟩,⟨2,0x4225bf5be69c04a,0x1001110110200,[.raw 2 0x1f575ff 34 0x1af3801af3402ac2d072b05290c26461d781b321a461902841807b617012e020304]⟩,⟨2,0x7692301050dad6a,0x110201010011,[.raw 2 0x35fddf5 19 0x539052e1e240a23061d040d0a03140f013302]⟩,⟨2,0x4ab9a0836973ece,0x110100100200,[.raw 2 0x35df7ff 28 0x1360201e12e0b2b01260a210a1a5a186e170a0e640d03f403029315]⟩,⟨2,0x85660393d3b6e76,0x100211100,[.raw 2 0x3fdfd5f 23 0x1390205380a2e0a250a22021d04190216020d1e030f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1035.length) := [(0x22c91a3587c42ddc,3,15),(0x3b657be21a0d6b00,3,16),(0x143805350084b878,3,18),(0x22edc640eba7b18,3,19),(0x1052dc0c56edc64,3,20),(0x1d89fa62697f0b6c,3,33),(0x40cc52ba9a38aea,3,42),(0x24ae4de66f587e1c,11,29),(0x75a12d2bb63798,11,43),(0x7c5a37c17a4a5fc,13,16),(0x1fb4a8d29261226,13,43),(0x1408de40498594de,14,51),(0x7008aed5b8e13e2,14,56),(0x1acbf552afd7847a,15,50),(0x2fac130d5fb94a,16,43),(0x15a35ba9d34837b2,16,50),(0x18e49347739a3bc,18,18),(0x1ade0fde0529906e,18,44),(0x7940601f36a310a,18,46),(0x6f781aa8cccff4,18,57),(0x906c04c15c79da,19,57),(0x10224eb5744e0bec,22,51),(0x21cefcac754b0be,22,53),(0x600a6cdf164ca14,22,56),(0x1425ad8b894400d8,23,25),(0xc008c92bc422632,23,47),(0x2c4b75c5f7ca2ea2,23,57),(0x3211cfa275b2df6,24,56),(0x2dee85d8e5a15d0,25,25),(0x73a4e1b73f7ac38,25,31),(0x38a7ccad697ae1e,25,43),(0x10039bb0abf6a17a,25,51),(0xe5149a782e31dfe,25,57),(0xe43c4636ea478a0,26,36),(0x77d1cd28c14fde8,27,54),(0x25413a49e9e8b0b0,28,36),(0x663138580e5d454,29,29),(0x2428a9f0c419eed8,29,35),(0x2994f614a42a306,29,46),(0x4cdf8e144d2b8e2,29,49),(0x1d176b140dba3aa4,29,50),(0x160d4eb8c67bd860,29,54),(0x23e10ca08b0cff2,29,56),(0x23f94967fc8da98,31,31),(0xa0954638ff8a944,31,40),(0x2d0ce5e718208e8c,31,46),(0x10b180ba164cf5aa,31,53),(0x83a6565716870a8,31,57),(0xe43c4636ea478a0,32,36),(0x298120f32cbc53dc,33,36),(0x101cffa1c9e04e16,33,50),(0x88a82eeaccb70d38,35,51),(0x639f17c20b543ac,36,43),(0x551995f748ea4b3,38,51),(0x99aa47cb56e102,38,56),(0x3617faad887813,39,53),(0x593d0e64e5cbd1,42,46),(0x1cb58004328264,43,43),(0x346dd50b40425,43,48),(0x7801f5fafb344d9,43,50),(0xc26bfe534a2e25,43,56),(0x1b1653b9a82882a,43,57),(0x7ad9ca732b00632,44,44),(0x493dc2be1d06f7a,44,56),(0x2119bce0fd4022ef,45,50),(0x1d9b965a137829d8,47,47),(0xcc6a04a940030b9,47,51),(0x122386c9ddab9dfd,48,53),(0x212527ccb927972f,50,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t1035 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1035

namespace W113Vega13.C04.N1036
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1036
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1036.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x34722,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x26d58,0x2000100110100,[.raw 2 0x3fdf5df 8 0x12d020139020304]⟩,⟨2,0x2543d,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,29331,0x110110201110,[.raw 2 0x35d7f57 21 0x3730012b021e0c1d021a0a190c1032033c11012f02]⟩,⟨2,0x3e066,0x110100200100,[.raw 2 0x35dffdf 25 0x1360205370221041e041a0a19021702160212040d28032315]⟩,⟨2,50806,0x1001110101200,[.raw 2 0x1f5777f 8 0x13302012e020404]⟩,⟨2,43411,0x110001010211,[.raw 2 0x35fddf5 8 0x12e020404013302]⟩,⟨2,94937,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020704013702]⟩,⟨2,943,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1036.length) := [(2512,0,0),(3783,0,1),(3984,0,2),(0x3ca3f,0,3),(3729,0,4),(4087,0,5),(4714,0,6),(3428,0,7),(3484,0,8),(3009,0,9),(3807,0,10),(3726,0,11),(3662,0,12),(0x26615,0,55),(2173,1,1),(3761,1,2),(3750,1,3),(3938,1,4),(3704,1,5),(3801,1,6),(4511,1,7),(4129,1,8),(4018,1,9),(4464,1,10),(4295,1,11),(3923,1,12),(2143,2,2),(3723,2,3),(3611,2,4),(4354,2,5),(3819,2,6),(3856,2,7),(3831,2,8),(4130,2,9),(3693,2,10),(3782,2,11),(4292,2,12),(2021,3,3),(4015,3,4),(3946,3,5),(4008,3,6),(3957,3,7),(3984,3,8),(3963,3,9),(3994,3,10),(3991,3,11),(3926,3,12),(0x4372b,3,27),(0x82743,3,45),(0x2d5e7,3,52),(0x63ae8,3,54),(0x4c2e3,3,56),(2394,4,4),(3885,4,5),(3816,4,6),(3608,4,7),(4471,4,8),(3662,4,9),(3628,4,10),(3743,4,11),(3903,4,12),(0x2fe151,4,36),(2177,5,5),(3925,5,6),(3443,5,7),(3890,5,8),(3920,5,9),(3265,5,10),(3300,5,11),(3925,5,12),(2247,6,6),(3607,6,7),(3519,6,8),(3197,6,9),(4084,6,10),(4121,6,11),(3840,6,12),(2558,7,7),(4158,7,8),(4564,7,9),(4745,7,10),(4149,7,11),(3296,7,12),(0x872fd,7,22),(4323,7,43),(0x16bb04,7,53),(0x388cdb,7,57),(2289,8,8),(4106,8,9),(3799,8,10),(3541,8,11),(3555,8,12),(2620,9,9),(3958,9,10),(3870,9,11),(4026,9,12),(64472,9,43),(2480,10,10),(4677,10,11),(3547,10,12),(2464,11,11),(4120,11,12),(0x4cd29,11,36),(46869,11,43),(0x45730,11,53),(2248,12,12),(0x1bd82,13,29),(0x72bd6,13,50),(66287,13,57),(23396,14,43),(0x8d5d1,14,50),(333,15,43),(0x7cff1,15,50),(59151,15,54),(41894,16,29),(2038,16,43),(31104,20,46),(72954,24,29),(0x1b9f73,24,36),(0x209fb,24,50),(0x40395,24,54),(0xa8aef,24,57),(2480,26,43),(60850,27,29),(1358,27,43),(47094,29,29),(0xb6bce,29,36),(28689,29,49),(0x1242ce,29,50),(28618,29,52),(0x6891e,29,54),(0x3b3dc,29,56),(0x54861,29,57),(16890,30,43),(2018,31,43),(0x68fcb,31,50),(59043,32,34),(0x1cdde,32,36),(46666,32,51),(10159,32,56),(55175,34,40),(72931,34,43),(0x77759,34,46),(0x464b69,35,36),(0x17affc,35,51),(0x44ad34,36,46),(0x2a39b,36,49),(5590,38,54),(7706,39,46),(5548,39,54),(0x7a6cf,40,40),(89392,40,45),(28213,40,47),(0x49bb8,40,51),(45,42,43),(49393,43,48),(22621,44,56),(0x2baae7,46,57),(0x844b8,48,53),(0x1e30e,48,57),(0x7ef57,49,57),(0x191ecb,50,50),(0x100fd4,50,56),(0x7e664,52,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(58852,![3,-1,1,0,-3,2,1,3,1,1,0,-4,-4]),(85,![25,-6,5,0,-27,17,10,28,7,10,3,-36,-40]),(1,![30,-19,7,0,6,20,17,-40,-10,-30,-29,-18,9]),(64191,![0,2,-2,0,4,-1,0,0,3,-3,0,-1,-2]),(1131,![1,16,-17,0,40,-9,-5,4,31,-31,2,-12,-24]),(514,![32,15,-8,0,-19,-22,32,6,-27,-40,38,35,-10]),(127,![8,9,-9,0,40,-6,-29,-5,-5,-39,4,15,15]),(0x2240b,![1,-1,0,0,1,1,2,-2,2,-2,-4,-1,-1])]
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
theorem conclusion : AffineWireTree.Solves t1036 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1036

namespace W113Vega13.C04.N1037
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1037
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1037.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2268c9c9db3dac314,0x1000110120100,[.raw 2 0x1fd77df 10 0x12d0207040138020b04]⟩,⟨2,0x2fc615fe9d534614,0x110110201100,[.raw 2 0x35d7f5f 29 0x130025f38053701c32f042b022102202a1904162a132610020d02b117]⟩,⟨2,0x1aa6f0b9815a5b328,0x110100201100,[.raw 2 0x35dff5f 24 0x1320203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0xc1277b49359b6d14,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x634a4cd4b00a50d0,0x110110200100,[.raw 2 0x35d7fdf 37 0x1310202f73801c82f322e642c0c2b0227322301aa19141601aa126e100a0d04a60305d51b]⟩,⟨2,0x71be154b889ba,0x1100110120100,[.raw 2 0x17d77df 10 0x12d020b020706013802]⟩,⟨2,0x1292bb058fc876ab2,0x1120110100100,[.raw 2 0x17d77df 8 0x131020c04013802]⟩,⟨2,0x204c53e1b0cb1bf08,0x110110201110,[.raw 2 0x35d7f57 21 0x3730012b021e0c1d021a0a190c1032033c11012f02]⟩,⟨2,0x10e2d2b06100e7aa4,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1d3bccb3ecfaae90,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813012e02]⟩,⟨2,0x125a1d581eeca6170,0x110002000111,[.raw 2 0x35fffd5 8 0x12e020137020704]⟩,⟨2,0xbbcb045bd3353e7c,0x111001021011,[.raw 2 0x357df75 10 0x138020b04012d020704]⟩,⟨2,0x11e133ac45dcc39c0,0x1001102111000,[.raw 2 0x1f5f57f 8 0x13702012e020704]⟩,⟨2,0x660fc139123afcf0,0x1001112111000,[.raw 2 0x1f5757f 8 0x137020704012e02]⟩,⟨2,0x5628cedecec26730,0x110001010211,[.raw 2 0x35fddf5 8 0x12e020404013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1037.length) := [(0x10bb0755be08808010,3,16),(0x131a563df2fa651284,3,29),(0x58f4fe5b03c00e86,3,56),(0x297a3dc12a9361ac3c,7,53),(0xfb86069f1ae5c1ea8,11,12),(0x385fa0790591a0abc,11,29),(0x9033324fa210405cc,11,44),(0x1379955efbcd42cea4,11,45),(0x6443262567bf93fc,11,56),(0x3108234bc1b8f3e90,13,13),(0x23ed8a18c8bca79e8,13,16),(0x282e7610d66016ee,13,43),(0x121963fa244974d910,13,50),(0x33485a2f979fb23b8,14,46),(0x10b92e7aaf5549148,14,51),(0x286434045bb0f0b6,15,43),(0x11bd9d874283c7fd8,16,24),(0xf3f59ea4d57aa8c,16,43),(0xa71f27b931a9ba57c,16,50),(0x16a552e8934bc94ac,16,56),(0x8055f36314286b8,18,18),(0x33485a2f979fb23b8,18,50),(0x1018f62f0bf620e4,19,43),(0x12b4ae8002b37ed50,23,25),(0x1da972fe23c775120,23,47),(0x586d63124d752bc0c,23,54),(0x37c6e794352cd4e,24,43),(0xd9d25c0a153386c8,24,45),(0x18a4ee1662374747c,24,51),(0x1c2d9786184f254bc,24,53),(0x1440828669032f868,25,25),(0x5cbbdf6eb2653948,25,29),(0x20e4d43c61813cca0,25,36),(0x60172eaaf2cc3664,25,49),(0x22506fc387a1ec44,25,54),(0x1d325e1400439fb0,26,36),(0x14ac8b7ff29d305a,26,43),(0x365912df904f5288,27,43),(0x7ca722ad727785c68,27,54),(0x543e84b7ea983cf08,28,36),(0x1c639aebd18f17d60,29,29),(0x36bd88e1c797d635e,29,40),(0x8cf02ca4b7455b78e,29,50),(0x13614e3f94da980b4,31,46),(0xc14ffe448a125eb0,31,54),(0x16a0e17bbe5873368,31,56),(0x1d325e1400439fb0,32,36),(0x1c0c4b83b4cf7be578,35,36),(0x13a89df2e4e352c28,35,45),(0x220d92bff533657228,35,51),(0xa0e5ad9d2434de614,36,40),(0x17e5498a0eb14b4fd4,36,46),(0x38c7d2d8bc4cc074c,36,49),(0x1bbf8e33c1d17a6a4,36,56),(0x2114126650fb809,39,43),(0x7b0476121782e33,41,43),(0xaeeb13515c7650,42,43),(0x4c3c2c1c7f8c65f,43,43),(0x51b2668fca40b05e,43,49),(0x769c0b71c2e72d43,43,54),(0xae1fd662fd0ecea82,44,44),(0xcbcd25fbe63cc645c,44,50),(0x2e3d165540fac1d60,45,47),(0x709efa7c83aea3b84,47,51),(0x41535fcf3455cd1a2,49,53),(0x1a184c27c30b64d7a4,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1037 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1037

namespace W113Vega13.C04.N1038
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1038
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1038.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x28dcd73c32b06ac0e2aaa,0x201001010011,[.raw 2 0x3f7ddf5 8 0x135020130020c04]⟩,⟨2,0x1068120a2810f80d72952,0x101001010021,[.raw 2 0x377ddfd 15 0x135021934012b012732243203190b]⟩,⟨2,0xa6b527628448ba625094,0x1000110120100,[.raw 2 0x1fd77df 12 0x12d0207040135020a020306]⟩,⟨2,0x2801d4daf84d719fb84e,0x1000110121100,[.raw 2 0x1fd775f 10 0x12c0207040135020a04]⟩,⟨2,0x17c5d75fb107a2dfee5c6,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12c02012e0209020706]⟩,⟨2,0x39e02c34bd5f9e23754a,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x135020c04013002]⟩,⟨2,0x27da5cbe12dc8df14f8fe,0x210100101100,[.raw 2 0x3ddf75f 10 0x132020135020c020706]⟩,⟨2,0x45d41a19969cc779f70,0x1001110111200,[.raw 2 0x1f5757f 24 0x12a0229032614210a1f1e1a66180a140a12029813012e02]⟩,⟨2,0x136fc3f3231969b8e3664,0x1002110101100,[.raw 2 0x1fd775f 8 0x133020135020a04]⟩,⟨2,0x5599f991a82df7595b44,0x1001210101100,[.raw 2 0x1f7775f 10 0x1330201350224020a06]⟩,⟨2,0x1b9996cec2f1930bfced2,0x110110200110,[.raw 2 0x35d7fd7 13 0x1930012b01291907012f020304]⟩,⟨2,0x12ee2e03417f8d8982cda,0x110100200110,[.raw 2 0x35dffd7 15 0x1932012b01291907012f0207020306]⟩,⟨2,0x36956e900febf75cf8a24,0x110001000112,[.raw 2 0x35fdfd7 14 0x12e02013501340133022402030a]⟩,⟨2,0x1370fe8902108b916e1a,0x110001000211,[.raw 2 0x35fdff5 24 0x12e02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x3687cff08fc4830349ee,0x100101010021,[.raw 2 0x37dddfd 15 0x1350224041934012b012732031909]⟩,⟨2,0x2821c7dfa22f1cdcaef4,0x1001110110002,[.raw 2 0x1f575ff 14 0x13501340133022408012e020304]⟩,⟨2,0xb24ca4509f6685a0bd72,0x1001110111002,[.raw 2 0x1f5757f 14 0x13501340133022402030a012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1038.length) := [(0xd6d57ae8d3737c449a20,3,15),(0x1c48a2547d1435ac135dc,3,16),(0x2ddbde7ff294bbed5a6c0,3,18),(0xf918d111d0afff71438,3,42),(0x154197195e1da870eaa6,7,39),(0xf81bbf9c14c6657682b0,12,26),(0x33707cc5f2e73511729a,12,43),(0x33a73452ee205bab6fec4,13,13),(0x23498aafcf44b3fb9ddcc,13,14),(0x16b3529550b25650b876c,13,15),(0x12586cab9c39d97aa878,13,38),(0x12b2e49f12d0c9fa1eaa,13,43),(0x7a35ecf2776ce1d8eb86,14,43),(0x3f1deded914d098d3842,14,44),(0x920239350e317d919466e,15,44),(0x6562659c91bc138dd3e10,15,46),(0x44ee0697c6de109b9229e,15,50),(0xe8bfb4adf36d01651fb8,16,16),(0xb0986eb1b32d11b7da08,16,22),(0x2959bf0c3416723d83354,16,31),(0x59a24f356429a144ac3c,16,53),(0x8df78e705de30891d5f2,17,50),(0x103f08fc5fbb79ccae80c,18,44),(0x104fb907a8f6f690f60ee,18,46),(0x195c950eafdd23a19a31a,19,53),(0xfd8f20d091ec95ce8b4,20,22),(0x8cbde89c57e9379c61f0,20,25),(0xe064381004c76692e9a,20,39),(0x8df78e705de30891d5f2,20,49),(0x2075271e9d307c0756a14,20,53),(0x9b35adda71cf4779e28,21,31),(0x1d911b25b290392e33b0,22,22),(0x220f6f5ac0da1b9d6a14,22,31),(0x4d7d483affa54cf869e,22,39),(0x5aba7596662912d07a650,22,51),(0x1144761fd125c34d07c2c,23,23),(0xc2db8227d2038d1c5010,23,40),(0x216c4b7933d94aae3b6fc,23,47),(0x189e2c4bfd34a0f3812,24,52),(0xf6f1424c22f72896b130,25,25),(0x74c8035bf20a881796e,25,39),(0x339caaf07650a27976a90,25,51),(0x6955adb994d462a940fec,26,36),(0x1c94096bb58f8b9c8ffc4,26,50),(0x13990f37001acc055f076,27,50),(0x9d40a1241ca4e91136ce,27,52),(0x1bc411faf3228c6df6454,28,36),(0xf2dc8ab2c58824768b7e,28,51),(0x20ff75a886147dbd0b680,29,29),(0x1dc7eff4e9105e1de335c,29,40),(0xe8860b565b697a1428e,29,43),(0xbc6854d7c75ca5c275c,30,31),(0x368639d5971cf766ab3b4,30,36),(0x2753433c0f2fde455bf70,31,35),(0x986fe03df911708001a,31,39),(0x25cfbc783203ceb612bc6,31,46),(0x6da9337c94765cb001b4c,32,51),(0x250181c0a9a8e94502b18,33,46),(0x568d8bf299d7aca0e2c40,33,50),(0xa1ed1b6ae8c4cc1d7eb6,36,38),(0x5a8abfaa5ce2c6cc2f2c,38,50),(0x304abd6e883b1bf877,39,39),(0x5aee43a393628075de7,39,43),(0x361ea2986d5e7d1617e,39,48),(0x1c6c71f59d212d1f7107,39,53),(0x1d98e7b744bf78739b43e,41,50),(0x3a2af96b938496e4c4b0,42,46),(0x2638d2407d6e15c2445e,42,50),(0x4a92c63d6b87789c514,43,43),(0x259911e1f5edeefa39a6,43,45),(0x17be65eead7d4ba54ca4a,43,50),(0x7e5a9ff8c69fd169a614,43,52),(0x84507bbb72240d575bc0,43,53),(0x7b25cbf3d21541dc1a9da,44,53),(0x35fc279bcff7229c58031,45,53)]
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
theorem conclusion : AffineWireTree.Solves t1038 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1038

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve1038 : AffineWireTree.Solves t1038 goal := N1038.conclusion
theorem solve1037 : AffineWireTree.Solves t1037 goal := N1037.conclusion
theorem solve1036 : AffineWireTree.Solves t1036 goal := N1036.conclusion
theorem solve1035 : AffineWireTree.Solves t1035 goal := N1035.conclusion
theorem solve1034 : AffineWireTree.Solves t1034 goal := AffineWireTree.combine t1034 l1034 goal solve1035 solve1036
theorem solve1033 : AffineWireTree.Solves t1033 goal := AffineWireTree.combine t1033 l1033 goal solve1034 solve1037
theorem solve1032 : AffineWireTree.Solves t1032 goal := N1032.conclusion
theorem solve1031 : AffineWireTree.Solves t1031 goal := AffineWireTree.combine t1031 l1031 goal solve1032 solve1033
theorem solve1030 : AffineWireTree.Solves t1030 goal := N1030.conclusion
theorem solve1029 : AffineWireTree.Solves t1029 goal := N1029.conclusion
theorem solve1028 : AffineWireTree.Solves t1028 goal := N1028.conclusion
theorem solve1027 : AffineWireTree.Solves t1027 goal := AffineWireTree.combine t1027 l1027 goal solve1028 solve1029
theorem solve1026 : AffineWireTree.Solves t1026 goal := AffineWireTree.combine t1026 l1026 goal solve1027 solve1030
theorem solve1025 : AffineWireTree.Solves t1025 goal := AffineWireTree.combine t1025 l1025 goal solve1026 solve1031
theorem solve1024 : AffineWireTree.Solves t1024 goal := AffineWireTree.combine t1024 l1024 goal solve1025 solve1038
theorem solve1023 : AffineWireTree.Solves t1023 goal := N1023.conclusion
theorem solve1022 : AffineWireTree.Solves t1022 goal := AffineWireTree.combine t1022 l1022 goal solve1023 solve1024
theorem solve1021 : AffineWireTree.Solves t1021 goal := N1021.conclusion
theorem solve1020 : AffineWireTree.Solves t1020 goal := N1020.conclusion
theorem solve1019 : AffineWireTree.Solves t1019 goal := AffineWireTree.combine t1019 l1019 goal solve1020 solve1021
theorem solve1018 : AffineWireTree.Solves t1018 goal := N1018.conclusion
theorem solve1017 : AffineWireTree.Solves t1017 goal := AffineWireTree.combine t1017 l1017 goal solve1018 solve1019
theorem solve1016 : AffineWireTree.Solves t1016 goal := AffineWireTree.combine t1016 l1016 goal solve1017 solve1022
theorem solve1015 : AffineWireTree.Solves t1015 goal := N1015.conclusion
theorem solve1014 : AffineWireTree.Solves t1014 goal := N1014.conclusion
theorem solve1013 : AffineWireTree.Solves t1013 goal := N1013.conclusion
theorem solve1012 : AffineWireTree.Solves t1012 goal := N1012.conclusion
theorem solve1011 : AffineWireTree.Solves t1011 goal := N1011.conclusion
theorem solve1010 : AffineWireTree.Solves t1010 goal := AffineWireTree.combine t1010 l1010 goal solve1011 solve1012
theorem solve1009 : AffineWireTree.Solves t1009 goal := AffineWireTree.combine t1009 l1009 goal solve1010 solve1013
theorem solve1008 : AffineWireTree.Solves t1008 goal := AffineWireTree.combine t1008 l1008 goal solve1009 solve1014
theorem solve1007 : AffineWireTree.Solves t1007 goal := AffineWireTree.combine t1007 l1007 goal solve1008 solve1015
theorem solve1006 : AffineWireTree.Solves t1006 goal := N1006.conclusion
theorem solve1005 : AffineWireTree.Solves t1005 goal := AffineWireTree.combine t1005 l1005 goal solve1006 solve1007
theorem solve1004 : AffineWireTree.Solves t1004 goal := N1004.conclusion
theorem solve1003 : AffineWireTree.Solves t1003 goal := N1003.conclusion
theorem solve1002 : AffineWireTree.Solves t1002 goal := N1002.conclusion
theorem solve1001 : AffineWireTree.Solves t1001 goal := AffineWireTree.combine t1001 l1001 goal solve1002 solve1003
theorem solve1000 : AffineWireTree.Solves t1000 goal := AffineWireTree.combine t1000 l1000 goal solve1001 solve1004
theorem solve999 : AffineWireTree.Solves t999 goal := N999.conclusion
theorem solve998 : AffineWireTree.Solves t998 goal := N998.conclusion
theorem solve997 : AffineWireTree.Solves t997 goal := AffineWireTree.combine t997 l997 goal solve998 solve999
theorem solve996 : AffineWireTree.Solves t996 goal := N996.conclusion
theorem solve995 : AffineWireTree.Solves t995 goal := N995.conclusion
theorem solve994 : AffineWireTree.Solves t994 goal := AffineWireTree.combine t994 l994 goal solve995 solve996
theorem solve993 : AffineWireTree.Solves t993 goal := AffineWireTree.combine t993 l993 goal solve994 solve997
theorem solve992 : AffineWireTree.Solves t992 goal := AffineWireTree.combine t992 l992 goal solve993 solve1000
theorem solve991 : AffineWireTree.Solves t991 goal := N991.conclusion
theorem solve990 : AffineWireTree.Solves t990 goal := AffineWireTree.combine t990 l990 goal solve991 solve992
theorem solve989 : AffineWireTree.Solves t989 goal := AffineWireTree.combine t989 l989 goal solve990 solve1005
theorem solve988 : AffineWireTree.Solves t988 goal := N988.conclusion
theorem solve987 : AffineWireTree.Solves t987 goal := N987.conclusion
theorem solve986 : AffineWireTree.Solves t986 goal := AffineWireTree.combine t986 l986 goal solve987 solve988
theorem solve985 : AffineWireTree.Solves t985 goal := N985.conclusion
theorem solve984 : AffineWireTree.Solves t984 goal := N984.conclusion
theorem solve983 : AffineWireTree.Solves t983 goal := AffineWireTree.combine t983 l983 goal solve984 solve985
theorem solve982 : AffineWireTree.Solves t982 goal := N982.conclusion
theorem solve981 : AffineWireTree.Solves t981 goal := AffineWireTree.combine t981 l981 goal solve982 solve983
theorem solve980 : AffineWireTree.Solves t980 goal := N980.conclusion
theorem solve979 : AffineWireTree.Solves t979 goal := N979.conclusion
theorem solve978 : AffineWireTree.Solves t978 goal := AffineWireTree.combine t978 l978 goal solve979 solve980
theorem solve977 : AffineWireTree.Solves t977 goal := AffineWireTree.combine t977 l977 goal solve978 solve981
theorem solve976 : AffineWireTree.Solves t976 goal := N976.conclusion
theorem solve975 : AffineWireTree.Solves t975 goal := AffineWireTree.combine t975 l975 goal solve976 solve977
theorem solve974 : AffineWireTree.Solves t974 goal := N974.conclusion
theorem solve973 : AffineWireTree.Solves t973 goal := N973.conclusion
theorem solve972 : AffineWireTree.Solves t972 goal := N972.conclusion
theorem solve971 : AffineWireTree.Solves t971 goal := N971.conclusion
theorem solve970 : AffineWireTree.Solves t970 goal := AffineWireTree.combine t970 l970 goal solve971 solve972
theorem solve969 : AffineWireTree.Solves t969 goal := AffineWireTree.combine t969 l969 goal solve970 solve973
theorem solve968 : AffineWireTree.Solves t968 goal := N968.conclusion
theorem solve967 : AffineWireTree.Solves t967 goal := AffineWireTree.combine t967 l967 goal solve968 solve969
theorem solve966 : AffineWireTree.Solves t966 goal := AffineWireTree.combine t966 l966 goal solve967 solve974
theorem solve965 : AffineWireTree.Solves t965 goal := AffineWireTree.combine t965 l965 goal solve966 solve975
theorem solve964 : AffineWireTree.Solves t964 goal := N964.conclusion
theorem solve963 : AffineWireTree.Solves t963 goal := N963.conclusion
theorem solve962 : AffineWireTree.Solves t962 goal := AffineWireTree.combine t962 l962 goal solve963 solve964
theorem solve961 : AffineWireTree.Solves t961 goal := N961.conclusion
theorem solve960 : AffineWireTree.Solves t960 goal := N960.conclusion
theorem solve959 : AffineWireTree.Solves t959 goal := AffineWireTree.combine t959 l959 goal solve960 solve961
theorem solve958 : AffineWireTree.Solves t958 goal := AffineWireTree.combine t958 l958 goal solve959 solve962
theorem solve957 : AffineWireTree.Solves t957 goal := AffineWireTree.combine t957 l957 goal solve958 solve965
theorem solve956 : AffineWireTree.Solves t956 goal := AffineWireTree.combine t956 l956 goal solve957 solve986
theorem solve955 : AffineWireTree.Solves t955 goal := AffineWireTree.combine t955 l955 goal solve956 solve989
theorem solve954 : AffineWireTree.Solves t954 goal := N954.conclusion
theorem solve953 : AffineWireTree.Solves t953 goal := N953.conclusion
theorem solve952 : AffineWireTree.Solves t952 goal := AffineWireTree.combine t952 l952 goal solve953 solve954
theorem solve951 : AffineWireTree.Solves t951 goal := N951.conclusion
theorem solve950 : AffineWireTree.Solves t950 goal := AffineWireTree.combine t950 l950 goal solve951 solve952
theorem solve949 : AffineWireTree.Solves t949 goal := N949.conclusion
theorem solve948 : AffineWireTree.Solves t948 goal := AffineWireTree.combine t948 l948 goal solve949 solve950
theorem solve947 : AffineWireTree.Solves t947 goal := AffineWireTree.combine t947 l947 goal solve948 solve955
theorem solve946 : AffineWireTree.Solves t946 goal := N946.conclusion
theorem solve945 : AffineWireTree.Solves t945 goal := N945.conclusion
theorem solve944 : AffineWireTree.Solves t944 goal := N944.conclusion
theorem solve943 : AffineWireTree.Solves t943 goal := AffineWireTree.combine t943 l943 goal solve944 solve945
theorem solve942 : AffineWireTree.Solves t942 goal := N942.conclusion
theorem solve941 : AffineWireTree.Solves t941 goal := N941.conclusion
theorem solve940 : AffineWireTree.Solves t940 goal := AffineWireTree.combine t940 l940 goal solve941 solve942
theorem solve939 : AffineWireTree.Solves t939 goal := AffineWireTree.combine t939 l939 goal solve940 solve943
theorem solve938 : AffineWireTree.Solves t938 goal := AffineWireTree.combine t938 l938 goal solve939 solve946
theorem solve937 : AffineWireTree.Solves t937 goal := N937.conclusion
theorem solve936 : AffineWireTree.Solves t936 goal := AffineWireTree.combine t936 l936 goal solve937 solve938
theorem solve935 : AffineWireTree.Solves t935 goal := AffineWireTree.combine t935 l935 goal solve936 solve947
theorem solve934 : AffineWireTree.Solves t934 goal := AffineWireTree.combine t934 l934 goal solve935 solve1016
end W113Vega13.C04

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C04 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 4 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = false
      rw [pair1]
      exact decide_eq_false (not_le.mpr h1)
    · change decide (11 / 50 ≤ pairMass w 2) = true
      rw [pair2]
      exact decide_eq_true h2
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 4 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 4412 := eval_mask w 4412 l0 (by decide +kernel)
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 4412 (by decide)
    have e1 : evalLinear l1 x = signedMass w 4404 := eval_mask w 4404 l1 (by decide +kernel)
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 4404 (by decide)
    have e2 : evalLinear l2 x = signedMass w 5048 := eval_mask w 5048 l2 (by decide +kernel)
    have v656 : Valid t656 x := by
      refine push_valid 38 t2 ⟨negLinear l2, true⟩ x v2 ?_
      change 0 < evalLinear (negLinear l2) x
      rw [evalLinear_neg, e2]
      exact neg_pos.mpr (hneg 5048 (by decide))
    have e656 : evalLinear l656 x = signedMass w 3470 := eval_mask w 3470 l656 (by decide +kernel)
    have v754 : Valid t754 x := by
      refine push_valid 38 t656 ⟨negLinear l656, true⟩ x v656 ?_
      change 0 < evalLinear (negLinear l656) x
      rw [evalLinear_neg, e656]
      exact neg_pos.mpr (hneg 3470 (by decide))
    have e754 : evalLinear l754 x = signedMass w 4691 := eval_mask w 4691 l754 (by decide +kernel)
    have v862 : Valid t862 x := by
      refine push_valid 38 t754 ⟨negLinear l754, true⟩ x v754 ?_
      change 0 < evalLinear (negLinear l754) x
      rw [evalLinear_neg, e754]
      exact neg_pos.mpr (hneg 4691 (by decide))
    have e862 : evalLinear l862 x = signedMass w 4699 := eval_mask w 4699 l862 (by decide +kernel)
    have v934 : Valid t934 x := by
      refine push_valid 38 t862 ⟨negLinear l862, true⟩ x v862 ?_
      change 0 < evalLinear (negLinear l862) x
      rw [evalLinear_neg, e862]
      exact neg_pos.mpr (hneg 4699 (by decide))
    exact solve934 x (fun j => hw.nonneg _) (weights_mass w hw) v934
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H4_R1.H3 := W113Vega13.PhysicalCase.solution
