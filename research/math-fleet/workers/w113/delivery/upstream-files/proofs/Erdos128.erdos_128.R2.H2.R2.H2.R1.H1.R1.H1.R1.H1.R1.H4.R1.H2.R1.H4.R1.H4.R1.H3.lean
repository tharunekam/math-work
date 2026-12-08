import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1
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
def t3089 := AffineClosure.negative t1 l1
def l3089 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t5985 := AffineClosure.negative t3089 l3089
def l5985 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t7441 := AffineClosure.negative t5985 l5985
def l7441 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,1]
def t8427 := AffineClosure.negative t7441 l7441
def l8427 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t8607 := AffineClosure.negative t8427 l8427
def l8607 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,-1,1,1,-1,1]
def t8789 := AffineClosure.negative t8607 l8607
def l8789 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8790 := AffineClosure.positive t8789 l8789
def t8791 := AffineClosure.negative t8789 l8789
def l8791 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t8792 := AffineClosure.positive t8791 l8791
def l8792 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8793 := AffineClosure.positive t8792 l8792
def t8794 := AffineClosure.negative t8792 l8792
def l8794 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t8795 := AffineClosure.positive t8794 l8794
def l8795 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8796 := AffineClosure.positive t8795 l8795
def t8797 := AffineClosure.negative t8795 l8795
def t8798 := AffineClosure.negative t8794 l8794
def t8799 := AffineClosure.negative t8791 l8791
def l8799 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t8800 := AffineClosure.positive t8799 l8799
def l8800 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t8801 := AffineClosure.positive t8800 l8800
def l8801 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,1,-1,1]
def t8802 := AffineClosure.positive t8801 l8801
def l8802 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t8803 := AffineClosure.positive t8802 l8802
def l8803 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8804 := AffineClosure.positive t8803 l8803
def l8804 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t8805 := AffineClosure.positive t8804 l8804
def t8806 := AffineClosure.negative t8804 l8804
def t8807 := AffineClosure.negative t8803 l8803
def l8807 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t8808 := AffineClosure.positive t8807 l8807
def t8809 := AffineClosure.negative t8807 l8807
def t8810 := AffineClosure.negative t8802 l8802
def t8811 := AffineClosure.negative t8801 l8801
def l8811 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t8812 := AffineClosure.positive t8811 l8811
def t8813 := AffineClosure.negative t8811 l8811
def l8813 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t8814 := AffineClosure.positive t8813 l8813
def t8815 := AffineClosure.negative t8813 l8813
def l8815 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t8816 := AffineClosure.positive t8815 l8815
def t8817 := AffineClosure.negative t8815 l8815
def l8817 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t8818 := AffineClosure.positive t8817 l8817
def t8819 := AffineClosure.negative t8817 l8817
def t8820 := AffineClosure.negative t8800 l8800
def l8820 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,-1,1,-1,1,1,1]
def t8821 := AffineClosure.positive t8820 l8820
def l8821 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t8822 := AffineClosure.positive t8821 l8821
def t8823 := AffineClosure.negative t8821 l8821
def t8824 := AffineClosure.negative t8820 l8820
def t8825 := AffineClosure.negative t8799 l8799
def l8825 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t8826 := AffineClosure.positive t8825 l8825
def l8826 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t8827 := AffineClosure.positive t8826 l8826
def l8827 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t8828 := AffineClosure.positive t8827 l8827
def t8829 := AffineClosure.negative t8827 l8827
def t8830 := AffineClosure.negative t8826 l8826
def t8831 := AffineClosure.negative t8825 l8825
end W113Vega13.C00

namespace W113Vega13.C00.N8790
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8790
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8790.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x246b314d733f0576,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x10fa06095d400052,0x1001020111000,[.raw 2 0x1f7f57f 21 0x13202052f052d052c1e2402210220021b040e0f11]⟩,⟨2,0x307466a4a407b12a,0x1001010121000,[.raw 2 0x1f7777f 10 0x132020131020a020206]⟩,⟨2,0x2540679543229bec,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f020c040131020a04]⟩,⟨2,0xfe18b8e59b97af8,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d0205310530052f0a2e012714241e230821021d02151e15]⟩,⟨2,0x103acd8608acee36,0x100100211000,[.raw 2 0x37dfd7f 26 0x1320131012e06012a01290128012701261421141a461501af11]⟩,⟨2,0x304cd8e648299440,0x200100111000,[.raw 2 0x3fdf57f 26 0x1320131012e06022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x10df517f97a5430a,0x1200100111000,[.raw 2 0x1fdf57f 25 0x1320131012e020c08052f052d052c02210220021b040e0f0f]⟩,⟨2,0x28aaa82f3d569b44,0x110121000111,[.raw 2 0x35ddfd5 21 0x52f052d052c1e2402210220021b040e0f11013202]⟩,⟨2,0x247fa4e73192a2,0x1011011200111,[.raw 2 0x1d75fd5 26 0x12a01290128012701261421141a461501af1101320131012e06]⟩,⟨2,0x916dee8aa263b58,0x110101020011,[.raw 2 0x35ddff5 10 0x131020a040132020204]⟩,⟨2,0x2519952cceb7470a,0x1001010121100,[.raw 2 0x1f7775f 10 0x1320202040131020a04]⟩,⟨2,0x1c31cda4edd8af4c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1320224020206012c02]⟩,⟨2,0x149b95d35e9d5ba8,0x110101010021,[.raw 2 0x35dddfd 10 0x131020a04012f020c04]⟩,⟨2,0x93960cd5cf267e2,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x3e0e00813d2a4ee,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x25fa96d2e56cb50,0x11011200111,[.raw 2 0x3d75fd5 23 0x52f052d0220021f021d04150a0d01320131012e020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8790.length) := [(0xa13c22cb620595b4,3,25),(0xd56db4f0cc127590,3,32),(0x5ae287948f8061d0,12,13),(0x77fce094464a42c0,12,15),(0x311da069de91891c,12,16),(0xd7bb159b56d4a66c,12,26),(0x2e2782a80327482b0,12,33),(0x5d21551e74cc782c,13,48),(0x4987d0870ffd5f88,14,14),(0x125b7d43b207af04,14,20),(0xcc8f9ee888ae364,14,22),(0xebe81a9b0fe4acc,14,29),(0x13b0fc81bd8ad4f0,14,31),(0x14f78b237a98cb4,14,39),(0x493abdc7bc70996,14,40),(0xf35ef544e882918,14,50),(0x2b4211863a9d3278,15,46),(0x571194de18cd328e,15,48),(0x14ce577a492a7bfc,15,50),(0xcab9c51fae7f5e,16,46),(0xc421b481ba330e88,17,36),(0x9bdf259d0ce3586a,17,49),(0xa643b1037a4cfc2,19,49),(0x8445bb56dd2573d0,20,36),(0x3e97641c033c8bac,21,24),(0x197bb082edd6af0,21,29),(0x2af03203c38dd876,21,47),(0xbb75a1f12e14f990,21,48),(0x1e2c4e8d45377b64,22,31),(0x317b00f4403288b8,22,32),(0x1bdcf193a2339c74,22,33),(0x1a98ba1309317ff70,22,35),(0x7789bd247f6b16d0,22,36),(0x17db8e685c0532b4,22,45),(0x48888fb4ad7dab64,22,49),(0x1710d4a33c56b356,23,45),(0x55c1dd9db83462a0,23,50),(0xc0377ce19d2c6fc,24,24),(0x2f94fd161c005d4,24,32),(0x7c3900b0b140de,24,38),(0x2485636372fbd7a,24,39),(0x1f73e3537832ca0,24,42),(0x6354a90d50c5491e,24,46),(0x437381d6ac1c4038,25,46),(0x10bd7a70d3934428,25,48),(0x1e561e5b05d7b6b0,26,36),(0x9ac573eb41ffa540,26,46),(0x4e82b762a078aa92,26,49),(0x140e4d71445acb640,26,50),(0x8b8b89c7a67f288,27,48),(0x10fcd7495ff670808,28,36),(0x48bb9551e1b19514,29,29),(0x11969e2a67aa5fa0,29,32),(0x174db172ede64da,29,42),(0x45c3dc9f9120ca1c,29,45),(0x37ae7b3ee6f283a8,31,31),(0x58ddcc55db38ed96,31,50),(0xaadf0c03e54bae86,32,46),(0x17c4166fcf9a4530,32,47),(0x8430dbaf99d47fae,32,48),(0x11a79b765b3a11a34,32,49),(0x30350372fff3950,33,33),(0xc3cd00623ab2f90c,33,35),(0x610f9cf09fb52b68,33,36),(0x1c34b6b727a68b6,36,38),(0x168b11f5d8ee7dc1,38,46),(0x18712e9e23a02bb,38,48),(0x857a9dcec634c78,38,50),(0x274ae6bb18746db,39,47),(0x59f778c44871ebd,40,50),(0x5c303dd31bd6e94,41,48),(0x5910ce17716f4df,42,46),(0x45e7ad976adac14,42,47),(0x2fb3990482d59e65,43,47),(0x4f743456f47fd562,45,45)]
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
theorem conclusion : AffineWireTree.Solves t8790 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8790

namespace W113Vega13.C00.N8793
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8793
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8793.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x7c6111e26687168d06a,0x110101021110,[.raw 2 0x35ddf57 8 0x134020104012d02]⟩,⟨2,0x5311c09c99f997c93366,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x32a6721738288c71ad8c,0x110101001112,[.raw 2 0x35ddf57 8 0x132020304012d02]⟩,⟨2,0xf4404342763882b3b96,0x110101201110,[.raw 2 0x35ddf57 29 0xa330a320f310a30052f0a2e052c01271e230621041e02162819012d02]⟩,⟨2,0x2a9dfb77d90c9b62aa0e,0x1000120111100,[.raw 2 0x1fdf55f 14 0x134012f012d0224020c0a012c02]⟩,⟨2,0x2903785896baa6c582e0,0x110101010021,[.raw 2 0x35dddfd 12 0x1330131012c06012f020c04]⟩,⟨2,0x1a0dd1d528a6b43a5bcc,0x110101010201,[.raw 2 0x35dddfd 12 0x1340132012d06012f020c04]⟩,⟨2,0xc6499a19eb705861e22,0x120111100,[.raw 2 0x3fdf55f 14 0x134012f012d022408012c020c04]⟩,⟨2,0x13c5cd0afcfa2ef9d130,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d020a330a320f310a30052f0a2e052c01271e230621041e02162819]⟩,⟨2,0x3b07b2e1df2b77e65ce,0x1001010121100,[.raw 2 0x1f7775f 16 0x134012f012d020c0801330131012c06]⟩,⟨2,0x5e2d09ab9002feae70,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020132020304]⟩,⟨2,0xaf4c5e7ae362f1d6382,0x1001010101120,[.raw 2 0x1f7775f 12 0x12f020c0401330131012c06]⟩,⟨2,0x25891fdd684e810213c,0x1001010101210,[.raw 2 0x1f77777 12 0x12f020c0401340132012d06]⟩,⟨2,0x583d5c8358e49b4580a,0x100101210001,[.raw 2 0x37dddfd 18 0x131012e012d0206080133012f012c020c08]⟩,⟨2,0x3f4f70502b3bc985d70,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8793.length) := [(0x139fad4e7d80de3238b90,3,14),(0x803837acd8a7d7fa5344,3,15),(0xab3ebdfb292d8806e3c,3,18),(0xb0fd572bee9aee1b5c0c,3,26),(0xfd06b4571f8b8772b9a,3,40),(0xb4c0937e256e35e12bac,6,29),(0xa24ab3903c925eea7f28,12,13),(0x19497c86a9c89f9b9ef8,12,15),(0xc9e804e85c4a45f42b4,12,17),(0xdc86fc81fb717e0dfd40,12,26),(0xa9474b06e149b6eb52,13,40),(0x308d4ef287d7c569bc9c,14,14),(0x621dafc3d6c25fc418,14,20),(0x5acf6c84e83c3a4973a,14,39),(0xb7fc1a2257996f72da,14,40),(0x50bf6606ae3c064b30ee,14,44),(0x245bb2dd84cb5b9bd60e,15,48),(0xad1313921a839b06799a,15,49),(0x448019b9c5f32bbb5d56,18,52),(0x8cd536f6f7c71f63ac4,20,36),(0x2677b6d059a93e0cde04,20,46),(0xa71c88de125782437bc0,20,52),(0xc0ce374320677f856144,21,36),(0x288b03efc34b628a8df2,21,46),(0x64f402742e2522fa15a,21,48),(0x8f9cf435bccb8de9c9f8,22,46),(0x69f316d0ed3a84601544,22,52),(0x1de690e8a02b2458c434,24,36),(0x272d2a489e4139ba54,24,39),(0x6713ea760614989d9d7c,24,46),(0x33bc7037a29b8e02b7c8,24,48),(0x4e948e601573f4784cf0,24,49),(0x242683e6077c712d08bc,25,25),(0x6c285491cf2afd82ea02,25,45),(0x4f5a8226fa83951b08ee,25,47),(0x2b3d5b3c7c5a414b1afa,25,51),(0xcb4dae54f79f8d3692,26,45),(0x1259206e8b80563e75f90,26,46),(0x29cc2dce4c8a3f6bbdb0,27,36),(0x33d57960ac978e78d772,27,46),(0x2406b16b3491c01df132,27,48),(0x127c309ec1055c8d04a,29,38),(0xa52e3a1dc607bb59be,29,39),(0x62ce0cb1777281e876,29,42),(0x57632b5bd3c926a7be8,29,44),(0x96f6787a7402b2b19aa,29,48),(0x4e948e601573f4784cf0,29,49),(0xfe13a9c6bc43222cf16,29,52),(0x3eff8fee9cf0deaf0be4,30,46),(0xac4eaef256ae02d1828,31,31),(0x1da231fdb32d844d8fb0,31,52),(0x2f3b9b77e4b262d84b8c,32,36),(0x95d293f9f30a7b415e00,32,46),(0x5047df8e7d48127d0388,32,48),(0x10d3c028f323970c5fcda,32,49),(0x29425da97f2fd6048fce,32,51),(0x1cb0ac1eb839fc3fb778,33,36),(0x7519df3223f0f650cf84,33,49),(0x2bf9c071d750c1684958,36,38),(0x45a39e24b9e40e7727e,36,42),(0x10a4cb26081a9057dd3f,38,46),(0x168a16fd26b655e1a1e,38,47),(0x3cdf2b41680a5236270,38,49),(0x3f49d554c9060d967d,39,39),(0x1383a558c7246f416c30,39,47),(0x966de5748c28268c03f,39,51),(0xdd37d591a0cbfadd07f,39,52),(0x159bb0d0c4197981d60f,40,45),(0xa24a4e7d9057bae7bc,40,47),(0x1e415030deb8834e46fc,40,52),(0xb5b3915c00ebbad2ac5,41,48),(0x48d2edf10f76dc0a372,42,46),(0x23c830cb960515157f,42,48),(0x6fbded3325a99b9f0a2,44,44),(0xecf62d7b14778fe8292d,45,47),(0x44eff0469d72994e4c7d,49,49),(0x2038ae0dbbdbdc2bfad3,50,50)]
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
theorem conclusion : AffineWireTree.Solves t8793 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8793

namespace W113Vega13.C00.N8796
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8796
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8796.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x6acf98e0bd6eb78f6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2a91a277e824f2c620,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1d0b3ddeefcf1826d0,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404012c02]⟩,⟨2,0x22facdc5f245a731e6,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020132020304]⟩,⟨2,0x1f0f81d89ffd34fa06,0x1001010111200,[.raw 2 0x1f7757f 6 0x13602013202]⟩,⟨2,0x12da7ac28135823230,0x110101001112,[.raw 2 0x35ddf57 8 0x132020304012d02]⟩,⟨2,0x4cc70b77d6318e92,0x110101000112,[.raw 2 0x35ddfd7 8 0x13202012d020304]⟩,⟨2,0x11d0c9d1466a838c1e,0x110101010021,[.raw 2 0x35dddfd 10 0x131020a04012f020c04]⟩,⟨2,0x12bc21998d4dab95ca,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13502012e020704]⟩,⟨2,0xf353bc9f40808fd88,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f020c040131020a04]⟩,⟨2,0xcc36189429077740a,0x110101201110,[.raw 2 0x35ddf57 29 0x53405330a320a310a30052f0a2e01271e230821041e0a0a2819012d02]⟩,⟨2,0x11fda44245a339f170,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x220119bee2a09c63a,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x178944b63430b6dc2,0x1011010200011,[.raw 2 0x1d77ff5 10 0x134020a04012b020604]⟩,⟨2,0x669946efa0e63460,0x10110101120,[.raw 2 0x3dd775f 10 0x12f0224020a06013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8796.length) := [(0x475164d2d0b9a3e01c,3,15),(0x2be93a91828d9fd724,3,26),(0x3f755b3ed4949b68e4,3,33),(0x17a6edc9d6150ff57f6,3,54),(0x16fc072f1e8f8e0e1c,6,20),(0x2123b6b5cd90ae2914,6,29),(0x312bdcb9e2c70f1fc0,12,22),(0xd184f99ac6a0bf3270,12,26),(0xa1f6986ca8248efdcc,12,33),(0x2a3e5658e5c8bc94,13,13),(0x213124dbaa61dfe4a,13,40),(0x6dc9630c18b4dc21de,13,48),(0x1dc04048c9884f25b4,13,53),(0x17ebe7c0b46c9c7b04,14,14),(0x1228a34156026a5bb8,14,31),(0x2959bdedd57e2ccc8,14,39),(0xebd00bcae64ebf0,14,46),(0x26f696eb5db2b147de,14,47),(0x45f8017c60e8fca1e8,14,52),(0x183e5709146d9fbea,15,46),(0x329d927a2b841e49de,15,51),(0x220be3b50395bade2,16,51),(0xe23749c706852cc48,16,53),(0x181b9d49e604205ddc,17,36),(0x89d347bcf53a6e3fc,18,51),(0x17f51c20b1e1d602a4,21,36),(0x6cd8b9a193b37ad6,21,39),(0x1e93339c3383229ec,24,36),(0xa71aea2d3f6d475afa,24,46),(0x9a738a79fea7a1d8d6,24,48),(0x12babef986dbd16a5e,24,49),(0xfa721b86f439e1586,24,50),(0x4a13e4e94e405522a0,24,52),(0x73f431001e18116cb2,25,45),(0x65b764209012f3cdcc,25,46),(0x773669230ff4fab534,25,47),(0x5f67b8ca6ebdf437a8,25,48),(0x37c2c3af8602549354,25,49),(0x3fc08608fff3ec90f0,25,51),(0x625067cee52c1c32ca,26,46),(0x3a4de0286be08f6ab0,27,48),(0x2547855ea702cc924c,28,36),(0x17bfd880c1c83c0356,28,45),(0x4355361ff996527c,29,32),(0x1735c7fda12f4a398,29,36),(0x54c5e6657e8855de,29,38),(0x9075ecb02217d1218,29,45),(0x196165db4891374e76,30,46),(0x2408ad7f365b6dc42c,31,31),(0x46e00086b8af5cdb2a,31,46),(0xb7ce1971c0008c3ec,32,32),(0xac4b6b38a7b59a644e,32,46),(0x13e8d34523ce7c9276,32,47),(0x68b256923ae48e880c,32,48),(0x4ef53d8da14a621eac,32,49),(0x26bdba406310b2a9c4,32,51),(0x633e2efe15a2e4e19e,32,52),(0x9d8e5eaf0c8ccf9e,33,40),(0x1043684e89b3441d2,33,45),(0x2f779313a41f2f8382,33,48),(0xb7488a9aebd8aff570,35,47),(0xaa509bbc1ed7724ae,36,42),(0x2a5ffaa39e46fc1a4,38,44),(0x75567a5f36c61e35,38,48),(0xc3e63c64ee33f56b,39,47),(0x608c2fd8980d9b353,40,54),(0x229bca3908e6c9309,42,47),(0x268e4adb0930d82f66,43,43),(0xec0a168d9c372d13b,43,49),(0x1b88f87c13e9cb23be,43,51),(0x51092a0c00562c2ab3,45,45),(0x18fce1d664373988b6,45,49),(0x1086873ed2f5e3ab46,48,49),(0xef0c2dc5aee4fc341,49,51),(0x5dc71a2581799bc161,51,53),(0xe5a5865170dd47147a,52,54),(0x7ade2a1dec749bbdae,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8796 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8796

namespace W113Vega13.C00.N8797
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8797
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8797.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x18e836814aced4e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3a92781a70fd00,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d02373605301e2f01270a230c2114200819081602150a110c105519]⟩,⟨2,0xab40c395ea5c5a,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020132020304]⟩,⟨2,0x82093bbf0dd546,0x110101001112,[.raw 2 0x35ddf57 8 0x132020304012d02]⟩,⟨2,0x4c8370ad2350f8,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13502012e020704]⟩,⟨2,0xc8a1cced5f8082,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x8b53c8ab3fba1c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0x575fe6ef94b8e8,0x110201000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x24fa270b88da1e,0x110101201110,[.raw 2 0x35ddf57 29 0x373605301e2f01270a230c2114200819081602150a110c105519012d02]⟩,⟨2,0x4ddb81e1fc0f8,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8797.length) := [(0x51cb4fa85855178,3,13),(0x195e84f8fb74cac,3,14),(0x1ed70ba2ef91918,3,15),(0x6a0ffa834ebfe96,3,24),(0x395d2ed5636815c,3,31),(0x5280e0615241f48,3,33),(0x4972ee84c131c4,6,20),(0x4fce81cf1bdd9d4,6,29),(0x52c8c44cdb98690,12,14),(0x1dc2c75cda8b1e4,12,33),(0xc60eb197cf7b78,13,13),(0x2642b5b95a8b38,13,22),(0x54d28082cad580,13,29),(0x14344597ecb06,13,40),(0x1a8809a932e448,13,44),(0x16b16a57da958c6,13,48),(0x2489ad0db1f4078,13,54),(0x63389290e2ca5c,14,14),(0x150602a09b6b2c,14,20),(0x2303ee318c08674,14,24),(0x1359135bc397ba0,14,31),(0x3f69f96ba52ae,14,39),(0x2d1946a25b5390,14,48),(0x235f2e685b75124,14,54),(0xaa562c0b0b27d6,15,45),(0x11e75970340bc42,15,47),(0x1b4288ac13f0e38,15,51),(0x95b2f3bdfe51f6,16,47),(0xd085076e0bc428,17,47),(0xf1e426f392838,18,24),(0x741f6af835946c,18,51),(0x5c659c75d62fbc,19,51),(0xc2c303ee88bc60,21,47),(0x145aa5a52dffbb,24,39),(0x17bfa8ffd12267,24,40),(0x643a272107d14,24,46),(0x2ec201d368da286,24,48),(0x23d8fa1bb74eea7,24,52),(0x422a50cc31aa8dd,24,54),(0x2c25eda853ed7f2,25,45),(0x1696d0cef7e9946,25,46),(0x26dbd8191a1aaf0,25,47),(0x123d1a3b9d7e01c,25,48),(0x1369fe6c7318eb0,25,51),(0x10ef4e63d4e5be2,25,53),(0x2e7861352a7e4f2,25,54),(0x7086bc3e627194,26,51),(0xaa2a92bae6524,31,31),(0x2ba8a9c705c2c,31,40),(0xb87f9b9488ee7a,31,46),(0xff2b32cee11136,31,54),(0x754936245a3318,32,32),(0x17df67e605e0610,32,35),(0x22bb87c76f9b4c8,32,36),(0x113bf0b95d41ee8,32,43),(0x11fb2eff7709454,32,45),(0x52265c7bf8f57a,32,46),(0x2a8d0b2c1b49ae8,32,47),(0x1e3253659412640,32,48),(0x889d871e60e4bc,32,51),(0x431ac3e08a06f86,32,54),(0x1f536adee36288c,33,46),(0x1a47f28da50aa96,33,48),(0x15973fe7f472cfe,33,52),(0x3384a861f744714,33,54),(0x3e5b8074d158d8,35,51),(0x90185dddf48ce,36,42),(0x10b78c1f6817d,38,51),(0x20ce03fffd1690,40,45),(0xc59ea32d2bd4c,41,51),(0xef84b92ffd4ff,42,47),(0xead8047eadbb05,43,43),(0x144b3942b4d8682,43,45),(0x25b7dd10ec7cc9c,43,51),(0x1b497cfd0a2b2d,45,48),(0x4a820f2769b1221,46,49),(0x9ee8fb00ba953b,48,49),(0x1596b9384ff18af,49,52),(0x105ac580594bed8,49,54),(0x379f25f23377bfb,53,53)]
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
theorem conclusion : AffineWireTree.Solves t8797 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8797

namespace W113Vega13.C00.N8798
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8798
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8798.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x55f2a9578342d75810700,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x390029a5e45a5058e3e1c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020132020304]⟩,⟨2,0x78220c2830c96963a7aa,0x110101201110,[.raw 2 0x35ddf57 32 0x143537340a330f321e310f30052f0f2e05275a2328211220021d01821b012d02]⟩,⟨2,0x142f362d5bca6c4b553ec,0x110101010021,[.raw 2 0x35dddfd 12 0x1330131012c06012f020c04]⟩,⟨2,0x12f7bf84081d182e04390,0x1001010101120,[.raw 2 0x1f7775f 12 0x12f020c0401330131012c06]⟩,⟨2,0x123bb7cd26c7461a9e190,0x10210101100,[.raw 2 0x3df775f 21 0x1350205340a31041d02180211020e140c0a030f11]⟩,⟨2,0x18486934f3e6192481696,0x110101001112,[.raw 2 0x35ddf57 8 0x132020304012d02]⟩,⟨2,0x2726f5b163e784795977c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8798.length) := [(0xbd07a3aeccb21e03f9fd0,3,14),(0x43ee0eb926a5a36203450,3,24),(0x88f5e8e3100baff3f0924,3,25),(0x196b65fb5e82ea106fc40,3,26),(0x107e5900dbf3522210dd2c,3,32),(0x1a4059e1ed7b9f3658956,3,45),(0xec6c05c6cdae56fc69ab0,6,24),(0xeb0146bd5db730dd01d38,6,29),(0x15fce70687b0f9b3accfd4,6,46),(0x26349e187404a14455a68,10,24),(0x2fb007219beeef62dc228,12,13),(0xfdf8df5b06b0f13303e68,12,14),(0x4ce6199a1fd0707d03510,12,25),(0x188cf215bf1d42a39b658,12,26),(0x1e69dd619416d227f51e8,12,33),(0xa4bf06943c51e1c9ebe8c,12,45),(0x8f42935e81a8f3b135b86,12,47),(0x26a8a41fe0961d0535850,13,29),(0x8086fff60d1ff4c7493e,13,46),(0x5597b370f88456b669aa0,13,48),(0x8fafcf1b072772475d72,13,52),(0x192a73fad7d35f88c64ae,13,53),(0x1a095d02fdf9c5d8306c,14,14),(0x126f18eeebc1433e65578,14,20),(0x2053308c934e84aa5ac58,14,29),(0x3bc92f6776b815bd67358,14,31),(0x106048388db3385b7f268,15,51),(0x5557e76bc6ec6945561a,15,53),(0x6116409ff7d61fe18d0a,16,51),(0x20b4f1f86a5799199b44,17,49),(0xab82fc8272e5092ef6a0,20,33),(0x23409e2c07d14df29870,24,35),(0xbdb59e79282a799250c,24,40),(0x9f8759cf51cac183e33f8,24,44),(0x1185d9acf1b3b9e41ec934,24,46),(0xe0c2e5e146471c75478bc,24,48),(0x2fda52cf351ca209749e0,24,50),(0x15399daf461615a60194fc,24,52),(0xe76a77b0612abf50e25c,24,53),(0xc404042d5cf9e6f6040,25,45),(0x288fa87ceed6ed1e8cef2,25,46),(0x2403ac417ee26819df2c6,25,48),(0x32ada39ae89b2b9ece272,25,51),(0x9948090696454691af24,25,52),(0x4085c488fe6eab5a81d9a,26,49),(0x7e0b2e90f8f894638ab6,26,51),(0x6bd3146f2b03b04e3dcda,29,49),(0x1ea20e1d21c7b592fdd14,31,47),(0x7087a5d1ddc8285670212,32,46),(0x3327624245b4c7939b182,32,48),(0xac107f05ed00725ec97ca,32,49),(0xa6c6b731a41affedaf16,32,51),(0x5d211885ccaa2b7b8f810,32,52),(0x1bce821106320a193f998,33,36),(0x80883ca71c112bbc80910,33,46),(0x815d353c7c5b5baf4657c,33,48),(0x164423721d8493f6708fc,33,52),(0x4eef46f7a24f586059804,33,53),(0x505b421847c5660ed2b18,35,43),(0x2409f34bb38c541f953d6c,35,45),(0x27ee3a4499d898efef4dc4,35,47),(0x29e6c6cfc5a15d60e2ad8,36,45),(0x3a2f85c6e5db001d59846,36,47),(0x6b6cf39b7de6caa492e6,38,53),(0x1456339e571ac127dd6f,40,51),(0xcfd22b3c0ada2dcca38,41,51),(0x41536733bc022509c297c,43,49),(0x157845b520e9be522e9c46,43,51),(0xc345d76859e7556667f7,45,48),(0xa8a9f533347272982f071,45,49),(0x50fd3bf7d9a1a424b7915,46,47),(0x333a4a24a4d9a625ea8e6,46,49),(0x3aae0c1fdf58e47006b61,47,49),(0xb7500310aff0d0a7bb92,47,50),(0xd9cbacd071b1e7d0e31d,47,52),(0x81bb4ca235b50af4d221,48,51),(0x603f88e6ed19e373ce6db,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xf91510cd2ec7d65cdcf8,![1,-3,-4,0,2,2,-1,0,-1,0,1,-1,-2]),(0x8b40e3dfd311bbaa5b60,![1,0,-1,-1,-2,1,-1,4,-3,3,-1,-2,2]),(0xee0288f3241631952b70,![0,1,4,4,-2,-3,1,-3,1,0,-1,4,0]),(0x3bf65a09a150dccdcc3bc,![2,1,0,3,0,-4,-1,2,1,0,2,1,1]),(0xf06f105d41309f4568,![17,-10,-17,22,1,21,-40,-7,-17,-20,-13,38,2]),(0x10ec38464c28b3f8888,![21,21,-31,-11,40,-18,16,-24,-4,11,-24,4,28])]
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
theorem conclusion : AffineWireTree.Solves t8798 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8798

namespace W113Vega13.C00.N8805
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8805
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8805.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3aba312270e4,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1d00308eeb52,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201370132012f06]⟩,⟨2,0x732ef3f3a66,0x201001010011,[.raw 2 0x3f7ddf5 31 0x1350205390a360a332d2e1e2d012614240c1f02180c10020f040e460c4b1b]⟩,⟨2,0x6bc456808b0,0x101001020011,[.raw 2 0x377dff5 10 0x1350201360224020206]⟩,⟨2,0x1bba585b21a2,0x101001010021,[.raw 2 0x377ddfd 14 0x1350201360132012f0224020c0a]⟩,⟨2,0x1115b24820d0,0x1001010101120,[.raw 2 0x1f7775f 12 0x12f020c0401360132013106]⟩,⟨2,0xa9389aa1288,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13402012e020704]⟩,⟨2,0x8b59d0ec0c,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d020a3905380f36143214310a2f232e022714230c210a1902163719]⟩,⟨2,0x19dc286b8d32,0x110101011002,[.raw 2 0x35ddd7f 12 0x138020132012f012d020c08]⟩,⟨2,0x79dde532118,0x110101201110,[.raw 2 0x35ddf57 29 0xa3905380f36143214310a2f232e022714230c210a1902163719012d02]⟩,⟨2,0x5d0cacc7af2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8805.length) := [(0x59371f940f8e,4,48),(0x7ef39fb1e8d0,12,14),(0x4fcfb6d12a74,12,33),(0x15f0ae8f230c,13,48),(0x116d013a3cb4,13,51),(0x6ae12778ab04,13,55),(0x12a6365b772c,14,20),(0x1627779c2044,14,22),(0x43446463a63c,14,36),(0x7843e3aea2a,14,48),(0x66d8edd40aee,14,51),(0x2d44fd1ffa9e,14,55),(0x2dcd1e850340,15,36),(0x2926757af142,16,47),(0x6a82efa776,16,57),(0x73b07832d3bc,17,36),(0x1b8c16003b34,18,36),(0x2fd612626ca,18,47),(0x2d9a7a7f85cc,18,54),(0x11d3a4f97930,19,45),(0x28caf8e7eb40,19,57),(0x2fd23f9c9f3c,21,24),(0x633bf39c244,21,29),(0x1c7669c36d28,21,32),(0x382dc6fdc1d2,21,50),(0x14851b197354,22,24),(0x14fb6e2a13f8,22,33),(0x1b5c25d5867a,22,45),(0x2dc8d2771758,22,47),(0x197a643ffbb4,24,25),(0x1f591bcc2bc4,24,36),(0x10026ed57eb2,24,44),(0x6095b840764,24,46),(0x6eb1944ed89c,24,48),(0x4bf23c98998a,24,51),(0x50f630cfc08e,24,55),(0x50123c86aae4,24,56),(0x1a037d029014,25,45),(0x12883eb2ea66,25,47),(0x31f959845182,25,53),(0x319bf76eb666,25,57),(0x9aa9c0b5e78,27,51),(0x530acfb1224,27,56),(0x4be62f08a46,28,45),(0x2012ee1b925c,29,29),(0x304cbc84efb6,29,51),(0x5467d904534,29,54),(0x53fde0a43bc,29,56),(0x4b4239519444,29,57),(0x72d182413130,31,36),(0x1099cf33783a,31,46),(0x1a028009d0c,32,32),(0x2beaf5d9a092,32,45),(0xff0fbe2cf2e,32,46),(0x368acc3e61f0,32,47),(0x1fd6b1226f12,32,50),(0x5082420940ce,32,51),(0x65571937f48,32,56),(0x801bb0a82f4,32,57),(0x7f7db28f7384,33,46),(0x4b677bf864ce,33,48),(0x9b77e6a6f1cc,33,51),(0x8c44387f7214,33,55),(0xe085fbaecb0a,35,45),(0x987a5d33174a,35,57),(0x154cec9f6b60,36,40),(0x113e4cc952e9e,36,46),(0x4bd373956ba,40,47),(0x28705c7f0a7,41,47),(0xd58f34859a28,43,43),(0x713af82ec891,45,45),(0x7889fa2356b1,45,46),(0x338bd3fdef70,45,53),(0x129da077a521d,46,54),(0x1508ad7c33f80,46,57),(0x85d71b479b22,48,54),(0x18fd5f6145a2,50,54),(0x638d0246cbaa,51,54),(0xd87b74d1051,52,57),(0x16a8f77cd51f,53,57),(0x68e25e77c5b4,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t8805 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8805

namespace W113Vega13.C00.N8806
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8806
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8806.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x6c70e713f30,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x16f86002ab2,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201370132012f06]⟩,⟨2,0xbd60400f50,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d0205360a3205310530052f0f2e01270a241423082104191e17]⟩,⟨2,0x48f61f6ad2a,0x1001210111000,[.raw 2 0x1f7757f 27 0xa3905370a36053305310f30052f052d1424081802101e17013202]⟩,⟨2,0x2a06e87f0dc,0x110201000111,[.raw 2 0x35fdfd5 27 0x132020a3905370a36053305310f30052f052d1424081802101e17]⟩,⟨2,0x5960470b6b8,0x110101011002,[.raw 2 0x35ddd7f 12 0x138020132012f012d020c08]⟩,⟨2,0x1578286b700,0x1001010102110,[.raw 2 0x1f777d7 8 0x12f020c04013802]⟩,⟨2,0x1b3c3a4a52c,0x1201001010011,[.raw 2 0x1f7ddf5 32 0x1340219390a361433232f552e282d02265a240420141f021e04150e0f01871b]⟩,⟨2,0x34a618726ee,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x9020e2ede0,0x112010000111,[.raw 2 0x35f7fd5 8 0x139020204013002]⟩,⟨2,0x1a2b92f0be8,0x210110101100,[.raw 2 0x3dd775f 32 0x19390a361433232f552e282d02265a240420141f021e04150e0f01871b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8806.length) := [(0x19734a6c6084,3,13),(0x15e4a017c178,6,29),(0x331b9af2ce0,12,15),(0x25d0bf1729c8,12,24),(0x12629f752790,12,26),(0xbbd343889a,13,46),(0xcc2c77d844e,13,48),(0x7af27507c28,13,55),(0x9efe261162,13,57),(0x413819d4d90,14,14),(0x9355ed6f50,14,20),(0x161f778df4,14,39),(0xdacba79e234,14,57),(0x247e38a84c8,15,36),(0xaeab06f28b8,15,47),(0x1b0096293f4,16,36),(0x1321ab33132,16,54),(0x79b1600d5d0,18,36),(0x29e29cfabd8,18,54),(0x699a0954cf6,20,54),(0x12041c5dbc0,21,25),(0x35c81f973e0,21,32),(0x3cc08337b10,21,47),(0xa8ac09e7cc,22,32),(0x83a5ca43c4,22,33),(0x8cbcf29c400,22,36),(0x14c7b7fae5e,22,47),(0x13486f55c24,22,49),(0x2a3de11707c,22,54),(0x17cd650eb42,23,54),(0x25728ba7cc,24,25),(0x1143424b3e30,24,35),(0x1dd6275653e0,24,48),(0x9469fabe782,24,51),(0x600a66fb43e,24,54),(0x1422dc1feb96,24,57),(0x11ca1ea6018,25,29),(0x2cb1db6ab8,25,45),(0x7f5c5e72e9a,25,47),(0x10d8612d0c54,25,50),(0x2a445629990,25,53),(0x1a820da6794,26,35),(0x53f2e973d22,29,53),(0x3393ba4ed5a,30,47),(0x407b11810de,31,47),(0x1f27332ea30,31,54),(0xc90d6ebb45a,31,56),(0x594bf94e9a,31,57),(0x860b64e9b4c,32,36),(0xd7a0aa791d0,32,45),(0x14fa45d87b66,32,46),(0xdab550ae674,32,47),(0xe2414793740,32,48),(0x4d7c48cf46,32,51),(0x1fea48d06f4,32,56),(0x30a59c5db98,33,35),(0x2aa2270d18c8,33,36),(0x1b62362ae41a,33,46),(0x82d86544474,33,47),(0xe72ec79028,33,49),(0x11f8ec171140,33,52),(0x2bc397eed64,33,55),(0x14ebb3ae341e,35,43),(0x37c468bc741a,35,45),(0x42e16bb9980,35,47),(0x31753b22fdc,36,38),(0x1def5b6fa88,36,40),(0x38ea6d03e63,43,45),(0xbb44dd28a8b,45,45),(0x172d3340939b,46,49),(0x538b45875f4,47,57),(0xfa840fec985,48,53),(0x20ca56a1702,49,53),(0x957f4733052,49,56),(0x21167e544c22,51,54),(0x117ed635ef79,52,52),(0x22ddb86717eb,54,55),(0x8aeb4ea38c6,54,57),(0x641afc5d2fc,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t8806 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8806

namespace W113Vega13.C00.N8808
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8808
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8808.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x6416087e54,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201370132012f06]⟩,⟨2,0x124e358798,0x1001010100120,[.raw 2 0x1f777df 14 0x138020137013601320131012f0a]⟩,⟨2,0x2fa53421c,0x1001010200110,[.raw 2 0x1f77fd7 25 0x138020a3705360531142e052d02210220041f041c08191915]⟩,⟨2,0x5ff4ba7bc0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1cc7ef5454,0x1001010101120,[.raw 2 0x1f7775f 12 0x12f020c0401360132013106]⟩,⟨2,0xc838654d0,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d0205360a3205310530052f0f2e01270a241423082104191e17]⟩,⟨2,0x281e2a7a84,0x110101011021,[.raw 2 0x35ddd7d 14 0x137013601320131012f0a013802]⟩,⟨2,0x82472b3b4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x114d2149ce,0x201001010011,[.raw 2 0x3f7ddf5 34 0x13502413923370536053301a52e412d0128018c240c1f1a1832100c0f340e01ff1b]⟩,⟨2,0x5ab1d9318,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13402012e020704]⟩,⟨2,0x793185c18,0x101001020011,[.raw 2 0x377dff5 10 0x1350201360224020206]⟩,⟨2,0x1236c5839e,0x101001010021,[.raw 2 0x377ddfd 14 0x1350201360132012f0224020c0a]⟩,⟨2,0x331c8727c,0x1010110121100,[.raw 2 0x1dd775f 10 0x1360224020206013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8808.length) := [(0x7af4337920,3,33),(0x92206561cc,3,54),(0xe79c2d8d70,4,48),(0x1d729d77e2,12,56),(0xde27b24e3a,13,48),(0x17c7134a64,13,51),(0x93e6f305dc,13,55),(0x8dea1f024,14,14),(0x38c0b97548,14,22),(0x12231ab54ec,14,36),(0x1567b155dd8,14,51),(0x95883ef382,14,55),(0x1c5793df78,15,55),(0x338f4d6ee0,15,56),(0x72a57c45a8,17,56),(0x8f61937a88,18,36),(0x62a7a2116,18,45),(0x1fa5825f5e,18,54),(0x2d5f63bde8,21,24),(0x2f0a507c4c,21,32),(0x240eb48020,21,50),(0x3fd68d9968,21,56),(0x75f2eb7cd8,22,24),(0x325a87990,22,33),(0x6953bbb89c,22,54),(0x54ed15c3d0,22,56),(0x338b024858,24,25),(0xfc53df2b4,24,29),(0x1f1b9d54ab0,24,36),(0xe22bf45fac,24,44),(0xfab2f3d4a2,24,46),(0x11333fed822,24,48),(0xa45b233c32,24,51),(0x19923a146,24,54),(0x128ff684290,24,55),(0x160af1e710,25,45),(0x24ce712850,26,56),(0x23329e7b7c,29,29),(0x6b07ec6b8,29,50),(0xd0b281762,29,57),(0x1c5793df78,31,51),(0x41fe2beb8,32,32),(0x8f81b64aac,32,45),(0x5760f51ba0,32,46),(0x60a593e06c,32,48),(0x15c67104cc,32,50),(0x6fac0510a6,32,56),(0x910af5f7a8,33,46),(0x66540995ba,33,48),(0xad4a476d58,33,51),(0x195f748f5ce,33,55),(0x347a7ec7524,35,45),(0xa3b631882,36,39),(0x993d589a2,36,40),(0x2a7bc5a4bda,36,46),(0x19a9cbdc472,36,51),(0x73e13b3e4,36,55),(0x18fb330d9ca,36,57),(0x148d687867c,43,43),(0x4f2280992e,43,45),(0x10427bc4bad,45,45),(0x13d19d3e0b2,45,48),(0xc40383b8bf,45,49),(0x32cfcfdafd,45,52),(0x11d9de7d202,46,54),(0x27993bb214b,46,57),(0xac54133944,47,49),(0x4ab5842853,47,53),(0xbf759c0bb9,47,57),(0x5fbe2cecf0,48,49),(0xe9e4546d9c,48,53),(0x1001e473,48,56),(0x130bd339acf,48,57),(0x1e4dc918c6a,51,54),(0x2a6ca5e06a,51,57),(0x28a5dc8a2f,52,54),(0x3466a0c810,53,53),(0xc332ba69b3,54,55),(0x51eccdbfde,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t8808 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8808

namespace W113Vega13.C00.N8809
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8809.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1950d049cf400c28,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d0205360a3205310530052f0f2e01270a241423082104191e17]⟩,⟨2,0x3ac995e9e6c542a2,0x1001010110002,[.raw 2 0x1f775ff 10 0x12d0201370132012f06]⟩,⟨2,0x4738c5e590fd7364,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1bc631b110966128,0x110101011021,[.raw 2 0x35ddd7d 14 0x137013601320131012f0a013802]⟩,⟨2,0x1b2500e186f402a2,0x110101211001,[.raw 2 0x35ddd7d 25 0xa3705360531142e052d02210220041f041c08191915013802]⟩,⟨2,0x2aa521ed3a3f26aa,0x1001210111000,[.raw 2 0x1f7757f 27 0xa39053714360f3305310f30052f052d1424081802101e17013202]⟩,⟨2,0x9e8085e22359bec,0x1001010100120,[.raw 2 0x1f777df 14 0x138020137013601320131012f0a]⟩,⟨2,0x11821754469c5b90,0x1201001010011,[.raw 2 0x1f7ddf5 32 0x1340219390a3823362333192f552e322d022646240420181f061e0a0f01871b]⟩,⟨2,0x2c080b89d8294fd0,0x110201000111,[.raw 2 0x35fdfd5 27 0x132020a39053714360f3305310f30052f052d1424081802101e17]⟩,⟨2,0x5baf4979e93644a,0x112010000111,[.raw 2 0x35f7fd5 23 0xf390a360a33052f052d022102200218040e0f13013002]⟩,⟨2,0x24fed585667a8ba,0x210110101100,[.raw 2 0x3dd775f 32 0x19390a3823362333192f552e322d022646240420181f061e0a0f01871b013402]⟩,⟨2,0x14f1be154a8725a6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x4abb131d83e3b64,0x2001010100110,[.raw 2 0x3f777d7 6 0x13802013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8809.length) := [(0x96d56dec22326f20,3,13),(0x3d57dac89febf78,3,33),(0x122aac8d1c0874f3c,6,29),(0x3e6d6502d18fb068,13,22),(0x53675e6a66776fa2,13,46),(0x1110ee288a092eb64,13,48),(0x5b1a2267c204a242,13,51),(0x5b123e8ea4e5e,13,53),(0xb75306d3138a1eb4,13,55),(0x98873d3adee49348,13,57),(0xd98c5ad9f5a084c,14,14),(0x24b7933008e077c,14,39),(0x33f0d042a20d0802,14,51),(0x1914552e4f8d1dd2,14,54),(0x2438cf073475f05a,14,57),(0x1e68c97cc97301ae,15,47),(0x179bf5dc8de0e9e,15,51),(0x4a13987132dea4ce,15,55),(0xc11cd345a644604,16,56),(0x234a8155d71b58c0,17,36),(0x26b0869ef4560cd4,17,49),(0x5f03689695faf89c,17,54),(0x18e14609faa4ddb6,17,56),(0x2ae736e6a4f1166a,18,45),(0x155695eaac4a84fc,19,53),(0x6e4be185146dea4,20,53),(0x1f9901c00f075d1c,21,45),(0x78c9ad470d70a2c,22,32),(0x28f05418771e63cc,22,49),(0x1ced49cf1b66d3e6,22,54),(0x189a7d65faee43ec,22,56),(0x342889fdaba489c4,24,35),(0x7f8afc84dc122f4,24,39),(0xdfadf625b52cdc1a,24,46),(0xe2bbcea6cbda4b18,24,48),(0xe3a5c10491981c6,24,49),(0x7643116f9422df84,24,52),(0x5ad1f0118140a7d6,24,55),(0x485968a62308cb12,24,57),(0x76afa92130487acc,25,32),(0x2eedc6a6f56dde70,25,48),(0x4bcb71054e049ee,25,53),(0x1246ffb0dc8ce8fe,25,57),(0x628ecd9a771f524,26,52),(0x458bcdefc7403322,26,54),(0x17738c95c485d056,26,56),(0x250efa2c3604200a,27,54),(0x7ee6d0fdf4ea8c00,28,36),(0x29bc22628f6c34b0,29,53),(0x1b304458925cb44c,31,31),(0x265740d04431d4b8,31,54),(0x1205f0dcaa4c38b4,31,55),(0x114cf9a71868b822,32,45),(0x12e815e74000cbb50,32,46),(0xbeaedac2c9a7c91e,32,48),(0x994ba161b348e3b0,32,57),(0x178ba7ba89bd552,33,39),(0xe2621f300fd32216,33,46),(0x702435f5d726a290,33,52),(0x5f5a8c1999007fd2,33,53),(0x9613061649b3011e,33,55),(0x50d59a28c10718e,33,57),(0x18b7d4f8b40db9a32,35,43),(0x1b240a9d831ff62a,35,45),(0x109fc1182b37ff9a,36,38),(0x104b12f90772ffb6,36,39),(0x6660ef630b968ffa,36,47),(0x16ea845d963b73f0,38,51),(0xc37535838babf1b,38,54),(0x755b09e49d527da,39,54),(0x7bf8edc1d86618a,40,54),(0x53d6a41b17595c3,41,53),(0xbd7c9a8d430b8d3,43,52),(0x1396953f964f92649,45,45),(0x3b05e6a762b248b,48,49),(0x7ae2696bc1ad5c84,52,52),(0xcce8d860d23c2b81,56,56)]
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
theorem conclusion : AffineWireTree.Solves t8809 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8809

namespace W113Vega13.C00.N8810
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8810
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8810.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xe01a56360e2fec22bb7d320,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020132020304]⟩,⟨2,0x16c3626a092f15deb7c1b70,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013202]⟩,⟨2,0x1131faf0737507a89b9e6c98,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x4bfd24cc081f022e1682320,0x1001010100120,[.raw 2 0x1f777df 14 0x137020c04013601320131020308]⟩,⟨2,0x4d3bd683362f57ec6b784f0,0x110101011021,[.raw 2 0x35ddd7d 14 0x136013201310203080137020c04]⟩,⟨2,0x4687f2cacb6ea39b3d85f88,0x1001010210001,[.raw 2 0x1f77dfd 27 0x12d0205360a3205310530052f0f2e01270a241423082104191e17]⟩,⟨2,0x18b6e81c02e442dd07d6608,0x101001020011,[.raw 2 0x377dff5 10 0x1350201360224020206]⟩,⟨2,0x627b68e3920da74369b030,0x110101211001,[.raw 2 0x35ddd7d 16 0x1360131012e020602000a0137020c04]⟩,⟨2,0x29b41c9e0c8808e72feb970,0x110101001112,[.raw 2 0x35ddf57 8 0x132020304012d02]⟩,⟨2,0x2f7a4a860c1358bbbf98178,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1139a8e3bdc547c0b1c9484,0x1010110121100,[.raw 2 0x1dd775f 10 0x1360224020206013502]⟩,⟨2,0x1bda30d7e882711fc960c10,0x210110101100,[.raw 2 0x3dd775f 27 0x7d371936193301af2e192d0428012632243c1f320f02ac15013402]⟩,⟨2,0x7389ee032a405740bce4ec,0x1010110101120,[.raw 2 0x1dd775f 14 0x1360132012f0224020c0a013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8810.length) := [(0x55e083356c12aa71c3a3be0,3,14),(0x7d367fce437cb266405cec0,3,32),(0x185c2096acf2dd6fc7d46c20,3,33),(0x4375b1a208d1d95636c9700,6,20),(0xbff29b53086e29a0386f3640,6,46),(0x23b6f0c3b5d971930dfcca80,12,14),(0x41a999f5238c2a3400ffb08,12,24),(0x86522a2876ff965d079f780,12,26),(0x1ba0baf508ad61b4fc92fa60,12,31),(0x28b4a5ea35b54be64d8ecfb0,12,33),(0x13a4adfbffa80758cac8b0,13,22),(0xac79b00d1443ddb7c8c7238,13,46),(0x3fc62919d50950f2e7f05d78,13,48),(0x5720d6c39409e0a6977ad00,14,14),(0x71a89b374dc96bde2667ac0,14,20),(0x1ce1949e7a721885966ff570,14,51),(0xd1ff179486cd4ff695ff48,14,52),(0xe3fc907f6966b2d0f911150,18,54),(0x50a48fef247153b2d336610,21,24),(0x189d7eaa21ea9f7f8f9f3940,22,24),(0x6c4997c67d0d9892eb68320,22,32),(0x5c2042822be85713cc39da0,22,49),(0xa4e72a1587b248e9cbe3dc4,22,54),(0x7790a4d027a9959e3dac500,24,25),(0x19a63b363a44b8ad0feda4c0,24,35),(0x6b4d67337f123c9bd24b046c,24,36),(0xcbac02f03878ba6811002f8,24,44),(0x68fedf94fc7b8c6b3d8967d0,24,46),(0x4cd5a26222afa2e0754f7508,24,48),(0x27b34368dd727b4948434570,24,51),(0x2178fada7b988e9f79192ec4,24,52),(0x283abe0f3eace8a0def02c0,25,46),(0x913cb84b18bf553e1983634,25,54),(0xd19ba6cc004426883975ca8,25,55),(0x12ec2d452561e0e41bea837c,26,36),(0x4047285c910fef7cf9bee20,27,36),(0x169d389dbf153b807f34b784,28,36),(0x3ee1cb5df6c8e06fc4e8ef4,28,49),(0x36de525edc3ca3596a975e0,28,54),(0x68c4cdde6fe67411f3900f8,29,33),(0x22de7eb9e7f2da841c54120,29,53),(0x1134a908a835765f1c4568cc,32,36),(0xf7a7b7ac1d404358fdd9cc4,32,45),(0x1b46bbea6a76a5d1f0cdd254,32,46),(0x59efe335b54914f2c095564,32,47),(0xfc7d16b7ab7a4ce072286b4,32,48),(0x4698f935b9cac0fbd0a9388,32,49),(0x11c50a22076c5313b244f0cc,33,46),(0xc2b10880a86a0769e1e600c,33,48),(0xe14ba9cc04c4765fbd5eed4,33,51),(0x190dfe7a55deb4a49f3ad708,33,52),(0x434e645c4c69353dfdd97a38,35,45),(0x143f3e4b62ca9a5431d2a918,35,55),(0x494cb07d11a3560bcbd4a3a,36,38),(0x2adae6f6fab828b1dcacb6e,36,47),(0x4dd691421b602606f89420,39,54),(0xf75b45cc8afd62b540b4c,39,55),(0xe5539dab23f082c30767aa,40,53),(0x1c4458964d46ed10a1b34,40,54),(0x8ddad9fc82e18f76b48a10,40,55),(0x1f652815f4a8acb18aaea6bc,45,45),(0x5e5a33a7af49c7d6465b088,45,48),(0x1ff095aa29bca7878f4fca00,45,52),(0x7d0017d58e6e466e427412c,45,55),(0x3d2538b50b69ec2dc12b2d7,46,49),(0x5b89a2ea3a00184f53ddb23,46,53),(0x2000f797fb0e7dacef89cffa,46,54),(0x25c1619b566657bae4cbbf8c,46,55),(0x85b51f8927c42e1216b35e4,47,54),(0x1c5ebe91029811698778b907,48,49),(0x1be3c969a75c4714adb2896b,48,53),(0x839e07f332f8ef1c94cb50,48,54),(0x953049f85e72c6283c7d3d0,51,55),(0x89219e3a2ae6b02533b0cc8,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x91ad5e87bd172bbea2790,![40,-16,-1,-30,-2,10,-13,7,-11,-11,1,-1,30]),(0x1abee595fad3209d0938b0,![19,8,-7,18,-4,-40,-22,21,-3,-3,34,31,0]),(0x1a69e71a54b83337df3fc0,![19,-7,5,12,-4,-40,18,30,13,13,27,-11,0]),(0x3fc01f9b66c87d32ae710,![12,5,-4,25,40,-24,-12,-39,-4,-4,20,27,5])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t8810 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8810

namespace W113Vega13.C00.N8812
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8812
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8812.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3e10f,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1ae7b,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x205fd,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f020c040131020a04]⟩,⟨2,3358,0x1210110101100,[.raw 2 0x1dd775f 10 0x12e020c020706013502]⟩,⟨2,0x26b0c,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020132020304]⟩,⟨2,69570,0x1001010210001,[.raw 2 0x1f77dfd 25 0x12d0205320530052f0a2e012714241e230821021d02191e15]⟩,⟨2,56968,0x110101001112,[.raw 2 0x35ddf57 8 0x132020304012d02]⟩,⟨2,0x19d5c,0x201001010011,[.raw 2 0x3f7ddf5 10 0x13502012e020c020706]⟩,⟨2,29185,0x101001010021,[.raw 2 0x377ddfd 12 0x13502012f0224020c020a08]⟩,⟨2,10959,0x110101010021,[.raw 2 0x35dddfd 10 0x131020a04012f020c04]⟩,⟨2,11386,0x110101000112,[.raw 2 0x35ddfd7 8 0x13202012d020304]⟩,⟨2,44548,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x13402012e020704]⟩,⟨2,9224,0x110101201110,[.raw 2 0x35ddf57 25 0x5320530052f0a2e012714241e230821021d02191e15012d02]⟩,⟨2,3475,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8812.length) := [(14498,0,0),(29616,0,1),(29334,0,2),(29464,0,3),(28953,0,4),(29064,0,5),(29887,0,6),(29348,0,7),(28865,0,8),(29353,0,9),(28853,0,10),(29533,0,11),(29035,0,12),(14495,1,1),(29260,1,2),(29063,1,3),(29584,1,4),(29361,1,5),(28647,1,6),(29102,1,7),(29648,1,8),(29113,1,9),(29665,1,10),(28977,1,11),(29431,1,12),(14655,2,2),(29226,2,3),(29351,2,4),(29250,2,5),(29174,2,6),(29214,2,7),(29343,2,8),(29190,2,9),(29331,2,10),(29192,2,11),(0x107d19,2,12),(14002,2,46),(14526,3,3),(29449,3,4),(29309,3,5),(28826,3,6),(29214,3,7),(29538,3,8),(29225,3,9),(0x255640,3,10),(29099,3,11),(29437,3,12),(0x9b791,3,14),(41059,3,15),(87833,3,36),(0x38b34,3,45),(0xa5292,3,55),(14454,4,4),(28994,4,5),(29901,4,6),(29303,4,7),(28904,4,8),(29419,4,9),(28893,4,10),(29656,4,11),(0xa1df4,4,12),(0x2c74d5,4,46),(0x4c3360,4,48),(14177,5,5),(30020,5,6),(29072,5,7),(29321,5,8),(29378,5,9),(29067,5,10),(30374,5,11),(28931,5,12),(13886,6,6),(29264,6,7),(29792,6,8),(29087,6,9),(30017,6,10),(28159,6,11),(29863,6,12),(14577,7,7),(29437,7,8),(29218,7,9),(29365,7,10),(29506,7,11),(29217,7,12),(14414,8,8),(29357,8,9),(28782,8,10),(29317,8,11),(29066,8,12),(14618,9,9),(29361,9,10),(29131,9,11),(29343,9,12),(14347,10,10),(29587,10,11),(0xdfc02,10,12),(0x3879f,10,14),(0xd8cbe,10,43),(0x91eb2,10,46),(0xe99f8,10,52),(97177,10,54),(13956,11,11),(29755,11,12),(14517,12,12),(0x9cf78,12,14),(0xbdfbc,12,33),(0xfb02e,12,45),(0x23ab17,12,47),(0x4985c1,12,55),(17015,14,20),(23984,14,31),(0xab907,14,36),(2756,14,39),(14662,14,46),(70574,14,50),(34787,15,22),(0x5d676,15,36),(0x28b41,15,46),(88315,21,53),(0x57828,22,24),(35288,22,33),(16739,22,47),(0xf1357,24,35),(0x179612,24,36),(0x8749c,24,44),(0x1f0d4,24,46),(0xaec4a,24,48),(0x3b4d5,24,49),(0xb2ebb,24,51),(0x31132,29,53),(40336,29,54),(0x1a139,31,31),(0x873c1,32,36),(0x2bd03,32,46),(51677,33,36),(2532,33,40),(0x56ed4,33,51),(0x1c0c61,35,45),(0xc9f56,35,47),(89300,35,55),(0x7c081,36,43),(0x70c3b,36,45),(0x16deeb,36,46),(0x5dd66,36,55),(0xde232,43,45),(0x3069c,45,45),(4535,45,47),(26782,45,49),(0xc068a,45,55),(0x220c7e,46,47),(0x28606e,46,55),(82598,47,51),(0x7db5b,47,54),(0xca6fd,47,55),(0x2bbcd,48,55),(0xb0a13,49,55),(61268,54,55),(81711,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(66614,![1,0,0,4,0,0,-4,0,-3,-3,-1,4,4]),(26246,![4,1,1,4,0,-3,2,2,0,1,2,-3,2]),(20246,![0,4,4,-4,-3,-1,-1,0,1,0,-2,-1,4]),(1371,![18,-17,-1,-18,9,-40,-9,-19,29,-1,22,37,-1]),(12601,![2,-2,0,-1,2,2,-4,0,1,0,2,-3,2]),(642,![16,-16,-3,-11,17,24,-40,1,14,-5,21,-32,17])]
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
theorem conclusion : AffineWireTree.Solves t8812 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8812

namespace W113Vega13.C00.N8814
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8814
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8814.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1b327,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f020c040131020a04]⟩,⟨2,0x1ff01,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020132020304]⟩,⟨2,41788,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d020f310530052f0a2e01270a24142306210220021602150a0a1e19]⟩,⟨2,0x46faa,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,74538,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013202]⟩,⟨2,0x1dd55,0x110101001112,[.raw 2 0x35ddf57 8 0x132020304012d02]⟩,⟨2,86913,0x201001010011,[.raw 2 0x3f7ddf5 30 0x13502233805375f2e1e2d012846240c1f0c1816100c0f180e460c019619]⟩,⟨2,39001,0x1201001010011,[.raw 2 0x1f7ddf5 30 0x134020a382337232f552e322d02265a240420141f061e0a0f040e018719]⟩,⟨2,6391,0x110101010021,[.raw 2 0x35dddfd 10 0x131020a04012f020c04]⟩,⟨2,58485,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,26490,0x110101201110,[.raw 2 0x35ddf57 29 0xf310530052f0a2e01270a24142306210220021602150a0a1e19012d02]⟩,⟨2,11252,0x110101211000,[.raw 2 0x35ddd7f 18 0x1380131012e020a080132012f012d020c08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8814.length) := [(4399,0,0),(8731,0,1),(8281,0,2),(7699,0,3),(8916,0,4),(7765,0,5),(10401,0,6),(9494,0,7),(10598,0,8),(10539,0,9),(9113,0,10),(8559,0,11),(8390,0,12),(4624,1,1),(9662,1,2),(8782,1,3),(8885,1,4),(9482,1,5),(9178,1,6),(8085,1,7),(8683,1,8),(8768,1,9),(8300,1,10),(9604,1,11),(9093,1,12),(5301,2,2),(9371,2,3),(8329,2,4),(8612,2,5),(10190,2,6),(7832,2,7),(8889,2,8),(8863,2,9),(7636,2,10),(10172,2,11),(9672,2,12),(0x2a1fa,2,46),(0x14f30c,2,48),(0x268a08,2,55),(2852,3,3),(8587,3,4),(8511,3,5),(12262,3,6),(6878,3,7),(11550,3,8),(11736,3,9),(7382,3,10),(8284,3,11),(0x1463c8,3,12),(42909,3,24),(0x19624a,3,36),(4549,4,4),(8174,4,5),(9524,4,6),(9720,4,7),(9736,4,8),(9663,4,9),(9310,4,10),(9012,4,11),(8755,4,12),(0x614c3,4,46),(0x3a035c,4,48),(4468,5,5),(9537,5,6),(10470,5,7),(9606,5,8),(9123,5,9),(9637,5,10),(8791,5,11),(8837,5,12),(3449,6,6),(8770,6,7),(6516,6,8),(6674,6,9),(8609,6,10),(10640,6,11),(10060,6,12),(4191,7,7),(9959,7,8),(10328,7,9),(9395,7,10),(7210,7,11),(8108,7,12),(3586,8,8),(7294,8,9),(9599,8,10),(9675,8,11),(9387,8,12),(3683,9,9),(9838,9,10),(9751,9,11),(9425,9,12),(4615,10,10),(8475,10,11),(8095,10,12),(0x1b6b1e,10,36),(0xeafd0,10,43),(0x54896,10,47),(0x6deb9,10,49),(0x68a44,10,55),(4413,11,11),(9578,11,12),(4578,12,12),(0xff8df,12,14),(0x40cf0,12,22),(0xd4b44,12,24),(0x1b239,12,31),(0x25108,12,33),(0x2b337,12,47),(32166,13,14),(31177,13,29),(0x5a8af,13,48),(22566,13,54),(33785,14,14),(0x18e8c,14,20),(31751,14,31),(0x2d87d,14,33),(0xb7b8c,14,36),(3860,14,52),(0x51ff1,14,55),(6020,15,22),(0x386d1,15,36),(0x1d9ab,20,56),(10280,21,47),(2609,21,56),(0x46193,22,24),(86601,22,32),(55071,22,47),(0x1795b3,24,35),(0x192a71,24,36),(0xafc53,24,46),(0xa3002,24,48),(0x5056f,24,51),(0x8280e,24,54),(0x41e41,24,55),(0x294df,25,45),(0x521b9,32,35),(0x5c807,32,36),(0x3399e,32,46),(0x5d253,33,36),(4943,33,38),(8271,33,39),(0x6a942,33,46),(0x1a154,33,48),(0x38959,33,54),(0x567dc,35,45),(0xd036a,35,47),(10692,36,38),(0xa1547,36,45),(0x20eeeb,36,46),(2710,36,55),(493,39,56),(20410,45,45),(21513,45,49),(0x8d9ff,45,56),(0x746c7,46,47),(0x14effb,46,56),(0x6405c,48,56),(0x716b2,55,56),(0x2e1fe,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(6961,![1,0,0,4,0,0,-4,3,-3,-3,0,3,0]),(424,![11,-5,-4,40,0,1,-38,26,-33,-33,-3,32,2]),(901,![19,-8,-6,21,1,-40,12,26,16,16,8,-7,0]),(15926,![1,-2,-2,0,4,-1,0,-3,0,0,-1,2,0]),(406,![14,-19,-18,-4,40,-10,-2,-30,3,3,-7,22,2]),(228,![10,-16,-40,-22,11,23,-29,26,5,5,26,-26,-21]),(882,![27,2,8,35,18,26,-40,-9,-33,-30,15,-5,12]),(852,![2,15,9,39,-12,-40,12,37,3,-6,20,2,13]),(703,![33,-7,-31,-23,40,-39,-21,-2,-3,29,32,11,-3])]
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
theorem conclusion : AffineWireTree.Solves t8814 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8814

namespace W113Vega13.C00.N8816
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8816.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x80902b4a9bee2e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x710c804ce9dfca,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020132020304]⟩,⟨2,0x59088b5675f89c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139020c04012c02]⟩,⟨2,0x24fa94c27e3ee4,0x201001010011,[.raw 2 0x3f7ddf5 31 0x135027d3932377d2e032801270126322432230a1f14101e0e03900c01e119]⟩,⟨2,0x3c3d02b7eff1c,0x10110121100,[.raw 2 0x3dd775f 8 0x139020a04013402]⟩,⟨2,0x1c2b53ff8501b4,0x1201001010011,[.raw 2 0x1f7ddf5 34 0x1340201fa397d37193302932e052801270426642464231e1f0a152810280e03db1b]⟩,⟨2,0x20af96cd31bc50,0x110101001112,[.raw 2 0x35ddf57 8 0x132020304012d02]⟩,⟨2,0x1fe494c5cac72a,0x110201000111,[.raw 2 0x35fdfd5 12 0x13202013901370130020c08]⟩,⟨2,0x1b270ce02dc66a,0x1001210111000,[.raw 2 0x1f7757f 12 0x13901370130020c08013202]⟩,⟨2,0x1d96007a5aea44,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f020c040131020a04]⟩,⟨2,0x2c87b5b3bcb55e,0x110101010021,[.raw 2 0x35dddfd 10 0x131020a04012f020c04]⟩,⟨2,0x10ea0fbd9e488a,0x110101201110,[.raw 2 0x35ddf57 27 0x53205310530052f0f2e01270a241423082104190a0a1e17012d02]⟩,⟨2,0x1be8a50e1e768,0x1011010201110,[.raw 2 0x1d77f57 16 0x12f020c020a060131012e012d020608]⟩,⟨2,0x6e78a95944416,0x100101210001,[.raw 2 0x37dddfd 16 0x131012e012d020608012f020c020a06]⟩,⟨2,0x23269e7de09074,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x119d1d4c0ff20a,0x1010101120,[.raw 2 0x3f7775f 10 0x12f020131020c020a06]⟩,⟨2,0xa923d3566fc,0x11010101120,[.raw 2 0x3d7775f 10 0x12f020a040131020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8816.length) := [(0xbaff68f25c0bdc0,3,3),(0x10daffde71947ec,3,14),(0x3ab473be9573a8,3,31),(0x7da69430dd2eb0,3,33),(0x2f3f3f2ff0aece,3,38),(0x146cf6d1e3e298c,4,46),(0x23559b5704180,6,31),(0xf22c4e3b86d0,10,40),(0xaded9f8fe7796a,10,54),(0xc0e982994b50ac,12,16),(0x243930d07a084c,12,17),(0x40484aea7cafac,12,22),(0x1d77df0d9a38894,12,26),(0x9871e59a29e2b4,12,32),(0x8fc3ccb6d643b4,13,45),(0x17d0472befd07b0,13,48),(0x12ad8d3e79e08c,14,14),(0x62db5891c61400,14,31),(0x48bb9c540cc2c,14,39),(0x251cd90323c81e,14,48),(0x9ac8656bf801fe,14,55),(0x2f239a5ba7436,21,39),(0x5c6af3f676ddae,21,47),(0xe0de6b61c37efe,21,48),(0xb700cbafb1732,21,55),(0x5168e5b0c3c418,21,56),(0x39e04d02b72eb0,22,57),(0x194f1b947b8e5d8,24,35),(0x35124d7667c9e4c,24,36),(0x12f0cf514b2cfa0,24,46),(0x23b0d9f5a23260e,24,48),(0x2c6a1cf58de4e4,24,55),(0x8e27cc24e02d96,24,56),(0x7df45002a1ca74,25,45),(0xc0da8ca7723a38,25,46),(0x5b4ed8a9b49a48,25,48),(0xd8d880b6259f34,25,57),(0x8af5b4bd82f42c,26,35),(0x71f8064a5c36ee,26,45),(0x67fc052991820e,26,46),(0x2a62d9ddc9c9a0,29,45),(0x5fd3f1ed693ce2,29,48),(0x1e062a47ad88dcc,32,35),(0x28967c329b3ceac,32,36),(0x9f39dfdb0a25f0,32,46),(0x2046e6891e4c140,32,48),(0x58d50967cc1b6a,32,49),(0xf6fcb4ccb99f5e,32,55),(0x11c29accc66d6c6,32,56),(0x19f92dd0eb16bc,33,33),(0x18645dd0fc3616c,33,36),(0x227e83d8c5256,33,40),(0x2f219db3637094,33,48),(0x10255b8528adc8,33,49),(0x8068c412b9de02,33,56),(0x388f73f4a4bf980,35,35),(0x8f9ade9e872bb4,35,43),(0x6628d8798e450,35,47),(0xa6668996ed35a,40,57),(0x8bc9bcdeb4de4e,45,45),(0x2958531b412135,45,47),(0x741791c3e14660,45,48),(0x25f1848d78e55a,45,53),(0xfcbe4ec473720,45,55),(0x3a208d0276ce7f6,46,57),(0xdd18603f8bed4b,47,47),(0xe114c518351a46,47,54),(0x31b01b82618ed15,48,53),(0x4c306c6cb1896a,48,56),(0x19f4c8c87303a3a,48,57),(0x131f77434517b7e,51,57),(0xf2227f286c513a,52,52),(0xb755aa6ad1fa98,52,56),(0x1199e5f543b593b,53,56)]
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
theorem conclusion : AffineWireTree.Solves t8816 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8816

namespace W113Vega13.C00.N8818
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8818
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8818.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1e2eb7e6b310f84,0x1001010110002,[.raw 2 0x1f775ff 19 0x12d02053905360530052e0421041f0216140f]⟩,⟨2,0x200f5de84e71160,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5c83eb64e2db3a,0x110100211100,[.raw 2 0x35dfd5f 16 0x12e0204040139012f012d022402060a]⟩,⟨2,0x24a3739d3ffaec6,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13a02012c02]⟩,⟨2,0x10682a4244776d6,0x110101010021,[.raw 2 0x35dddfd 10 0x131020a04012f020c04]⟩,⟨2,0x45026b0fac73c4,0x1011010200011,[.raw 2 0x1d77ff5 27 0x139012f012d0224020a0a0a3a053605340533052f08200212140f]⟩,⟨2,0x15cac6e8d455b12,0x1001010200011,[.raw 2 0x1f77ff5 28 0x139012f012d022408012a012901280127012614214620141a01af11]⟩,⟨2,0x58d960bb8687aa,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f020c040131020a04]⟩,⟨2,0xa2e1e163459618,0x110101001112,[.raw 2 0x35ddf57 19 0x53905360530052e0421041f0216140f012d02]⟩,⟨2,0x19948f008d67b96,0x201001010011,[.raw 2 0x3f7ddf5 31 0x135027d3a32377d2e032801270126322432230a1f14101e0e01960c01e119]⟩,⟨2,0x27cdcb54711684,0x111001020011,[.raw 2 0x357dff5 8 0x135020a04013a02]⟩,⟨2,0x78aa0e261a437c,0x100101211100,[.raw 2 0x37ddd5f 27 0xa3a053605340533052f08200212140f0139012f012d0224020a0a]⟩,⟨2,0x12e19f14717dd76,0x110201000111,[.raw 2 0x35fdfd5 10 0x13202013a0137013006]⟩,⟨2,0x4fe42d34e31d84,0x112010000111,[.raw 2 0x35f7fd5 21 0x5380a37052f052d022102200218040e0f11013002]⟩,⟨2,0x135c157a0c21ba6,0x1001210111000,[.raw 2 0x1f7757f 10 0x13a0137013006013202]⟩,⟨2,0x27517d73e920ce,0x1001011200011,[.raw 2 0x1f75ff5 16 0x139012f012d022402060a012e020404]⟩,⟨2,0x139e8c57c9d1a60,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1e79510cbc09e8,0x110101201110,[.raw 2 0x35ddf57 27 0xa3905360530052f0a2e04210420041e0419021402101917012d02]⟩,⟨2,0x4c369a5361b946,0x111021000011,[.raw 2 0x357dff5 6 0x12c02013a02]⟩,⟨2,0x191ce110e9c49c,0x100101210001,[.raw 2 0x37dddfd 29 0x539053605330a310a2e0f2d0a240620021902171415012f020c020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8818.length) := [(0x1321d0aedfa400b8,3,3),(0xfbd601f6a863b14,3,13),(0x4eaf2a7ac7586dc,3,26),(0xb00d12cb007b610,3,31),(0x21b451b0a9ec50,3,40),(0x13948b5fd6000492,4,46),(0x864822be97fb6c,6,38),(0x46bf6a4ed2829f6,10,54),(0x7cc730894b7580c,12,26),(0x110ca3ed671962,13,40),(0xeda6c54d4481a6,13,48),(0x2e9955c71704e74,13,57),(0x186299888b9f510,14,31),(0x4a9ba84ca046340,14,36),(0x3427c170a57292e,14,47),(0x102d8c7e7a5a3a8,14,48),(0x143b30596824072,14,51),(0xb63242767b179e,14,55),(0x9ceb3960537ee30,14,57),(0x2c5ec4edf8673aa,15,45),(0x430d6a6caa818cc,15,58),(0x30175fef3e579d4,16,58),(0x1984014db45ae9c,17,47),(0x149843ef45d8426,18,58),(0x50cf67f66ae314,20,21),(0x4c05dc10fd9564,21,29),(0x958d03f32be5e08,21,36),(0x2bda56f10168d4a,21,47),(0x297b908d08ac362,21,55),(0x8a1c0cdaf908ec,22,22),(0x28bf6ee8bcfe19a,22,47),(0x1a1e02fb2a3ca4,22,58),(0xe8e58ec60bc5b0,23,24),(0x4e02041b9df622c,24,36),(0x3fe35351d48074,24,46),(0x129eae14e6f019a,24,47),(0x570c7563c23fc2e,24,48),(0x631955be5970dc,24,54),(0x64d9841d7a838a6,25,45),(0x6ba58f714f6431e,25,48),(0x1daa514094864c8,26,45),(0x1084092729670,26,46),(0x39446c1c5eb76ce,26,57),(0x1df35ab150ebc04,29,45),(0x37440aba85643c8,29,48),(0x6f4b741b87e4fa8,32,46),(0x51e54db0a344556,32,48),(0x234cb5a8e4f8b12,32,49),(0x52641e283646ae,32,53),(0x111f03cd7b267ba,32,55),(0x13e0232368346e6,32,57),(0xe916e7e4c4da228,33,36),(0x26735a692cf0760,33,45),(0x11d738d76f121f2,33,46),(0x359256b5d7ac2b4,33,48),(0x21729ab52d0ad6e,33,49),(0x28213d890f61598,33,56),(0x4121b92ab369e7a,33,57),(0xcfc5c1752e5dcb4,35,35),(0x29d558a6dbae284,35,52),(0x1fa375ff126122,38,48),(0x7617e6a429e87,40,45),(0x37c723e02d45e1d,43,52),(0xdc97d3a83acbf31,46,58),(0x1fe501a12171a43,47,47),(0x8c0a504fed9b8b5,47,54),(0x829fd5adb98be9d,48,53),(0x1dfce48b89625d9,49,53),(0x1fe501a12171a43,52,52),(0x92fc9691e033db8,53,56),(0xd94d46a9d869db2,57,58)]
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
theorem conclusion : AffineWireTree.Solves t8818 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8818

namespace W113Vega13.C00.N8819
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8819
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8819.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x43c40,0x1001010110002,[.raw 2 0x1f775ff 19 0x12d02053905360530052e0421041f0216140f]⟩,⟨2,0x6bf00,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x3efe4,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af11013a022404]⟩,⟨2,0x3b530,0x110101001112,[.raw 2 0x35ddf57 19 0x53905360530052e0421041f0216140f012d02]⟩,⟨2,0x21088,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11012e02]⟩,⟨2,61504,0x110101211100,[.raw 2 0x35ddd5f 28 0x12a012901280127012614214620141a01af110139012f012d022408]⟩,⟨2,0x2655c,0x110201000011,[.raw 2 0x35fdff5 24 0x13a022404012a01290128012701261421141a461801af11]⟩,⟨2,0x5fe38,0x112001000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,30752,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,37136,0x1201011010011,[.raw 2 0x1f75df5 19 0xa340533021f02190218020f020d0f0f012e02]⟩,⟨2,89748,0x1001010200011,[.raw 2 0x1f77ff5 28 0x139012f012d022408012a012901280127012614214620141a01af11]⟩,⟨2,3144,0x1001011200011,[.raw 2 0x1f75ff5 16 0x139012f012d022402060a012e020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8819.length) := [(0x453b70,2,47),(0x19dac,2,48),(0x1ba440,3,13),(0x26548,3,15),(0x307dc,3,24),(0x161c28,3,31),(0x1d6410,3,33),(0xbbb20,3,45),(0x793fd8,4,35),(0x1e9678,4,45),(0x42ff2c,4,48),(0x2c28b0,4,57),(0x96280,6,20),(0x1036b4,6,24),(0x5d3b8,6,31),(0x476d28,6,36),(0xfcbc0,6,55),(0x2bcd16,6,58),(0x339f0,10,32),(0xbbb20,10,45),(0x26548,12,14),(0x23bb8,12,15),(0x1788b0,12,24),(0x1cd84c,12,26),(0x166ba6,12,47),(80580,13,45),(0xb3254,13,57),(0x8a386,13,58),(0x30b00,14,14),(0x5d6f0,14,31),(0x1bb160,14,36),(0x748c4,14,48),(0xaee70,14,57),(73180,15,45),(0x1fd78,21,24),(0x4b140,21,36),(0x258a0,21,47),(88276,23,24),(0x5bf78,24,31),(0x6273c,24,36),(0x12d9f0,24,48),(0x7524c,24,51),(0x83360,24,57),(0x1acb0,25,25),(0x146590,25,36),(0x827bc,25,45),(0x98918,25,48),(0x3f64c,25,49),(47860,25,54),(0x140c12,25,58),(0xca1c0,26,36),(0x1fb3c,32,32),(0x152fe8,32,36),(13650,32,45),(0x621d8,32,46),(0x9f420,32,48),(0x3f598,32,49),(0x60eb4,32,57),(0x43026,32,58),(0x3117d0,33,36),(0x258a0,33,49),(0xdc29e,33,57),(0x134674,33,58),(0x1d7c0c,35,35),(0x51b3a,35,45),(0x5954c,36,47),(0xb35d3,45,47),(0xb35d3,47,47)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t8819 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8819

namespace W113Vega13.C00.N8822
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8822
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8822.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x209543c37114,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b022d3614352d331430142c0128012714230a16160e200d3206140301aa1b]⟩,⟨2,0xd48b3a32c26,0x1001010101120,[.raw 2 0x1f7775f 12 0x1350134012f060131020a04]⟩,⟨2,0x1c08461a0176,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020132020304]⟩,⟨2,0x14d38d408fc,0x100100211100,[.raw 2 0x37dfd5f 21 0x12b020536053505300a2c02200419021602150f11]⟩,⟨2,0xafdf08ff658,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d02193605320530192f01270a230a210e20061e0419041504123719]⟩,⟨2,0xa5872bb73ec,0x110101010021,[.raw 2 0x35dddfd 12 0x131020a0401350134012f06]⟩,⟨2,0x18efbaaac7a0,0x1211011000011,[.raw 2 0x1d75ff5 32 0x2d3614352d331430142c0128012714230a16160e200d3206140301aa1b012b02]⟩,⟨2,0x243d4f750bc,0x1210111100,[.raw 2 0x3f7755f 19 0x52f052d0220021f021d04180a0d0136020604]⟩,⟨2,0xa8b76b5268c,0x110101001112,[.raw 2 0x35ddf57 8 0x132020304012d02]⟩,⟨2,0x53442daf772,0x100101211100,[.raw 2 0x37ddd5f 31 0x12b02060414360a3505300f2f0f2d0a2c0a23021d0419021602151e0a2319]⟩,⟨2,0x4ac71ef3de2,0x110101211100,[.raw 2 0x35ddd5f 28 0x12a012901280127012614214620141a01af110136012f012d020608]⟩,⟨2,0x278806e5a91c,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13702012c02]⟩,⟨2,0x18736ba5f528,0x1001010200011,[.raw 2 0x1f77ff5 28 0x136012f012d020608012a012901280127012614214620141a01af11]⟩,⟨2,0x592b40630a0,0x110101201110,[.raw 2 0x35ddf57 29 0x193605320530192f01270a230a210e20061e0419041504123719012d02]⟩,⟨2,0x6a2a9f0fd0c,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013502]⟩,⟨2,0xba1a2857540,0x101021010011,[.raw 2 0x377ddf5 21 0xa330531052f052d022102200218040d0f11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8822.length) := [(0x1de3799faf1f8,3,3),(0x56688c1343cc,3,13),(0x9bc6745a7a54,3,14),(0x37c4cb46f9c,3,22),(0x57433f02c5e0,3,26),(0x2c139b9a7948,3,31),(0x3476fbe6b5a8,3,33),(0x2b21b292938,3,38),(0x90d0d18b6360,6,29),(0x109f510b00f8,12,26),(0x8ab940fa2c,13,40),(0x4d7dac8ce458,13,48),(0x24879b47d622,13,53),(0x1b3f9075acf2,13,54),(0x228c3facb86c,14,14),(0x3ce7bbed33c,14,22),(0x22e4506aba4c,14,31),(0x48a7e8536db6,14,48),(0x2f4e65df72ac,14,51),(0x86793f8a252,14,53),(0xa55e2a65684,14,54),(0x32d0ff1644de,15,52),(0x1696b1e40698,17,47),(0x12d2e9935ad4,18,47),(0x6e1551ca800,21,24),(0x3a0023c4ad44,21,47),(0x1f20c2e3f812,21,50),(0x272198c8fde4,21,54),(0x2198ee877034,22,24),(0x1bc0dd0a0654,22,45),(0xb2a54bcba7c,22,47),(0x3750e7b82116,22,53),(0xea7b17daad4,22,55),(0x2c46b138af30,23,24),(0x1090a49626f8,23,33),(0xc67bcaef4b0,24,33),(0x426554ef34bc,24,46),(0x73022bcfb084,24,48),(0xa67b5d9e3b24,24,49),(0x2febf1d353c6,24,50),(0x5c6a866e57c4,24,53),(0x41d879eba77e,24,54),(0x40c10e206a24,25,45),(0x6c0ea5bbce0,25,47),(0x4517cb8ddd6c,25,48),(0x19a8fe5cb1ea,25,52),(0x177416a0b29c,25,54),(0x269c5c382ee8,26,45),(0xdc9490e1954,26,47),(0x7d137af9316,26,52),(0xec69bc5cc0c,27,48),(0xdd5f4e30256,29,48),(0x9edaddd6aa4,31,33),(0x2289fad15914,32,32),(0x2b82bad5c61e,32,43),(0x65c1acd20356,32,48),(0x284cc3aa6f30,32,49),(0x200e8328e216,32,55),(0x2e31c85d0d0,33,33),(0xdebfdc20ffa,33,46),(0x3b2b07bbf932,33,48),(0x33e4a18af066,33,51),(0x97e1f4ec9f00,33,54),(0x6292ad3f364c,35,52),(0x7a122363d724,35,55),(0x42f182dde17,38,53),(0x6060d4ddfa0,39,47),(0x424292589be,40,45),(0x23080d9b683c,43,52),(0x963992045f03,46,55),(0x678804aa738e,47,55),(0x8855f4ec5f22,52,52),(0x20727b4003b8,52,54),(0x2be25b6c38ce,52,55),(0x83d7eabde4bc,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t8822 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8822

namespace W113Vega13.C00.N8823
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8823
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8823.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x17054b4c54ac,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a01290128012701261421141a461801af1101370135013106]⟩,⟨2,0x2c12a32ba796,0x200100111100,[.raw 2 0x3fdf55f 29 0x12b020f3714360a350f3301280127021f08190216100e100d1e036419]⟩,⟨2,0x21d28afe7ff8,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020132020304]⟩,⟨2,0x3d4aae62bc,0x1001010210001,[.raw 2 0x1f77dfd 29 0x12d02193605320530192f01270a230a210e20061e0419041504123719]⟩,⟨2,0xfe05ae6926e,0x110101001112,[.raw 2 0x35ddf57 8 0x132020304012d02]⟩,⟨2,0x24901fb2f8e2,0x110201000011,[.raw 2 0x35fdff5 26 0x1370135013106012a01290128012701261421141a461801af11]⟩,⟨2,0x26a12f28ca2,0x1001010110102,[.raw 2 0x1f775df 14 0x12d020204013701350131020308]⟩,⟨2,0x18a23b5157fc,0x1001010200011,[.raw 2 0x1f77ff5 28 0x136012f012d020608012a012901280127012614214620141a01af11]⟩,⟨2,0x67ef70b299a,0x110101211100,[.raw 2 0x35ddd5f 28 0x12a012901280127012614214620141a01af110136012f012d020608]⟩,⟨2,0x1bc0979cff9a,0x1211011000011,[.raw 2 0x1d75ff5 29 0xf3714360a350f3301280127021f08190216100e100d1e036419012b02]⟩,⟨2,0x1cdb6441c8e2,0x112001000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x486fe219826,0x1001010210011,[.raw 2 0x1f77df5 21 0x536052f052d021d021a0419020f0f0f012e020604]⟩,⟨2,0x3f8e688c088,0x2110111100,[.raw 2 0x3fd755f 21 0x52f052d0220021f021d04180a0d01370135013406]⟩,⟨2,0x5baf7cc26a,0x1002110111100,[.raw 2 0x1fd755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x550be5ce90a,0x110101201110,[.raw 2 0x35ddf57 29 0x193605320530192f01270a230a210e20061e0419041504123719012d02]⟩,⟨2,0xa797f9fd398,0x210110101100,[.raw 2 0x3dd775f 23 0xa350a33052f0a2e052d0220021f021d040f1413013402]⟩,⟨2,0x6b4742422bc,0x110100201100,[.raw 2 0x35dff5f 22 0x12e02012a01290128012701261421141a461901af11]⟩,⟨2,0x6d3743d66e,0x110101201100,[.raw 2 0x35ddf5f 21 0x12e0206040536052f052d021d021a0419020f0f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8823.length) := [(0xe328840427a8,3,13),(0x1fb17af96de8,3,15),(0x7b8f4136f12c,3,24),(0x155b67d69e44,3,26),(0xaa774f32596c,3,31),(0xceea8e719b3c,3,33),(0xeddee814b508,6,29),(0x5639f00c54d8,6,31),(0x1cc0ad2aa28,6,38),(0x1175caba3f14,12,15),(0x17eabe488fbc,13,13),(0x2859a57694,13,39),(0x39a6d39985c8,13,48),(0x24c20b06d15e,13,53),(0x1c251a6323b4,13,54),(0xa346658748b8,13,55),(0x200f11563ebc,14,14),(0x1e9f85ac27e4,14,24),(0x3220e35f6e9c,14,31),(0x326923e0739c,14,47),(0x44134c9addac,14,48),(0xe360dcb1924,14,51),(0x2698d024c540,14,52),(0x4c0ea73ade8a,14,53),(0x19cfd2f9cc82,14,54),(0x2088d075c780,15,35),(0x435da2b0d90,15,53),(0x29b1ca33d2d6,21,49),(0x125ca825f35c,22,25),(0xaadb3eb4f22,22,49),(0xc4222e08c,24,39),(0xcb8f4fe8d942,24,48),(0x9c896538805c,24,51),(0x47432b099038,24,52),(0xae5482f87e9e,24,53),(0x17873f7d7200,24,54),(0x4d730739a252,24,55),(0x7c22e0ed9c0,25,25),(0x323fbf48b8fa,25,45),(0x323fbf48b8fa,25,47),(0x3a1c371dc81e,25,48),(0x2bfb658e3ad2,25,54),(0x9e68c3f83c,25,55),(0x1bc62d387ade,26,47),(0xcffa8ce4816,26,52),(0x5e7edbc18be0,26,53),(0xcf0bf882d1a,27,53),(0xe44ac8e964,31,33),(0x4972b869aef0,31,53),(0x4da89294bc80,31,55),(0x327773f73fd8,32,32),(0xf616ef5f8,32,40),(0x390cde46faf4,32,47),(0x4f36d6eed5f2,32,48),(0x2cbd27ec726c,32,49),(0x62c7af41ca6,32,54),(0x11c9171f1b42,32,55),(0x2ea86b6c5b82,33,48),(0x3fbb9cddfbca,33,51),(0xa11e419f42e0,33,54),(0x503e840e4f8,33,55),(0xb8e43e53d82,38,53),(0x2c70485a5e3,40,45),(0x2c70485a5e3,42,47),(0x8cecf0108f,42,53),(0x15d33d68ced9,49,55),(0x82eebb4dd4ec,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t8823 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8823

namespace W113Vega13.C00.N8824
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8824
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8824.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x46178,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201350134012c06]⟩,⟨2,11300,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350134012b06012c02]⟩,⟨2,0x30ab1,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020132020304]⟩,⟨2,0x2385a,0x1001010101120,[.raw 2 0x1f7775f 12 0x1350134012f060131020a04]⟩,⟨2,26095,0x110101010021,[.raw 2 0x35dddfd 12 0x131020a0401350134012f06]⟩,⟨2,68135,0x110101001112,[.raw 2 0x35ddf57 8 0x132020304012d02]⟩,⟨2,57697,0x1010120101100,[.raw 2 0x1ddf75f 27 0x135020a3614330f310a2f0a2d0a2b0221021f021d02180c0d2d17]⟩,⟨2,40722,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502013402]⟩,⟨2,42217,0x2101001010011,[.raw 2 0x377ddf5 6 0x13402013502]⟩,⟨2,27588,0x1001010111002,[.raw 2 0x1f7757f 8 0x12d020304013202]⟩,⟨2,66261,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1350134012c06012b02]⟩,⟨2,14322,0x110101201110,[.raw 2 0x35ddf57 29 0x53514310530052f0a2e0127142306210220021602150a0a1e19012d02]⟩,⟨2,13723,0x110101210001,[.raw 2 0x35dddfd 18 0x131012e012d020a02060a01350134012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8824.length) := [(7729,0,0),(15541,0,1),(15550,0,2),(15514,0,3),(15369,0,4),(15427,0,5),(15498,0,6),(15511,0,7),(15480,0,8),(15503,0,9),(15443,0,10),(15485,0,11),(15555,0,12),(7950,1,1),(15951,1,2),(15589,1,3),(14894,1,4),(15012,1,5),(15719,1,6),(15654,1,7),(15459,1,8),(15658,1,9),(15286,1,10),(15548,1,11),(15968,1,12),(7979,2,2),(15556,2,3),(14895,2,4),(14948,2,5),(15767,2,6),(15618,2,7),(15440,2,8),(15641,2,9),(15282,2,10),(15565,2,11),(15952,2,12),(0x8c4ef,2,46),(0x251ee6,2,49),(7719,3,3),(15356,3,4),(15328,3,5),(15555,3,6),(15459,3,7),(15465,3,8),(15500,3,9),(15446,3,10),(15509,3,11),(0x5ab5a1,3,12),(0x9159d,3,14),(0x6d277,3,33),(0xec17b,3,47),(0x54f9a,3,53),(0x58fab,3,54),(8081,4,4),(16062,4,5),(15152,4,6),(15282,4,7),(15517,4,8),(15257,4,9),(15693,4,10),(15364,4,11),(14874,4,12),(0x9b8d6,4,46),(0x85738,4,48),(7969,5,5),(15199,5,6),(15296,5,7),(15491,5,8),(15291,5,9),(15691,5,10),(15383,5,11),(14954,5,12),(7816,6,6),(15555,6,7),(15465,6,8),(15581,6,9),(15335,6,10),(15527,6,11),(15743,6,12),(7770,7,7),(15437,7,8),(15549,7,9),(15411,7,10),(15491,7,11),(15658,7,12),(7730,8,8),(15446,8,9),(15460,8,10),(15469,8,11),(15427,8,12),(7778,9,9),(15413,9,10),(15481,9,11),(15671,9,12),(7735,10,10),(15416,10,11),(15313,10,12),(0x15636d,10,49),(7748,11,11),(15549,11,12),(7997,12,12),(0x31a1e,12,14),(0xb71cb,12,45),(0x47a66,12,47),(0x6002b,12,54),(0x3cccd,13,48),(69525,13,50),(0x2f005,13,52),(61207,14,14),(0x1e498,14,29),(1933,14,39),(0x45f97,14,51),(0x7d729,14,53),(27401,15,52),(6164,21,24),(0x4029b,22,24),(50412,22,32),(3767,22,33),(7409,22,43),(89726,22,52),(0x704b1,22,53),(0x2ede1,22,54),(0x6d5ed,24,25),(83742,24,29),(0xff487,24,36),(0x1ef4a,24,44),(0x190c4c,24,46),(0x7c5bb,24,48),(0x85331,24,51),(0xa7f52,24,52),(0xd61c9,24,53),(23833,25,45),(13310,25,48),(0x1f287,26,52),(30760,31,52),(0x1d58c,32,46),(14823,32,47),(0x780a8,32,48),(45335,32,49),(0x473f8,33,46),(0x1d47a,33,50),(0x32499,33,51),(0x47c7c,33,52),(0x78e1c,33,53),(0xf5131,35,43),(0x23c5ca,35,45),(0x188d25,35,47),(19388,36,45),(0x1a9716,36,46),(0x8c668,36,54),(69459,45,47),(0xa6432,45,48),(0x3ba4b,45,49),(0x253a8,46,47),(0x56ccb,46,53),(0x8c80e,46,54),(0x539ec,47,48),(0x199fb,47,51),(0x214c9,47,53),(0x21e75,47,54),(0xc625c,48,49),(0x2faff,48,54),(0x39723,51,54),(49399,52,53),(0x1aed9,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(71620,![2,-1,-1,4,1,-1,-1,1,-2,-2,-1,3,1]),(0x20b66,![1,-1,-1,1,1,-4,0,3,2,2,3,-1,-1]),(637,![5,33,34,6,-40,-35,20,11,-2,12,-12,7,34])]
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
theorem conclusion : AffineWireTree.Solves t8824 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8824

namespace W113Vega13.C00.N8828
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8828
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8828.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x48e2aac216e71e6f114c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xdc7cf0b972475fb46bc,0x1001010121100,[.raw 2 0x1f7775f 10 0x137020c040131020a04]⟩,⟨2,0x4541a07d13b98fa350c,0x1010121100,[.raw 2 0x3f7775f 10 0x1370201350224020c06]⟩,⟨2,0xf572b218737d6d9ebde,0x110101012001,[.raw 2 0x35dddfd 8 0x13602012f020c04]⟩,⟨2,0x4339c86ce570e392ddae,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020132020304]⟩,⟨2,0x59b474c211eda84e162,0x1001010100112,[.raw 2 0x1f777d7 12 0x132012f012d020c08013602]⟩,⟨2,0x1723fe1293544d63deb2,0x1010102110,[.raw 2 0x3f777d7 8 0x12f020136020c04]⟩,⟨2,0x15eddbee02022b122cd6,0x110101011002,[.raw 2 0x35ddd7f 12 0x136020132012f012d020c08]⟩,⟨2,0x4f74c2a093a946923bae,0x110101010021,[.raw 2 0x35dddfd 10 0x131020a04012f020c04]⟩,⟨2,0x8d6b6a9029a65e4d532,0x1110101010021,[.raw 2 0x15dddfd 10 0x1350224020c06012f02]⟩,⟨2,0x214dd7bd9e1b81435f36,0x1001010111200,[.raw 2 0x1f7757f 8 0x137020c04013202]⟩,⟨2,0x15c44dd46f4858c9ab1c,0x110101001112,[.raw 2 0x35ddf57 8 0x132020304012d02]⟩,⟨2,0xd2f455e805d12884594,0x1110101000112,[.raw 2 0x15ddfd7 12 0x132020c040136012f012d06]⟩,⟨2,0x421ee464856dfebb78,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0x39f1fb41f5bdfb55c252,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x161b1fea88050f30d9fc,0x110121100,[.raw 2 0x3fd775f 10 0x1370224040135020c04]⟩,⟨2,0xa8ecf78338e1dc9f286,0x20110101100,[.raw 2 0x3fd775f 8 0x134020135020c04]⟩,⟨2,0x162469e245c098f3d3f6,0x10210101100,[.raw 2 0x3df775f 19 0x134020a31052f041d02180212020e1e0c0f0f]⟩,⟨2,0xd73bf39af7a6fe0a78c,0x1020110101100,[.raw 2 0x1fd775f 8 0x134020c04013502]⟩,⟨2,0x310caec6ac6847c076ac,0x120111100,[.raw 2 0x3fdf55f 10 0x137022404012c020c04]⟩,⟨2,0x10c46bd559d8e338e954,0x110101201110,[.raw 2 0x35ddf57 25 0x5340532053105300f2e01271423082104190a011e15012d02]⟩,⟨2,0xd4c9236c2ac4225ba4c,0x101001210011,[.raw 2 0x377ddf5 27 0xa3505330532052f0a2b1423021d04190213021219150134020c04]⟩,⟨2,0x1b4b65032716c4e003e,0x101021010011,[.raw 2 0x377ddf5 24 0x3c3755333c31012901260a210a1a180d0191110134020c04]⟩,⟨2,0x3c1591dd0afcce3c610,0x1010210011,[.raw 2 0x3f77df5 21 0x13501340131012f022d0201020d012e020c020606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8828.length) := [(0x1454fcf976733cea7671c,3,33),(0x4c781a77e1038bd891ec,12,16),(0xfac82b19f0fbbb806208,12,18),(0x18edeb2a5deb75789f314,12,26),(0x4b6584ad6e800af452,12,40),(0xa7bc66f5654faa0ccbda,13,48),(0x139ccd00c005812fcb856,13,51),(0x65c6963fc6333c89a200,13,54),(0x3fcf837009b6770ff930,14,14),(0x28b8264ac5331110a5e4,14,22),(0x114838d8fe0561b6ad90,14,31),(0xa300fea0b0235adf5be,14,39),(0x20ec6e36b5c940713fa6,15,46),(0x93d9fd3345d280cc984,15,51),(0x68bde34c6ad02a7d486a,15,54),(0x1113aca28aff8d243e38c,17,49),(0x81ccb5bf3e585fe61ffe,18,55),(0x17e99368834c101d1eba,20,48),(0x4359bec73b2817e7b75e,21,48),(0x2cfd724aa7c0aa2e988a,21,49),(0xa189a5390979c92873e,21,50),(0x3b338ea977e93ee4449a,21,51),(0x209f8361232b081d7996,21,52),(0x2a5c711d0ec2008791c8,22,32),(0x558401f1179f8cfcac4,22,38),(0x7ea2e1f2e9e5890bdb4c,22,51),(0x26090584eb56435ebce2,22,54),(0x3fd9c7f6c61a30276008,24,35),(0x16b1f368540e4463abe4,24,48),(0x55c6de7524eace8056c,25,29),(0x11e5dbc225166ee6399c,25,32),(0x1cef746ff6526f1c3c0e,25,43),(0xcd5b4e5c92336cdc027a,25,45),(0x8e7445606dcd359b0654,25,46),(0x471d8cd2732e4c5e4b5e,25,48),(0x8dd7d02711c1ce67dc30,25,55),(0x1603560e7229f714fa0a8,26,35),(0xa4961d3ccf89ecfd2c6e,26,46),(0x4ad34baa55e231d0b3ee,27,52),(0xd00e2217c75eade58a0,29,29),(0xbcbb7bac4db57d8b882a,29,48),(0xc46138a43fc18119db3a,29,49),(0x330177ee30404ca467ce,30,47),(0x19242884b076ac7fbb20,31,46),(0x4c16fd1b0e1fd85c1706,31,54),(0x583d67e4adf3f9709e0,32,42),(0x55b44669fec19979be86,32,45),(0xe674a849bc768aec0170,32,46),(0x16eab724d9b42f808cda,32,47),(0x655598f7fb76c184f7c2,32,48),(0x1de0fa5797916bfa9669c,32,49),(0x5a58a908ed37f1d68546,32,52),(0xdae568dae94c3611c0e,33,51),(0x151526243fb7d8b7fc0c,33,54),(0x1ed06608b73e8eb540b9,38,46),(0x1d7b6dfa901ad6aee205,38,48),(0xfb2298e55036cd9f5fb,38,52),(0x56a0d3aca51ed2595bb,39,47),(0x3cdb3c07def06bcac7d,39,52),(0x47574afad285b06f54e,40,55),(0x3523915e4845e0652be,42,49),(0x18e38e7db48df4f4855,42,50),(0x4bc610a9332bff4559b,42,52),(0x4f347c8fe9cc8040becb,45,45),(0xf7a2a4b61972164865e7,46,55),(0x8617e1608b4249c9bd04,47,47),(0xacc9c828801d4c628fda,51,55),(0xd66f72747f3f2afaaa0d,54,54)]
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
theorem conclusion : AffineWireTree.Solves t8828 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8828

namespace W113Vega13.C00.N8829
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8829
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8829.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xc30adb2b94,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b02053705340a330530052e0216020e060d0a0c1413]⟩,⟨2,0x371ec62e74,0x110101010021,[.raw 2 0x35dddfd 17 0x1370135013401310204020b012f020c04]⟩,⟨2,0x37f35dcdf4,0x110101012001,[.raw 2 0x35dddfd 8 0x13602012f020c04]⟩,⟨2,0x7a77cbfda8,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020132020304]⟩,⟨2,0x9faf1fd034,0x1210111100,[.raw 2 0x3f7755f 17 0x52f052d0220021f021d04180a0d013702]⟩,⟨2,0xe488d3dc,0x20110101100,[.raw 2 0x3fd775f 8 0x134020135020c04]⟩,⟨2,0x983a56557c,0x110101001112,[.raw 2 0x35ddf57 8 0x132020304012d02]⟩,⟨2,0x106cd08938,0x110101011002,[.raw 2 0x35ddd7f 12 0x136020132012f012d020c08]⟩,⟨2,0x1b88f8a68,0x110101011102,[.raw 2 0x35ddd5f 12 0x1360202040137012f012d06]⟩,⟨2,0x81d30e3e40,0x110101211100,[.raw 2 0x35ddd5f 26 0x12a012901280127012614214620141a01af110137012f012d06]⟩,⟨2,0x96ad80be2c,0x10120101100,[.raw 2 0x3ddf75f 21 0x134020a330531052b021a0218060d140c0a061411]⟩,⟨2,0x83f8b8cdc,0x121001010011,[.raw 2 0x377ddf5 8 0x135020134020c04]⟩,⟨2,0x225039e8c,0x1121001010011,[.raw 2 0x177ddf5 8 0x135020c04013402]⟩,⟨2,0x14f0127a0,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xe97200b6ec,0x1211011000011,[.raw 2 0x1d75ff5 23 0x53705340a330530052e0216020e060d0a0c1413012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8829.length) := [(0xec568b2f20,2,49),(0x30e9289ea38,3,13),(0x5a3b87f6370,3,14),(0x17d30c298a0,3,15),(0x8b5f02de84,3,24),(0x1d613673d98,3,26),(0x201d7962528,3,33),(0x443be4208,6,21),(0x57c4ba61f68,6,29),(0x55d21bff864,6,46),(0x682559affb4,6,53),(0x21b616c04c0,12,15),(0xb0412b7ea0,12,26),(0x9e2b8e4e4,13,24),(0x12b218d098,13,29),(0x523310360c,13,48),(0x1c87fe32b70,13,53),(0x266217eebe8,13,54),(0x130ba18f240,14,14),(0xbda50d030,14,39),(0x69a1c97a4c,14,48),(0x3e1a2991bd2,14,52),(0x8e04168cac,14,54),(0xd9cc5b1d68,14,55),(0xabf946a9a6,15,47),(0xb4080a5e8,21,25),(0xf8f5a889fc,21,49),(0x2a07a105e6,21,52),(0xd2cf00a5d0,22,24),(0x10b3edc1168,22,49),(0x20830fbd08,22,52),(0x10cc1141ff8,24,29),(0x114d5b5146,24,39),(0x2d4444eae,24,40),(0xea39b136b2,24,46),(0x10ac26ba44a,24,48),(0x2c64a0c9c8a,24,51),(0x2624ce540f6,24,54),(0x1e825934f90,24,55),(0xb7c9e340a0,25,45),(0xf45d38d84c,25,48),(0xa4a6fee0d4,25,53),(0xccdd1abc10,26,43),(0x15082a376ee,26,47),(0x1cb39c1c0e,27,47),(0xd508213b20,28,52),(0x31620504310,32,46),(0x2891f473740,32,48),(0x436a8f195cc,32,49),(0xa0006a874,32,50),(0x36685aa930,32,51),(0x48a10ba6460,33,46),(0x200f8b696e4,33,47),(0x197cebfaf38,33,54),(0x3b5141b0d4c,33,55),(0x3b6c66e8518,35,43),(0x5d0ba89b56c,35,45),(0x2281e99e56,38,47),(0x227267d5f6,38,52),(0x236d95fd9,39,52),(0xb561ad7c0,40,52),(0x17225aff5da,43,45),(0xb41fdbba95,43,47),(0x8f6d1b7d9c,44,47),(0x156937cd13,45,47),(0x4898bd6e18d,47,52),(0xefe95c6cda,47,53),(0x3bf15bb67,47,54),(0x1b9ab40eac3,48,52),(0x61df764e9a,49,53),(0x58820d7ec2e,51,53),(0x45028919d27,52,52),(0x24eeff35373,52,54),(0x2d48a6216e4,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t8829 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8829

namespace W113Vega13.C00.N8830
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8830
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8830.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x154ddc8630c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2fb9ff3b4e,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f020c040135022404]⟩,⟨2,0xa8aa5c17da,0x1001010100120,[.raw 2 0x1f777df 10 0x1360201350224020306]⟩,⟨2,0xc5d6d57ad2,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020132020304]⟩,⟨2,0x3100fe7ab0,0x110101001112,[.raw 2 0x35ddf57 8 0x132020304012d02]⟩,⟨2,0x3591e3d4b4,0x20110101100,[.raw 2 0x3fd775f 8 0x134020135020c04]⟩,⟨2,0x174adcbec6,0x10120101100,[.raw 2 0x3ddf75f 21 0x134020a330531052b021a0218060d140c0a061411]⟩,⟨2,0xee267ac00,0x110101211001,[.raw 2 0x35ddd7d 31 0x5350a341e310a300f2e052d02280a2428230c21042006160215371b013602]⟩,⟨2,0x2cee7d9466,0x110101011021,[.raw 2 0x35ddd7d 10 0x1350224020306013602]⟩,⟨2,0x460c43d49a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8830.length) := [(0x1c8501413eb0,2,12),(0x91002aebb70,2,36),(0x64281a62722,2,51),(0xf25624e0e62,2,52),(0x47e98f1661e,3,3),(0x180970bd920,3,13),(0x292856ac36c,3,14),(0x2b6c131f6d0,3,33),(0x1386566d35e,3,43),(0x27d4c21d38,3,45),(0x22e08b2f86c,3,46),(0x73ff602502,4,46),(0x58e4283308,6,22),(0x17c7dd2823c,6,29),(0x1dda8e83aaa,6,48),(0x40fde7d69e,6,50),(0x6414c4c336,6,53),(0x1dc6797f14a,6,54),(0x3abacefc03a,12,14),(0x6916793f284,12,24),(0x2cc965a45a,12,26),(0x431254891e4,12,33),(0x2ded0e94c72,12,43),(0x21743b3f3bf,12,45),(0x11a53f4ff6f,12,49),(0x2de0dc17729,12,51),(0x47049f1052d,12,54),(0x4a18ebd3fc,13,22),(0x206949d7ba4,13,45),(0xc850d509e4,13,46),(0x2acd01a7730,13,48),(0x8a99f5112,14,48),(0xd5182b9d62,14,50),(0x1662e17f13e,14,51),(0x4e356f42ca,15,45),(0xeeb64e5bd8,17,52),(0x1aa7c2e3324,22,24),(0x3784f9f580,22,32),(0x612826f40,22,33),(0x18ba54eefb4,24,25),(0x2e81c00b138,24,35),(0xe2b2b03228,24,44),(0x2ad4d3799a,24,45),(0x80dc2b8f632,24,46),(0x4c467bf2c16,24,48),(0x5b409b97fcc,24,49),(0x1e231d7c16a,24,51),(0x92fed5215e,25,46),(0x26cb5b9bd8,29,33),(0x138418eb7ee,32,46),(0x9e151ae088,32,48),(0x11160b81b28,32,49),(0x1b4a3c91ea,32,51),(0x566593ef66,32,52),(0x3225440028,32,54),(0xc86e6148b0,33,46),(0x435b01ba82,33,48),(0x1e3f46fffc,33,50),(0xbd29c77950,33,51),(0x41b20b49b20,35,43),(0x340e335eea0,35,45),(0x21082814e78,35,47),(0x42c220d565e,35,54),(0x4749ccdf09,43,52),(0xb906b562a5,45,47),(0xba0e0fe600,45,48),(0x2edafdb2ea1,45,52),(0x1d02edf840,46,52),(0x214c802c2c,47,52),(0xf9ce9e03a9,48,52),(0x36b994fe185,49,53),(0xb284d124a0,51,52),(0x9778640f9,51,54),(0x4896c1e3d14,52,54),(0x3464a45112,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x200597c3c,![2,-2,-4,0,2,0,-2,2,-1,0,2,0,0]),(0xafc3e1ccce,![1,3,-1,-4,1,-1,1,-1,-3,3,-3,1,2]),(0x1f9af729e44,![0,1,0,1,0,-4,0,2,1,1,2,1,1]),(0xf1aa4924,![15,9,7,11,16,-5,18,-40,12,-32,9,17,5])]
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
theorem conclusion : AffineWireTree.Solves t8830 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8830

namespace W113Vega13.C00.N8831
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t8831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t8831.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1f8c2263b42,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x14209ca0956,0x1001010101120,[.raw 2 0x1f7775f 10 0x12f020c040131020a04]⟩,⟨2,0xbf2ec2f998,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020404012c02]⟩,⟨2,0xf1622ca4fc,0x1001010110002,[.raw 2 0x1f775ff 8 0x12d020132020304]⟩,⟨2,0x4d84567c8,0x110101001112,[.raw 2 0x35ddf57 8 0x132020304012d02]⟩,⟨2,0x75d799ca82,0x110101010021,[.raw 2 0x35dddfd 10 0x131020a04012f020c04]⟩,⟨2,0xe0e5c81f90,0x1000120101100,[.raw 2 0x1fdf75f 17 0x13502052f052d0220021f021d040d0a0d]⟩,⟨2,0xd07e404858,0x110201010011,[.raw 2 0x35fddf5 23 0x131020a040a3505330530052e021d04180216020e0f11]⟩,⟨2,0x6097cc8b82,0x110101201110,[.raw 2 0x35ddf57 25 0x53405320a3105300a2e01271e230821021902141e15012d02]⟩,⟨2,0x1858ad6d5e,0x110101210001,[.raw 2 0x35dddfd 16 0x131012e012d020a02060a012f020c04]⟩,⟨2,0x157ce51a7c,0x111021010011,[.raw 2 0x357ddf5 17 0x52f052d0220021f021d040d0a0d013502]⟩,⟨2,0xcbc250ba92,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1c55354508,0x100101210001,[.raw 2 0x37dddfd 16 0x131012e012d020608012f020c020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t8831.length) := [(0x3798cb4a1b4,0,33),(0x349267dcf04,2,25),(0x19e112c1b6c,2,29),(0xe7005f9be,2,40),(0x9bd838d3e4e,2,49),(0x1408e13d51b4,3,3),(0x96b368a82ac,3,13),(0x753c3997b7c,3,14),(0x36730619f14,3,22),(0xfa6fff51f8,3,31),(0x14ee755bacc,3,33),(0x4fe20286234,10,14),(0xe5e6d59f4,10,51),(0xaa06d52fe0,12,14),(0x29dba634070,12,17),(0xbc5ee6b480,12,26),(0x58b5395dfb0,12,33),(0x56ec3bebe3c,12,43),(0x4c479e5cf8,13,45),(0x1e6bb65bd48,13,48),(0xfbcc5bbe2c,14,14),(0x8e252058d8,14,22),(0xa5fdd2ef0,14,39),(0x2ade9d2f390,14,44),(0x84504dab8c,14,48),(0x3d1c898c540,14,53),(0x3decc03f8,15,45),(0x60df96e98,21,24),(0xcd497bc134,21,29),(0xf70cf3bd2c,21,47),(0x13c994371b8,22,24),(0x14058e65978,22,32),(0x3decc03f8,22,47),(0x1195448ac6,22,51),(0xa21efe5c52,22,52),(0x601758f632c,22,53),(0x3a651dc63c,24,25),(0x1ce6c844180,24,36),(0x1729c65cf6,24,40),(0x2690b5dd89e,24,44),(0x42d5c05356,24,45),(0x64733a64110,24,46),(0x517a7d37b88,24,48),(0x5e6ef53cac4,24,49),(0x5d34f41ea6a,24,53),(0x228e38c930e,25,46),(0x228e38c930e,25,48),(0x9be1946c248,26,35),(0x3c20cb3336,29,48),(0x2a2576f6714,32,35),(0x102f97e6d2,32,40),(0x312e1b1eee,32,45),(0x5b83075844a,32,46),(0x4a2094f5e3e,32,48),(0x2fa171c12ae,32,49),(0x20385afd6bc,32,50),(0x15dc06e4654,32,51),(0x18b623917ac,32,52),(0x44143306fc8,32,53),(0x135c0bcc6a,33,40),(0x1b90832eaac,33,46),(0x2842c7066c6,33,49),(0x80fc2f10fc,33,50),(0x90214a22a0,33,53),(0x412e53df42c,35,43),(0x2076ff8b10,40,45),(0x631466cc,40,47),(0x427f517fb30,45,45),(0x2b883fe1a71,45,48),(0x4ded60c2920,46,47),(0x9651fc0007,46,52),(0x5240caae0b7,47,48),(0x112186b3aa2,47,51),(0x1631d3f9590,47,52),(0x112186b3aa2,47,53),(0x9651fc0007,48,52)]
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
theorem conclusion : AffineWireTree.Solves t8831 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N8831

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve8831 : AffineWireTree.Solves t8831 goal := N8831.conclusion
theorem solve8830 : AffineWireTree.Solves t8830 goal := N8830.conclusion
theorem solve8829 : AffineWireTree.Solves t8829 goal := N8829.conclusion
theorem solve8828 : AffineWireTree.Solves t8828 goal := N8828.conclusion
theorem solve8827 : AffineWireTree.Solves t8827 goal := AffineWireTree.combine t8827 l8827 goal solve8828 solve8829
theorem solve8826 : AffineWireTree.Solves t8826 goal := AffineWireTree.combine t8826 l8826 goal solve8827 solve8830
theorem solve8825 : AffineWireTree.Solves t8825 goal := AffineWireTree.combine t8825 l8825 goal solve8826 solve8831
theorem solve8824 : AffineWireTree.Solves t8824 goal := N8824.conclusion
theorem solve8823 : AffineWireTree.Solves t8823 goal := N8823.conclusion
theorem solve8822 : AffineWireTree.Solves t8822 goal := N8822.conclusion
theorem solve8821 : AffineWireTree.Solves t8821 goal := AffineWireTree.combine t8821 l8821 goal solve8822 solve8823
theorem solve8820 : AffineWireTree.Solves t8820 goal := AffineWireTree.combine t8820 l8820 goal solve8821 solve8824
theorem solve8819 : AffineWireTree.Solves t8819 goal := N8819.conclusion
theorem solve8818 : AffineWireTree.Solves t8818 goal := N8818.conclusion
theorem solve8817 : AffineWireTree.Solves t8817 goal := AffineWireTree.combine t8817 l8817 goal solve8818 solve8819
theorem solve8816 : AffineWireTree.Solves t8816 goal := N8816.conclusion
theorem solve8815 : AffineWireTree.Solves t8815 goal := AffineWireTree.combine t8815 l8815 goal solve8816 solve8817
theorem solve8814 : AffineWireTree.Solves t8814 goal := N8814.conclusion
theorem solve8813 : AffineWireTree.Solves t8813 goal := AffineWireTree.combine t8813 l8813 goal solve8814 solve8815
theorem solve8812 : AffineWireTree.Solves t8812 goal := N8812.conclusion
theorem solve8811 : AffineWireTree.Solves t8811 goal := AffineWireTree.combine t8811 l8811 goal solve8812 solve8813
theorem solve8810 : AffineWireTree.Solves t8810 goal := N8810.conclusion
theorem solve8809 : AffineWireTree.Solves t8809 goal := N8809.conclusion
theorem solve8808 : AffineWireTree.Solves t8808 goal := N8808.conclusion
theorem solve8807 : AffineWireTree.Solves t8807 goal := AffineWireTree.combine t8807 l8807 goal solve8808 solve8809
theorem solve8806 : AffineWireTree.Solves t8806 goal := N8806.conclusion
theorem solve8805 : AffineWireTree.Solves t8805 goal := N8805.conclusion
theorem solve8804 : AffineWireTree.Solves t8804 goal := AffineWireTree.combine t8804 l8804 goal solve8805 solve8806
theorem solve8803 : AffineWireTree.Solves t8803 goal := AffineWireTree.combine t8803 l8803 goal solve8804 solve8807
theorem solve8802 : AffineWireTree.Solves t8802 goal := AffineWireTree.combine t8802 l8802 goal solve8803 solve8810
theorem solve8801 : AffineWireTree.Solves t8801 goal := AffineWireTree.combine t8801 l8801 goal solve8802 solve8811
theorem solve8800 : AffineWireTree.Solves t8800 goal := AffineWireTree.combine t8800 l8800 goal solve8801 solve8820
theorem solve8799 : AffineWireTree.Solves t8799 goal := AffineWireTree.combine t8799 l8799 goal solve8800 solve8825
theorem solve8798 : AffineWireTree.Solves t8798 goal := N8798.conclusion
theorem solve8797 : AffineWireTree.Solves t8797 goal := N8797.conclusion
theorem solve8796 : AffineWireTree.Solves t8796 goal := N8796.conclusion
theorem solve8795 : AffineWireTree.Solves t8795 goal := AffineWireTree.combine t8795 l8795 goal solve8796 solve8797
theorem solve8794 : AffineWireTree.Solves t8794 goal := AffineWireTree.combine t8794 l8794 goal solve8795 solve8798
theorem solve8793 : AffineWireTree.Solves t8793 goal := N8793.conclusion
theorem solve8792 : AffineWireTree.Solves t8792 goal := AffineWireTree.combine t8792 l8792 goal solve8793 solve8794
theorem solve8791 : AffineWireTree.Solves t8791 goal := AffineWireTree.combine t8791 l8791 goal solve8792 solve8799
theorem solve8790 : AffineWireTree.Solves t8790 goal := N8790.conclusion
theorem solve8789 : AffineWireTree.Solves t8789 goal := AffineWireTree.combine t8789 l8789 goal solve8790 solve8791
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
    have v3089 : Valid t3089 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e3089 : evalLinear l3089 x = signedMass w 3406 := eval_mask w 3406 l3089 (by decide +kernel)
    have v5985 : Valid t5985 x := by
      refine push_valid 38 t3089 ⟨negLinear l3089, true⟩ x v3089 ?_
      change 0 < evalLinear (negLinear l3089) x
      rw [evalLinear_neg, e3089]
      exact neg_pos.mpr (hneg 3406 (by decide))
    have e5985 : evalLinear l5985 x = signedMass w 4819 := eval_mask w 4819 l5985 (by decide +kernel)
    have v7441 : Valid t7441 x := by
      refine push_valid 38 t5985 ⟨negLinear l5985, true⟩ x v5985 ?_
      change 0 < evalLinear (negLinear l5985) x
      rw [evalLinear_neg, e5985]
      exact neg_pos.mpr (hneg 4819 (by decide))
    have e7441 : evalLinear l7441 x = signedMass w 7505 := eval_mask w 7505 l7441 (by decide +kernel)
    have v8427 : Valid t8427 x := by
      refine push_valid 38 t7441 ⟨negLinear l7441, true⟩ x v7441 ?_
      change 0 < evalLinear (negLinear l7441) x
      rw [evalLinear_neg, e7441]
      exact neg_pos.mpr (hneg 7505 (by decide))
    have e8427 : evalLinear l8427 x = signedMass w 3207 := eval_mask w 3207 l8427 (by decide +kernel)
    have v8607 : Valid t8607 x := by
      refine push_valid 38 t8427 ⟨negLinear l8427, true⟩ x v8427 ?_
      change 0 < evalLinear (negLinear l8427) x
      rw [evalLinear_neg, e8427]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e8607 : evalLinear l8607 x = signedMass w 5804 := eval_mask w 5804 l8607 (by decide +kernel)
    have v8789 : Valid t8789 x := by
      refine push_valid 38 t8607 ⟨negLinear l8607, true⟩ x v8607 ?_
      change 0 < evalLinear (negLinear l8607) x
      rw [evalLinear_neg, e8607]
      exact neg_pos.mpr (hneg 5804 (by decide))
    exact solve8789 x (fun j => hw.nonneg _) (weights_mass w hw) v8789
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H4_R1.H3 := W113Vega13.PhysicalCase.solution
