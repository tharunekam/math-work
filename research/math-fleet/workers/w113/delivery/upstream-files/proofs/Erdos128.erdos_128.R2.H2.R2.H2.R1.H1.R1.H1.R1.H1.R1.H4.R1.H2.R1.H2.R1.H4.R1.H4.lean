import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
def t3090 := AffineClosure.positive t3089 l3089
def l3090 : Linear 13 := ![1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t4450 := AffineClosure.negative t3090 l3090
def l4450 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t5302 := AffineClosure.negative t4450 l4450
def l5302 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t5500 := AffineClosure.negative t5302 l5302
def l5500 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,1]
def t5700 := AffineClosure.negative t5500 l5500
def l5700 : Linear 13 := ![-1,1,-1,-1,1,-1,1,1,-1,1,1,-1,1]
def t5892 := AffineClosure.negative t5700 l5700
def l5892 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5893 := AffineClosure.positive t5892 l5892
def l5893 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,-1,1,1]
def t5894 := AffineClosure.positive t5893 l5893
def l5894 : Linear 13 := ![1,1,1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t5895 := AffineClosure.positive t5894 l5894
def l5895 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5896 := AffineClosure.positive t5895 l5895
def l5896 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5897 := AffineClosure.positive t5896 l5896
def l5897 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t5898 := AffineClosure.positive t5897 l5897
def l5898 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,1]
def t5899 := AffineClosure.positive t5898 l5898
def t5900 := AffineClosure.negative t5898 l5898
def t5901 := AffineClosure.negative t5897 l5897
def l5901 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,1,-1,1]
def t5902 := AffineClosure.positive t5901 l5901
def l5902 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t5903 := AffineClosure.positive t5902 l5902
def t5904 := AffineClosure.negative t5902 l5902
def t5905 := AffineClosure.negative t5901 l5901
def l5905 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t5906 := AffineClosure.positive t5905 l5905
def t5907 := AffineClosure.negative t5905 l5905
def t5908 := AffineClosure.negative t5896 l5896
def l5908 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5909 := AffineClosure.positive t5908 l5908
def t5910 := AffineClosure.negative t5908 l5908
def t5911 := AffineClosure.negative t5895 l5895
def l5911 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5912 := AffineClosure.positive t5911 l5911
def l5912 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5913 := AffineClosure.positive t5912 l5912
def t5914 := AffineClosure.negative t5912 l5912
def t5915 := AffineClosure.negative t5911 l5911
def l5915 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t5916 := AffineClosure.positive t5915 l5915
def t5917 := AffineClosure.negative t5915 l5915
def t5918 := AffineClosure.negative t5894 l5894
def l5918 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t5919 := AffineClosure.positive t5918 l5918
def l5919 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5920 := AffineClosure.positive t5919 l5919
def t5921 := AffineClosure.negative t5919 l5919
def t5922 := AffineClosure.negative t5918 l5918
def l5922 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5923 := AffineClosure.positive t5922 l5922
def l5923 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,-1,1,-1,-1,1,1]
def t5924 := AffineClosure.positive t5923 l5923
def l5924 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t5925 := AffineClosure.positive t5924 l5924
def t5926 := AffineClosure.negative t5924 l5924
def l5926 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5927 := AffineClosure.positive t5926 l5926
def t5928 := AffineClosure.negative t5926 l5926
def t5929 := AffineClosure.negative t5923 l5923
def t5930 := AffineClosure.negative t5922 l5922
def l5930 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5931 := AffineClosure.positive t5930 l5930
def t5932 := AffineClosure.negative t5930 l5930
def l5932 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,1,-1,-1,-1,1]
def t5933 := AffineClosure.positive t5932 l5932
def t5934 := AffineClosure.negative t5932 l5932
def l5934 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5935 := AffineClosure.positive t5934 l5934
def t5936 := AffineClosure.negative t5934 l5934
def t5937 := AffineClosure.negative t5893 l5893
def l5937 : Linear 13 := ![1,1,1,-1,-1,-1,-1,-1,1,-1,1,1,-1]
def t5938 := AffineClosure.positive t5937 l5937
def l5938 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5939 := AffineClosure.positive t5938 l5938
def l5939 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t5940 := AffineClosure.positive t5939 l5939
def l5940 : Linear 13 := ![1,1,1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t5941 := AffineClosure.positive t5940 l5940
def t5942 := AffineClosure.negative t5940 l5940
def t5943 := AffineClosure.negative t5939 l5939
def l5943 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t5944 := AffineClosure.positive t5943 l5943
def l5944 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5945 := AffineClosure.positive t5944 l5944
def t5946 := AffineClosure.negative t5944 l5944
def t5947 := AffineClosure.negative t5943 l5943
def t5948 := AffineClosure.negative t5938 l5938
def t5949 := AffineClosure.negative t5937 l5937
def l5949 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t5950 := AffineClosure.positive t5949 l5949
def t5951 := AffineClosure.negative t5949 l5949
def l5951 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5952 := AffineClosure.positive t5951 l5951
def t5953 := AffineClosure.negative t5951 l5951
def t5954 := AffineClosure.negative t5892 l5892
def l5954 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t5955 := AffineClosure.positive t5954 l5954
def l5955 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,1,-1,-1,-1,1]
def t5956 := AffineClosure.positive t5955 l5955
def l5956 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t5957 := AffineClosure.positive t5956 l5956
def l5957 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5958 := AffineClosure.positive t5957 l5957
def l5958 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t5959 := AffineClosure.positive t5958 l5958
def t5960 := AffineClosure.negative t5958 l5958
def t5961 := AffineClosure.negative t5957 l5957
def t5962 := AffineClosure.negative t5956 l5956
def l5962 : Linear 13 := ![1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5963 := AffineClosure.positive t5962 l5962
def t5964 := AffineClosure.negative t5962 l5962
def l5964 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t5965 := AffineClosure.positive t5964 l5964
def l5965 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t5966 := AffineClosure.positive t5965 l5965
def t5967 := AffineClosure.negative t5965 l5965
def t5968 := AffineClosure.negative t5964 l5964
def t5969 := AffineClosure.negative t5955 l5955
def l5969 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t5970 := AffineClosure.positive t5969 l5969
def t5971 := AffineClosure.negative t5969 l5969
def t5972 := AffineClosure.negative t5954 l5954
def l5972 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t5973 := AffineClosure.positive t5972 l5972
def l5973 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5974 := AffineClosure.positive t5973 l5973
def l5974 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5975 := AffineClosure.positive t5974 l5974
def t5976 := AffineClosure.negative t5974 l5974
def t5977 := AffineClosure.negative t5973 l5973
def l5977 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5978 := AffineClosure.positive t5977 l5977
def t5979 := AffineClosure.negative t5977 l5977
def t5980 := AffineClosure.negative t5972 l5972
def l5980 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,1]
def t5981 := AffineClosure.positive t5980 l5980
def l5981 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t5982 := AffineClosure.positive t5981 l5981
def t5983 := AffineClosure.negative t5981 l5981
def t5984 := AffineClosure.negative t5980 l5980
end W113Vega13.C00

namespace W113Vega13.C00.N5899
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5899.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xb3a7ce,0x110100211100,[.raw 2 0x35dfd5f 12 0x12b020a0401390132012e06]⟩,⟨2,0x99e81e5,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x3d87564,0x110101000120,[.raw 2 0x35ddfdf 14 0x1370201390131012b020c02030a]⟩,⟨2,0x47ae772,0x110201000110,[.raw 2 0x35fdfd7 31 0x137020a3919380f341931022828240421041d041a0818021702163203371b]⟩,⟨2,0x603e006,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360203040130020c04]⟩,⟨2,0x818d2e2,0x1010100120,[.raw 2 0x3f777df 12 0x1300201330224020a020308]⟩,⟨2,0xaccad1,0x1010101120,[.raw 2 0x3f7775f 12 0x13002030401330224020a06]⟩,⟨2,0x86e92cd,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x4ef8500,0x1002100111100,[.raw 2 0x1fdf55f 8 0x138020304012c02]⟩,⟨2,0x4347d50,0x1001010110021,[.raw 2 0x1f775fd 12 0x1390131012b020c08012d02]⟩,⟨2,0x40c0186,0x1200010001111,[.raw 2 0x1ff7f55 25 0x13402193819371931192e02280326322332221420281d7d15]⟩,⟨2,0x22e5f9,0x1001010100210,[.raw 2 0x1f777f7 10 0x130020c040136020304]⟩,⟨2,0x21f3a3f,0x1101001010021,[.raw 2 0x177ddfd 12 0x1330201300224020a020308]⟩,⟨2,0xa7fb57,0x1001011200011,[.raw 2 0x1f75ff5 12 0x1390132012e06012b020a04]⟩,⟨2,0x1a3138d,0x1011011020011,[.raw 2 0x1d75ff5 6 0x13902012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5899.length) := [(0xcb660,0,0),(0x1965c1,0,1),(0x196749,0,2),(0x1969d9,0,3),(0x196e0c,0,4),(0x196e1d,0,5),(0x19660c,0,6),(0x196630,0,7),(0x196676,0,8),(0x196a8c,0,9),(0x1963c4,0,10),(0x1964cb,0,11),(0x196d25,0,12),(0xcb4d6,1,1),(0x1969cc,1,2),(0x1969ca,1,3),(0x196609,1,4),(0x1967aa,1,5),(0x196a25,1,6),(0x19694f,1,7),(0x196ab3,1,8),(0x19665f,1,9),(0x196d35,1,10),(0x196aea,1,11),(0x196352,1,12),(0xcb4fd,2,2),(0x196778,2,3),(0x196547,2,4),(0x19689e,2,5),(0x1967af,2,6),(0x196b07,2,7),(0x196a2f,2,8),(0x196483,2,9),(0x196d85,2,10),(0x196b12,2,11),(0x19629b,2,12),(0xcb14e,3,3),(0x196761,3,4),(0x196a5e,3,5),(0x1967b5,3,6),(0x1969a5,3,7),(0x196749,3,8),(0x1969c2,3,9),(0x19676c,3,10),(0x19679b,3,11),(0x1966fd,3,12),(0x27f26da7,3,15),(0x3f490337,3,24),(0x57a83816,3,32),(0x29a0e16,3,36),(0x6df021c,3,40),(0x5532d8f1,3,49),(0xe020b3fc,3,55),(0x1b4aa996,3,56),(0x8765eca6,3,57),(0xcb737,4,4),(0x196cad,4,5),(0x1966c2,4,6),(0x1966fa,4,7),(0x196616,4,8),(0x196bf2,4,9),(0x196278,4,10),(0x1964ef,4,11),(0x196d78,4,12),(0xcb251,5,5),(0x1966ed,5,6),(0x196acd,5,7),(0x196763,5,8),(0x19674d,5,9),(0x19652d,5,10),(0x196a38,5,11),(0x1970d5,5,12),(0xcb595,6,6),(0x1968e8,6,7),(0x1969f0,6,8),(0x196a78,6,9),(0x31d75e06,6,10),(0x196953,6,11),(0x1965b1,6,12),(0xcb34e,7,7),(0x19685e,7,8),(0x196a34,7,9),(0x19695a,7,10),(0x196707,7,11),(0x196978,7,12),(0xcb46b,8,8),(0x1968fa,8,9),(0x1969cb,8,10),(0x19693d,8,11),(0x1967b0,8,12),(0xcb5f1,9,9),(0x19677d,9,10),(0x1967f9,9,11),(0x196b94,9,12),(0xcb613,10,10),(0x196a81,10,11),(0x1966a1,10,12),(0x14d1f136,10,24),(0x7c2bfd43,10,36),(0x9534b107,10,46),(0x17ade8f6,10,47),(0x5bf98e7a,10,48),(0x55f57622,10,52),(0x64e36ffd,10,54),(0x1cb7a565,10,57),(0xcb47d,11,11),(0x1963f6,11,12),(0xcb3c7,12,12),(0x90eea72b,12,24),(0x341d25e,12,48),(0x1a6793d2,12,54),(0x10988498,14,49),(0x3f7cd36,22,49),(0xcdc2f9f,22,52),(0xd7f329,24,40),(0x2a8ced3b,24,49),(0x113470a5,24,50),(0x1a77993,24,56),(0x527363,29,45),(0xedd17e,29,47),(0x5c1e483,29,48),(0xfce3ff3,29,54),(0x1a2018e8,29,57),(0x2e1a586d,32,56),(0x2db4d0,33,40),(0x383a94c,33,52),(0x374a12e6,35,49),(0x84775402,36,48),(0x2e7150b,36,50),(0xf3418b7,36,52),(0x7124c561,36,54),(0x246312ca,36,56),(0x3600e57,38,49),(0x3a01d45,40,53),(0x173e48d,40,54),(0x6f36b5,40,57),(0xb781ecb,45,54),(0x63970d7,46,49),(0x17bcd2b7,46,56),(0x1f4b7377,47,49),(0xd0425a2,48,49),(0xc29100b,48,50),(0x2430e489,48,55),(0x15428f99,48,56),(0xdd83a62,49,51),(0x146a4a66,49,56),(0x201e9d2a,49,57),(0xb2ffbc0,50,55),(0x3cefd2a,52,52),(0x5a5b18d,52,54),(0x11d3b5fe,52,55),(0x128e3b22,52,57),(0x18898236,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2b7310,![8,-8,-14,3,-8,4,6,-1,15,-8,15,9,-40]),(0x66ec7,![20,-16,7,0,30,25,-28,-3,-19,-40,-5,16,5]),(0x20166,![22,-18,-40,0,21,-29,10,36,9,0,5,15,0]),(0x12c417,![8,16,-14,0,22,-8,22,-40,2,1,-38,17,-27]),(0xf1296,![7,18,21,0,-2,-34,3,-1,-10,-8,-13,14,40]),(0x60de2,![2,-9,10,0,8,40,-3,-19,-24,-22,4,-4,0]),(0x24b8849,![1,-1,0,0,0,0,-1,2,-1,1,2,-2,4]),(0x88660,![10,-7,4,0,-4,1,-7,16,-11,10,19,-17,40]),(0xb0fbb,![27,-23,-40,0,39,-2,16,1,-11,5,-26,10,13]),(0xea216,![3,8,40,0,-7,30,-27,-20,-19,-38,-4,4,5]),(0x4b6b963,![1,-3,-1,0,1,3,1,-3,2,-1,1,0,-4]),(0xb57dd,![38,-23,-21,2,40,23,-18,-2,-13,12,-30,-22,33]),(0xa6d40,![6,9,-7,-40,-10,8,-5,5,-8,6,-6,-5,-13])]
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
theorem conclusion : AffineWireTree.Solves t5899 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5899

namespace W113Vega13.C00.N5900
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5900
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5900.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xb8409b251d73e1c1a08,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1914576056405c548d32,0x110101000120,[.raw 2 0x35ddfdf 12 0x137020131020c0204020308]⟩,⟨2,0x391e4e1fd61d448655e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x2dee99f804adab4b62a,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x48630ad419394c84e8a,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x72df16a4167716864a6,0x110101010120,[.raw 2 0x35ddddf 12 0x1370204040131020c020306]⟩,⟨2,0x8be27fcff27783eecb8,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0xbbc3e2eb186b59f36e4,0x110101010201,[.raw 2 0x35dddfd 10 0x136020130020c020306]⟩,⟨2,0x5f51c57704e54897ce6,0x110101011102,[.raw 2 0x35ddd5f 10 0x1360203040131020c04]⟩,⟨2,0x7d2f7f4723db748f48,0x100101211100,[.raw 2 0x37ddd5f 31 0x53905370534052f052b02210820041902180217021119170131020c020a06]⟩,⟨2,0x13e3cd524b20feae9abc,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x133020139020a020706]⟩,⟨2,0x1bacce656e493e44bc8,0x1002100110100,[.raw 2 0x1fdf5df 8 0x13802012c020304]⟩,⟨2,0xe3243d07b3d5a4f1cdc,0x1002100111100,[.raw 2 0x1fdf55f 8 0x138020304012c02]⟩,⟨2,0xf638674d83869a66fc,0x1012100110100,[.raw 2 0x1ddf5df 10 0x138020a04012f020304]⟩,⟨2,0x90aa1a064e527fe603e,0x1200010001111,[.raw 2 0x1ff7f55 25 0x13402193819371931192e02280326322332221420281d7d15]⟩,⟨2,0x8d4d3d451b78fd35fcc,0x1010101120,[.raw 2 0x3f7775f 12 0x13002030401330224020a06]⟩,⟨2,0x20f5af3bf6ebcefe7ba,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c04012b020a04]⟩,⟨2,0x8b2e8ad7d1c943c595e,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x17e64d1f1d1c740eff2,0x1011010200011,[.raw 2 0x1d77ff5 31 0x131020c020a06053905370534052f052b0221082004190218021702111917]⟩,⟨2,0x49470f699458c30127a,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110139020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5900.length) := [(0xcdd5a1b7163867b3f954,3,32),(0x471200a8fa53b747dbc,3,38),(0xfd5ded892ceaef6a912,3,40),(0x64631f8f50b58bc68204,6,29),(0x5b271be4d093f38cf264,10,14),(0x253dedc3a90eb643ff8,10,22),(0x8d840193a1496d75dc4,10,26),(0x4be7c0127cd62b3c204c,10,31),(0x11a71d295ca24aecce6,10,39),(0x332def68914f606c579c,12,24),(0x1376465d11546412a63c,12,33),(0xb368984c0cb485bf6c,14,29),(0xb2132767684749d83e0,15,52),(0x1274e5a073af67961242,15,54),(0x11ad798bd260fb37373a,15,57),(0x46cadb86b3d03cd6fae,17,56),(0x10d5854e9bf79c520424,20,45),(0x7095f1bc7e9c7b01540,20,55),(0xa8dbc2cb27fc4b4b136,21,49),(0x97c47ff3b990441ef24,22,22),(0x21509203dfa4e207eef0,22,52),(0x14f010facf852dc2934e,22,55),(0x263754d8e093172783d0,22,56),(0x1ceb126063f0f7d7201e,22,57),(0x7597aba1fb647620f2,24,38),(0x3accee9e5587b758170,24,40),(0x19b784bb9f6d786110f2,24,45),(0xa20cc5440f5ed77b5b8,24,52),(0x2790c446c132e649fdb6,24,55),(0x3efd5f7ac0c814af5038,24,57),(0x77667489d20ae51a10,25,40),(0x12ebadd3d5677ef80aa,29,38),(0x37765bfe2a417ffa10,29,40),(0x17f6a9235e6d9965120c,29,45),(0x17e102b53f57acc7b5f2,29,46),(0x1e51f0588655fa1ef5d4,29,47),(0x53ba0ab5a2391441c554,29,54),(0x379010f7f8927faee770,31,36),(0x6f56414762c88335a28,31,49),(0x1462528633a78a456aaa,31,55),(0x12e15cb300d7c5a65954,32,32),(0x518aa13a86e7c5cc6154,32,36),(0x13e18c6556d65833736,32,40),(0x9ea4edfd434597f75c2,32,43),(0x6c0aa7e51cef4fb3e5b6,32,49),(0x4a402911fe8ad236300,32,56),(0x2dab82a7cd8c1500487c,32,57),(0x8ec3ed7275a69159f8c,33,56),(0x27a87b8ee6370ceafe8a,33,57),(0x6c695840afbc0b505268,34,53),(0xa11dc95b4bdbc535e78,36,38),(0x631e3a08f0395bde10e0,36,48),(0x14ea3e13ff213952b9792,36,54),(0x3f4d6544223a16440e0,38,49),(0x183cadd6ef20f69fdff,40,47),(0xaf58e7eb4deef2f671,40,49),(0x9b92480848cdc00a104,40,53),(0xc7b1c444240fe6abf8,41,54),(0x5703ce3db1606440eea8,45,55),(0x358cd74b8eb18d770742,45,56),(0x4443a5a73152d5f233d3,46,49),(0x3f3dc80a973fd2746758,48,52),(0x1f68340c58526f418782,48,57),(0x592700a326ad8aa117a6,49,49),(0xaae1e6553844b14d84a,49,54),(0x5869caf442d31fae13be,51,51),(0x8714a319f9b888a2ab5,51,56),(0x4daa9ec43d04325fcdfe,52,52),(0x25de4e740185e90abac2,53,57),(0x241806f310665c6930d5,54,57),(0x6920cec14756d301c0da,55,57),(0x4ec7f1444dbf3c343295,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5900 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5900

namespace W113Vega13.C00.N5903
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5903
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5903.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xd68723a08dd52da8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xca4073a0d49768da,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1d257bbd54ee3cefa,0x110101000120,[.raw 2 0x35ddfdf 12 0x137020131020c0204020308]⟩,⟨2,0x33215e27c73003a4,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x337779d16ce3c30,0x110101001210,[.raw 2 0x35ddf77 8 0x12d02013a020004]⟩,⟨2,0xb856bb64bdd558dc,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360203040130020c04]⟩,⟨2,0x96c4027710cbe212,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224020306012c02]⟩,⟨2,0x131a2419131cd6484,0x1010100120,[.raw 2 0x3f777df 12 0x13002013901380133022408]⟩,⟨2,0x29f40d220f33129a,0x1010101120,[.raw 2 0x3f7775f 12 0x13002030401330224020a06]⟩,⟨2,0x643178101e4f523c,0x1001010110200,[.raw 2 0x1f775ff 8 0x13a02012d020004]⟩,⟨2,0x135ed350b6678d54,0x110101010201,[.raw 2 0x35dddfd 15 0x13602013901340130012e0203020b]⟩,⟨2,0x2d97f3bbddd290a0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x9bc8dd0a5b957d56,0x1200010001111,[.raw 2 0x1ff7f55 27 0x13402323a193932371931192e192b0428012732231420281d7d17]⟩,⟨2,0x76b9b54bdaf8abb4,0x1101001010021,[.raw 2 0x177ddfd 12 0x13302013901380130022408]⟩,⟨2,0x112995a575e7cfec,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x87cbcaec6a63924c,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013a0224020306]⟩,⟨2,0x4f0804d480215316,0x1001011200011,[.raw 2 0x1f75ff5 25 0x5380a3305320a310f2e0a24041706150a0c2313012b020a04]⟩,⟨2,0x3cf1a352375e9be0,0x1011011200011,[.raw 2 0x1d75ff5 27 0xa380f310f2e0a24021d041c021902170a15320c320a3217012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5903.length) := [(0x1f3832612940e03cc,3,15),(0x9836b3893c0d9f1a,3,38),(0xad0f46176ff33a8,3,39),(0x7f078c5334e8c8b8,3,40),(0x60e6cb5e622d18f4,3,41),(0x2678518d0fd996148,10,21),(0x5832e91acc8a02ff4,10,22),(0x2581158ccccff6dd0,10,31),(0xb64d273374762ef6,10,50),(0xc707a109230b9b882,10,52),(0xd4da12b9cca028792,12,54),(0xfe88318044cc884ce,12,58),(0x2770a989d6e7d3a7a,13,56),(0x97e1461e0f97e6b2,14,56),(0x4e90b8f084ff16,15,57),(0x708c623dcf1209c8,18,56),(0x4e2534f1a307bac4,19,56),(0x66dfaf0fe43286e0,20,24),(0x1a560b636ed38e85c,21,49),(0x36a36ab670661d14,22,22),(0x280655a6768c8cf00,22,36),(0x28d00c720359fde84,22,50),(0x196cff32d5836bba0,22,52),(0x2b1e2d659c4106040,22,55),(0xb5f0a93543fcd1fe,22,56),(0x69e3e581fc95e2a4,23,29),(0xeb0e0bc27b51544,23,40),(0x1cf4ade0feb0ea37c,23,49),(0x172677e651890e026,23,56),(0x84a06b4da946a14,24,29),(0x256c92bbbe332ce0,24,40),(0x16878b75b48dde7c,24,45),(0x42cdfbd7ada7c67f8,24,52),(0x71d242943e0801714,24,55),(0x31c2a2cf28ddefc1a,24,57),(0x7aa215f25993aac,28,49),(0x3bee8337992c26f8,29,29),(0xc85121cae17fdbda,29,51),(0x1e7532ab6996b1d48,29,54),(0x81f71a76fb352e46,29,56),(0x5deeeb95b293d520,29,58),(0x55181de5e5e5d56e2,31,55),(0x362c9b116738145d8,32,43),(0x22e99524a8c6189a4,32,49),(0x1d95dbf480d530442,32,50),(0x5100240cbbf7a728,32,51),(0x1ca880779e8d7e4d0,32,57),(0x1180a73ded43a21a,33,56),(0x3309ec533d15a04,34,54),(0xfb74ee7790b73f84e,34,58),(0x877212b3020a87566,36,50),(0xa2d8e3e6dcb38b39a,36,54),(0x11da3c71c9103828e,36,57),(0xae296f3335edacf60,36,58),(0xa66d096650ae84bc,38,49),(0xe998deef56f636d5,40,45),(0xf93f3741976c8d3,40,48),(0xd6554ea0ddbf9e4e,40,54),(0x51ae5bafc2c059c7,40,58),(0xcaaeab2f783c42af,43,43),(0x63482ffad4e3c1c0d,46,57),(0x52c6407331ba8eca2,47,49),(0x4ba5256eae5b26226,48,49),(0x60df118cee52d6fa5,49,50),(0x1943a89a599dee2a0,49,54),(0x69b3a1d30c6f43a72,50,55),(0x323589637eea06956,50,58),(0x1d62b4132fd49bb3b,51,51),(0x1ad8b4a3f3005e9e5,51,53),(0x60b020ab47d82e854,52,52),(0x65a88b0d4ed9f18a,52,54),(0x84cf0c665861c401,54,55),(0x10e343a183ed880c7b,55,55),(0x1fdc6bede1a03769a,57,58)]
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
theorem conclusion : AffineWireTree.Solves t5903 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5903

namespace W113Vega13.C00.N5904
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5904
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5904.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x61e531f914a0998fae60,0x110100211100,[.raw 2 0x35dfd5f 25 0x12b020a04053a053205310a2e041902170215020e0a0c1913]⟩,⟨2,0x70ab5820b4906735ec42,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b024b3a19314b2e022903281e1914163c15320c01c80a02ac15]⟩,⟨2,0x19cb657e20208474ee9ba,0x1001010100120,[.raw 2 0x1f777df 10 0x130020c04013a020404]⟩,⟨2,0xd27192e091b385f143e8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2df33d16cac7c4faaaf2,0x1001010200110,[.raw 2 0x1f77fd7 33 0x130020c04233a143914350f321431052b0428282428231422122112200c19731b]⟩,⟨2,0x8fd9ce7b34116cf3798c,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360203040130020c04]⟩,⟨2,0x1a16c8a4ec9adc410cb0,0x110101011021,[.raw 2 0x35ddd7d 10 0x13a0204040130020c04]⟩,⟨2,0xa90f426de24f2120e688,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1a81a187a8029ba054a3c,0x110101000120,[.raw 2 0x35ddfdf 12 0x137020131020c0204020308]⟩,⟨2,0x16afc12c1a0fef72515a6,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x75056fe93d626e42a6f8,0x100101211100,[.raw 2 0x37ddd5f 31 0x537053405330532052f052d052b0a2004190418021719170131020c020a06]⟩,⟨2,0x2f5316c921a91ab16d3a,0x110101011102,[.raw 2 0x35ddd5f 10 0x1360203040131020c04]⟩,⟨2,0x109bc83276450144f210,0x1110201001011,[.raw 2 0x15fdf75 19 0x13a020c04053705360a3102200618020d0a0d]⟩,⟨2,0x8a2d7b181556ad8865f8,0x1110101010021,[.raw 2 0x15dddfd 12 0x1330224020a060130020304]⟩,⟨2,0x2febb444bc5fba823db4,0x1101001010021,[.raw 2 0x177ddfd 12 0x13302013901380130022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5904.length) := [(0x75fab675b0757371fd82,6,40),(0xac18b74ff429c67c837d4,10,14),(0x25f8938c10e16386f568,10,31),(0x2f2c22f2f957244dcc0a,10,39),(0x4c407a9c3fa99fa1b4dc,12,32),(0x116c48c2cd7a12af6e73e,12,48),(0x32153ab289b95b8efe7c,13,13),(0x356dd8195d87f448f1520,13,24),(0xa78bd0020775450aa7a4,13,29),(0x240479742c48d89cf06e,13,51),(0x31e37a6a936f1381cb048,13,56),(0x3191445805abdc835440,14,24),(0x129e44bc67e690e5f48a,14,40),(0xd58e0a34c7b64e6b9512,14,49),(0x16d35738bbc8e2e5b2ee6,14,55),(0x7df71fe2577269f6d8bc,14,56),(0x62d6f1e859292509d3da,14,58),(0x17a4b5b408de4a734e4ec,15,52),(0x45e1718108e2471a2718,20,55),(0x1c206393887a917dd7e34,21,49),(0xa146a3804c696935b9a4,22,22),(0x88a93f52190b02657acc,22,24),(0xb7e6b7a0d672920ccba,22,48),(0xbbe1139e62f1463883d2,22,50),(0x1b11faf9ce4069145a214,22,52),(0x441f3c05dfd3097e5976,22,56),(0x321f10582991153c2a5ec,24,29),(0xb3031f817ee53bac3608,24,34),(0x1010edf08c305f11c142c,24,35),(0x3907a923f0568518cf4a,24,39),(0x91fe7f4b13e2453319de,24,40),(0x382edaac87f3a9b84f634,24,52),(0x6077c3d740f27e585b3ec,24,55),(0x14582ac106967f163b12,25,57),(0x2bc6306d493802bf40862,27,55),(0x1bc21cec89e97e89b06,29,40),(0x294113aafdeddf9e28d7e,29,51),(0x2ba4d88c4f4d69ddcd3ca,29,54),(0x812b7abca352688d336f6,29,56),(0x4438288c28dece7aedb4e,29,58),(0x178a195e2e79486eeaf84,32,35),(0x14a19848feb1703932870,32,36),(0x545a23f3e34a7bdbc8b9a,32,43),(0x29d05b33eb7d89a6c39c,32,50),(0xd55240ca15287b22c7fc,32,52),(0x149b8d0a1057d4186020c,32,57),(0x763ee7ca9a92d590f226,33,52),(0x55ad358e4e8fe13b6e73c,36,53),(0x77c38fcd0f40c3756e3a4,36,54),(0xb9cad2d3ecd552b29bcf6,36,57),(0x6cba13b90e5816fe6210,38,49),(0xbe6d5623fd1b94cdb0ec,38,58),(0xd78ba7c8c455ddb8d55,40,45),(0x7d74bc702968753c4f30,40,53),(0x619e1c59d3f9f960aa17,40,54),(0xa04b58ee73951657146,40,55),(0x2b66cd3cbc6a42795d29,40,56),(0x18eb3032948b0104b4c4,41,54),(0x106e2ec64620fa11a69e7,43,53),(0x2dde74d539c0fea0a46c4,45,52),(0x17c6ce8b1abae9ffb97f2,45,58),(0x3dfb5089f026709ecafc4,48,50),(0x527e1b8bc04774057811,48,52),(0x1d129c89063d7af60276f,49,55),(0x595457cbd390d22c0dcd,50,50),(0x2a69e1f30efbdaf55a610,50,54),(0x6c157d48db40b4decf638,51,51),(0x63cfe02551c981575c2ce,52,52),(0x289ad1086e121ed47f877,52,53),(0x2736ef670dac1657c1e72,52,54),(0x4b2a88ce4b9d468db6b0a,54,55),(0x247e65ab2af7032b3e7d4,54,58),(0x6eb09bfbde847f28e0e40,55,55),(0x11ed44bab7b2fce6d6654,55,58),(0x391242449560d56f309cd,56,56),(0xb63fadec4b0c616b78fa,56,57),(0x459ed9fc8fc06b6341161,56,58)]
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
theorem conclusion : AffineWireTree.Solves t5904 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5904

namespace W113Vega13.C00.N5906
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5906
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5906.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x1b195d43c8d06a3d29de,0x110101010021,[.raw 2 0x35dddfd 12 0x13a0224040130020c020306]⟩,⟨2,0x531b09af916c31a3948,0x1001010100120,[.raw 2 0x1f777df 12 0x130020c04013a0224020306]⟩,⟨2,0x4a35197f52b57d20ec0,0x110101011102,[.raw 2 0x35ddd5f 10 0x1360203040131020c04]⟩,⟨2,0x6d3393b8883e7a25f34,0x100101211100,[.raw 2 0x37ddd5f 29 0x14390a32052d0a2b06211020021e081908180a1141150131020c020a06]⟩,⟨2,0x15bd0c7de10080708dac,0x110101000120,[.raw 2 0x35ddfdf 12 0x137020131020c0204020308]⟩,⟨2,0x819e464884aec898b0c,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020a380f310f2e0a24021d041c021902170a15320c320a3217]⟩,⟨2,0xb203cb44ff491936196,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1e80a9479f659c7fc2a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x18ac4cfdc9fb973daa1a,0x1001010101120,[.raw 2 0x1f7775f 12 0x130020c020306013a022404]⟩,⟨2,0x2d2c602f098689c7fb8,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x39f867462b11a3763f8,0x1110100211100,[.raw 2 0x15dfd5f 12 0x12b020c020a060131020604]⟩,⟨2,0x36fcdd1f33571904a28,0x100101210100,[.raw 2 0x37ddddf 16 0x136012e012b060131020c020a020308]⟩,⟨2,0x134291d7412582f6002,0x1100101211100,[.raw 2 0x17ddd5f 19 0x5340a240420021904110a0c0f0d0131020a04]⟩,⟨2,0xd596ba0d96dd64564c,0x1101001010021,[.raw 2 0x177ddfd 12 0x1330201300224020a020308]⟩,⟨2,0x11d03ca9752de5d9cb0,0x10110101120,[.raw 2 0x3dd775f 12 0x1300224020a020308013302]⟩,⟨2,0xd1b3d05c7f1d4cbf680,0x111001010021,[.raw 2 0x357ddfd 12 0x13a0201300224020c020308]⟩,⟨2,0x4ed73f698e614301f20,0x110101010201,[.raw 2 0x35dddfd 10 0x136020130020c020306]⟩,⟨2,0xce76996300f032c322,0x1110101000120,[.raw 2 0x15ddfdf 12 0x137020c0401310204020306]⟩,⟨2,0x519cbcf420a573c0502,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,0xf616764e2ab913751e8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x27178eb6393e4b8a1f6,0x1000110101120,[.raw 2 0x1fd775f 12 0x1300224020c020308013a02]⟩,⟨2,0x124a6658562e99c0a74,0x1010200011,[.raw 2 0x3f77ff5 31 0x1310201261e2152200a1914150a1414120a110a10140f0a0d02e80c01ff19]⟩,⟨2,0x7454e199ac7d00c120,0x11010200011,[.raw 2 0x3d77ff5 19 0x131020a0405340a240420021904110a0c0f0d]⟩,⟨2,0x85e9064e27eb32d259c,0x110021000011,[.raw 2 0x35fdff5 24 0x139020a04012a01290128012701261421141a461801af11]⟩,⟨2,0x2bf604577cc1f469a04,0x1110021000011,[.raw 2 0x15fdff5 29 0x139020c020a060a3805361e310a3001260c210220021d021c18183215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5906.length) := [(0x4141d53f2774ed7c281c,3,15),(0x501290a263ccebc7090,3,38),(0xe83fc9850ec2324d1b4,10,14),(0x409a7e0f61ce8199b85c,10,31),(0xdd4528fa54a9c7cf5a6,10,40),(0x4fdb5b2910de3783bf14,12,28),(0x1b5da0393f69bd2aca98,12,38),(0x3955a911cc9e4aaa5ce,12,40),(0x1e80a9479f659c7fc2a,12,42),(0x1be6e0d7b586904da008,13,29),(0x29fc23ffbcc4958fee,13,40),(0x61e54a881a11da4496,13,56),(0x247c86e5ff8220a88112,13,57),(0x3e1ba7b9b748485d3ca4,14,36),(0x1546d4e9c83c118ec9b8,15,52),(0x310c72a65b7ffe529362,15,54),(0x597d0bb7a13431360ec,16,24),(0x1ad61fd6014f52ee1cac,20,55),(0x7a4f6cb1ab8032ae74,21,22),(0x5af6a43860363847142,21,50),(0x298ecaaff28237e17f10,22,22),(0x16a192b3c15ee865bc6,22,38),(0x1c9a7522e0ee8da2dd92,22,46),(0x29f70c7f43fa376c2a06,22,50),(0x1d24c1b593989951d438,22,57),(0x2ab3257e0e81d85e4414,23,58),(0x18556fd3d8da0081f8e4,24,29),(0x90c4a2e88c004e14954,24,34),(0x940e99e7f7a8a8b0094,24,40),(0x17872d6276a75511d3ba,24,50),(0x47945b0e0fe5613a2032,24,55),(0x1cacb8d835416c91dba,25,51),(0x43fdc925f44cc7a7510,26,32),(0x28093dd12ed528c5fc1c,26,57),(0x8faaefe62f9b7898266,27,55),(0x5c1ed7ef0857fdcfb1c,27,57),(0x3d5b7e982234c8d06d48,28,57),(0x4764eaad18068b9cb9c,29,29),(0x672282d400199c9e42ec,29,54),(0x11659206ae4b9dcee64e,29,56),(0x197d0f5c1f701f6d9c90,29,57),(0x31308657a20533726e0a,31,55),(0xcb232885b095667a528,32,32),(0x3049e9967a068b852fc2,32,43),(0x3fbcdd7b9523dc7b4888,32,50),(0x258cd6c594870d25ce26,32,51),(0x2715cf0f5c4c401c146,33,40),(0x3529cf2dbfef6e031dc,36,38),(0x8cd86b8c86216a4112a6,36,54),(0xb5845c59ca90dd67097,38,49),(0x47c760005db06c3c129,38,56),(0x6c9a0d0850651445557,40,45),(0x6e64f8c5f724ba09d5e,40,46),(0x3112155eb267c50c0da,40,53),(0x71f38a44e563ba4ae01,40,54),(0x38791e897fa22a53606,40,55),(0x5a518788ca6479ac625,40,56),(0x1efa392eb50a2f48f2a,41,54),(0xe968d5442aab734e9c,43,53),(0x2e231cc7c59891e52804,45,45),(0x141a7aea8b9cfabbd544,45,55),(0x13e8319e29af1a941e7,46,46),(0x47afce1c85238f6ca51,46,49),(0x4932262154bae5099ae0,51,51),(0x6a54a9ddf125afa88ca4,52,52),(0x601ae81ed963b1a40ac2,52,53),(0xb363efe4c0ee1024fa5d,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5906 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5906

namespace W113Vega13.C00.N5907
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5907.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x1188b5ed13d6c1331b64,0x100100211100,[.raw 2 0x37dfd5f 27 0x12b020a380f310f2e0a24021d041c021902170a15320c320a3217]⟩,⟨2,0x5b743b48fe7efe023cce,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x64592a6e4bcd0f6a210a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2e6eac45133300060e08,0x110101000120,[.raw 2 0x35ddfdf 12 0x137020131020c0204020308]⟩,⟨2,0x56052724c9db771f3e2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a020404012c02]⟩,⟨2,0x16deb2ec71219064230c,0x1201001010011,[.raw 2 0x1f7ddf5 31 0x133020a3a05390f380f3705340f3214310a2b0126021d0618040f460a281b]⟩,⟨2,0x15ddb4deb8e292052224,0x2101001010011,[.raw 2 0x377ddf5 8 0x13302013a020a04]⟩,⟨2,0xe176c635351313315ec,0x111201010011,[.raw 2 0x357ddf5 22 0x12a01290128012701261421461d141a01af11013a02]⟩,⟨2,0x11bb9289224c76acd26c,0x2111001010011,[.raw 2 0x357ddf5 8 0x133020a04013a02]⟩,⟨2,0x1674e79f5b19600aa230,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x11d9baafc4c1722d354,0x1010101120,[.raw 2 0x3f7775f 12 0x13002030401330224020a06]⟩,⟨2,0x15068a82425d41a7c4e4,0x1001120111100,[.raw 2 0x1f5f55f 24 0x12a01290128012701261421141a461801af110139020a04]⟩,⟨2,0x43cb80744c4d0afd59e2,0x110101010201,[.raw 2 0x35dddfd 10 0x136020130020c020306]⟩,⟨2,0xabe774b91469605d062,0x1101001010012,[.raw 2 0x177ddf7 14 0x13302013a01360131020a02030a]⟩,⟨2,0x789b75ebe31c47e5800,0x100101210100,[.raw 2 0x37ddddf 16 0x136012e012b060131020c020a020308]⟩,⟨2,0x4843b734ef1fd3be334,0x110101010120,[.raw 2 0x35ddddf 12 0x1370204040131020c020306]⟩,⟨2,0x2a77804df94b96925fea,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0xf986577d9d7706fc312,0x1011010200011,[.raw 2 0x1d77ff5 33 0x131020c020a06053a1439053205300f2b08211020021e0619041802170c114619]⟩,⟨2,0x168a3fa86f401a43e02,0x110101010102,[.raw 2 0x35ddddf 10 0x136020131020c020306]⟩,⟨2,0x1b2cd03320cbd1f74938,0x110101011102,[.raw 2 0x35ddd5f 10 0x1360203040131020c04]⟩,⟨2,0x9f6b0a38202034d3826,0x1001010101210,[.raw 2 0x1f77777 10 0x130020c020306013602]⟩,⟨2,0x5463230d59fb43ac30c,0x1001120110100,[.raw 2 0x1f5f5df 21 0xa3605310530052e021d0618020f140c0f11013802]⟩,⟨2,0x209eb81a177f0efbd8fe,0x1001010201011,[.raw 2 0x1f77f75 25 0x131020c0203060f3605300a2e0a220620021d020f0a0c1411]⟩,⟨2,0x17da65105c863b79768a,0x111021000011,[.raw 2 0x357dff5 8 0x12c02013a020404]⟩,⟨2,0x652824745ed4443aba4,0x110021000011,[.raw 2 0x35fdff5 24 0x139020a04012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5907.length) := [(0xc26ee9bd8d4fc6a9160,3,38),(0x441e7effe59ab285796,3,39),(0x1d6f3c78c9d3230d8192,3,40),(0x27056a6bd0d1f799fc0e,3,41),(0x635c2a26b7379d91bac6,13,51),(0x2a80e332a47c3ffa45d0,13,56),(0x9728c46a152270b58c4,14,14),(0x1a74a244d3dbb6b3087c,14,22),(0x5f1f9d2f8c2cfb493d7e,14,45),(0x11f188922dfd8bdbdbd2,14,54),(0xe9a1599595c0d1c04f16,15,58),(0x37d16da86c1119b59248,17,29),(0x31ba4c32d0abb6276f94,18,24),(0x7ecccbff35ffaac898c,18,32),(0x269b36e0d3c7257b01a8,19,48),(0x11a32fdada7d8c1ec4f6,20,50),(0x259c1ec24f008d0c5d3a,20,58),(0x28e2033ebec3e227f75c,21,29),(0x3bbdff8a2c70b742a39c,22,22),(0x98bacfd17a33d05e330,22,31),(0x4967a9a6151bdbcab478,22,52),(0x49e1969688c23db88b94,22,55),(0x854aac6ac86570baa65a,22,58),(0x216512c14b659813c6f0,23,29),(0x47efbdfd87e56659c98,23,40),(0x94360b0a25e2c101dde,24,40),(0x36010e044f6bd26b5c84,24,46),(0x2741719dab290989210,24,49),(0xfaf8a0f955a0e8cc368,24,58),(0x3655f45441a2095952a,25,40),(0x5b0ad980ef9967e9796e,25,50),(0x177e1fe06cceaa6f8576,26,51),(0x1f8805ee410c272d9de8,27,29),(0xe7c505f96af84423380,27,45),(0x26d406cd74fa35e6b13a,27,55),(0x1423c4fa3301daed5cf0,28,29),(0x20fe9249e886a462a714,28,46),(0x2ce0531581ae8d9d6fc4,29,32),(0x2746aa05d732ed1338e0,29,33),(0x25d103dfd1f2f74b538e,29,45),(0xec3f634900de2d7b2fc,29,47),(0x2d82ecf4bbdd3e1e794,29,54),(0x2161c94e0c2037408d0c,31,54),(0x2e7dc8517aaedbc8c9e8,32,32),(0x101ca510d2a560e06b4,32,39),(0x2fb6520269ff3db5e1e,32,40),(0x900c11636be10652c092,32,43),(0x3610f160ac9a30f599c4,32,50),(0x15da355624eec7acb09c,33,45),(0x62d6458303cd8456512e,33,50),(0x62aebca1d66893fbab7,38,45),(0xbf389c32d2bd4750674,38,57),(0x1ca870e7277d104f24b0,38,58),(0x5c54146a04d4aa9acb5,39,48),(0x89636fa34af71541ad,40,40),(0x41ffa0a3a0f36b551df8,40,53),(0x82186f9870a9c0dc497,40,56),(0x7a7b77148a9a6eebb9e,42,54),(0xb117c28f1f44fe859ed6,43,43),(0xd554896ff4e3e55c817c,45,45),(0x69b274fd1b170934fe03,48,49),(0xacf518146a9ce31e52f8,50,53),(0xbd1a403addc2bd7ffe94,51,51),(0x10db03f46afb6f440e71f,52,52),(0xaecd41804f622785c6dd,53,57),(0x579710859ebba3e23da3,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5907 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5907

namespace W113Vega13.C00.N5909
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5909
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5909.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2bb88,0x1001010101120,[.raw 2 0x1f7775f 16 0x1370130012d020c0801380224020a06]⟩,⟨2,27919,0x1001010100120,[.raw 2 0x1f777df 16 0x130020c0401380137012d0224020a0a]⟩,⟨2,0x1b504,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2155b,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,65531,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,33962,0x110101010021,[.raw 2 0x35dddfd 16 0x1380224020a0601370130012d020c08]⟩,⟨2,84580,0x101001010021,[.raw 2 0x377ddfd 16 0x1380201370130012d0224020c020a0c]⟩,⟨2,67552,0x110101011201,[.raw 2 0x35ddd7d 12 0x1370136012d060130020c04]⟩,⟨2,7116,0x110102001110,[.raw 2 0x35dff57 10 0x12d0201370136012e06]⟩,⟨2,0x1ed57,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,50188,0x110101000112,[.raw 2 0x35ddfd7 12 0x1360131012d020c08013702]⟩,⟨2,0x1ab32,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5909.length) := [(5282,0,0),(10448,0,1),(10573,0,2),(10473,0,3),(10449,0,4),(10650,0,5),(10524,0,6),(10469,0,7),(10452,0,8),(10454,0,9),(10537,0,10),(10475,0,11),(10491,0,12),(5257,1,1),(10399,1,2),(10573,1,3),(10591,1,4),(10486,1,5),(10500,1,6),(10447,1,7),(10572,1,8),(10528,1,9),(10449,1,10),(10507,1,11),(10465,1,12),(5316,2,2),(10564,2,3),(10368,2,4),(10975,2,5),(10491,2,6),(10224,2,7),(10414,2,8),(10336,2,9),(10464,2,10),(10316,2,11),(10445,2,12),(5230,3,3),(10506,3,4),(10415,3,5),(10485,3,6),(10524,3,7),(10506,3,8),(10514,3,9),(10517,3,10),(10530,3,11),(0xeef63,3,12),(8676,3,32),(5347,4,4),(10095,4,5),(10499,4,6),(10684,4,7),(10598,4,8),(10662,4,9),(10480,4,10),(10662,4,11),(10535,4,12),(5585,5,5),(10512,5,6),(10135,5,7),(10257,5,8),(10137,5,9),(10544,5,10),(10249,5,11),(10408,5,12),(5280,6,6),(10525,6,7),(10506,6,8),(10496,6,9),(10546,6,10),(10541,6,11),(61487,6,12),(0x8da27,6,36),(5371,7,7),(10655,7,8),(10717,7,9),(10552,7,10),(10676,7,11),(10581,7,12),(5273,8,8),(10623,8,9),(10506,8,10),(10590,8,11),(10544,8,12),(5341,9,9),(10524,9,10),(10628,9,11),(10562,9,12),(5269,10,10),(10529,10,11),(10536,10,12),(0x32def,10,14),(0xd9359,10,22),(0x1b10e,10,23),(0x1a58c6,10,24),(0xdc8c6,10,31),(0xfb07e,10,50),(0x60b2e,10,52),(0xa1089,10,54),(5321,11,11),(10562,11,12),(0x1ab6bb,12,12),(0x12916f,12,24),(10035,12,38),(0xc92d0,12,52),(0xbd8e1,12,54),(51518,13,23),(1745,13,40),(0x96cca,14,36),(2607,14,40),(0x3854d,14,46),(0x1a956,15,45),(63043,16,54),(87428,17,36),(0x295b4,17,45),(0x3db12,21,45),(8731,21,49),(0x72a3b,22,46),(64131,22,49),(0x5e70d,22,52),(295,23,40),(1082,23,46),(0x71328,24,35),(0x95922,24,36),(18913,24,40),(5451,24,45),(0x9e1de,24,46),(0x628b1,24,49),(0xcfaf1,24,50),(6075,25,40),(0x7c0a4,29,46),(0x318f0,29,52),(0xe39da,29,54),(0x3819e,30,45),(1391,31,40),(54207,31,45),(0x8ece7,32,36),(0x3b387,32,43),(0x46421,32,50),(0x2d123,32,55),(8347,33,40),(18955,36,38),(0x31181,36,45),(0x6d31e,36,46),(0x3176c,36,52),(0xcb5f1,36,54),(0x7edbc,36,56),(34384,40,53),(2022,40,54),(47983,40,55),(0x67dff,43,52),(0xa09ce,45,46),(0x33227,45,50),(0x4e1ef,45,54),(0x2b792,46,50),(68197,48,50),(0x4f7ec,48,52),(0x681ce,49,54),(0x84fc1,50,52),(46126,50,55),(41163,51,51),(0x98bab,52,52),(0x195d1,52,53),(0xe019f,52,54),(91811,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(64694,![3,-2,1,-2,-4,-1,1,3,3,2,3,-2,0]),(73693,![1,-1,2,0,-2,4,0,-2,-1,-2,0,-1,0]),(2175,![8,-7,20,-2,-19,40,1,-19,-12,-18,1,-14,-4])]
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
theorem conclusion : AffineWireTree.Solves t5909 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5909

namespace W113Vega13.C00.N5910
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5910
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5910.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,9083,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x1b152,0x1010210101100,[.raw 2 0x1df775f 27 0x1380214330f32192f0f2d052b14240421161d08190e1802134617]⟩,⟨2,59315,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,98596,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201380133012c06]⟩,⟨2,98230,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380133012b06012c02]⟩,⟨2,16175,0x1010101120,[.raw 2 0x3f7775f 14 0x1370130012d0601330224020a06]⟩,⟨2,95040,0x2101001010011,[.raw 2 0x377ddf5 6 0x13302013802]⟩,⟨2,0x1e120,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380133012c06012b02]⟩,⟨2,36141,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702012d02]⟩,⟨2,0x261d4,0x110101011201,[.raw 2 0x35ddd7d 14 0x1370136012d0601380133013006]⟩,⟨2,27957,0x1001010110201,[.raw 2 0x1f775fd 14 0x13801370136013301300a012d02]⟩,⟨2,19433,0x110101000112,[.raw 2 0x35ddfd7 14 0x138013601330131012d0a013702]⟩,⟨2,36707,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013702]⟩,⟨2,7468,0x110101200110,[.raw 2 0x35ddfd7 27 0x193805360f350a330f320a30192e052d06200a1d04101e17013702]⟩,⟨2,0x19ca8,0x110101001120,[.raw 2 0x35ddf5f 12 0x12d02013801330131020408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5910.length) := [(7190,0,0),(14263,0,1),(13852,0,2),(14400,0,3),(14853,0,4),(14153,0,5),(14341,0,6),(14664,0,7),(13595,0,8),(13616,0,9),(14907,0,10),(14646,0,11),(13623,0,12),(7163,1,1),(14267,1,2),(14177,1,3),(14206,1,4),(14288,1,5),(14052,1,6),(14325,1,7),(14216,1,8),(14425,1,9),(14292,1,10),(14091,1,11),(14160,1,12),(7079,2,2),(14348,2,3),(14692,2,4),(13922,2,5),(14010,2,6),(14745,2,7),(13960,2,8),(14231,2,9),(14626,2,10),(14479,2,11),(14250,2,12),(7130,3,3),(14204,3,4),(14270,3,5),(14266,3,6),(14121,3,7),(14346,3,8),(14307,3,9),(14106,3,10),(14271,3,11),(14528,3,12),(0x283ad8,3,43),(0x73af9,3,44),(6945,4,4),(14232,4,5),(14304,4,6),(13678,4,7),(14436,4,8),(14038,4,9),(13970,4,10),(14399,4,11),(14821,4,12),(7389,5,5),(14229,5,6),(14439,5,7),(14094,5,8),(14317,5,9),(14779,5,10),(13890,5,11),(13188,5,12),(7341,6,6),(14198,6,7),(14323,6,8),(14210,6,9),(13928,6,10),(14363,6,11),(14367,6,12),(0xbcbda,6,29),(6813,7,7),(14647,7,8),(14430,7,9),(13766,7,10),(13981,7,11),(14735,7,12),(7215,8,8),(14557,8,9),(14149,8,10),(14270,8,11),(14380,8,12),(7348,9,9),(14220,9,10),(13941,9,11),(14123,9,12),(0x933cb,9,49),(7175,10,10),(13809,10,11),(13789,10,12),(0x10c9e6,10,24),(0x24ea4,10,45),(0x115256,10,47),(0x18c571,10,52),(0xb47d0,10,54),(0x1155f7,10,55),(0x19db27,10,56),(7299,11,11),(14978,11,12),(7820,12,12),(0x28428,13,47),(0x1b577,14,45),(80863,14,52),(0x53170,15,45),(23829,15,55),(32882,20,45),(0x46096,22,45),(0x1d107,22,52),(64674,23,32),(0x506b9,24,35),(1049,24,39),(15365,24,40),(0x36754,24,49),(0x74ce2,24,50),(0x93f1d,24,51),(0x76a0d,24,56),(0x4770b,25,51),(0x2a6bb,27,45),(0x1a323,29,32),(0xb3673,29,45),(0x4553d,29,47),(46619,29,49),(0x4a847,29,53),(0x4dc72,29,54),(0x7eeaf,29,55),(85173,32,32),(0x1231b1,32,36),(0x366d0,32,45),(54913,32,49),(55423,32,50),(0x39633,32,51),(24845,33,40),(11872,33,51),(0x507f1,35,54),(72630,36,48),(0x62039,36,50),(997,37,55),(12237,38,49),(20207,40,53),(22149,40,54),(42517,40,55),(0x947f6,43,50),(0x25689,44,55),(0x747c1,45,45),(0x2f953,45,48),(0x71d81,46,50),(0x3ae38,48,49),(0x46711,48,50),(0x9d1b8,48,56),(0x76872,49,54),(0x5e13e,50,51),(0x110ef7,50,53),(35106,51,53),(0x3b5ec,51,54),(0x4bdd4,52,52),(0x4c82d,52,56),(93117,55,56),(0x3d5b5,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(21433,![3,0,3,-1,-3,2,0,-4,2,0,-2,-1,2]),(99,![34,1,27,-10,-33,15,-1,-40,17,4,-23,-13,18]),(80989,![4,-2,0,-1,-3,-4,1,4,2,2,4,-1,0]),(41193,![0,1,3,0,1,-1,-4,0,-1,0,1,0,1]),(33,![2,-12,-31,-4,-7,8,40,-2,9,-2,-14,5,-6]),(1447,![40,-9,1,2,15,-2,4,-8,-24,-36,13,20,-2]),(1061,![7,3,-4,-4,-9,25,-5,-3,-6,4,18,-18,-40])]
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
theorem conclusion : AffineWireTree.Solves t5910 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5910

namespace W113Vega13.C00.N5913
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5913
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5913.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x311db,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,32458,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,23696,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,39923,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,91065,0x1001010100120,[.raw 2 0x1f777df 14 0x130020c0401370224020a020308]⟩,⟨2,0x1ef40,0x1001010101120,[.raw 2 0x1f7775f 29 0x5380f3605340530052d0220021a02180215020e191501370224020a06]⟩,⟨2,75785,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c02012b020c04]⟩,⟨2,20689,0x100101211100,[.raw 2 0x37ddd5f 29 0x53705340532052f052d0a240a2004190418021119150131020c020a06]⟩,⟨2,22171,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110131020c04]⟩,⟨2,0x20d45,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,72144,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,20756,0x110101010021,[.raw 2 0x35dddfd 29 0x1370224020a0605380f3605340530052d0220021a02180215020e1915]⟩,⟨2,20120,0x110101011021,[.raw 2 0x35ddd7d 14 0x1370224020a0203080130020c04]⟩,⟨2,18148,0x110101011120,[.raw 2 0x35ddd5f 25 0xa360a350f2d0a2404210420021d0618040d19130131020c04]⟩,⟨2,0x18905,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5913.length) := [(749,0,0),(1249,0,1),(1795,0,2),(1866,0,3),(1276,0,4),(1918,0,5),(1471,0,6),(1203,0,7),(1364,0,8),(1375,0,9),(1593,0,10),(1485,0,11),(1522,0,12),(456,1,1),(1373,1,2),(1898,1,3),(1504,1,4),(1564,1,5),(1652,1,6),(1381,1,7),(1942,1,8),(1815,1,9),(1578,1,10),(1564,1,11),(1334,1,12),(889,2,2),(1657,2,3),(1680,2,4),(2309,2,5),(1192,2,6),(1416,2,7),(953,2,8),(863,2,9),(1428,2,10),(1276,2,11),(1626,2,12),(131,3,3),(1249,3,4),(1190,3,5),(1629,3,6),(1791,3,7),(1490,3,8),(1570,3,9),(0x2eae7d,3,10),(1413,3,11),(0xe1e91,3,12),(0xdbea7,3,24),(38240,3,38),(0x19d680,3,50),(254,4,4),(907,4,5),(1919,4,6),(1540,4,7),(2239,4,8),(2273,4,9),(1475,4,10),(1479,4,11),(1669,4,12),(1036,5,5),(1411,5,6),(1165,5,7),(1139,5,8),(1155,5,9),(1325,5,10),(1263,5,11),(1701,5,12),(684,6,6),(1668,6,7),(1309,6,8),(1326,6,9),(1586,6,10),(1568,6,11),(1536,6,12),(630,7,7),(1790,7,8),(1818,7,9),(1598,7,10),(1698,7,11),(1264,7,12),(610,8,8),(1295,8,9),(1559,8,10),(1621,8,11),(1359,8,12),(665,9,9),(1558,9,10),(1642,9,11),(1358,9,12),(715,10,10),(1530,10,11),(1611,10,12),(0x213035,10,24),(0xe23d2,10,31),(0x98f2b,10,52),(765,11,11),(1604,11,12),(553,12,12),(0x97883,12,22),(0x37130,12,23),(0x16c38c,12,24),(0xea092,12,53),(2877,13,40),(0x65e40,14,36),(64775,18,24),(0x37244,21,36),(0x2e0f3,21,48),(6261,21,54),(26870,22,22),(0x1ce7a,22,45),(86755,22,50),(11799,22,52),(0x18afe,23,24),(0x1a53c,23,29),(4639,23,40),(0x35395,23,54),(0x25451,24,35),(0x16a324,24,36),(4652,24,40),(0x32382,24,46),(0xa1f05,24,49),(0xb72c3,24,50),(0x7bb19,24,54),(0x37d9a,27,36),(96328,28,36),(1249,29,40),(0x47b89,29,53),(46492,32,32),(0x1428b0,32,36),(81833,32,45),(0x4d4bc,32,50),(0x68d89,32,54),(0xd4fc3,32,56),(0xd7cc3,33,36),(0x44ad4,35,54),(26809,35,56),(66438,36,48),(0xbcefb,36,50),(0x14b09a,36,53),(0x1f457,36,55),(0xf2523,36,56),(20376,38,53),(400,40,40),(54891,40,53),(2054,40,55),(0x5d124,45,50),(0x40f48,45,52),(0x1a976,46,49),(0x82de5,46,56),(0x3d606,48,50),(0x4794c,49,49),(70696,49,56),(735,50,50),(0x3f036,50,52),(0x4fa9f,50,53),(0x5193e,52,52),(0x7614f,52,56),(0x132d9a,53,54),(0x27184,54,56),(12756,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1082,![1,7,-18,12,40,9,-15,6,-24,-24,3,3,-4]),(2244,![20,-8,33,-2,-18,40,-7,-16,-22,-22,-3,-10,7]),(51650,![2,1,1,0,3,-2,0,-4,1,1,-4,1,2]),(202,![16,5,14,1,27,-20,1,-40,5,5,-35,8,18]),(129,![17,16,-3,-40,1,-7,-2,19,-5,-5,-10,-6,4]),(1527,![1,-20,7,-23,16,5,10,-14,3,3,7,11,-40])]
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
theorem conclusion : AffineWireTree.Solves t5913 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5913

namespace W113Vega13.C00.N5914
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5914
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5914.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3f4b851e7792143bf3483c,0x1001010100120,[.raw 2 0x1f777df 14 0x130020c0401370224020a020308]⟩,⟨2,0x167611cb8720274a60158,0x100100211100,[.raw 2 0x37dfd5f 29 0x12b020a380a360531052e0a24021d021902170a1504120a0c320a2819]⟩,⟨2,0x4be3750d38db6d7cccd1c,0x110100211100,[.raw 2 0x35dfd5f 25 0x12b020a04053805360a33053205310a2e0a24041706151e13]⟩,⟨2,0x415c2d66b20beaca9202e4,0x200100111100,[.raw 2 0x3fdf55f 21 0x12b021938053614330128021d08140c0e0a0c3711]⟩,⟨2,0x11dc914af8cf81bd038230,0x110101010021,[.raw 2 0x35dddfd 27 0x1370224020a060f36053505340530052d04180216021502111913]⟩,⟨2,0x1d523ac1143b0acfbd425c,0x1001010101120,[.raw 2 0x1f7775f 27 0xf36053505340530052d0418021602150211191301370224020a06]⟩,⟨2,0xd878d19e5e932d48d6258,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0xec20373d8cce47c41a930,0x100101211100,[.raw 2 0x37ddd5f 29 0x53705340532052f052d0a240a2004190418021119150131020c020a06]⟩,⟨2,0xb57a5b79a10450d842f44,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0xefa4afab8b5fdecc4a03e,0x1211011000011,[.raw 2 0x1d75ff5 21 0x1938053614330128021d08140c0e0a0c3711012b02]⟩,⟨2,0xdb76f6b573bb2c81014c4,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x17d49adbfec90312c7822a,0x110021000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5914.length) := [(0x31bd27b77ef5c53d908f4,3,40),(0x14fe77b28cc2d21484cb4b0,3,52),(0x4c7c6a6b1e7ece42e9132,6,40),(0x336973a7ba666ae05900a0,10,22),(0x23eeee291455693706fdb8,10,23),(0x38ccbc20158f5bc0cfbd70,10,24),(0x201c40078fbfbc15aca608,10,30),(0x1bc0d96d1ab6dfdc7be278,10,32),(0x3d6d7c62edb5b251daf30,10,38),(0x36e4d03a0c20bc96d9fbc,10,39),(0xd6a5e552098e9891c28dc,10,54),(0x7fbd1609043a9a4f4743f0,12,14),(0x33fe58b125f1649271db68,12,17),(0xc01f548a49d79ffa62e678,12,22),(0x3fd5771171efde80edfb6c,12,23),(0x1661cb9360eb8fb398d3a0,12,24),(0x6b522c745813309b492c4,12,26),(0x12105bb61243af255e5f23c,12,33),(0xa70d98d5a3108095750e8,12,38),(0x11bb1d88f32b6bd119c516,12,51),(0xcefc42ce532f97a20caa46,12,52),(0x5f752fd8d40586106e8,14,14),(0x73258e3c766b5ccc008d4,14,21),(0xec62757adc7eee44338fd8,14,36),(0x2611bd4382bffbf8e0605e,14,50),(0x70d9bd8f85b6ac12362044,14,56),(0x3eb740faabc6fb2c763394,21,24),(0x18ae056d5f5bdad1165f62,21,45),(0x2266dd0aca18e691af4bc0,21,48),(0xe08c981b9631da01af964,22,22),(0x1e5492f165428a823ca630,22,24),(0x1399143dde525148979f78,22,36),(0x42c96f4d6ecbed926a9888,22,50),(0x14869f99472306a31785a8,22,52),(0x356ce79f6632198b543d08,22,56),(0xc1033d2aab8b1a374f3bc,23,29),(0x1687d6f2e58b29376ec268,23,45),(0x2154dba4cd64bdfcf8b82,23,54),(0x1da53d58ec3ecb2c8ce2f6,23,56),(0x28553a6b9eb773ae79b364,24,29),(0x266188cc89e21eef92fed0,24,32),(0x1afa687a1d832b9cd3cabb4,24,35),(0x3279dc1123bef77288254f4,24,36),(0x6fbdb22fe6f6273213160,24,40),(0xcd016465ebc8774dee62,24,41),(0xe0f71b538a711bfc008baa,24,50),(0x139c0ff8665e8212d85591c,24,54),(0x5c342ad0c01f56973b688,24,56),(0x5903a2fa0acff5f855150,29,29),(0x401405734594e89dc220e0,29,36),(0x7fda109dbdaca7822ceb0,29,46),(0x5224902574b64c8f01a94,31,45),(0x879c32b07ee34d030eb78,32,32),(0x8711c7b093019e978f9568,32,36),(0xce4d8d88b6d2332b4b676,32,45),(0x59e6da04ad8e9cc434c22e,32,50),(0x98f3eec40028a97a3ed0a,32,52),(0x1634940b9f3af618e8d96a,32,54),(0x3260d4ea4b7b8388e879f0,33,36),(0x714b6b60466febba8eb342,33,56),(0xc23780f3817f720493200c,36,50),(0x15dba105837814d4f74e538,36,53),(0x14f03bdcde5d197fe1e,40,45),(0xc295577a5e4cb0e397fe,40,51),(0x50ccba529d89bafb259f6,40,53),(0x794b711c777c08d64ee9c,40,55),(0x4ea1ef6606a4093ca391d0,43,53),(0x7f722c3603f60973886fe2,45,45),(0x87ce12d09107f2e567d743,45,50),(0x614de8337404415717d0ff,45,56),(0x1455538a0fda74f0e72c0a,48,50),(0x28e3785802506141a44463,50,50),(0x54db3e67893f4e66fc4e16,50,53),(0x88abd2414a19288dfc1523,50,56),(0x7b2eb6588a93c28dd8e10,51,51),(0xd74890f4a395cf21197790,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1356fa40c483d9d22ba04,![1,-1,13,-5,-23,40,-1,-10,-21,-15,-9,-7,0]),(0x122f2f37800eac44b85480,![1,-1,2,-1,4,1,0,-3,4,-3,-1,-1,0]),(0x3a369bd2abf2c365962c,![5,-18,-5,17,0,17,-3,17,12,-6,40,-22,0])]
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
theorem conclusion : AffineWireTree.Solves t5914 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5914

namespace W113Vega13.C00.N5916
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5916
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5916.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x31d16,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370133012c06]⟩,⟨2,19526,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370133012b06012c02]⟩,⟨2,0x1938c,0x1010210101100,[.raw 2 0x1df775f 27 0x1370214330f32192f0f2d052b14240421161d08190e1802134617]⟩,⟨2,0x33977,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13802012b02]⟩,⟨2,0x1b0c1,0x110101011120,[.raw 2 0x35ddd5f 27 0xa360a350f2d0a2404210420021d0618040d191301370133013106]⟩,⟨2,10572,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370133012c06012b02]⟩,⟨2,0x1c720,0x2101001010011,[.raw 2 0x377ddf5 6 0x13302013702]⟩,⟨2,51549,0x1001010110021,[.raw 2 0x1f775fd 12 0x13701330131020408012d02]⟩,⟨2,0x24740,0x110101001120,[.raw 2 0x35ddf5f 12 0x12d02013701330131020408]⟩,⟨2,23065,0x110101010121,[.raw 2 0x35ddddd 23 0x3c2350b2a042902de24019621461d6e1805d50f013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5916.length) := [(6276,0,0),(11202,0,1),(11591,0,2),(10880,0,3),(11959,0,4),(13041,0,5),(11792,0,6),(11747,0,7),(10439,0,8),(11585,0,9),(11777,0,10),(11121,0,11),(11954,0,12),(6023,1,1),(11879,1,2),(12256,1,3),(11485,1,4),(10371,1,5),(11548,1,6),(11951,1,7),(12541,1,8),(11771,1,9),(11565,1,10),(12243,1,11),(11990,1,12),(6648,2,2),(11774,2,3),(11388,2,4),(10821,2,5),(10591,2,6),(12034,2,7),(12259,2,8),(10895,2,9),(11611,2,10),(12231,2,11),(11924,2,12),(5595,3,3),(12253,3,4),(12466,3,5),(11646,3,6),(10662,3,7),(11258,3,8),(11599,3,9),(10190,3,10),(11896,3,11),(0x9ddbc,3,12),(1079,3,14),(0xc97d8,3,29),(0x16a38d,3,45),(0x86980,3,54),(0x306fdd,3,55),(5625,4,4),(11333,4,5),(12124,4,6),(11891,4,7),(11931,4,8),(12056,4,9),(12288,4,10),(11652,4,11),(11729,4,12),(6117,5,5),(12263,5,6),(12705,5,7),(11328,5,8),(11776,5,9),(14108,5,10),(10995,5,11),(10909,5,12),(6203,6,6),(11519,6,7),(11079,6,8),(12075,6,9),(11601,6,10),(11473,6,11),(11802,6,12),(0xfbce8,6,29),(5550,7,7),(11021,7,8),(11707,7,9),(10796,7,10),(11361,7,11),(11842,7,12),(6318,8,8),(11484,8,9),(10664,8,10),(12043,8,11),(11171,8,12),(5897,9,9),(11593,9,10),(11649,9,11),(11819,9,12),(5623,10,10),(10752,10,11),(10549,10,12),(0x283aa,10,23),(0x133440,10,24),(0x100e1d,10,33),(0x4c8fa5,10,36),(0x35377c,10,52),(6127,11,11),(12202,11,12),(6860,12,12),(0xefc83,12,24),(0x26cad,12,52),(0xd2b4f,12,53),(33346,13,24),(8795,14,24),(0x21898,14,52),(16173,15,24),(810,19,50),(0x46b5f,22,47),(3507,22,49),(38342,23,29),(0x45809,23,51),(0x238a0,23,54),(34445,24,32),(14581,24,40),(0x62681,24,50),(37490,24,52),(0x608ea,24,54),(0x3646d,24,55),(74370,25,50),(0x4319f,29,32),(0x2967a,29,33),(0x68af2,29,47),(89777,29,52),(0x28349,29,53),(0x69772,29,56),(0x42dd5,32,36),(88355,32,54),(14956,33,38),(0x44897,33,50),(30957,36,38),(0x1a30a,36,43),(0x1eaccd,36,50),(35904,38,49),(7642,38,52),(5208,40,45),(7311,40,48),(20134,40,53),(0xb39a0,43,43),(0x4ba5b,43,52),(0x1e8a5,45,47),(0x581ad,45,55),(29925,46,50),(0x7e12e,47,51),(11594,47,56),(0x1e72a,48,50),(0x82160,48,54),(0xdd34b,48,55),(0x515bb,49,51),(27232,49,54),(0xbde2e,49,56),(64936,50,50),(0x3041a,50,52),(0xfc7ff,50,53),(0x11a0fe,50,54),(0x4bfd7,50,55),(0x92ce1,50,56),(0x1c6ab,51,52),(0x675ed,52,52),(0x1a36c2,53,54),(0x2a74c,53,55),(0xc20d2,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(738,![17,-12,0,29,-19,-21,15,5,18,40,15,-7,-6]),(939,![21,-24,-15,1,5,40,9,3,-25,-3,29,-17,-24]),(1610,![4,15,14,-5,-40,-6,12,-14,11,23,-3,-9,7]),(1270,![13,-14,-7,31,-14,-32,5,28,16,-1,40,6,3]),(592,![24,-14,-5,-40,-5,26,-3,14,0,6,34,-35,-19]),(1086,![19,-6,-31,0,6,4,28,5,-30,17,-8,-4,40]),(421,![24,-6,40,-8,-7,-3,-21,12,-17,-20,-4,6,29])]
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
theorem conclusion : AffineWireTree.Solves t5916 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5916

namespace W113Vega13.C00.N5917
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5917
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5917.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x799162d1ddd8ea678,0x1010210101100,[.raw 2 0x1df775f 31 0x1370205382333193205302d2f142d28240a21261d0c191818041302117d1b]⟩,⟨2,0xa89fc12f81a25ca0a,0x110001020111,[.raw 2 0x35fdfd5 19 0x13502053805370536021d04180217020d0f0f]⟩,⟨2,0x233a7be7046ea2f26e,0x110101011120,[.raw 2 0x35ddd5f 31 0x538053705360a35142d04210220021d02190618040d191701370133013106]⟩,⟨2,0x8ebeae66ee812851e,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x393de16756276cabe6,0x110021000111,[.raw 2 0x35fdfd5 23 0x1370135012f06053805370536021d04180217020d0f0f]⟩,⟨2,0x4f85cc9e05fc843e46,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201370133012c06]⟩,⟨2,0xed5ebe1117b34925a,0x110101001120,[.raw 2 0x35ddf5f 25 0x12d0205380f3705350a330a31021d021a02190218020d0f15]⟩,⟨2,0x1a1d7ea5a1ca03e194,0x1001010200110,[.raw 2 0x1f77fd7 16 0x13701330130060138020a0206020008]⟩,⟨2,0x1570031d8e850f0514,0x110101010121,[.raw 2 0x35ddddd 23 0x3c2350b2a042902de24019621461d6e1805d50f013602]⟩,⟨2,0x13fdad4c1d90551cb2,0x1011010200110,[.raw 2 0x1d77fd7 16 0x13701330130020a0801380206020006]⟩,⟨2,0xec3740f16a8cf09a4,0x1001010200111,[.raw 2 0x1f77fd5 29 0xf37053505340f3305320a310530021d0418041514150138020a020606]⟩,⟨2,0x22834001c766a88e40,0x1001120111000,[.raw 2 0x1f5f57f 23 0x53805370536021d04180217020d0f0f01370135012f06]⟩,⟨2,0xa05f697c989a93e2c,0x101201010011,[.raw 2 0x377ddf5 31 0x5382333193205302d2f142d28240a21261d0c191818041302117d1b013702]⟩,⟨2,0x232bd86ed98badafd4,0x2101001010011,[.raw 2 0x377ddf5 6 0x13302013702]⟩,⟨2,0x175e2d7dd02cd1c870,0x1001010110021,[.raw 2 0x1f775fd 25 0x5380f3705350a330a31021d021a02190218020d0f15012d02]⟩,⟨2,0xbae8b74112fd5ce84,0x1211011000111,[.raw 2 0x1d75fd5 22 0x12a01290128012701261421141a460e01af11013802]⟩,⟨2,0x6fac1cde0cffbebe,0x1010101120,[.raw 2 0x3f7775f 12 0x13002030401330224020a06]⟩,⟨2,0xa3f997f80f50c15b0,0x1110101010021,[.raw 2 0x15dddfd 12 0x1330224020a060130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5917.length) := [(0x33da182ea36f13e8c4,3,33),(0xb90f4462a6b2be992,3,40),(0x13aa842db3f30146402,3,52),(0x4e7241e1d62d28cfc,6,40),(0x2ccaac4ce743ca0060,10,31),(0x569abbfef0c93dbb0,10,40),(0x318e516ba93b7f678,12,21),(0x16b8a1ce755dfc719d0,12,24),(0x13629f50a1f0183880,14,14),(0x37ea5434cefc044540,14,29),(0x1bea6ec0c9cdf032e2,14,45),(0xe0b3c92af49192408c,14,52),(0x3a31c07b3c4e36b41a,14,55),(0x60f915fd161026c35a,14,56),(0x1bfdaa85c8ce06cb66,16,50),(0x4564a1908aee989ffe,16,53),(0x3e0592f40f646db314,17,36),(0x16699293d358044c9c,17,48),(0x1f02c97a07b236d98a,17,51),(0xa7d7afbc58f0bce00,17,53),(0x72681693175b71577c,18,53),(0x9b467103eba591408c,21,48),(0x3c0fdc3178460e355e,21,55),(0x7456df8500e498c78,22,22),(0x35c52976d9908c71d4,22,24),(0xd95de7a9a6b003f0,22,33),(0x13edc54be8a5d060ce,22,52),(0xf87ff7cf3e9aa443e,22,54),(0x279c358c06d839ddc0,22,55),(0x36af6a770e406dd86c,23,29),(0x9d575714e744f55ea,23,40),(0x6fada57346f39f19b8,23,56),(0x177bfd5551ac41a878,24,24),(0x48470c857c1b9c8bc4,24,29),(0xe44be81e6a4d85bd00,24,36),(0xe3ab44d7d965c87ea,24,48),(0x64fdd98ea099299898,24,54),(0xcabbbd280bf26e0b08,24,55),(0x1791bd3b2f626246100,24,56),(0x8ef26b0203c083feac,25,51),(0x1cd46ce9b171381fd4,26,51),(0x5acc8d385a7d05a18,27,45),(0x119dd9a904c2af38b0,29,29),(0x4ec43ada9012f445b4,29,33),(0x38859e846b29659ae,29,38),(0x4cf5c7b5c34f5d1d6c,29,45),(0x1150f9826575533406,31,45),(0x11adf4ad9c44beae0,32,32),(0x50ab39aa7faf3b7dec,32,36),(0x249178b4135245a72,32,50),(0x5a91459a72cb44cf5a,32,56),(0x3e0592f40f646db314,33,51),(0x56bdf00b74d0415906,33,52),(0xd2c9c4d8a1e4970fb6,33,55),(0x1d3c6c19afe9ecf7de,33,56),(0xbdc0c260d8b07a42e,39,45),(0x8e808372aa8080004,39,53),(0x116c2e7fa2d2efcc16,40,53),(0x63be662c2bf9071,40,55),(0x236bed441c10bc5dd,42,53),(0x8a409d1da820b6c4e,43,50),(0x2eff8282a1f8ab6d28,45,47),(0x152f1137755b78bdf8,45,50),(0x2f6c27d5616c82ae4a,45,52),(0x8bcc6133488b7bdd86,46,50),(0x1af2f0a85a83fb309a,48,50),(0x157f093f82e17e6053,48,51),(0x93aebd3328cdf96072,50,53),(0x4cde293193a1c44f1d,50,54),(0x5bfb823de198c9380d,50,55),(0x1c3e542f393bc54b4fc,50,56),(0x1fb540f66a2a97a67e7,53,56),(0x6e298f3ceec97387b6,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5917 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5917

namespace W113Vega13.C00.N5920
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5920
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5920.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5c7c93f1841a82e2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x5b086e3411ed422e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1fa7b87805aa592e,0x1001010200110,[.raw 2 0x1f77fd7 27 0x130020c0405360531052d012814241e2306210220021d021c1e15]⟩,⟨2,0x3f75b880e7fce24,0x110100211100,[.raw 2 0x35dfd5f 12 0x12b020a040136012e012c06]⟩,⟨2,0x20d3bf751533577e,0x1001010100021,[.raw 2 0x1f777fd 10 0x131020c04012d020404]⟩,⟨2,0xbd308337d751aa4,0x1001010110021,[.raw 2 0x1f775fd 10 0x131020c020406012d02]⟩,⟨2,0x3132dbc43b4578b8,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x87a4cb4ace57424,0x1011010200011,[.raw 2 0x1d77ff5 31 0x131020c020a060a360534142f0a2e0a2b0a24042110200219041804112d17]⟩,⟨2,0x36a0d9dccb1e8e8,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13702012c022404]⟩,⟨2,0x23c55902325f6178,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x19c8f86a603210a4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1705cf2d226a3a3a,0x1010101120,[.raw 2 0x3f7775f 12 0x13002030401330224020a06]⟩,⟨2,0x34623214193ae708,0x110201010111,[.raw 2 0x35fddd5 21 0x53605300a2402210220021d020e020d0a11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5920.length) := [(0x7862e9b188e0084,3,40),(0x3c2201329f4e9be4,4,51),(0x3804a314baf41e70,10,14),(0xe5c030bb26b42db0,10,21),(0x11e87a9c24bfe9058,10,24),(0x13480391c2e0fcf9c,10,31),(0x5cc76cbfb1fab84,10,38),(0xbbd0893a97bafbc,12,24),(0x1b615d2dc2be2526e,12,48),(0x2542ea4b5062cdfa,12,55),(0x18835fb1cf166e34,13,13),(0x55a1d3c37fa1cb02,13,51),(0x2a9c6b9a587c79bc,13,52),(0x27aefaa2aabb1598,13,55),(0x336fa06906c0f580,14,14),(0x12aaf26d52a3f1dc,14,22),(0xeab19fdec128d714,14,45),(0x26d3401283d78f8c,14,49),(0x3a8888ffe3fe937a,14,50),(0x551ea74976de96fa,14,52),(0x65a2e1cc43d4a428,14,53),(0x5b877ca233e3dac,16,48),(0x44477848d5d8aeb0,16,54),(0x3fa76ff58766516,19,54),(0x10eafd14efc621f2,20,45),(0x60632a68ba941e50,21,49),(0x6ffcee6ab658530,22,45),(0x5c51627e7b5dd8d8,22,52),(0x12ee46c1b4ff9854,23,49),(0x175c28d46304ba004,24,35),(0x23ce1c8d47a2b52b8,24,36),(0x7c1c8f10c9b20a50,24,45),(0xa7b919017798eb42,24,51),(0x90df6052cfd1a8b0,24,53),(0x4de8370019ecbdba,24,54),(0x3e38492fa8fa4b68,25,51),(0x21061d57c6fbcdb0,27,45),(0x7f9574d98e8d6cd2,27,53),(0x2c9b5638bd3c038c,29,33),(0x42ea51c32af5430,29,36),(0x361a8d12a6d46066,29,53),(0x45a8bc8f8c29f1b4,29,54),(0x12b7551986130e7a,31,45),(0x178a2d09a16f4d2e,31,50),(0x3b9bc9cfd93e23e,31,52),(0x4303742d545631e8,32,32),(0x39f4203cc369b0a6,32,43),(0x3323f02ed5119bda,32,50),(0x7855776a27bf52a8,32,53),(0xa089a100efa68f18,33,52),(0x14e5a1fd49a63e01a,33,53),(0x1efde14655da2106,33,54),(0xcc7f2ad7ea73880c,34,48),(0x1eb96b716615d5270,34,55),(0xef6a1b643a324dda,35,55),(0x800d9b45ede921e8,36,43),(0x42a8a6f948ecac42,36,48),(0x2abee6c17cb0a4ba,36,51),(0x61ef6e99ba3cef9c,36,54),(0xaa773db1cce1b8dc,36,55),(0x134f976700828ad7,38,53),(0x5af04a9ab91cd0,40,40),(0x3b18f084a355fc,40,47),(0x6b29627087aa205,40,55),(0x31f63c4aa77efd3,41,54),(0x1f3434353eaed1e,42,54),(0x3c61b0bb5ea21382,43,54),(0x747ce23cf4936656,45,45),(0x6d026c899bfe6a90,45,48),(0x155cab1f8bc02da4,46,48),(0x4ff378c96744aaf1,47,53),(0x9e7ccf0bcedd1647,48,48),(0xc879637e16a22d32,48,50),(0xdefb8db41bfc4878,48,53),(0x204a8de9317bcac4,50,50),(0x32d36c8cadc95755,51,55),(0x11496a3b83c1c5fe,52,52),(0x308a76c0675f24ae1,53,55),(0x329bf0e3e9ec1639,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t5920 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5920

namespace W113Vega13.C00.N5921
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5921
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5921.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x24e36493df3e,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b024b37193519341933192e192c032802271416280e320d029317]⟩,⟨2,0xcbbf3e64036,0x110201010011,[.raw 2 0x35fddf5 19 0x1370204040a350532052d06180215020e140d]⟩,⟨2,0x489f9c4b42c,0x110101010021,[.raw 2 0x35dddfd 12 0x1370204040130020c020306]⟩,⟨2,0x804d1a180fa,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x7a6972b5490,0x1001010100120,[.raw 2 0x1f777df 12 0x130020c0401370204020306]⟩,⟨2,0x75fa8c86a0e,0x110201000111,[.raw 2 0x35fdfd5 21 0xf3705360530022102200218040e0f0f0135020404]⟩,⟨2,0x12af4d95ec46,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x6f9d4ea9fbe,0x1211011000011,[.raw 2 0x1d75ff5 28 0x4b37193519341933192e192c032802271416280e320d029317012b02]⟩,⟨2,0x10f4db305b2,0x110101011120,[.raw 2 0x35ddd5f 10 0x12d0204040131020c04]⟩,⟨2,0x2a37f70e07a,0x1001010110021,[.raw 2 0x1f775fd 10 0x131020c020406012d02]⟩,⟨2,0x3fa3497c05c,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5921.length) := [(0x5a9fc5630564,3,13),(0x1281f5e49eac,3,31),(0x532e7efe8e0e,3,45),(0x3d095917210,3,46),(0xb089c20f06c,6,29),(0x3f4d6dba4ce0,10,14),(0x16b1e0d784dc,10,23),(0x1ec5f7975730,10,31),(0xb7f5dea28dc,10,33),(0x22bbe1fda15a,12,24),(0xa943d0caf18,12,33),(0x4e776e26b36,13,24),(0x56a6fce4094,13,29),(0x2db2feaeae0,13,33),(0x1c5a0276688,13,40),(0x17b47c159f80,13,47),(0x15bb93bf61c0,13,51),(0xcbb8114b9c0,14,14),(0x302370b5f7c,14,24),(0x27b3e3f50514,14,36),(0x68bbac3c16,14,38),(0x2ab7cacb076c,14,45),(0x1811fc88a7a4,14,52),(0x2d32b8ce4984,14,53),(0xf90faf9e788,14,55),(0x5e1bdc48782,15,54),(0xd0a635b1b0,16,32),(0x3960047cbf8,16,48),(0x489f9c4b42c,21,22),(0x1c590d0b234,21,48),(0x342182579e0,22,31),(0xb58f06bc26e,22,52),(0x9233f5b6c7c,24,35),(0x30d91f92d74,24,39),(0x4b6179ac185,24,40),(0xb4ee903bcbb,24,46),(0x6eeb3e3f31b,24,51),(0xbfef6dc4e1f,24,52),(0x139ec284e61b,24,53),(0xd89f317e591,24,55),(0x39284cdaa40,25,28),(0x3a23f3c4a94,25,29),(0x26aa46998ce,25,49),(0xb58f06bc26e,25,51),(0xcac1245361e,25,54),(0xb58f06bc26e,26,52),(0x53f4d942c30,26,54),(0x21491875af58,32,32),(0x62418f3e138,32,43),(0x1dfcff30fd8,32,45),(0x17a01bda627c,32,48),(0x9c2ee5a4136,32,50),(0x306a3721ecc,32,52),(0x43c96b24c098,32,53),(0xad448f7e4e2,32,54),(0x14ef8839e68,33,40),(0x1592a7732b76,33,51),(0x1aa2ea6b867a,33,52),(0x2d7fea01a44a,33,53),(0x50574553d5c6,33,55),(0xaf6fb876fb6,34,54),(0x3cc290ab232e,35,54),(0x2994d128ce38,43,54),(0x142814e1516d,46,48),(0x1f8bab331133,48,48),(0x1761bbdcfa80,48,50),(0x28eadfa9fdb,48,53),(0x29d41f1779b6,48,54),(0x5bd59b7d4d9,51,54),(0x48b1a2c93aa,54,54)]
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
theorem conclusion : AffineWireTree.Solves t5921 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5921

namespace W113Vega13.C00.N5925
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5925
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5925.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x6306a08cff64d6d754,0x1001010110200,[.raw 2 0x1f775ff 8 0x13902012d020004]⟩,⟨2,0x56690daee6c08ec8fa,0x1001010110201,[.raw 2 0x1f775fd 8 0x139020004012d02]⟩,⟨2,0x1c62d26e331b234035a,0x110201000111,[.raw 2 0x35fdfd5 10 0x1370200040135020404]⟩,⟨2,0x7d7d0c0fe0104ad59a,0x110101001120,[.raw 2 0x35ddf5f 19 0x12d02053805310221021902180216020d0a0f]⟩,⟨2,0x2f1983e7ff3bfc73fe,0x110201001110,[.raw 2 0x35fdf57 27 0x12d020f3905380a3505311424041d02180217020d0a0a28001917]⟩,⟨2,0x221888ed378fbebd83a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x23281bcbf3215ff42e,0x1001010101021,[.raw 2 0x1f7777d 25 0x131020c020306053905380a3705360621021902180a0a0f11]⟩,⟨2,0x7771b1f806a3b84f38,0x1001010100021,[.raw 2 0x1f777fd 10 0x131020c04012d020404]⟩,⟨2,0x94761af7b606fd8082,0x110101010120,[.raw 2 0x35ddddf 25 0x53905380a3705360621021902180a0a0f110131020c020306]⟩,⟨2,0x2e4aaf2204a58acaa4,0x110101011120,[.raw 2 0x35ddd5f 10 0x12d0204040131020c04]⟩,⟨2,0x4ac46af1b01acaa1b2,0x1200100111100,[.raw 2 0x1fdf55f 19 0xa380534022102200218021602110f0f012c02]⟩,⟨2,0x437e18ff40e2d8998,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x308203537338be6f4e,0x100101210100,[.raw 2 0x37ddddf 29 0xa3905380a370532052f02210420021902170f130131020c020a020308]⟩,⟨2,0x1c5b2d4d67da69cb2b0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390224020306012c02]⟩,⟨2,0x148c38a940d77e86b66,0x1001020110100,[.raw 2 0x1f7f5df 10 0x13902012c0224020306]⟩,⟨2,0x2238f1061d8617d646,0x1200010001111,[.raw 2 0x1ff7f55 23 0x134020a380a31052e012606200a1d021c021602151e13]⟩,⟨2,0x239ea6329c8afc0402e,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x48bfb5505009034114,0x1100100210100,[.raw 2 0x17dfddf 35 0x1e3946380f3705340f320e2102200818021606150211060e4b190131020a0206020308]⟩,⟨2,0x2ee571a279900cf73e,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c04012b020a04]⟩,⟨2,0xc8fc4f365d376b112,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x333f8587330d1e575a,0x1110101010021,[.raw 2 0x15dddfd 12 0x1330224020a060130020304]⟩,⟨2,0x20d954020b35c87806,0x1010200110,[.raw 2 0x3f77fd7 14 0x130020138020a0206020302000a]⟩,⟨2,0x262cd7b23ab1e3b358,0x1010101120,[.raw 2 0x3f7775f 12 0x13002030401330224020a06]⟩,⟨2,0x35f2d8e9a71b28f698,0x11010200110,[.raw 2 0x3d77fd7 14 0x130020a04013802060203020008]⟩,⟨2,0x5701e10f7f3296a126,0x11010201110,[.raw 2 0x3d77f57 14 0x130020a02030601380206020006]⟩,⟨2,0x216cd77ab571524476,0x110121000011,[.raw 2 0x35ddff5 10 0x12c0224040139020304]⟩,⟨2,0xebb2a9befc6860c02,0x1100101210001,[.raw 2 0x17dddfd 14 0x13802060200060130020a020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5925.length) := [(0xcdc0180ad402f27020,3,38),(0x10f0e84b39d04ca5f2,3,41),(0xd02307c3038bed2bc0,10,38),(0x23acafa4f909c7c09c,10,40),(0x5ab9d2090b2db539ffc,12,33),(0x31af25f544d98df0bb6,13,51),(0x23681ca05cc3987070,13,53),(0xe29ee0d337e077654,14,15),(0xa3834d6ad9fb597564,14,29),(0xa4854e3983590c5eac,14,31),(0x227adbc1972308d61c,14,40),(0x5b078d2c79027b2982a,14,52),(0x72ee20d30703bc2a6e,14,53),(0xb18481d123f864a582,14,54),(0x801a1f216bec1b50de,16,50),(0x104cb14abd6c7ad71ca,17,49),(0x27aa12b64474da29a44,17,56),(0xa80a9a87a7b1dc6964,20,22),(0x186765a333d3eb5e30c,20,33),(0x1d216cc814f83930a20,20,57),(0xae863b9efb036a0c00,21,22),(0x1be55dedb0483558d02,21,49),(0x18977fdeb15f51023bc,21,55),(0x7b3a0e4bb56acd1430,22,22),(0x1bc453b702159416d8,22,24),(0x6d12066cf5b31b1be,22,42),(0x2eefb42420f97516054,22,52),(0x128bd049a5546f43a5a,22,55),(0x188f63380dbf89ca906,22,57),(0x2ddc32baddf9c3cf06,23,40),(0x4fdb1a9c421fc9ee4a,23,56),(0x18382a89528d17d6c78,24,32),(0x4c40e6a528ba216b6d0,24,56),(0x139e5494a0a0050554c,25,51),(0x1fac31ab19b535fafc6,25,53),(0x15c9678a483f9a759c,26,51),(0x3d6f7c0b9724aab9a88,26,53),(0x3ab382ecb086d59742c,27,53),(0x1f3f66f3e4801ac04da,27,55),(0x175d616b87085f5287a,28,54),(0x4471e20c3b0c2fac8c,29,29),(0x2b2abb9b44b61165ae6,31,45),(0x1e9ebd3e62e52c93daa,31,50),(0x1459e31e07a2e305300,31,53),(0x2dd3d947641268d48fe,31,55),(0xf0a854e570791f55a4,32,32),(0x2abb4cc5325019dece,32,38),(0xbdc29db0dc6b3937f0,32,46),(0x1aa3295b19046bef2a2,32,53),(0x32f820bddd5378e932e,32,56),(0x282e244bd4c8542c40,33,40),(0x1052c851e59a8959390,33,53),(0x4dc51f08d69c97ff218,33,56),(0xd73c8a1ce26147effb,38,53),(0x3ee853dd3747215778,39,45),(0x5fc3d65581b2db7d53,39,57),(0x1e353bffe61b3c3ec7,40,57),(0x4bc87b314e4adc5297,41,57),(0x5bbe87ace758f3875,42,50),(0x236853e8c05288232f,42,55),(0x194443b6e8396d7ab2,47,53),(0x1ed3b0e1f0b6b339f0f,49,50),(0x3497952a66aa3166ef4,50,50),(0x8b1c60062ebf85a544d,56,57)]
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
theorem conclusion : AffineWireTree.Solves t5925 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5925

namespace W113Vega13.C00.N5927
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5927
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5927.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xc3c551c68bad99aed6a6,0x110101011201,[.raw 2 0x35ddd7d 8 0x13a020130020c04]⟩,⟨2,0x1a2f30bc6898ef67e6ee0,0x110101011021,[.raw 2 0x35ddd7d 10 0x1390204040130020c04]⟩,⟨2,0x4f5dc69bc14c5c4173e64,0x110201000111,[.raw 2 0x35fdfd5 10 0x1370200040135020404]⟩,⟨2,0x3d605cf3a9f663316a2c,0x110100211100,[.raw 2 0x35dfd5f 21 0x12b020a04053905350532052e06190215020e140f]⟩,⟨2,0x26bf0956152f4076d5c2e,0x110101010120,[.raw 2 0x35ddddf 25 0x137020404053905380a35053405330a31041906161e031e13]⟩,⟨2,0x72ee8e14f67e64ca830ba,0x200100111100,[.raw 2 0x3fdf55f 39 0x12b0206d23901fa380293351934193302933102932e032918280d27781605b20e04ba0d16ed1b]⟩,⟨2,0xa85b5bf6d7d74da4b160,0x100101211100,[.raw 2 0x37ddd5f 33 0x537053405330532052f052e052b02210a2002190418021719190131020c020a06]⟩,⟨2,0xc041d71749e141cfa118,0x1112001010011,[.raw 2 0x15fddf5 12 0x133020a04013a0135013006]⟩,⟨2,0x308d3e8c0d68b5e946c6,0x1001010200110,[.raw 2 0x1f77fd7 27 0x130020c040a390f3805320f31022810210e200619061602153715]⟩,⟨2,0xb16cb38c45e30495767c,0x1201001010011,[.raw 2 0x1f7ddf5 31 0x133021e3a0a380f3619351e340a3219311930012628240a20020f640a371b]⟩,⟨2,0x1a2ad93b1b514a48dfa5e,0x1001010100120,[.raw 2 0x1f777df 10 0x130020c040139020404]⟩,⟨2,0x3e0d1084175e57a42598,0x1011010200110,[.raw 2 0x1d77fd7 25 0x130020c020a06053a05390538053405330a31062004170f11]⟩,⟨2,0xba6ed06ee619c4987894,0x1200100111100,[.raw 2 0x1fdf55f 19 0xa380534022102200218021602110f0f012c02]⟩,⟨2,0x16cd7dcd4c8d8fd9e9c06,0x1001210110100,[.raw 2 0x1f775df 19 0x53a05380537053106180215020d0a0f013902]⟩,⟨2,0xc1e592283728878bd410,0x1001210111000,[.raw 2 0x1f7757f 10 0x1350204040137020004]⟩,⟨2,0x14b87b2c6e874a320de80,0x2110101100,[.raw 2 0x3fd775f 12 0x13a01350130060133020a04]⟩,⟨2,0x599931fb895a3c0303172,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x19711affd5e100332bb8,0x1011010200011,[.raw 2 0x1d77ff5 33 0x131020c020a060537053405330532052f052e052b02210a200219041802171919]⟩,⟨2,0xbe5fb482524f07480d66,0x110201001011,[.raw 2 0x35fdf75 19 0x13902053a05380537053106180215020d0a0f]⟩,⟨2,0x918964ea2d255393468e,0x1001210111001,[.raw 2 0x1f7757d 23 0x53a0538053505310221021802170216020d0a13013702]⟩,⟨2,0x4b2bcabeb20b3b71a0f4,0x1200010001111,[.raw 2 0x1ff7f55 23 0x134020a380a31052e012606200a1d021c021602151e13]⟩,⟨2,0x123379ab12b125742e64,0x100101210100,[.raw 2 0x37ddddf 29 0x13a01380130020608053905380535053102190616020d140a14031413]⟩,⟨2,0x49cecdb7b946eccd42b0,0x1001011200011,[.raw 2 0x1f75ff5 21 0x53905350532052e06190215020e140f012b020a04]⟩,⟨2,0x128d28845d30650544e50,0x1211011000011,[.raw 2 0x1d75ff5 39 0x6d23901fa380293351934193302933102932e032918280d27781605b20e04ba0d16ed1b012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5927.length) := [(0x4b731687cd5412545c00,3,38),(0x19d1f0ac68a61fd7d8a2,4,40),(0x5431264111249a337a338,10,14),(0x1adbf60c3b3d653431bb8,10,38),(0x7759e50d7d52381a8c74,13,14),(0xc04719b3f9d0f7e8e580,13,23),(0x537c722f1d6e24f10b46,13,40),(0x993cf82e473126e85b0de,13,51),(0x4b23658bf52a26e02e780,13,53),(0x6b4de47094c2c5f6ce226,13,54),(0x69fabfc0a9fd0c68be9f0,13,57),(0x8ebdaf198b9f8ddadb62,13,58),(0x1f96728023a659c1ca9f8,14,20),(0x99e5f723c4f6ef2d9f24,14,22),(0x20129d789f993d7ee15a4,14,36),(0x9b2557a33d8d000746c70,14,52),(0x9d2394e26d4ceb7bf146,14,57),(0x2e9a74bc1872811ee8412,15,52),(0x110a495a0a4b0df6aa3a8,16,55),(0xee1b11044248a4cf9236,17,48),(0x38d3e57564f9ea09ea45c,20,55),(0x23bdccc5cdc95b2aca0b8,21,22),(0x7609fdf94923128e92462,21,49),(0x12ad258f590c8ff9d6c46,21,53),(0x55b8cde9217b6ddece564,21,56),(0x17c03eb3222403d100f98,22,22),(0x1123521eb2dee83e72468,22,48),(0x7a6964af1836db0afc888,22,52),(0x15885c447fb9571e94646,22,55),(0x4a6d3ccb5415c1f4bf128,23,54),(0x791e53178108c0b19b8a,24,38),(0xa70ad40f0545a3031732,24,39),(0xe9e34378f3141ba40d30,24,40),(0x165cfdd3a772b2e68740e,24,46),(0x29cd5f17d8988bad3788,24,50),(0x1183249b3bfec6b46307e,24,52),(0x7e27f9a9af97707985c58,24,56),(0x311b738b3dd5f300dbea,25,40),(0x448230f18d178ee022eb4,25,51),(0xab01832c9bb0c2469ef0,25,53),(0x89579f4fdcddfe82187fc,26,53),(0x52a0dc01bd76d6e5f0174,26,56),(0xa68990138b1cda765358,29,45),(0x6b04ff1f1f2cefa91680,29,46),(0x2f2740db6e111f123b1be,29,51),(0xed20e2019092c2eec0a0,29,52),(0xef050a9647e18f845866,31,54),(0x8402079aa49093c9ffbbc,32,32),(0x3896d898b2edf529f58f2,32,43),(0x2bbe70663c2a185d84034,32,49),(0x10f9a877adf3c5379a5f92,32,53),(0x7e6968e0516e9129e4e0c,32,56),(0x3a08b51dd876a577591ec,33,52),(0x5929b46e15c965665f488,33,54),(0x4026968d62229e4998ce6,33,57),(0x88ce8e0f92e2b50c6226,38,54),(0x1a073638c07708bd9258,39,48),(0x9f0c1c08d36deb406c1,39,55),(0xb1ddebcc96baa17d2a45,40,58),(0x12f16f02f50408d703e72,41,58),(0xd17a52a2ea878cb363c6,42,55),(0xcb68b8467c1e365eb640b,43,52),(0x473d2d3e4cb7517671578,48,48),(0x68964d266c0ea4d070c3a,48,50),(0x9f332767c92804cfb6649,51,56),(0x35ae9b77539e42397c10f,54,54),(0xf1deebbf7491f236d41b5,57,58)]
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
theorem conclusion : AffineWireTree.Solves t5927 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5927

namespace W113Vega13.C00.N5928
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5928.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x75a5008a46,0x110201000111,[.raw 2 0x35fdfd5 10 0x1370200040135020404]⟩,⟨2,0x39e2f1a02e,0x1001010100120,[.raw 2 0x1f777df 10 0x130020c040139020404]⟩,⟨2,0x9d5c2feff,0x110101011021,[.raw 2 0x35ddd7d 10 0x1390204040130020c04]⟩,⟨2,0x8bf661f1d4,0x200100111100,[.raw 2 0x3fdf55f 36 0x12b0201e13a02c53919351934192f04290c2804270a191e160a12028e0e01aa0d08e51b]⟩,⟨2,0x257e440252,0x1001210111000,[.raw 2 0x1f7757f 10 0x1350204040137020004]⟩,⟨2,0x3826b3e774,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x69c73a3a,0x1001010110021,[.raw 2 0x1f775fd 25 0x53805310524011d021a021901180216020d05040f15012d02]⟩,⟨2,0x2968a52d4b,0x1211011000011,[.raw 2 0x1d75ff5 36 0x1e13a02c53919351934192f04290c2804270a191e160a12028e0e01aa0d08e51b012b02]⟩,⟨2,0xd35dac563,0x110101001021,[.raw 2 0x35ddf7d 10 0x139020130020c020406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5928.length) := [(0x17bb88019bd,2,45),(0x94a2b85e0c,2,52),(0x25e9e230d9e,2,55),(0x2f55f03f5cd,2,56),(0x6675f3e584c,2,58),(0x149586a1aec,3,13),(0x6523736436,3,21),(0x54cb80bd2e,3,25),(0x29484ba8d56,3,36),(0x6523736436,6,22),(0x1b527b715a,6,28),(0xd61c3704cc,6,29),(0x5bfa914b9,6,49),(0x20a2584dda8,10,13),(0x38942c23d4,10,14),(0xca46e6c86c,10,23),(0xab42576398,10,31),(0x15983de6524,10,33),(0xb52e8cc31c,10,54),(0x47844dea92,12,26),(0x1e4f6ddba8,13,24),(0x6734578758,13,51),(0x6f535e206e,14,22),(0x46c2d4c5ac,14,29),(0x1cd88d762,14,31),(0x1428e7faca2,14,36),(0x618c2c68be,14,49),(0x9568830e07,14,52),(0x25fb85ad38,14,53),(0xda93db8ad,14,55),(0xb5254a79c,14,57),(0xe08df03b6,15,24),(0x316b64adf6,21,54),(0x7b4af699fe,22,24),(0x81c3deb62,22,31),(0x57a969aafe,22,32),(0x7a8f55910,22,33),(0xf7b8c28d4,22,48),(0x6523736436,22,52),(0x76ddadf062,24,32),(0x3ddc35540,24,38),(0x3d0496f1e,24,39),(0xdcfa2fb59,24,40),(0xd2ee2208a,24,54),(0x124271e3a1,24,55),(0xe553724af,24,56),(0xe827a86645,24,58),(0xe4da92eea,25,28),(0x3291b9b21b,25,51),(0x3291b9b21b,26,50),(0x23162d8947,26,55),(0x32f2487694,29,33),(0x746f960422,32,32),(0x3cd6f059c0,32,36),(0x2099b29b11,32,48),(0x6efdc6126a,32,50),(0x4aab55c67,32,52),(0x1e9c853f53,32,53),(0x23b82b5972,32,55),(0x21c0079f36,32,56),(0x385525d694,32,58),(0x391a3fe546,33,45),(0x2b71022c99,33,50),(0xa273e2b1b9,33,52),(0x44b61e167b,33,53),(0x126550425,33,56),(0x396de9b2cb,33,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xd23a989ba,![1,1,0,0,0,-1,0,0,0,0,-4,0,0]),(0x59046f419c,![2,2,2,-1,-1,4,-3,-2,-1,-2,0,-3,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t5928 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5928

namespace W113Vega13.C00.N5929
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5929
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5929.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5d8d683,0x110201000110,[.raw 2 0x35fdfd7 10 0x1370201350204020006]⟩,⟨2,0x1a12045,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x9e97602,0x200100111100,[.raw 2 0x3fdf55f 31 0x12b020f383c370a360535143414331e31052e03280a16080e120d460c6e1b]⟩,⟨2,0x364b4b4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x8304fa1,0x110201000111,[.raw 2 0x35fdfd5 10 0x1370200040135020404]⟩,⟨2,0x18988d,0x1001210111001,[.raw 2 0x1f7757d 10 0x1350204020006013702]⟩,⟨2,0x586f054,0x1001010111021,[.raw 2 0x1f7757d 12 0x131020c0204020308013702]⟩,⟨2,0x8ed191,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110131020c04]⟩,⟨2,0x22a9347,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x68aed6c,0x110101011120,[.raw 2 0x35ddd5f 10 0x12d0204040131020c04]⟩,⟨2,0x195d2ef,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x8c6167a,0x1211011000011,[.raw 2 0x1d75ff5 31 0xf383c370a360535143414331e31052e03280a16080e120d460c6e1b012b02]⟩,⟨2,0x2d687a1,0x1101001010021,[.raw 2 0x177ddfd 12 0x1330201300224020a020308]⟩,⟨2,0x1648dc4,0x1011010200011,[.raw 2 0x1d77ff5 31 0x131020c020a060537053405330532052f052d052b0a200419041802171917]⟩,⟨2,0x1034b45,0x10110101120,[.raw 2 0x3dd775f 12 0x1300224020a020308013302]⟩,⟨2,0x2433aa,0x1010101120,[.raw 2 0x3f7775f 12 0x13002030401330224020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5929.length) := [(0xba93d,0,0),(0x1755ac,0,1),(0x175863,0,2),(0x1756b6,0,3),(0x175733,0,4),(0x1758ce,0,5),(0x17574b,0,6),(0x17587b,0,7),(0x1758cc,0,8),(0x175702,0,9),(0x21104af0,0,10),(0x1757ce,0,11),(0x1756fd,0,12),(0xbaa22,1,1),(0x1754d9,1,2),(0x175a00,1,3),(0x1757d9,1,4),(0x1755e0,1,5),(0x175973,1,6),(0x175acb,1,7),(0x1759c2,1,8),(0x1757fc,1,9),(0x175894,1,10),(0x17578a,1,11),(0x1757a5,1,12),(0xba850,2,2),(0x1759eb,2,3),(0x1759fb,2,4),(0x1752cf,2,5),(0x175c47,2,6),(0x175c18,2,7),(0x175859,2,8),(0x175a9e,2,9),(0x1757d8,2,10),(0x1757d2,2,11),(0x175996,2,12),(0xfd9bebc,2,52),(0xc2ff35ab,2,53),(0xba9f9,3,3),(0xfdf3f8a6,3,4),(0x1759ae,3,5),(0x1755fc,3,6),(0x1755c6,3,7),(0x175572,3,8),(0x17589f,3,9),(0x1755f8,3,10),(0x175683,3,11),(0x1758ce,3,12),(0x5d266e0,3,13),(0x39fc039b,3,32),(0x64efa694,3,36),(0xbaa99,4,4),(0x175850,4,5),(0x175626,4,6),(0x1756c7,4,7),(0x175939,4,8),(0x175683,4,9),(0x175726,4,10),(0x175719,4,11),(0x17562b,4,12),(0x2337dd84,4,50),(0x45791b63,4,51),(0x4489c474,4,53),(0xba8db,5,5),(0x175bde,5,6),(0x175aae,5,7),(0x175a76,5,8),(0x175961,5,9),(0x175724,5,10),(0x175845,5,11),(0x175832,5,12),(0xba9e7,6,6),(0x1754c6,6,7),(0x175547,6,8),(0x1755cf,6,9),(0x17581b,6,10),(0x1756fb,6,11),(0x17568c,6,12),(0xba981,7,7),(0x1755e3,7,8),(0x1755c8,7,9),(0x1757b7,7,10),(0x17571f,7,11),(0x1757aa,7,12),(0xba978,8,8),(0x17576c,8,9),(0x1756c1,8,10),(0x17580a,8,11),(0x175733,8,12),(0xbaa31,9,9),(0x175884,9,10),(0x17587a,9,11),(0x175584,9,12),(0xbab02,10,10),(0x175764,10,11),(0x175811,10,12),(0x409de632,10,14),(0x6c65e5a4,10,24),(0x6d0534c8,10,32),(0x245834094,10,36),(0x15227bf,10,40),(0xe0846f0d,10,52),(0x115e279a4,10,56),(0xbab3b,11,11),(0x175843,11,12),(0xbaabe,12,12),(0x2e092f36,12,24),(0xdfd9bf7,12,48),(0xad5cc1b,12,52),(0x3bafe60c,12,54),(0xb7572ea,13,29),(0x4f83bd5,13,53),(0x3635201,14,22),(0xfd38d0b,14,29),(0xbf92711,14,49),(0x1365fec4,14,52),(0x55de6be,22,52),(0x6df395c,22,55),(0x44c52d7,24,32),(0x1b82ff,24,38),(0x25b082,24,40),(0x15d3010c,24,50),(0xc4e72cd,24,51),(0xf12efc3,24,52),(0xaf3c7a3,24,53),(0xf2d8c31,24,54),(0xc0bdb46,29,32),(0x189b4ee7,29,36),(0xd36807d,29,56),(0xb9c7bb9,32,33),(0x1edd57de,32,43),(0x1c36c802,32,49),(0x18c98b94,32,53),(0x4d4f9fa,33,43),(0xd25ab4e,33,51),(0x3ed6f53,33,52),(0x366e5de,33,54),(0x151e8ff5,36,43),(0x439423c1,36,50),(0x20cd44f0,36,51),(0x2465f5ce,36,54),(0x18f6c30e,43,56),(0x33514382,49,56),(0xe8a63c1,50,52),(0x1031335b,50,55),(0x4befe3c,51,52),(0x183b6c8c,51,56),(0x23114b6a,52,52),(0x1f34a539,52,55),(0x1fe25cd7,52,56),(0x148ba0,53,55),(0x3223f900,53,56),(0xec72f22,54,56),(0x34c49807,55,55),(0x21707c09,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9801f,![16,27,34,-23,-11,27,-24,-40,-4,-2,-5,-16,11]),(0x1352cf,![40,14,-9,13,12,-15,5,-12,-12,-7,12,12,-4]),(77619,![7,-21,23,40,-28,13,-18,-2,34,-39,19,2,-38]),(0x5cacf,![6,-19,-9,9,15,27,-15,8,-10,10,40,-19,21]),(0xd44e4,![14,-17,-40,14,3,-38,32,21,31,23,0,-8,18]),(0x57cd5a,![2,2,3,-2,-4,-2,-2,1,2,2,-1,-2,-1]),(0xe15da,![19,18,28,-20,-40,-22,-15,12,17,21,-6,-15,-11]),(0x43f7b,![28,-12,-17,-4,11,3,-17,-20,32,-15,-26,17,-40]),(30909,![32,7,-24,-7,9,13,-13,18,-40,22,-16,-9,-3])]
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
theorem conclusion : AffineWireTree.Solves t5929 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5929

namespace W113Vega13.C00.N5931
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5931
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5931.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1486f8f3bd6a0,0x1112001010011,[.raw 2 0x15fddf5 12 0x133020a0401380135013006]⟩,⟨2,0x50ebb550a3bf0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xa858c3ae2850,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x44b4060662ca,0x100101211100,[.raw 2 0x37ddd5f 27 0x5340a330a320a2f0a2d0a2410200619081823130131020c020a06]⟩,⟨2,0x1a1a7e997dd74,0x110101011201,[.raw 2 0x35ddd7d 8 0x138020130020c04]⟩,⟨2,0x3f46a8c47f4a2,0x110101011102,[.raw 2 0x35ddd5f 8 0x138020131020c04]⟩,⟨2,0x2270aac451674,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x37319ecbebfc8,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702012d02]⟩,⟨2,0x544a81f04700c,0x2110101100,[.raw 2 0x3fd775f 12 0x13801350130060133020a04]⟩,⟨2,0x38e1f8bf145be,0x1001010100210,[.raw 2 0x1f777f7 8 0x130020c04013802]⟩,⟨2,0x11c2e69ee732,0x1010100120,[.raw 2 0x3f777df 14 0x1300201370133012d0224020a0a]⟩,⟨2,0x24b8226919808,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x2083288546fce,0x110201010111,[.raw 2 0x35fddd5 14 0x138013301300224020a0a013502]⟩,⟨2,0xb69fbfad8564,0x112001010111,[.raw 2 0x35fddd5 12 0x13801330130020a08013502]⟩,⟨2,0x17b96138a5c2a,0x1001011200011,[.raw 2 0x1f75ff5 10 0x12e020004012b020a04]⟩,⟨2,0x2c78639033c3c,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013702]⟩,⟨2,0x1d77799f1e5c,0x1011010200011,[.raw 2 0x1d77ff5 27 0x131020c020a0605340a330a320a2f0a2d0a241020061908182313]⟩,⟨2,0x4ae0786e5e8b4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5931.length) := [(0x1ecc72b6630a24,10,14),(0xe8bff0ebb88,10,21),(0xa333daf2b15b8,10,22),(0x3fa8f8420c828,10,31),(0x1336f571ab0e4,10,38),(0x344b10c83a6634,10,52),(0x1e801f0619c8dc,10,53),(0x5cf4126bb6ff2,13,51),(0x137e504496e8fa,13,53),(0x40db4bba2266a,13,54),(0xb6766da036da4,13,55),(0x36e460faeecac,14,14),(0x12fd6a5984368,14,29),(0xab1326c7a634a,14,48),(0x222527832fa0c,14,52),(0x19925ff7dbada,14,54),(0x128458fe7275c,15,52),(0x299965e2bbc1e,15,55),(0x11fce0a3a9960,21,36),(0xfa389ff596a,21,48),(0x117101a717dd1c,21,53),(0x1440b511d118,22,24),(0x2389af20b9e84,22,32),(0x15ae5710560bb4,22,36),(0xb39b91f52dd44,22,48),(0x683e00ea09bbe,22,52),(0xa3f7492971c7e,22,56),(0x1b451ee40cc02,23,54),(0x42d85e76164,24,35),(0x9ccb80c7a57de,24,45),(0x2ce3946544020,24,46),(0x159893293abc26,24,50),(0xc3ae39b474ee,24,51),(0x82416c5dcc33e,24,52),(0x29769d02c138a8,24,53),(0xa50105e4c81a,24,54),(0x7481327368588,25,29),(0x1c0eba5fa9bac,25,54),(0x391608134e2cc,29,46),(0x8867d24e5a508,29,52),(0x20dfbf924d65a,29,54),(0x337c3fff2a1e0,29,55),(0xe19d5bec0d206,29,56),(0x93ff4dee193fa,31,56),(0x42a96d52bdf50,32,32),(0xc98f615f8fde4,32,36),(0x12ec23bc4597c6,32,43),(0x1d4363ea029c8,32,45),(0x9d81d411e37b0,32,53),(0x8d585cfaaa86,33,38),(0x479c23aeec328,33,52),(0xd3b5482c4ba84,33,53),(0xdaeb6a8ea2336,33,54),(0x4716b9809db0ec,36,45),(0x2009ae75c99d46,36,51),(0x48f5c0310adb3a,36,56),(0x7f160988289c,40,56),(0x8300f891b3057,43,51),(0x19238a2192f300,45,45),(0x15866dc8c4b121,45,48),(0x281661cb0261e,45,54),(0x1a5f46291a935,46,48),(0x5d1c035baf2e9,48,48),(0x298c438d3c178,48,50),(0x11ef1ff3b20ab1,48,53),(0x1c5a90b75b19d6,49,56),(0xa93e694e07342,51,51),(0x17dc7b9a80958f,52,52),(0x1452898b0c87ff,53,54),(0x373c589060fcf,53,56),(0xa825e9ec4327f,54,54),(0x104f63f17624fb,55,55),(0x93f19ae7e28c6,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5931 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5931

namespace W113Vega13.C00.N5933
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5933
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5933.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3a201e36582c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1390137012d06012c02]⟩,⟨2,0x2cd17406a0e6,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702012d02]⟩,⟨2,0x55f3c4ea0946,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x5e5934a164e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x28614841a1a2,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013802]⟩,⟨2,0x44461fea996e,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0xa821df02b88,0x1011010200011,[.raw 2 0x1d77ff5 31 0x131020c020a06053905340a330a320a2f0f2e052b06211020061802172817]⟩,⟨2,0x13f2d38da51a,0x1001010110021,[.raw 2 0x1f775fd 27 0xa390a380a37053414220221061d021a06190216020d2317012d02]⟩,⟨2,0x8973267cfc,0x110101010121,[.raw 2 0x35ddddd 32 0x4b3905380532012a0a2446233a210220201d0215120e01961701380137012d06]⟩,⟨2,0x13db2fde7a46,0x110101001120,[.raw 2 0x35ddf5f 27 0x12d020a390a380a37053414220221061d021a06190216020d2317]⟩,⟨2,0xb83800b13d8,0x1201001010011,[.raw 2 0x1f7ddf5 27 0x1330205390a36053505340a3205310420021f0218020f1e0a1417]⟩,⟨2,0x2b5df47e840a,0x110201010111,[.raw 2 0x35fddd5 28 0x4b3905380532012a0a2446233a210220201d0215120e019617013502]⟩,⟨2,0x2251c18a579a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x161cef2b8c38,0x1010101120,[.raw 2 0x3f7775f 14 0x1370130012d0601330224020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5933.length) := [(0x2c61e10b95e0,2,29),(0xa6c1e52e8a9e,3,57),(0x10af0aab19cec,6,29),(0x143f6bb02cdc0,6,54),(0x158cf6ad94034,10,14),(0xf019e321b838,10,23),(0x486969599550,10,24),(0xd67998280418,10,33),(0xa1be4be1cc0,10,52),(0x17149114c500,12,13),(0x38f22cbed94c,12,15),(0x72084264cbb8,12,24),(0x18141be4a513c,12,33),(0x50df25f0e60,12,52),(0x38b37e11dc7a,13,50),(0x6b9de24ed3a6,13,53),(0xe407b67561e,13,55),(0x41b82babcadc,14,14),(0xb41471ecc3c,14,29),(0xdbc0b390d12,14,50),(0x488b8a6eb550,14,52),(0x12f092e391b1c,14,53),(0x33b4a2e98fce,14,54),(0x5170cfd885b8,18,24),(0x131ae76af74c,21,29),(0x2feeb006e086,21,53),(0x7f115fc0d8ee,21,56),(0x13d87cd1a2f8,22,22),(0x2cee0ef69994,22,24),(0x6b5fb6184dfa,22,48),(0x72810605ac90,22,52),(0x124d69f4bdc,22,56),(0x16c2e65e268e,22,57),(0x1179768550bc,24,29),(0x61b06fb0919c,24,32),(0x19f9c72532550,24,36),(0x4e302185dc1c,24,50),(0x13ea0d0bf022e,24,53),(0x742d03c3592,24,55),(0xb19f8bb762ae,24,56),(0x386576529cc,25,51),(0x6626f29e741c,29,33),(0x2c261c6f70de,29,51),(0x28f1007df554,29,55),(0x85d0ebfca6d4,32,32),(0xd7966d8cc40,32,43),(0x9ab39403bdf2,32,45),(0x40b6baad0fdc,32,50),(0xdf7767df67d6,32,53),(0xd543e37b2616,32,56),(0x4a8ecdee5b0,33,33),(0x691ab94519a,33,40),(0xf7d61fb3d42,33,50),(0x8ed280bb445a,33,52),(0x10feee79b32be,33,53),(0x46d8464f8ca,38,45),(0x18fa13bd2cf5,40,55),(0x3ddb53aa4c,41,55),(0x6d33718785b3,43,55),(0x148b04913121,45,45),(0x17966c91dd87d,45,52),(0x2410da8208a2,45,54),(0x101b22c33c76,45,57),(0xe2e134229531,48,50),(0x510079e09483,48,51),(0x9430a5a42f8f,48,53),(0x6f04dd9448d1,50,57),(0x12aa1eb89235e,51,51),(0x1b6a90ab6d97c,51,55),(0xa6d83735b86a,51,56),(0x109157215457d,51,57),(0xf6dbed562c8,52,55),(0x15e0fbe05102c,53,54),(0x20414c788095,53,57),(0x6a1391e8d2bc,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5933 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5933

namespace W113Vega13.C00.N5935
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5935
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5935.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x5f7ce3814570046e20,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702012d02]⟩,⟨2,0x12f90c9890f2a5e198c,0x1001010112100,[.raw 2 0x1f775df 8 0x13a020139022404]⟩,⟨2,0x3dfde0ab8116204232,0x1001010100120,[.raw 2 0x1f777df 25 0x1380202040a390a380a3705351e240a210420021d040d1913]⟩,⟨2,0xd70e0c5305a279f66e,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13a02012c022404]⟩,⟨2,0x899febc396f6365676,0x110100211100,[.raw 2 0x35dfd5f 25 0x12b020a04053905380532052e0a24041902170215020e1413]⟩,⟨2,0x1a1de162ae83bd9e20e,0x200100111100,[.raw 2 0x3fdf55f 34 0x12b0202c5397d3864353234322e0629092803c2241415141001f00e01960d088119]⟩,⟨2,0x9a62d638e4d6a344fc,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013702]⟩,⟨2,0x11fe8d31d54ee99bb2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x107182be89066f984bc,0x1211011000011,[.raw 2 0x1d75ff5 34 0x2c5397d3864353234322e0629092803c2241415141001f00e01960d088119012b02]⟩,⟨2,0x2098c8e003125bf2eb2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13a022404012c02]⟩,⟨2,0x29d1cd599b8a204856,0x1001010200111,[.raw 2 0x1f77fd5 25 0x13802020200060a390a380a3705351e240e20021d040d1911]⟩,⟨2,0xc5d5e1c7ae70bc1ab4,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x13302013a013601320224020a0a]⟩,⟨2,0x28e1dc064f3d8ce7780,0x1001010200011,[.raw 2 0x1f77ff5 24 0x138020004012a012901280127012614214620141a01af11]⟩,⟨2,0x11bc1ae11e551b8d88,0x110101011021,[.raw 2 0x35ddd7d 25 0xa390a380a3705351e240a210420021d040d19130138020204]⟩,⟨2,0x8651dd8e810c013904,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013802]⟩,⟨2,0xa1a504e9dd15708ac8,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c04012b020a04]⟩,⟨2,0x1016b6b0bdae349b68,0x100101211101,[.raw 2 0x37ddd5d 21 0x532052b0221022002190217020e0a0f0138020a04]⟩,⟨2,0xadbfd700ce5ad5c174,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0201380204020006]⟩,⟨2,0x9da42f23229c1500d6,0x100101011121,[.raw 2 0x37ddd5d 27 0x5340a330a320a2f0a2d0a240e2102200619081823150138020a04]⟩,⟨2,0x35f2a11d4686f30f4c,0x1011010200011,[.raw 2 0x1d77ff5 27 0x138020a02000605340a330a320a2f0a2d0a241020061908182313]⟩,⟨2,0x19f4fb6b666904400a,0x110101002011,[.raw 2 0x35ddff5 8 0x139022404013a02]⟩,⟨2,0xf2a503808d6e5f828,0x111001002011,[.raw 2 0x357dff5 8 0x13902013a022404]⟩,⟨2,0x9d6e1583f17f405d84,0x1010101120,[.raw 2 0x3f7775f 14 0x13a0131012d0601330224020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5935.length) := [(0x1cb0da9c0e833c32ac,10,38),(0x5e592bb961aa708fae8,12,13),(0x197f2791e44b6b0147c,12,24),(0x9516143977bcccb247c,12,26),(0x5a1f0c1281e0b1ea5a0,12,29),(0x56dc23cecf027ecfbc8,12,33),(0x5d7b22b69201a94c24a,13,57),(0x1262f3ce7fd887ef800,14,14),(0x1eaacbda364e5c853d0,14,21),(0xb54503389743badb34,14,31),(0x3f29efceafab5afb1e4,14,36),(0x822d74c1d4cd4f6f0,14,40),(0x904fb1f17898a3d91ce,14,53),(0x14521db594aaf61f6e8,14,54),(0x6d7bc72091a72d6568,15,24),(0x22427b16141daa1b996,15,52),(0x103c7bfb66e75230034,15,57),(0xe3407d3413ad35794c,17,36),(0x241e34878b02926c390,18,24),(0x4fd35ebb3105094140,21,21),(0x3114481d736e1fd7fae,21,49),(0xa9c9ad7819a85dbf46,21,50),(0x30b96bc00ac296fb56c,21,56),(0xfb91b88527b58e954,22,22),(0x1408fedfa46a51e7914,22,24),(0x3a492e9ff4a473d68cc,22,52),(0x20f88d13d8e7aabbe00,23,29),(0xe341ab09a88dabed04,24,32),(0x372e0580e35049f810c,24,36),(0x1ac18ad14bd337ea5e,24,40),(0x54128eda0eac210de84,24,53),(0x9f1072af7cea5971e3e,24,56),(0x6e6c79ff413b6ae7b0,25,29),(0x687b65bca683bfc1c6,25,50),(0x4d13518e52b783b06a8,25,53),(0x12ebd59087543916fca,25,56),(0x8ae42504990317d2ea,25,57),(0x63a71054e53dd0ad0e4,26,36),(0x4099e53b750de493460,27,36),(0x18874c120215aa6684,27,53),(0xaa1681cef42f81526,29,51),(0x791c04ad6b5c0d89a,29,52),(0x13cee9f65e3d1b60a26,29,55),(0x1d582f11d4309f51680,29,58),(0x1a5740d392efbbacff8,31,45),(0x11fd311c44347413364,31,50),(0xcb8338e555b2b90cba,31,52),(0x3a7644a7ea10374ff28,31,53),(0x13b5126ccdd0d21a636,31,57),(0x49066192c01e75b4b34,32,32),(0x4e9bf6db0a0a7c7204,32,50),(0x96cd76ff97837c289c0,32,53),(0x181f3c85075d18535a,32,56),(0x94cf05c0e8e4dd43bc,33,33),(0x51da7fd69ca2c08e0d0,33,36),(0x747277996d1b78daf4,33,52),(0x74a2d9905d1ee7a297e,33,53),(0x5ec73bda3322214922,36,38),(0x3e3b88c9eca725a02,40,52),(0x40f77a30dd37521802,40,55),(0x407f6be472198497e1c,46,48),(0x6e6ca48392c5c519d04,48,50),(0x5229ccf6b2a522aac3,48,53),(0xa2e8da3abcd049dcaf6,48,57),(0xa950ddf19e5ba4501,50,50),(0x20e1a59ac8e8c288e99,50,52),(0x9c17ee088101b2b5c40,51,51),(0xc8608aa6dec06c0bbb,54,54),(0x8b03b7fdecb2b9f4b6c,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5935 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5935

namespace W113Vega13.C00.N5936
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5936
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5936.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x8b975cf2f9ab60aa,0x110201000111,[.raw 2 0x35fdfd5 25 0x13a0202040a380a370f350a2404210420021d0618040d1913]⟩,⟨2,0x47de69486e8bed90,0x110100211100,[.raw 2 0x35dfd5f 23 0x12b020a04053a053405310a2e02190217041502121911]⟩,⟨2,0x115fb4d488a06aaa4,0x200100111100,[.raw 2 0x3fdf55f 28 0x12b027d3a32394b383234012905280427141714165a0e5a0d03f417]⟩,⟨2,0x2cee036c8854a214,0x1210111100,[.raw 2 0x3f7755f 17 0x531052c0221022006180a0b013a020c04]⟩,⟨2,0x3486f20997139afe,0x1001210111000,[.raw 2 0x1f7757f 25 0xa380a370f350a2404210420021d0618040d1913013a020204]⟩,⟨2,0xf54fb3e712ec4d0,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,0x9d4df6637785d222,0x1001210101100,[.raw 2 0x1f7775f 19 0xa350532052d06180215020e140d013a020404]⟩,⟨2,0x1ce849fa77e71074,0x1001010100120,[.raw 2 0x1f777df 21 0x138020204053a05380537053506210220020d0a0f]⟩,⟨2,0x223411138071c028,0x110101010021,[.raw 2 0x35dddfd 29 0x13a02040405390a380a34053305300a2e0a2d0420021a081806162317]⟩,⟨2,0x627b6d185646b68a,0x110201010011,[.raw 2 0x35fddf5 19 0x13a0204040a350532052d06180215020e140d]⟩,⟨2,0x11a75f87209abf7c,0x1001010112001,[.raw 2 0x1f775fd 6 0x13702012d02]⟩,⟨2,0x11e44e03b939d262e,0x1001010200011,[.raw 2 0x1f77ff5 24 0x138020004012a012901280127012614214620141a01af11]⟩,⟨2,0x52de6d799cd7614e,0x110201000011,[.raw 2 0x35fdff5 22 0x13a02012a01290128012701261421141a461801af11]⟩,⟨2,0x357b436aa35f98e2,0x110101011120,[.raw 2 0x35ddd5f 19 0x538052d042102200218020d0a0d0138020004]⟩,⟨2,0xbaa517812d90a80,0x110101011121,[.raw 2 0x35ddd5d 20 0x12a01290128012701265a21141a01af0f013802]⟩,⟨2,0xb899ec95592ddc86,0x1211011000011,[.raw 2 0x1d75ff5 28 0x7d3a32394b383234012905280427141714165a0e5a0d03f417012b02]⟩,⟨2,0x1e3c6d600dfc731e,0x100101211100,[.raw 2 0x37ddd5f 27 0x5340a330a320a2f0a2d0a2410200619081823130138020a020006]⟩,⟨2,0x1843b84f3e58402a,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110138020004]⟩,⟨2,0xa6d0241e961fc20,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0201380204020006]⟩,⟨2,0xc7675ba24910ed4,0x1001010110021,[.raw 2 0x1f775fd 10 0x1380204020006012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5936.length) := [(0x40312c7630720097c,10,31),(0x5c69d09c85e9be8a,10,38),(0x5bc1bfcad2341a,10,40),(0x413346efd48791a8,12,15),(0xdc8900f5e874cddc,12,33),(0x21358eb04b135520,12,38),(0x1a4a9d99afc469f4,13,13),(0x1b0298f135602ee4,13,14),(0x97006281a97a3db4,13,23),(0x761dda321cd0bd6,13,40),(0x222129f93636730a,13,52),(0x2456eb831ea2e1bae,13,57),(0xcc7b6c6d5b19b900,14,14),(0x225e283a00b1eee0,14,15),(0x19fa3f02f5b9b9a0,14,20),(0x3b148b559767e57c,14,24),(0x1af504874411fcd0,14,31),(0x9c2c20cb9e411a4c,14,52),(0x242c1ca2187c713e2,14,53),(0x9d3b99a996e3026c,14,56),(0x17b79aa91fba34494,14,58),(0xada7168552f857da,15,52),(0x4b3c2cb85080163e,15,55),(0x172428fc165a638,17,24),(0x3e12f994163cf59c,18,32),(0xa135bfa45950f692,20,52),(0x7b5257edbd2f3c14,21,22),(0x5c798c62d739bb0,21,31),(0x8e9552ffbb861c62,21,49),(0xd4c4103a3e62599a,21,53),(0xa58507f83bf3e8ee,21,56),(0x41f0ab7a7fc65624,21,58),(0x52cc94e54542354,22,24),(0xbd91b59692d599f8,22,36),(0xbd0f0cf9ede91360,22,52),(0x300270767291a7e0,23,25),(0x2aff23b0d7d108f0,23,54),(0x1ec18d57a796e620,24,38),(0xfb8106ac0879300,24,39),(0x3a3c8142b9ce0128,24,40),(0x28bbb4ef78f00cc28,24,46),(0xa5dc6154e733c334,24,52),(0x47c869f072b23676,24,53),(0x20e94aafd0aeaf22,25,49),(0x10705e332d362b4a6,25,51),(0xc3cacf2347849ef0,25,57),(0x155c94a3641e991d4,25,58),(0xb17457b77a679918,26,52),(0x24b4ab79a34dd18,31,54),(0xe0a6111ea9a72a64,31,57),(0x1a08aac6473910194,32,32),(0x92426b7026b76282,32,50),(0xf8a3b9b9c63994a6,32,53),(0x1548f1b9bdf38862,32,56),(0xebb5f7c9e4e7983c,32,58),(0x1156e9fcb272e9ba,33,40),(0x5aca473cc14b36b4,33,46),(0x2233bbfa3832589f0,33,52),(0x183b2201098153e7a,33,56),(0x3eefb2a66d0fc9d34,33,58),(0x2c6be7d5e5390e3fc,36,57),(0x1e4e5dd0b7cc9bcc,38,45),(0xff7aa03ed709e62,38,52),(0x20253e39b35469a4,38,54),(0xea74770191aa447,40,54),(0x128b45c847fb62e0,40,55),(0x26c4c37d8a67d6b,41,55),(0xed316baaee7a2596,48,48),(0x64b3ef44f53d2a1,48,50),(0x13eb18456b8239ba8,51,51),(0xa42b2cd7ca59e4af,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t5936 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5936

namespace W113Vega13.C00.N5941
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5941
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5941.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2eaf8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x28462,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1fb65,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1b482,0x1001010200110,[.raw 2 0x1f77fd7 27 0x130020c04053505340531012814241e230821022002120a031e15]⟩,⟨2,0x48e34,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,32291,0x1101001010021,[.raw 2 0x177ddfd 12 0x1330201300224020a020308]⟩,⟨2,17938,0x110101011120,[.raw 2 0x35ddd5f 10 0x12d0204040131020c04]⟩,⟨2,28226,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13702012b02]⟩,⟨2,25172,0x1110101011021,[.raw 2 0x15ddd7d 12 0x1330224020a020308013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5941.length) := [(3076,0,0),(5879,0,1),(5917,0,2),(6565,0,3),(6268,0,4),(5744,0,5),(6192,0,6),(6273,0,7),(6332,0,8),(6094,0,9),(6413,0,10),(6316,0,11),(5950,0,12),(3303,1,1),(6236,1,2),(5270,1,3),(5503,1,4),(6085,1,5),(6117,1,6),(6122,1,7),(6047,1,8),(6561,1,9),(5374,1,10),(5727,1,11),(6343,1,12),(3166,2,2),(5947,2,3),(5711,2,4),(6105,2,5),(5847,2,6),(6554,2,7),(5947,2,8),(6185,2,9),(6016,2,10),(5931,2,11),(6251,2,12),(3681,3,3),(6728,3,4),(6324,3,5),(5870,3,6),(6232,3,7),(6000,3,8),(5399,3,9),(7117,3,10),(6546,3,11),(5861,3,12),(0x1f87a6,3,24),(0x1c305b,3,32),(0x2914da,3,45),(0xe2cb7,3,51),(0x279af7,3,53),(0x1aa630,3,54),(0x88b7f,3,55),(3132,4,4),(5720,4,5),(6504,4,6),(6043,4,7),(6572,4,8),(6304,4,9),(6591,4,10),(6408,4,11),(5932,4,12),(2685,5,5),(6162,5,6),(6763,5,7),(6577,5,8),(6533,5,9),(6285,5,10),(6118,5,11),(6082,5,12),(3267,6,6),(5453,6,7),(6101,6,8),(6107,6,9),(5899,6,10),(6204,6,11),(5948,6,12),(3067,7,7),(5616,7,8),(5524,7,9),(6204,7,10),(5895,7,11),(6209,7,12),(2891,8,8),(5738,8,9),(6048,8,10),(6169,8,11),(6063,8,12),(2960,9,9),(5544,9,10),(5891,9,11),(6157,9,12),(3463,10,10),(6451,10,11),(5895,10,12),(0x7ba9a,10,36),(77449,10,47),(0x2e461,10,54),(3151,11,11),(5918,11,12),(3091,12,12),(0x1a4b22,12,24),(0xdd2a6,12,36),(87049,12,45),(0x5ee1f,12,53),(0xecae1,12,55),(86649,13,13),(16665,13,47),(59106,13,49),(47638,13,51),(0x5d5b6,13,55),(0x36f25,13,56),(16858,14,49),(0x2b43f,20,55),(30332,21,53),(93109,22,45),(3791,22,48),(0x1bfb7e,24,35),(0x1c275,24,36),(16714,24,40),(0x4d746,24,45),(0x3dd52,24,49),(14410,24,50),(87642,24,52),(0x109935,24,53),(0x2ad88,24,55),(71957,24,56),(60969,31,53),(0x29f23,32,36),(30538,32,45),(0x5ae25,32,52),(0x1aa5f,32,53),(11814,33,40),(0x156ae5,35,36),(0x4824d,35,48),(0x25038,36,38),(0x51664,36,43),(0x2d27e,36,50),(0x208bc8,36,52),(0x236a28,36,53),(32118,38,49),(7462,38,52),(6266,38,56),(15780,40,47),(22448,40,50),(25566,40,55),(62802,40,56),(0x383c3,45,45),(0x93d93,45,50),(0x1d5b4,45,52),(0x9a52d,45,53),(0x9e3c0,45,56),(0xe306a,46,53),(0x261c2,46,55),(0x10e621,46,56),(67139,47,51),(0xfb3ee,47,52),(15698,48,52),(0xa7f81,49,54),(0xb49cd,49,55),(0x3b541,49,56),(0x55619,50,52),(0xf4180,50,53),(0x959e1,52,52),(0x4aaff,52,54),(0x1690ab,53,54),(0x6c78d,53,55),(0x224beb,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2ddc5,![1,0,1,-1,2,4,-1,-3,-3,-3,-1,0,0]),(1154,![14,4,6,-10,20,40,-12,-28,-28,-29,-8,-3,2]),(471,![25,-28,7,9,-40,21,6,-24,13,19,2,-17,10]),(2068,![13,-26,-6,40,17,0,-3,4,3,-16,31,15,-9]),(495,![9,-3,-29,-9,25,-12,39,-40,14,12,-10,13,-12])]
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
theorem conclusion : AffineWireTree.Solves t5941 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5941

namespace W113Vega13.C00.N5942
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5942
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5942.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x583403d6c6a48,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x65efc382c59a,0x100100211100,[.raw 2 0x37dfd5f 31 0x12b020f370a350534053305310f2e0a2d01281424142306190616140a281b]⟩,⟨2,0x17321211e72b4,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0xa4690bd8b6cc,0x1001010200110,[.raw 2 0x1f77fd7 27 0x130020c04053505340531012814241e230821022002120a031e15]⟩,⟨2,0xf740caca6a20,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x47803b2d25236,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x2297e4cf0e5ba,0x110101011120,[.raw 2 0x35ddd5f 10 0x12d0204040131020c04]⟩,⟨2,0x1c936a40c4948,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x1330201380136012b020a02030a]⟩,⟨2,0x88cd72c61676,0x1001010110021,[.raw 2 0x1f775fd 10 0x131020c020406012d02]⟩,⟨2,0x363bce030a52c,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x16e1f07346714,0x1001210110000,[.raw 2 0x1f775ff 10 0x138020404012d020004]⟩,⟨2,0x129962c8b801e,0x1001210111000,[.raw 2 0x1f7757f 25 0x1380204020306013701360135013401330132012d02240311]⟩,⟨2,0x2d12c8e74e642,0x110021000111,[.raw 2 0x35fdfd5 10 0x1360201380204020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5942.length) := [(0x246fda14369250,3,24),(0xf33ce9a99d79c,3,31),(0x3ce31fa19a0408,3,33),(0x3f77d34e4aa2e,3,38),(0x67fd0ec0ce9c,3,40),(0x84909329149e8,3,54),(0x1ec24958d613c0,3,55),(0x107cc7226929ce,6,52),(0x10484f4aa0ad10,10,24),(0xa810e03c2d444,10,31),(0x865ef7a732224,10,33),(0x655172cc6034c,12,22),(0x1ff3d512e7bbc,12,24),(0x270d38f85c944,12,26),(0xfcffac825c86,12,53),(0x2487bd93a7ce4,13,13),(0x2fd6e56552c8c,13,24),(0x5fd758aafc4e,13,40),(0xd41cfffa2563e,13,55),(0x9a285a28d3582,14,45),(0x14fc7501c622c,15,24),(0x2fcb956b01dfa,15,53),(0x288b96f31b18,16,24),(0x33605ee07706,16,53),(0x71f58c3fca232,17,53),(0x425b6e8fbc85c,22,24),(0x90efc7a7a75e,22,55),(0x540d3468013e4,23,52),(0xd7eef11ff410,24,45),(0xb0c086faab1ba,24,51),(0x139a0695524a88,24,56),(0x22997e6804a04,25,49),(0x1874a0347a632,25,51),(0x52541c2c549e,25,52),(0x134defa0090eac,26,35),(0xad968b69a337a,26,53),(0xf6cdf0a525e8,28,36),(0x1317822c46ae4,29,33),(0x22fb2a972d7a0,29,36),(0x16e67c8c3ddf0,29,51),(0x6389bf0f7556,29,55),(0xac55ecb589202,31,53),(0x29fc5fcc67db0,32,32),(0x10e12915a7cd50,32,36),(0x8261d3f941a08,32,43),(0x8bc97287f2cc,32,45),(0x91aa8931b5698,32,49),(0x9ad1068627e2c,32,52),(0x9b30d8d70ba82,32,53),(0x16e6c3b05728a,32,56),(0x44d9edca5776,33,40),(0x8732d9cc20642,33,45),(0x590eb886bcb78,33,51),(0xec06b0575f8a2,33,56),(0x1e0f6e87506c2,36,43),(0x357e2dea030e,36,52),(0x407446b9fae6,40,54),(0x30455c23696f5,44,54),(0x32f1edaf93a82,45,48),(0x1b9a821cb432b,45,52),(0x31f4a8e44bbe6,45,53),(0x77fdc54f7efd8,45,55),(0x3a082895c489c,46,48),(0x3e88bb97cfeb7,46,52),(0xc70de66327,46,53),(0x1336c87f046ff,47,47),(0x17837ca31ae4f,47,52),(0x90afefb38483f,47,56),(0x1377fafbf69d8,48,48),(0x2f345dbaad658,49,50),(0x1478d578fb29a0,49,55),(0x10e3e908b34c38,51,51),(0x5be6285ddfc1a,51,52),(0x778997d86047f,51,55),(0x27bbd5b19f4b,52,52),(0x25c81696339e2,53,54),(0x112927dc5074f2,53,55),(0x24d3bb42a28843,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t5942 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5942

namespace W113Vega13.C00.N5945
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5945
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5945.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x230498790cffed986dcbbe,0x1001010111200,[.raw 2 0x1f7757f 8 0x139020135020604]⟩,⟨2,0xca5b890e52b991cd805d8,0x110101000120,[.raw 2 0x35ddfdf 27 0x138020f37053305311424021d041a061904180816060d28032317]⟩,⟨2,0x76d7eae6f6540b41681246,0x110101001120,[.raw 2 0x35ddf5f 17 0x12d0205370535041902180216020d0a0d]⟩,⟨2,0x92d48902137f8fa03efd86,0x110201000110,[.raw 2 0x35fdfd7 17 0x1380205370535021804170216020d0a0d]⟩,⟨2,0x20791d7217c0d0096b5cc6,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x6a602eb7a64f27b20f08e0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x170ba0cd86482b97d8137e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x1546f9399e5e645ca3764e,0x210101000110,[.raw 2 0x3dddfd7 25 0x138020a3919370a32052f0128081a0216060e060d0a0c2315]⟩,⟨2,0x6b8f5aa23093eb02003ee,0x110101011120,[.raw 2 0x35ddd5f 27 0x14390a380a370534052e0f2d0a240c210214060d23150131020c04]⟩,⟨2,0x205699b686c450748b9fe4,0x100101211100,[.raw 2 0x37ddd5f 12 0x12b0206040131020c020a06]⟩,⟨2,0x77af7391448fba6dff490c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x139022404012c02]⟩,⟨2,0x23ebc062eb30113183d944,0x1001010111201,[.raw 2 0x1f7757d 8 0x139020004013802]⟩,⟨2,0x87108f095ab27f3d4d6c6,0x1001010200110,[.raw 2 0x1f77fd7 32 0x130020c0423370a35193414320f2e0528322464232e21021904160815018219]⟩,⟨2,0xd63b54a832db57022bd4c,0x1010100120,[.raw 2 0x3f777df 12 0x1300201330224020a020308]⟩,⟨2,0x195428296d2c456e26497a,0x1010101120,[.raw 2 0x3f7775f 14 0x1390131012d0601330224020a06]⟩,⟨2,0xc5102f5e3f7f13ce5a72c,0x1110101010021,[.raw 2 0x15dddfd 14 0x1330224020a0601390131012d06]⟩,⟨2,0xb03a26159f92f52eab370,0x1110101011021,[.raw 2 0x15ddd7d 12 0x1330224020a020308013002]⟩,⟨2,0x21fd7c629ba946528e2872,0x110100210100,[.raw 2 0x35dfddf 20 0x1390137013601350134020c0c012e0203020006]⟩,⟨2,0xcd296b2b7e696f62c1394,0x1010110021,[.raw 2 0x3f775fd 10 0x131020404012d020c04]⟩,⟨2,0x166504d13a085bd4cf812c,0x1010111021,[.raw 2 0x3f7757d 29 0xf390a3705341e310a240821021902180216060d28031e170138020c04]⟩,⟨2,0x6b8dcaedee34469f22f7e4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x5187079c07fffe46f355c,0x1100101011021,[.raw 2 0x17ddd7d 12 0x13302240203060130020a04]⟩,⟨2,0x1df654a5be1477e7e93de8,0x110101210001,[.raw 2 0x35dddfd 20 0x13701360134020c02000a01390131012d020c08]⟩,⟨2,0x81c74b92009803e222592,0x1110101210001,[.raw 2 0x15dddfd 18 0x13701360134040c02000a01390131012d06]⟩,⟨2,0x48de4b0c12cd920434f4a,0x111021000011,[.raw 2 0x357dff5 8 0x12c020139022404]⟩,⟨2,0x4739dc68b13d1f72748722,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x12743fb8e717a820dd8b1e,0x1001010200111,[.raw 2 0x1f77fd5 25 0x53505320530041902180216020e0a0c0f110137020a020606]⟩,⟨2,0x1244c0520d4f6f7b01f29c,0x1201100111000,[.raw 2 0x1f5f57f 10 0x137020c020906013602]⟩,⟨2,0x43285be7d86b9635fb2c0,0x111201000011,[.raw 2 0x357dff5 16 0x1350134012f020c02030a0139022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5945.length) := [(0x34a742ed12a30fea3edd28,3,38),(0x9a1bbad70b58b3e8a3c940,10,33),(0x1688aae7965ddae68417528,12,24),(0x6d1fefa20f604d4722d288,12,26),(0x387a97083222c4f5a4c95bc,12,33),(0xb18556d602311e01958ec,12,38),(0x7e76f69814a00f45eaef6a,13,51),(0x1014ec73f79f94a5ed9b4e,14,40),(0xe5e05f32cdcc645cd2a06,15,53),(0x1909559e4579192b46dff16,16,57),(0x1366cc46a7de4d2540ccf4,17,55),(0x122c8f86b84b3d9bd4c6b3c,18,57),(0x4290bc07c97860bbadc088,19,57),(0x1244fc5a4a0d87e3ad73be0,20,57),(0x98f16b81738a898f43b8ac,21,49),(0x80c033ef0b9f640599b0e2,21,53),(0x42c7ac25ccf688dece316c,21,55),(0x12e8ec77b0e7edb245ec58,21,56),(0x6bc5cc00743674c5da22c,22,22),(0xba5385e9ea48c4d1917ac,22,24),(0x23b89545b56b1d59c19474,22,33),(0xed4b70b9e2e44f689d3cc,22,53),(0x1415dbb06f8f6e4e092b6a4,22,54),(0xb4949168a7f2a6019f59c2,22,57),(0x5fecb857600b5d951ae4a,23,40),(0x10b2d405bb2772c32416e02,23,52),(0x17b076fa428fd8ca40f1ac,24,40),(0x13a3651b0182a7120778b38,24,50),(0x25539af14925934b15dc5c,24,53),(0x14d7637feca3537a177a,25,46),(0x4ef40c9d6d0db9b683a072,25,51),(0x6b6ba335d50547dcdb68e4,25,52),(0x50858708eac443c7c633cc,25,55),(0x6b7ff668e93ba2e9e743a,31,40),(0x21323a5a443822151dc964a,31,45),(0xaa19448dadf4a8b0c97372,31,53),(0x10af0cce9c4d3941e62336c,32,36),(0x9247459a036d8690624648,32,49),(0x12e2f3d81bec959515c590e,32,52),(0x302708ee9a71ca9bf07dcba,32,55),(0x127a6eb12bacd1da971888,33,40),(0xdd0a5f8f9f6c93b074eb00,33,53),(0x1b40285ac0a6a72a25d35b8,33,55),(0x1befa92f209bb3c169da29,38,53),(0x1174f64e8157776abc1184,39,52),(0x2f7ce719546372d027beb8,39,56),(0x1da59ced3407553de5e1c,40,40),(0x11768de3d3d37907aa9b2,40,47),(0x3513945132b3d1950d4b9,40,52),(0x1eef481183968cfb49b470,40,54),(0x9b2c638a426f0d48efee0,40,57),(0x1a6a8261eec1c3a5cce20,42,52),(0x14fdd56938a4296dab4b3f,42,53),(0x19e4c7c226575f44ff449e,46,48),(0x120115a090e8620ea0cf3a7,47,47),(0x1fc710df1ae6c9811f553b,49,50),(0x1acf85bf134ea986cb231d6,49,57),(0x77f20f0d234cfe9840a0fa,50,50),(0x177e50b8e63ffdb14bb2024,50,53),(0xe45b6401a660f18198589e,51,51),(0xc5a70894738f477b157447,51,55),(0x347787cd21140d5a2c3a60,52,52),(0xc482137e875ad99c946386,55,57)]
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
theorem conclusion : AffineWireTree.Solves t5945 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5945

namespace W113Vega13.C00.N5946
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5946
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5946.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x20501f57a40b64,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x23c7a15c847c70,0x100101211100,[.raw 2 0x37ddd5f 12 0x12b0206040131020c020a06]⟩,⟨2,0x33728ff2a6bdd8,0x110101001120,[.raw 2 0x35ddf5f 17 0x12d0205370535041902180216020d0a0d]⟩,⟨2,0x3c0d1d7bd2af1c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013902]⟩,⟨2,0xb3d3aba5479ec,0x110101010120,[.raw 2 0x35ddddf 12 0x1380204040131020c020306]⟩,⟨2,0x24c415dcf9e248,0x110101010021,[.raw 2 0x35dddfd 25 0x5390537053505340a2404210219040d14110130020c020306]⟩,⟨2,0xf1b1e4c194e0,0x1210110100,[.raw 2 0x3f775df 23 0x137033601350234013301310218030f0139020c020306]⟩,⟨2,0x10145bf3b79a1c,0x1001210110100,[.raw 2 0x1f775df 23 0x53705360535053402190618020e0a0c0a110139020304]⟩,⟨2,0x15de2d489c694c,0x110100211100,[.raw 2 0x35dfd5f 30 0x5370535042002180216020d0a0d053905320a2e041902170216020e140f]⟩,⟨2,0xee11cefee0888,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110131020c04]⟩,⟨2,0x6e8de5cbe17a4,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5350a22021802160415020d0f0d0137020604]⟩,⟨2,0x6e6294ae67054,0x1001010110021,[.raw 2 0x1f775fd 17 0x5370535041902180216020d0a0d012d02]⟩,⟨2,0x27f16b87c08a0,0x110101210100,[.raw 2 0x35ddddf 27 0x537053605350534042002190218020e0a0c0a130131020c020306]⟩,⟨2,0x479b32ee7cdfe8,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x5ca7be3ffb990,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0xecc14e76725b4,0x1201100111000,[.raw 2 0x1f5f57f 10 0x137020c020906013602]⟩,⟨2,0x4cd850fd621ec,0x210011000111,[.raw 2 0x3df5fd5 10 0x136020137020c020906]⟩,⟨2,0x11e6bdf3ba3194,0x1210011000111,[.raw 2 0x1df5fd5 10 0x136020c040137020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5946.length) := [(0x3e8aebf25257c,3,38),(0x38fa23e9d5dc0,3,39),(0x3744cf80956ffc,6,53),(0x21ae2675420e30,10,23),(0xd77fb941aa00a8,10,31),(0x7aab186d2c4d58,10,33),(0x33e0d1c8e0c550,12,22),(0x16b9e1ae8aae750,12,24),(0xc53558b5ac90c8,12,26),(0x7aae8ffb930df0,12,32),(0x99ea116c911610,12,33),(0x8332b6551fdfe4,12,53),(0x1d1097f05e0510,13,13),(0x3fd4075355af0,13,24),(0x758e12c4ea154,13,40),(0xb9a81c8a9d810,14,14),(0x7a10c2f130f028,14,24),(0x33204413488f0,14,31),(0x4c9717e501c08,14,40),(0xb5004feefc7fbc,14,45),(0xfd283ab28c24,14,47),(0x7962aabc123098,14,56),(0x20e50aadab2c60,14,57),(0x25f053cbeba6a8,15,22),(0x121ce95e3e1358,16,24),(0x7f1bba489e288,18,32),(0x28e3f9991a1108,21,53),(0x36c5c03a6119e8,21,55),(0x7953ceb31dc78,22,22),(0x29a1247e069988,22,26),(0x3c42c3947060a8,22,35),(0x596ca82d2b0638,22,54),(0x3e3d55c2026d5c,23,52),(0x572baf352eef4,24,39),(0x95b849823a608,24,40),(0x1818a93579179c,24,51),(0xc6eb7c6bd7a128,24,55),(0x6137a176f34340,24,57),(0x9ba9eab3142fec,25,51),(0x6cc4b6e882a9da,25,52),(0x1582186b24cf78,25,53),(0x3bb513d155c3c,29,52),(0x41ba7dcbfc748,32,32),(0x510c40de7c7910,32,45),(0x3d2febc323c2bc,32,50),(0x19ba4df6f61838,32,52),(0xacdb70eecd16c,32,53),(0x158ef9cfe3270f0,32,55),(0xe4a6661b348688,32,57),(0x22022bcf18b39c,33,36),(0x6aabe65ab4a32,33,40),(0x67358023bdd5ea,33,45),(0x240097fa53a64,33,46),(0x148c2d14ad59512,33,55),(0x199ab7d8318514,33,56),(0x10b4c47ad349250,33,57),(0x5906d81d5e27c0,35,50),(0x15c78636f2f8c,38,51),(0x1af1b85dce71c,40,51),(0x1af1b85dce71c,40,54),(0x4a034284489f3b,45,52),(0x4c641083baf2bd,46,52),(0x179a5f56e789e0,47,52),(0x100cd343df1c440,51,51),(0x12bf5103e3afdfc,51,55),(0xcaa2cba26e4034,52,52),(0x70a2d067f81ec0,52,55),(0x532035d027f6e,52,56),(0x8b29f072eca14a,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5946 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5946

namespace W113Vega13.C00.N5947
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5947
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5947.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2a828d4f6fc8868,0x110101011120,[.raw 2 0x35ddd5f 12 0x12d02040401380135012e06]⟩,⟨2,0x9481c6fb40f31b0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x185cdce56cdff40,0x110101002110,[.raw 2 0x35ddfd7 6 0x12d02013802]⟩,⟨2,0xbbb47308c83e80,0x110100211100,[.raw 2 0x35dfd5f 19 0x5370535042002180216020d0a0d012e020004]⟩,⟨2,0x48a7b8e1baa7ea0,0x110101001120,[.raw 2 0x35ddf5f 17 0x12d0205370535041902180216020d0a0d]⟩,⟨2,0xbf05d6c2902c30,0x110201001110,[.raw 2 0x35fdf57 23 0x12d020f38053705350a34053305311e240418060e0f13]⟩,⟨2,0x5f536a85360e9d8,0x1001010111002,[.raw 2 0x1f7757f 8 0x138020135020604]⟩,⟨2,0x253075fef7be9f8,0x1001010112001,[.raw 2 0x1f775fd 6 0x13802012d02]⟩,⟨2,0x15b9cf51fdcb640,0x210011000111,[.raw 2 0x3df5fd5 10 0x136020137020c020906]⟩,⟨2,0xaa7f2a05b00640,0x1210011000111,[.raw 2 0x1df5fd5 10 0x136020c040137020904]⟩,⟨2,0x3558505e7947238,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x16d1dc07132b7d0,0x1101001010021,[.raw 2 0x177ddfd 14 0x1330201380130012d0224020a0a]⟩,⟨2,0x93bcdc72b3d9c8,0x1201100111000,[.raw 2 0x1f5f57f 10 0x137020c020906013602]⟩,⟨2,0x4a5019821cbf70,0x1110101010021,[.raw 2 0x15dddfd 14 0x1330224020a0601380130012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5947.length) := [(0x39b12825f2688ac8,3,54),(0xa414a68a5f8c818,4,52),(0x2badafcb747135b8,4,56),(0x1b0e40fb904c4938,6,51),(0x19a14e646d691f60,6,55),(0x3082c4aa9c527bf0,10,12),(0x1b3d20ce5342e10,10,22),(0x26e9c4b71db5f7d0,10,23),(0x7556b2e52dff35c0,10,45),(0x2f5ad7d59810ae8,10,53),(0x95fbbcb704c0530,12,13),(0x28a50c618781c0e6,12,24),(0x399defd1bba31750,12,33),(0x36c61a4207146800,12,45),(0x44302de90cbe4488,12,48),(0xc0c7cdea95ec398,12,51),(0x22af2d512886178,12,53),(0x29b6f4d358257f50,12,55),(0x9715a38caaa6310,13,14),(0x15f4cfe66b9a930,13,23),(0x10ffa7ca80f9da28,13,45),(0x38a8e0bfdf9f4f0,13,51),(0x1d44cdea3dbb8d0,13,52),(0x18c12bf673dcd538,13,56),(0x12b761e81870a90,14,29),(0x2339952cafaefb0,14,33),(0x1448460de78a39e0,14,36),(0x18a69a6655cab678,14,53),(0x35e583038944d62,18,24),(0x54d7f4ee6be850,22,22),(0x6206206584a4e3c,22,24),(0x922522a847eaaf0,22,32),(0x27d76276b3a9868,22,56),(0x6c6d4675d4bc5a,24,32),(0x112a5728235495f6,24,35),(0x7c1c63e2121f7a,24,39),(0xecbe1d305886d3,24,40),(0x23028307aecdefc5,24,45),(0x15bc20e08924eb7,24,46),(0xb0ef877641f01f6,24,50),(0x1063a36eedeea5e3,24,52),(0x16fa222577931cee,24,53),(0x10e056ea9635d0e,24,55),(0xc263599944acfc8,26,56),(0x3d54df52c2e20f0,32,36),(0xcede57376065b98,32,46),(0x66778cbf7aa4610,32,49),(0x86f86f8e8470c40,32,52),(0x8860c2b4e3b38a0,32,53),(0x21ccd8051fb660a8,32,55),(0x1150ff1cc7f97b68,32,56),(0x126ec1e8137670,33,38),(0x20335e1ae93450,33,40),(0x15e88f6e9724a7a0,33,45),(0x1ffa8683d54f0c0,33,51),(0xb1f351e07dacfd0,33,52),(0xccb2cbb2215cd18,33,53),(0x294d4151e5298058,33,55),(0xb117a21337af108,36,45),(0x5af6c9c30125410,36,51),(0x1e9f9684513e7ab8,36,52),(0xf4b892a5b2a3de8,45,45),(0x103ca6d62e93b2d0,45,52),(0x41c1323bc0816830,45,54),(0x89c21ef3b9bdac,46,48),(0x16c68c2d453cf9fc,48,48),(0x69fae349e083f78,48,56),(0x2f4446294dbf3e40,51,52),(0x1d792662a9722c70,52,52),(0xe177630d0e7a724,52,53),(0x33da3e0b8ee1cb94,52,54),(0x81eba6c37b70bf4,52,55),(0x2b8281af6813b748,53,54),(0x21e512a056d6977c,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x36f0ed498e9e6a0,![2,-3,0,0,-1,-3,3,4,2,1,0,-1,-1]),(0x97b0397e0bbd0,![4,9,-2,-24,24,-12,12,-28,9,15,-40,3,1]),(0xef2abd71e6b790,![4,0,4,-3,0,0,-3,0,-1,2,2,-2,1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5947 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5947

namespace W113Vega13.C00.N5948
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5948
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5948.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x34a14558,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1dbd6740,0x110101011120,[.raw 2 0x35ddd5f 10 0x12d0204040131020c04]⟩,⟨2,0x8021d88,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x4aec00,0x1002100111000,[.raw 2 0x1fdf57f 17 0x136020531052c022102200218040e0a0d]⟩,⟨2,0xad3e8c0,0x110201000111,[.raw 2 0x35fdfd5 10 0x1350206040136020704]⟩,⟨2,0x1e8669d8,0x1001210111000,[.raw 2 0x1f7757f 10 0x1360207040135020604]⟩,⟨2,0x11fd4bc8,0x1001010110021,[.raw 2 0x1f775fd 19 0x53605350531021a0419020f020d0f0f012d02]⟩,⟨2,0x62c8430,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x35409e0,0x1001011200011,[.raw 2 0x1f75ff5 10 0x12e020004012b020a04]⟩,⟨2,0x13ad8ed8,0x112011000011,[.raw 2 0x35f5ff5 8 0x12c020136020204]⟩,⟨2,0x45cee88,0x1201011000011,[.raw 2 0x1f75ff5 10 0x12f020c04012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5948.length) := [(0x42c8cd40,2,48),(0x117d85d98,2,49),(0x183b74790,2,53),(0x153501ed8,2,54),(0x7fdf8c00,3,13),(0x6ca02460,3,14),(0x7b108440,3,15),(0xa6c449c8,3,24),(0xecd3b2a0,3,33),(0xe84dd940,3,36),(0x5f1ee10,4,40),(0x61333978,4,50),(0xd654be70,4,54),(0x10284be50,10,31),(0x2ed3800,12,26),(0x2d1a0220,12,33),(0x2157e010,13,13),(0xec2700,13,32),(0x1a19b80,13,40),(0x63da6638,13,54),(0xd186f70,14,14),(0xfff299a,14,24),(0x246c3418,14,45),(0x45bfb68,14,46),(0x127ab05e,15,24),(0x17721782,22,24),(0xb78ccc,24,38),(0x405c66,24,39),(0x3196b91,24,40),(0x6d928aac,24,46),(0x143d2b4c,24,47),(0x26600f79,24,50),(0x78179184,24,54),(0xdd7bda8,25,47),(0x3943790,25,49),(0x260fbc18,25,51),(0x33e779c0,25,52),(0x23434860,25,53),(0x4dc00358,25,54),(0x52c57400,26,35),(0x53ce8ab2,26,36),(0xe9c1860,29,32),(0x291688b0,32,32),(0xdc6ee10,32,33),(0x92a98552,32,36),(0x319dc840,32,49),(0xd264b18,32,51),(0xd264b18,32,52),(0x1a3644e8,32,53),(0x8851e360,32,54),(0x8704917e,33,36),(0xf0adf70,33,45),(0x4019bc30,33,47),(0xf0adf70,33,50),(0x321dc388,33,51),(0x5b495dd0,33,54),(0x1f112d2f0,35,35),(0x103978836,35,36)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5948 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5948

namespace W113Vega13.C00.N5950
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5950
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5950.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x453a3,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,33526,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,0x23fde,0x1001010100120,[.raw 2 0x1f777df 14 0x130020c0401360224020a020308]⟩,⟨2,14617,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,0x2474e,0x1001010101120,[.raw 2 0x1f7775f 14 0x130020c02030601360224020a06]⟩,⟨2,11823,0x110101010021,[.raw 2 0x35dddfd 14 0x1360224020a060130020c020306]⟩,⟨2,0x1c95f,0x110101011021,[.raw 2 0x35ddd7d 14 0x1360224020a0203080130020c04]⟩,⟨2,55322,0x1001010110021,[.raw 2 0x1f775fd 10 0x131020c020406012d02]⟩,⟨2,0x21df9,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,48577,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5950.length) := [(3154,0,0),(6134,0,1),(5694,0,2),(5456,0,3),(5690,0,4),(4990,0,5),(5671,0,6),(5716,0,7),(6243,0,8),(5416,0,9),(6346,0,10),(5916,0,11),(6194,0,12),(0x50744,0,13),(99943,0,15),(0x758fb,0,48),(3093,1,1),(6372,1,2),(7243,1,3),(4714,1,4),(5073,1,5),(5381,1,6),(6011,1,7),(5356,1,8),(5156,1,9),(6326,1,10),(6513,1,11),(5901,1,12),(3055,2,2),(5316,2,3),(4906,2,4),(3847,2,5),(6373,2,6),(5842,2,7),(6805,2,8),(6241,2,9),(5995,2,10),(6152,2,11),(5638,2,12),(0x624c49,2,36),(0x1d2ef,2,50),(2599,3,3),(5331,3,4),(3375,3,5),(6899,3,6),(5352,3,7),(5920,3,8),(6700,3,9),(5379,3,10),(6317,3,11),(7071,3,12),(0x1232bc,3,24),(3208,4,4),(6808,4,5),(5922,4,6),(5700,4,7),(5036,4,8),(6083,4,9),(5602,4,10),(5677,4,11),(5627,4,12),(0x24554,4,50),(2403,5,5),(7199,5,6),(5893,5,7),(7067,5,8),(8245,5,9),(6294,5,10),(4735,5,11),(5441,5,12),(2427,6,6),(5386,6,7),(5002,6,8),(4386,6,9),(4907,6,10),(5820,6,11),(5210,6,12),(2900,7,7),(5749,7,8),(5482,7,9),(6127,7,10),(5262,7,11),(6011,7,12),(2352,8,8),(4686,8,9),(4706,8,10),(6050,8,11),(5486,8,12),(2094,9,9),(5672,9,10),(5044,9,11),(5379,9,12),(2254,10,10),(5114,10,11),(6322,10,12),(0x2fab3,10,23),(0x1f17d,10,24),(61993,10,31),(0x565819,10,36),(0xe59bd,10,47),(0x2501a,10,50),(0x95010,10,53),(3198,11,11),(5922,11,12),(3134,12,12),(0x12bafd,12,14),(0x1eb4b8,12,24),(0x46ea8,12,31),(0x668c4,12,32),(0x3efc5,12,33),(15661,12,43),(0x2a784,12,53),(37947,13,23),(702,13,40),(13723,13,52),(0x1924f,14,14),(53479,14,23),(16740,14,36),(181,14,40),(0x360ce,14,45),(42569,14,47),(0x953cf,14,49),(19264,14,52),(32702,15,22),(36664,15,52),(16271,22,32),(20795,22,36),(4214,22,38),(0x21b2bf,24,35),(0x161981,24,36),(30059,24,40),(0x4f62b,24,45),(0x6a082,24,46),(0xa1428,24,49),(0x5d122,24,50),(0x3a8b1,24,52),(0x48899,29,53),(38767,31,52),(68168,32,36),(33730,32,49),(0x4125f,32,50),(12782,32,52),(20707,33,40),(59928,33,49),(63107,33,50),(0x62f13,34,53),(691,36,45),(0xbb3bc,36,50),(0x5cea8,36,52),(0x102297,36,54),(2037,40,53),(10977,40,54),(0x1d486,43,53),(0x4846f,47,52),(0x3ced4,48,50),(39607,50,53),(39142,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x605e2,![0,0,1,-1,-1,4,0,-2,-2,-1,-1,-1,-1]),(41,![14,-14,-19,-40,23,3,4,4,14,11,1,-10,-9]),(601,![15,2,-10,4,21,-6,5,-25,4,-13,-40,19,29]),(1318,![26,5,-15,-1,-7,7,-17,25,-33,19,6,-11,40]),(748,![6,15,-17,-24,21,-40,15,-1,29,20,-11,-6,2]),(229,![29,21,40,-8,-40,-27,-11,13,13,-19,3,12,12]),(635,![20,2,-8,-21,-11,12,-7,23,-40,33,-33,-12,33]),(806,![16,0,-32,-6,40,-4,-6,-2,-6,-3,-17,5,0]),(467,![18,1,21,40,-1,28,-34,5,-24,-34,-20,0,-5]),(1750,![13,21,4,21,0,-40,5,-9,14,-20,11,27,-8]),(107,![14,-20,-18,21,-10,-34,15,26,12,33,40,17,-22]),(31221,![1,-1,-3,-4,4,-1,0,-1,1,2,-1,0,0]),(1022,![11,-5,-35,-40,38,-10,3,-13,14,22,-13,-1,2]),(59,![19,22,-15,35,20,-24,-7,17,-29,5,-22,5,40]),(75,![22,18,15,-40,-29,-17,8,5,-10,-1,10,13,20])]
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
theorem conclusion : AffineWireTree.Solves t5950 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5950

namespace W113Vega13.C00.N5952
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5952.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1a41e,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201360133012c06]⟩,⟨2,37475,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360133012b06012c02]⟩,⟨2,29706,0x100100211100,[.raw 2 0x37dfd5f 10 0x12b02012e020a020006]⟩,⟨2,95003,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13601330130060534053201281e2428230821021d021c0a032313]⟩,⟨2,13686,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,78594,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13702012c022404]⟩,⟨2,59733,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602013302]⟩,⟨2,86078,0x2101001010011,[.raw 2 0x377ddf5 6 0x13302013602]⟩,⟨2,0x220e7,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,55832,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1360133012c06012b02]⟩,⟨2,75210,0x1001010110021,[.raw 2 0x1f775fd 12 0x13601330131020408012d02]⟩,⟨2,69728,0x1010101120,[.raw 2 0x3f7775f 12 0x13002030401330224020a06]⟩,⟨2,0x1f9c3,0x110101001120,[.raw 2 0x35ddf5f 12 0x12d02013601330131020408]⟩,⟨2,22435,0x1110101011021,[.raw 2 0x15ddd7d 12 0x1330224020a020308013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5952.length) := [(5932,0,0),(11080,0,1),(11900,0,2),(11682,0,3),(11593,0,4),(12128,0,5),(11799,0,6),(12347,0,7),(12198,0,8),(11314,0,9),(12671,0,10),(11580,0,11),(12503,0,12),(66613,0,40),(6200,1,1),(12176,1,2),(12024,1,3),(11433,1,4),(11714,1,5),(11459,1,6),(11879,1,7),(12338,1,8),(11770,1,9),(11929,1,10),(11310,1,11),(11505,1,12),(5842,2,2),(11900,2,3),(11983,2,4),(11635,2,5),(11923,2,6),(11451,2,7),(11521,2,8),(12208,2,9),(11213,2,10),(12064,2,11),(11390,2,12),(0x372931,2,49),(0x30f4d0,2,51),(5937,3,3),(11869,3,4),(11765,3,5),(11709,3,6),(11745,3,7),(11809,3,8),(11812,3,9),(11685,3,10),(11740,3,11),(11664,3,12),(0x3361a,3,14),(0xd0452,3,24),(72474,3,32),(0x5ce79,3,47),(0x747b6,3,52),(0x948d1,3,55),(6346,4,4),(12066,4,5),(11046,4,6),(12044,4,7),(12024,4,8),(11087,4,9),(12290,4,10),(11503,4,11),(12225,4,12),(0x1b621,4,50),(5901,5,5),(11939,5,6),(11710,5,7),(11482,5,8),(11961,5,9),(11617,5,10),(12090,5,11),(11796,5,12),(6052,6,6),(12208,6,7),(12191,6,8),(11699,6,9),(12430,6,10),(11617,6,11),(12164,6,12),(0x4a308,6,49),(5737,7,7),(11238,7,8),(12299,7,9),(11228,7,10),(12357,7,11),(11624,7,12),(5578,8,8),(12511,8,9),(10831,8,10),(12374,8,11),(11257,8,12),(5726,9,9),(12569,9,10),(11196,9,11),(12093,9,12),(5388,10,10),(12705,10,11),(11484,10,12),(0x16a644,10,50),(0x1779e9,10,53),(5677,11,11),(12401,11,12),(5939,12,12),(84753,12,24),(0x9b011,12,33),(0xe8d86,12,36),(0x167375,12,48),(0x2a4eb7,12,55),(136,14,40),(0x312ea,14,45),(30141,14,47),(0x2074d,14,49),(0x4a568,14,54),(0x1b023,15,50),(42516,15,54),(48463,21,49),(0x3df83,24,35),(0x3a0dc,24,36),(0x427f1,24,45),(72879,24,49),(43406,24,50),(0x410f4,24,52),(0xa437b,24,54),(70791,25,51),(18931,29,45),(0x1bf1c,29,53),(9020,33,40),(0x62473,33,45),(0x7d096,33,50),(0x1b6f7,33,52),(0x12cb3b,33,54),(0x20e583,35,55),(0x92554,36,45),(0x2714ce,36,50),(0x34c3f3,36,51),(0x252fbc,36,52),(0x336fae,36,55),(11354,40,53),(22744,40,55),(0xf87a7,43,50),(0x89c10,43,52),(0x1128dd,43,53),(0x2c177,43,55),(0x5ea64,45,45),(0xb7bfa,45,47),(0x28491,45,48),(23607,47,47),(0xacc75,48,49),(0xbdfb4,48,50),(0x128964,48,54),(25720,49,50),(0x3f3eb,49,52),(0xcca4d,49,53),(0x23710,49,54),(73267,50,54),(0x4b31f,51,51),(0x4786e,51,52),(0x18f593,51,55),(0x8c299,52,52),(0x5f83b,52,55),(47383,53,55),(0x12e3e5,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(32462,![1,-2,-1,4,0,-3,-2,2,1,3,3,1,-2]),(36086,![1,-1,0,-1,-4,0,3,1,0,1,1,1,0]),(1565,![13,-10,-2,-8,-40,0,30,6,1,12,7,6,5]),(220,![27,-40,-13,-8,26,13,2,7,-13,-14,12,14,27]),(565,![23,12,-18,-1,17,-10,17,-24,-32,28,-40,29,-19])]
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
theorem conclusion : AffineWireTree.Solves t5952 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5952

namespace W113Vega13.C00.N5953
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5953.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1f4f0f5a795bda,0x200100111100,[.raw 2 0x3fdf55f 10 0x12b0201360133012c06]⟩,⟨2,0x10eccb07a93b50,0x1001010100120,[.raw 2 0x1f777df 14 0x136013301300601370204020306]⟩,⟨2,0x1648d312b7c50c,0x110101010021,[.raw 2 0x35dddfd 14 0x137020404013601330130020308]⟩,⟨2,0x49ff8d037c52c,0x110100211100,[.raw 2 0x35dfd5f 21 0x12b020a04053705320a2e041902170216020e140f]⟩,⟨2,0x2588de4a0cb42c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x67db9453d4ca8,0x110101011021,[.raw 2 0x35ddd7d 14 0x137020402030601360133013006]⟩,⟨2,0x185f6cd27cd38a,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1360133012c06012b02]⟩,⟨2,0x5089df0c7afa6,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602013302]⟩,⟨2,0x86bf5215c60e,0x101201010011,[.raw 2 0x377ddf5 25 0xa370a3305300a2f052b0421061d0618021702131e15013602]⟩,⟨2,0x6bf100e926e3e,0x2101001010011,[.raw 2 0x377ddf5 6 0x13302013602]⟩,⟨2,0xaec4e2034dfa4,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x133020136012c012b06]⟩,⟨2,0x21796182e8b74,0x1001010110021,[.raw 2 0x1f775fd 12 0x13601330131020408012d02]⟩,⟨2,0xc7ea673bc3b40,0x110101001120,[.raw 2 0x35ddf5f 12 0x12d02013601330131020408]⟩,⟨2,0x35ea309f9915c,0x1010120111100,[.raw 2 0x1ddf55f 8 0x136020404012f02]⟩,⟨2,0x6620d2776a042,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x2178f89e83aa0,0x1001011200011,[.raw 2 0x1f75ff5 21 0x53705320a2e041902170216020e140f012b020a04]⟩,⟨2,0x34fb3fc5ab92,0x1011011200011,[.raw 2 0x1d75ff5 28 0x643719361934192e032802270a20321932161e15140d01fa17012b02]⟩,⟨2,0x84e02126423e,0x101021000011,[.raw 2 0x377dff5 8 0x12f020136020404]⟩,⟨2,0x46eee668b1a4c,0x110101211000,[.raw 2 0x35ddd7f 18 0x1370135012b020a08013601330130020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5953.length) := [(0x854e0314aec514,3,13),(0xd9357473ebef0,3,15),(0x5f7931ccdb32e8,3,31),(0x1305562a1d5db0,12,26),(0x763e13fac3d56c,12,33),(0x2780b456ac1a4,13,23),(0x957388f729a0c,13,24),(0x4365755b7933c,13,40),(0x20a3003b3579c,13,51),(0x17547f8c2b9e64,13,53),(0x7985efe55fee0,14,14),(0x1b0525821c9338,14,22),(0x8bf5c6168dc6c,14,25),(0x15005ff486291e,14,46),(0x4bf6edfd802162,14,47),(0xb1c78117672e8,14,49),(0x37590d60cdfac0,14,51),(0x8514d9ffc0a3e6,14,54),(0x265a122f5acdb6,14,55),(0x55c528881088a,15,50),(0x227810d2e1ab36,20,53),(0x2460d8e6cd8a72,21,48),(0x64ee8aaaa5c73c,22,36),(0x2933d937d3ac26,22,53),(0x3b4c5e4aa0633a,22,54),(0x17ba8553e033a,24,38),(0x7af5b7190fde,24,39),(0x5a55e7f8cfcdc,24,40),(0x276d84e52a1058,24,46),(0x837cff2f66f7cc,24,51),(0x82cd20ea4f63ba,24,54),(0x3da3344828dc8e,24,55),(0x45a52e9d170f00,25,50),(0x364be62a44f7c2,25,51),(0x2b868e32ff2932,25,52),(0x3d55377b2e3980,26,35),(0x3c394a236fa152,26,50),(0x1bafcdb292e67c,26,51),(0x2c1d9739e2bef8,26,53),(0x513b736b29624,28,36),(0x98a199de82322,29,47),(0xeeb396a35c97c,29,55),(0x8849c0102a0ec,32,32),(0x48950d2c76d3e4,32,36),(0x237db3ffad4a04,32,43),(0x6fc8d9393ae7a6,32,50),(0x18278b52136ec0,32,51),(0x349a0fb5852940,32,53),(0x8e4c4d669ec03a,32,55),(0x43b3e666d98d4,33,40),(0x2e84401bad9f54,33,45),(0x1e5f37ff64e3e4,33,54),(0x63326add673706,33,55),(0x1b91447bdcf4bc,35,50),(0x7ec8912633172a,36,52),(0x2fa1e97b5d387,38,53),(0x93c0c3cb44a0,40,52),(0x4ffe7f5497ed67,43,54),(0x3b22ddc406f9c8,45,48),(0x167662faf28f2f,46,48),(0x350201385c30bc,47,52),(0x6a8cbe32dc13,47,55),(0x519940bef988f7,48,50),(0x3946e4151d14e1,48,53),(0x4cdb4143208891,48,54),(0x1e554efb5d76,50,52),(0x47a7f65753c8a1,50,54),(0x8889d09294eb82,51,51),(0x65a6660c7ba8d,51,53),(0x4c51451988f2f1,52,52),(0x3e3f3fed2271c6,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t5953 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5953

namespace W113Vega13.C00.N5959
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5959
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5959.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,35364,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13402012b02]⟩,⟨2,25256,0x1011011200011,[.raw 2 0x1d75ff5 10 0x12e020a020006012b02]⟩,⟨2,0x263cb,0x10120101100,[.raw 2 0x3ddf75f 19 0x133020a2f052b022102190218040d140c0f0f]⟩,⟨2,0x2612e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,42586,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x25eee,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,60636,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x1e9c1,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13802012b020604]⟩,⟨2,21640,0x1101021010011,[.raw 2 0x177ddf5 19 0xa2f052b022102190218040d140c0f0f013302]⟩,⟨2,0x3600f,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5959.length) := [(19239,0,0),(38767,0,1),(38567,0,2),(38628,0,3),(38815,0,4),(38587,0,5),(38462,0,6),(38771,0,7),(38287,0,8),(38437,0,9),(38735,0,10),(38721,0,11),(38549,0,12),(19114,1,1),(38616,1,2),(38575,1,3),(38312,1,4),(38542,1,5),(38837,1,6),(38538,1,7),(38970,1,8),(38908,1,9),(38716,1,10),(38188,1,11),(38526,1,12),(19289,2,2),(38586,2,3),(38622,2,4),(38596,2,5),(38564,2,6),(38609,2,7),(38573,2,8),(38570,2,9),(38621,2,10),(38595,2,11),(38564,2,12),(19275,3,3),(38534,3,4),(38580,3,5),(38612,3,6),(38526,3,7),(38675,3,8),(38635,3,9),(38543,3,10),(38583,3,11),(38591,3,12),(0x2034b4,3,29),(0x143767,3,32),(49939,3,38),(44210,3,40),(0xd2bb5,3,43),(0x49246a,3,47),(0xba447,3,50),(0x3b8536,3,56),(19111,4,4),(38596,4,5),(38836,4,6),(38337,4,7),(39046,4,8),(38881,4,9),(38385,4,10),(38381,4,11),(38690,4,12),(19296,5,5),(38613,5,6),(38584,5,7),(38621,5,8),(38607,5,9),(38612,5,10),(38565,5,11),(38553,5,12),(19212,6,6),(38689,6,7),(38290,6,8),(38377,6,9),(38575,6,10),(38863,6,11),(38639,6,12),(0x173643,6,49),(19198,7,7),(38850,7,8),(38751,7,9),(38410,7,10),(38531,7,11),(38695,7,12),(19003,8,8),(38176,8,9),(38725,8,10),(38997,8,11),(38547,8,12),(19160,9,9),(38638,9,10),(38893,9,11),(38600,9,12),(0x177f37,9,36),(19144,10,10),(38668,10,11),(38784,10,12),(0x1c3bc3,10,33),(0x8e1b22,10,36),(0x242e0b,10,47),(0x4aef5,10,53),(19094,11,11),(38509,11,12),(19212,12,12),(0xce009,12,24),(0x9b044,12,25),(0x1eed00,12,33),(0x3e0a35,12,47),(0x1316b9,12,48),(0x10409b,12,53),(0x33cec9,12,54),(0x23fa53,12,55),(0x5780d,12,56),(42564,13,47),(0x4fc03,13,55),(36138,13,56),(0x325be,23,45),(24439,24,32),(0x636f8,24,45),(85908,24,50),(0x4ea1a,24,51),(0x9ed39,29,36),(0x5b59d,29,46),(0x30144,29,47),(0x23703,29,51),(0x25935,29,52),(0x7d5da,29,54),(0x1c519,29,56),(0x3bd3b,31,45),(0x1a2d5,32,49),(0x78a5b,33,34),(86474,33,45),(0x8e323,33,49),(0xa36ba,35,36),(0x60e45,35,43),(0x15855c,35,49),(93582,35,53),(64532,35,55),(0x606f3,35,56),(64294,36,45),(51,38,56),(32349,39,56),(2150,40,47),(63115,40,56),(0x35703,43,50),(47771,43,51),(0x4ea7c,43,56),(0x8211b,45,45),(13584,45,47),(0x5ff39,45,48),(0x23876,45,49),(0x17fd35,45,50),(0x24e47,45,51),(44724,45,52),(0x2e4f3,45,54),(0x608d4,46,46),(21990,46,47),(0x71516,47,49),(0x16ac33,47,56),(0x55628,49,51),(0xf04ab,49,53),(0x239997,49,54),(0x131b00,49,55),(0xf7691,50,53),(0x1ab88,50,55),(0x63bd1,51,51),(0x1c87b0,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(743,![18,-28,2,-4,-30,-2,21,-16,40,27,-6,-28,1]),(43358,![4,-3,-2,3,-3,-2,1,3,-2,-1,0,4,0]),(456,![12,23,4,-6,-18,4,-9,-23,5,-3,-40,24,28]),(8168,![11,14,-20,-40,4,-12,15,-7,-4,10,-1,13,-29])]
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
theorem conclusion : AffineWireTree.Solves t5959 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5959

namespace W113Vega13.C00.N5960
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5960.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x22622,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,45874,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12b020c04012c02]⟩,⟨2,12181,0x1100100211100,[.raw 2 0x17dfd5f 14 0x12b020c04013801340131020a08]⟩,⟨2,0x1f7e4,0x10120101100,[.raw 2 0x3ddf75f 19 0x133020a2f052b022102190218040d140c0f0f]⟩,⟨2,58683,0x1010200110,[.raw 2 0x3f77fd7 12 0x130020138020c020a020008]⟩,⟨2,0x27d25,0x1001010200110,[.raw 2 0x1f77fd7 12 0x130020c040138020a020006]⟩,⟨2,80240,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13702012c022404]⟩,⟨2,61225,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13402012b02]⟩,⟨2,0x1bdea,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,5083,0x110101011120,[.raw 2 0x35ddd5f 10 0x12d0204040131020c04]⟩,⟨2,33077,0x1101021010011,[.raw 2 0x177ddf5 19 0xa2f052b022102190218040d140c0f0f013302]⟩,⟨2,40529,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5350a22021d04160215020e0f0d013802]⟩,⟨2,0x1c52e,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5960.length) := [(13878,0,0),(28026,0,1),(29500,0,2),(29209,0,3),(29446,0,4),(29808,0,5),(28770,0,6),(28990,0,7),(29381,0,8),(28149,0,9),(28620,0,10),(28713,0,11),(28961,0,12),(13837,1,1),(28993,1,2),(29794,1,3),(30020,1,4),(29315,1,5),(28644,1,6),(29229,1,7),(29319,1,8),(28515,1,9),(29106,1,10),(28955,1,11),(28961,1,12),(14100,2,2),(29264,2,3),(29464,2,4),(28610,2,5),(29202,2,6),(28687,2,7),(28735,2,8),(29904,2,9),(29159,2,10),(28898,2,11),(28947,2,12),(14058,3,3),(27996,3,4),(29093,3,5),(29155,3,6),(28591,3,7),(29079,3,8),(28947,3,9),(46786,3,10),(28613,3,11),(28933,3,12),(0x118665,3,14),(0x133a78,3,32),(0x721ec,3,52),(0x13766b,3,54),(0x9bab7,3,55),(13779,4,4),(28695,4,5),(28920,4,6),(29054,4,7),(28920,4,8),(28645,4,9),(28950,4,10),(28987,4,11),(28941,4,12),(13870,5,5),(28614,5,6),(29590,5,7),(28855,5,8),(29296,5,9),(29879,5,10),(29386,5,11),(28903,5,12),(14270,6,6),(29546,6,7),(29119,6,8),(28505,6,9),(29408,6,10),(29195,6,11),(28942,6,12),(13978,7,7),(29066,7,8),(29596,7,9),(28511,7,10),(28234,7,11),(28954,7,12),(13880,8,8),(28854,8,9),(27991,8,10),(29920,8,11),(28960,8,12),(13833,9,9),(28469,9,10),(29442,9,11),(28971,9,12),(13626,10,10),(29477,10,11),(28949,10,12),(0x177a10,10,54),(13876,11,11),(28962,11,12),(14458,12,12),(53086,12,15),(0x3e347,12,17),(0x1be1f,12,20),(0xf0e2d,12,24),(0x2f8c4,12,31),(0x2a6401,12,33),(0x24713f,12,45),(0x2952e,12,50),(0x3b9e87,12,53),(0x3126a9,12,54),(0x577679,12,55),(28718,13,14),(0x325ef,13,54),(0x60a26,14,45),(73088,14,47),(15545,16,54),(0x35aea,22,36),(0x42f94,22,47),(22463,23,29),(0x24463,24,35),(0x415f9,24,45),(10533,24,46),(0x3b0b3,24,49),(0xcc472,24,51),(0xb8fd5,24,56),(0x123a87,29,36),(292,29,40),(63679,29,46),(53749,29,47),(0x5b8f2,29,54),(0x6e3ce,29,56),(0x70e3a,32,36),(0x1dd92,32,50),(2854,32,51),(0x1d518,32,56),(1969,33,35),(0x23918,33,43),(74533,33,49),(0xc040a,33,51),(0x92d0e,34,54),(0x1c59e,35,36),(0x2a5c1,35,43),(0x1a84bf,35,53),(0x2095a2,36,45),(0x7a022,36,48),(0xc074c,36,50),(0x1f89f7,36,54),(0x1c8904,36,55),(0x7f5c6,45,45),(0x45251,45,47),(0x19570,45,48),(0x1639aa,45,49),(0x1c72a,45,50),(0x746b2,45,51),(0x54b77,45,54),(0x2de70,48,49),(0xa8120,49,52),(0xa012c,49,53),(0xf75ae,49,54),(0x168a07,49,55),(0x8ba93,50,51),(0x3046a,50,53),(0x9b268,50,54),(0x60b81,50,56),(0x2013c,51,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(471,![11,-5,2,16,-3,-34,-21,40,-18,-17,13,38,0]),(0x2e5c7,![2,-4,-1,-1,-2,1,3,1,0,-1,1,0,0]),(1347,![1,19,14,-16,-22,14,7,-3,-27,-19,-40,19,0]),(18356,![1,-1,-3,3,4,0,2,-1,-3,3,-3,2,0]),(1309,![11,-10,-33,27,40,3,16,-13,-34,26,-25,18,0]),(731,![40,36,-16,-17,-23,-25,10,-8,-6,30,14,-3,0])]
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
theorem conclusion : AffineWireTree.Solves t5960 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5960

namespace W113Vega13.C00.N5961
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5961
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5961.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4ebcfa4aec5262e,0x1001010101120,[.raw 2 0x1f7775f 12 0x130020c0203060137020404]⟩,⟨2,0xc8fd7ff5dea7d8,0x1001010100120,[.raw 2 0x1f777df 12 0x130020c0401370204020306]⟩,⟨2,0x3caf2084f94e608,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x64d7109f9e9d3c,0x110100211100,[.raw 2 0x35dfd5f 24 0x12b020a0437373736502e012a0a1f2a190a160a1201b911]⟩,⟨2,0x6610f6b4164820,0x10120101100,[.raw 2 0x3ddf75f 19 0x133020a2f052b022102190218040d140c0f0f]⟩,⟨2,0x56635c6ff5c320,0x1210111100,[.raw 2 0x3f7755f 19 0x533052f0220021d021a04180a0d0137020c04]⟩,⟨2,0x9d69a70bd796a,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x2a67b7b4443236a,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0xbddfabefde5358,0x1011011200011,[.raw 2 0x1d75ff5 25 0x19370f2e012804200a190a160a150414040d0a0a4115012b02]⟩,⟨2,0x14443c156c473e,0x110101011021,[.raw 2 0x35ddd7d 12 0x13702040203060130020c04]⟩,⟨2,0xebc8bfb88a56ba,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110131020c04]⟩,⟨2,0x23b94bb257732d0,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x1dcdb064d9ee15e,0x101021010011,[.raw 2 0x377ddf5 10 0x12f0204040133020c04]⟩,⟨2,0x30115e6e6f8f2aa,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020304012c02]⟩,⟨2,0x149b46816c3fb5e,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0xc2f72c6aa839c2,0x1001010110021,[.raw 2 0x1f775fd 10 0x131020c020406012d02]⟩,⟨2,0x4a45d0036c10ca,0x1011010200011,[.raw 2 0x1d77ff5 12 0x131020c020a06012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5961.length) := [(0xf3d19a85097a6cc,3,13),(0xfea43fb8d45c308,3,22),(0x7ab7cc73e4b1de4,3,26),(0x152a6befb54e566,3,38),(0x1b775708ab04f6e4,10,53),(0x56905b9593f2a9c,12,14),(0x281cf845ee3e7c24,12,26),(0x57b61f1beea533e,12,53),(0x4016ca72af2667c,13,13),(0x34fd02fcaccf854,13,47),(0xfe6de8f79241c0,14,14),(0xab4136764884b2,14,47),(0x14c29c0d00f83ce,14,51),(0x3a000c79839dd12,14,54),(0xce46234d709a75e,14,55),(0x3b33fcbff7b0aae,15,45),(0x31220fb60f3ae4e,16,45),(0x1190c8e1cd2cfc8,17,25),(0x4733d1257061b52,17,46),(0x231f92d6127b2b0,18,32),(0x1ba6762d0f9e84e,20,52),(0x16bd0d5868ee204,22,46),(0x583bbc46b1bb204,22,47),(0xc7987a705e53e36,22,51),(0x660f5beca556a78,22,53),(0x8bb89858fe70a6,22,54),(0x54713db94b3144,23,24),(0xac938d3fbc0b08,23,29),(0xf31aee6436700c,24,24),(0x1e1c82b34daa628,24,29),(0x219ea67f58b8a0,24,38),(0x723b11b91aa99a,24,40),(0x49cdb54d24aa0b2,24,46),(0x292b84a64856b86,24,51),(0x55fe8ad15cb702c,24,53),(0xeed7ceef18f0288,24,55),(0x307f887f0127a70,25,29),(0x3d7ba8e0821af44,25,48),(0x393bf1ac3595e3c,25,54),(0x4ce4a6664c69840,26,35),(0x249ff4d375e6756,26,46),(0x87847784367ea8e,26,54),(0x1aa0c3cf8371f8,29,29),(0x3e1370be249e0a8,29,46),(0x4291e986c89cec,29,53),(0x3fd9a6269bfaf06,29,55),(0x210c8fee902c092,30,54),(0xbd72ae3b76f588,31,43),(0x1e5e9b3e5f772d0,31,45),(0x10e2b6f9ccb9b7a,31,54),(0x1ee3559a75dab58,32,32),(0x3e7b0aae4e532a8,32,46),(0x4e405d1446abe32,32,49),(0x7bdc71248fe52e,32,50),(0xd97b8533145b00,32,51),(0x1ac2fc5af87616,33,40),(0x35f7d5a0a68243e,33,50),(0x650397b502aafde,33,55),(0xd3ab0ab1aafeff2,35,54),(0xd539c0c3c612c,38,52),(0xfa47e355225f6c,39,54),(0x36886dda0848fd,40,52),(0x6e3f81c6dc3e3b9,43,43),(0x74df41893d5db81,43,50),(0xd418436af641f41,43,53),(0xa6c07cfeb720d15,45,45),(0x9f6d97cf1a88453,46,48),(0x194a1c3e3515dbd,48,49),(0x2a3383f942ea953,48,51),(0x1a78b94b46804c,48,53),(0x10db3859be6c5c5,48,55),(0x4419f99c618246,51,52),(0x1b37e68efd2dcb19,52,55),(0x18ac7ef47666dce,54,54)]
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
theorem conclusion : AffineWireTree.Solves t5961 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5961

namespace W113Vega13.C00.N5963
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5963
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5963.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x7ac40facbd05e9b8,0x110101011201,[.raw 2 0x35ddd7d 10 0x1370203040130020c04]⟩,⟨2,0x7a740e111a9393c02,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2c7fb851506c97086,0x110101010021,[.raw 2 0x35dddfd 12 0x1360200040130020c020306]⟩,⟨2,0x17ae308d25b30a4dc,0x110101010201,[.raw 2 0x35dddfd 10 0x137020130020c020306]⟩,⟨2,0x136997f0186dfd710,0x1001010100120,[.raw 2 0x1f777df 12 0x130020c0401360203020006]⟩,⟨2,0x6b6dbbe5b440f288a,0x1001010101120,[.raw 2 0x1f7775f 12 0x130020c0203060136020004]⟩,⟨2,0x10c1037d72184892a,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13402012b02]⟩,⟨2,0xaa0d3ffe21e64604,0x110101210100,[.raw 2 0x35ddddf 35 0x323719360196351930042a012601c8230182203c1d140e320c02f7170131020c020306]⟩,⟨2,0x2dcde988f96ad198,0x110101011102,[.raw 2 0x35ddd5f 10 0x1370203040131020c04]⟩,⟨2,0x1b72ea2544c794fba,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x3df8e3a1146930a0a,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x31999ce257499386,0x1110101001120,[.raw 2 0x15ddf5f 10 0x12d020c040131020404]⟩,⟨2,0x57fd983f0cf9b46b2,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020304012c02]⟩,⟨2,0x16c471e0fb97738c4,0x101021010011,[.raw 2 0x377ddf5 10 0x12f0204040133020c04]⟩,⟨2,0xb375dac3e185e5e2,0x1011010200011,[.raw 2 0x1d77ff5 12 0x131020c020a06012b020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5963.length) := [(0x22c89c36b8caa6efa0,3,15),(0x422b1495176ec0b4c,3,16),(0x4aabbd78174339f04,3,31),(0x1d5e5216ed0ca6404,3,40),(0x88540e6ae4d092c92,10,53),(0x1b409f3ace6ee4d7bc,12,14),(0xc272ca0e421794568,12,15),(0x7b89f13e52acadec4,12,20),(0x2260cd72272faacd78,12,26),(0x26e118222e86abaf8,12,27),(0x1a10a084b39e216e4c,12,33),(0x28cd1d9fb762b4362,12,38),(0x34a725737f2fb8a45c,12,48),(0x786143239986cc802,12,53),(0xcc562135d47d933f2,13,47),(0x27f7669b4dc67e840,14,14),(0x454747b596535d57a,14,45),(0x19ccc0c6a407a03de,14,47),(0x399995566d1d3a8c4,14,49),(0x7f3d6489359328898,14,50),(0xbf8b32af22736bf54,14,51),(0x3eb79a02e178983e,14,52),(0x5cc433592b6f771a8,17,46),(0x5aceda688552c460,17,49),(0x66e4d2de76b4d8d64,18,24),(0x6533d88472a56d148,18,32),(0x2685f5c6465c1f9f4,22,24),(0x4bad488bdf3a8ec1a,22,46),(0x2e3cb067b83f2b4d8,22,47),(0x4e07a52e3c5fcf156,22,50),(0xc710d35c8c795c888,22,51),(0x38708ff296f1aaccc,22,53),(0x1afeaf009a15481f70,24,36),(0x8a11a74b6b24a3ba,24,40),(0x83d6896916b546370,24,46),(0xc2b118e7dcbbe2876,24,49),(0x5f63c0cfa7f63b316,24,50),(0xc88b537fd06cd2ce4,24,51),(0x1d5af4a0a04a556a0c,24,54),(0x146ee1c94ccb9abc4,25,32),(0x5988d8b1481fa39d4,25,35),(0x2127ceb0a78cbe52c,26,43),(0x6dd82a035b3b0e5ec,26,50),(0xa9c7c4b7f3a773b66,29,46),(0x42a0f7dad4e87e6da,29,47),(0x2912afcac58c3d542,29,52),(0xc4e84b4e79fcad30a,29,55),(0x1c795dc0122d31ea0,32,46),(0xb10cadddb9d4e903e,32,49),(0xacdef9ebb43246f52,32,50),(0xd9bc429125d02eddc,32,51),(0x35872e88be529c7f0,32,53),(0x234246a51bcabd52,33,40),(0x14b51380d182f33e6c,35,35),(0xabc48794d5e828d48,35,53),(0x51f66adeb840feed88,36,55),(0x443f27377329703e,40,45),(0x7fe0bfdc07fd6fca,40,52),(0x4aac5f0409b32695,40,54),(0x13921e395937efe2e,40,55),(0xf9c018aecb028a562,43,43),(0x13be06e3d50af5c026,43,53),(0x1ed19e003835d5f4d9,45,45),(0x13a480847e8e331cf5,45,50),(0x17279d346b3d938c36,45,51),(0xe0c5bc159bf5d9396,46,48),(0x10fb251ba8addd41d9,48,50),(0x1e402dbe7087b0a6d4,48,51),(0x767dd1d459cebcf8,49,52),(0x28536d0eb8d2ff2d5,50,52),(0x1c5fbc54c3443f6ad,51,52),(0x1bb2039678f62d79f,53,54),(0x3e622be7d680df2db,53,55),(0x18fa1cf667920d0217,54,54),(0x1959178369d2624d61,54,55)]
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
theorem conclusion : AffineWireTree.Solves t5963 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5963

namespace W113Vega13.C00.N5966
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5966
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5966.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x38f7754a4f3df2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0xf7a121ee28a6e,0x1001010100120,[.raw 2 0x1f777df 12 0x130020c0401360203020006]⟩,⟨2,0x6727ed0bbcdcca,0x1001010101120,[.raw 2 0x1f7775f 12 0x1370134012b060136020004]⟩,⟨2,0x255fb382a30dea,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110131020c04]⟩,⟨2,0xbe4e1438a09ac,0x110101011120,[.raw 2 0x35ddd5f 21 0x5360a2d02210220021a0218020d0f0f0131020c04]⟩,⟨2,0x21748c26609ae,0x110101011021,[.raw 2 0x35ddd7d 12 0x13602030200060130020c04]⟩,⟨2,0x4fe79d8f36cae,0x100101211100,[.raw 2 0x37ddd5f 12 0x12b0206040131020c020a06]⟩,⟨2,0x4151c363aba360,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020304012c02]⟩,⟨2,0x1b62549132b260,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x46aeb02abfdb9e,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13402012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5966.length) := [(0x4606b02a1175142,2,55),(0x3a74e109b59778,3,13),(0x9927579d595334,3,22),(0x7dea83532d3a68,3,26),(0x21eb82cf909d7c0,3,35),(0x20b217cfdf960c,3,40),(0x17c7c85b01f02ea,3,49),(0x1df531aed4416fa,9,47),(0x8a318164504960,10,23),(0x76fd7523fba2d6,10,47),(0xd766067c8a74cc,12,13),(0x1a4dcc5c379ddc4,12,14),(0x2cc4d9e72b72168,12,24),(0x10d2248fb5a6080,12,26),(0x30cbc21c0954fe0,12,33),(0x482447c753643ba,12,43),(0x4dc0a7e5a475f4,12,50),(0x210febfc635b2f8,12,56),(0x2b861efa1d830da,12,57),(0x22f93a4b2491c,14,40),(0x2e93b8afd020b2,14,45),(0xc60a92668f812,14,47),(0x886b045f1aa8e,14,55),(0x594933c813158e,17,55),(0x29b438a6db9d24,22,23),(0x10838d04db990,22,24),(0x476d7ce0196fba,22,46),(0x2197649c5f9efc,22,47),(0x4ad836ae0679dc,22,50),(0x521185655081da,22,51),(0xc9e6ce212344ac,22,53),(0xc052f6825b1c10,22,55),(0xa4792ce32ea88,23,29),(0x37433666ae6970,24,25),(0x2a2358ef12f484,24,26),(0x116625836f9cf4,24,33),(0x25224a373548dc0,24,36),(0xc7868182c7522,24,40),(0x3b177c860b2106,24,49),(0x47fa8d4c158e86,24,50),(0x132db8071c2dee4,24,54),(0x97127a7df4f8a2,24,55),(0x4c3ab99fc7bdea,24,57),(0xa746bcbfe3066,26,50),(0x1c2e0fc8bcce8c,29,33),(0x940b0201f0f42c,29,36),(0x1264038de6bfe,29,40),(0x75185f79b43bc2,29,47),(0x19dc1696903088,29,51),(0xb25b587bb03a06,29,52),(0x8af04a41c95fde,29,53),(0x26e2463016f1be,29,54),(0x641746eb0bcae,29,57),(0x2688f0537e1c00,32,32),(0x5c10f9e76bd5fc,32,45),(0x2f237b99b9fac0,32,50),(0x800b49f5b805fe,32,51),(0xdb6d69878190e,32,55),(0x21c49e06d1f748,33,33),(0x19aae117d3bfe6,33,51),(0x59be31a86bbd12,33,54),(0x688c35f7ede3fc,35,35),(0x8148195a732de,40,52),(0x35b2829732418,40,57),(0x2c9fd1e75d77e6,43,45),(0x2bffe6e3d72fed6,43,50),(0x2f013b738457f86,43,51),(0x22765be7d57a777,43,53),(0x18483634342263d,43,55),(0x2f02fc0066d0e5,45,57),(0xf4ea8646ad0442,46,52),(0x6342fd1ec81835,49,52),(0x3f4f604512d2b95,50,52),(0x2c74ce088c2fc39,51,52),(0xcab0fefa6ed9a6,51,57),(0x219955129d34971,52,52),(0xdd3a9d8d35305c,54,57),(0x199ff58b9981843,57,57)]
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
theorem conclusion : AffineWireTree.Solves t5966 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5966

namespace W113Vega13.C00.N5967
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5967
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5967.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xa8791ede,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x1137d1806,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020304012c02]⟩,⟨2,0x102ee0adc,0x1001010101120,[.raw 2 0x1f7775f 12 0x1370134012b060136020004]⟩,⟨2,0x846cef3c,0x110101011120,[.raw 2 0x35ddd5f 21 0x5360a2d02210220021a0218020d0f0f0131020c04]⟩,⟨2,0x3009af7e,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13402012b02]⟩,⟨2,0x6a03cca,0x110101010121,[.raw 2 0x35ddddd 24 0x53641350532012a3c2332211a1d02150e0e018213013702]⟩,⟨2,0x75fbb43a,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110131020c04]⟩,⟨2,0xd19225a0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5967.length) := [(0x47eea58a8,0,24),(0x172e3cfd80,2,50),(0x1cdb405432,2,55),(0x4815f55ac,3,9),(0x2e32e44318,3,10),(0x43be0b4ee,3,13),(0x145de844c,3,14),(0x269aaf864,3,22),(0x67c8507c8,3,24),(0xf5116c23a,3,35),(0x7515f520,3,40),(0x8fd5b46bc,3,43),(0x650a1550d,3,48),(0x374ac2688,3,50),(0x95dcb7ab7,3,55),(0x8ab2df506,4,12),(0x176b99750,4,24),(0x1258448b2,9,50),(0x153749d9e,9,57),(0xa4323d0,10,40),(0x174b59206,10,53),(0xe6174a26a,10,56),(0x2b8acfd40,12,13),(0x43620ea6,12,14),(0x30c280136,12,24),(0x1c7cbc1fe,12,26),(0x7b149472,12,32),(0x70d3b2202,12,33),(0x93a17f6cc,12,52),(0x52191e8,13,13),(0xf5c498c4,14,14),(0x122e831e,14,45),(0x7e982e10,14,51),(0x113e0515a,22,47),(0x197b3811e,22,50),(0x12a2ec68a,22,51),(0x2d1eba59a,22,53),(0x1cb03342e,22,55),(0x164e7530,22,57),(0xca678bc,23,24),(0x207b9eb0,24,25),(0x77f02e668,24,36),(0xfebc628,24,40),(0x3595a2060,24,54),(0x84cee6de,24,55),(0x1bca570e0,24,57),(0x153f09a70,29,36),(0x3ab40e8a,29,45),(0x17fba8f44,29,47),(0x123e9af4c,29,51),(0x2376879f8,29,52),(0xd5c2420c,29,53),(0x25fc01f0a,29,57),(0xb1263872,32,45),(0x2307d2b70,32,50),(0x22388fd5e,32,51),(0x1a9b87ac2,32,54),(0x8ee2b4c,32,55),(0xa223f170,32,57),(0x1373042d0,33,33),(0xdda8f22,33,40),(0xaa598fc6,33,50),(0x1bb0aceba,33,54),(0xcb049fcc,35,35),(0xa5a5efba,35,50),(0xb50727ff8,35,57),(0x7080a05d2,36,43),(0x4fb319d13,43,51),(0x2dbba1183,43,53),(0xca3f2ee,43,55),(0x2bb22d365,43,57),(0x8eab6b50,45,52),(0x19904379d,47,52),(0x2da808a09,50,52),(0xa6b70f2c2,51,52),(0x2c6c209ca,52,52),(0x5275a654b,52,57)]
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
theorem conclusion : AffineWireTree.Solves t5967 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5967

namespace W113Vega13.C00.N5968
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5968
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5968.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xadc063f1d4c86f9c402,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2320e8c6a05b57c64ee,0x1001010101120,[.raw 2 0x1f7775f 12 0x1370134012b060136020004]⟩,⟨2,0x18e44871a227cff23a0,0x1210111000,[.raw 2 0x3f7757f 18 0x1380133012f020408013601340132020c08]⟩,⟨2,0x3821722c434cd2fce7c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020304012c02]⟩,⟨2,0x1af36c563a30ee6d8f6,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380134012b06012c02]⟩,⟨2,0x1f6258eda6997accf92,0x10120101100,[.raw 2 0x3ddf75f 27 0x1330205380a35192f052b0421021a021902110a0d1e0c0a032317]⟩,⟨2,0x26cfc3cae9ed31847b4,0x1001010110021,[.raw 2 0x1f775fd 23 0x5380536053505320531021a02190216040d0f13012d02]⟩,⟨2,0xac7755aa2c108a4c870,0x110201000111,[.raw 2 0x35fdfd5 39 0x136013401320604f13803a93703a93601c83501c8310129222801aa1f5a1a03ae18500d0da417]⟩,⟨2,0x285d16dc52b75162790,0x100100111200,[.raw 2 0x37df57f 6 0x12b02013402]⟩,⟨2,0x8f0c04744ebf354bb70,0x1001010100021,[.raw 2 0x1f777fd 21 0x131020c0405360a2d02210220021a0218020d0f0f]⟩,⟨2,0x64c290f262b6a51861e,0x1001200111000,[.raw 2 0x1f7f57f 29 0x138020536233505320f31012a042106201c1f081d0215080e060d5519]⟩,⟨2,0x114d939f47a6a3f22e2,0x1001210110001,[.raw 2 0x1f775fd 34 0x64380187350a324b3103280a1f181d0a1804170416140e0e0d01b40001b91b012d02]⟩,⟨2,0x11b71849e32e29a49e2,0x1001210110000,[.raw 2 0x1f775ff 34 0x1e138643601c83532337d31322f042801260a1d1e18320e140d02c519012d020004]⟩,⟨2,0x2b88842aa412168e394,0x110101011120,[.raw 2 0x35ddd5f 21 0x5360a2d02210220021a0218020d0f0f0131020c04]⟩,⟨2,0x5c7737b3c502196c4ea,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x1ea306e441b99670100,0x110100211100,[.raw 2 0x35dfd5f 10 0x12b020a04012e020004]⟩,⟨2,0x14567d306db06a1ff04,0x1012011000111,[.raw 2 0x1df5fd5 10 0x134020138012c012b06]⟩,⟨2,0x7f97ea5dc0f380af516,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x1585d8b4ef36272f02e,0x102100111000,[.raw 2 0x37df57f 10 0x138012c012b06013402]⟩,⟨2,0xb0c7d425e7704d1b86,0x1001011200011,[.raw 2 0x1f75ff5 10 0x12e020004012b020a04]⟩,⟨2,0x2e079c65d19e64f671e,0x110101010021,[.raw 2 0x35dddfd 12 0x13602000401370134012b06]⟩,⟨2,0x3ca9f4b53e38ffe3f6,0x101021010011,[.raw 2 0x377ddf5 10 0x12f0204040133020c04]⟩,⟨2,0x3d8c86ae1582b5100da,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201380134012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5968.length) := [(0xe21c6a7592468ae8fc,3,40),(0x6f2f0c8f4816622e9e6,4,40),(0x7ae18a44899a9345dfc,12,13),(0x432f70b2879444023d48,12,26),(0x88a2c1de4f99dad54f0,12,33),(0xac39759fbd5e502f3ac,13,13),(0x25b5f50075c0faabf34,13,23),(0x99aca2e77e3f6000b24,13,31),(0x4ed4b96bf501f18562,13,40),(0x62e3b6a5f3673e8d4c8,14,14),(0x4256d593cd1e68755c,14,53),(0x1fc59d4b16f69341341c,14,55),(0x116ec3bb10f0db13c23a,15,43),(0x17e51f17e50677938b4,15,51),(0x69797b8ec1702d32004,16,51),(0xf8e5e366f87f6c7d632,17,56),(0x5d201ec79810580f8ca,20,52),(0x53ce6e90bb90dbd93c,21,48),(0x2643fda3944d9ba3fb0,21,49),(0x30add27aabaf23d35c8,22,26),(0x326b57a263d22a12b40,22,31),(0x4aac12beb8da04283ac,22,47),(0x1e9280d57057333538e,22,51),(0x8299d462b514ca2e526,22,53),(0x3eec9db533266e5f17c,23,56),(0x596ed1762eac9b96f4,24,40),(0x2a369a3452780d6586,24,42),(0x56fc37bb66ea5696f3a,24,51),(0x103769e6ed6b428ae688,24,54),(0x70ea8bee5f9b9365e28,24,55),(0x4cebd8b2b9e12f0e7e8,24,56),(0x180c3cbc67465d895170,25,49),(0x24a5b771ba0330b1e1ae,25,56),(0x4796a83954b6abe8352,26,50),(0x1076eb2965264d4bca66,26,55),(0x820bbc300a246e64372,28,47),(0xce145cb2d9660085f2,28,53),(0x71bfb04a43bccc572da,29,47),(0x6325a345d44f754c1c,29,52),(0x97432d77ef5acb91088,29,53),(0x938f2175051b4f62c54,31,51),(0x4029845da549b0c6774,32,32),(0x2076b1efaf67aafbdc,32,40),(0x3aa35a465c63cb1ee9c,32,43),(0x1d40c147f67f6de57b68,32,46),(0x110e51d3647cfeae80d4,32,49),(0x770441009edd3c38444,32,56),(0x8c19e470a0defc8c9fc,33,33),(0x73511fa69f0a6cdd5b8,33,45),(0xb11c0030e20b1d3d46a,33,50),(0x142b3ffa612d851831c4,33,54),(0x51d60a7c56e660ebf22,33,55),(0x7fb3c60faaffe49432,35,40),(0xe313740f87b6ca4140,38,51),(0x3cd6c0fa2e4d0574857,38,56),(0x16a62df405a9d659ec,40,47),(0x18f7b53f2183135b0ab,40,51),(0x84dadd70700eafce6e,40,52),(0xbee658c9523477cf6,41,52),(0x13068d26db2799bee15,42,52),(0x5ccc737ddae2436b939,43,50),(0x9094597449f8217ddec,43,53),(0x7b31d0f982267a4aea8,47,56),(0x15b68bcfec4e5d08d193,48,48),(0x831f07b7c542cf39d8a,48,50),(0xeb64a27c544c4f0e3d0,48,53),(0xedb77212b5d9feaf6b4,49,52),(0x1634a2537001a8b1208d,51,51)]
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
theorem conclusion : AffineWireTree.Solves t5968 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5968

namespace W113Vega13.C00.N5970
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5970
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5970.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x27b1c,0x1001010100120,[.raw 2 0x1f777df 12 0x130020c0401350224020406]⟩,⟨2,0x24bd8,0x200100111100,[.raw 2 0x3fdf55f 23 0x12b020a3505330531052f05250a24040e060d1e0c1e13]⟩,⟨2,0x18b29,0x1211011000011,[.raw 2 0x1d75ff5 23 0xa3505330531052f05250a24040e060d1e0c1e13012b02]⟩,⟨2,0x31b66,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,33599,0x10120101100,[.raw 2 0x3ddf75f 19 0x133020a2f052b022102190218040d140c0f0f]⟩,⟨2,43864,0x110101011021,[.raw 2 0x35ddd7d 12 0x13502240204060130020c04]⟩,⟨2,20973,0x1101021010011,[.raw 2 0x177ddf5 19 0xa2f052b022102190218040d140c0f0f013302]⟩,⟨2,0x1b5b6,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13402012b02]⟩,⟨2,22171,0x110101011120,[.raw 2 0x35ddd5f 10 0x12d0204040131020c04]⟩,⟨2,50318,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110131020c04]⟩,⟨2,99163,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5970.length) := [(3989,0,0),(7099,0,1),(6411,0,2),(6371,0,3),(8454,0,4),(6254,0,5),(7494,0,6),(6210,0,7),(7508,0,8),(6912,0,9),(6092,0,10),(7613,0,11),(6997,0,12),(3690,1,1),(7363,1,2),(5781,1,3),(7084,1,4),(6522,1,5),(7687,1,6),(6614,1,7),(7154,1,8),(6156,1,9),(6837,1,10),(7766,1,11),(6985,1,12),(3743,2,2),(6834,2,3),(5837,2,4),(7404,2,5),(6805,2,6),(7373,2,7),(6333,2,8),(6882,2,9),(7180,2,10),(6982,2,11),(6988,2,12),(0x13d161,2,36),(0x27e0e9,2,49),(74629,2,50),(4541,3,3),(6743,3,4),(7424,3,5),(6185,3,6),(8103,3,7),(7370,3,8),(7559,3,9),(8476,3,10),(5622,3,11),(7015,3,12),(0x82457,3,24),(0xaab30,3,29),(0x1988f0,3,43),(4526,4,4),(6262,4,5),(7124,4,6),(6043,4,7),(7404,4,8),(7523,4,9),(5450,4,10),(7500,4,11),(7025,4,12),(0x32d7a,4,49),(3759,5,5),(6976,5,6),(7329,5,7),(7231,5,8),(6872,5,9),(8001,5,10),(6291,5,11),(7002,5,12),(3621,6,6),(6289,6,7),(6551,6,8),(7252,6,9),(5924,6,10),(7423,6,11),(6973,6,12),(0x127c03,6,29),(4039,7,7),(6689,7,8),(7067,7,9),(8000,7,10),(6446,7,11),(6998,7,12),(3336,8,8),(7903,8,9),(6085,8,10),(6747,8,11),(6996,8,12),(3414,9,9),(7898,9,10),(6454,9,11),(7005,9,12),(3856,10,10),(5893,10,11),(6964,10,12),(0x59021,10,45),(0x6977da,10,54),(4078,11,11),(6986,11,12),(3499,12,12),(0x169c57,12,14),(0xecab3,12,24),(0x1598e9,12,26),(0x18bbdb,12,33),(0x3e7564,12,43),(0x1635d2,12,47),(0x1aec4,12,50),(0x53dff,12,51),(0x4a78e2,12,52),(1089,13,26),(0x5aded,13,53),(53631,14,48),(0x2c0f7,14,50),(0x46021,14,51),(0x95813,14,53),(18742,15,53),(32592,17,32),(25647,18,24),(0x41fc7,22,47),(0x21841,22,50),(0x20b6e,22,54),(0x1973c,24,24),(74727,24,25),(0x1a9fcd,24,36),(0x3f240,24,43),(0x30cbc,24,46),(0x1dd1f,24,47),(0x435f2,24,49),(0xac3f8,24,53),(91773,29,33),(0x1a0fc,29,47),(0x47b6c,29,51),(0x28af7,29,52),(65889,29,53),(16398,32,32),(0x19e05,32,46),(43659,32,48),(0x434f9,32,50),(40748,33,33),(0x75076,33,36),(0x6c0de,33,51),(0x6e1e1,33,53),(0xc939a,35,35),(0x12cc6b,35,49),(25197,35,50),(0x1f7b4a,36,43),(0x11a7f8,36,53),(0x2f0a6,43,43),(0xd0e39,43,45),(0x3690d,43,48),(0xdb73c,43,54),(5549,45,50),(0x8033c,45,51),(0x41583,45,53),(0x87852,46,52),(0x101aa7,47,52),(0x1e0b2,48,48),(0x67687,48,50),(0x36ae5,48,51),(0xbfdc3,50,51),(0x644b6,50,52),(0x179ff7,51,52),(0x55779,51,53),(0x48e7f,52,52),(0x90b43,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(862,![5,3,3,17,10,-35,-26,40,-13,-17,-3,31,0]),(36764,![2,-2,-3,4,4,0,-1,0,2,2,0,-2,0]),(245,![18,-24,-27,36,40,-5,-9,-3,21,22,-1,-18,0]),(173,![8,24,-14,11,-15,18,-25,-1,-39,38,-40,-2,0]),(920,![30,17,-12,-39,36,-21,19,-30,6,-8,-40,30,0])]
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
theorem conclusion : AffineWireTree.Solves t5970 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5970

namespace W113Vega13.C00.N5971
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5971
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5971.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x136a6b73e50d3d2,0x200100111100,[.raw 2 0x3fdf55f 33 0x12b02283632350f331931282f192e032864240a140a10320e2e0d01a00c02981b]⟩,⟨2,0x7f43b38fe17516,0x110100211100,[.raw 2 0x35dfd5f 23 0x12b020a04053605320a2e0a24041902170216020e1411]⟩,⟨2,0x40516f17117178,0x1112001000011,[.raw 2 0x15fdff5 25 0x136020c04053305310530052f04210220021c0a18020d1413]⟩,⟨2,0xc935d89306274a,0x1210111100,[.raw 2 0x3f7755f 27 0x53305310530052f04210220021c0a18020d141301360224020c06]⟩,⟨2,0xfbbd6884fb946,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110136022404]⟩,⟨2,0xd61ef53f51fb26,0x1001010100120,[.raw 2 0x1f777df 12 0x130020c0401350224020406]⟩,⟨2,0x53bcf9e0ed4c28,0x10120101100,[.raw 2 0x3ddf75f 19 0x133020a2f052b022102190218040d140c0f0f]⟩,⟨2,0xfac786c75bf71c,0x1001010110021,[.raw 2 0x1f775fd 10 0x131020c020406012d02]⟩,⟨2,0x253e6e1f35c68b2,0x1211011000011,[.raw 2 0x1d75ff5 33 0x283632350f331931282f192e032864240a140a10320e2e0d01a00c02981b012b02]⟩,⟨2,0xbc4cd11ffbce50,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x30947d8e45fa32,0x1110101001120,[.raw 2 0x15ddf5f 10 0x12d020c040131020404]⟩,⟨2,0x550069db71917c,0x11011200011,[.raw 2 0x3d75ff5 28 0x536323550331931192c01290a200a1d20191415018215012b020c04]⟩,⟨2,0x17d708dbdb91bc,0x1011011200011,[.raw 2 0x1d75ff5 28 0x193632354b2e022903280196241e191e16321501960a029315012b02]⟩,⟨2,0x11fd7cd36046cba,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110131020c04]⟩,⟨2,0x9df154a3c01576,0x1001010101120,[.raw 2 0x1f7775f 14 0x130020c02030601360224020406]⟩,⟨2,0x23bfe4876309d2a,0x110201000011,[.raw 2 0x35fdff5 24 0x136022404012a01290128012701261421141a461801af11]⟩,⟨2,0x17c9fdc375e2f08,0x2110111100,[.raw 2 0x3fd755f 25 0x53305310530052f04210220021c0a18020d14130136020c04]⟩,⟨2,0x1ee9811e547518,0x1011011000211,[.raw 2 0x1d75ff5 6 0x13402012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5971.length) := [(0x1d664fd0eee48e4,3,15),(0xaa70dbd0722cbc,4,40),(0xb1054cc92f609e0,6,29),(0x37b59eb835e78,6,39),(0x118c1dfd4796a280,12,14),(0x100f1b98bc291050,12,26),(0x1893e7864d2f98c,13,13),(0x72fccf30d9da18,13,36),(0xb20046886398c,13,40),(0x6eaa307e8dcfb5c,13,53),(0x58956efbb98664,14,31),(0x27556b976885c04,14,36),(0x30675e93c1cc9c,14,46),(0x4f727106152e222,14,47),(0x4f7aa2154dedd86,14,51),(0x790663cb7eee8e,14,53),(0x337224e786eeb8,15,33),(0x7281525222535c,18,32),(0x817e597b45343e,20,52),(0x38ef27a6e01a9ec,21,36),(0x29c7ad3f77f2cb0,22,36),(0x5e9b5693d9e564c,22,47),(0x4c7ed3710da2edc,22,51),(0x1c1e84aa56f6480,23,24),(0x44465d5fd62698,24,24),(0xc3446aee60342,24,38),(0x202b024eec67b6,24,40),(0x774cc040dc7a75a,24,46),(0x467c61cf30f5e6e,24,47),(0x6764f858906088,24,50),(0x3de1cc0d36428b8,24,53),(0x2a506aa236bd16,24,54),(0x1727114cb44938c,25,25),(0x182ffd9b3f87be8,25,49),(0x7b90e89d755534,25,50),(0x9dbb74f72017878,25,54),(0x50afed98aa420,26,26),(0x8aeb1281d4aceac,26,35),(0x15dce5ec1c56d02,26,43),(0x5332dd414b5e336,26,51),(0x999872ac67c16c,27,51),(0xa50101fabadcc0,31,45),(0x3ad8daf6d65fe4,31,50),(0x35474c832b70306,31,51),(0x3269bded3e5add6,31,53),(0x2dd8e95ed15530,31,54),(0x123ee26105a6314,32,32),(0x32a4201b291ff3c,32,36),(0x106bb6b800264a,32,40),(0x5da586dc29de33e,32,46),(0x332f90996d52df6,32,50),(0x2e31268146aca38,32,51),(0x78aa388520b7a6a,32,54),(0xabdd81e0c5693dc,33,36),(0xe5b90fa159d210,33,50),(0xdf270a0019f67a,33,51),(0x4c82f8709ea2e78,33,53),(0x83e3001e5d67a6,35,43),(0xa9fe4f918d0421,38,51),(0x1bcf605e1acc15,39,47),(0x18a142359e071c,39,52),(0x1f501533f8a6f,40,52),(0xe0f3e8132a24a,42,52),(0x926f25248ea9158,43,43),(0x2b74069309dee0d,47,50),(0x9d321132dcceb1d,47,54),(0x3b03d3a81ddea85,49,52),(0x109646189bb3826,50,51),(0x3f390a240cbaf06,50,52),(0x1ca910c0d7e7748,52,54)]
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
theorem conclusion : AffineWireTree.Solves t5971 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5971

namespace W113Vega13.C00.N5975
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5975
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5975.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x31463c0b2131031d54ec,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x13157618cbe75b884c28,0x110101011102,[.raw 2 0x35ddd5f 8 0x135020131020c04]⟩,⟨2,0x1c1cc5b4175452da8e6c,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020130020c04]⟩,⟨2,0x724d6c1e6cf9cad664,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110131020c04]⟩,⟨2,0x1d3f8fa6ac4757d95bc8,0x110101001120,[.raw 2 0x35ddf5f 17 0x12d0205360534021d0419021802160a0d]⟩,⟨2,0x21544c8ef071efbf604c,0x1001010200110,[.raw 2 0x1f77fd7 14 0x130020c040134020a0206020008]⟩,⟨2,0x67dcafd5f1aa5f673c4,0x1110101211100,[.raw 2 0x15ddd5f 31 0x1261e2152200a1914150a1414120a110a10140f0a0d02e80c01ff19013102]⟩,⟨2,0x1bee6f2008ed03b4d54,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x98dd0fbfbc383d90120,0x110100211100,[.raw 2 0x35dfd5f 19 0x53605340420021d021802160a0d012e020004]⟩,⟨2,0x8d667346313e4d9c93c,0x1110101001120,[.raw 2 0x15ddf5f 10 0x12d020c040131020404]⟩,⟨2,0x2289ff631da8dc5bd2a8,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13702012c022404]⟩,⟨2,0x6ee2127670a3be41f9c,0x110102011101,[.raw 2 0x35dfd5d 6 0x13502012e02]⟩,⟨2,0x196cd9b320a394c282c4,0x10120101100,[.raw 2 0x3ddf75f 23 0x13302053605340f2f0421041904180211060d140c1913]⟩,⟨2,0x3538f234aaedf012664,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5360a22021d0218021604150f0d0134020604]⟩,⟨2,0x7bdd4a88cb00a91f2e0,0x10110201100,[.raw 2 0x3dd7f5f 27 0x133020a340532052e14230221061d021a04190211040e1e0c1417]⟩,⟨2,0x156376edad3eb5445254,0x111021000011,[.raw 2 0x357dff5 8 0x12c020137022404]⟩,⟨2,0x2fd304a2efecf735100,0x101021010011,[.raw 2 0x377ddf5 23 0x535053405300a2f022102190218040d0f110133020c04]⟩,⟨2,0x6ac83b8768b0a86a56c,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x17e256a4871d9a8f10d8,0x1210010000111,[.raw 2 0x1df7fd5 27 0x136020a370f340a2f0a2e0a2d0220041d061c0218021704112317]⟩,⟨2,0x783603060c659f1f564,0x211011000111,[.raw 2 0x3d75fd5 21 0x53505300a2c0220021b021a040e140f0134020c04]⟩,⟨2,0x638fc253610bb373cb0,0x1200100111000,[.raw 2 0x1fdf57f 21 0x134020c04053505300a2c0220021b021a040e140f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5975.length) := [(0xcbae54ea68d1c4a08800,3,13),(0x53d842bf75535036de8,3,29),(0x8bd29c298cd853af1054,3,54),(0x95262aa6d5ab15d08270,10,23),(0x2a4186deb3227f7ead30,12,15),(0x794ee5b18dcb63e8758,12,24),(0xb2997b5eb9c53916ff60,12,26),(0x3f260a65c7a7a65e688,12,38),(0x3e96e72247cca3e0f20,13,13),(0x285b98840b0e666d48c0,13,47),(0x6728a1417020c766d24c,13,55),(0x1daaebf85fba9971daf8,14,46),(0x16fa42ca053129c326c,14,47),(0x77653fd7eddcf029e50,14,52),(0x303421f1ca5617258230,14,54),(0x12604d9c25e08aa8b654,16,53),(0x87d1dadfc37bc2e16e58,17,36),(0x4e7cc53480243f0875e8,17,52),(0x207d232162ecc4c73800,18,48),(0x197ab7cd3f369b8d0398,20,24),(0x3658322b7f212d73c6ac,20,45),(0x4171196e721f8239104,20,51),(0x287d3516e40ae6ead35c,21,46),(0x2898f5af6029eb82ad44,21,50),(0x382d80312013571f680,22,22),(0x47d4e886716fe0b9cf70,22,24),(0x219c80de4f66035b9278,22,33),(0x47e389654a5dc5a03368,22,45),(0x214917837e3fa913ec70,22,47),(0x5acc4e4997db00877bc,22,49),(0x5eb42cca426338ce4144,22,54),(0xd2385ffb4242753a680,23,29),(0x136685a8a4dc378cbef0,23,32),(0x8090c5df40a29bb4b3e4,24,45),(0xb443b52ccd8a80569a8,25,25),(0xb0ad77c409dc814cca82,26,52),(0x8410a0e81130d056d44,26,54),(0x61388cc8abb65e610a8,28,29),(0xebedd24254c5c66b36c,28,49),(0x1c1e5882c61caa3f2c60,29,32),(0x4144d32f20a4c5d9418,29,40),(0xacde550f8eaabc9bf984,29,45),(0x420e102fc781cfb0d5f8,29,46),(0x569ecc90b664c74d3db8,29,47),(0x51f6912e0d67ddbfddd0,31,54),(0x902569fa2e79c79de20,32,36),(0x3ff588fb4986975e06c,32,46),(0x664c2d9747426c972620,32,50),(0x3bb24728ae09463da120,32,52),(0x12abe3347d6e34856b98,33,33),(0x57963eb2d149af611f58,33,45),(0x156e4c38547d8feab26c,33,52),(0x65ed57ae63bdb7e60b4,36,38),(0x14498aee83b97fe97f8a,38,45),(0x30f23f646251581ad24,38,46),(0x4600f5962c9cc06aff2,38,49),(0x45e2ba42853cbab157,38,52),(0x3b60d12b92b0c27794,39,50),(0x4ac88689f2bbc317d6e,39,51),(0x1c7e58efecaedae0e18e,40,53),(0x1c37f49ebf545e5f9d2,40,55),(0x9da2982b55a44f84ee,41,55),(0xd9301db6da0803da2f96,45,45),(0xa467d804bc6b8b57fde0,45,50),(0x279b529ef05c86bbb462,45,51),(0xe2debb624e430c807000,45,54),(0x4cc1f2580d29fd8ece9c,48,49),(0x2c216aa67ec21293d4b8,50,51),(0xb02967a947a676e62f5e,51,51),(0xdf1f1834211c1b7906af,52,55),(0x3147a305810f61725a7a,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5975 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5975

namespace W113Vega13.C00.N5976
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5976.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x4d3875f026c819a2,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020130020c04]⟩,⟨2,0x5c23b7628a94736a,0x110101011102,[.raw 2 0x35ddd5f 8 0x135020131020c04]⟩,⟨2,0x35f50e7aac913ec,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110131020c04]⟩,⟨2,0x46e4d8634d2782ba,0x1001010101120,[.raw 2 0x1f7775f 12 0x130020c0203060137020404]⟩,⟨2,0xfd74b9667836ed12,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x2e244df1b9f29c52,0x110101001120,[.raw 2 0x35ddf5f 17 0x12d0205360534021d0419021802160a0d]⟩,⟨2,0x3c4fb017820adc34,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0xb3410cc2a5703aa,0x1210111100,[.raw 2 0x3f7755f 19 0x533052f0220021d021a04180a0d0137020c04]⟩,⟨2,0x2fbcf7f8f9314864,0x10120101100,[.raw 2 0x3ddf75f 23 0x13302053605340f2f0421041904180211060d140c1913]⟩,⟨2,0x79bebc6f3047c9fa,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x11999ffb8ebdfca2,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x79a75d0bb5977cc,0x1001010110021,[.raw 2 0x1f775fd 17 0x5360534021d0419021802160a0d012d02]⟩,⟨2,0x2de915be82a75db0,0x1011010200111,[.raw 2 0x1d77fd5 19 0x5360a22021d0218021604150f0d0134020604]⟩,⟨2,0x80b55abd25e810c,0x1010110021,[.raw 2 0x3f775fd 10 0x131020404012d020c04]⟩,⟨2,0x1d3dffa28724192a,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x14ad036b8da3880c,0x1211010000111,[.raw 2 0x1d77fd5 19 0x5360534021d02180216040e0a0d0134020604]⟩,⟨2,0x176c436ace800e44,0x1101021010011,[.raw 2 0x177ddf5 23 0x53605340f2f0421041904180211060d140c1913013302]⟩,⟨2,0xd131aa18bfeed06,0x200100111000,[.raw 2 0x3fdf57f 22 0x13402022a0128012701261421141a3c0e0a0d01af11]⟩,⟨2,0x1e964559a8efca8a,0x1211011000111,[.raw 2 0x1d75fd5 22 0x22a0128012701261421141a3c0e0a0d01af11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5976.length) := [(0x38a82a7c990f178d8,3,13),(0x417027d6b0d9956c,3,14),(0x2c4f073e1038b1b44,3,26),(0xae806a3c8244392,3,38),(0x2b2e11d805721be30,3,54),(0x1c666755ba42c8988,10,23),(0x93a637582060ccc0,10,25),(0x9866c883fb8c8b00,12,14),(0x7008a7f9a76624a4,12,15),(0x3bbd355fb26ede680,12,26),(0x1e32f70a2e88d134,12,31),(0x35d29075ebe11c8,12,38),(0x261a281fee7bc4a8,13,13),(0x1057fc54d62eb67c,13,23),(0x6a65a116c93b210c,13,29),(0xa377a36ad42dfb6,13,40),(0xcca180e41447cda8,13,47),(0x2873cd59205aa3a6,13,53),(0x4c28394a47510074,14,23),(0x3343255cbc889ce4,14,46),(0x425bb992277c019e,14,51),(0x400187876c4d71f2,14,52),(0x1e691556503858144,14,54),(0x49d31bac10306660,17,46),(0x71236fb2347d42aa,20,45),(0xc7ed1cce9deaae50,20,53),(0xc18117e3e3dd0546,22,45),(0xd447c9c9d1d74c50,22,48),(0x15aaabdce95c51bc4,22,51),(0xe3333aadd21644c4,22,54),(0x4083252524764648,23,32),(0xe479d146c51fdfe,24,38),(0x153e96f678829b20,24,39),(0x17767bd27641ae14,24,40),(0x509dfde1eee5b9ee,24,45),(0xcc569b192605df22,24,46),(0x1f264bb982250e96,24,47),(0x5c85baf8d0e10044,24,51),(0x896601de4ea352d2,24,52),(0xc2694145630cb000,24,54),(0x1192d12eebbc1d294,25,35),(0x2495b95ab73bb85b8,26,52),(0xc74def546543990,27,45),(0x5415ca066038f0b4,29,45),(0x11c39b0140eb4c4d0,29,46),(0x17acb4c272c7e040,32,32),(0x166794f9d5f8f3d4c,32,36),(0xfb9485721e36c8fa,32,46),(0x19d087ed154fead76,32,50),(0x6bb2546f8426119e,32,51),(0x1e24cba22fbfc27dc,32,52),(0x3e8eba900a529d02,32,55),(0x95e815dec3338e8,33,40),(0xac31573c260153c8,33,45),(0x7c942be9bf91448,33,52),(0xb3df8532a8a7aa5a,33,53),(0x197ce8e499e845a5c,33,55),(0x3ad459fe2f1f911d,38,45),(0x6209d4835448581,40,48),(0x25ff7dc03c896a99,40,53),(0x1fb7753b1f2b4905d,45,45),(0xa6863f9fd3517450,45,50),(0x544b79db49b37430,45,51),(0x34b4075d028ad1e3c,45,54),(0xb902dfc0e206984f,46,48),(0x8c7dec8acacd462c,48,50),(0xb1ca86c4cb6ab34e,48,51),(0x3e8b558b011df645,48,55)]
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
theorem conclusion : AffineWireTree.Solves t5976 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5976

namespace W113Vega13.C00.N5978
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5978
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5978.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2921463e8ac7c4b071b2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x179c54360c6a5b7ab574,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404012c02]⟩,⟨2,0x1c2674c947b70d7d7af6,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13702012c022404]⟩,⟨2,0x100c4465086f0bfee312,0x1001010200110,[.raw 2 0x1f77fd7 27 0x130020c04053605340532012814241e230821021d02150a0a1e15]⟩,⟨2,0xfab9bcf8a321bd406d0,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0x6ff16f1bab9f77e75be,0x110101011102,[.raw 2 0x35ddd5f 8 0x135020131020c04]⟩,⟨2,0x1dbcde4b122ca6943c8,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110131020c04]⟩,⟨2,0x773b6cc8063f47a84a0,0x1010120101100,[.raw 2 0x1ddf75f 23 0x133020c040535053405300a2f022102190218040d0f11]⟩,⟨2,0x67a685ed44cfa7955f0,0x1110101001120,[.raw 2 0x15ddf5f 10 0x12d020c040131020404]⟩,⟨2,0xb30d1e07df0bdba0de,0x110102011101,[.raw 2 0x35dfd5d 6 0x13502012e02]⟩,⟨2,0xef122f8e705d2ac8eb6,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020130020c04]⟩,⟨2,0xcdbf76b30e8f57409a6,0x1010200011,[.raw 2 0x3f77ff5 31 0x1310201261e2152200a1914150a1414120a110a10140f0a0d02e80c01ff19]⟩,⟨2,0xaa3890ae40186d91c06,0x101021010011,[.raw 2 0x377ddf5 23 0x535053405300a2f022102190218040d0f110133020c04]⟩,⟨2,0x66406eb3d924c312d60,0x10110201100,[.raw 2 0x3dd7f5f 27 0x133020a340532052e14230221061d021a04190211040e1e0c1417]⟩,⟨2,0x2ed7c7119d851bb3b4a,0x211011000111,[.raw 2 0x3d75fd5 21 0x53505300a2c0220021b021a040e140f0134020c04]⟩,⟨2,0x64ce6481d43d23128ae,0x1211011000111,[.raw 2 0x1d75fd5 22 0x22a0128012701261421141a3c0e0a0d01af11013402]⟩,⟨2,0x726d224b5ad9c3d9fa6,0x1200100111000,[.raw 2 0x1fdf57f 21 0x134020c04053505300a2c0220021b021a040e140f]⟩,⟨2,0x159996efcfbd2cea140,0x110121000011,[.raw 2 0x35ddff5 8 0x12c022404013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5978.length) := [(0xda8ddd5434100ca45db8,3,13),(0xdde51b83f52f819428e4,12,26),(0x297759b06a107fb8fb10,12,33),(0x1974948add2a139b74aa,12,38),(0x8230301547a49ff6728,13,13),(0x571273a1d3503116dac,13,29),(0x218a17b90246f6c55b28,13,47),(0x1112b2ba02c9d851b754,14,14),(0xce900211405b610dd68,14,22),(0x5efb2177cd58d01b228,14,31),(0x5e55c5fb1e642d9d8346,14,45),(0x19e04e097ccd700f07b0,14,47),(0x1a5561126e298255b098,14,49),(0x7e277a75996409a7516,15,54),(0x8165d1702e0fec71d7e,16,50),(0x85ef2904d2e7d592c1f0,17,36),(0x31931fc4142e89249c3e,17,52),(0x12d85dd3dc11812814a6,18,48),(0x9a155f71679f26d28c8,20,24),(0x1a94deddadc2ac7487ee,20,45),(0x1ee9189662046ee161ea,20,51),(0x1f205401743486625c82,21,50),(0x227b0dea92a1501cff68,22,24),(0x73d9a856e251d944420,22,26),(0x574faa9f4ef936863a4,22,31),(0x192499ca793c9af22aa4,22,33),(0x12d94b6e4367f1a2e24c,22,36),(0x6bab54b60596aebccde,22,48),(0xa9d6bf4ab51c98c9b4a,22,51),(0x153d58b568dc151b5634,23,29),(0x11e5d8115e1ce5900326,23,53),(0x7609ce2d5fb40a2af4,24,29),(0x59aac242a04e073872c4,24,45),(0x1625eb38cc33f06dcf9a,24,46),(0x833debf2eb506df852c,24,54),(0xb7389ff274b9bea14fc,25,25),(0x33dbf94265297682986c,25,55),(0x8fe820f5705694f7d958,26,52),(0x58ffb0917abc8c8a7a,29,38),(0x1b0cea26d8b34a9f0f56,29,45),(0x1fb55d323fa93585b632,29,46),(0xd08e0e23d7c1964a432,29,47),(0x196da28d818968b8c926,29,54),(0x1c83963c8007b95d0e72,31,45),(0x17e39cfa6362d7b83258,31,50),(0x1a8b7faf2f9aa1145a7e,31,51),(0x3a515c05ee00aa2c1678,32,36),(0x77f1410dda19de2094c,32,49),(0x21e5d4707ee05e13ac04,32,50),(0x13af4727e170ededfea6,32,52),(0x44b44a46cab93b4649ea,32,54),(0x3ef61d74cb1d7f120e8,33,33),(0x1f1f6402eba985de50ac,33,36),(0x23ebc4d2f58bfe17b6ec,33,45),(0x174a94a1d4458c4a6f30,33,50),(0x49cbe8b21e1cff26e7f2,33,52),(0x70549b93269d917e5e70,36,50),(0x80542099974d09ca09f,38,52),(0x2ae1e8337dcb8602ff,38,54),(0x176934e4695aabe8c39,39,48),(0x1f3ca18a861d1bfa02f,39,51),(0x29cff0e81f52fce7888,40,48),(0xecf02f84fb6f0d93cab,40,53),(0x30abffca0b9b6486dd6,40,55),(0x5adf116a959a39f4e11,41,54),(0x31562459ac91e8ceb1,41,55),(0x2e2c29cf5939b9dcfb,42,50),(0x10445f9a98ac4387eaa,42,51),(0x42419889fe57e70fdfaf,45,45),(0x3f58089f9617e172e38,46,55),(0x318bb8dba473fadf4413,48,49),(0x4036c6f839fd3b8f08bf,48,50),(0x393248d0acbf53f8be09,51,51),(0x5bcf5f1c5afe60f3f1a,52,52)]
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
theorem conclusion : AffineWireTree.Solves t5978 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5978

namespace W113Vega13.C00.N5979
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5979
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5979.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x711e3931928ac,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x29c9c42ed937e,0x110101011102,[.raw 2 0x35ddd5f 8 0x135020131020c04]⟩,⟨2,0x280dcdb11def2,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x1097b9e633340,0x110101011201,[.raw 2 0x35ddd7d 8 0x135020130020c04]⟩,⟨2,0xaaa085b2c34,0x1210111100,[.raw 2 0x3f7755f 19 0x533052f0220021d021a04180a0d0137020c04]⟩,⟨2,0x35d6ad05dcb04,0x110201000111,[.raw 2 0x35fdfd5 25 0x137020204053705360534053305310618040d140c0a030f13]⟩,⟨2,0x345a474dba36,0x1001210111000,[.raw 2 0x1f7757f 25 0x53705360534053305310618040d140c0a030f130137020204]⟩,⟨2,0x39480a2e75e4,0x1001010200110,[.raw 2 0x1f77fd7 33 0x130020c0401e1377d3501e134643204291528782101aa2001821901821605ee15]⟩,⟨2,0x740a0c115faa,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d020131020c020406]⟩,⟨2,0xadc6e87136aa,0x1001010101120,[.raw 2 0x1f7775f 12 0x130020c0203060137020404]⟩,⟨2,0xb28ed0c9c022,0x110100211100,[.raw 2 0x35dfd5f 21 0x12b020a04053705320a2e041902170216020e140f]⟩,⟨2,0x20fb5cbec6f70,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x1952ac584386c,0x10120101100,[.raw 2 0x3ddf75f 19 0x133020a2f052b022102190218040d140c0f0f]⟩,⟨2,0x13bc382f0726,0x10120111100,[.raw 2 0x3ddf55f 10 0x133020404012f020c04]⟩,⟨2,0x44c8e18c3c0c,0x1010110021,[.raw 2 0x3f775fd 10 0x131020404012d020c04]⟩,⟨2,0x65d04e1e33f2,0x1001010110021,[.raw 2 0x1f775fd 10 0x131020c020406012d02]⟩,⟨2,0x1ae7570d8d638,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x17d52a556f696,0x1011010200111,[.raw 2 0x1d77fd5 14 0x130020c020a0200080134020604]⟩,⟨2,0x3b7b74a97290,0x101021010011,[.raw 2 0x377ddf5 23 0x535053405300a2f022102190218040d0f110133020c04]⟩,⟨2,0x11b076f13f1b8,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x3073b8a0b8a4,0x1011010200011,[.raw 2 0x1d77ff5 12 0x131020c020a06012b020604]⟩,⟨2,0xb23b1f3a3a24,0x1001011200011,[.raw 2 0x1f75ff5 21 0x53705320a2e041902170216020e140f012b020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5979.length) := [(0x228b93a2f27798,3,13),(0xae3aab92a1c8,3,15),(0x973ef6e9a3014,3,33),(0x72269c3965b8,12,14),(0x471837b526b0,12,15),(0x471837b526b0,12,17),(0x2196973dc9c8f4,12,26),(0xb3b8564223f50,12,32),(0x5dc304879c98,12,38),(0x2106135c3efbc,13,13),(0x102085b0abc00,13,24),(0x13f3f7db21bbc,13,29),(0x657c4c2da702,13,40),(0x371f1fcf142cc,13,47),(0x34dbca81c3aee,13,53),(0x18b61f5cdf6f2,13,54),(0xadd95ad03f04,14,14),(0x32759592651b0,14,16),(0x28bd86a0fbccc,14,22),(0x713b77b41508,14,26),(0x1240a4fa0b210,14,33),(0x87d265ac0ba56,14,45),(0x52699997fe50,14,50),(0x1d9eca33806ba,14,52),(0x338deaed48ff0,15,45),(0x8770438f7cae,16,53),(0x2ddc7b4e2456c,22,24),(0x18a66277c59fc,22,31),(0x5ba5ae7aefcc0,22,33),(0x6c9c5146c22a4,22,36),(0x483bba3d68ab2,22,48),(0x98e491d25a8f2,22,51),(0xe6e6dd8b2454,22,53),(0xcc52a9663b10,24,38),(0x4d3e9307aa30,24,39),(0x9bce78d71fe6,24,40),(0xf5913e8e43874,24,45),(0x589fa7c544b0,24,46),(0x338deaed48ff0,24,51),(0xbf7d347e13020,24,52),(0x15afe64ef0998,25,29),(0xbe8f43d22328,25,35),(0x6f7f1b013e35e,25,54),(0xd938a28d84548,26,35),(0xe75e9876fd57a,26,52),(0x2b16e6b451342,29,46),(0x45f616fbbb7bc,32,36),(0x5aefacb8dccc6,32,46),(0x793fbbd4a827a,32,50),(0x8da62853a8570,32,51),(0x15c6c09465eaec,32,52),(0x7d1348e43d15e,32,54),(0xc3ca7f591bf96,32,55),(0xc48d7c648e390,33,45),(0x52a808fcb67b0,33,52),(0x132049a339d4a4,33,55),(0x109067ef389df,38,45),(0xecf26aea2492,40,53),(0x2271ea0365a,42,48),(0x5e216ea08e01f,45,50),(0x2cd1ec0112f70,46,48),(0x2c6f22d1382e,48,48),(0x325fd05b39fcc,48,50),(0x216ade5ea80fc,48,55)]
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
theorem conclusion : AffineWireTree.Solves t5979 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5979

namespace W113Vega13.C00.N5982
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5982
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5982.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,4315,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,9868,0x110101011120,[.raw 2 0x35ddd5f 19 0x535052d042102200218020d0a0d0135020004]⟩,⟨2,310,0x1001010100020,[.raw 2 0x1f777ff 20 0x13502012a01290128012701265a21141a01af0f]⟩,⟨2,5676,0x1001010200111,[.raw 2 0x1f77fd5 14 0x130020c0200060134020a020606]⟩,⟨2,4783,0x1211011000111,[.raw 2 0x1d75fd5 22 0x22a0128012701261421141a3c0e0a0d01af11013402]⟩,⟨2,2968,0x1011010200111,[.raw 2 0x1d77fd5 14 0x130020c020a0200080134020604]⟩,⟨2,195,0x10120111100,[.raw 2 0x3ddf55f 10 0x133020404012f020c04]⟩,⟨2,10924,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,1697,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5982.length) := [(72430,2,29),(54300,2,45),(0x2a5d5,2,52),(0x44b1f,2,53),(0x71d7c,2,55),(15250,3,3),(28330,3,13),(29230,3,14),(65710,3,24),(16030,3,29),(3775,3,38),(10375,3,44),(14850,3,51),(69325,3,52),(0x1f112,4,12),(64800,6,29),(12360,10,14),(32450,10,24),(6150,10,25),(56180,10,33),(22675,10,47),(79725,10,51),(0x200b2,10,55),(20180,12,13),(10090,12,24),(63610,12,26),(10090,12,32),(32500,12,33),(3216,13,24),(4,13,33),(13572,14,14),(12200,14,22),(12310,14,33),(3075,14,45),(3075,14,50),(5045,14,51),(2596,22,22),(9894,22,33),(3075,22,45),(5030,22,47),(16685,22,49),(3075,22,50),(5045,22,51),(4480,23,24),(7402,24,29),(16532,24,33),(23150,24,36),(7660,24,45),(14275,24,52),(3540,24,53),(11975,24,54),(2460,29,32),(2464,29,33),(8018,32,32),(310,32,40),(3075,32,52),(7750,32,53),(11195,32,55),(19746,33,33),(11205,33,51),(35475,33,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5982 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5982

namespace W113Vega13.C00.N5983
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5983
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5983.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x512864,0x1001010101120,[.raw 2 0x1f7775f 12 0x130020c0203060137022404]⟩,⟨2,0x23ae89,0x110101011120,[.raw 2 0x35ddd5f 19 0x535052d042102200218020d0a0d0135020004]⟩,⟨2,0x3d8a30,0x1001010100120,[.raw 2 0x1f777df 12 0x130020c0401370224020306]⟩,⟨2,0x21e93c,0x110101011021,[.raw 2 0x35ddd7d 12 0x13702240203060130020c04]⟩,⟨2,0x7e2a93,0x200100111100,[.raw 2 0x3fdf55f 8 0x12b02012c020c04]⟩,⟨2,0x300398,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110135020004]⟩,⟨2,0x2c7a2d,0x110101010021,[.raw 2 0x35dddfd 12 0x1370224040130020c020306]⟩,⟨2,0x74e37,0x1001010110021,[.raw 2 0x1f775fd 10 0x1350204020006012d02]⟩,⟨2,0x82046,0x211011000111,[.raw 2 0x3d75fd5 21 0x5370533052f0220021b021a040e0f0f0134020c04]⟩,⟨2,0x30ef7d,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12c020c04012b02]⟩,⟨2,0x584ebe,0x1211011000111,[.raw 2 0x1d75fd5 22 0x22a0128012701261421141a3c0e0a0d01af11013402]⟩,⟨2,0x3dd7d,0x1001010110020,[.raw 2 0x1f775ff 10 0x135020404012d020004]⟩,⟨2,0x805fdb,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13602012c02]⟩,⟨2,0x2940a,0x1011010200111,[.raw 2 0x1d77fd5 14 0x130020c020a0200080134020604]⟩,⟨2,0x82046,0x1010110021,[.raw 2 0x3f775fd 10 0x131020404012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5983.length) := [(0x14e55ba,0,13),(0x5e5a925,0,54),(0x59e0ca,2,36),(0x2c9796a,2,45),(0x3e0dded,2,50),(0x2c084a4,2,51),(0x28db0a1,2,52),(0x77eda90,2,53),(0x84713fc,3,3),(0x1379f5a,3,13),(0x2d91168,3,14),(0x1a687ee,3,22),(0x16a8a0,3,32),(0x10f464,3,38),(0x138a887,3,51),(0x6cc4d3,3,52),(0x3ed564a,6,29),(0x130c595,6,51),(0x24ae6e,10,33),(0x9a22ac,12,13),(0x37e367a,12,14),(0x83432,12,21),(0x17fc816,12,24),(0x934e50,12,25),(0x3850ad6,12,26),(0xa3d61c,12,32),(0x566aee0,12,33),(0x8dc60c,14,14),(0x57464,14,22),(0xa72add,14,45),(0x10c114b,14,51),(0x52cae2,17,51),(0x5da1ee,18,24),(0x1b778c,21,23),(0x926c1f,21,45),(0x4dc141,21,50),(0x8a6810,22,24),(0x14f571c,22,47),(0x144cfa4,22,51),(0x2d6fef,22,52),(0xf9fa47,22,54),(0x1ba70a,23,32),(0x12deea1,23,55),(0x4dfe9a,24,25),(0xca2aa,24,29),(0x24e322,24,32),(0x29959c,24,33),(0x491162c,24,36),(0x78cd5,24,40),(0x18625c6,24,46),(0x1ad9fc5,24,52),(0x20afda,24,53),(0x196838,26,51),(0x42ddf2,29,33),(0x25b46fc,32,36),(0x4a2fc2,32,50),(0x15ead52,32,51),(0x8f515b,32,53),(0x63fca9,32,54),(0x66a20a,33,33),(0xfba1ee,33,51),(0x29b440a,33,52),(0xcb26d6,36,55),(0x30df86,45,51),(0xcb26d6,47,55),(0x30df86,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5adfde,![3,3,1,-3,-4,0,-3,4,-2,2,1,-4,2]),(0xd9aec2,![0,0,0,0,1,-4,0,2,3,0,1,0,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t5983 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5983

namespace W113Vega13.C00.N5984
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5984.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x9564d28739806,0x1001210111000,[.raw 2 0x1f7757f 27 0x53505340533021d04180217020d0a0c0a030f1301360224020206]⟩,⟨2,0x37124c6f66198,0x1001010101120,[.raw 2 0x1f7775f 14 0x135020302020601360224020406]⟩,⟨2,0xb0c9dcaa13d42,0x200100111100,[.raw 2 0x3fdf55f 32 0x12b0203a93603a9351528042701d21f2816281301d20e01fa0d06d20c0ca715]⟩,⟨2,0x2f06a6018382e,0x1001010100120,[.raw 2 0x1f777df 25 0x1350202040536053505340a2406210217020d0a0a0a030f13]⟩,⟨2,0xcdf4381032860,0x1001010110021,[.raw 2 0x1f775fd 10 0x131020c020406012d02]⟩,⟨2,0x43d9a2456fa68,0x1210111100,[.raw 2 0x3f7755f 27 0x53305310530052f04210220021c0a18020d141301360224020c06]⟩,⟨2,0x10ccde1cf8a282,0x110201000111,[.raw 2 0x35fdfd5 27 0x1360224020206053505340533021d04180217020d0a0c0a030f13]⟩,⟨2,0x2ded360afebc2,0x1001010100020,[.raw 2 0x1f777ff 20 0x13502012a01290128012701265a21141a01af0f]⟩,⟨2,0xe1578f530afde,0x1001010200011,[.raw 2 0x1f77ff5 24 0x131020c04012a012901280127012614214620141a01af11]⟩,⟨2,0x7918171d57380,0x110100211100,[.raw 2 0x35dfd5f 23 0x12b020a04053605320a2e0a24041902170216020e1411]⟩,⟨2,0x10fab9041f7110,0x110201000011,[.raw 2 0x35fdff5 24 0x136022404012a01290128012701261421141a461801af11]⟩,⟨2,0x487ec3444eb8c,0x110101011120,[.raw 2 0x35ddd5f 19 0x535052d042102200218020d0a0d0131020c04]⟩,⟨2,0x905edbfddf8ea,0x2110111100,[.raw 2 0x3fd755f 25 0x53305310530052f04210220021c0a18020d14130136020c04]⟩,⟨2,0x8de4851317b0,0x20110111100,[.raw 2 0x3fd755f 10 0x1330204040136020c04]⟩,⟨2,0x71131d5f1f40e,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110131020c04]⟩,⟨2,0x150f5872fe4310,0x1211011000011,[.raw 2 0x1d75ff5 32 0x3a93603a9351528042701d21f2816281301d20e01fa0d06d20c0ca715012b02]⟩,⟨2,0x1984fe11e54e,0x1112001000011,[.raw 2 0x15fdff5 25 0x136020c04053305310530052f04210220021c0a18020d1413]⟩,⟨2,0xb2ffde480530,0x1010111120,[.raw 2 0x3f7755f 14 0x130020402030601360224020c06]⟩,⟨2,0x2afef7843bc54,0x10120101100,[.raw 2 0x3ddf75f 21 0x133020534052f022102190218020e020d0a0c0a11]⟩,⟨2,0x2e61615f9bd84,0x10120111100,[.raw 2 0x3ddf55f 10 0x133020404012f020c04]⟩,⟨2,0x32e08738a0b22,0x1211001000011,[.raw 2 0x1d7dff5 23 0x136020c040533052f0f2b021f02190218020f020d0f11]⟩,⟨2,0x1b512f4b3cc26,0x1011010200111,[.raw 2 0x1d77fd5 14 0x131020c020a0202080134020604]⟩,⟨2,0x15e40dbc1efe6,0x200100111000,[.raw 2 0x3fdf57f 22 0x13402012a01290128012701261421141a460e01af11]⟩,⟨2,0x101fd5e236456,0x100101211000,[.raw 2 0x37ddd7f 14 0x1340206040131020c020a020208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5984.length) := [(0x8a7913a07a6ef0,3,13),(0x4898f7f5abc88,3,24),(0x4de3d0b5cd27d0,3,31),(0x3e1974f686930,3,38),(0x1ecead32b99728,6,29),(0x24a7561030354,6,39),(0x51bcc2957a678,6,40),(0x492f12f157eff0,12,13),(0x90b002f4ad26d0,12,26),(0x25fc945e323d94,12,33),(0x358c3945a86d4,13,13),(0x12f1bcca099bc,13,14),(0x78cbf176411c,13,33),(0x323520eab28b4,13,40),(0x2f169fb9b5b802,13,54),(0x5c5aacf36aca0,14,14),(0xcd67d50cfcfb4,14,16),(0xac497af45cf48,14,22),(0xdbec3089358e0,14,31),(0xdcf86ceb08a74,14,45),(0xe6e2b0608af90,14,52),(0x2ea1f53fa61792,14,53),(0x3582123359cf3e,14,54),(0x5b435fa41890,18,25),(0x1d797823a5668,21,25),(0x2e9923ce8fee4,21,36),(0x163c16573b7ee,21,51),(0x2e430ad657d74c,22,36),(0x1f944d38709ef8,22,47),(0x39ac2180aded78,22,51),(0x43e552d8af0ec,23,25),(0x46938174a8012,24,38),(0x2e1810f34a8b0,24,40),(0x561c4c65cba8e4,24,46),(0x3c1af08edf1fee,24,54),(0xb17b7b243c0b0,25,25),(0x51a93bbeb528a,25,50),(0x1eb143068819f4,25,53),(0x6bbfeffc1ab55e,25,54),(0x1188e50ef4c56c,26,26),(0x10bbc7cc21c40a,26,51),(0x2e2b6951f208aa,26,52),(0x4dbff7659c26,28,51),(0x4dbff7659c26,30,51),(0x16e428f0826b8a,31,51),(0x6fdfeaed033e0,31,54),(0x10773b7da1161c,32,32),(0x4fa663ba94d2c,32,36),(0xc65f2c7f9cb4,32,40),(0x1c034841da8376,32,46),(0x5233cf07f12e6,32,50),(0x13547e6072f5f6,32,51),(0x4b652bcc713754,32,52),(0xa95f1f0c20cb8,32,53),(0x2ce3204e68fc6c,32,54),(0x50cd62f2b626b4,33,36),(0xe16b1e9a72fb4,33,45),(0x4619e81d1d5622,33,54),(0x30a5f644fafb7,38,51),(0x22c4aa26b8b205,47,51),(0x350206c63f3a14,47,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t5984 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N5984

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve5984 : AffineWireTree.Solves t5984 goal := N5984.conclusion
theorem solve5983 : AffineWireTree.Solves t5983 goal := N5983.conclusion
theorem solve5982 : AffineWireTree.Solves t5982 goal := N5982.conclusion
theorem solve5981 : AffineWireTree.Solves t5981 goal := AffineWireTree.combine t5981 l5981 goal solve5982 solve5983
theorem solve5980 : AffineWireTree.Solves t5980 goal := AffineWireTree.combine t5980 l5980 goal solve5981 solve5984
theorem solve5979 : AffineWireTree.Solves t5979 goal := N5979.conclusion
theorem solve5978 : AffineWireTree.Solves t5978 goal := N5978.conclusion
theorem solve5977 : AffineWireTree.Solves t5977 goal := AffineWireTree.combine t5977 l5977 goal solve5978 solve5979
theorem solve5976 : AffineWireTree.Solves t5976 goal := N5976.conclusion
theorem solve5975 : AffineWireTree.Solves t5975 goal := N5975.conclusion
theorem solve5974 : AffineWireTree.Solves t5974 goal := AffineWireTree.combine t5974 l5974 goal solve5975 solve5976
theorem solve5973 : AffineWireTree.Solves t5973 goal := AffineWireTree.combine t5973 l5973 goal solve5974 solve5977
theorem solve5972 : AffineWireTree.Solves t5972 goal := AffineWireTree.combine t5972 l5972 goal solve5973 solve5980
theorem solve5971 : AffineWireTree.Solves t5971 goal := N5971.conclusion
theorem solve5970 : AffineWireTree.Solves t5970 goal := N5970.conclusion
theorem solve5969 : AffineWireTree.Solves t5969 goal := AffineWireTree.combine t5969 l5969 goal solve5970 solve5971
theorem solve5968 : AffineWireTree.Solves t5968 goal := N5968.conclusion
theorem solve5967 : AffineWireTree.Solves t5967 goal := N5967.conclusion
theorem solve5966 : AffineWireTree.Solves t5966 goal := N5966.conclusion
theorem solve5965 : AffineWireTree.Solves t5965 goal := AffineWireTree.combine t5965 l5965 goal solve5966 solve5967
theorem solve5964 : AffineWireTree.Solves t5964 goal := AffineWireTree.combine t5964 l5964 goal solve5965 solve5968
theorem solve5963 : AffineWireTree.Solves t5963 goal := N5963.conclusion
theorem solve5962 : AffineWireTree.Solves t5962 goal := AffineWireTree.combine t5962 l5962 goal solve5963 solve5964
theorem solve5961 : AffineWireTree.Solves t5961 goal := N5961.conclusion
theorem solve5960 : AffineWireTree.Solves t5960 goal := N5960.conclusion
theorem solve5959 : AffineWireTree.Solves t5959 goal := N5959.conclusion
theorem solve5958 : AffineWireTree.Solves t5958 goal := AffineWireTree.combine t5958 l5958 goal solve5959 solve5960
theorem solve5957 : AffineWireTree.Solves t5957 goal := AffineWireTree.combine t5957 l5957 goal solve5958 solve5961
theorem solve5956 : AffineWireTree.Solves t5956 goal := AffineWireTree.combine t5956 l5956 goal solve5957 solve5962
theorem solve5955 : AffineWireTree.Solves t5955 goal := AffineWireTree.combine t5955 l5955 goal solve5956 solve5969
theorem solve5954 : AffineWireTree.Solves t5954 goal := AffineWireTree.combine t5954 l5954 goal solve5955 solve5972
theorem solve5953 : AffineWireTree.Solves t5953 goal := N5953.conclusion
theorem solve5952 : AffineWireTree.Solves t5952 goal := N5952.conclusion
theorem solve5951 : AffineWireTree.Solves t5951 goal := AffineWireTree.combine t5951 l5951 goal solve5952 solve5953
theorem solve5950 : AffineWireTree.Solves t5950 goal := N5950.conclusion
theorem solve5949 : AffineWireTree.Solves t5949 goal := AffineWireTree.combine t5949 l5949 goal solve5950 solve5951
theorem solve5948 : AffineWireTree.Solves t5948 goal := N5948.conclusion
theorem solve5947 : AffineWireTree.Solves t5947 goal := N5947.conclusion
theorem solve5946 : AffineWireTree.Solves t5946 goal := N5946.conclusion
theorem solve5945 : AffineWireTree.Solves t5945 goal := N5945.conclusion
theorem solve5944 : AffineWireTree.Solves t5944 goal := AffineWireTree.combine t5944 l5944 goal solve5945 solve5946
theorem solve5943 : AffineWireTree.Solves t5943 goal := AffineWireTree.combine t5943 l5943 goal solve5944 solve5947
theorem solve5942 : AffineWireTree.Solves t5942 goal := N5942.conclusion
theorem solve5941 : AffineWireTree.Solves t5941 goal := N5941.conclusion
theorem solve5940 : AffineWireTree.Solves t5940 goal := AffineWireTree.combine t5940 l5940 goal solve5941 solve5942
theorem solve5939 : AffineWireTree.Solves t5939 goal := AffineWireTree.combine t5939 l5939 goal solve5940 solve5943
theorem solve5938 : AffineWireTree.Solves t5938 goal := AffineWireTree.combine t5938 l5938 goal solve5939 solve5948
theorem solve5937 : AffineWireTree.Solves t5937 goal := AffineWireTree.combine t5937 l5937 goal solve5938 solve5949
theorem solve5936 : AffineWireTree.Solves t5936 goal := N5936.conclusion
theorem solve5935 : AffineWireTree.Solves t5935 goal := N5935.conclusion
theorem solve5934 : AffineWireTree.Solves t5934 goal := AffineWireTree.combine t5934 l5934 goal solve5935 solve5936
theorem solve5933 : AffineWireTree.Solves t5933 goal := N5933.conclusion
theorem solve5932 : AffineWireTree.Solves t5932 goal := AffineWireTree.combine t5932 l5932 goal solve5933 solve5934
theorem solve5931 : AffineWireTree.Solves t5931 goal := N5931.conclusion
theorem solve5930 : AffineWireTree.Solves t5930 goal := AffineWireTree.combine t5930 l5930 goal solve5931 solve5932
theorem solve5929 : AffineWireTree.Solves t5929 goal := N5929.conclusion
theorem solve5928 : AffineWireTree.Solves t5928 goal := N5928.conclusion
theorem solve5927 : AffineWireTree.Solves t5927 goal := N5927.conclusion
theorem solve5926 : AffineWireTree.Solves t5926 goal := AffineWireTree.combine t5926 l5926 goal solve5927 solve5928
theorem solve5925 : AffineWireTree.Solves t5925 goal := N5925.conclusion
theorem solve5924 : AffineWireTree.Solves t5924 goal := AffineWireTree.combine t5924 l5924 goal solve5925 solve5926
theorem solve5923 : AffineWireTree.Solves t5923 goal := AffineWireTree.combine t5923 l5923 goal solve5924 solve5929
theorem solve5922 : AffineWireTree.Solves t5922 goal := AffineWireTree.combine t5922 l5922 goal solve5923 solve5930
theorem solve5921 : AffineWireTree.Solves t5921 goal := N5921.conclusion
theorem solve5920 : AffineWireTree.Solves t5920 goal := N5920.conclusion
theorem solve5919 : AffineWireTree.Solves t5919 goal := AffineWireTree.combine t5919 l5919 goal solve5920 solve5921
theorem solve5918 : AffineWireTree.Solves t5918 goal := AffineWireTree.combine t5918 l5918 goal solve5919 solve5922
theorem solve5917 : AffineWireTree.Solves t5917 goal := N5917.conclusion
theorem solve5916 : AffineWireTree.Solves t5916 goal := N5916.conclusion
theorem solve5915 : AffineWireTree.Solves t5915 goal := AffineWireTree.combine t5915 l5915 goal solve5916 solve5917
theorem solve5914 : AffineWireTree.Solves t5914 goal := N5914.conclusion
theorem solve5913 : AffineWireTree.Solves t5913 goal := N5913.conclusion
theorem solve5912 : AffineWireTree.Solves t5912 goal := AffineWireTree.combine t5912 l5912 goal solve5913 solve5914
theorem solve5911 : AffineWireTree.Solves t5911 goal := AffineWireTree.combine t5911 l5911 goal solve5912 solve5915
theorem solve5910 : AffineWireTree.Solves t5910 goal := N5910.conclusion
theorem solve5909 : AffineWireTree.Solves t5909 goal := N5909.conclusion
theorem solve5908 : AffineWireTree.Solves t5908 goal := AffineWireTree.combine t5908 l5908 goal solve5909 solve5910
theorem solve5907 : AffineWireTree.Solves t5907 goal := N5907.conclusion
theorem solve5906 : AffineWireTree.Solves t5906 goal := N5906.conclusion
theorem solve5905 : AffineWireTree.Solves t5905 goal := AffineWireTree.combine t5905 l5905 goal solve5906 solve5907
theorem solve5904 : AffineWireTree.Solves t5904 goal := N5904.conclusion
theorem solve5903 : AffineWireTree.Solves t5903 goal := N5903.conclusion
theorem solve5902 : AffineWireTree.Solves t5902 goal := AffineWireTree.combine t5902 l5902 goal solve5903 solve5904
theorem solve5901 : AffineWireTree.Solves t5901 goal := AffineWireTree.combine t5901 l5901 goal solve5902 solve5905
theorem solve5900 : AffineWireTree.Solves t5900 goal := N5900.conclusion
theorem solve5899 : AffineWireTree.Solves t5899 goal := N5899.conclusion
theorem solve5898 : AffineWireTree.Solves t5898 goal := AffineWireTree.combine t5898 l5898 goal solve5899 solve5900
theorem solve5897 : AffineWireTree.Solves t5897 goal := AffineWireTree.combine t5897 l5897 goal solve5898 solve5901
theorem solve5896 : AffineWireTree.Solves t5896 goal := AffineWireTree.combine t5896 l5896 goal solve5897 solve5908
theorem solve5895 : AffineWireTree.Solves t5895 goal := AffineWireTree.combine t5895 l5895 goal solve5896 solve5911
theorem solve5894 : AffineWireTree.Solves t5894 goal := AffineWireTree.combine t5894 l5894 goal solve5895 solve5918
theorem solve5893 : AffineWireTree.Solves t5893 goal := AffineWireTree.combine t5893 l5893 goal solve5894 solve5937
theorem solve5892 : AffineWireTree.Solves t5892 goal := AffineWireTree.combine t5892 l5892 goal solve5893 solve5954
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
    have v3090 : Valid t3090 x := by
      refine push_valid 38 t3089 ⟨l3089, false⟩ x v3089 ?_
      change 0 ≤ evalLinear l3089 x
      rw [e3089]
      exact hpos 3406 (by decide)
    have e3090 : evalLinear l3090 x = signedMass w 3357 := eval_mask w 3357 l3090 (by decide +kernel)
    have v4450 : Valid t4450 x := by
      refine push_valid 38 t3090 ⟨negLinear l3090, true⟩ x v3090 ?_
      change 0 < evalLinear (negLinear l3090) x
      rw [evalLinear_neg, e3090]
      exact neg_pos.mpr (hneg 3357 (by decide))
    have e4450 : evalLinear l4450 x = signedMass w 5436 := eval_mask w 5436 l4450 (by decide +kernel)
    have v5302 : Valid t5302 x := by
      refine push_valid 38 t4450 ⟨negLinear l4450, true⟩ x v4450 ?_
      change 0 < evalLinear (negLinear l4450) x
      rw [evalLinear_neg, e4450]
      exact neg_pos.mpr (hneg 5436 (by decide))
    have e5302 : evalLinear l5302 x = signedMass w 7513 := eval_mask w 7513 l5302 (by decide +kernel)
    have v5500 : Valid t5500 x := by
      refine push_valid 38 t5302 ⟨negLinear l5302, true⟩ x v5302 ?_
      change 0 < evalLinear (negLinear l5302) x
      rw [evalLinear_neg, e5302]
      exact neg_pos.mpr (hneg 7513 (by decide))
    have e5500 : evalLinear l5500 x = signedMass w 7516 := eval_mask w 7516 l5500 (by decide +kernel)
    have v5700 : Valid t5700 x := by
      refine push_valid 38 t5500 ⟨negLinear l5500, true⟩ x v5500 ?_
      change 0 < evalLinear (negLinear l5500) x
      rw [evalLinear_neg, e5500]
      exact neg_pos.mpr (hneg 7516 (by decide))
    have e5700 : evalLinear l5700 x = signedMass w 5842 := eval_mask w 5842 l5700 (by decide +kernel)
    have v5892 : Valid t5892 x := by
      refine push_valid 38 t5700 ⟨negLinear l5700, true⟩ x v5700 ?_
      change 0 < evalLinear (negLinear l5700) x
      rw [evalLinear_neg, e5700]
      exact neg_pos.mpr (hneg 5842 (by decide))
    exact solve5892 x (fun j => hw.nonneg _) (weights_mass w hw) v5892
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H4 := W113Vega13.PhysicalCase.solution
