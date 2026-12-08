import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1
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

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
def t0 := roots 8 true
def l0 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t565 := AffineClosure.negative t1 l1
def l565 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t643 := AffineClosure.negative t565 l565
def l643 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t911 := AffineClosure.negative t643 l643
def l911 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t912 := AffineClosure.positive t911 l911
def l912 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t1124 := AffineClosure.negative t912 l912
def l1124 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1125 := AffineClosure.positive t1124 l1124
def l1125 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1126 := AffineClosure.positive t1125 l1125
def l1126 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t1127 := AffineClosure.positive t1126 l1126
def t1128 := AffineClosure.negative t1126 l1126
def l1128 : Linear 13 := ![1,1,-1,1,1,-1,-1,1,-1,-1,1,1,-1]
def t1129 := AffineClosure.positive t1128 l1128
def t1130 := AffineClosure.negative t1128 l1128
def l1130 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1131 := AffineClosure.positive t1130 l1130
def t1132 := AffineClosure.negative t1130 l1130
def t1133 := AffineClosure.negative t1125 l1125
def l1133 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,1,-1,1,1,-1]
def t1134 := AffineClosure.positive t1133 l1133
def l1134 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t1135 := AffineClosure.positive t1134 l1134
def l1135 : Linear 13 := ![-1,1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1136 := AffineClosure.positive t1135 l1135
def t1137 := AffineClosure.negative t1135 l1135
def t1138 := AffineClosure.negative t1134 l1134
def l1138 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,-1,-1,-1,-1,1]
def t1139 := AffineClosure.positive t1138 l1138
def t1140 := AffineClosure.negative t1138 l1138
def t1141 := AffineClosure.negative t1133 l1133
def l1141 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t1142 := AffineClosure.positive t1141 l1141
def l1142 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1143 := AffineClosure.positive t1142 l1142
def t1144 := AffineClosure.negative t1142 l1142
def t1145 := AffineClosure.negative t1141 l1141
def l1145 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t1146 := AffineClosure.positive t1145 l1145
def t1147 := AffineClosure.negative t1145 l1145
def l1147 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,-1,-1]
def t1148 := AffineClosure.positive t1147 l1147
def l1148 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t1149 := AffineClosure.positive t1148 l1148
def l1149 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1150 := AffineClosure.positive t1149 l1149
def t1151 := AffineClosure.negative t1149 l1149
def l1151 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1152 := AffineClosure.positive t1151 l1151
def t1153 := AffineClosure.negative t1151 l1151
def t1154 := AffineClosure.negative t1148 l1148
def t1155 := AffineClosure.negative t1147 l1147
def t1156 := AffineClosure.negative t1124 l1124
def l1156 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1157 := AffineClosure.positive t1156 l1156
def l1157 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1158 := AffineClosure.positive t1157 l1157
def t1159 := AffineClosure.negative t1157 l1157
def t1160 := AffineClosure.negative t1156 l1156
end W113Vega13.C08

namespace W113Vega13.C08.N1127
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1127.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x584c9,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020134020704]⟩,⟨2,40826,0x2001100111000,[.raw 2 0x3f5f57f 10 0x13302012c020b020606]⟩,⟨2,0x30592,0x1001200111000,[.raw 2 0x1f7f57f 19 0x133021932012b0129141f0a1e0a1b0a0e4b0f]⟩,⟨2,78668,0x2110011000111,[.raw 2 0x35f5fd5 10 0x12c020b020606013302]⟩,⟨2,38656,0x110110201100,[.raw 2 0x35d7f5f 32 0x12f020704463441310a30022b0a230421041d041a3a19021318116401019119]⟩,⟨2,31546,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,61330,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0x212ec,0x1021011010011,[.raw 2 0x1f75df5 21 0x531052c021d02190218040d0a060a030a11012f02]⟩,⟨2,53351,0x1101011210011,[.raw 2 0x1775df5 27 0x12b01280126141e141a2a1914130a0e0a0d01d20b019b15013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1127.length) := [(4322,0,0),(7829,0,1),(7973,0,2),(8331,0,3),(8504,0,4),(8449,0,5),(8929,0,6),(8232,0,7),(8487,0,8),(8418,0,9),(8066,0,10),(8432,0,11),(8282,0,12),(4392,1,1),(9017,1,2),(8439,1,3),(7984,1,4),(8576,1,5),(7812,1,6),(8863,1,7),(8554,1,8),(8080,1,9),(7966,1,10),(0x4125a0,1,11),(8564,1,12),(0x202b40,1,25),(18265,1,29),(0x2658fe,1,31),(77436,1,40),(0xc4a5d,1,47),(0x413b17,1,51),(0x4c5a73,1,52),(5086,2,2),(8463,2,3),(7895,2,4),(9027,2,5),(8094,2,6),(8899,2,7),(9003,2,8),(7748,2,9),(6432,2,10),(8759,2,11),(8511,2,12),(0xda0da,2,51),(4153,3,3),(8310,3,4),(8288,3,5),(8252,3,6),(0x7b945c,3,7),(8278,3,8),(8259,3,9),(8294,3,10),(0x34bb09,3,11),(0x85495e,3,12),(0xf4a54,3,14),(71808,3,18),(0x9db9d,3,24),(0x1e9a2,3,43),(0x25f308,3,45),(0x2c089,3,46),(0x9b4d6,3,50),(9616,3,51),(4364,4,4),(8404,4,5),(7995,4,6),(8973,4,7),(8467,4,8),(8182,4,9),(8283,4,10),(8578,4,11),(8585,4,12),(4243,5,5),(8137,5,6),(8418,5,7),(8481,5,8),(8042,5,9),(7543,5,10),(8405,5,11),(8320,5,12),(5400,6,6),(6052,6,7),(8117,6,8),(9207,6,9),(8185,6,10),(7719,6,11),(7489,6,12),(0x454f5,6,51),(4974,7,7),(8399,7,8),(7377,7,9),(7937,7,10),(8668,7,11),(8836,7,12),(0x3b0b6,7,17),(42687,7,26),(0x647acb,7,35),(4241,8,8),(7992,8,9),(7526,8,10),(8374,8,11),(8253,8,12),(4444,9,9),(9010,9,10),(7973,9,11),(8057,9,12),(74480,9,38),(0x178984,9,44),(5460,10,10),(7836,10,11),(8258,10,12),(4163,11,11),(8370,11,12),(0x1490ee,11,32),(0x18a67a,11,35),(0x7187d,11,47),(0x3aea7,11,49),(4266,12,12),(0x3c603,13,52),(198,16,43),(0x19420,17,25),(0x2ea61,17,29),(15751,17,31),(0x2f30b,17,49),(77344,17,51),(2398,22,43),(0x9b405,24,25),(97541,24,31),(0x1ba2e4,24,34),(0xa723c,24,49),(0x44867,24,51),(0xc42a9,24,52),(13086,25,25),(0x4a9f7,25,29),(12385,25,30),(0x1f437,25,32),(0x14f28f,25,35),(22403,25,43),(14496,27,32),(14294,28,43),(27468,29,29),(31509,29,30),(0x25c0e,29,31),(0x2ada3,29,49),(6659,30,30),(0x46d6f,30,31),(0xdd08d,30,35),(15782,30,43),(0x1584bc,30,49),(0x12bfd7,31,35),(6240,31,43),(6256,32,34),(11404,32,47),(0x5f9b7,32,51),(5252,33,43),(0x50a0d,35,35),(0x929b6,35,44),(0x7a75fe,35,52),(82433,36,43),(15265,39,43),(2738,40,43),(69477,43,49),(58344,43,52),(0x36d48,44,44),(0x3b98a,47,47),(0x92ce4,48,51),(0x34f43,49,50),(0x69771,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1188,![9,0,26,0,-6,10,33,-22,10,1,-40,0,-9]),(1127,![2,-14,-30,0,-10,-11,40,-36,-11,24,33,-12,-11])]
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
theorem conclusion : AffineWireTree.Solves t1127 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1127

namespace W113Vega13.C08.N1129
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1129.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x46f1182f9da668d4db8f2,0x2001100111000,[.raw 2 0x3f5f57f 10 0x13302012c020b020606]⟩,⟨2,0x253dd65ef1d5992c5b6b0,0x1001200111000,[.raw 2 0x1f7f57f 19 0x133021932012b0129141f0a1e0a1b0a0e4b0f]⟩,⟨2,0x31aba4f9905af88ca3a98,0x1000100120100,[.raw 2 0x1fdf7df 10 0x1320201350209020606]⟩,⟨2,0xc1b47df4fff106251a8,0x10110201100,[.raw 2 0x3dd7f5f 12 0x131020704012e020b020106]⟩,⟨2,0x35c1f67d647e8e2ffc646,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x247a44f7767e8163ae42,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x17f501f52d39592e6295c,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x1033aa093443beeebe124,0x110211000111,[.raw 2 0x35f5fd5 19 0x1932012b0129141f0a1e0a1b0a0e4b0f013302]⟩,⟨2,0x1803fe78661306958c8be,0x1001011210001,[.raw 2 0x1f75dfd 10 0x12e020704012f020104]⟩,⟨2,0x142c2c3fd08021ddfa1bc,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0x19e5b00d63418e9a5aa2,0x1021011010011,[.raw 2 0x1f75df5 23 0x5340531052d052c021d0219020e040d0a030a13012f02]⟩,⟨2,0x1016b7fd17d8174aae10,0x1101011210001,[.raw 2 0x1775dfd 12 0x12e020b0207060131020104]⟩,⟨2,0xd348d8679d9535f8e34,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x12e020535052f0a22041e021b021802100a011411]⟩,⟨2,0x108948319a88242294940,0x110011021011,[.raw 2 0x35f5f75 10 0x1350206040132020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1129.length) := [(0x63b9f7b9c95c4628d2bb4,1,30),(0x88119dff2f3288cb978,1,32),(0x73624ac6ee9e9862d89f4,3,13),(0x5d140c98d6860e09cab68,3,16),(0x20302f769ae60696bd35d0,3,25),(0x4e362081f514ef2b2826c,3,32),(0x2c2771c90af829548be98,3,33),(0x10fd587de24afdd0c0280,3,40),(0x42b413a7bdc9531bbc550,6,33),(0x17a72647e58cd744e3afc,6,43),(0x26346e87f44053fc4bca,9,38),(0x20967509a2e68cc14880c,9,41),(0x6cbcbb218b26275395330,9,50),(0x37ea50f18418c051e2460,11,17),(0x344aee5b6f652aea9a148,11,29),(0x330a6cb3d9728864837fc,13,14),(0x27d6d42608a827444780,13,26),(0x44211d57a16cee7f610f2,13,49),(0x16fc498ac1a008ecd56a4,14,14),(0x10fe0b808fcce63adb14c,14,24),(0x11b6502b318663f5175350,14,35),(0x3919194977db6f3dc4a8,14,38),(0x1b3df61d0e73f16b91e24,14,53),(0x2fb63a78a92e10a305266,15,53),(0x3fdb2e892021ade8c9c20,16,35),(0x80415907a666bea67592e,16,53),(0xa4dc3dfc9ae1c7305138,17,17),(0x2282eba7f223f161dbc94,17,19),(0xc844b4882dc216c6a408,17,47),(0x9371a791ace641284481e,17,48),(0x2994b780d618abd6e4a4,17,53),(0xf9cfddd53b017bd81384,19,29),(0x419a0e3040c21c2a8c998,20,35),(0xefdc36f2af1e2698b4fa,22,52),(0x2fc26060d3e6f1db9cac8,22,53),(0x9f2afcfb4bf2e66d8a34,24,24),(0xe3088bbc90a289dff8d4c,24,35),(0x6ee0c550ec85895f0f418,24,49),(0x2ca5a7d6aa9eaa6e5ba06,24,51),(0x5c571d56583223b661dd8,25,25),(0x24ab341c6624b730b9fcc,25,29),(0x6541b93a7e768291c1720,25,31),(0x2ebe5222b2148c796350,25,43),(0x29142c372f29190a3cdcc,25,45),(0x2df58936b23139a3bf6c8,25,46),(0x4afa127819ce588d2fec,25,49),(0x59425ec4db72f743d6680,26,44),(0x6c77751862f618832c1f8,26,50),(0xbc69721de7f740016c80,27,29),(0x101383d88f018e99d19c4,27,50),(0xae6f5b7c953db07267ac,29,29),(0x77c6256b9979c5d2cd30,29,30),(0x1a7203486b6a519cff58,29,43),(0xf6b1a10e2391af3819b0,29,47),(0x12df03a74587158129b3a,29,50),(0x5c2c5ae32a3ef4bdbb03a,29,52),(0x164513e5434375aaaa3c0,30,31),(0x75983173d7b7ce30154,30,43),(0x20da9e18d8f61f6cf9b34,30,49),(0xaa8edcea8b7925b85940,31,33),(0xefe8bbf6c4c4075426104,31,49),(0x356aaa2f34ee7ca485fd0,31,53),(0x67e75c72560d86ca780,33,33),(0x105af6413a5cd7cd60c64,33,35),(0x44e3adc7e989b4b96d784,33,53),(0x90c65a164bb2f4545960,35,38),(0xdfe5c5058739946419ce,35,42),(0x4856fdb44c56b5279620,36,43),(0xec0e87a3f11a117616a3,38,49),(0x20ba0afe62023faf0433,38,51),(0x30b068354a2a633d7b28,38,53),(0x68b4d180e19a89fa3e3,40,43),(0xbb5ec15335e9e9e1c6d3,40,53),(0xf5f8f816665cb9216ef0,41,49),(0x7afc0298049092d34085,42,52),(0xb31705ccf89f8ac80a4,43,52),(0x1e48ca822501063f70755,47,50),(0xcda9465299f498df030b8,49,50)]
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
theorem conclusion : AffineWireTree.Solves t1129 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1129

namespace W113Vega13.C08.N1131
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1131.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1ec18f3ad06eae2029abf0,0x1001200111000,[.raw 2 0x1f7f57f 19 0x133021932012b012a141f0a1e0a1b0a0d4b0f]⟩,⟨2,0x2866787ea79f856053ee9c,0x2001100111000,[.raw 2 0x3f5f57f 10 0x13302012c020b020606]⟩,⟨2,0x2c4e333acbc6c81d0a7930,0x100100111200,[.raw 2 0x37df57f 21 0x1360205340531052d052c021d0219060e0a030a11]⟩,⟨2,0x39a693ad26989ee5cc290,0x2001101111000,[.raw 2 0x3f5d57f 8 0x12d02012c020b04]⟩,⟨2,0x1ce31252045b40e57d1fce,0x1001100211000,[.raw 2 0x1f5fd7f 31 0x13302492b242a012901280dd623142005e41e141a0a160a1302fc0e0ea117]⟩,⟨2,0x2765e1b429e6229d637336,0x20100101100,[.raw 2 0x3fdf75f 26 0x131020129012801260f21051e0f1a051405130a0e3d0d01a515]⟩,⟨2,0x8d25fef4df4390880e9c4,0x100101111200,[.raw 2 0x37dd57f 10 0x136020604012c020904]⟩,⟨2,0x50210809e2e9dbbd9e9c4,0x10100201100,[.raw 2 0x3ddff5f 23 0x13102193601280a1e0a1a16190a130a0e0a0d3c0b5013]⟩,⟨2,0xe9eab015912355b18c11c,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x7b75a7936fd2002de8fc6,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,0x1636132e3c50f3fda71db6,0x110100201100,[.raw 2 0x35dff5f 26 0x12f02012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x36289099a76a03589a6dc,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x312dd62d743a48808d476,0x1001011210001,[.raw 2 0x1f75dfd 10 0x12e020704012f020104]⟩,⟨2,0x1c2655626bb9734c9059a,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0x58c5af7e96a40be72e20,0x1101011210001,[.raw 2 0x1775dfd 12 0x12e020b0207060131020104]⟩,⟨2,0x1ddcd988688ee7b0f529b8,0x1021011010011,[.raw 2 0x1f75df5 23 0x5340531052d052c021d0219020e040d0a030a13012f02]⟩,⟨2,0x540677f68c66e58e07276,0x110011200111,[.raw 2 0x35f5fd5 31 0x492b242a012901280dd623142005e41e141a0a160a1302fc0e0ea117013302]⟩,⟨2,0x490a11edbd6c26f181c6a,0x10100201110,[.raw 2 0x3ddff57 12 0x131020104012e020b020706]⟩,⟨2,0x158c18125db081e2f36144,0x100100211100,[.raw 2 0x37dfd5f 21 0x136020531052f052c0525021d0619020e14030a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1131.length) := [(0x25e649e95be0f9e926bf24,1,16),(0x469ee15e0af1305a34b24,1,42),(0xf73648cb9e076c7884edc0,3,15),(0x26656ce303867c79cc111c,3,17),(0x23071f373fdf60b6895cb30,3,33),(0x4c4fa25b489cc3bd15d60,3,38),(0x1a91263775306f1ccf8732,3,40),(0x28d52883dae1628c583a54,3,41),(0x9c79bc3c5f0847c32686e,3,42),(0xd2e7798f46a8b18eb49e,9,42),(0x126066033550146d8d777c,13,13),(0x314fd1e9b1f39735716188,13,14),(0x2a407d792897c93f0eefc8,14,14),(0x388f8d445cce615b298412,15,51),(0x350529b7cd2bb09b369e52,15,54),(0x107b58885243c18a035874,16,26),(0xbb03e82e9e1cda4605648,16,31),(0x484655e8c0645fa8383052,16,44),(0x916cad77f2e6521a13ee8,17,17),(0x78c10661ad7bdd63366bc,18,31),(0x2eb426342afee291babdc,19,31),(0x2b4282b0196f211ac4702,20,44),(0x9b1b30fe0a5149c76def0,20,49),(0xc45ebe2fec11ae8b9440,21,25),(0x5ada44c4c50c717c8780b8,21,49),(0x30495efc4e934a8df16a38,22,44),(0x42325c4efb55596811f3a,22,52),(0xa4094f91953a8a1b27624,22,53),(0x1409ffc0cc72bbc1c970bc,23,25),(0x30a8c8b69bca68c8ddf9ce,23,49),(0x18313f69ff74dca343e0cc,24,35),(0x3c2913c2f76df50cdde6fc,25,26),(0x2462d0529a277ea97b62ac,25,31),(0xf8647fd3727524a2d7230,25,33),(0xa71e6e234a3eae24e5bb9c,25,45),(0x26efadec245ff5a489ea8a,25,49),(0x647fcb5256087437d13808,25,53),(0xd5f10a57ffb8bde53c430,26,26),(0x53a13ddc9cee6a0ea6730,26,48),(0x7397ee8658ec3b395db44,27,27),(0x99a6a24bb83c2d0856da8,27,29),(0x698957f7f303ef3b9ea00c,27,35),(0x463eb3584362ebac9f433a,28,44),(0x43eef83a083786c4c7f7b4,28,53),(0x9d32b69c7b0e0e613d4e8,29,30),(0x118fda6475ed3292e4d344,29,32),(0x1376112f4498bdff72d30,29,38),(0x6e508b1636c3e8ead79e6,29,41),(0xf6f9be6cc2f69c220d22,29,42),(0x2d028d1c58c6ecfe7a77c,29,43),(0x2c1969314fafc445dd2366,29,50),(0x37aa277f19a7df6a6b504c,30,31),(0x2aa195f0f946d84f49060,30,33),(0x262e9f33ea8d5fc535682,30,43),(0x8db29607f8077aff37dde2,30,49),(0xef5bfb69498ede152abbc,31,32),(0x4c5aa8ac044305fa29ea8,31,43),(0x2ff9c18d081e4540fbfbc,33,33),(0x666ca560d50c816669fd50,33,54),(0x54041ca02f1c0bfcac739,38,51),(0x9a0ecedeefe328120566d,38,54),(0x5ee663d0a4409f2487cf,40,43),(0x6f1e65d339a26b4d3d5da,40,44),(0x492dc389c82c5d2720f3e,40,52),(0x2d77ebc00f1cea084d43,41,49),(0xc310eee5af4b44973faf5,41,52),(0x42857e7fd2e604f9cdb4a,42,49),(0x9835703cadc6397b76ad6,42,52),(0x2739aab91b10cdb4f7766,42,54),(0x2c828c1f7cca0177e47a,43,43),(0x19636e645120156e01443,43,45),(0x4b05c1528e2c4cf0c85ad,43,51),(0x47eb518af5852822761bd,43,54)]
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
theorem conclusion : AffineWireTree.Solves t1131 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1131

namespace W113Vega13.C08.N1132
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1132.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1b1cb4ac91d99560d58,0x2001100111000,[.raw 2 0x3f5f57f 10 0x13302012c020b020606]⟩,⟨2,0xcc4894870eb1c88e44,0x1001200111000,[.raw 2 0x1f7f57f 19 0x133021932012b012a141f0a1e0a1b0a0d4b0f]⟩,⟨2,0x23076730d855be6b964,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020136020b04]⟩,⟨2,0x23c80f2d54415aa628,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x3eb23fbc2bc3184cd8,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,0x318e89cb86e0602774,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x2611a1f0aa6d3ee4d2,0x1001011210001,[.raw 2 0x1f75dfd 10 0x12e020704012f020104]⟩,⟨2,0xc8e295d0edbfb292aa,0x1021011010011,[.raw 2 0x1f75df5 17 0x5360531022102190218040d0a0d012f02]⟩,⟨2,0x1988b0c7a54962c538,0x120100110100,[.raw 2 0x37df5df 21 0xa340a320f2f0a23041d020e040d0f0f0136020304]⟩,⟨2,0x8261f9f118e54c7f34,0x110211000111,[.raw 2 0x35f5fd5 19 0x1932012b012a141f0a1e0a1b0a0d4b0f013302]⟩,⟨2,0x24456c54689a08ac28,0x10100201110,[.raw 2 0x3ddff57 12 0x131020104012e020b020706]⟩,⟨2,0x38ebc1fafd30e1f668,0x20100101100,[.raw 2 0x3fdf75f 26 0x131020129012801260f21051e0f1a051405130a0e3d0d01a515]⟩,⟨2,0x951ffd2aa85948bdd4,0x20100101110,[.raw 2 0x3fdf757 15 0x1310201041936012b0126320b1909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1132.length) := [(0x3a44787e9704fe9ea38,1,16),(0x4ea47c21ceb072f262,1,40),(0xf934faa42d92493bc,1,41),(0x45314c6272f985a4d14,3,15),(0x1368084febb794b47ac,3,16),(0x14cf5ef08c88757b65c,3,21),(0x21e23cc33458527b358,3,25),(0x2205f3254834f34acf8,3,32),(0x63f12730bd5fc7feed4,3,33),(0x934adc9c31d8938ae4,3,40),(0xd2cfea0190c01f50a6,3,41),(0x1d06c075e0b998e71d0,11,17),(0x139dadccab31093154,11,42),(0x163de09d3c552b3b4f0,13,13),(0x9a8a8b863a29588fc8,13,14),(0x1af57b576f6233e60b8,14,14),(0x6d295cc29a750eea654,14,35),(0x1180ad9b412b2586f12,14,51),(0x1597dd96681279312da,16,47),(0x4ec5846043094ec3a8,17,18),(0x1bd7d9fa771ba82418c,17,25),(0x18f6f66c0fd9f1fd014,17,31),(0xad15be2748b9939cc,17,43),(0x278f11b4cec8f4f072c,17,47),(0x2b5047a28192d37655a,17,51),(0x7b3d9132d6b97de238,18,35),(0x12a01c01fd395537a8,18,53),(0x5eec88785c51154ba,19,43),(0x2efa1ce424869fbda,19,47),(0x20847be62373f603f4,21,35),(0x1567f6238a26b32a56c,21,51),(0x81f06232150cfae290,23,35),(0x718860e34c62e81f6,23,43),(0x108436a5a64e71a9f98,23,49),(0xf4b3682b37836ec2,24,43),(0x520f706f7ac5896f4e,24,49),(0xfda82f72d42f96b4e0,24,51),(0x2426c55f19d57af810,25,25),(0xbca226dd127a064cb8,25,26),(0xf38a59c8a36b58bd30,25,29),(0x5d525277f960fa6328,25,53),(0x7651361ee433d75044,26,35),(0x1eaf15dcaefb5376b70,26,44),(0x13d9775027cb460080,27,29),(0x1aecef3790867c5ab10,27,47),(0x6c6dc65a5c4c752396,27,52),(0x10be89a92c7befa90f8,29,29),(0x39d7011fee7153a0e8,29,30),(0xc912963add207b8a4,29,42),(0x2cf652cb756d9a16bac,29,50),(0x5f33f81fdee90851ba,29,52),(0xedaff50851038af4e0,29,53),(0x1331aafacfbb6ee6dc8,30,31),(0x16808518d0f2014f8,30,43),(0x1fad9ae4fa637460f76,30,49),(0x44091ecf48d5210c4c,31,43),(0x14a1be480de1ff7ce10,31,48),(0x2ca3888ddc78f45938c,31,49),(0x10f60c58bcfe2833014,31,50),(0x337574cdd34bbd412e0,33,35),(0xb206a040cfebba590,35,40),(0x2acf3b11ed2f9a5cb4,35,41),(0xbb0c912b1c596a161c,35,42),(0x404ed9d42d9c20c6f8,36,43),(0x21e351915678558186,37,43),(0x14f346059d2aaaddc,38,49),(0x7dcee940bf4b01f505,38,51),(0x1b3f8ff9cb5a80936bd,39,52),(0x2df07c6f17580a51b,40,43),(0xa25a2440a6627806,41,43),(0x48e06df76e5a104094,41,49),(0x4211cf9bf1e66bee8b,41,52),(0x8551f0eb933b64d65b,42,52),(0x6b8f11542d598f93e6,43,51),(0x23795e8948535ea04a,43,52),(0x43bdee467786a82cf79,47,50),(0xb55c93090b7aea896a6,50,51),(0x17fda83687ec18cd458,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1132 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1132

namespace W113Vega13.C08.N1136
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1136.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,23874,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12d02013302]⟩,⟨2,0x406cc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,0x1a764,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013302]⟩,⟨2,25519,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1320201330209020306]⟩,⟨2,0x3592e,0x10110201100,[.raw 2 0x3dd7f5f 14 0x1350133013106012e020b020106]⟩,⟨2,46569,0x110110201100,[.raw 2 0x35d7f5f 12 0x1350133012f06012e020104]⟩,⟨2,0x18754,0x110112001110,[.raw 2 0x35d7f57 6 0x13402012e02]⟩,⟨2,59571,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,9322,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,10808,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302012d02]⟩,⟨2,38097,0x111011000211,[.raw 2 0x3575ff5 8 0x133020904013002]⟩,⟨2,89701,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,4649,0x1021011010011,[.raw 2 0x1f75df5 29 0x19342831192d142c012b081d101908180216080e1a0d1e034119012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1136.length) := [(7177,0,0),(14361,0,1),(14527,0,2),(14522,0,3),(14656,0,4),(14384,0,5),(14386,0,6),(14415,0,7),(14480,0,8),(14462,0,9),(14694,0,10),(14578,0,11),(14610,0,12),(7249,1,1),(14530,1,2),(14539,1,3),(14561,1,4),(14546,1,5),(14583,1,6),(14432,1,7),(14536,1,8),(0x647f4f,1,9),(14485,1,10),(67857,1,11),(14487,1,12),(0x256145,1,51),(7268,2,2),(14521,2,3),(14438,2,4),(14535,2,5),(14533,2,6),(14479,2,7),(14487,2,8),(14490,2,9),(14474,2,10),(14550,2,11),(14465,2,12),(7248,3,3),(14452,3,4),(14466,3,5),(14508,3,6),(14522,3,7),(14484,3,8),(14488,3,9),(14512,3,10),(14530,3,11),(14470,3,12),(27899,3,14),(0xfbfcb,3,15),(62872,3,17),(0x149a9e,3,23),(0x2789f,3,24),(67848,3,31),(1096,3,38),(0x22fa65,3,44),(0xd23e8,3,51),(0x289ef7,3,52),(8811,3,54),(7188,4,4),(14536,4,5),(14456,4,6),(14615,4,7),(14538,4,8),(14502,4,9),(14418,4,10),(14509,4,11),(14390,4,12),(7246,5,5),(14726,5,6),(14316,5,7),(14486,5,8),(14586,5,9),(14496,5,10),(14541,5,11),(14478,5,12),(7459,6,6),(14227,6,7),(14584,6,8),(14654,6,9),(14252,6,10),(14455,6,11),(14360,6,12),(7360,7,7),(14450,7,8),(14389,7,9),(14716,7,10),(14461,7,11),(14664,7,12),(0x36e5f,7,49),(7259,8,8),(14538,8,9),(14463,8,10),(14439,8,11),(14493,8,12),(7289,9,9),(14382,9,10),(14475,9,11),(14434,9,12),(76946,9,16),(0x108a6b,9,44),(0xd0a3c,9,53),(7243,10,10),(14450,10,11),(14511,10,12),(7284,11,11),(14519,11,12),(0xd4487,11,17),(7247,12,12),(38464,12,43),(0xe457d,12,52),(0x1f6d5,13,24),(93068,13,52),(44565,14,53),(0x33035,15,49),(11971,16,43),(0x3c628,16,54),(0x199f4,17,53),(0x265ef,18,29),(0x4c5e5,18,35),(0x4fc30,18,54),(28988,19,35),(70603,23,29),(0x22850,24,29),(0x28fd6,24,49),(12653,25,29),(0x2fd35,27,49),(0x330c2,29,31),(11201,29,43),(51562,29,46),(0x9b30f,29,49),(2098,29,50),(0x87285,31,35),(0x2a97f,31,51),(0xa650e,35,36),(0x27a7ab,35,44),(0x56ef5,35,45),(0x1d35a0,35,53),(77939,36,43),(0x7aa5c,36,52),(0x28bb3,36,54),(61419,38,49),(3127,38,53),(17443,43,44),(45253,43,45),(51113,43,49),(11958,43,52),(48236,43,53),(0xeb7e7,44,49),(0x12f787,44,51),(0x91586,44,52),(0x3507f,45,54),(0x3b809,47,47),(0xb0742,47,49),(0x158be4,47,52),(0xd6a75,48,54),(57487,49,49),(0x43bf0,49,50),(0xc4ae2,49,52),(0x1a7712,49,53),(0x12631f,51,53),(0xcfb8f,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(212,![37,13,-1,0,-38,35,19,-2,5,3,-40,0,-33]),(36271,![3,-2,-1,0,-4,-1,-3,3,-2,3,4,0,-1]),(54198,![0,1,0,0,-1,3,4,-3,1,1,-3,0,-2]),(1194,![5,11,4,0,-14,25,40,-25,6,14,-28,0,-23]),(0x59af1,![0,1,2,0,-4,-1,1,3,-1,1,2,0,-1]),(879,![35,-28,15,0,-11,9,-16,-15,-24,-8,-4,40,-2])]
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
theorem conclusion : AffineWireTree.Solves t1136 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1136

namespace W113Vega13.C08.N1137
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1137.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1c66eda3cafe,0x1000200110100,[.raw 2 0x1fff5df 16 0x132020136013501330209020302010c]⟩,⟨2,0x137724049892,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,0x22f2458ce18a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013302]⟩,⟨2,0x7845efa3a34,0x1001200110100,[.raw 2 0x1f7f5df 16 0x132020904013601350133020302010a]⟩,⟨2,0x1367bcc3b60,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12d02013302]⟩,⟨2,0x36bbef0a3da4,0x10110201100,[.raw 2 0x3dd7f5f 14 0x1350133013106012e020b020106]⟩,⟨2,0x49cfbcdae06,0x110110201100,[.raw 2 0x35d7f5f 12 0x1350133012f06012e020104]⟩,⟨2,0x2289f3bbac74,0x110011000211,[.raw 2 0x35f5ff5 8 0x133020130020904]⟩,⟨2,0x8687673e856,0x110201001001,[.raw 2 0x35fdf7d 27 0x13602030405330a320a22021e061d04190c180210040e1e011915]⟩,⟨2,0xdd86ad14ce0,0x110201001011,[.raw 2 0x35fdf75 29 0x13602030201060533143205250a230a22021d061b02191018040d2815]⟩,⟨2,0x179a12bf71ba,0x110101000002,[.raw 2 0x35ddfff 24 0x13602012a012801260f21051e511a05140513050d01a513]⟩,⟨2,0x127e5a0e48d4,0x1001010110102,[.raw 2 0x1f775df 25 0xd2b072a012602ac230a1a78183c0e02c50f01360203020106]⟩,⟨2,0x1075c307e430,0x1001010111102,[.raw 2 0x1f7755f 31 0x122b032604a623461f1e1a01dc18461646126e0e01c80304f1150136020104]⟩,⟨2,0x15e59109f4d4,0x1021011010011,[.raw 2 0x1f75df5 29 0x19342831192d142c012b081d101908180216080e1a0d1e034119012f02]⟩,⟨2,0x22f96b9cc0,0x1121011010011,[.raw 2 0x1775df5 26 0x129012801260f21051e0f1a051405130a0e3d0d01a515013102]⟩,⟨2,0x5855e88d6d8,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x26645ac772a,0x121101111000,[.raw 2 0x375d57f 32 0xf362835192f192d032601822306200a1e2e1d041c1e09018203018c19012c02]⟩,⟨2,0xf6d52dd0afe,0x20100101100,[.raw 2 0x3fdf75f 26 0x131020129012801260f21051e0f1a051405130a0e3d0d01a515]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1137.length) := [(0x689d52df2b88,1,17),(0x12745db51fee8,1,29),(0x22f034cbd9f4,1,43),(0x1e8ceb69ca95e,1,51),(0x823219712456,1,52),(0x94fba8265816,1,54),(0x15e8266cae6b0,3,13),(0x59f25d1716b0,3,15),(0x8338b168ddec,3,16),(0x4f15d79a5d94,3,30),(0x28b7c75c590c,3,31),(0x4239b23db7c8,3,32),(0x399d4df3ad3a,3,43),(0xe60a145e6ff0,3,44),(0x2d83533f020ec,3,52),(0x1d7669919782c,7,49),(0x2fe501e0addbc,9,53),(0x37749d9f9824,9,54),(0x1dd93a679d4c,11,14),(0x6557876130ac,11,16),(0x504a04e86004,11,17),(0x22282edf93c8,11,20),(0x5d315627126c,13,13),(0x593d068a535c,13,24),(0x15dec0c8b48,13,43),(0x6cd694fb2228,13,48),(0x13b0428f06578,13,49),(0x8170fdd274,14,24),(0x31e541037e0,14,26),(0x57dbe4dd2846,14,51),(0x1a75be98120c,15,35),(0x5fab09cb4e4,16,35),(0x1c98eb9707c,16,43),(0x39974478db6e,16,52),(0x5add63dbfbc,17,17),(0x611731eeb110,17,35),(0x31c880e72834,17,50),(0xb39b3c8f81e,17,54),(0x30d2562b051c,20,51),(0x3994530fb3e4,20,52),(0x2ffd4bf48896,22,51),(0x96109237268c,23,35),(0x2e4786a974a4,24,35),(0x5409231edf2c,24,44),(0xa62af8c028c,24,47),(0x97b04ff06ef4,24,49),(0x7d0a899be69e,25,52),(0x15fadc75a4120,26,35),(0x46e0e414af44,26,52),(0x477e4cf99360,29,45),(0xce8545cdf52,29,49),(0x4e68d7927f14,29,53),(0x7ba346929b4e,29,54),(0x9005e06e2b04,31,35),(0x185a1d7ac076,31,52),(0x13d565df02dc,35,42),(0xb8d974076da,35,43),(0x900cb1bc9f96,35,44),(0x785cf3107cbe,35,48),(0x2e2bf23f586,38,49),(0x4b66cf5de25c,39,49),(0x828e7ab79c,43,49),(0xf71edd2d4a3,43,53),(0x1c4e2ace1712,43,54),(0x8db3bf31c7d3,44,44),(0xb857b4c47c22,47,49),(0x6ef5e14c9cad,47,52),(0xf35142397321,48,48),(0x175e9d6e36ab1,49,49),(0xfb696a5b96c5,49,52),(0xf8a4be3fd0ca,49,53),(0xb9ef15734cef,49,54),(0x308c3d7cc0253,51,54),(0x14ca0acb81a4c,52,54)]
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
theorem conclusion : AffineWireTree.Solves t1137 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1137

namespace W113Vega13.C08.N1139
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1139.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1d77264a1b716d6,0x110112001110,[.raw 2 0x35d7f57 6 0x13402012e02]⟩,⟨2,0x379ab0acabc3336,0x1001100111200,[.raw 2 0x1f5f57f 17 0x5360535021d0418021402120a0d013302]⟩,⟨2,0x1b95d46c89737c8,0x20110101100,[.raw 2 0x3fd775f 19 0x13102070405360535021d02140212040d0a0d]⟩,⟨2,0xebac91c319e103,0x10110201100,[.raw 2 0x3dd7f5f 25 0x131020704053605350a2302190613020d0a0b0a090a031413]⟩,⟨2,0xc20cc04081396b,0x110110201100,[.raw 2 0x35d7f5f 21 0x12f02070405360535052d021d0419021602130f0f]⟩,⟨2,0x2241abc611b25f2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,0x48f6c7b071748a,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0xe685c7b82911d3,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x24ab549fb9d6ed9,0x110110201110,[.raw 2 0x35d7f57 8 0x134022204012e02]⟩,⟨2,0xd8a65fb13605a2,0x110111000211,[.raw 2 0x35d5ff5 21 0x1932012b0129141f0a1e0a1b0a0e4b0f0136020904]⟩,⟨2,0x31e1fd11bc0ddac,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x12e02013402]⟩,⟨2,0x25e1b22424edff6,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12d02013302]⟩,⟨2,0x1e32e2906b6427e,0x1001010121100,[.raw 2 0x1f7775f 31 0x136020902070632361935012b012864240a1f0a1e321d0a190a100a0d7d17]⟩,⟨2,0x1978063e276cac8,0x1121001010011,[.raw 2 0x177ddf5 19 0x5360535021d02140212040d0a0d0131020704]⟩,⟨2,0x16358a1c18cf3a,0x1000010121100,[.raw 2 0x1ff775f 28 0x136020704012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x2d51a5da86eae68,0x110101020011,[.raw 2 0x35ddff5 31 0x32361935012b012864240a1f0a1e321d0a190a100a0d7d1701360209020706]⟩,⟨2,0x29c89ccdcda710,0x111111000211,[.raw 2 0x3555ff5 28 0x22a012903261421141f0a1c7a1b1e1a0a140a130a0d02ca17013602]⟩,⟨2,0x4337dab7dbce8e,0x111011000211,[.raw 2 0x3575ff5 8 0x133020904013002]⟩,⟨2,0x1384bd524ee6bf4,0x111101020011,[.raw 2 0x355dff5 28 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d2150136020704]⟩,⟨2,0x31a2134d10cd2,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0xb70f4e09870172,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1139.length) := [(0xdd488287e7d29ac,3,13),(0x9eec5163b0b4dd4,3,14),(0x1c08115a2490aae8,3,15),(0xf9204d9becaa81c,3,16),(0x881615ada3a477c,3,31),(0xa330626a93d8afc,3,33),(0x15a3d949d625cbc,3,40),(0x15fbe31254dbb4,3,41),(0x1716c701720f4f2,3,43),(0x47140c0a6be20f4,9,19),(0x5b578f374c38890,9,24),(0x19fb05fbefebe5a,9,42),(0xb1b440c5b477cd8,11,14),(0x650924ee076ebe4,11,17),(0xdabc7e4b0332c80,11,19),(0x440b9f0ea4baf8,11,43),(0x24ee0051a9c6e40,12,29),(0x4664fff2e76daa8,13,16),(0x35ee4b76e3894a8,13,18),(0x10cf6afb6d1104,13,19),(0x7a0d47ad5e5d04,13,24),(0x1056591266e7f0b2,13,44),(0xbb5900685c56d4,14,29),(0x3dfb42f05e1c1e,14,44),(0x890935f6d09f56c,16,29),(0xfeb43c4fac41a50,16,35),(0x1264b0a4c81ec,16,43),(0x9572a641bd02dde,16,47),(0x1335ac7e9814ff62,16,54),(0x278081005e88b94,18,29),(0x1c7d1ddb915a86,18,40),(0x87dcdd6d3051baa,18,46),(0x1a894e755b5b22f6,18,54),(0x5053dbec6ed900,20,25),(0x61126567794d1fc,20,34),(0x9923321a4638c8,22,44),(0x2bd01a59bb5d18,23,40),(0xbf6242776559f6,23,49),(0xaa465401f893dc,24,24),(0xb6d2a72ce8f6478,24,35),(0x6bf0b89afc4324,24,38),(0x54b25a7397d298,24,40),(0x526b9b831531c8,24,47),(0x19c22857b5247f8c,24,54),(0xf8efa85ad35af4,25,25),(0x91e80604e48ca,25,37),(0x70d95305d5bbf4e,25,45),(0x9c41d864a973cc0,29,29),(0x4aa98186b778b6,29,38),(0x7844e08603ec90,29,40),(0x6a4519125d1e7de,29,45),(0x2b16e9508df7b3a,29,47),(0x32994220f37c8d6,29,52),(0x17fc5e605ed1cd5c,29,54),(0x3169558365672e,31,40),(0x74c345d1dabc85c,31,47),(0x39814bcd754fd50,31,49),(0x9a9a964b25c29d4,31,52),(0x20b3f446495bc36,31,54),(0x8fc6b3c0a6b6910,34,37),(0xaba2c8d91d9ba6,36,38),(0x117b3a0ae576b68,36,43),(0x2b45b338cdd62d04,36,47),(0x1ff27399df0c4aa0,36,49),(0xc3ccfe10c17714e,36,53),(0x1324664348c719,37,43),(0xefe7ee5e62d87e3,37,49),(0x6d8f965fb346f40,44,53),(0xca3bb1df02ecd2b,44,54),(0x4ddeb9d55a19805,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1139 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1139

namespace W113Vega13.C08.N1140
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1140.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,46623,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1320201330209020306]⟩,⟨2,60370,0x110110201110,[.raw 2 0x35d7f57 8 0x134022204012e02]⟩,⟨2,0x36c20,0x10110201100,[.raw 2 0x3dd7f5f 12 0x131020704012e020b020106]⟩,⟨2,75686,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,97657,0x111211000011,[.raw 2 0x3575ff5 6 0x13602013002]⟩,⟨2,19611,0x1000200110100,[.raw 2 0x1fff5df 8 0x132020136020304]⟩,⟨2,19530,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,9582,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x1320209040133020304]⟩,⟨2,0x35120,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013302]⟩,⟨2,69227,0x110112001110,[.raw 2 0x35d7f57 6 0x13402012e02]⟩,⟨2,58607,0x110011001211,[.raw 2 0x35f5f75 10 0x1330203040132020904]⟩,⟨2,12375,0x111211001011,[.raw 2 0x3575f75 8 0x136020304013202]⟩,⟨2,14020,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x12e020104012f020704]⟩,⟨2,36604,0x1021011010011,[.raw 2 0x1f75df5 29 0x19342831192d142c012b081d101908180216080e1a0d1e034119012f02]⟩,⟨2,38445,0x1121011010011,[.raw 2 0x1775df5 26 0x129012801260f21051e0f1a051405130a0e3d0d01a515013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1140.length) := [(16698,0,0),(34223,0,1),(33704,0,2),(34721,0,3),(35925,0,4),(34057,0,5),(35890,0,6),(34462,0,7),(35684,0,8),(33692,0,9),(34713,0,10),(34685,0,11),(35592,0,12),(16940,1,1),(34669,1,2),(34666,1,3),(35024,1,4),(34118,1,5),(34965,1,6),(33903,1,7),(35329,1,8),(33391,1,9),(35308,1,10),(34698,1,11),(34701,1,12),(0x131776,1,24),(0x5c737,1,45),(16702,2,2),(34661,2,3),(35707,2,4),(34474,2,5),(35884,2,6),(34733,2,7),(35596,2,8),(34003,2,9),(34638,2,10),(34706,2,11),(35122,2,12),(17343,3,3),(34681,3,4),(34704,3,5),(34719,3,6),(34670,3,7),(34686,3,8),(34726,3,9),(34720,3,10),(34684,3,11),(34701,3,12),(0x5acf1,3,13),(0xbf023,3,15),(0x8e915,3,16),(79062,3,18),(0x8f0ef,3,23),(0x1f2fb,3,37),(87648,3,40),(9745,3,41),(0x37da6,3,44),(0x5dbcf1,3,51),(0x181bb0,3,52),(16618,4,4),(35397,4,5),(33765,4,6),(35091,4,7),(33948,4,8),(36099,4,9),(34624,4,10),(34680,4,11),(33383,4,12),(16891,5,5),(34703,5,6),(34605,5,7),(35171,5,8),(34046,5,9),(35283,5,10),(34685,5,11),(35376,5,12),(16349,6,6),(35128,6,7),(33582,6,8),(35494,6,9),(35233,6,10),(34697,6,11),(34394,6,12),(16736,7,7),(35041,7,8),(33148,7,9),(34764,7,10),(34640,7,11),(34737,7,12),(0x283328,7,44),(0xce27b,7,49),(16788,8,8),(35731,8,9),(34361,8,10),(34693,8,11),(34635,8,12),(15905,9,9),(35155,9,10),(34679,9,11),(35476,9,12),(16896,10,10),(34698,10,11),(34904,10,12),(17352,11,11),(34668,11,12),(0x36f4c,11,29),(0x1b5ad0,11,47),(0x424f80,11,48),(0x4521e,11,53),(16471,12,12),(84106,12,43),(0xef624,12,52),(0x571ca,13,24),(0x2278f,13,36),(0x24c36,13,44),(0x682a0,13,49),(37026,13,52),(34968,16,35),(0x1b31d,16,52),(0x4b62a,16,53),(84054,18,29),(64407,24,24),(74673,24,29),(0x3a0d7,24,35),(7322,24,43),(0x7fd37,24,45),(0x102b3e,24,49),(47097,24,50),(32203,25,29),(0x43ba7,25,54),(48884,29,29),(35858,29,30),(53269,29,31),(0x7742e,29,36),(0x60400,29,52),(97699,29,54),(0x506e4,34,52),(0x24308d,35,36),(0xbd3a3,35,44),(0x1445a5,35,54),(54862,36,43),(0x83c05,36,47),(0x175208,36,49),(0x1f8767,36,53),(24787,40,49),(16733,40,52),(51631,43,45),(2471,43,47),(29237,43,49),(863,43,52),(0xad0f5,44,49),(0xd862f,44,51),(0x790c1,44,52),(0x9185f,45,49),(0x3ec2e,47,50),(0xd22fd,47,52),(0x13f825,49,49),(0x1bb02f,49,52),(0x199e0e,53,54),(8829,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3a033,![1,0,-1,0,-1,0,-1,4,0,0,1,0,-2]),(32,![15,-3,40,0,-13,-17,-34,3,-24,20,7,0,13]),(1013,![10,-34,14,0,-13,-5,-11,-33,13,-40,28,-1,-32]),(1837,![4,2,10,0,-7,27,37,-31,-7,-10,-40,0,-5]),(581,![32,18,19,0,-36,23,-24,16,-22,40,-5,0,-31]),(277,![21,7,13,0,13,9,-40,-14,-32,-34,-7,0,30]),(62684,![3,-3,-3,0,4,0,-2,-4,2,3,-1,0,-2])]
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
theorem conclusion : AffineWireTree.Solves t1140 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1140

namespace W113Vega13.C08.N1143
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1143.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3402feae09947b6034,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,0x15306d8cace729fa80,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1320201330209020306]⟩,⟨2,0x1c26f443af467f43ea,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12d02013302]⟩,⟨2,0x2d73d3e844781a551c,0x1001010210001,[.raw 2 0x1f77dfd 12 0x134020704012f0206020106]⟩,⟨2,0x31c594f694e09f8fb0,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x1320209040133020304]⟩,⟨2,0x1ae3a7cac96ac6a3aa,0x1121011010011,[.raw 2 0x1775df5 26 0x129012801260f21051e0f1a051405130a0e3d0d01a515013102]⟩,⟨2,0x34882cecf979122f2,0x1001010210011,[.raw 2 0x1f77df5 12 0x1340207020106012f020604]⟩,⟨2,0x9958e8080e185cef0,0x1001100110002,[.raw 2 0x1f5f5ff 29 0x143578340f32052d012a3c24121f121d0c180617081473170133020304]⟩,⟨2,0x215e6eade5ec29bcba,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13102070401350133012e020108]⟩,⟨2,0x5ed23b8e5347989d2,0x10110201110,[.raw 2 0x3dd7f57 10 0x1270201350133012e06]⟩,⟨2,0x73330ca3d2bfddfc,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0xf514f934322c0ece0,0x110110201110,[.raw 2 0x35d7f57 10 0x1350133012706012e02]⟩,⟨2,0x143fefc5112feec0c,0x1001000110002,[.raw 2 0x1f7f5ff 29 0x13402012a0129022802261e2101841f0a1e1e1a0a140a130a0e02ca17]⟩,⟨2,0xd9b82a92bea3f6200,0x1001000111002,[.raw 2 0x1f7f57f 21 0x1340203041932012b0129141f0a1e0a1b0a0e4b0f]⟩,⟨2,0x5e957d8406ca7fb9a,0x1021011010011,[.raw 2 0x1f75df5 21 0x5360531052d052c021f021d0219040d0a11012f02]⟩,⟨2,0x2560e8cf05cfae33e2,0x110111001112,[.raw 2 0x35d5f57 29 0x12a0129022802261e2101841f0a1e1e1a0a140a130a0e02ca17013402]⟩,⟨2,0x2dc6845d3a8da77cc,0x2101100111000,[.raw 2 0x375f57f 8 0x13502012c020604]⟩,⟨2,0xeb0c8bad3c49e782c,0x20100101100,[.raw 2 0x3fdf75f 26 0x131020129012801260f21051e0f1a051405130a0e3d0d01a515]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1143.length) := [(0x1e31ff517b97cdc5b8,1,14),(0x121da4e2d07aa3a2d28,1,16),(0xc79e80d45b31850fc8,1,17),(0x8f326a6dffefce8900,1,33),(0xc94d1ace60c9b34,1,38),(0x115c63ef20bc50a9540,3,13),(0xa569ec1b3e5cce8f4,3,15),(0x3337f1f7bc2c63bcc,3,18),(0xeec48ba744f1941fd4,3,33),(0x3512e70d557018c89a,3,38),(0xbf999e6573838dab4,3,40),(0x192acb2e33b641a34e,3,41),(0x2faef142d2e3f0a512c,7,49),(0x18d44f26f5ec2f45f0,13,13),(0xaadd9df3b6adf29670,13,44),(0x40242ac5832650edaa,13,48),(0x44955df349bdafc4a4,13,49),(0x25613207ce9f2b33a0,13,52),(0x6d4c8f3b1335da3dc0,13,53),(0x65b00c60430dfa9b3c,14,35),(0x5be85f0429beb3e2f2,14,51),(0x1e0c59563a6296cec4,15,49),(0xae0bcf6c30cd89af0,16,49),(0x458929074207f817ac,17,53),(0x30e7285060de5e0d74,19,54),(0xd07fd33a437930640,24,29),(0x1171b0625a04b43e960,24,35),(0x3f75b0276e3cb7968,24,43),(0x6d0621559e746e594,24,49),(0x7e25a1ba4467fca926,24,54),(0x253cf9d7ab308a4634,25,25),(0x4199ff4613aedd3e88,25,29),(0xc25e1791e6e9dc6,25,45),(0x6c3a9a3ccc809de430,25,52),(0x7e82a29044d7e9735c,26,53),(0x1786d852a0feaed66c,27,27),(0x1271350cbc071788b4,27,29),(0x22c8f65a153e52820,27,52),(0x26535cbfc81d718c90,29,29),(0x8792b189830b7ce66,29,38),(0x328cc61ab1f91e208,29,41),(0x28ed164cfd6f6f69b4,29,49),(0xc8bc894ddcd80bcd38,29,50),(0x14e4e9011339dbca10,29,52),(0x114cd2343612f6dde2,30,44),(0x18f39836d45f658402,30,50),(0x1281fc490c2d687c80,31,31),(0xaebd3b22c0faa253e,31,43),(0x8cab2eafdcdff96fd2,31,49),(0x27290403095611902,31,51),(0x4dc3cff2e1ebde7988,32,45),(0xc0c15e4e2f61e72236,32,50),(0x7e897ab34253d248d2,32,53),(0x7582eab304e1597f5a,35,45),(0xd783f1978fb9ac9724,35,53),(0x43e07af6ec5716060,36,43),(0x1611cd6db9bc2b7901e,39,49),(0x642e2155f48453967,40,49),(0x3e4e55ba52c165be3,40,52),(0x6da72d930d3b9e07a,41,54),(0xbd35e8238afd50b45,42,54),(0x344c8c73f47a58aa,43,43),(0xeb050e744e74f0bbe,43,44),(0xb542c74b681d4cd70,43,45),(0x1696769e8c1d9b92c,43,49),(0x436f90b70cb4ae856,43,50),(0x9daa704fdf984df28,43,52),(0x1553a369c83473600a,43,53),(0xe73e605a406096e98,44,51),(0x3696c9eb51e459b644c,44,54),(0x16f52faa63ab7f40b4,45,51),(0x21dcb91b7289f1a9176,45,54),(0x76cfb5ce10f232cbc,50,54),(0xb90dfca70e18592a3b,53,54)]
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
theorem conclusion : AffineWireTree.Solves t1143 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1143

namespace W113Vega13.C08.N1144
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1144.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x30bd437641094,0x1000200110100,[.raw 2 0x1fff5df 12 0x13202013602090207020308]⟩,⟨2,0x89332fe2d1824,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1320201330209020306]⟩,⟨2,0x942c916d0e960,0x1000210110100,[.raw 2 0x1ff75df 12 0x13202070401360209020306]⟩,⟨2,0x9c0f0998d1c0,0x1001010210001,[.raw 2 0x1f77dfd 27 0x1340207040a3605350f31052d14230421081e0411040e1e012315]⟩,⟨2,0x468d514748fc,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x1320209040133020304]⟩,⟨2,0x1a17dff00c80,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013302]⟩,⟨2,0x5cc42ef9c6b4,0x1001010210011,[.raw 2 0x1f77df5 12 0x1340207020106012f020604]⟩,⟨2,0xbc751fd0afd80,0x1121011010011,[.raw 2 0x1775df5 26 0x129012801260f21051e0f1a051405130a0e3d0d01a515013102]⟩,⟨2,0x4e6c0686e3ecc,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13102070419361e35012b3c2302210c1902130a110c0e32013c15]⟩,⟨2,0x2331d07394714,0x10110201110,[.raw 2 0x3dd7f57 10 0x1270201350133012e06]⟩,⟨2,0x59b2d54e600e0,0x110011000211,[.raw 2 0x35f5ff5 8 0x133020130020904]⟩,⟨2,0x1a0c1e7c69034,0x110012000111,[.raw 2 0x35f7fd5 6 0x13302012d02]⟩,⟨2,0x461fd9d588a9c,0x1001200110100,[.raw 2 0x1f7f5df 12 0x13202090401360207020306]⟩,⟨2,0x59978a3a0cefc,0x1001010110102,[.raw 2 0x1f775df 21 0x1e341e33012b012a01260a1a0c18370f0136020304]⟩,⟨2,0x3c08088de5d34,0x1001010111102,[.raw 2 0x1f7755f 29 0x122b032604a623461f1e1a01dc18461646126e0e01c80304f115013602]⟩,⟨2,0x144118a38be0,0x110011001211,[.raw 2 0x35f5f75 10 0x1330203040132020904]⟩,⟨2,0x17b0185e5432c,0x110110201110,[.raw 2 0x35d7f57 10 0x1350133012706012e02]⟩,⟨2,0x16cd239692a6c,0x1021011010011,[.raw 2 0x1f75df5 21 0x531052c021d02190218040d0a060a030a11012f02]⟩,⟨2,0x14ec6344cbc14,0x110111200110,[.raw 2 0x35d5fd7 17 0x5340532061e021b020d0a0b0134020304]⟩,⟨2,0x12fc7ab5f6bc0,0x110101000112,[.raw 2 0x35ddfd7 27 0xf360533053205310221021b021a0211020e141301340207020306]⟩,⟨2,0x78bd714149bfc,0x110101001112,[.raw 2 0x35ddf57 23 0xa3605310221021f021a0211020e0a030f110134020704]⟩,⟨2,0x5cf0e84761c2c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12d02013302]⟩,⟨2,0x2560b8cbabc08,0x110201000011,[.raw 2 0x35fdff5 26 0x13602012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x5a68174d0b0e8,0x20100101100,[.raw 2 0x3fdf75f 26 0x131020129012801260f21051e0f1a051405130a0e3d0d01a515]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1144.length) := [(0x7b06040d17b500,1,14),(0x223c986147a470,1,16),(0x141e5916a5d8a8,1,17),(0x4a079eb5e6500,1,25),(0x117e56df0d5780,1,30),(0x90df28c779a08,3,15),(0xaf0c417d99f0,3,22),(0x1d3c9f6a588a28,3,33),(0x40e70eb257c10,3,40),(0x2834a6a29c72c,3,43),(0x63820345d7a298,7,24),(0x864793b5fa868,9,20),(0x169c5d4846dfb8,9,27),(0x13fdfb83bb3290,11,17),(0x15fda17ce76da0,13,13),(0x1fdd785bf69f8,13,17),(0x2ee3fe262bc7f8,13,48),(0x1438821b32b27c,13,49),(0x1e8e089ba9653c,13,52),(0x7c4b291fc674,13,53),(0x108f3cc5e89f08,14,24),(0x1fca68560a640,14,33),(0x3d67b26d77988,14,47),(0x2c3f7e72d3cbf4,14,51),(0x5236700a6c748,16,35),(0x30c423800f5c8,17,17),(0xf0b5ae9ddf870,17,50),(0xcb10d68c754c4,17,51),(0x2c5e65e9dea6b4,19,35),(0x18442e50c53ac,20,35),(0x1a1bea2a06fbea,23,35),(0x2510bab9a5fbd2,24,35),(0x9cafb76358090,24,37),(0x250249fed9f91c,24,44),(0x94a45e6ea7b74,24,49),(0x326a5983ba5b70,24,52),(0x3decab981ab878,24,54),(0xe2f4c7c18c0,25,25),(0x71d2bfd708666,25,35),(0xbd257ae032486,26,35),(0xdd578e8b512d0,26,53),(0x53bb8f6791c48,27,49),(0x2cb7a80ba2dbf8,29,45),(0x3c5cd5b0b3a1a4,29,54),(0x3dff35798a0098,30,49),(0x26c8315f46a4cc,31,49),(0x1901ef8a364f04,31,51),(0xdd578e8b512d0,32,53),(0x25978cec9507dc,33,53),(0x3f2958943268d,35,42),(0x37c0688c0ecc3,35,43),(0x45029f650f4438,35,44),(0x1b766400f62eee,35,52),(0x13c4d8a1feeec,38,44),(0x17f525679de36,38,49),(0x1ae10fb443344,38,52),(0x29b5e682cab4,40,49),(0x14ace5b7ecc9a,43,44),(0x189f934fdd6d8,43,49),(0x3654557dcc3e,43,52),(0x6825f32f2a35e,43,54),(0x2cb937b0fe0a1a,44,44),(0x18fd7a64a9ff34,44,47),(0x1228eb6baa2cf6,47,47),(0x50da02063f92aa,48,48),(0x1c432626eacde6,50,53),(0xabdf27b44c0e2,51,52),(0xcf66b696e7e496,51,54)]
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
theorem conclusion : AffineWireTree.Solves t1144 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1144

namespace W113Vega13.C08.N1146
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1146.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4fb512507df1325ad878,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,0x41916bd8f0849966da02,0x1121011010011,[.raw 2 0x1775df5 24 0x19360429032614210a1f141a0a160a0e540d028413013102]⟩,⟨2,0xc70d5b087aea30e4d5e,0x1101011010211,[.raw 2 0x1775df5 25 0xf3614330a32041b021a021906180211040d0a0b1915013102]⟩,⟨2,0x464b53de94628a8df726,0x1121001010011,[.raw 2 0x177ddf5 27 0xf36053405320a310220041d02150210020e080d19150131020704]⟩,⟨2,0x8afb6d7be24122fd5ec,0x1001010210001,[.raw 2 0x1f77dfd 21 0x13402070405360a310220041e0213020e0a010f0f]⟩,⟨2,0xb97b1943533c18597e3a,0x20110101100,[.raw 2 0x3fd775f 27 0x1310207040f36053405320a310220041d02150210020e080d1915]⟩,⟨2,0x1d2a0cadbd4a8288370,0x120110101100,[.raw 2 0x37d775f 25 0x12f0207040a360a35053405320a31052d021d0214060d0f13]⟩,⟨2,0x390aa458120ee81c6c6a,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x34df58a4c2dd1fb9a908,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215012f02]⟩,⟨2,0x3f7556e3b8728dba15a6,0x1001100111200,[.raw 2 0x1f5f57f 27 0x1e360a3414322831012b081d041a14180e141211040e6917013302]⟩,⟨2,0x40c7905f2ef1fe610aaa,0x1001000210001,[.raw 2 0x1f7fdfd 25 0x134021936032a022902280326282101b41e281a0a1403a913]⟩,⟨2,0x14de2855f4771dd48c4a,0x1001000111002,[.raw 2 0x1f7f57f 21 0x1340203041932012b0129141f0a1e0a1b0a0e4b0f]⟩,⟨2,0x79bffecf5163f674521c,0x110111001112,[.raw 2 0x35d5f57 27 0x1936032a022902280326282101aa1f0a1e281a0a1403a915013402]⟩,⟨2,0x11d9654d1379c77b2b76,0x110011000211,[.raw 2 0x35f5ff5 27 0x133021e360a3414322831012b081d041a14180e141211040e6917]⟩,⟨2,0x622c3438885e84ebe90,0x1001100111002,[.raw 2 0x1f5f57f 21 0x5360a340531021f021d0218021702100a11013302]⟩,⟨2,0x3f34a3686510b009a5ba,0x1101100111002,[.raw 2 0x175f57f 23 0x5360a34052f021f021d0218021702100a0b0a13013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1146.length) := [(0x30f4e1b0a52e67c6364c,1,42),(0x28f19065879bd556ad2,3,40),(0xa36de1ec64312dac182,7,40),(0x1a9499f79537ded233e0,9,41),(0xa9a784dc5d2020f9f88,13,13),(0x24cbdd8a2c1f99449660,13,31),(0x4073c08b2a3d77892c2,13,40),(0x3007fc72c8f6fea894b70,13,44),(0x92e922c815ffa1cf2e98,13,54),(0x2c0f62354e00de8e4acc,14,29),(0x25682ef1f7aa2a0d596,14,43),(0x44a574f263cc657f8442,14,44),(0x1d1d99b1fa5e4b6448650,14,54),(0xfe220122bacf111e43dc,15,24),(0x6d33fe7cf0bf371a5a,15,47),(0x218600bf8d3c464dc8ae,15,54),(0x3be8cc704c0744194a1c,16,24),(0x102f0c98b15f004e6458,16,39),(0x1dab03e3e80ef9b86f0a0,16,47),(0x12ad7cb659a2cdbdc574,17,24),(0x4067817a7d26d227ca6c,17,29),(0x27585490f3c9c43c4b64,18,24),(0x33fe0ad5df82b299bfac,19,24),(0x3df725ccca36b75a1538,19,54),(0x3297a78f84c3c86252c,20,20),(0x9e4e5fa0325f57d01ee,20,39),(0xad44c272fd724a592f2c,20,54),(0xd321fdde11ecb47fd274,21,24),(0x6f86572bc5688c53ffc4,22,24),(0x3706bfc8cc188d1e025c,22,44),(0x762c6ffbfeffc3e6f444,23,29),(0x1843953fecbcd3bcb990,24,32),(0x4ce7ded01209b472174,24,43),(0x199447036f7b74306162,24,48),(0x17646b25a1b15ab1b9ab2,24,54),(0x1dc832ae1117eb602680,25,25),(0x13f862e085dd2f7fef64e,25,52),(0x3ee0c97fcc2346bfef48,26,44),(0x2ff64f538a3bb8eeef70,26,54),(0xd572ec4b7130176406b6,27,53),(0x70a7d28ddaa4ac438754,29,29),(0xefd0371ada52dbb460c,29,31),(0x1cfedbeaaf688326686c,29,38),(0xcc5499de2c70f4484c4,29,42),(0x50c2a05a4670fdc04dc,29,43),(0x1401dd31799da27bd8b0e,29,50),(0x48313bfcc6e0b54d16d8,30,30),(0x7fa03e62c9c6b340b46,30,37),(0x9f5fdd5db7162d20118,31,43),(0x1647a09dcb4b86075ef34,31,47),(0x220eaa74af16e5c0e068a,31,49),(0x654a98e6282401fcd2e0,32,50),(0x34b70c6f91510bb4fcda0,33,54),(0x1bb22ad4a7ce16e919346,35,37),(0x3352c844f487fdce65a0,35,40),(0x5df412d55288a7f417a,35,42),(0x206c3410e3800ddc97d0,36,43),(0x611e79d4a56d3df46b,38,38),(0xa64445a8712fa96990,38,43),(0x2ad79a77b62f6ab23d51,38,49),(0x1eb90375e918a534295f,38,54),(0x1c096657298d89cb338,40,43),(0xa4bcee3d480260b3023,40,54),(0x839be5ae36a264b7dfe,41,47),(0x31eea1504420f24682af,41,49),(0x44781d147acd6fa1d849,41,54),(0x259d4425b230067c1946,42,53),(0x9007086c7502b6fbc3b,43,44),(0x17ff8157e2c140459b1d,43,47),(0xeae16df9f57bc174907,43,49),(0x1291488d26a14caffe50,43,50),(0x1fc130b560d34b0e6384,43,54),(0x6031abc46a1c2eb3cdd6,44,44),(0xc6dbd17fc5b0253141ee,44,47),(0x238dc2c312dbeceb124cd,47,50),(0x1050f4bca30adae0e833e,50,51)]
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
theorem conclusion : AffineWireTree.Solves t1146 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1146

namespace W113Vega13.C08.N1150
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1150.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x39eac,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,0x2f167,0x1001100111200,[.raw 2 0x1f5f57f 19 0x14391431012b081802140a11080e2d0f013302]⟩,⟨2,0x1a58f,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12d02013302]⟩,⟨2,0x1c32d,0x1001010210001,[.raw 2 0x1f77dfd 16 0x138013401330601390133012f020608]⟩,⟨2,70352,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,51223,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,9554,0x110111200110,[.raw 2 0x35d5fd7 33 0x1936029332012a042901fa2301e61e0a1d641b0a193c0d320b04bf170134020304]⟩,⟨2,3536,0x10101201110,[.raw 2 0x3dddf57 18 0x13901330131020608013801340133020b08]⟩,⟨2,10080,0x110101201110,[.raw 2 0x35ddf57 16 0x1390133012f02060801380134013306]⟩,⟨2,0x30da7,0x20100101100,[.raw 2 0x3fdf75f 24 0x13102012a012801260f21051e0f1a05140513470d01a513]⟩,⟨2,1633,0x10100201100,[.raw 2 0x3ddff5f 25 0x131021933012801260a1e141a221914130a0d01aa0b018713]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1150.length) := [(10267,0,0),(19465,0,1),(18987,0,2),(19874,0,3),(18987,0,4),(19572,0,5),(19794,0,6),(19936,0,7),(19410,0,8),(19451,0,9),(19054,0,10),(19511,0,11),(18805,0,12),(10525,1,1),(19234,1,2),(19865,1,3),(19396,1,4),(19115,1,5),(19723,1,6),(19781,1,7),(19787,1,8),(19626,1,9),(19287,1,10),(19456,1,11),(19612,1,12),(0x218041,1,47),(0x2d86f3,1,49),(0x21a39e,1,56),(10214,2,2),(19429,2,3),(20059,2,4),(19502,2,5),(19441,2,6),(19187,2,7),(19151,2,8),(19185,2,9),(19415,2,10),(19491,2,11),(20171,2,12),(10056,3,3),(19592,3,4),(19034,3,5),(19813,3,6),(19941,3,7),(0x83fdf,3,8),(19451,3,9),(19437,3,10),(19510,3,11),(19644,3,12),(0x19f25,3,15),(0x5433c,3,16),(0x1a3fb,3,17),(0xc1e6e,3,37),(20194,3,38),(0x2da9d,3,40),(0x4b17de,3,47),(0x617e33,3,50),(0x3e8c6b,3,52),(40265,3,56),(35043,3,57),(10147,4,4),(18855,4,5),(19783,4,6),(19034,4,7),(19110,4,8),(19228,4,9),(20101,4,10),(19558,4,11),(20195,4,12),(10180,5,5),(19166,5,6),(19467,5,7),(19880,5,8),(19582,5,9),(18998,5,10),(19508,5,11),(18967,5,12),(10030,6,6),(19186,6,7),(19396,6,8),(19323,6,9),(19396,6,10),(19489,6,11),(19421,6,12),(10349,7,7),(19338,7,8),(19778,7,9),(19236,7,10),(19497,7,11),(19520,7,12),(0x11cff5,7,49),(10032,8,8),(19713,8,9),(19382,8,10),(19489,8,11),(19097,8,12),(0xaa167,9,9),(19609,9,10),(19527,9,11),(19375,9,12),(0x199e4f,9,56),(10183,10,10),(19463,10,11),(19923,10,12),(9747,11,11),(19516,11,12),(0x3eb95,11,13),(0x1260c5,11,36),(10248,12,12),(0x47412,13,47),(0x995f8,13,48),(13037,13,50),(0xbd688,13,52),(0xff357,14,35),(0x21b93,14,55),(2986,17,38),(0x83190,17,57),(0x360fc,18,35),(0x9c2da,18,55),(0x52f26,24,35),(2984,24,55),(0x268c4,26,57),(81158,29,29),(0x3165d,29,31),(0x67f3e,29,36),(0x23701,29,44),(0x25ea5,29,48),(0x69d09,29,56),(50567,29,57),(50500,30,47),(0x16fdf0,31,35),(0x35ab0,31,51),(0x1d233,31,53),(87579,32,57),(0x220a8,35,44),(0x11d993,35,45),(0xf10bd,35,49),(0x184c21,35,50),(0xa5dbd,35,56),(0x364a2f,35,57),(33204,36,43),(0x287091,36,55),(30696,38,57),(9818,43,44),(14687,43,47),(8226,43,49),(11491,43,52),(34599,43,56),(65100,43,57),(5718,44,47),(0x73222,44,49),(0x3e305,45,55),(0x27f56,45,57),(71235,47,53),(0x63fd4,47,55),(5017,48,52),(0x3753c,49,53),(0x12a2c8,49,55),(0xb4b5d,50,55),(0x89170,52,52),(0x146457,53,56),(0xbc605,55,56),(0x62aad,55,57),(0x4808c,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(599,![32,6,-29,0,-40,24,-3,21,17,10,-26,0,-39]),(304,![2,-22,-35,0,4,-14,-6,5,2,16,40,0,-7]),(1635,![7,14,-12,-2,10,-8,29,-40,14,-8,1,0,-19]),(898,![33,-40,8,16,8,-4,16,-1,-28,-15,-10,0,-6]),(5474,![15,40,-11,34,5,-32,16,28,-12,1,0,0,11])]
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
theorem conclusion : AffineWireTree.Solves t1150 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1150

namespace W113Vega13.C08.N1152
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1152.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x28686591ce58ec2c,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1320201330209020306]⟩,⟨2,0x5408521d52461ac,0x1100100110200,[.raw 2 0x17df5ff 12 0x132020b0401350209020306]⟩,⟨2,0x3ac33a43c7edd902,0x1000210101100,[.raw 2 0x1ff775f 23 0x13a0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x38ac5a7f64e41258,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x1320209040133020304]⟩,⟨2,0x13c5e6df83df4c2c,0x10110200100,[.raw 2 0x3dd7fdf 12 0x13602012e020b0203020108]⟩,⟨2,0xa41d857a7620f80,0x10110200110,[.raw 2 0x3dd7fd7 12 0x136020104012e020b020306]⟩,⟨2,0x298d0e320a6aa60,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0xcef693ce3bdf214,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13802013302]⟩,⟨2,0x2a0d621e3e8dbadc,0x1001010210001,[.raw 2 0x1f77dfd 16 0x13801340133060133012f012d020108]⟩,⟨2,0x2112670ca744c9dc,0x1001010210011,[.raw 2 0x1f77df5 16 0x138013401330201080133012f012d06]⟩,⟨2,0x227fd901687ecf8,0x10111000112,[.raw 2 0x3dd5fd7 29 0x1e3a019b354b320129281f201d0a1b1417141401cd130134020b020306]⟩,⟨2,0x104e8267c4f30236,0x20100101100,[.raw 2 0x3fdf75f 22 0x13102022901260a210a1f0a1a0a160a11420d01a511]⟩,⟨2,0x12e213ae8e76f458,0x20100101110,[.raw 2 0x3fdf757 28 0x131020104193a19391934042b042805260a1d280e3c0d320301fa15]⟩,⟨2,0x788ddde59eb5abc,0x10011000211,[.raw 2 0x3df5ff5 23 0x135020534052f052c021d04180411140b0a030a010f13]⟩,⟨2,0x31396933b715490,0x10011001112,[.raw 2 0x3df5f57 25 0x135020304193a3234012b012a141d0a180a120a10640b4b13]⟩,⟨2,0xbbc7c8caf97344,0x11201010011,[.raw 2 0x3d7ddf5 32 0x4f13504f12d1a2b0126142104921d0a190a170a15028e140aad15013a020b04]⟩,⟨2,0x204f19d950c3e6c,0x110011000211,[.raw 2 0x35f5ff5 21 0x1330205340531052c021d041804110a030a010f11]⟩,⟨2,0xb10705d3bb19034,0x110011001102,[.raw 2 0x35f5f5f 21 0x139020304143a1434012b081d0a140a1328012d0f]⟩,⟨2,0x77064a8c15978d4,0x110011001112,[.raw 2 0x35f5f57 29 0x133020304783a0191341932042b022a01293a1d0a181e141e1201f515]⟩,⟨2,0x1bdf8bdb4c26d094,0x111201010001,[.raw 2 0x357ddfd 33 0x193a7d3919346431042b0428052601be1d28182812280e320303c219013a020104]⟩,⟨2,0xfbc24e540c3a6e8,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1152.length) := [(0xe157f7315134700,1,43),(0x17bbb3e7c003b976,3,38),(0x19c15f15cd9b8e36,3,40),(0x166266747b0f562e,3,42),(0x3790eb12381060a6,3,43),(0x1e4e037dcd5f8290,9,26),(0x80cb978f43502678,9,27),(0x408f7b85199d12c0,11,15),(0xac92f2a69947898,11,16),(0x135d8549d37872e0,11,43),(0x6adc10a3c8f0e54,13,14),(0x372aeef57d1a4a74,13,17),(0x2478b3712239a7ae,13,44),(0x4add5a549f502fe6,13,50),(0x5e688f3ab718b148,13,52),(0xeb7bbce0b883e88a,13,58),(0x36c702bf9cd9df8,14,14),(0x60ebadd8ed38338,14,26),(0x95399d781afc1788,14,35),(0x1e58f0867a8f17c8,16,55),(0x17c77954e95bf8e0,17,17),(0x1eef74055e43caa8,17,24),(0x269c3be3fe844d58,17,29),(0x1fcc7933e50478b4,17,55),(0x207b28b7d44d8460,18,35),(0x8d5efdc41d95a738,19,35),(0x3df9c34788f352ee,19,55),(0x69bf000094c54820,20,35),(0x14d36442eec33750,20,55),(0x85512efb82d8710,24,24),(0x51e44d8e1565ca8,24,26),(0x3feb4ff3d77c7928,24,35),(0x3a810b15bac7bbe0,24,49),(0xb4949d1cc15d108c,24,52),(0xe7f2ae7e849c570,25,29),(0x647e815d18397eb4,25,52),(0xdb7c1b7d40fb950,27,29),(0x9bf30f667550565c,27,52),(0x4c72fc8140961d9c,27,53),(0x8a08ee88e794d974,29,29),(0x2b6fffc143ceb54,29,30),(0x12052fdaa14b4a8,29,31),(0x3ae8234af2708e14,29,35),(0x429bc89bd215bb74,29,49),(0xdccff7b37967be62,29,52),(0x2104d4cc4efadb8c,29,53),(0x14c9442feae2427ec,29,55),(0x369c34ee43825a80,30,49),(0x898c4e25ae3f21f8,31,57),(0xc6ba95cd1689594,32,48),(0x9b69c1ec52cc7bc0,32,50),(0x7ce0fbda662e49c,35,42),(0x97bcb2a064cb76e8,35,45),(0x3014f89585e69f8a,35,50),(0x199e9f0b473900e96,35,58),(0xaba42c159f91072,38,49),(0xe250d30394a81b2,38,52),(0x2a802998df07572,40,49),(0x2dc7be24231874e,40,53),(0x9d810d8dfada1fc,40,57),(0x189e6c84a82d979,42,55),(0x26967a7ad43aa42c,43,52),(0x91fce751375f6aa,43,58),(0xb35aeffc64d5499a,44,44),(0x1e29b5c72ba4c26c,47,50),(0x4fdd62f99d802e84,49,54),(0x4c570d75dff8f4ed,49,55),(0x3b4db33f4f5f9d6f,50,55),(0x596da8637efc50fc,53,56),(0x2fde1481ea11fe60b,55,58)]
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
theorem conclusion : AffineWireTree.Solves t1152 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1152

namespace W113Vega13.C08.N1153
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1153.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x69a0f4853ff145a7b2,0x1000100121100,[.raw 2 0x1fdf75f 10 0x13002013a0138013306]⟩,⟨2,0x85f5df8213db05828,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,0x8a61724ff23728614,0x1100100111200,[.raw 2 0x17df57f 10 0x130020b040135020904]⟩,⟨2,0x322dcb4b7dae81f6,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1320201330209020306]⟩,⟨2,0x1d8e3ac79ea80206f2,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12d02013302]⟩,⟨2,0x10767c1ea682ed216,0x1101100110200,[.raw 2 0x175f5ff 12 0x132020b0209060135020304]⟩,⟨2,0x18a54bef771dfd0442,0x1101100110002,[.raw 2 0x175f5ff 25 0x5380f340532021f021d021b02120210140b0f130135020304]⟩,⟨2,0x2cd149236f8250405c,0x20110101100,[.raw 2 0x3fd775f 15 0x1390138013101270209013a020c04]⟩,⟨2,0x3293233b858eb9cdcc,0x10110200110,[.raw 2 0x3dd7fd7 12 0x136020104012e020b020306]⟩,⟨2,0x216ba4e99411668d2,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0xa086ac37235a05fe0,0x110110200100,[.raw 2 0x35d7fdf 12 0x136020b04012e0203020106]⟩,⟨2,0x72eb4d9521bff5788,0x110110201100,[.raw 2 0x35d7f5f 12 0x1380133012f06012e020104]⟩,⟨2,0x525370acf900afa4d2,0x110121100,[.raw 2 0x3fd775f 8 0x13702013a020c04]⟩,⟨2,0x1d7b83ac146be21d62,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x18d8c3253edb54b28a,0x1001010210001,[.raw 2 0x1f77dfd 16 0x13801340133060133012f012d020108]⟩,⟨2,0x1fde5cd8b1877716ea,0x1021011010001,[.raw 2 0x1f75dfd 29 0xa3905380535053405310a2d052c021d0218060d0a030f17012f020104]⟩,⟨2,0xf6555af64f336a1ce,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x13e37eb0f12d6652bc,0x1001010210011,[.raw 2 0x1f77df5 16 0x138013401330201080133012f012d06]⟩,⟨2,0x2d8d07c869a4e7922,0x110111000102,[.raw 2 0x35d5fdf 31 0x32390a381e320531012814240c1f021d0e1b0212020e501701340203020106]⟩,⟨2,0x498ae6cba52d5aa0a,0x110111001112,[.raw 2 0x35d5f57 20 0x22901260a214c1f0a1a0a160a1101a50f013402]⟩,⟨2,0xea632e1cc90b5e4f0,0x1020010000111,[.raw 2 0x1ff7fd5 21 0x12c02413a05392338232f232d01260c1e0a1c5a11]⟩,⟨2,0x23d4526e0572b4e4c,0x10111000112,[.raw 2 0x3dd5fd7 31 0x5360f350a32052d052c081f041d021b0219021702141e170134020b020306]⟩,⟨2,0x258f0da90709ea6c62,0x1020110100100,[.raw 2 0x1fd77df 36 0x193902ac360293327d31322d03a92c012804260293250a1828173c1006d219013a020304]⟩,⟨2,0x4ab7319a55ba5725ec,0x1001000110002,[.raw 2 0x1f7f5ff 20 0x13402022901260a214c1f0a1a0a160a1101a50f]⟩,⟨2,0x358a1e574df87bff56,0x1001000111002,[.raw 2 0x1f7f57f 21 0x1340203041932012b0129141f0a1e0a1b0a0e4b0f]⟩,⟨2,0x49e396ec0852532c40,0x121001010011,[.raw 2 0x377ddf5 21 0x13a02053905381e31052d1e2c01260a170c103c11]⟩,⟨2,0x2d7da644de2f3153c,0x111001020011,[.raw 2 0x357dff5 23 0x13a020539053805370f30021f021902180210020d1413]⟩,⟨2,0x507a86951539ae3702,0x110011000211,[.raw 2 0x35f5ff5 21 0x1330205340531052c021d041804110a030a010f11]⟩,⟨2,0x5a21089c172186b80,0x110011001211,[.raw 2 0x35f5f75 10 0x1330203040132020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1153.length) := [(0x1812e0e91ca0025e50c,1,17),(0x1df46ce8e052f593c84,1,20),(0x3bb6dd2aeb0a21558,1,42),(0x1948fce9fd7c744897c,3,13),(0x3c829356ac269051c0,3,15),(0x290cab3b45adebe038,3,33),(0x28878b5f2b3189efcc,3,40),(0x3a850d97ed6d302e92,3,43),(0x4df7b88dd3bf6ce19c,9,25),(0x33b7b03ad84a4b9ff8,9,27),(0x3961b57cc7b292b624,11,43),(0x19117a3aa86d406638,13,13),(0x7a181b65ecca6f4d46,13,44),(0x18b007a8247821cae0,13,57),(0x20cf78bb6689e6ee3e,14,44),(0x3069d450a6558d3758,16,35),(0x306400d765b040194c,16,44),(0x9369925c661b6a92ea,16,47),(0x3842f69c3d949e12a0,17,17),(0x249ceb7995f606434a,17,48),(0x7882f4e133b67d40f4,17,50),(0x2b155d223713117006,19,52),(0xc01bd0abf114168f4,20,24),(0x306400d765b040194c,20,53),(0xcc6ba06368eb954bc,20,55),(0x296a48ac7a58f5f568,24,24),(0x3394b5d3a9b2cb3f8,24,25),(0x21bba6bb78beca6ecc,24,26),(0x9db2667379de89c10,24,39),(0x1032c7a06ef2aa90a4a,24,49),(0x93f7ad0d99cdc31fb0,24,52),(0x7249b191e60941d9a,24,54),(0x226e3f3988a33f6ed0,25,25),(0x8c3d7558e6d6dc56b8,25,52),(0x1bc90c57400f3ac0fe,26,44),(0x763d1f0ed3dfc3bfb0,26,56),(0x1117ddcc5393669850,27,27),(0x19565ebfb80879e200,27,49),(0x117ba2aa947d2e6dc8,27,53),(0x63f0db15c065fbdfe0,27,55),(0xa84175a6eafb4703a4,29,29),(0xef8392891b8384d36,29,55),(0x450d743859957099ee,29,57),(0x57d95fe01873a3ffbe,30,49),(0x2cc7650fd4e952cba6,31,49),(0x1514ac037e00537f44,35,42),(0x507cc2d5f1dc84f3b2a,35,56),(0x131b535f8a84313e0a,36,43),(0x9af0cdb28f6ddef7e,38,52),(0x41afe3e73363b6b36,40,57),(0xcf43f33a3c306216c,41,49),(0x1962f1e326e4353486,41,52),(0xd14b0e7423cf743,42,55),(0x22eadac83537f1b9,43,43),(0x4c3c074ffec48aca3,43,45),(0x1be88af6ecfe5142,43,48),(0x746a5349490e8c4e0,43,52),(0xe8289d596980a7cbb8,44,44),(0x579686d0cb29dad290,44,57),(0x4df7921a4e643ae6a8,45,58),(0x20fe59f42f19c3c4148,47,50),(0x91f8db8a866bb191e8,54,54),(0x12e3d3d218997d61131,56,58)]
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
theorem conclusion : AffineWireTree.Solves t1153 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1153

namespace W113Vega13.C08.N1154
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1154
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1154.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1fdca84926fc58,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1320201330209020306]⟩,⟨2,0x191946cc974bf8,0x20110101100,[.raw 2 0x3fd775f 27 0x1360203040f380a340530052d041d0214021102100a0d14031915]⟩,⟨2,0xb31a58317c80,0x110110201100,[.raw 2 0x35d7f5f 21 0x12f0207040a3805340a2d021d021a041902100f0f]⟩,⟨2,0x12834d24ca5d70,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x12cdd1b88e9838,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,0xe96a1c7801618,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x1320209040133020304]⟩,⟨2,0x29838d7abbb580,0x1001100111200,[.raw 2 0x1f5f57f 21 0x53805340530021d0418021402110a030f11013302]⟩,⟨2,0x29497d0de9d0,0x1121001010011,[.raw 2 0x177ddf5 27 0xf380a340530052d041d0214021102100a0d140319150136020304]⟩,⟨2,0x55cfb6454e828,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x6366372428148,0x110111001112,[.raw 2 0x35d5f57 29 0x12a0229012802261e2101841f0a1e1e1a0a140a120a0e02ca17013402]⟩,⟨2,0x4232e85d57f30,0x1001001210011,[.raw 2 0x1f7ddf5 21 0xa3805340a2d021d021a041902100f0f012f020704]⟩,⟨2,0xfb3871ee78590,0x1101001210011,[.raw 2 0x177ddf5 27 0x53805340a230219021302120211020d0a0b140114150136020304]⟩,⟨2,0x104fe588d1fd80,0x1110010000211,[.raw 2 0x15f7ff5 14 0x12c020b0401380137012d020908]⟩,⟨2,0x2ede3ea20f215,0x1001000110002,[.raw 2 0x1f7f5ff 29 0x13402012a0229012802261e2101841f0a1e1e1a0a140a120a0e02ca17]⟩,⟨2,0xd479762366a7b,0x1001000111002,[.raw 2 0x1f7f57f 21 0x1340203041932012b012a141f0a1e0a1b0a0d4b0f]⟩,⟨2,0x439ea741c83c0,0x110011001211,[.raw 2 0x35f5f75 10 0x1330203040132020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1154.length) := [(0x3899b300b38be0,1,1),(0x307fe90299cf0a0,1,12),(0x3173fbedd3c23a,1,13),(0xcf1451d14400,1,16),(0xf1c65d63884f90,1,24),(0x88ec112724a3a8,1,45),(0x3203e6212bf132,3,15),(0x9830c984a3a19e,3,16),(0x42b402d8cd2400,3,17),(0x45b83dbc0597ba6,3,36),(0x122770bfec5788,3,38),(0x135da7ff574f4b,3,40),(0x4312001be5f23,3,41),(0x1b0999b855991df,3,48),(0x1e7ebca061a310,7,52),(0x239d0270206cc70,11,11),(0xe8a36d518070,11,17),(0x2d7235e1355e10,11,19),(0x2035790e8132600,11,48),(0x1b427a3ed47860,12,13),(0xb8f652ba26740,13,14),(0x4a6d6628e9bc2,13,18),(0x12fd080e3b182e,13,19),(0x1f4994d308d950,13,20),(0x6a3b6b095e2370,13,24),(0x5e138b47596b0,13,29),(0x1ee70af092a620,13,44),(0x43b9926a087b28,13,45),(0x28a23b9c5a57d8,13,52),(0x56b97f18c3ca0,14,14),(0x2f99697ebc0290,16,35),(0x11c21e3a6cb110,16,49),(0x4981dc3334cc24,16,55),(0xb26d75a6ba39c0,16,56),(0x4e3d0ebc97ca38,17,52),(0x4029d9fbd87428,18,52),(0x22e223eb312b80,20,49),(0x3644c7724f8f30,20,55),(0x60f99e9c2e618,23,52),(0x8c2f9c1b8e3dc0,24,35),(0x1e0d348b33eda8,24,47),(0xaf70d91f0a4db7,24,48),(0xfaf4ec96e9f1b0,24,49),(0x1ff5ff283c7921,24,50),(0x453fc8eb325878,24,52),(0x24a0273376ee6c,24,55),(0x1589f44647ed0,24,56),(0x3cf841b259e330,25,52),(0x217fbddc1d98f0,29,29),(0x4a49788da24dd0,29,36),(0x401288c4a608,29,43),(0x6d9f18816c8210,29,47),(0x5948de4fbceebb,29,48),(0x109a70e1b6fd30,29,49),(0x2f5736fc5106d5,29,50),(0x9d5ee147dca6c,29,55),(0x2ad473c2787780,31,35),(0xf5cfcefe64d28,31,56),(0x16866aded0c0f10,35,36),(0x1e911736ed8850,35,45),(0x899723ef50bef8,36,52),(0x28554b30a5b3440,36,55),(0x2ee08f6b435a5f8,36,56),(0x8652de7652bd1c,37,49),(0x7a67c963529284,37,55),(0x341bfa4c9fba0,38,52),(0x285c161b074954,45,45),(0x818611fdbbc6c,45,48),(0x73253dbbaea88,45,52),(0xc9ffc42c4078aa,45,55),(0xcf4258dec8c924,45,56),(0xcf726de60fff1e,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xdd00309894e20,![1,1,4,0,-4,2,3,-2,-2,4,-4,0,-1]),(0x134740a10f4ce0,![4,-4,0,0,1,-3,4,-1,0,-3,-2,1,0]),(0x6c7c52f52810,![40,22,4,0,-29,-10,-24,-3,-38,-25,27,-5,5])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t1154 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1154

namespace W113Vega13.C08.N1155
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1155.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,22648,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1320201330209020306]⟩,⟨2,89674,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020133020904]⟩,⟨2,0x24e02,0x1001010210001,[.raw 2 0x1f77dfd 23 0x1340207040a370f310a2304210a1e0213041114012311]⟩,⟨2,45854,0x1001010110002,[.raw 2 0x1f775ff 25 0x13402070423372331012b04211c1f021a02130c1132014b13]⟩,⟨2,8282,0x1001010210011,[.raw 2 0x1f77df5 12 0x1340207020106012f020604]⟩,⟨2,3953,0x1101010210011,[.raw 2 0x1777df5 16 0x134020b02070201080135012f012d06]⟩,⟨2,3579,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x1320209040133020304]⟩,⟨2,18825,0x1001011210001,[.raw 2 0x1f75dfd 10 0x12e020704012f020104]⟩,⟨2,63189,0x1101011210011,[.raw 2 0x1775df5 25 0x1933012801260a1e141a221914130a0d01aa0b018713013102]⟩,⟨2,34401,0x1101100111002,[.raw 2 0x175f57f 21 0x534011f011d011801120110050b05030511013502]⟩,⟨2,1133,0x1021011010011,[.raw 2 0x1f75df5 30 0x4f13504f12d1a2b012614210a190a170a15028e1404920d0aad15012f02]⟩,⟨2,60596,0x1121011010011,[.raw 2 0x1775df5 22 0x12902260a210a1f0a1a0a160a13420d01a511013102]⟩,⟨2,6223,0x111011000211,[.raw 2 0x3575ff5 8 0x133020904013002]⟩,⟨2,12469,0x1001100111002,[.raw 2 0x1f5f57f 21 0xf340a24021f021d02180214021214030f11013302]⟩,⟨2,17210,0x2111011000011,[.raw 2 0x3575ff5 8 0x137020704013002]⟩,⟨2,0x271e3,0x20110101100,[.raw 2 0x3fd775f 19 0x1360203040a3705300220021d021a040d0f0d]⟩,⟨2,24907,0x110011000211,[.raw 2 0x35f5ff5 19 0x13302053705310530021d021a041802110f0f]⟩,⟨2,0x1cf55,0x110101001112,[.raw 2 0x35ddf57 25 0x23372331012b04211c1f021a02130c1132014b130134020704]⟩,⟨2,15473,0x1121011010001,[.raw 2 0x1775dfd 15 0x1937012b0126320719090131020104]⟩,⟨2,47968,0x2000100110100,[.raw 2 0x3fdf5df 10 0x1320201370207020306]⟩,⟨2,93735,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020137020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1155.length) := [(16233,0,0),(33516,0,1),(33246,0,2),(33377,0,3),(34018,0,4),(32679,0,5),(33695,0,6),(32555,0,7),(33616,0,8),(32653,0,9),(33816,0,10),(33392,0,11),(34774,0,12),(0x99672,1,1),(33398,1,2),(33341,1,3),(33365,1,4),(33306,1,5),(33324,1,6),(33451,1,7),(33368,1,8),(33435,1,9),(33377,1,10),(33433,1,11),(33341,1,12),(0x76e4d,1,14),(0x2beee,1,16),(0x41c30,1,17),(3330,1,20),(48553,1,29),(0x7680b,1,30),(0x26efc5,1,55),(16624,2,2),(33352,2,3),(33631,2,4),(32835,2,5),(33101,2,6),(33344,2,7),(33344,2,8),(33228,2,9),(33842,2,10),(33398,2,11),(34049,2,12),(16701,3,3),(33446,3,4),(33383,3,5),(33353,3,6),(33331,3,7),(33428,3,8),(33381,3,9),(33391,3,10),(0x194f39,3,11),(0x1fd68c,3,12),(0xa92fb,3,13),(0x8d9dd,3,15),(0x69147,3,17),(98939,3,18),(0x146298,3,24),(0x4e125,3,29),(0xb91fb,3,33),(73433,3,43),(0x2a9b56,3,55),(16522,4,4),(33477,4,5),(33120,4,6),(33940,4,7),(33254,4,8),(33707,4,9),(33182,4,10),(33403,4,11),(32897,4,12),(17378,5,5),(34244,5,6),(32898,5,7),(33303,5,8),(33450,5,9),(33021,5,10),(33369,5,11),(32761,5,12),(16703,6,6),(33996,6,7),(33136,6,8),(33823,6,9),(33211,6,10),(33368,6,11),(32297,6,12),(40509,6,24),(16022,7,7),(33596,7,8),(0x88b803,7,9),(33427,7,10),(33348,7,11),(34674,7,12),(16563,8,8),(33667,8,9),(33410,8,10),(33397,8,11),(33654,8,12),(16442,9,9),(33575,9,10),(33370,9,11),(33722,9,12),(0xe6600,9,36),(16556,10,10),(33364,10,11),(33434,10,12),(16716,11,11),(33370,11,12),(0x2d71b,11,17),(0x3e5140,11,48),(0xb5271,11,51),(0x1d37b,11,53),(16148,12,12),(16735,13,29),(71121,13,31),(0xdd006,13,52),(97034,13,55),(16663,17,24),(0x4233b,17,29),(41974,17,47),(44919,17,55),(0x37c15,19,24),(65664,24,25),(92223,24,26),(22810,24,33),(0x771bc,24,35),(82940,24,46),(0xc3733,24,48),(0xd9cfb,24,49),(0x86038,24,53),(0x10543f,24,55),(5466,25,43),(0x1d117,25,52),(61443,29,29),(9338,29,43),(0x2935c,29,45),(0x7c6ac,29,48),(0xb81b9,29,55),(62505,30,47),(13576,30,49),(74977,31,53),(0x441bf,32,55),(0x4283de,35,36),(0x5eda0,35,55),(0x1a4ef,36,43),(23076,43,52),(27944,43,55),(0x40bcd,45,49),(0x18a7e,47,49),(0x61077,49,49),(0x1e6227,51,55),(0x112511,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(405,![17,0,33,0,-11,-7,20,-27,5,6,-40,0,0]),(927,![37,-2,9,0,-19,6,-21,39,-5,21,-7,0,-40]),(64876,![1,0,2,0,0,-4,-2,1,1,0,1,0,2]),(1132,![15,1,15,0,2,-40,-22,6,6,-5,10,0,22]),(4176,![12,2,-14,0,-8,9,0,2,-40,28,-7,0,36])]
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
theorem conclusion : AffineWireTree.Solves t1155 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1155

namespace W113Vega13.C08.N1158
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1158.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x57df94574ea86f7dabfa2,0x1001200111000,[.raw 2 0x1f7f57f 27 0x134020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0xa4d7a160918c9b5cc46dc,0x2001100111000,[.raw 2 0x3f5f57f 10 0x13402012c020b020606]⟩,⟨2,0x12abc1cb78c99ca52c4c44,0x1000100211100,[.raw 2 0x1fdfd5f 15 0x1300205320f2f021b0619020d0a0b]⟩,⟨2,0x59e1470199a5730de7a02,0x1001011210001,[.raw 2 0x1f75dfd 10 0x12e020704012f020104]⟩,⟨2,0x7708cba0cbac5154e3dc8,0x1021011010011,[.raw 2 0x1f75df5 21 0x532052d0a2c0220021d02190218020d0a11012f02]⟩,⟨2,0x4b28bc43a51cdd599518e,0x1121011010011,[.raw 2 0x1775df5 22 0x12902260a210a1f0a1a0a160a13420d01a511013102]⟩,⟨2,0x2574b36675d9b1562c2d,0x10110201100,[.raw 2 0x3dd7f5f 12 0x131020704012e020b020106]⟩,⟨2,0x4de62245eb8b6b4af6f9a,0x110211000111,[.raw 2 0x35f5fd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013402]⟩,⟨2,0x87fff224eb81e934b30e,0x2110011000111,[.raw 2 0x35f5fd5 10 0x12c020b020606013402]⟩,⟨2,0x43923de69b9ee067844a,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨2,0x16f9d0799a17831bd9c38,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x12e020104012f020704]⟩,⟨2,0x6f904966b3bcb8d4109a2,0x1020010000111,[.raw 2 0x1ff7fd5 33 0x12c020293340182320b260284233a20401e6e1d461c061a061406110c0d04c419]⟩,⟨2,0x2d94185202a5eea21e30b,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x5fb2def3c25bdfc390e29,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,0x64d28a4b3780b9b50cf1f,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012e02]⟩,⟨2,0x186e2c117a1aabf2c86d0,0x20100101100,[.raw 2 0x3fdf75f 22 0x13102012902260a210a1f0a1a0a160a13420d01a511]⟩,⟨2,0x253b39b7ecd7962059430,0x1000100110102,[.raw 2 0x1fdf5df 11 0x1930012b012a1907013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1158.length) := [(0x317775e7477142eb095384,1,13),(0x3d7ae33b213a1d8b7f26e8,1,16),(0x1d8f20bd381b99a705522,1,40),(0x28a37ad8aef134e4b71898,11,16),(0xe631d7688405d17e0bd6,11,42),(0x8ee901a0526ebbf66724,13,26),(0x485dd878b5ba0eb997598,13,33),(0x14490e8944dd6efd0ed2,13,43),(0x2333610767a0e0c4981f0e,13,44),(0x191b08f6efaeaccd9a5f0a,13,50),(0x33c44043b5a1e0c3f86e26,13,51),(0x8c2184796939bb2121ae0,14,50),(0x56b7e2cbb4051aa18924c,14,51),(0x387b93975d82e43ad36c0,15,50),(0x36bbc32498cffb496e168,16,16),(0x9c25cbb70cfcc7274fc8,16,43),(0xc737a7e108fe62d12ecb6,16,44),(0x1910332da670d5b091e1ec,16,50),(0x1824ff99e7621929be4c2e,16,51),(0xc41454545372f5b1e74ac,17,17),(0x96e74696237a2180d31cc,17,25),(0x7de42ee46e8b445489f96,17,50),(0x16f1e5bdbb9318a96f01a,18,43),(0x1d9276927a5a88fd26fac,19,30),(0x443fd0f68764764f2ab82,19,51),(0x377c68f3d6bbfad78870,20,51),(0x35f49b93c54972dd26468,23,49),(0x13efea670de3cdbdd350fa,23,50),(0x690d7250805f43ee9e0ac,23,51),(0x2e262feff7a4cbf1696f4,24,25),(0x26f0c6b88c103550cd664,24,26),(0x6d489376df4e8e0465844,24,29),(0x11d5184ada6d8206d5b26c,24,34),(0x3699018d116d8bb5493ebe,24,49),(0x6179deb6607c49fd40594,24,50),(0x83e7620cb620c2ab6bfd4,25,25),(0x6169dc6c6b03c14d2ea54,25,26),(0xfe7dfa012c5bfcf6b6c1c,25,27),(0x1ac47b96084d466a88c880,25,45),(0x616ae8b0f45bd5f291784,25,46),(0xc56965ff24dc9c905f880,25,49),(0x17ff73a28c1c6249389ec0,25,50),(0x11ad3cbe4a93f3b6291c32,26,44),(0x2eb886f1ff2e4ea055a24,27,27),(0x26d49df8dd2b5ffdd7350,27,29),(0x7b538951ffb04da22741c,27,47),(0xba275091708a1fee6dc64,29,29),(0xea37d310e906d5285622c,29,30),(0x51cd619204eb2ec7ff2,29,38),(0x325eff45ec73f6a900d8,29,41),(0x4eae721310fca812ed25c,30,31),(0xc9fc6775da5dd1bd760,30,42),(0x1c295a973f324723eb499e,30,47),(0x27d2438e4abf062c26363c,30,49),(0x2f36d841091f578ce29128,31,35),(0x15ab985842335a69838fc,31,43),(0x26446cd08a3811f9951cba,31,49),(0xe0faa7054a6611bbb1002,31,50),(0x10ac8431fd5deb96248c4,33,33),(0x16b8120327e392af55c1c6,33,50),(0xaa2e169723d55ac6d142,36,43),(0x421d0a22847fcd9d803e,37,43),(0xb5562df1a4ca3fb17e4,38,43),(0xca39827a64ea84d794ff,38,49),(0x3d8e0db3167623fec26ce,38,50),(0x4ccad757454556ec62c73,38,52),(0x292060998ca89cde5792,40,43),(0xdf2f10ecfebdee06245,41,43),(0x1752a90beedf66c179dc3,41,47),(0x18cc041c39be195e828dd,41,49),(0xaf36eac7b79b244511da,42,50),(0x2767bb3a80bb890459913,42,51),(0x37763b26cad01fe427dae,43,45),(0x153ea365ea9b33be8dbbf,43,52),(0xd1b287f9a297cd81709c9,44,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t1158 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1158

namespace W113Vega13.C08.N1159
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1159.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4f85d,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020134020904]⟩,⟨2,54077,0x111011000211,[.raw 2 0x3575ff5 8 0x134020904013002]⟩,⟨2,59244,0x110011000211,[.raw 2 0x35f5ff5 8 0x134020130020904]⟩,⟨2,0x21555,0x10110201100,[.raw 2 0x3dd7f5f 12 0x131020704012e020b020106]⟩,⟨2,0x1b7a0,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e020b04]⟩,⟨2,58401,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0x242af,0x110012000111,[.raw 2 0x35f7fd5 6 0x13402012d02]⟩,⟨2,1088,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12d02013402]⟩,⟨2,90601,0x1121011010011,[.raw 2 0x1775df5 22 0x12902260a210a1f0a1a0a160a13420d01a511013102]⟩,⟨2,13643,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x12e020104012f020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1159.length) := [(39136,0,0),(74840,0,1),(75746,0,2),(74533,0,3),(76731,0,4),(75551,0,5),(76386,0,6),(74493,0,7),(76044,0,8),(75355,0,9),(75237,0,10),(76238,0,11),(74471,0,12),(0x18759b,1,1),(76655,1,2),(76821,1,3),(74990,1,4),(76781,1,5),(75499,1,6),(77028,1,7),(75524,1,8),(75997,1,9),(75616,1,10),(0x274555,1,11),(76983,1,12),(49775,1,14),(0x7cf7e,1,16),(0xf4482,1,24),(0xbf00a,1,27),(0x28057,1,30),(37921,1,37),(0x265fc1,1,45),(38303,2,2),(76489,2,3),(74706,2,4),(77040,2,5),(76241,2,6),(76401,2,7),(75822,2,8),(76086,2,9),(74954,2,10),(76061,2,11),(76220,2,12),(38211,3,3),(75426,3,4),(75925,3,5),(75238,3,6),(77093,3,7),(75699,3,8),(76462,3,9),(76463,3,10),(75638,3,11),(76932,3,12),(0x24cb29,3,13),(0x99735,3,24),(39826,3,29),(3664,3,43),(0x20afc6,3,47),(0xf8818,3,48),(39118,4,4),(74510,4,5),(75437,4,6),(75281,4,7),(75769,4,8),(75559,4,9),(76862,4,10),(75506,4,11),(75562,4,12),(38367,5,5),(75927,5,6),(76665,5,7),(75837,5,8),(76455,5,9),(75238,5,10),(76004,5,11),(76286,5,12),(37977,6,6),(75864,6,7),(76167,6,8),(76314,6,9),(75838,6,10),(75852,6,11),(75401,6,12),(38427,7,7),(75754,7,8),(76277,7,9),(75622,7,10),(75822,7,11),(77019,7,12),(0x177470,7,44),(38130,8,8),(76367,8,9),(76011,8,10),(75771,8,11),(75496,8,12),(38736,9,9),(75187,9,10),(74963,9,11),(75812,9,12),(38579,10,10),(76206,10,11),(76282,10,12),(0x171140,11,11),(75944,11,12),(0xcaebc,11,17),(0x17f783,11,48),(0x121040,11,52),(38618,12,12),(0x3cd73,13,24),(86673,13,36),(0x186e5,13,44),(0x238cd,13,48),(84288,15,50),(28514,16,43),(12391,16,44),(44847,16,47),(0x4a0af,16,48),(0x44aaa,16,49),(0x2615f,16,51),(0x2537b,16,52),(6621,17,19),(10692,18,29),(17442,19,25),(16896,19,30),(0x1ff01,19,52),(0x26b9b,20,50),(0x64212,21,50),(53232,24,25),(0x61acb,24,35),(15317,24,43),(0x21d47,24,45),(0xfbbc9,24,49),(0x42249,24,51),(8891,25,31),(0x5f0d8,27,50),(0x2cf23,28,50),(0x1ca246,29,36),(0x2b8dd,29,48),(0x5f76b,29,49),(0xbba8d,30,44),(0x7e476,30,49),(0x2c472,31,47),(0x59803,31,49),(0x5a3fe,31,50),(0x3f5e3,32,36),(0x42a35,34,50),(0x2b4c81,35,36),(51125,36,43),(0x8944d,36,47),(0x1beff9,36,49),(0x29fe35,36,51),(48845,38,49),(69835,39,50),(13010,41,50),(1589,43,43),(21643,43,44),(60705,43,45),(20164,43,50),(0xdb185,44,44),(0x44c97,44,51),(0x24054,44,52),(14119,49,49),(0x602d5,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(57736,![3,0,2,-2,-3,2,2,-1,1,2,-4,0,-2]),(232,![28,0,25,-17,-35,25,17,-5,6,16,-40,1,-22]),(1827,![1,-1,25,-40,-15,-21,-30,18,-3,16,24,-4,-1]),(370,![40,-20,-20,10,8,17,-34,25,-27,-11,-8,-30,-6]),(121,![10,10,9,-5,-11,6,-6,-1,-13,-40,3,29,9]),(328,![34,-40,-22,-31,21,-25,14,-39,15,-14,17,13,-35])]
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
theorem conclusion : AffineWireTree.Solves t1159 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1159

namespace W113Vega13.C08.N1160
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1160.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3426102e8ce2ca567c,0x1000200111100,[.raw 2 0x1fff55f 25 0x1300219330f3205250a22021d061b02190818020d0a072315]⟩,⟨2,0x317e93da8127a8374,0x111211000011,[.raw 2 0x3575ff5 25 0x19330f3205250a22021d061b02190818020d0a072315013002]⟩,⟨2,0x1818cc799911f86a6c,0x110211000011,[.raw 2 0x35f5ff5 10 0x1330207040130020904]⟩,⟨2,0x9a1596dbd1e7e5304,0x1020010000111,[.raw 2 0x1ff7fd5 21 0x12c0205320a2f052d0220021d02190218020d0a11]⟩,⟨2,0x738034084bc0a3890,0x2010010000111,[.raw 2 0x3df7fd5 8 0x12c02012d020b04]⟩,⟨2,0x106ff0ac78e64157f4,0x2110010000111,[.raw 2 0x35f7fd5 8 0x12c020b04012d02]⟩,⟨2,0x466da3bf239761220,0x10110201100,[.raw 2 0x3dd7f5f 12 0x131020704012e020b020106]⟩,⟨2,0xfe904e925e4a8e5f8,0x110110201100,[.raw 2 0x35d7f5f 10 0x12f020704012e020104]⟩,⟨2,0xd6e0bd70156d2cfd4,0x110201000011,[.raw 2 0x35fdff5 26 0x13302012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x14fde801882ad71b2c,0x1021011010011,[.raw 2 0x1f75df5 25 0x5320a31052d0a2c0221021d04190418080d0a061415012f02]⟩,⟨2,0x565b8b5cbe28d9f50,0x111011001012,[.raw 2 0x3575f77 11 0x132021930012b012a1907]⟩,⟨2,0x1122ddcce6b4413cb8,0x20100101100,[.raw 2 0x3fdf75f 27 0x13102022a0129022801261e210a1e1e1a0a140a11018e0d02ca15]⟩,⟨2,0x86f2ad61bb0bd858c,0x1001011210001,[.raw 2 0x1f75dfd 10 0x12e020704012f020104]⟩,⟨2,0xc3af9348346ade268,0x1101011210001,[.raw 2 0x1775dfd 12 0x12e020b0207060131020104]⟩,⟨2,0xa6f2ba44bc1376134,0x110110001112,[.raw 2 0x35d7f57 29 0x19331932192f192c012b0c1f021d021a14180210320b28013719012e02]⟩,⟨2,0x46cb84ed0aabfe7c4,0x1001010111102,[.raw 2 0x1f7755f 32 0x64326430122b032804a623461f1e1a01dc18461628121e116e0e04f119013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1160.length) := [(0x506cd3edae410e8ff8,1,25),(0x13d6e15bd7344c8d48,1,38),(0x24c37da9dd8e0fd9e60,1,51),(0x548b16cc413e584e30,2,25),(0x1b835294d6d91d505ac,2,51),(0x11db06bf5801a84a88,7,24),(0x3bd700cf9c9b9008efc,7,49),(0x102dddf53e68ead1158,9,30),(0x920560b1435b74d68,9,38),(0x93309a4feb8220a988,11,11),(0xba0a78647f05039e10,11,16),(0x95e6929a4157093db8,11,35),(0x1138558fcd6e7faf48,11,43),(0x3165a192a76505a8c,12,43),(0x494517d086e5da628,13,13),(0x671431427b16711d0,13,14),(0x15a02511feadbf7d98,13,24),(0xa9ad2323804e99040,13,33),(0x286074d057c4c6e04,13,43),(0x3f5162ab68b6d6d02c,13,44),(0xa246d242238bfce3f4,13,48),(0x25c3f3e7bdb3375132,13,50),(0x11dff17cc427d545d0,14,14),(0xbd6969dd328392d78,14,45),(0xdc6e5c6f5e579e616,14,50),(0x169d74c6d6d0c665c4,15,44),(0x45fb973bff68735358,15,50),(0xf2ba5a5b4a5bc3bf0,16,35),(0x63d7e64831655b8b2c,16,44),(0x24504d81e6f1074790,17,17),(0xbd28200a1da9ba00,18,35),(0x40aef55e4987b07c,19,50),(0x660975b157d811b9a,23,50),(0x2045268f08023410f0,24,24),(0x1bd82c9acf06462590,24,25),(0x195fec0f7c0c38bee8,24,29),(0x9392cd645ba23df0,24,38),(0xad088b94e8b77dc,24,43),(0x5fd4e461d02b4bb5d8,24,44),(0x2a522fcae9b445a834,24,49),(0x4ccf8728a9c6b39ec6,24,50),(0x12254845d1dd907d14,24,51),(0x2677bc30cd05952d58,25,25),(0x37eb89f9946f90380,25,26),(0x9ae63314a38024c88,25,27),(0x4aa8d6a2701abdf5e6,25,50),(0x344c063579d44f9228,26,44),(0x56cc6ce1da8932404e,26,50),(0x20c4178fb02fe99e5c,27,49),(0x136375547a847a5c1c,27,51),(0xe0e11bc8dc93e3ac8,29,29),(0x5acc48753041155c,29,38),(0x27cfc9809cc119f150,30,34),(0x442397ce9f6b6326ac,30,47),(0x1d6166282bb772af84,30,49),(0x56cf3c4a7f7ff1d410,30,51),(0x265cbfdb67d64d21d0,31,35),(0x46f3c175188e830924,31,50),(0x1bf1d89a4671cde08c,32,44),(0x6e6e901a76ae6a7f0,33,44),(0x56ce20cad340210d44,33,50),(0x15a0bbf3cedc1954270,35,48),(0x386e814cb1180d43f8,35,51),(0x846ee6594b544ba3c,37,43),(0x166565a42c9b8dac0,38,44),(0x457a5b696161ab684,38,49),(0x31da0d32ce3427918,38,50),(0x4b80aeece659354a,40,43),(0x811495831fc3b9497,41,50),(0x2f580f02cfcff7fc0,43,46),(0x3dd6ba6d9ab9ac3dd,43,50),(0xff306469f0841d696,43,51),(0x3d81c2ceb7f723ef6,44,44),(0x24c07170d5a4b9bf996,48,48),(0x1e88d4776e2dd94b10,49,49),(0x9cc086a6f6855305a,49,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1160 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1160

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve1160 : AffineWireTree.Solves t1160 goal := N1160.conclusion
theorem solve1159 : AffineWireTree.Solves t1159 goal := N1159.conclusion
theorem solve1158 : AffineWireTree.Solves t1158 goal := N1158.conclusion
theorem solve1157 : AffineWireTree.Solves t1157 goal := AffineWireTree.combine t1157 l1157 goal solve1158 solve1159
theorem solve1156 : AffineWireTree.Solves t1156 goal := AffineWireTree.combine t1156 l1156 goal solve1157 solve1160
theorem solve1155 : AffineWireTree.Solves t1155 goal := N1155.conclusion
theorem solve1154 : AffineWireTree.Solves t1154 goal := N1154.conclusion
theorem solve1153 : AffineWireTree.Solves t1153 goal := N1153.conclusion
theorem solve1152 : AffineWireTree.Solves t1152 goal := N1152.conclusion
theorem solve1151 : AffineWireTree.Solves t1151 goal := AffineWireTree.combine t1151 l1151 goal solve1152 solve1153
theorem solve1150 : AffineWireTree.Solves t1150 goal := N1150.conclusion
theorem solve1149 : AffineWireTree.Solves t1149 goal := AffineWireTree.combine t1149 l1149 goal solve1150 solve1151
theorem solve1148 : AffineWireTree.Solves t1148 goal := AffineWireTree.combine t1148 l1148 goal solve1149 solve1154
theorem solve1147 : AffineWireTree.Solves t1147 goal := AffineWireTree.combine t1147 l1147 goal solve1148 solve1155
theorem solve1146 : AffineWireTree.Solves t1146 goal := N1146.conclusion
theorem solve1145 : AffineWireTree.Solves t1145 goal := AffineWireTree.combine t1145 l1145 goal solve1146 solve1147
theorem solve1144 : AffineWireTree.Solves t1144 goal := N1144.conclusion
theorem solve1143 : AffineWireTree.Solves t1143 goal := N1143.conclusion
theorem solve1142 : AffineWireTree.Solves t1142 goal := AffineWireTree.combine t1142 l1142 goal solve1143 solve1144
theorem solve1141 : AffineWireTree.Solves t1141 goal := AffineWireTree.combine t1141 l1141 goal solve1142 solve1145
theorem solve1140 : AffineWireTree.Solves t1140 goal := N1140.conclusion
theorem solve1139 : AffineWireTree.Solves t1139 goal := N1139.conclusion
theorem solve1138 : AffineWireTree.Solves t1138 goal := AffineWireTree.combine t1138 l1138 goal solve1139 solve1140
theorem solve1137 : AffineWireTree.Solves t1137 goal := N1137.conclusion
theorem solve1136 : AffineWireTree.Solves t1136 goal := N1136.conclusion
theorem solve1135 : AffineWireTree.Solves t1135 goal := AffineWireTree.combine t1135 l1135 goal solve1136 solve1137
theorem solve1134 : AffineWireTree.Solves t1134 goal := AffineWireTree.combine t1134 l1134 goal solve1135 solve1138
theorem solve1133 : AffineWireTree.Solves t1133 goal := AffineWireTree.combine t1133 l1133 goal solve1134 solve1141
theorem solve1132 : AffineWireTree.Solves t1132 goal := N1132.conclusion
theorem solve1131 : AffineWireTree.Solves t1131 goal := N1131.conclusion
theorem solve1130 : AffineWireTree.Solves t1130 goal := AffineWireTree.combine t1130 l1130 goal solve1131 solve1132
theorem solve1129 : AffineWireTree.Solves t1129 goal := N1129.conclusion
theorem solve1128 : AffineWireTree.Solves t1128 goal := AffineWireTree.combine t1128 l1128 goal solve1129 solve1130
theorem solve1127 : AffineWireTree.Solves t1127 goal := N1127.conclusion
theorem solve1126 : AffineWireTree.Solves t1126 goal := AffineWireTree.combine t1126 l1126 goal solve1127 solve1128
theorem solve1125 : AffineWireTree.Solves t1125 goal := AffineWireTree.combine t1125 l1125 goal solve1126 solve1133
theorem solve1124 : AffineWireTree.Solves t1124 goal := AffineWireTree.combine t1124 l1124 goal solve1125 solve1156
end W113Vega13.C08

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C08 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 8 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = true
      rw [pair1]
      exact decide_eq_true h1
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 8 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 5255 := eval_mask w 5255 l0 (by decide +kernel)
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 5255 (by decide)
    have e1 : evalLinear l1 x = signedMass w 3207 := eval_mask w 3207 l1 (by decide +kernel)
    have v565 : Valid t565 x := by
      refine push_valid 38 t1 ⟨negLinear l1, true⟩ x v1 ?_
      change 0 < evalLinear (negLinear l1) x
      rw [evalLinear_neg, e1]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e565 : evalLinear l565 x = signedMass w 3470 := eval_mask w 3470 l565 (by decide +kernel)
    have v643 : Valid t643 x := by
      refine push_valid 38 t565 ⟨negLinear l565, true⟩ x v565 ?_
      change 0 < evalLinear (negLinear l565) x
      rw [evalLinear_neg, e565]
      exact neg_pos.mpr (hneg 3470 (by decide))
    have e643 : evalLinear l643 x = signedMass w 4819 := eval_mask w 4819 l643 (by decide +kernel)
    have v911 : Valid t911 x := by
      refine push_valid 38 t643 ⟨negLinear l643, true⟩ x v643 ?_
      change 0 < evalLinear (negLinear l643) x
      rw [evalLinear_neg, e643]
      exact neg_pos.mpr (hneg 4819 (by decide))
    have e911 : evalLinear l911 x = signedMass w 4412 := eval_mask w 4412 l911 (by decide +kernel)
    have v912 : Valid t912 x := by
      refine push_valid 38 t911 ⟨l911, false⟩ x v911 ?_
      change 0 ≤ evalLinear l911 x
      rw [e911]
      exact hpos 4412 (by decide)
    have e912 : evalLinear l912 x = signedMass w 6867 := eval_mask w 6867 l912 (by decide +kernel)
    have v1124 : Valid t1124 x := by
      refine push_valid 38 t912 ⟨negLinear l912, true⟩ x v912 ?_
      change 0 < evalLinear (negLinear l912) x
      rw [evalLinear_neg, e912]
      exact neg_pos.mpr (hneg 6867 (by decide))
    exact solve1124 x (fun j => hw.nonneg _) (weights_mass w hw) v1124
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
