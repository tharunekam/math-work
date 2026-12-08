import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
def t1212 := AffineClosure.negative t0 l0
def l1212 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,1,-1,1]
def t1213 := AffineClosure.positive t1212 l1212
def l1213 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1214 := AffineClosure.positive t1213 l1213
def l1214 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1784 := AffineClosure.negative t1214 l1214
def l1784 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1785 := AffineClosure.positive t1784 l1784
def l1785 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t1786 := AffineClosure.positive t1785 l1785
def l1786 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1787 := AffineClosure.positive t1786 l1786
def l1787 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t1788 := AffineClosure.positive t1787 l1787
def l1788 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t1789 := AffineClosure.positive t1788 l1788
def t1790 := AffineClosure.negative t1788 l1788
def l1790 : Linear 13 := ![-1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t1791 := AffineClosure.positive t1790 l1790
def l1791 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1792 := AffineClosure.positive t1791 l1791
def l1792 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1793 := AffineClosure.positive t1792 l1792
def t1794 := AffineClosure.negative t1792 l1792
def t1795 := AffineClosure.negative t1791 l1791
def t1796 := AffineClosure.negative t1790 l1790
def l1796 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t1797 := AffineClosure.positive t1796 l1796
def l1797 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t1798 := AffineClosure.positive t1797 l1797
def l1798 : Linear 13 := ![-1,1,1,1,1,-1,1,-1,1,1,-1,-1,1]
def t1799 := AffineClosure.positive t1798 l1798
def t1800 := AffineClosure.negative t1798 l1798
def t1801 := AffineClosure.negative t1797 l1797
def t1802 := AffineClosure.negative t1796 l1796
def l1802 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t1803 := AffineClosure.positive t1802 l1802
def t1804 := AffineClosure.negative t1802 l1802
def t1805 := AffineClosure.negative t1787 l1787
def l1805 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t1806 := AffineClosure.positive t1805 l1805
def l1806 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t1807 := AffineClosure.positive t1806 l1806
def l1807 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1808 := AffineClosure.positive t1807 l1807
def l1808 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1809 := AffineClosure.positive t1808 l1808
def t1810 := AffineClosure.negative t1808 l1808
def l1810 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1811 := AffineClosure.positive t1810 l1810
def l1811 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1812 := AffineClosure.positive t1811 l1811
def t1813 := AffineClosure.negative t1811 l1811
def t1814 := AffineClosure.negative t1810 l1810
def t1815 := AffineClosure.negative t1807 l1807
def t1816 := AffineClosure.negative t1806 l1806
def l1816 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t1817 := AffineClosure.positive t1816 l1816
def t1818 := AffineClosure.negative t1816 l1816
def t1819 := AffineClosure.negative t1805 l1805
def l1819 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1820 := AffineClosure.positive t1819 l1819
def l1820 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,-1,1,1]
def t1821 := AffineClosure.positive t1820 l1820
def l1821 : Linear 13 := ![-1,-1,1,1,1,-1,-1,-1,1,1,1,1,-1]
def t1822 := AffineClosure.positive t1821 l1821
def l1822 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t1823 := AffineClosure.positive t1822 l1822
def l1823 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,-1,1]
def t1824 := AffineClosure.positive t1823 l1823
def l1824 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1825 := AffineClosure.positive t1824 l1824
def t1826 := AffineClosure.negative t1824 l1824
def t1827 := AffineClosure.negative t1823 l1823
def t1828 := AffineClosure.negative t1822 l1822
def t1829 := AffineClosure.negative t1821 l1821
def t1830 := AffineClosure.negative t1820 l1820
def l1830 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1,1]
def t1831 := AffineClosure.positive t1830 l1830
def t1832 := AffineClosure.negative t1830 l1830
def l1832 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1833 := AffineClosure.positive t1832 l1832
def t1834 := AffineClosure.negative t1832 l1832
def t1835 := AffineClosure.negative t1819 l1819
def l1835 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t1836 := AffineClosure.positive t1835 l1835
def l1836 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1837 := AffineClosure.positive t1836 l1836
def l1837 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t1838 := AffineClosure.positive t1837 l1837
def l1838 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,1]
def t1839 := AffineClosure.positive t1838 l1838
def l1839 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1840 := AffineClosure.positive t1839 l1839
def t1841 := AffineClosure.negative t1839 l1839
def t1842 := AffineClosure.negative t1838 l1838
def t1843 := AffineClosure.negative t1837 l1837
def t1844 := AffineClosure.negative t1836 l1836
def l1844 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t1845 := AffineClosure.positive t1844 l1844
def t1846 := AffineClosure.negative t1844 l1844
def t1847 := AffineClosure.negative t1835 l1835
def l1847 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1848 := AffineClosure.positive t1847 l1847
def l1848 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t1849 := AffineClosure.positive t1848 l1848
def t1850 := AffineClosure.negative t1848 l1848
def t1851 := AffineClosure.negative t1847 l1847
def t1852 := AffineClosure.negative t1786 l1786
def l1852 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t1853 := AffineClosure.positive t1852 l1852
def l1853 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,-1]
def t1854 := AffineClosure.positive t1853 l1853
def l1854 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t1855 := AffineClosure.positive t1854 l1854
def l1855 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1856 := AffineClosure.positive t1855 l1855
def t1857 := AffineClosure.negative t1855 l1855
def t1858 := AffineClosure.negative t1854 l1854
def l1858 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t1859 := AffineClosure.positive t1858 l1858
def l1859 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,-1]
def t1860 := AffineClosure.positive t1859 l1859
def t1861 := AffineClosure.negative t1859 l1859
def t1862 := AffineClosure.negative t1858 l1858
def l1862 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t1863 := AffineClosure.positive t1862 l1862
def l1863 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t1864 := AffineClosure.positive t1863 l1863
def l1864 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t1865 := AffineClosure.positive t1864 l1864
def l1865 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1866 := AffineClosure.positive t1865 l1865
def t1867 := AffineClosure.negative t1865 l1865
def t1868 := AffineClosure.negative t1864 l1864
def l1868 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t1869 := AffineClosure.positive t1868 l1868
def t1870 := AffineClosure.negative t1868 l1868
def t1871 := AffineClosure.negative t1863 l1863
def t1872 := AffineClosure.negative t1862 l1862
def t1873 := AffineClosure.negative t1853 l1853
def l1873 : Linear 13 := ![1,1,1,1,1,-1,-1,1,-1,-1,-1,-1,1]
def t1874 := AffineClosure.positive t1873 l1873
def t1875 := AffineClosure.negative t1873 l1873
def l1875 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1876 := AffineClosure.positive t1875 l1875
def t1877 := AffineClosure.negative t1875 l1875
def t1878 := AffineClosure.negative t1852 l1852
def l1878 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t1879 := AffineClosure.positive t1878 l1878
def t1880 := AffineClosure.negative t1878 l1878
def l1880 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t1881 := AffineClosure.positive t1880 l1880
def t1882 := AffineClosure.negative t1880 l1880
end W113Vega13.C08

namespace W113Vega13.C08.N1789
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1789
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1789.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2b353da689ad853efc,0x1000100121100,[.raw 2 0x1fdf75f 19 0x13002053405320220021d021b0219020d0a0f]⟩,⟨2,0x230525898ec3e358ea,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f02192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,0x118adb4d514a7a645c,0x110101020011,[.raw 2 0x35ddff5 27 0x1962f01962d062b012902ac240a21781d3c0e02c5110134020204]⟩,⟨2,0x124b4e11206d040174,0x111011020011,[.raw 2 0x3575ff5 19 0x53405320220021d021b0219020d0a0f013002]⟩,⟨2,0x5587dd7a64e851e32,0x1001010121100,[.raw 2 0x1f7775f 27 0x13402020401962f01962d062b012902ac240a21781d3c0e02c511]⟩,⟨2,0x46f096cddeab758de,0x101101012001,[.raw 2 0x375ddfd 6 0x13102012d02]⟩,⟨2,0x1dded7ee178d3bcb46,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x651a459e17fb3de0c,0x100101011002,[.raw 2 0x37ddd7f 29 0x13302192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,0x105563257be2635190,0x1010010102110,[.raw 2 0x1df77d7 6 0x12d02013102]⟩,⟨2,0x17cd24dbfc1b5a7682,0x100101121000,[.raw 2 0x37dd77f 27 0x12f025f2d042b0221281d021a281802150214020f280e020d6917]⟩,⟨2,0x1bcf8a8c7c18b1bfb6,0x1001020111000,[.raw 2 0x1f7f57f 27 0x134020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1789.length) := [(0x13d7804a5b9a7e54e0,1,16),(0x218f1b0d32d8556c,1,41),(0x5b910e05f88d0c752,2,42),(0x24dd85d4ac406f9098,6,42),(0x12cebdebbaf642018,12,30),(0x3c2f2c8befe0d338,13,14),(0x117ec6a1cd450d2e00,13,29),(0x76153b068664623c2c,13,45),(0x8abd7b8afa9e903fac,13,51),(0xee338e0210d6c7ee0,13,52),(0x36c406b988fabf5fc,14,16),(0xed0790b7fa84271fc,14,17),(0x1bedb194e7b08b8aac,14,18),(0x1ab5e43d1b3b5960d0,14,19),(0xdc2c1e282683e8cbc,14,23),(0x3091ec3ef88b4ac10,14,24),(0x43bdd45038f924010,14,26),(0x17a5bbcdfb3c28d574,14,33),(0x20508e957ce1cf248,14,41),(0x4647433ec9b011650,16,33),(0x408a8931d7f23c7c2e,16,45),(0x237e5dc85eadd7e398,16,47),(0x3d56a171a74b465c78,16,50),(0x6fbf8bc7fb0c987b8e,17,48),(0x2a09f21f43a9d7cb66,17,51),(0x126084850fd471dd0,18,29),(0x1c261d847703470b2,18,43),(0x12036707f47a65758c,18,46),(0x28e1f2ef3557e6dc0e,18,47),(0x106c2e99865360abe4,18,51),(0x166d36978b5c684050,19,51),(0x6eb7579888a65cf16c,20,35),(0x739cf96c769fed2f9c,20,39),(0x7d05931fb14d29a4,20,43),(0x12da11ef734a10b8f4,20,50),(0x13e7902a924803724,20,52),(0x23356ccdc5e359a380,21,24),(0xcf29943fbae9b690,21,43),(0xaaec76267c5644292,22,43),(0x3d56a171a74b465c78,23,46),(0x48457e806848e468d4,23,52),(0x2e61e2dfd3999b7d18,25,29),(0x397cf7a474582550,25,43),(0x79c95ec211079dfe0,25,48),(0x605279c91c683dbd8,25,52),(0x16a259d20263e5624,26,45),(0x21f55c475b3a663820,26,48),(0x3e42556c8aafd8c440,26,52),(0x31441432fd80a7f1cc,27,37),(0x11134e0d8eee56440,27,40),(0x19af15a8fa4e967600,29,30),(0xd023f158e64713a08,29,32),(0x33a2cfc5d460cda050,29,33),(0x38813fba27d2e1af0,29,40),(0x3bb31c01ad68711ec,29,41),(0x1c7464124f845a02a0,29,45),(0x13b08f82fb13d2643e,30,48),(0x764db001957ad9f73a,30,51),(0x36056c58f2daeb968c,31,51),(0x50899a4e5b74aa6b2,31,52),(0x20252ca1101ff17ec0,32,36),(0x31b6cdcec4a9e108,32,42),(0x2aef7f7b11fb84ccf0,32,48),(0x47c42bc594af5be546,33,52),(0x4596cdfbfe3984b218,36,44),(0x488cedd5c09275c6,38,48),(0x9d65879926b58b2d6,38,51),(0x7503be9d491185c30,38,52),(0x4fa6d79ef0dff13a0,39,42),(0x6e4132363e76c090,40,47),(0xfdf99d5161531dd8,40,50),(0x2d576c7539f9c05aa,41,45),(0x5369002c666d43f82,41,47),(0xef156b6c527595b4c,41,52),(0x5cb78d3a1c3b599d,42,43),(0xe9811d6b6bb769c,43,45),(0x9325fb13c0b88f9f8,43,47),(0xd610d1c07810c8b89,43,51),(0x7f5788d691b362f0fe,46,48),(0xaca3b595b87863b650,46,51)]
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
theorem conclusion : AffineWireTree.Solves t1789 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1789

namespace W113Vega13.C08.N1793
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1793
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1793.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1e4d82f393bc7600c0,0x1001200111000,[.raw 2 0x1f7f57f 23 0x137020534012b3224021f0a1e0c1b0219020f0a0e3c13]⟩,⟨2,0x1cc1a2c077dd5ec27e6,0x1101001010021,[.raw 2 0x177ddfd 6 0x13602012702]⟩,⟨2,0x3f446469406c8fe550,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x137020132020604]⟩,⟨2,0x108ca2d453688e7d0ba,0x110100021100,[.raw 2 0x35dff5f 26 0x13502012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x16893457aa1facda182,0x1001100211000,[.raw 2 0x1f5fd7f 31 0x13702492b252a01280dd623142005e41e141a0a160a1302f20e0a0d0ea117]⟩,⟨2,0x5e834ba21de51087e,0x1101001210001,[.raw 2 0x177ddfd 28 0x2ac37193602ac2f0d2b072a012602de230a1201b40e02de13012702]⟩,⟨2,0x11399a87c0b535d3aa,0x100101012001,[.raw 2 0x37dddfd 8 0x13302012d020904]⟩,⟨2,0x4c6c9ba9ce54788f7c,0x100101011002,[.raw 2 0x37ddd7f 27 0x133021935072b022a02de220a1a0a16501546143c0e0a0d039015]⟩,⟨2,0x5be9cc039780797502,0x2110011000111,[.raw 2 0x35f5fd5 23 0x533142f192d012b3224022002190210200e3713013702]⟩,⟨2,0x5ec8ca12c7fdb9cca,0x110011020111,[.raw 2 0x35f5fd5 27 0x5f35042b02210220281e021b021a2819020f280e020d6917013702]⟩,⟨2,0x2c9642544739b90792,0x110011002111,[.raw 2 0x35f5fd5 8 0x132020604013702]⟩,⟨2,0xe3914b6412454abc40,0x100101121000,[.raw 2 0x37dd77f 29 0x12f025f35042b0221021d021a24190418041526140210260e040d6919]⟩,⟨2,0x585fe74600ea99f89c,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013602]⟩,⟨2,0x34bdfd4c09fdb4800,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013602]⟩,⟨2,0x282655b09a5331acee,0x10110201110,[.raw 2 0x3dd7f57 28 0x1270202ac37193602ac2f0d2b072a012602de230a1201b40e02de13]⟩,⟨2,0xd8740577eeaedb63e,0x110011001112,[.raw 2 0x35f5f57 13 0x1320206041937012b012a1907]⟩,⟨2,0x1976a5a94db606ba2,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x337bb112612b048bbc,0x1011010020111,[.raw 2 0x1d77fd5 29 0x5f35042b0221021d021a24190418041526140210260e040d6919012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1793.length) := [(0x29d1a628926a094310,3,43),(0x7cb63dced3b68b80fc,6,41),(0x4f69582a5f0a4a84e6,9,38),(0x191a2c577fcc25b090,13,13),(0xcb62cc6a653ce0d5d8,13,14),(0x22212869a6f2e6a154,13,25),(0x19c73ab2b17a0ef7b4,13,26),(0x11521c5e79a6b42384,14,28),(0x18bfa1b398280db888,14,29),(0x309c08919ad9e2cb1c,14,30),(0x9bf714284f48b907c8,14,32),(0xc92b082f2526ad14c,14,38),(0x39cda5ea24943cfa0,14,41),(0x16b2c33699f692c68c,14,43),(0x13c55f60e421ecf7a90,15,50),(0xa1b60cf0dfb6dbd580,16,26),(0x7afe8ab3c6c4bb7e4,16,43),(0x11c95a88816c3dd0b2c,16,45),(0x10685b71323aa1a1b8,17,43),(0x6c3c4dd88265e5e68,18,43),(0x73b26c0815af511c9c,19,25),(0xc0f592f186b7fe3570,19,47),(0xd0df610ef7f77c6d42,19,54),(0xb8d6b37692d77cecae,20,45),(0xeeb431e63f4f406678,21,27),(0x5968ca24fd6450a7b8,21,29),(0x57473ebe52f1313eb0,21,50),(0x97259c13b1bb8ca7c4,21,53),(0x15edc1a1d6e2590ab9e,22,45),(0xb4b5b8e6a5b9b202,23,43),(0x41a30b085a9d537484,23,50),(0x2cb7205a3d58ce0538,24,32),(0x460c594d9ec02e67c,24,38),(0x2645356d4bbfe4b6,24,40),(0xfd1ceec07408f74dc,24,43),(0x6644dff240ed7339d4,25,26),(0xdf79d3d49df13286c4,25,27),(0x13471dcb0bb3ed6591a,25,44),(0xc461033e2d4be1f98,25,46),(0x29b560d167c7c61ebc,25,49),(0xeb6507dc7cb453e560,25,54),(0x1124629ce4fe5b0cca,26,43),(0x11226d7e4914f8c6f5a,26,45),(0x735abafd35a9489bd4,27,32),(0x4a0c2eb7ea236eae8,27,42),(0x244061d477eb8c32598,28,36),(0x22bc27176a3683640,29,29),(0x2ab83c2328b0d37af0,29,32),(0x2dc112fa9307979f50,29,33),(0x413ef7580c3b99208,29,42),(0x43def9e6ece89b8434,30,31),(0x49a96314e8b12a55210,30,51),(0x2c3f26082391935c6,31,43),(0xf47500757d8598b6fa,31,50),(0xeab0c73308d04c9fa4,33,46),(0x2e0fde4d7f3a8ce117c,33,50),(0x3b973d77809d359c6dc,33,53),(0x48b251ea552574f070,35,38),(0x3acd43beb7a7b5e2b2,35,42),(0x1d611ed3ee94f8bad,38,50),(0x4da9f995e0ce2e2d32,38,53),(0x13027a2db3a7b3e28d,38,55),(0x38e83a145bfbe79606,39,40),(0x8b848596dc074d7aeb,39,42),(0x696e279b6df4c4910,40,43),(0x1a62d0f08503db09ae,40,45),(0xc334a7e46f4d45c31,41,49),(0x1ce5c450787ba99b82,41,50),(0x2d28ca403344c4efa0,41,51),(0x13bef399e1ee6dfa3a,42,50),(0x48d28f21b43d9e0eb3,42,53),(0x1673dd5159e1fe3cd0,43,51),(0x66422b7a47347e1386,43,54),(0x251388750bad634aef,43,55)]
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
theorem conclusion : AffineWireTree.Solves t1793 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1793

namespace W113Vega13.C08.N1794
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1794
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1794.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3bbd94ad723c4caea34,0x1101001010021,[.raw 2 0x177ddfd 6 0x13602012702]⟩,⟨2,0x26e0ead4be826262844,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020137020904]⟩,⟨2,0x20476beef7f6ce98074,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013702]⟩,⟨2,0x1a8875f3b1c23137d14,0x100101012001,[.raw 2 0x37dddfd 8 0x13302012d020904]⟩,⟨2,0x1f66ca051819bfb2688,0x100101011002,[.raw 2 0x37ddd7f 27 0x133021935072b022a02de220a1a0a16501546143c0e0a0d039015]⟩,⟨2,0x354e7e41a888cb9494,0x110011000211,[.raw 2 0x35f5ff5 8 0x137020130020904]⟩,⟨2,0xf8183f27ca7e622418,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xe3c2774e28c3c8c0b4,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013602]⟩,⟨2,0xfe05d0c316b59c0e50,0x110100021100,[.raw 2 0x35dff5f 26 0x13502012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x103e525f9b35ed33fcc,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013602]⟩,⟨2,0x674019680096c3aa68,0x100101121000,[.raw 2 0x37dd77f 29 0x12f025f35042b0221021d021a24190418041526140210260e040d6919]⟩,⟨2,0xc7bef5bae3e5722f8,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x12563bcc524fdba0f3a,0x1011010020111,[.raw 2 0x1d77fd5 29 0x5f35042b0221021d021a24190418041526140210260e040d6919012f02]⟩,⟨2,0x147be9d7874927b2d6,0x1011010200111,[.raw 2 0x1d77fd5 27 0x1935072b022a02de220a1a0a16501546143c0e0a0d039015012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1794.length) := [(0x7817dbabe8cfd9d9f4,3,41),(0x8b4a93e35f9daf5dbc,6,42),(0x110a5e3c93228aa0a00,9,41),(0x470a0c20381a390f10,13,24),(0x329192ef690790e4600,13,45),(0x30e099c0a1868af24b8,13,48),(0x1b3538fb69e2a76c818,13,54),(0x7ffab26435646cc3b8,14,43),(0x3b35a8c9e944bd0d4c,14,47),(0x4dc6cbead2ea3850e18,16,35),(0x492959227e2fdd7ffd4,16,45),(0x1dc03af7564990b97b8,16,50),(0x1333939f16875627944,16,53),(0x1f6d323dc3fcbc58920,17,24),(0x3a67f3a885ffddc02,17,43),(0x94324e529ead5e7ca8,18,24),(0x2dc55260a49fabd5670,18,25),(0x3f6fe9c7f387ac15f8,18,43),(0x4d1559f5b1d1da2c38e,18,47),(0x16216a20124ea9ad130,18,50),(0x3c0185a07c628e2bcc0,18,53),(0x35e729aca514ddee14e,19,47),(0xf57e3baf1ae66de2b8,20,20),(0x623324c9c7c41198f0,20,24),(0xd72fb270e5d8057e70,20,29),(0x152df028b257746598,20,38),(0x10bdda628b5b0ae28f0,21,27),(0x4500e356509cec1564,21,37),(0x15f8a87aebd252b08,21,42),(0x8a56c7a7701220a008,22,24),(0xf29808beec4aa514a8,23,29),(0x3751a1c6e9b35a44e4c,23,44),(0x1c5065b6ace07b4d684,23,50),(0x14a368dfbff06b93a78,23,53),(0x1b9538fcc90c7afd1e8,24,25),(0xbe67dfc88ea39e3cb0,24,32),(0x1799702f2ded21ac1c,24,40),(0x2a47e4eed1f5c83bd0,24,43),(0x756de783b81b603bc7c,24,45),(0x1ee37fbcd52c2f6de74,24,48),(0x8fd8c85ac50d286f0,25,40),(0x36cb9a3d9c6378f24c,25,41),(0x130a5c6d7751ae15dc,25,43),(0x106e3bd1803e3e1c740,25,54),(0x2544e8a5c60ea80e018,26,45),(0x32b27212240f2a3d42,26,47),(0x3edf837023367e40648,27,51),(0x146417d22e6583eb4,29,42),(0x492959227e2fdd7ffd4,29,48),(0xcf92d9c9f49149d2098,30,51),(0x3cbf32eb4c537f349b6,31,47),(0x239871f9424c9201084,31,50),(0x62b827f9eb9f33640a0,33,53),(0xc0af3941e3c71b8820,35,42),(0x19002583ad2b03ca06,35,43),(0xed81a8c98bb722f6,38,40),(0x321bbae97c5763e6a4,38,53),(0xc3d87bef4ce12f987f,39,42),(0x8cd39d950c54450bd,40,43),(0x16aa905cdb52f11266,40,45),(0xad96f4378f9a892c0,40,50),(0x39765e76e3d2cca868,40,51),(0x4770a9bd41f4d993d8,40,53),(0x520e07d1e864127c2c,40,55),(0x2aad7f19e92ca5a2cc,41,49),(0x68a19550140ea927cc,41,53),(0x72fce195953f36f9ff,42,47),(0x169c312d1fb47a4bfcd,42,55),(0x36d1d1cb89bc08f1f,43,43),(0xcfa33627d201732018,43,45),(0x3d37cc9aeb0621a7aa,43,47),(0x457b90938d2c6cb18e,43,48),(0xccca8dc5a5ba4e168c,43,51),(0xc94d4b4ec5e48f0a8d,43,54),(0x9234d2ea885d82dcacc,45,50),(0x9764f0d292be7f3392e,46,48),(0x3b1779b9d522c6c2b3e,46,51),(0x9046599617de3004a78,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1794 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1794

namespace W113Vega13.C08.N1795
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1795
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1795.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x3dccb,0x100101211000,[.raw 2 0x37ddd7f 27 0x12f021935072b022a02de220a1a0a16501546143c0e0a0d039015]⟩,⟨2,0x4cdcf,0x1000100121100,[.raw 2 0x1fdf75f 21 0x13002053605350532052c021d0419020e020d0a11]⟩,⟨2,30475,0x101101012001,[.raw 2 0x375ddfd 6 0x13102012d02]⟩,⟨2,0x2e497,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2194e,0x111011020011,[.raw 2 0x3575ff5 21 0x53605350532052c021d0419020e020d0a11013002]⟩,⟨2,7126,0x110100021100,[.raw 2 0x35dff5f 26 0x13502012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,67296,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1795.length) := [(9389,0,0),(19034,0,1),(19771,0,2),(18932,0,3),(19674,0,4),(19227,0,5),(20109,0,6),(18210,0,7),(19299,0,8),(19384,0,9),(19119,0,10),(19573,0,11),(20545,0,12),(10795,1,1),(18517,1,2),(20518,1,3),(19410,1,4),(18841,1,5),(18473,1,6),(20980,1,7),(20207,1,8),(18848,1,9),(19009,1,10),(19097,1,11),(18101,1,12),(9929,2,2),(19043,2,3),(18828,2,4),(19683,2,5),(19623,2,6),(18594,2,7),(20108,2,8),(20327,2,9),(19197,2,10),(18629,2,11),(19231,2,12),(9942,3,3),(19789,3,4),(18930,3,5),(18816,3,6),(19753,3,7),(18913,3,8),(18432,3,9),(19348,3,10),(19590,3,11),(19411,3,12),(9673,4,4),(19377,4,5),(18958,4,6),(19706,4,7),(19406,4,8),(19768,4,9),(19386,4,10),(19104,4,11),(18894,4,12),(9723,5,5),(19647,5,6),(18776,5,7),(19156,5,8),(19223,5,9),(19359,5,10),(19403,5,11),(19886,5,12),(9638,6,6),(19420,6,7),(19351,6,8),(19248,6,9),(19436,6,10),(19012,6,11),(18777,6,12),(0x27d7b,6,24),(0x2a8504,6,34),(0x6f34d,6,37),(22929,6,41),(10345,7,7),(19143,7,8),(18476,7,9),(19208,7,10),(20342,7,11),(19139,7,12),(9657,8,8),(18097,8,9),(19013,8,10),(19347,8,11),(19556,8,12),(8505,9,9),(19769,9,10),(19655,9,11),(20387,9,12),(0x482a3,9,25),(0x2ec408,9,48),(9703,10,10),(19638,10,11),(19553,10,12),(9613,11,11),(18397,11,12),(0xc2ae8,11,54),(9326,12,12),(0x1740b4,12,25),(0x365ed,12,27),(0x1f61de,12,35),(12852,12,50),(0x3084e6,12,53),(33210,13,25),(0x354ae,13,29),(63843,13,35),(0x88677,13,51),(61616,14,20),(0x72d38,14,29),(0x48de6,14,47),(0x2b2d1,14,48),(0x160ef0,14,51),(0x5b102,17,51),(0x40c8a,20,25),(65084,20,27),(9536,20,46),(0x4fd26,20,50),(0xfe18a,20,53),(0x24e68,21,24),(89349,24,25),(0x6ef16,24,35),(0x289db,24,47),(71535,24,52),(0x3dae0,24,54),(46972,25,25),(0x623b0,25,29),(0xfd07a,25,34),(0x389dc,25,37),(9333,25,40),(0x4b83d,25,49),(0x44283,27,51),(0x3a3fa,29,29),(0x28983,29,35),(36392,29,37),(0x49470,29,44),(0x5b013,29,45),(0xd5de9,29,47),(0x209ad,29,50),(0x214e5,29,51),(0x107d14,29,54),(0x1cb3c,32,51),(0x1fbf06,34,53),(73025,34,54),(14401,35,41),(0x1e2abd,36,47),(0x4c0aa,37,47),(3668,38,51),(26933,40,50),(68601,41,50),(36455,42,47),(27199,42,53),(3872,43,45),(93572,43,51),(0xa5f07,44,48),(0x1a9db8,44,51),(0x74b9c,45,46),(0x4dc40,45,50),(20887,45,53),(0x6058b,46,48),(0x1db6d1,46,51),(0xa30e4,47,47),(0x114627,47,51),(0x39d05,47,53),(66770,47,54),(65342,48,52),(0x72739,48,53),(0xfec00,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x29069,![1,0,4,-2,-1,1,1,-3,1,0,-3,0,1]),(179,![27,-37,2,12,9,7,-25,-33,-40,19,12,2,15]),(15163,![2,-4,0,-1,-3,1,0,3,2,2,0,-2,-2]),(572,![31,32,3,28,2,-1,-40,-2,14,-2,-10,-35,-20]),(511,![17,-38,33,-28,-12,14,17,-40,15,9,-5,-22,14]),(819,![40,-6,-10,22,-11,10,-33,9,12,30,0,-32,-36]),(641,![7,-7,-3,17,10,0,-8,-24,-35,40,-5,27,17]),(1030,![23,0,16,0,7,-1,-28,-10,-29,-40,7,-2,1])]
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
theorem conclusion : AffineWireTree.Solves t1795 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1795

namespace W113Vega13.C08.N1799
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1799
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1799.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3f0b1,0x100100211100,[.raw 2 0x37dfd5f 8 0x12e020135020a04]⟩,⟨2,0x2fac9,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f02192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,7563,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1ea73,0x101101012001,[.raw 2 0x375ddfd 6 0x13102012d02]⟩,⟨2,34805,0x100101012001,[.raw 2 0x37dddfd 8 0x13302012d020904]⟩,⟨2,61870,0x1000010121100,[.raw 2 0x1ff775f 23 0x1360201290a21201d051c051b051a05140511050d6913]⟩,⟨2,40384,0x1001010121100,[.raw 2 0x1f7775f 30 0x13602090401963401962f01962d062b012902ac240a21781d3c0d03db13]⟩,⟨2,0x2be68,0x100101011002,[.raw 2 0x37ddd7f 29 0x13302192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,96508,0x1000010111200,[.raw 2 0x1ff757f 8 0x136020134020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1799.length) := [(10891,0,0),(20593,0,1),(21067,0,2),(21117,0,3),(21817,0,4),(21852,0,5),(21248,0,6),(20238,0,7),(20962,0,8),(21163,0,9),(21887,0,10),(20728,0,11),(21372,0,12),(10776,1,1),(21222,1,2),(21722,1,3),(20512,1,4),(21035,1,5),(21477,1,6),(22779,1,7),(22113,1,8),(21646,1,9),(20576,1,10),(21829,1,11),(21459,1,12),(10883,2,2),(21365,2,3),(20655,2,4),(21342,2,5),(21199,2,6),(21463,2,7),(21400,2,8),(21826,2,9),(20868,2,10),(21759,2,11),(21225,2,12),(10689,3,3),(21260,3,4),(20991,3,5),(21255,3,6),(21623,3,7),(21354,3,8),(21217,3,9),(21042,3,10),(21615,3,11),(21159,3,12),(0xd81da,3,54),(0x118ee0,3,55),(10618,4,4),(21553,4,5),(21505,4,6),(21463,4,7),(21540,4,8),(21515,4,9),(21556,4,10),(20855,4,11),(21679,4,12),(10773,5,5),(21262,5,6),(20378,5,7),(20887,5,8),(21180,5,9),(21699,5,10),(20696,5,11),(21304,5,12),(10682,6,6),(21282,6,7),(21220,6,8),(21031,6,9),(21601,6,10),(20992,6,11),(21382,6,12),(11225,7,7),(21516,7,8),(20819,7,9),(20753,7,10),(22374,7,11),(20896,7,12),(93939,7,14),(0x1baddb,7,45),(0xef9ed,7,56),(10583,8,8),(20934,8,9),(21219,8,10),(21670,8,11),(21040,8,12),(10562,9,9),(21248,9,10),(21559,9,11),(20953,9,12),(10989,10,10),(20347,10,11),(21681,10,12),(11180,11,11),(20952,11,12),(0x10a229,11,51),(10652,12,12),(47654,13,29),(0x5a07a,13,48),(0x38e7b,13,51),(68333,13,55),(77241,14,14),(63337,14,24),(0x1bf43,14,27),(1793,14,38),(0x99b42,14,47),(14137,14,50),(25695,14,51),(86961,14,54),(0x3e4ef,17,51),(93646,20,55),(0x19770,22,54),(0x4ab5a,24,35),(0x356d1,24,44),(0x7a87f,24,45),(95131,24,47),(76944,24,55),(34186,24,56),(3021,25,40),(0x25b11,25,53),(22696,27,38),(0x40173,27,47),(0xa0004,27,51),(0x25e42,27,56),(0x25e77,29,29),(0xaca3a,29,35),(49145,29,40),(0xccd5a,29,45),(27399,29,47),(0x78b7f,29,49),(88013,29,51),(0x5dcfe,29,53),(0x3d951,29,55),(0x417b3,29,56),(43216,31,55),(0x5cb34,33,55),(0xf021f,35,54),(0xc1e5f,36,45),(0x209858,36,47),(1794,37,38),(0x215e8,37,47),(0x2b4da,37,51),(65474,37,53),(56909,37,54),(4447,38,51),(27952,38,53),(58875,38,55),(225,40,43),(93815,40,54),(4322,43,45),(4924,43,49),(52547,43,53),(0x23ff1,44,51),(14189,45,50),(0x6f80f,46,51),(0xf9fb1,47,47),(29268,47,53),(0xbb1cc,47,55),(0x1f634,47,56),(0x58239,48,53),(0xf31f7,49,51),(0x955b8,49,54),(0x9891c,50,50),(0x25f77,50,54),(0x19d53d,50,55),(52160,53,53),(0xcca89,54,55),(0xae814,55,55),(0xd3c19,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(451,![25,-27,-7,-12,10,21,4,-40,-13,-1,26,-34,9]),(41502,![1,0,-3,4,2,0,-4,1,-2,4,2,0,-3]),(414,![12,-17,40,-4,-16,6,-26,-29,-13,25,-27,23,-20]),(648,![18,-40,-13,4,-30,7,6,30,28,29,-15,-11,17])]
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
theorem conclusion : AffineWireTree.Solves t1799 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1799

namespace W113Vega13.C08.N1800
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1800.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x42684cb97f77e09a0,0x100100211100,[.raw 2 0x37dfd5f 8 0x12e020135020a04]⟩,⟨2,0xae6853ee05fe24240,0x1000100211100,[.raw 2 0x1fdfd5f 19 0x130020538052c021e021d02190216020e0a0f]⟩,⟨2,0x20e003e9383bc7a5e,0x100101012001,[.raw 2 0x37dddfd 8 0x13302012d020904]⟩,⟨2,0x6434b677b91ea2b40,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f02192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,0x1ff6a2d1e25dde60,0x101101012001,[.raw 2 0x375ddfd 6 0x13102012d02]⟩,⟨2,0x3d614b1f7ffcf8cc0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x319034e149784b200,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x6d4c33acc2a12c242,0x100101011002,[.raw 2 0x37ddd7f 29 0x13302192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,0x86f99e5379732c560,0x1000010121100,[.raw 2 0x1ff775f 23 0x1360201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x2943954b36015bac0,0x1001010121100,[.raw 2 0x1f7775f 30 0x13602090401963401962f01962d062b012902ac240a21781d3c0d03db13]⟩,⟨2,0x216e6423962b861e0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x241ef81301d697600,0x100101121000,[.raw 2 0x37dd77f 27 0x12f025f2d042b0221281d021a281802150214020f280e020d6917]⟩,⟨2,0x8659d5cf4a05e400,0x1011010020111,[.raw 2 0x1d77fd5 27 0x5f2d042b0221281d021a281802150214020f280e020d6917012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1800.length) := [(0x78538d45eef4cb840,1,13),(0x4bff7364c1acfc6c0,3,43),(0x7633f2b9c8a9afa00,9,43),(0xdab3309922aa9b80,13,13),(0x180cb74402a833e80,13,17),(0x190fa2001081138f60,13,45),(0x90d7653274c20a00,13,47),(0xdea9483608283f5c0,13,49),(0x1b22408500de287d0a,13,51),(0x10e4f3815adb44e120,13,55),(0x580542ea978827ec0,14,14),(0x10267f1865a613a40,14,17),(0x267bdc20236302b00,14,24),(0x18a26512941ef0200,14,30),(0xb795b3e0cea5932a0,14,47),(0x1266f57a69190db220,14,50),(0x247155b49e17a2d00,16,44),(0x1637d726ac736cb860,16,54),(0xa51d0ddb1e81feb00,17,53),(0x3678cbb3ee4333620,19,51),(0x156384cdd7409c080,20,25),(0xa27b0a15084a92560,20,39),(0x13caa4f116edad1ce0,20,44),(0x17f2f7cd26ae3b6560,20,45),(0x20cf78ebb589fecd40,20,50),(0x4e9b21d508b9fc9c0,21,56),(0x395d72773bb8cfc0,22,43),(0x3b4ef4bc6747c06e0,22,56),(0x14e6a569ba3c48c0,24,25),(0x1fef84a4b22c8d9c0,24,30),(0x63da8a9c9136c940,24,38),(0xbc928996066791dc0,24,45),(0xa1179d939c26759c0,24,50),(0xb4b0c5afaf0c4d940,24,53),(0x2a7ccecb5f46e7ae0,24,54),(0x54ec7b802b0e09300,25,25),(0x44234c1f47c37340,25,29),(0x519c90fea665d820,25,55),(0xe3560f3655c0e020,27,38),(0xddad704dafa7c5080,27,47),(0xeb52d1fc98edf77e0,27,51),(0x1270aeada050305be0,27,53),(0x13c29196e7170a1fc0,29,29),(0x5a1f2b93c8a094a0,29,38),(0x1c0b6b13cde685940,29,40),(0x23ae528f4142ebde80,29,45),(0x303a5e8e6509dcee0,29,47),(0x151500ca9ca2c1a820,29,53),(0x614740afc78031e80,29,55),(0x171aa6c20d5be9c200,31,47),(0xbe2ad60c789ebe194,31,51),(0xf817a6f7200ca3ea0,33,55),(0x63d3ad9392a0546e0,35,48),(0x83b06c65dba8b10,38,38),(0xee5d349930ce8020,38,44),(0x1ba1d7a976faeab0,38,49),(0x32eef087b8763bce,38,51),(0x22175975fd36fb950,38,53),(0x7fcefb0d04d952f0,40,49),(0x1bdbea1890081184,40,51),(0x3a4cc52fc38129570,40,54),(0x212f3cc45d2dadc10,41,45),(0x13c71e765061b9b10,41,51),(0x48079ef4b9a43f20,42,53),(0x285e76343b37ce1a0,43,45),(0x24e9e5cc6cbcf0fc0,43,53),(0x14ffa1565a18d6780,43,56),(0x5ed44e5a7a8c2c7800,44,55),(0x24751e9d277882ae70,45,55),(0x1c64d335585cb85e0,45,56),(0x633a927913882ff8fb,46,51),(0x351be6d001c21d080,48,56),(0x12a7ddd28b9ba56400,49,55),(0x118d8f69d06eade360,50,50),(0xe3bd0fcd0528c12e0,50,55),(0x1cf86f14fde9744e35,51,51),(0x3ec84320e9f6876ae,51,56),(0x9a396991dd35c5ee0,54,55),(0x3888e01d8e5869f00,54,56)]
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
theorem conclusion : AffineWireTree.Solves t1800 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1800

namespace W113Vega13.C08.N1801
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1801.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x28d587e762122224f0,0x100100111200,[.raw 2 0x37df57f 8 0x12e020137020c04]⟩,⟨2,0x221481f9b4e7811912,0x1000100111200,[.raw 2 0x1fdf57f 21 0x130020a370532052e052c0a23041b040e020d1911]⟩,⟨2,0x125349283347f561a2,0x111011020011,[.raw 2 0x3575ff5 21 0x5370a360a32052c0525061d0219020d0f11013002]⟩,⟨2,0xd235f3e517f4d233c,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x7856aa98a270bd932,0x100102111000,[.raw 2 0x37df57f 8 0x12f020137020c04]⟩,⟨2,0x85104a3b4d5d01df4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1510e7715c44072bb8,0x100101012001,[.raw 2 0x37dddfd 8 0x13302012d020904]⟩,⟨2,0x9611524e694ddd064,0x100101011002,[.raw 2 0x37ddd7f 29 0x13302192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,0x57eeda657568afee2,0x1100101011002,[.raw 2 0x17ddd7f 10 0x133020c040137022204]⟩,⟨2,0xbafaa52fd9f01be40,0x1010010102110,[.raw 2 0x1df77d7 6 0x12d02013102]⟩,⟨2,0x2a71d5028d726c2be,0x1001010121100,[.raw 2 0x1f7775f 30 0x13602090401963401962f01962d062b012902ac240a21781d3c0d03db13]⟩,⟨2,0xff53fa2406e92690a,0x110101020011,[.raw 2 0x35ddff5 30 0x1963401962f01962d062b012902ac240a21781d3c0d03db130136020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1801.length) := [(0x1088bb9c6b1b35164c,1,13),(0x49c196202976343f8,3,43),(0x4e3eb2eb29a495288,12,19),(0x3f8ca298b1c483c34,13,13),(0x24c9bd425b607ec404,13,16),(0x198b2c7f39c09f598,13,20),(0x620854fb6ff115998,13,26),(0x1977f31bc9555302c8,13,29),(0xc5723b4e0d11071e,13,43),(0x19273a2ba60791cd52,13,48),(0xec0728544204866b2,13,50),(0x1d0a55dd5b50973532,13,51),(0xb8488b93f5743faf4,14,14),(0x96306867897c477d8,14,17),(0x1f0fb95a41549ce334,14,18),(0xbf4ac1de711a0e836,14,46),(0x5553b638b5903c996,14,48),(0x1542ea14b968972200,16,29),(0x113711360f7a83b68e,16,45),(0x1dbaeb04198c72cd34,16,50),(0x17c114de2586ea6574,16,54),(0x6d325661a8beda58e,17,48),(0x46d0fc88e203b3ce78,17,51),(0xfa333f0596fb9f04c,17,53),(0xd079b84adac312db8,18,53),(0x1de56ffeedd34deada,19,48),(0x22dd0f2660cd8693dc,19,51),(0x10dad8bcbc135a61bc,20,29),(0x2e14e200a7d9f1b84,20,38),(0xb8551b207090496a2,20,39),(0x107b1d69f5f3caadc2,20,45),(0x2afa0fdc367d924d74,20,47),(0x3d8b651f735ff422d2,20,50),(0x5be97afeff56612f8c,20,54),(0x24eb5ab9b2ce20385c,23,34),(0x281eb2afd74e68463c,23,47),(0xbf1670c680e4b3e58,24,24),(0x663b6af56f76b83fc,24,25),(0x10d1e287127f52b92,24,40),(0x3f340f5aada0936f72,24,44),(0x35d39f5e5404183aa8,25,34),(0x23471b297112f4360c,27,51),(0x1ebb35125a519ce09c,28,51),(0x12e39c291385bb953c,29,29),(0x5230cdd0b847dd7bb2,29,39),(0x1a08373803368b6f8,29,40),(0x2309e347164a493c18,29,45),(0x3970fb001c61b71ba,30,51),(0x19fade8e152ac3a5e4,31,50),(0x72dc03c3fde7de9a76,33,47),(0xb681e145f8809d93a,34,38),(0xf7a40749684e2e68c,35,43),(0x7e8ffe4e82179c3bd8,35,48),(0x1dcde10de62eb57fe,36,38),(0x1e10b0d9a0a73e34dc,37,55),(0x231e5af60d260319a,38,46),(0xf490519fd4c4bd753,38,51),(0x1b181d888f41fa06be,39,39),(0xb8a5aaa37951c58,40,43),(0x49a2e5c1f235279d2,40,47),(0x8d5c8fbcdfdd1506,40,50),(0x3096ae77b5a7bbd7e,40,54),(0x48e780100466775df,40,55),(0x7d3b366920520ee73,41,47),(0x3345219c871d3a6bc,41,54),(0x451684c18a56ffe,42,42),(0x3960974a34c6f7bea,42,47),(0x2d0d6ce0bd8be6b6,42,48),(0xfa534bd741b6b64c7,42,55),(0x1e02c65af35c2189,43,43),(0x33258979f4c085dac,43,49),(0x13554aa8369f4b501,43,50),(0xb878ad0f58c33791f,43,51),(0x1a716ebbe791714b5,43,53),(0x361ffc63e12a97de9,43,54),(0x1212858b997df23084c,46,48),(0xe53b7ab289cc948f0,46,51),(0x271b6d13c8a7a78ec3,50,50),(0x5b36e87dc93cd92ea4,50,51)]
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
theorem conclusion : AffineWireTree.Solves t1801 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1801

namespace W113Vega13.C08.N1803
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1803
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1803.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x158fee1a44b9da304da6,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020137020a04]⟩,⟨2,0xbb334b34dcc90d7d100,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020136020704]⟩,⟨2,0x4cffa1b1c5bcf6502da,0x111011020011,[.raw 2 0x3575ff5 8 0x137020a04013002]⟩,⟨2,0x553572e39f9e5a24490,0x100100211100,[.raw 2 0x37dfd5f 8 0x12e020135020a04]⟩,⟨2,0xffc40a92d30562bb4e4,0x121101010001,[.raw 2 0x375ddfd 11 0x1936012b01261907012d02]⟩,⟨2,0xbcd95e0aaafc4ab868c,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f02192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,0x15de0f9cd385fffb63c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3ff8c195b1e50d9b5da,0x100101011002,[.raw 2 0x37ddd7f 29 0x13302192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,0x14e9e5705f2a060ed6,0x1000210111100,[.raw 2 0x1ff755f 25 0x530192f192d012b3224021f02191618020f0a0e3c15013602]⟩,⟨2,0x9c3622b74ae0dc4998,0x100101012001,[.raw 2 0x37dddfd 8 0x13302012d020904]⟩,⟨2,0x3047f9a29a48b39e110,0x1011010020111,[.raw 2 0x1d77fd5 27 0x5f2d042b0221281d021a281802150214020f280e020d6917012f02]⟩,⟨2,0x52a539cb7dc5cb99640,0x1010010101120,[.raw 2 0x1df775f 10 0x12d0201370136013006]⟩,⟨2,0x1965a606cba5c2929e6,0x110010001112,[.raw 2 0x35f7f57 15 0x13202193619351930012b0126190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1803.length) := [(0x5992f4f7ddf8563a1be,3,43),(0x2a690c3cb8060048e9c4,9,22),(0x42897f7e64d8b0d52ca,9,40),(0x74df7b2a79cd0f0cea4,13,29),(0x2066bac2c760747c1a,13,43),(0x226b34f21bda6161b9d8,13,45),(0x1940666cf18f86f7e43a,13,47),(0x159a0e2d1803bf3c7aec,13,51),(0xafd67cc572fdeccb3a6,13,55),(0xaeca305975156161c80,14,14),(0x30a847acb32ebdf0aa3e,14,45),(0x1bee36e3cf14431b8276,14,46),(0xa6f13f244164663f0e0,14,47),(0x4178c96ce8c157157e8e,14,48),(0x662248e07f1782ca948,14,53),(0x4863ad4b97d2f007594,15,47),(0xb2508efee0b7e7a1a48,15,51),(0x6287855a67590d0bdb4,16,32),(0x352b5e8824ed4dc74196,16,45),(0x12c9e37529830edf0dd2,16,47),(0x27b370d20187b5cacea,16,50),(0x1cdd508ec2e04482b048,16,51),(0xcada10faa6a4e1f83f8,16,55),(0x182ae5a396ea20b5ab22,17,48),(0x1c6a55757176045dfb46,17,51),(0x9dba59eba59a2d80be6,17,53),(0xdc0ab4fc136402aef1c,18,35),(0x311e435679fb3523f4ae,18,45),(0xf20d1ade99e46c83af2,19,51),(0x40b3c7e0b017e308c08,19,55),(0xa6cbdc7c271d27e4c,20,43),(0x89d36c3ec89c64fe840,20,55),(0xe71ad03c647c1102e30,21,53),(0x9266ad415180d27579c,24,25),(0x7acc33e55f5c9153be4,24,29),(0x147bb900540bc8adc98,24,38),(0x6e9f28870ce37a102f2,24,39),(0xeded45a7546987b262,24,54),(0x5f9b6133ba354d503d0,25,29),(0x8d6db6a6a0141a2c20,25,49),(0x2898da951e892b03986,27,39),(0x1428c0594177f937fba,27,47),(0x86cb328d4e413a3dd48,29,29),(0x9adfcf0d0cde043926,29,40),(0x48ee60ca6d595be2e8,29,41),(0x42fb0f7f202413741ca,29,47),(0x6630632bcacd97e397c,30,54),(0x2c9b6a1466df3f7e9d4,31,47),(0x657639fca6b1ec33eda,31,54),(0x10bfbc466c617c911a8c,32,36),(0x1712986966cbfa59aa26,32,37),(0x1db2e12e1143894224b8,32,51),(0x112938ca3c035cfa847a,32,53),(0x1de2e28a441bb7866350,32,54),(0xbb39824558cc27a998,34,43),(0x9b263897a9d2ed23e85c,35,48),(0xefb54d157d82dfed93,37,39),(0x15395430c6a3350b14,38,40),(0x145e8b6ee45994928b2,38,47),(0x1e857ab067593dec8fc,38,51),(0x3d07ab5b9eb292b5642,38,54),(0x5ac340449a14cf2028c8,39,39),(0x48aa2713ddab561755,40,43),(0x5d4c4633388bfabeded,40,45),(0x31175a21593bfbc7386,40,55),(0x4fcbe500b6aa35c7712,41,55),(0x698b530958c1705ae2,42,45),(0xa16d78009e91a3d02,43,43),(0x441636412d8565d2700,43,45),(0x162a75afd4e2e5a83e7,43,53),(0x33e8bad3f6f60254a16,43,54),(0x82e5b33944c6cd8d8e3d,46,48),(0x3a598cd57975d5c8c9df,46,51),(0x22bbf832d595bf769c86,48,48),(0x30a7a74ca639d3d545ce,49,49),(0x38d25d1f3fa7288bad99,49,55),(0x1841879794c31f5c3547,50,50),(0x27af311c3fbca91b2ab9,51,55),(0x34fef0acddaf1f3cb21b,54,55)]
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
theorem conclusion : AffineWireTree.Solves t1803 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1803

namespace W113Vega13.C08.N1804
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1804
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1804.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x6771f,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020136020704]⟩,⟨2,0x37fee,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f02192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,0x2606b,0x111211000011,[.raw 2 0x3575ff5 8 0x136020704013002]⟩,⟨2,0x19064,0x121101010001,[.raw 2 0x375ddfd 11 0x1936012b01261907012d02]⟩,⟨2,50251,0x111101010002,[.raw 2 0x355ddff 15 0x1936012b0126190701350132013006]⟩,⟨2,38425,0x110100201110,[.raw 2 0x35dff57 15 0x136012e012d061935012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1804.length) := [(1590,0,0),(3197,0,1),(2029,0,2),(2939,0,3),(2810,0,4),(3195,0,5),(2344,0,6),(2658,0,7),(1693,0,8),(2765,0,9),(1819,0,10),(2138,0,11),(2211,0,12),(1388,1,1),(2391,1,2),(3065,1,3),(2608,1,4),(2379,1,5),(2908,1,6),(1395,1,7),(1723,1,8),(2759,1,9),(1869,1,10),(2932,1,11),(3584,1,12),(0xc8b6c,1,13),(12080,1,40),(42218,1,55),(1297,2,2),(2180,2,3),(2538,2,4),(2538,2,5),(2400,2,6),(3310,2,7),(3296,2,8),(2397,2,9),(3118,2,10),(2323,2,11),(1833,2,12),(0x1a52d,2,55),(1585,3,3),(2512,3,4),(2804,3,5),(2792,3,6),(2268,3,7),(1864,3,8),(2781,3,9),(1982,3,10),(2621,3,11),(2961,3,12),(1378,4,4),(2614,4,5),(2270,4,6),(2195,4,7),(2280,4,8),(2677,4,9),(2364,4,10),(2431,4,11),(2586,4,12),(1490,5,5),(2414,5,6),(2440,5,7),(1580,5,8),(2069,5,9),(2004,5,10),(2513,5,11),(2737,5,12),(1476,6,6),(2665,6,7),(2628,6,8),(2817,6,9),(2446,6,10),(2689,6,11),(2710,6,12),(0xaf6d9,6,37),(56480,6,40),(0x4b9f8,6,53),(0x3d6aee,6,54),(1307,7,7),(2146,7,8),(1404,7,9),(2526,7,10),(2923,7,11),(2999,7,12),(0x7f487,7,50),(1915,8,8),(2443,8,9),(3516,8,10),(2933,8,11),(2969,8,12),(1631,9,9),(2281,9,10),(2976,9,11),(3407,9,12),(93869,9,16),(0x607b2,9,25),(0x3194dd,9,53),(1699,10,10),(2739,10,11),(2551,10,12),(1285,11,11),(2230,11,12),(0x3069af,11,45),(1035,12,12),(0x388c1e,12,45),(0x19fa6,13,24),(20510,13,29),(64311,13,39),(36596,13,43),(57069,13,46),(0x10a74a,13,47),(13132,13,50),(0x86ce3,13,51),(0x7bce5,14,45),(0xec86a,14,47),(0x7203c,14,51),(71387,16,32),(0x342fa,16,35),(0x32b7b,16,45),(0x118412,24,35),(5122,24,38),(15333,24,40),(78774,24,45),(3765,24,49),(0xed9a7,24,51),(0x3de9e,24,54),(0x4c1a1,24,55),(0x6c793,25,50),(0x5ceb4,29,34),(0x623b5,29,37),(4040,29,40),(0x95e99,29,47),(0x4582c,29,50),(0x48e54,29,51),(0x670be,29,53),(0x214c3,29,54),(95317,32,51),(0x4852a,32,53),(0xa7f50,32,54),(0x206a1e,35,51),(0x69a53,35,53),(0x18f5d9,36,47),(0xbdf34,37,45),(22443,38,50),(0x10c435,39,50),(2575,40,43),(24932,40,50),(0x2233f,43,45),(1240,43,47),(17069,43,51),(27695,43,53),(80300,43,54),(41107,43,55),(0x9065e,44,50),(0xad4b2,45,45),(0x13d6eb,45,47),(0x2ed50,45,53),(0x17d1ec,45,55),(0x20ebf1,46,51),(0x7844b,46,55),(0x2539b5,47,47),(0x18e32c,47,48),(0x2f60f,47,50),(0x86fa8,47,51),(0x182f9e,47,55),(0x4e1da,49,50),(0xfe03c,50,50),(0x296058,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2219d,![0,1,-1,-1,-2,2,1,3,2,1,-1,-2,-4]),(29947,![1,0,2,-1,-1,1,0,-4,-3,-1,-2,2,3]),(75,![17,40,-28,20,27,22,-25,-19,-22,26,-8,-11,-16]),(828,![3,0,8,13,-10,-14,13,-34,-2,-6,-4,6,40]),(251,![11,40,-30,24,3,9,16,2,-19,38,-26,3,0]),(1366,![15,-5,9,14,-15,21,5,21,-39,-40,-18,-1,3]),(1201,![9,-32,26,-3,-10,-15,6,-31,-11,-30,-2,13,40]),(371,![38,2,-12,8,17,25,-16,-12,-40,-6,-30,-17,-3])]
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
theorem conclusion : AffineWireTree.Solves t1804 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1804

namespace W113Vega13.C08.N1809
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1809
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1809.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x23c0d0d8f042500bd4a,0x1000100121100,[.raw 2 0x1fdf75f 10 0x130020137020a020706]⟩,⟨2,0x3b7766feb0ea8852e4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xdf53d3a7149a74e46c,0x2101101010001,[.raw 2 0x375ddfd 6 0x13502012d02]⟩,⟨2,0x69e20c321ed4f8f71e,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0xded001decf92f74a26,0x1101001010021,[.raw 2 0x177ddfd 6 0x13602012702]⟩,⟨2,0x42cf84ce73c7b93a0c,0x100101010021,[.raw 2 0x37dddfd 10 0x137022404012d020904]⟩,⟨2,0xf22f6f3a9e739909f2,0x210010001111,[.raw 2 0x3df7f55 10 0x1320201370130012506]⟩,⟨2,0x31bd7416125c28c642,0x100101211001,[.raw 2 0x37ddd7d 21 0x2ac2f092b042a281f0a1e2816321202c50f013302]⟩,⟨2,0x477c316795d757ea62,0x1000110121100,[.raw 2 0x1fd775f 27 0x530192f192d012b3224021f02191618020f0a0e3c150137020a04]⟩,⟨2,0xefa5e20a8c58eea252,0x200101111000,[.raw 2 0x3fdd57f 10 0x12f0201350133013206]⟩,⟨2,0x1355958174eb6baa78,0x1211010000111,[.raw 2 0x1d77fd5 10 0x1350133013206012f02]⟩,⟨2,0x42d9b719c0525ca4c2,0x1210110101100,[.raw 2 0x1dd775f 10 0x1320130012506013702]⟩,⟨2,0x166968e3ee10ac9b10,0x1010110101120,[.raw 2 0x1dd775f 17 0x19301e2d01290a240a1f0c143c0d013702]⟩,⟨2,0xd15d049fe5688e6cc,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x35b0c3ef2e55ca75b6,0x1011010200111,[.raw 2 0x1d77fd5 24 0x3c233122b172a052905263221321a01e616088111012f02]⟩,⟨2,0x33600bfa9672ec9aa8,0x1011010020111,[.raw 2 0x1d77fd5 23 0x5330f2d012b0221061d08180214080e020d1913012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1809.length) := [(0x5bb170595aa68e39fec,6,24),(0x1170e8ae10e7fcb5604,6,29),(0x204afb429cbc5bf8586,6,37),(0x37f7bf552ea93fd920,6,38),(0xa8343e32e4c962ba78,6,42),(0xc26797a64eab30770,6,53),(0x3bc23b61a5401748de,7,40),(0x39295b94f4a9fb6c9c,12,43),(0x4aae319ddc8d100d11e,13,45),(0x219146a23010dbe97c,13,52),(0x35f0e0034d93cf7f20,14,14),(0x65b997787c456324,14,43),(0x1ca26c466cb7aa17b66,14,45),(0x16bdb1606c3f960ebc8,14,48),(0x35c78afba58c1d017ac,14,53),(0x17a06211e153607c36,16,43),(0xbcd412f8851559c9be,16,47),(0xfcb21074e10f454794,19,47),(0x919908f0226ec2fab0,20,21),(0x5efb1761cf5f337190,20,25),(0x73885a254dd0ce4d4,21,29),(0x1b9c46e4495e7c4860,22,25),(0x4524e167ad4990eb34,23,27),(0x1598d7045dee169614,23,29),(0xceacae771e4f19689c,23,34),(0x57ebd408a3b6574a20,23,39),(0x4c8bd2da2cfc3b9bc,23,43),(0xa68350cb914a1c6566,23,51),(0x17f2d13e57875cbf1ee,23,55),(0x15b240340866a70880c,24,36),(0x40f29af816da8540172,24,45),(0x1fabbdf53cff59ec7fc,24,49),(0xa7743298ccba0f7ef4,25,29),(0x1bfd1c356f99342038,25,43),(0x199e76de352465c8e8,25,49),(0x7ebd57ae847878bba8c,27,36),(0x14c056c6c5656d5e9cc,29,29),(0x2817a3e37b44eb7ac66,29,47),(0x8d248b145ba2f16ea,31,40),(0x228ba6a8a2ac5f63d2,31,43),(0x24801fcf35a5dc50848,31,47),(0x33ad40c908d69df8d6,31,50),(0x3972fdac078df973ab6,31,55),(0xadd56f20b063eac83e,32,48),(0x11987dec8b895c47353a,35,48),(0xb0bd0f7b6430fc54f8,36,38),(0x8be7f2248e991b731ae,36,46),(0xd94df7487330b8265c0,36,50),(0x1e92976041fd1f3366,37,43),(0x4eb618647f72f7e72b4,37,45),(0x1437cd2dff7206c3a96,37,49),(0x68cb078a9cdbf9f5,38,43),(0x30b4b76c15cd88455a,38,45),(0xb540a6828c1b54194e,38,49),(0x1b7642d56d2c29d3b0,38,53),(0x1914ef4d0985fbb9cc7,39,39),(0x1ac34dfd119b8a10f8,39,40),(0x3d9ee6cba0f5da544,40,40),(0x7b6346710e0147e43,40,43),(0x7222b232afaf530736,40,45),(0x11137ccf5f51a3100d,40,52),(0xb5c43dbbffb30bb144,40,55),(0xf881ea72a83c7df25,41,47),(0xe8c54ac06eaa0c4e,42,43),(0x86111627562ed96df0,42,47),(0x2fd9032d0e8803bfc7,43,47),(0x16682f3ef161f18d00,43,53),(0x8fad63c9ebe9527d31,43,54),(0x6dc4678ec5e9578c143,45,50),(0x220ae25da0ec31d7f93,45,55),(0x68732ca91761c7c1e57,47,47),(0xdea0295f329affabfa7,48,48),(0x6ba0a0b59f91ca180a7,48,55),(0x10257da14e5e2dfc2c3,50,50),(0xa0402202a07f17065e5,54,55)]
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
theorem conclusion : AffineWireTree.Solves t1809 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1809

namespace W113Vega13.C08.N1812
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1812
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1812.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x647d6729b26bd320e4,0x1001200111000,[.raw 2 0x1f7f57f 27 0x139020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x1f37701d8763b69dd84,0x2001100111000,[.raw 2 0x3f5f57f 34 0x13902193003f42f03f42d152b012807e8240a210a200a1f1419141005800e08b319]⟩,⟨2,0x20af02cfac804e39f9a,0x1001100112000,[.raw 2 0x1f5f5ff 8 0x139020132020604]⟩,⟨2,0x36dff93a89ed963cd04,0x1101001010021,[.raw 2 0x177ddfd 6 0x13602012702]⟩,⟨2,0x1186856219b85bcbdf2,0x2101001010011,[.raw 2 0x377ddf5 6 0x13602013702]⟩,⟨2,0x1f1846367366bb58220,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13902492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x2201bed6354094bf17c,0x200101111000,[.raw 2 0x3fdd57f 10 0x12f0201350133013206]⟩,⟨2,0x747e095dbd62adf42,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0xe3428a92d8984f0290,0x110211000111,[.raw 2 0x35f5fd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013902]⟩,⟨2,0xb8572ff24ff0e7a60e,0x2110011000111,[.raw 2 0x35f5fd5 34 0x193003f42f03f42d152b012807e8240a210a200a1f1419141005800e08b319013902]⟩,⟨2,0x48d58fdbab499e982c,0x1211010000111,[.raw 2 0x1d77fd5 10 0x1350133013206012f02]⟩,⟨2,0x26d93dcfcc22bff78bc,0x100101121000,[.raw 2 0x37dd77f 23 0x12f0205330f2d012b0221061d08180214080e020d1913]⟩,⟨2,0x176c86b9b7e9fc7745e,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1812.length) := [(0x60e81f88188344c76e8,13,14),(0x17eaae8434078491a24,13,32),(0xaa774f22c98fad5f9c,13,33),(0x160123810a466459fe,13,43),(0x189e9eb89a16914b1ea,13,56),(0x285881737e821727f0,14,14),(0x284329f7f014104d20,14,25),(0x376fc85901fad6dc6e,14,43),(0xe42a8c4b49873701c4,15,52),(0x26e5a77bcec85782230,16,31),(0x38c9efd19640a976ae,16,43),(0x86b4bfe09406ae84470,16,45),(0x111d1b909e34bc886da,16,52),(0xe279cc12a670dbb1d4,17,46),(0x380ad827186e283bc5e,17,51),(0x1abf3d648f2ccf42c14,17,54),(0x5a94e617a0a987786e,18,45),(0x62f8b3d7cc759d7b22,19,43),(0x566ecb2a5c38ce55ed8,19,47),(0x20ec586c74804f27b8a,19,52),(0xf7a66125277f7fbd60,20,20),(0x32d68dcc8221e494d4,20,43),(0x1db9c017015034aec7a,20,57),(0x2bd56a1b781edc50448,21,29),(0x3f1311603b0c4d87a8e,21,51),(0x14dd201ccdcd5ebb0d0,22,24),(0x46c54c9171f460a414,22,45),(0x1f45b4e4f2f7839f6c,23,29),(0x33c18a92983e276d0a,23,43),(0x3fc4904dec1675cd8de,23,51),(0x342a0d3843479b7fd4,24,28),(0x19e2f72b83d5f5451b4,24,32),(0x134f3ffcf8995b80b6,24,38),(0xf99fc329b8d536aaa,24,41),(0x9dfc7b49471562258,24,42),(0x1955fa7542d972662de,24,51),(0x2b861ae8e7a79adc83c,25,27),(0xc94fd1d7b0645181a0,25,44),(0x191545c6954a0d6c7ce,25,52),(0x6dc192b6341f4be38c,26,43),(0x777f77390c457637d4c,26,45),(0x299c98d3583eeed3254,26,48),(0xd2dad5be8da556ffac,27,32),(0x157216500875d16314,27,38),(0x6d5241f7eb446045310,28,36),(0x8af9308dfccf104424,29,32),(0xc8f2c76a0660cdc158,29,33),(0xdfaa3bd7964e9367a,29,38),(0x173d0974a515f9eb9fc,29,48),(0x9c1f9416c8058bccdc,29,55),(0x43bd3d0e5994da0228c,30,31),(0x1c96bf1a40cf77c436,30,38),(0x1cbfb5ff8e1a081e5e,30,43),(0x75e08e64edab139f4c,31,43),(0x19b8bd51e895361d0f2,31,50),(0x9db33cdd706e956b78,32,33),(0x64a7e8ebd83228c0d0,32,46),(0x1e18a9f761b3f197f2,33,43),(0x29573bd57015c6e3110,33,46),(0x42d6b32444aae9ea762,33,50),(0x47df0f7d39f878dc7,38,38),(0x2d102bb37467295c82,38,39),(0xf739a26511b33e851,38,43),(0x14726060a2605c17d8,38,51),(0x99d75733bc7cbd5512,39,40),(0x17ab9b3d170d530833c,39,42),(0xed2c9b63358c4ad2a,40,43),(0xa7e8c548af5cfa6d92,40,45),(0x519581cbf9efea7fe,40,55),(0x16c63f06b79a081f0,41,43),(0x3ae80f804dec289807,41,47),(0x159b6ad10d4a1fc4d7,41,49),(0x9198b8ef7e3a482a2f,41,52),(0x50b3d55fa98314c664,41,57),(0x13f9a6688577c55139,42,47),(0xaff8454c11ab32a45,42,51),(0x27301b9f11027561c9d,48,52)]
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
theorem conclusion : AffineWireTree.Solves t1812 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1812

namespace W113Vega13.C08.N1813
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1813.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4bb4777954a0caef0b2a2,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201390133013106]⟩,⟨2,0xd81b8e8006073b3622b6,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330131013006013902]⟩,⟨2,0x2712c64d6b0649164c90a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13602012702]⟩,⟨2,0x273bfca1371b68226f972,0x2101001010011,[.raw 2 0x377ddf5 6 0x13602013702]⟩,⟨2,0x10b3939ad02e412bc4a1a,0x110011000211,[.raw 2 0x35f5ff5 10 0x1390201330131013006]⟩,⟨2,0xb8530048b02136fd1c5c,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x1dff7c0882bb311f3b008,0x200101111000,[.raw 2 0x3fdd57f 10 0x12f0201350133013206]⟩,⟨2,0x51f1e6e2f635c2d330a0,0x100101011021,[.raw 2 0x37ddd7d 8 0x134022404013302]⟩,⟨2,0x1281fe1b9c73e56ab87a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1d9e7ab3630e390201f54,0x1001000211001,[.raw 2 0x1f7fd7d 29 0x1380264396433322f322e032a0226019624321e1e1d14190a1801e117]⟩,⟨2,0x12f578983a5221a8b356e,0x1001000111002,[.raw 2 0x1f7f57f 21 0x138023c39012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1f5f74ebb5ee6c5c4425e,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013602]⟩,⟨2,0xeec4dff6e1bb388ce49c,0x110011000112,[.raw 2 0x35f5fd7 23 0x1390264381931012b012a64240a1d0a1814140a127d13]⟩,⟨2,0x108739de56ef047f8e8b8,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x3a5e768834c7cedaff86,0x1211010000111,[.raw 2 0x1d77fd5 10 0x1350133013206012f02]⟩,⟨2,0x605ee627dba8706b4010,0x110111200110,[.raw 2 0x35d5fd7 29 0x64396433322f322e032a0226019624321e1e1d14190a1801e117013802]⟩,⟨2,0xd7614995db912a7d0578,0x100101121000,[.raw 2 0x37dd77f 23 0x12f0205330f2d012b0221061d08180214080e020d1913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1813.length) := [(0x5f5f21650f68138cef40,3,43),(0xadf4ae24179517d5ac58,12,43),(0x1c4bc0e4d53902e825d8,13,14),(0x9112e0ccad805124150,13,33),(0xf374d280fcbc8bfdd80,13,38),(0x66ff72a7d23708b03abfe,13,45),(0x8ddf32a4c435337a58ad4,13,48),(0x857a392782288b750e36,13,52),(0x2e7653c05f3f800fc4ae0,13,54),(0x17c6688e98ae69abca180,13,56),(0x8512e18384b6aad08080,14,14),(0x16a6340c19c9e9b08358e,14,50),(0x37a930e42ce5d08e28d0e,15,45),(0x1b16c76b571adca09f36e,15,47),(0x40f3ec1f625de8664994,16,43),(0x4b85623137585da349ed6,16,45),(0x10d91278447df7be3540c,16,48),(0xbbc537764193c40fdfc,16,56),(0x3553a2f027f8886378500,18,52),(0x517e40e83eb1328c9f338,19,47),(0x27dbe839d35cc6c7f33e8,20,20),(0x10e8e556d57a06df790ac,20,24),(0x1be020c5eb2ea5d105d2,20,43),(0x948dde9ced3171d34abee,20,55),(0x11e1e137a2542ce20c8fc,21,29),(0xd2cae2e1280bcc985230,23,29),(0x470935f3d50f2f01bde0,23,39),(0x17704521cdb47d28cf7e,23,43),(0x7d85a6afd8d5757d49930,23,51),(0x13d0eabf0cf4509cc71b0,24,25),(0x29e75578a8f3670e3fa20,24,32),(0x36fa36dea0ca1c9ed5fe,24,40),(0x35c9a49d229b9cfe9aa2,24,43),(0x18099a59e9f1d57f1c19c,25,27),(0x78745fdeb03280faf80,25,42),(0x19de6e65090316dc91e9a,25,49),(0x2682b2b8576f6eb37f6b4,25,56),(0x6506e87850223c264ec40,26,48),(0x38c006527785973338004,26,56),(0x150e6bac097cbb419c8ac,27,27),(0x183390afdd184d593264,27,42),(0x844cb0f0068fc51ae0e24,28,36),(0x70674885b4bff4ce8cb8,29,29),(0x6016d952553a98c4c35c,29,31),(0x1c3ca45f5333d3ee14de8,29,33),(0x62423847927699910c0a,29,38),(0x1d4ceffc1389d41b00e,29,42),(0x221ac54358d62e7940986,29,48),(0x697bf8f6a0ae846f8e3d8,30,47),(0x41871b6b4eb511dfffc,31,43),(0x6762ba081c7d53e7038d4,31,50),(0x9c4a64689480725dfe22,32,53),(0x1c1a1ba0a3b17ea4fa7b6,33,50),(0xc687763f39fcb1ec7214,33,52),(0x1327505278f4e845a2,38,43),(0x1b6eed7886f5bebcd8ee,38,47),(0x6903db1b803159f16f4e,38,49),(0x17f2221f956b49c45bba3,38,55),(0x1c3ec1fcb965b6852a34,39,42),(0x14b0847792af645d8b49,40,43),(0x4eedb288ac781748b201,40,45),(0xe1a7302d5b3cf7b29ec4,40,52),(0x1d7f11ec758e62dc3196,41,47),(0x5f9e6e190f230881a32a,41,49),(0x5ef678818760543f1264,41,52),(0x159309af9dd191f0f7f5,41,56),(0x17e3e06b6803e8b92b84,42,51),(0x6f8ec1e9dc55ad448d6d,43,48),(0xb6c98dec6ad53d0411c2,43,53),(0x10eb3fa0c7492caa29ca2,43,55),(0x16638b498e9c162acff346,46,48),(0x126f2ccd53571c2412ac0d,48,52),(0x92191bb3a939595b76bd0,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1813 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1813

namespace W113Vega13.C08.N1814
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1814
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1814.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,13067,0x101101012001,[.raw 2 0x375ddfd 6 0x13102012d02]⟩,⟨2,15504,0x2101101010001,[.raw 2 0x375ddfd 6 0x13502012d02]⟩,⟨2,395,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,63376,0x2101001010011,[.raw 2 0x377ddf5 6 0x13602013702]⟩,⟨2,0x20597,0x1101001010021,[.raw 2 0x177ddfd 6 0x13602012702]⟩,⟨2,0x1afbe,0x210010001111,[.raw 2 0x3df7f55 10 0x1320201350133012f06]⟩,⟨2,9195,0x100101211001,[.raw 2 0x37ddd7d 21 0x2ac2f092b042a281f0a1e2816321202c50f013302]⟩,⟨2,98167,0x102101011001,[.raw 2 0x37ddd7d 6 0x13102013302]⟩,⟨2,0x42e87,0x1000100121100,[.raw 2 0x1fdf75f 15 0x13002193819341933012b0128190b]⟩,⟨2,0x1f7f8,0x200101111000,[.raw 2 0x3fdd57f 10 0x12f0201350133013206]⟩,⟨2,19275,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0203c233122b172a052905263221321a01e616088111]⟩,⟨2,65666,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,69254,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1814.length) := [(15271,0,0),(31776,0,1),(31244,0,2),(32080,0,3),(32559,0,4),(31059,0,5),(31040,0,6),(31357,0,7),(31325,0,8),(31908,0,9),(32728,0,10),(31737,0,11),(32609,0,12),(16602,1,1),(32776,1,2),(29754,1,3),(31310,1,4),(30759,1,5),(32066,1,6),(31777,1,7),(31142,1,8),(31221,1,9),(32238,1,10),(31001,1,11),(31473,1,12),(15766,2,2),(32295,2,3),(32426,2,4),(30105,2,5),(30770,2,6),(31860,2,7),(30606,2,8),(30725,2,9),(31766,2,10),(32292,2,11),(32379,2,12),(16152,3,3),(31466,3,4),(32010,3,5),(31726,3,6),(31039,3,7),(33748,3,8),(32033,3,9),(31752,3,10),(31498,3,11),(30792,3,12),(0xee2d3,3,24),(25081,3,38),(15285,4,4),(32628,4,5),(32195,4,6),(31829,4,7),(32454,4,8),(31721,4,9),(31032,4,10),(31358,4,11),(30660,4,12),(15076,5,5),(31920,5,6),(33073,5,7),(31391,5,8),(31042,5,9),(33259,5,10),(32909,5,11),(33214,5,12),(15831,6,6),(31769,6,7),(30831,6,8),(32096,6,9),(31940,6,10),(31841,6,11),(32505,6,12),(0x6c572,6,24),(0xaee4c,6,29),(0x1ac07d,6,34),(0x37187,6,46),(0x15b84b,6,51),(0x1a0594,6,53),(15105,7,7),(31907,7,8),(33236,7,9),(31633,7,10),(30539,7,11),(31395,7,12),(39980,7,47),(15699,8,8),(31360,8,9),(31192,8,10),(32812,8,11),(32364,8,12),(15398,9,9),(31901,9,10),(32789,9,11),(32315,9,12),(0x14236d,9,55),(14910,10,10),(31501,10,11),(30911,10,12),(15416,11,11),(30883,11,12),(15281,12,12),(25822,12,43),(0x34802,13,52),(27156,14,25),(0x339d7,14,52),(2854,16,43),(62349,18,24),(7959,18,43),(0x1891b,18,47),(0x1f6d6,21,24),(3527,22,43),(56621,23,29),(12933,24,43),(4250,24,48),(37864,24,49),(27788,24,53),(92054,24,55),(0x3acae,25,35),(1091,25,43),(325,25,54),(0x36c5e,27,47),(88158,29,39),(0x318e0,29,49),(0x2fdb0,29,55),(0x55731,34,47),(0x5d46a9,35,36),(0x176a14,35,47),(0x3a0ef,35,48),(0x101875,36,46),(0x14c68c,36,50),(0x30850e,36,56),(25884,37,43),(0x62ce0,37,45),(0x9754d,37,52),(150,38,40),(39098,38,45),(2856,38,55),(29929,39,53),(769,40,40),(2931,40,43),(15963,40,47),(22561,40,50),(11590,40,52),(24652,40,56),(14527,42,47),(12522,42,48),(20350,43,50),(15102,43,52),(65372,43,54),(0x3a1d9,44,47),(0x102553,45,50),(0x97f9b,46,48),(0xaaefd,46,49),(0x10ad22,47,49),(0x92caa,47,52),(0x5cd48,47,54),(0xa0ef6,48,48),(0x58173,49,51),(0x7056b,49,55),(0x136a31,49,56),(0xb8a72,50,52),(0xa5b6a,52,53),(0x333ee,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(366,![20,4,33,-19,-26,40,9,-26,20,20,-26,-30,-37]),(0x1d210,![1,1,-4,1,0,1,-2,2,2,1,2,-2,-2]),(220,![33,10,-1,13,-23,3,8,39,-15,-34,-40,23,-12]),(12920,![2,-4,1,-3,-2,-2,3,3,4,-2,4,0,-1]),(213,![16,-39,11,-32,-17,-24,31,28,40,-15,37,2,-9]),(1550,![3,-30,7,40,7,-6,-20,-13,28,-6,-10,9,-11])]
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
theorem conclusion : AffineWireTree.Solves t1814 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1814

namespace W113Vega13.C08.N1815
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1815.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x22704c3c8cc2e38b9086,0x10110201100,[.raw 2 0x3dd7f5f 17 0x136020534053014230613020e020d140d]⟩,⟨2,0x27ce4399d93e7220ffe6,0x10110102100,[.raw 2 0x3dd77df 10 0x1360201350134012d06]⟩,⟨2,0x1a3871afb6c27894bef6,0x1101001012011,[.raw 2 0x177ddf5 10 0x1350134012d06013602]⟩,⟨2,0x777fdefcd4071bb8a5a,0x1101001210011,[.raw 2 0x177ddf5 17 0x534053014230613020e020d140d013602]⟩,⟨2,0x4eb696d5473e134ca40,0x1101201010011,[.raw 2 0x177ddf5 8 0x135020104013602]⟩,⟨2,0x18b8ee5a855a27dace58,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x322683daef7f09612630,0x200101111000,[.raw 2 0x3fdd57f 10 0x12f0201350133013206]⟩,⟨2,0x510b980bcd9b7b72097c,0x1000100111200,[.raw 2 0x1fdf57f 27 0x130027d360196347d33642f062b012632230a1e461b6e0e02c515]⟩,⟨2,0x33e23605b4887c761834,0x1000100121100,[.raw 2 0x1fdf75f 27 0x130021936193419331932192f012b01260a1d0a1b0a19140d4b17]⟩,⟨2,0x15dfc429348dba703fbe,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0203c233122b172a052905263221321a01e616088111]⟩,⟨2,0x18dc9c3e737f164f5c9e,0x210010001111,[.raw 2 0x3df7f55 10 0x1320201350133012f06]⟩,⟨2,0xfebef7e808dfb66bc3c,0x2101101010001,[.raw 2 0x375ddfd 6 0x13502012d02]⟩,⟨2,0xf57a38fb6816731863c,0x1102101010001,[.raw 2 0x17dddfd 10 0x1350201360134013306]⟩,⟨2,0xda8198865ab86551d8,0x111011020011,[.raw 2 0x3575ff5 27 0x1936193419331932192f012b01260a1d0a1b0a19140d4b17013002]⟩,⟨2,0x129193cdc267ea8d8168,0x1211010000111,[.raw 2 0x1d77fd5 10 0x1350133013206012f02]⟩,⟨2,0x17c6fafc08c919cd50c6,0x1101101010002,[.raw 2 0x175ddff 15 0x1350219361934192d012b012a190b]⟩,⟨2,0x4de2d82b4e157d31af0,0x100101121000,[.raw 2 0x37dd77f 23 0x12f0205330f2d012b0221061d08180214080e020d1913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1815.length) := [(0x9d53e74be0aed277b484,6,24),(0xc65391fdecc0b2617510,6,29),(0x42b7eb1bbc3fa7f790c8,12,43),(0xa2ee8a90d0c4daf62e4,13,23),(0x59947559988c2d2adf0,13,40),(0xce27c1747fb01742f496,13,45),(0x43ddb796d7012a5dbb74,14,14),(0x19728c568727474845e0,14,20),(0x55422af2f05b1b087c50,14,52),(0x47e010291427803ac114,15,45),(0x7f108ed9b0316380e912,15,52),(0x59f50bf11154c8256c8,16,43),(0x48c3966fe02f06101a26,16,45),(0x46b0903f38edc79d0db4,17,48),(0x413da177114974c35cf6,17,53),(0x1864747b16933a9871aa,18,52),(0x2e9bbd8c9d6ab1c7fd8a,19,48),(0xead0f7c700da3a01b07c,19,52),(0xfddd0e4fb1e2cf6d324,20,29),(0x68ecd66775fbf82ab54,20,32),(0x4c77ff3223aedb305284,20,45),(0x25b423b462c6c4ad3654,21,24),(0x1044b018ab7707b98ab0,23,29),(0x220e9f31f70cf6d9692,23,43),(0x2116cbac443e686c4cd4,23,46),(0xbfe9528195df664247c2,23,51),(0xb79873bdd2795b57a930,23,52),(0x28cccb6f04f166e98608,24,29),(0xd0de92a160c4307074,24,32),(0x5075eea0ed516768cd0,24,40),(0x2359ed950689cf04ccc,24,43),(0xa1e67c14131070229fe6,24,45),(0x6b4e038bc7aa8489032,24,47),(0x7ef6c432e656753557e,25,42),(0x40c73fb7b514e8e94a6,25,43),(0x36a210bac49b91643f6c,25,52),(0x9b73ef18e48a1331684,25,53),(0x9fc421640c8780d37e5a,26,48),(0x3db96a002efaa10ac374,26,52),(0x521edb11456b8af31b80,27,36),(0x39e25a1a51c932d3812c,29,29),(0x18ecfa71c58e2700cf48,29,31),(0x49ac887be0e5d2453fb0,29,36),(0x5463473a7d73733e877e,29,48),(0xfe83006e522f09663584,30,47),(0x2727c4d77d46c5334928,31,50),(0x4e35b0a90154117e045c,31,52),(0x67037263d6a114a58044,32,36),(0x6ae383c40e579598904,32,53),(0x26b31a8a6e4e590347a8,36,38),(0x6a915b4d8a9fc9b4a8a,36,41),(0x2bbcaa64be3db5bc0630,36,42),(0x234c4b150cd86094dcd8,36,43),(0x2bb2b862f2f319e82ea40,36,46),(0x9147c41d917c3db337f,38,48),(0x104c4968a2a57e03192d,38,49),(0x86b764d0e618898772f,38,54),(0x11c2dd7a6fda38c45f1,40,43),(0x1fe6d14c44a7b5e12ba,40,50),(0x37e2458114b64f022ec,40,54),(0x2e0cc428c8930e7418f,41,47),(0x7e0eea48e1cbf2df3cb,41,52),(0x2a78b2c543049a72932,41,54),(0x60857a1fb5300bf8dd,42,42),(0xbfd06180d3764599e29,42,47),(0x77c61ce64b5ffe00d5d,42,52),(0x2636f0107c951f7c3ba,43,45),(0x11d2b25474c41490205d,43,47),(0x3db3d9423559ecb6282,43,48),(0x77ddf65c2b6bac6e7a3,43,52),(0x82c3c2423886e5df22cc,46,47),(0x97a57343eef130c52a3d,46,48),(0x1479943915ed10c67b603,48,51),(0x52b8fd2eaa9c050ec012,50,50),(0x3701fed0aed043a17cb7,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1815 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1815

namespace W113Vega13.C08.N1817
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1817
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1817.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x32153,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a01261925141314120a117d0f013502]⟩,⟨2,0x3b1ce,0x1010110201100,[.raw 2 0x1dd7f5f 15 0x1360219341933192f012b012a190b]⟩,⟨2,0x19a34,0x1000100121100,[.raw 2 0x1fdf75f 21 0x1300232351934192c022b01290126141b1e0d6411]⟩,⟨2,0x351c8,0x1000100111200,[.raw 2 0x1fdf57f 19 0x1300219351934012b012632231e1b140e640f]⟩,⟨2,0x30566,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0203c233122b172a052905263221321a01e616088111]⟩,⟨2,26738,0x111011000211,[.raw 2 0x3575ff5 19 0x19351934012b012632231e1b140e640f013002]⟩,⟨2,3442,0x102101011001,[.raw 2 0x37ddd7d 6 0x13102013302]⟩,⟨2,597,0x101101011002,[.raw 2 0x375dd7f 11 0x13102192d012b012a1907]⟩,⟨2,1411,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1817.length) := [(19488,0,0),(37752,0,1),(37436,0,2),(38097,0,3),(39511,0,4),(37886,0,5),(38089,0,6),(38189,0,7),(39122,0,8),(38659,0,9),(39140,0,10),(37446,0,11),(37694,0,12),(19079,1,1),(38972,1,2),(39175,1,3),(37119,1,4),(38130,1,5),(38375,1,6),(38685,1,7),(38270,1,8),(38069,1,9),(39000,1,10),(39404,1,11),(38954,1,12),(18827,2,2),(38601,2,3),(38744,2,4),(38521,2,5),(38400,2,6),(38695,2,7),(37863,2,8),(38702,2,9),(38726,2,10),(37813,2,11),(38676,2,12),(18698,3,3),(38422,3,4),(38873,3,5),(38415,3,6),(38055,3,7),(39098,3,8),(38928,3,9),(37520,3,10),(37043,3,11),(37319,3,12),(0x44153,3,24),(19003,4,4),(38137,4,5),(38255,4,6),(38112,4,7),(38978,4,8),(37973,4,9),(38260,4,10),(39093,4,11),(38062,4,12),(18917,5,5),(38242,5,6),(38387,5,7),(38591,5,8),(38236,5,9),(39181,5,10),(38562,5,11),(38471,5,12),(19275,6,6),(38313,6,7),(38000,6,8),(38159,6,9),(38413,6,10),(38837,6,11),(38926,6,12),(0x17a58c,6,34),(25122,6,46),(19140,7,7),(38773,7,8),(38541,7,9),(38249,7,10),(37968,7,11),(37901,7,12),(18080,8,8),(37638,8,9),(37665,8,10),(38978,8,11),(39237,8,12),(18916,9,9),(38311,9,10),(39176,9,11),(38794,9,12),(18262,10,10),(38228,10,11),(38060,10,12),(18497,11,11),(38055,11,12),(0x5cfd3,11,48),(19110,12,12),(0x9aaab,12,14),(0x2d2da,12,43),(0x46f7a8,12,52),(0x21da3f,12,53),(80026,13,47),(0x2e403,14,25),(0x1d4d2,14,36),(2330,14,42),(0xbab3d,14,47),(0x5292b,14,48),(0x9ec91,14,49),(0x2f84a,16,53),(0x768f1,17,49),(25422,20,43),(0xbc429,20,53),(42390,21,24),(0x2622f,22,24),(49492,22,48),(58412,23,29),(1343,23,43),(0x1bd5d,24,29),(11473,24,40),(198,24,43),(0x6f198,24,45),(0xf5e6e,24,47),(0x4d3eb,24,48),(0x49d95,24,52),(0x2bd50,24,53),(11251,25,42),(0x36894,25,46),(0x77ac3,25,49),(7219,26,48),(0x3e857,27,49),(0xc8228,29,36),(5623,29,42),(0x519b0,29,47),(0xee7c0,29,49),(0x2456d,29,50),(0xf1f5d,29,53),(0x2a568,29,54),(0xc19b8,32,36),(0x395f3,32,49),(6002,34,43),(0x162177,34,52),(0x1b3d9c,35,36),(0x4f084,35,48),(0x167598,35,49),(16593,36,38),(62323,36,43),(0x2b29f2,36,46),(0x2feae2,36,47),(0x171a4f,36,52),(27051,38,54),(1542,40,43),(16027,40,53),(15391,42,52),(88,43,43),(45972,43,48),(33820,43,49),(10070,43,54),(18716,46,47),(0xa7fbc,46,48),(0x76a40,46,49),(0x177610,47,47),(0xfb6e6,47,52),(0x2686d,48,48),(0x1df384,48,51),(0x8f232,48,52),(0xb9ad3,49,52),(0x8a4d2,49,53),(0x4d250,50,52),(0x333a7,50,53),(17668,53,54),(0x5170e,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1055,![20,4,24,-15,-23,17,4,-4,-2,-4,-40,13,-8]),(1162,![19,-24,3,37,-7,-7,-11,12,-38,-26,5,40,25]),(902,![25,-2,8,22,-3,-1,-32,15,-1,-1,4,-26,-40]),(2713,![12,15,-30,-7,38,17,-2,4,-40,1,-28,-18,7])]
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
theorem conclusion : AffineWireTree.Solves t1817 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1817

namespace W113Vega13.C08.N1818
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1818
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1818.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x27437690008d6f3eb07a,0x1000100111200,[.raw 2 0x1fdf57f 27 0x1300201963632357d321931012b06263223501b32151e0e02f715]⟩,⟨2,0x4c142b8e880364944be8,0x1000100121100,[.raw 2 0x1fdf75f 33 0x130024b3602ac3501e1340b2b092902280a260a1e0a1d6e1b0a1801820d04d819]⟩,⟨2,0x26ec7959b96af9a928c,0x1010110101120,[.raw 2 0x1dd775f 17 0x19301e2d01290a240a1f0c143c0d013602]⟩,⟨2,0x13ab68e916c23954a740,0x1210110101100,[.raw 2 0x1dd775f 10 0x1320130012506013602]⟩,⟨2,0x1a70fc00acdf88a2b830,0x1101001010021,[.raw 2 0x177ddfd 8 0x136020c04012702]⟩,⟨2,0x1349f03a31c334f7a5a2,0x101101010021,[.raw 2 0x375ddfd 21 0x143605311424021d021b0218021402131911012d02]⟩,⟨2,0x150a5adde6153b8c518e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x198e6b6870e385f83130,0x1101101010021,[.raw 2 0x175ddfd 23 0xf3605311424021d021802140213020e1e0c1413013502]⟩,⟨2,0x4a62e2f913a61dacbd8,0x1100101010021,[.raw 2 0x17dddfd 12 0x1360224020c060135020904]⟩,⟨2,0xb038f8f2b7ef928cdac,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1360201320130012506]⟩,⟨2,0xa662c8a69c4014cd898,0x10110121100,[.raw 2 0x3dd775f 13 0x12b1927012619070136020c04]⟩,⟨2,0x2951ce8c9ce489a149f2,0x210010001111,[.raw 2 0x3df7f55 10 0x1320201360130012506]⟩,⟨2,0x6b9a9d3208299b2516e,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0203c233122b172a052905263221321a01e616088111]⟩,⟨2,0x59a03d0efeb25ea9f9c,0x100101211001,[.raw 2 0x37ddd7d 21 0x643501c82f092b042a281f0a1e5a1202c50f013302]⟩,⟨2,0x16a3fb09fd9b24b187e,0x111011000211,[.raw 2 0x3575ff5 27 0x1963632357d321931012b06263223501b32151e0e02f715013002]⟩,⟨2,0x358a0296300213c128,0x1000110121100,[.raw 2 0x1fd775f 27 0x530192f192d012b3224021f02191618020f0a0e3c150136020a04]⟩,⟨2,0x123b72f8f12a879bdbea,0x10110101120,[.raw 2 0x3dd775f 8 0x127020136020c04]⟩,⟨2,0xce352a1b86639413a16,0x1011010200111,[.raw 2 0x1d77fd5 24 0x3c233122b172a052905263221321a01e616088111012f02]⟩,⟨2,0x246c6fb096c495ed88d8,0x100101121000,[.raw 2 0x37dd77f 25 0x12f020f350a330f30022b0421061d0a180a14100e0a0d3215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1818.length) := [(0x4d85cf48ba45685da3c4,6,24),(0xc4455e30ae19f81907e,6,38),(0xc36e62f0871b3172f5c,6,42),(0xae6f080759e1e69d0f68,12,13),(0x415debae6a63f6ec470,12,38),(0x2611322efdf3e24d21d4,12,43),(0x3df63e31d77f30d6ef4,13,40),(0x440c2bf86ba02217159a,13,45),(0x193e456d05b144b818c,14,14),(0x4789f9999978fc42856,14,40),(0xd790ecd6a63ed57f9202,14,45),(0x3ad6d531d890ae52492,16,43),(0x1bffb56f7efa3efb403a,16,45),(0x61f179715e5a8336e7bc,16,47),(0x598ad15a5ebd83f3a7c8,17,48),(0x119784b8b180ff0d490,18,43),(0x23c743da1be17cda70e6,18,54),(0x8666fd93204552e6c04,20,21),(0x1533492681dbff6b688,20,23),(0xe27e4aed6275bac62b6e,20,53),(0x3d028adc878428d349a8,21,24),(0x5ad90020bb5e5a509a6,21,42),(0x367f0acdfeb65d41b7c,22,25),(0x4a26d7a6f8f33a3796a8,22,48),(0x3c14b15950268571b9b4,23,29),(0x522b0ed8cf1999457388,23,34),(0x4219df8fac56e918ef4,23,40),(0x2d6e005974449d6d9c,23,43),(0x3708884fd4a1500d9570,23,49),(0x38dbf204f6cdb6942df8,23,53),(0x46bc7812e2b481b73990,23,54),(0x4a6e8ae7338b1593f7c,24,40),(0xc66e3b888ca332e3f1ba,24,45),(0x8126958c8c0d11dd46da,24,48),(0x39a4a89763cd7d1a051e,24,49),(0x2d36a41f684e29549ece,24,53),(0x356a1f3cef40d03edfe,25,43),(0x21dcaa614ff9dc7a218e,25,49),(0x93aac5ae57c33e6fa16,26,48),(0xc0eb3639b3fa1fc95d1c,27,36),(0x92b467fa8a516647839e,27,49),(0x44ffd6ecfc1875726842,28,48),(0x3c7fc55e7c8689993c04,29,29),(0x2051af2efbb9461e820,29,38),(0x74959db46e047fe721d0,30,36),(0x1fd509babfc199d384f6,30,49),(0x2a1a7cfe7845324bf62c,31,47),(0x65f9ff4e2f485c20d1a,31,50),(0x7997eeb7780be04e3e0c,31,53),(0xe90c790ec68a8947e2,31,54),(0x22c9fb287f2abe56676a,36,38),(0x5c88f161584606336c6,36,41),(0x17a1261e6642e811a542,36,42),(0x1e3684384d52f4b3a376,36,43),(0x2f22b3a198ec02f0d6eec,36,46),(0x112737f5d782c8d6d6ba,36,50),(0x7860612020ddec2eef6,38,48),(0x1e47e9a424aefa91de5f,38,49),(0x353e54b0320006a82c,40,40),(0xb01031956b53797242,40,43),(0x4014222ee45f1339fa2,40,45),(0x9635d1148192400c179,40,50),(0x1e900530e6f85b3142c2,40,53),(0x5c84ac7b5b3b4e274b9,41,49),(0xad4448f8b4ab94a03,42,42),(0xad4646f6ba147836e39,42,49),(0x138d8bbe7801de0af8eb,42,53),(0x957b8dd6806cb4c357,43,45),(0x6f6d752357478a7b77,43,47),(0xb4035ea9cc6811d47d2,43,52),(0x60e4f415a24239cb00d0,46,48),(0x11b4058107839a73585e,48,51),(0x66b5d28f02dfff96d06a,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1818 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1818

namespace W113Vega13.C08.N1825
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1825
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1825.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3c532e0a67be9aca746,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x13502013301320131020608]⟩,⟨2,0x289a19275baea0e3fc8,0x1000210101100,[.raw 2 0x1ff775f 23 0x13a0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x15f066b967b24e145e4,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013a02]⟩,⟨2,0x221e962beefc5a4dc2c,0x110201010011,[.raw 2 0x35fddf5 29 0x1962f01962d062b012902ac240a21781d3c0e02c511013a0133013106]⟩,⟨2,0x3e299db50e374bb0cc,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0203c233122b172a052905263221321a01e616088111]⟩,⟨2,0x3227e9e1dd974c27664,0x200101111000,[.raw 2 0x3fdd57f 32 0x12f027d3801af3601963301af32062b0129461d14180a1601820e0a0d02de17]⟩,⟨2,0xec4b77ee050bd29b1a,0x110010001112,[.raw 2 0x35f7f57 23 0x13202053a1e39193505340531012a0c1d021908173713]⟩,⟨2,0x3e53f009c344c1b180,0x1011010020111,[.raw 2 0x1d77fd5 23 0x5330f2d012b0221061d08180214080e020d1913012f02]⟩,⟨2,0x9a12a636260b0b85dc,0x1011010200111,[.raw 2 0x1d77fd5 24 0x3c233122b172a052905263221321a01e616088111012f02]⟩,⟨2,0x2c775d3c01acbec6da,0x100201111000,[.raw 2 0x37fd57f 34 0x12f0207cf3a32352e2b012a1e1f03ae1d1418141703d6140a12141003cc0e08fe19]⟩,⟨2,0x9c591b5b67387ab37a,0x111100021100,[.raw 2 0x355ff5f 27 0x1370205360534192f192d012b28240221021f1819080e020d3717]⟩,⟨2,0x7f256c72637b3c354a,0x1001001211001,[.raw 2 0x1f7dd7d 35 0x13902643a19363235193401af3301963201af2f012b0129321d1e1b0a190a0d01961b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1825.length) := [(0x9595fe1b73e2570efe,3,42),(0x14a2028fc9aa3a1cf6,6,38),(0xe496907fc520c35db8,6,42),(0x57097640920d357e4a,6,43),(0x63d4f5ff88de803500,13,14),(0xf6527c3262d6ed6dc8,13,25),(0x5c17cb533ca3ae22c24,13,48),(0x3dcec05db1ecb9bf4,13,54),(0x48a1afa363f2225e32,13,57),(0x5430bd568af276fdb24,14,14),(0x52a22c009882ce264c,14,24),(0x10022ffc07d71d55548,14,25),(0x1f86fdf7d8806e9fd90,14,48),(0x2975fa044ebcbf08274,16,45),(0x1a6999b0857a2b9f742,16,50),(0xad109b34dc280005e,17,43),(0x78054be4a2642c4fb1a,17,47),(0xc564ce7eac32b24566,17,53),(0xae774f99e981c02a86,17,55),(0x250abe88f5f6ba66d00,18,50),(0x309cf4c450b3e5795c,19,25),(0x13ac581b470ee0e36c,19,29),(0xbe2af666de5d6f2fc,19,43),(0xbd7f3d9400a85e7f9c,19,47),(0x7f8ca4848a3efe88e6c,20,35),(0x585221f3e1262ff2cd2,21,29),(0x1f5fe12ca3d40bb7dda,21,39),(0x2192d1bec10b9eb621a,22,29),(0x1f3d8fd6fdff9703b9e,22,50),(0x66dd8cd64f891045818,23,35),(0xffd926565b9669c60,23,43),(0x3171cf1104c7d82dc1c,23,51),(0x14308a0eb82a817aeb8,24,25),(0x3c49781eff8d415e2,24,38),(0x384a4431b11a3921c8,25,25),(0x85e456537b58f5608,25,41),(0x186fd8cb946d8690b0,25,43),(0x12a61c2ef6d176c755a,25,53),(0x31fbbd2fe2fb79d8618,25,58),(0x40bce30df6d66ed530c,26,54),(0x4b5cfe130abf9f96758,27,29),(0x984f5be75450e873434,27,58),(0x378c0934f0e260196ba,29,29),(0x17fd2869ef46807cda,29,33),(0x18ef454e6fc60b5a8c,29,42),(0x53aea6f6623c9608f23,29,44),(0x5187e82e28b58f4d6f9,29,46),(0x54bb041654ecafbc19a,29,54),(0x13ae706f0363de4d044,30,58),(0x16c5522f0deac4ca070,32,53),(0x231559edb0a79792274,33,35),(0x1d420a5459012529d0,33,43),(0x136d0148947147a73fc,33,47),(0x66d180d82397cd459ec,33,50),(0x10966faa4da304e36f6,33,54),(0x215b8f38d42b7286d1,38,49),(0x465ed4aa4e7eec48ac,38,53),(0x2379f885338b7adc1f,38,55),(0x984f3a3c2ac5e77b8,38,57),(0x212c2b0aba9dd5f3c77,38,58),(0x3dc31c129c00e626301,39,39),(0x26622962ec43b02fe0,39,52),(0x8718834ab579f1de79,40,50),(0x1078c6eaff9d3ad6d5,40,55),(0x20fe169aac01ea1eb0,40,57),(0xa3713464f127e30f7,41,43),(0xe1f6180d31b3081776,41,47),(0x3622e434b5dbd2a5ed,41,57),(0x3bb2e5c1ab0519d14,42,43),(0x10382938e5e0595da01,42,45),(0xb8af96609af8796c04,42,47),(0x147ca73638fe4cc89f,42,55),(0x364cf0c499ef8da2fe,43,45),(0x49a81eb78cb3826bc3,43,47),(0xbfaf719e6d1ec4014d,43,48),(0x1226a7deb2b49db69e,43,57),(0x632653f6ad04b79325,43,58),(0xfea1685bb90a708aa55,45,54),(0x6aa21e6aa664c730684,46,53),(0xb5039dca6d89ba9cd6,54,55)]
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
theorem conclusion : AffineWireTree.Solves t1825 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1825

namespace W113Vega13.C08.N1826
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1826
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1826.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4b7882e188c8a5afe82c8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002013a020704]⟩,⟨2,0x1eba5f669e33a19d73410,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x13501330131060132020604]⟩,⟨2,0x2c7e48d710cf156fa042c,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x13502013301320131020608]⟩,⟨2,0x3840052dfd7de1755f21c,0x200101111000,[.raw 2 0x3fdd57f 32 0x12f027d3801af3601963301af32062b0129461d14180a1601820e0a0d02de17]⟩,⟨2,0x39967e9d58790e2b1fd1e,0x121001010011,[.raw 2 0x377ddf5 10 0x13a0201340131012d06]⟩,⟨2,0x17306d11376ca3432fa9e,0x102101011001,[.raw 2 0x37ddd7d 6 0x13102013302]⟩,⟨2,0x323aefb3c0b52c9105eda,0x110010001112,[.raw 2 0x35f7f57 27 0x13202283905361e3514341431012a021f0e1d0819061702144617]⟩,⟨2,0x11b8d9d5d4b7574b46a70,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xcc84590b9e679350856c,0x121101010001,[.raw 2 0x375ddfd 10 0x13a0134013106012d02]⟩,⟨2,0xc5e097440381f15bbcee,0x110001020111,[.raw 2 0x35fdfd5 12 0x13a01350132020608013802]⟩,⟨2,0x368e6520f986c601ac5f2,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340131012d06013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1826.length) := [(0x1147c29a8f1c39275d4b4,6,41),(0x1cb630d8b74f795493494,13,14),(0x157edc96872f89fa0112,13,38),(0x84f81251f157eac37b38,13,43),(0x558b3d089dbab24e047de,13,45),(0x502c0c030106bc4681caa,13,47),(0x2e0680888aa5d3c219204,13,57),(0x397fa1de832b69f04c6c,13,58),(0x34d998eaef4bb7d16137c,14,14),(0x1402e4a8c73b49f7c23246,14,45),(0x5723e7d37e355d50aab30,14,48),(0x1d067f24aa3f6b3b0cd12,14,54),(0x10c4716982d5d5c93b108,15,47),(0xf1bac7f5d7e926c2a18,16,43),(0x32302ee1f173963a52ece,16,47),(0x38ec369f808d082863e,16,50),(0x37d0299de1bb78485daac,18,50),(0x377739bea5fc079ebd724,19,47),(0x14b2e6ac17f2a42fdff178,20,35),(0x5be64fa8f1d0a5f63b94,20,47),(0x86791ba491f49ee5aa148,21,53),(0x449f82bbab1d54e67687e,21,54),(0x20420aff527719e034fa,22,43),(0x10a47b218e5ce45acec540,23,35),(0x19f220d3d3b4b9dc0e758,23,47),(0x1f765791ab229c4099380,24,25),(0xb17249a29cd90599ff4e,24,49),(0x382f3ade53b1c8baff13c,24,57),(0x30c724e5ef5b517eb960,25,27),(0x3553ed281442eee647688,25,29),(0x63d1be44c438054b48f0,25,42),(0x336808e71a792466bc3a,25,43),(0x2aed3fc4fb7eb9c6bc73e,25,46),(0x1e1f96810bc1accb156d6,25,54),(0x16a847c1d4d42fd1580bc,25,55),(0x7d9a0493a16ca5e0fe4e,26,54),(0x75400d5375d106d325788,27,29),(0x42cc302339da8b39be36c,27,31),(0x517c0750a90c4ba0e3be,27,39),(0xa54babbcb77866a763a0,27,48),(0x393a164b8e997f23608a2,27,49),(0x509985d5b787cfa7574f8,27,57),(0x48d823df7b56eca18226,29,43),(0x3e010c2172082d135b654,29,44),(0x48ef8f14e183655bde056,29,51),(0x63fa857bb0792e40e390c,29,55),(0x272de7836c446b9b52fea,29,58),(0x83d39a2539d695d0752,30,43),(0x4ecd1aa9ae7ecef67c42,30,53),(0x4b62365c741a0b8143b74,31,35),(0x59e2107b2c87dba7d23a8,31,50),(0x6fe3f4a93173912ac5c36,31,52),(0x1f9034b3dbb424db7312c,32,36),(0x219638ab333a4796a1ac2,32,53),(0x7e370612eaff909291dda,32,54),(0x8f9a27a1b8452004ea74e,33,47),(0x654953a738ae703865610,33,50),(0x305d90798d81463f0917e,33,54),(0x2204edc0c5b7edf7038198,35,36),(0xac03c067700fad34593b,38,49),(0x189cbb1bf91ec65be317a3,39,39),(0x2be5faa472d2336ab58bd,39,52),(0x8e9e8c963918ca6b52c,40,43),(0xee3f1752acf76d9311b1,40,45),(0x9c3e7f8ac8de976944f1,40,47),(0x71334ffae0d9e9ee2b8,41,43),(0x1212d8cb4c532499327,41,45),(0x1193a2c4d559d8bbc9c73,41,47),(0x2ed721c737a1b00be26c,41,57),(0xfcdb8a0d003c90f3e9df,42,47),(0x81cf7ca05050a3b7e901,43,44),(0x247b1254e54baccdcbf5,43,45),(0x45c37137d3306a6ff6dd,43,50),(0x47cdbb6cd74c29d9946b,43,58),(0x404e496a718c86624bd4c,44,49),(0x2d9277eae2767480d7b30e,46,48),(0x1465134879f40499cbb8e,46,57),(0x251f1654352ad3c36d3e04,50,54),(0xa3470e9a957dcbf95bfce,50,57),(0x38a4b3649412778b5c1d6,52,52),(0x57ac208aa201ff8c57d1c,53,53)]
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
theorem conclusion : AffineWireTree.Solves t1826 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1826

namespace W113Vega13.C08.N1827
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1827
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1827.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x41b96,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x13502013301320131020608]⟩,⟨2,0x2fded,0x110010001211,[.raw 2 0x35f7f75 12 0x13202013501330131020608]⟩,⟨2,0x193ca,0x200101111000,[.raw 2 0x3fdd57f 32 0x12f0250390f380a37503632333731032b1e22061d041a2216320e1e0d01b91b]⟩,⟨2,0x1bd30,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0203c233122b172a052905263221321a01e616088111]⟩,⟨2,0x319ab,0x102101011001,[.raw 2 0x37ddd7d 6 0x13102013302]⟩,⟨2,31011,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,83189,0x1010210100100,[.raw 2 0x1df77df 8 0x134020131020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1827.length) := [(1865,0,0),(1060,0,1),(1175,0,2),(2869,0,3),(3447,0,4),(1833,0,5),(1154,0,6),(1719,0,7),(920,0,8),(1269,0,9),(1758,0,10),(1945,0,11),(1746,0,12),(1203,1,1),(2347,1,2),(2591,1,3),(1085,1,4),(1971,1,5),(2132,1,6),(1829,1,7),(2030,1,8),(2523,1,9),(1924,1,10),(2743,1,11),(3062,1,12),(66472,1,29),(35195,1,52),(1127,2,2),(1688,2,3),(1568,2,4),(2117,2,5),(2231,2,6),(1789,2,7),(2248,2,8),(2418,2,9),(2182,2,10),(2175,2,11),(2428,2,12),(922,3,3),(2174,3,4),(2075,3,5),(2007,3,6),(2775,3,7),(926,3,8),(92,3,9),(2474,3,10),(2075,3,11),(956,3,12),(0x6a9ec,3,13),(0x6f01be,3,35),(8488,3,40),(0x130fc7,3,56),(1630,4,4),(1684,4,5),(1763,4,6),(2204,4,7),(1813,4,8),(1226,4,9),(1595,4,10),(1428,4,11),(1323,4,12),(1083,5,5),(2020,5,6),(2239,5,7),(2127,5,8),(2381,5,9),(2117,5,10),(1868,5,11),(1754,5,12),(917,6,6),(1397,6,7),(2742,6,8),(3349,6,9),(1827,6,10),(1954,6,11),(2742,6,12),(0xc5b3d,6,13),(0x107199,6,25),(0x163eac,6,29),(0x1ba61c,6,52),(0x27e1c5,6,53),(0x1d3728,6,54),(0xa6162,6,56),(0x2e6fb8,6,57),(1044,7,7),(1697,7,8),(2750,7,9),(2438,7,10),(1731,7,11),(1857,7,12),(1038,8,8),(2410,8,9),(2755,8,10),(2194,8,11),(2370,8,12),(429,9,9),(2963,9,10),(1852,9,11),(885,9,12),(885,10,10),(1475,10,11),(1641,10,12),(1254,11,11),(2602,11,12),(1223,12,12),(54908,13,25),(0x51b9b,13,48),(0x69b58,13,49),(50876,14,29),(0x64399,17,47),(0x24a16,18,47),(0x2b932,19,47),(0x4388d,20,47),(10627,22,43),(0x34821,23,47),(0x9dc79,23,57),(0x1e3fe,25,25),(0x4a38b,25,29),(0x656cf,25,35),(40720,25,43),(0x97206,25,45),(5114,25,51),(0xa673a,25,52),(0x12cc84,25,53),(0x18c99,25,57),(13885,29,29),(0xed6dd,29,35),(37275,29,43),(0x24e83,29,47),(0x7e980,29,49),(0x4d54c,29,50),(41780,29,55),(0x15676e,29,57),(0x9ba79,35,36),(0x4e635,35,48),(0xbb064,35,49),(48059,36,43),(0x2aeba6,36,47),(0x32288b,36,55),(0x2c502,36,57),(2935,40,43),(35443,40,45),(107,41,43),(1953,43,43),(76726,43,45),(2076,43,52),(0x20577,43,54),(3407,43,56),(74645,43,57),(0x12680b,45,53),(0x7f06e,45,54),(0x29d83b,45,57),(0x37d0a,47,47),(0x34ad2,47,48),(0xec1c7,47,49),(0x78f75,47,53),(0x6b593,47,54),(0x29e4f,48,57),(0x71ba8,49,49),(0x92fd7,49,50),(0x469f6,49,56),(0xa7a19,50,52),(2179,50,54),(38644,52,55),(0x231429,53,55),(0x49612,53,57),(0x17c887,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(97,![15,-18,-6,0,-17,24,-3,20,8,9,12,-20,-40]),(58525,![2,-1,1,-1,-2,-2,4,3,-1,-4,-1,2,0]),(374,![24,-8,13,-10,-24,-16,39,28,-10,-40,-13,21,-4]),(796,![16,12,7,-3,-19,7,-3,26,35,-9,-20,-25,-40]),(795,![29,21,8,-11,-33,3,1,-20,-12,-26,-35,40,11]),(404,![6,10,-1,2,-3,-13,6,-19,-14,-19,-12,30,40]),(494,![29,2,-13,40,7,0,-23,19,-29,-24,-1,1,-16]),(864,![2,-13,0,31,4,-6,-18,-9,10,40,-19,-4,18])]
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
theorem conclusion : AffineWireTree.Solves t1827 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1827

namespace W113Vega13.C08.N1828
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1828
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1828.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x41e62fbd99ed678a2556,0x1000100111200,[.raw 2 0x1fdf57f 12 0x13002013801330131020708]⟩,⟨2,0x92e251029fbc7b1f13a,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13301310130060138020704]⟩,⟨2,0x14fd0e6dae52f6ac5208,0x110001000112,[.raw 2 0x35fdfd7 25 0x13802193619321931022b012901280a190a180a1714144b15]⟩,⟨2,0x4ece3e3b144d3af3908,0x110001001211,[.raw 2 0x35fdf75 36 0x1380131012d060196354b334b2e032b0229012632253c1b1e190182180a0e140d039019]⟩,⟨2,0x9c51d9c0b6e89123f8c,0x102101011001,[.raw 2 0x37ddd7d 6 0x13102013302]⟩,⟨2,0x291e3005294dcb1f284,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x570704ccf647ef062a4,0x101101012001,[.raw 2 0x375ddfd 6 0x13102012d02]⟩,⟨2,0x10ba9210a59800f440ba,0x101101011002,[.raw 2 0x375dd7f 11 0x13102192d012b012a1907]⟩,⟨2,0x4de4e88fabe138c1e1a,0x1010110201100,[.raw 2 0x1dd7f5f 35 0x1340131012d0623381e3619331e32052e412c012b0a230a22101d021a1c19020e4b1b]⟩,⟨2,0x610ef5538b59dd5eed6,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x95f2f66da07c0c780a8,0x1010210100100,[.raw 2 0x1df77df 8 0x134020131020104]⟩,⟨2,0x2dbb16d22b2c796fff2,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0203c233122b172a052905263221321a01e616088111]⟩,⟨2,0x4367b7858affce0b0d6,0x101201011011,[.raw 2 0x377dd75 8 0x131020104013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1828.length) := [(0x14deff0a2d59d3a7f510,3,43),(0x815a15398b3139e4c76,7,40),(0x7c71b9e0f5db10b09c3e,12,55),(0xd14a9e88deecc0ef0b8,13,13),(0xc6189e68f0ccc0849e0,13,18),(0x5bc726ec6c8b8b03eda,13,43),(0xdd460744fba2a85bc5b4,13,45),(0x2bef72b23d9d3708eede,13,47),(0x102035d18900987ccb72,13,48),(0xf37efa68606c1fc5438,13,49),(0x3437205dee4661d32622,13,54),(0x162a7a7cdf74c1da4ad8,14,25),(0xe34264273c34192c48,15,25),(0xa604d62be087dd18a766,16,47),(0x28d59f81016cf5e9109c,18,25),(0x2f0de6fcf0df90030e90,19,47),(0x1aaea475db02a40f32a4,20,24),(0x148ef904709b9898aacc,20,25),(0x22621b5ed32da34df74,20,43),(0x38ae11eedd40a9c504f0,20,47),(0x4d84420b9b37b7bc29fc,20,50),(0x26b55b7e19a3bf7259b6,20,51),(0xf5a84b494ca22dec35c,22,56),(0x90545c72bc865c90b6ba,23,47),(0x4baeba6b9a307d4475d8,23,50),(0x700cf0394d0f1b32ca58,23,51),(0xeaea41e2dba1a53a15c,23,55),(0xc587f3494e7f183d840,24,25),(0x103d6a74bcbc5feac7fc,24,29),(0x30936a5417baf7265650,24,36),(0x8e0efd0d877b236978,24,40),(0x2dbc9d5d062bd74b18e,24,43),(0xa3e584a8964f8b37a1e,24,47),(0xb7d9ae0ab64b2285638,24,53),(0x395453927ebe6441b904,25,29),(0x6161ea81661c86424e,25,40),(0x90a67b6c93095799d0,25,41),(0x1704119ff5fad244f72,25,42),(0x16d12f470c5d4b8d08c,25,43),(0x46a5d70c658b0fc6f6a4,25,53),(0x1e3cd5ea01a05738cd72,25,54),(0x3aad5f25da38f8ae3008,26,45),(0x4e9f1363931f4042823e,26,54),(0x9cf4bea62011ee47a06,27,52),(0x1482c63dececfe19e5b0,29,31),(0x11fbb860e12d06ea04bc,29,32),(0x44cc79532814fa8fffa6,29,39),(0x1f6d0eb2e71d7181ec0,29,43),(0xa4a47d320a0e81fefe6,29,47),(0x390aec9e04091f6bc484,29,49),(0x7ac8743a9b3897b03b66,29,55),(0x55f851583fe3d62ae846,31,47),(0x268d229e37505e3b1154,31,50),(0x67e609ddb68138ed8d5c,36,50),(0x213ef0183a5be1a3fd,38,40),(0x671ff8a019bdd58cf83,38,54),(0x1c1578d022f48e38f4ad,39,39),(0x6f7739dd8ad0688e500,40,49),(0x4a70799ca6a3653b76,40,56),(0x381e56e2e64769dda7d,41,56),(0x576c3a86fbd83bfa3e0,42,50),(0xacf8f2922843afd8545,42,56),(0x747d2000deb2e999cf,43,43),(0x5f8c13415cd5ac56e31,43,45),(0x9f25f6984661504853e,43,47),(0x2ba958a00d39a0e368e,43,48),(0x6e83425b7a374fe5f11,43,54),(0x9c408f658c82b908e80b,45,45),(0xc8981644575d319d0c78,45,53),(0xbf28a8228806f4b833b0,45,55),(0x17f47ee01e8f024e6281d,47,48),(0x126902da4ac513eb0b2e,47,53),(0xa9c96a2498e18ba5583b,48,55),(0x7c764f5bad3d79cc9fff,50,54),(0x2f8a9c53c13be912fae9,50,56),(0x7f139a43261c2ef7aea,51,52),(0x3dabfb97f90bb7d342d8,52,52),(0xb69792b7bfd620daf062,54,55),(0xdecda9e697b36f0cdd7d,54,56)]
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
theorem conclusion : AffineWireTree.Solves t1828 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1828

namespace W113Vega13.C08.N1829
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1829
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1829.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x8e428,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1350201320209020606]⟩,⟨2,33862,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x1350209040132020604]⟩,⟨2,86538,0x100100211100,[.raw 2 0x37dfd5f 10 0x12e020137020a020906]⟩,⟨2,27276,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0203c233122b172a052905263221321a01e616088111]⟩,⟨2,0x3b320,0x111101011002,[.raw 2 0x355dd7f 14 0x131020a04013701350132020908]⟩,⟨2,27165,0x1011010200111,[.raw 2 0x1d77fd5 24 0x3c233122b172a052905263221321a01e616088111012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1829.length) := [(4923,0,0),(9658,0,1),(8131,0,2),(9257,0,3),(10085,0,4),(9713,0,5),(9553,0,6),(9375,0,7),(8238,0,8),(9479,0,9),(8945,0,10),(8701,0,11),(9935,0,12),(4833,1,1),(8915,1,2),(9409,1,3),(9525,1,4),(9445,1,5),(9303,1,6),(9411,1,7),(9032,1,8),(9397,1,9),(9241,1,10),(8977,1,11),(9091,1,12),(0x3e142,1,51),(5371,2,2),(9940,2,3),(8593,2,4),(8198,2,5),(8342,2,6),(8633,2,7),(10630,2,8),(8747,2,9),(10838,2,10),(10520,2,11),(9246,2,12),(4410,3,3),(8937,3,4),(9290,3,5),(9284,3,6),(9819,3,7),(9822,3,8),(9129,3,9),(8618,3,10),(9608,3,11),(8422,3,12),(0x25b2d,3,52),(4684,4,4),(10242,4,5),(10074,4,6),(10062,4,7),(8624,4,8),(9830,4,9),(8077,4,10),(8377,4,11),(8900,4,12),(4885,5,5),(9494,5,6),(9315,5,7),(8325,5,8),(9466,5,9),(8874,5,10),(8696,5,11),(9972,5,12),(4738,6,6),(8996,6,7),(8487,6,8),(9366,6,9),(9220,6,10),(8948,6,11),(10240,6,12),(20958,6,40),(0x40f5da,6,52),(0x618b2c,6,54),(0x5394d8,6,55),(4479,7,7),(8805,7,8),(9288,7,9),(9746,7,10),(9040,7,11),(9871,7,12),(0x44e41,7,29),(5240,8,8),(8826,8,9),(10568,8,10),(10436,8,11),(9197,8,12),(4658,9,9),(9015,9,10),(9115,9,11),(9726,9,12),(4485,10,10),(10072,10,11),(8106,10,12),(0x297893,10,50),(4987,11,11),(8742,11,12),(4351,12,12),(35363,13,43),(0xa2100,13,47),(0x46f7d,13,51),(0x5bd8d,13,53),(3501,13,54),(44453,13,55),(0xb4ece,14,51),(64406,14,54),(0x3c796,14,55),(0x4c3e3,16,47),(0x32ae3,18,47),(0x605c0,19,47),(0x438fe,20,47),(67581,20,50),(0x6e810,20,51),(0x1c822,21,29),(42672,23,29),(19889,24,24),(66307,24,25),(5876,24,29),(12562,24,38),(74509,24,39),(68468,24,43),(60742,24,45),(0xd752a,24,47),(0x8c53e,24,51),(0x98c2c,24,52),(0x35d11,25,29),(77092,27,29),(0x2672b,27,49),(55839,28,50),(49424,29,31),(0x2f394,29,32),(20257,29,38),(0xb6717,29,39),(71754,29,43),(0x6c394,29,52),(0x4c5d7,29,55),(70870,31,50),(2725,32,40),(0x33953,32,52),(0x44334e,36,47),(0x88ffc,36,51),(0x398b9,37,50),(26653,38,54),(71718,38,55),(0x2ba6c,39,39),(0x6d0a9,39,45),(44433,40,45),(1397,41,47),(1005,43,43),(88689,43,45),(838,43,47),(20153,43,52),(88115,43,53),(0x2acee,43,54),(0x28b3d,43,55),(0x706ee,44,55),(0x231b2,45,52),(0xc36c3,47,48),(0x18ffda,47,53),(0xb4dae,47,54),(0x1097c7,48,51),(0xb3ad0,49,50),(0x3391e,50,50),(0x1bf23c,50,52),(0x26ab47,50,54),(0x2a8cff,50,55),(0x20350a,51,53),(0x2682c8,51,54),(0x3ba667,51,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(44461,![2,-4,-1,0,-2,2,2,1,1,0,4,-3,-3]),(329,![4,2,21,-37,-20,4,14,24,13,-3,-40,9,-26]),(43953,![0,1,-2,0,3,0,-1,4,1,-1,0,-2,-1]),(734,![21,-16,-38,-31,17,21,37,-5,-37,12,-30,-21,40]),(1281,![16,-5,12,0,-28,16,19,14,14,17,-11,-19,-40]),(586,![23,14,-40,3,28,23,9,10,-33,10,-21,-29,5])]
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
theorem conclusion : AffineWireTree.Solves t1829 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1829

namespace W113Vega13.C08.N1831
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1831.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,79586,0x1001100110200,[.raw 2 0x1f5f5ff 10 0x1350209040132020604]⟩,⟨2,0x47ec5,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0203c233122b172a052905263221321a01e616088111]⟩,⟨2,12003,0x110011001211,[.raw 2 0x35f5f75 10 0x1320206040135020904]⟩,⟨2,0x48de1,0x1000100121100,[.raw 2 0x1fdf75f 28 0x130027d3619334b32192f322e4b2c012b012932231e1b460d029317]⟩,⟨2,84450,0x101101011002,[.raw 2 0x375dd7f 11 0x13102192d012b012a1907]⟩,⟨2,0x1dcfa,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,19626,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,89166,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1831.length) := [(12113,0,0),(23393,0,1),(23165,0,2),(22649,0,3),(23383,0,4),(23727,0,5),(23599,0,6),(23232,0,7),(22439,0,8),(22968,0,9),(22532,0,10),(23462,0,11),(23354,0,12),(11680,1,1),(23312,1,2),(23084,1,3),(23226,1,4),(23184,1,5),(23476,1,6),(23411,1,7),(23223,1,8),(23168,1,9),(23186,1,10),(23383,1,11),(23445,1,12),(40459,1,20),(0x4329b,1,29),(0x83ba6,1,36),(0x5a13b,1,48),(0x3d961,1,52),(21632,1,55),(11618,2,2),(23639,2,3),(23400,2,4),(23318,2,5),(23004,2,6),(23167,2,7),(23400,2,8),(23511,2,9),(23559,2,10),(23135,2,11),(23084,2,12),(11468,3,3),(22805,3,4),(22539,3,5),(24020,3,6),(23856,3,7),(24301,3,8),(23062,3,9),(23417,3,10),(23601,3,11),(23683,3,12),(0x6ed8d,3,24),(0xfdafc,3,46),(0x1ec809,3,50),(0x2df69,3,51),(11576,4,4),(23050,4,5),(23890,4,6),(23507,4,7),(23344,4,8),(22919,4,9),(22943,4,10),(23633,4,11),(23659,4,12),(11633,5,5),(24050,5,6),(23638,5,7),(23220,5,8),(22809,5,9),(22642,5,10),(23632,5,11),(23431,5,12),(11146,6,6),(22645,6,7),(22490,6,8),(23755,6,9),(23509,6,10),(22853,6,11),(22947,6,12),(11473,7,7),(23116,7,8),(23692,7,9),(23650,7,10),(22998,7,11),(22943,7,12),(0x1bea9e,7,49),(11977,8,8),(24001,8,9),(24234,8,10),(22850,8,11),(22920,8,12),(11597,9,9),(23388,9,10),(23472,9,11),(23394,9,12),(11875,10,10),(23366,10,11),(23428,10,12),(11557,11,11),(23216,11,12),(0x35fa4,11,45),(11639,12,12),(0x9c622,12,13),(10789,12,43),(0x30da52,12,50),(0x1d6cc,13,25),(0x1fbd8,13,55),(92070,14,29),(74443,14,45),(0x1c62b0,14,47),(0x25540,15,49),(0x43415,16,47),(5658,17,47),(0x82b1b,17,49),(0x8a809,17,53),(61360,18,53),(0x528ea,18,54),(36540,19,53),(0x2e43d,20,47),(0x6416f,20,53),(0x57cb4,20,54),(0xa6913,21,53),(63372,22,24),(0x2215c,22,50),(71652,23,50),(46,24,25),(88623,24,29),(0xaf6f0,24,36),(0x29a0f,24,45),(35845,25,35),(51435,25,49),(6361,25,51),(0x4f938,27,45),(0x1b481,29,31),(37273,29,45),(0xf650d,29,47),(0x5d43f,29,50),(15901,29,53),(0xc1ddf,29,54),(42573,29,55),(2902,30,49),(0x30f9f,31,47),(35843,35,43),(0x1fd435,35,49),(0x1002fb,35,55),(0x35dce7,36,47),(0x3c2950,36,50),(0x206b26,36,53),(52644,36,54),(20849,38,47),(34471,42,49),(10101,42,53),(37576,42,54),(22077,43,55),(0x5a788,44,48),(0x1583c6,44,55),(0x34ce5,45,50),(0x2453ed,45,51),(0xde399,45,55),(0x807d9,46,48),(0xb288b,46,55),(0x238c3e,47,47),(0x2dcb6,47,53),(0x8a573,47,55),(0x70f7d,50,52),(25602,50,55),(0x8e6fa,52,54),(70914,53,53),(0x13c1ab,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(66516,![1,-1,1,-1,-2,2,0,1,2,1,-1,-1,-4]),(377,![13,-12,8,-13,-24,25,-4,13,18,11,-9,-15,-40]),(1243,![4,7,-10,32,20,24,-40,-25,-23,20,15,-18,-16]),(325,![38,5,-10,-22,9,21,9,-6,-40,-16,-31,6,3])]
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
theorem conclusion : AffineWireTree.Solves t1831 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1831

namespace W113Vega13.C08.N1833
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1833.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6f692dfbbf5e7da3794,0x210010000111,[.raw 2 0x3df7fd5 8 0x13802012c020c04]⟩,⟨2,0x7a54fb74cd0290a3e4,0x110010001211,[.raw 2 0x35f7f75 12 0x13202013501330131020608]⟩,⟨2,0x297faa43d319a519004,0x100100121100,[.raw 2 0x37df75f 8 0x12e020136020c04]⟩,⟨2,0x554b23fd959f446af6e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3edbc48c9f96a8c57d4,0x101101011002,[.raw 2 0x375dd7f 11 0x13102192d012b012a1907]⟩,⟨2,0x2a81ab6bd7e21febb80,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13301310130060138020604]⟩,⟨2,0x21bbec587bb73971064,0x200101111000,[.raw 2 0x3fdd57f 12 0x12f02013801330131020c08]⟩,⟨2,0x173bf19fbe6133a2fc6,0x1210010000111,[.raw 2 0x1df7fd5 8 0x138020c04012c02]⟩,⟨2,0x8e5199cbf24ab41aea,0x110011001211,[.raw 2 0x35f5f75 12 0x13202060401350133013106]⟩,⟨2,0x243eb04a3c3dafd0ddc,0x1000100111200,[.raw 2 0x1fdf57f 23 0x1300205380537053605310a23021e021b0218040e1413]⟩,⟨2,0x182f3e698b89de63c08,0x1010110200100,[.raw 2 0x1dd7fdf 10 0x1340201310223020106]⟩,⟨2,0x6ed4355c62d3d1684e8,0x1000100121100,[.raw 2 0x1fdf75f 28 0x130027d387d367d2c012b0126141e0a1d0a1c0a1b141a500d02c517]⟩,⟨2,0x191ef9d7eb3d77583e6,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x2c12bc7188bb37c73c0,0x1010210100100,[.raw 2 0x1df77df 8 0x134020131020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1833.length) := [(0x482c31f5f7dca6716bc,1,26),(0xf25396f9670c683b580,1,29),(0x449e86584ec3f4956c8,1,33),(0x58a706475e7942324da,1,48),(0x1ec6f8139d8bdb737df0,3,13),(0x262006ea01c0e5c9f7a,3,43),(0x91d180951bd45710408,12,13),(0x4e11ad05611ee19b078,13,29),(0x10e24aa65a60568227c,13,43),(0xd12db74fe960a67db94,13,45),(0x9d40b98ad428a38b8e0,14,14),(0x16a70ee43316a442df8,14,25),(0x4ef3899198154b43e8,14,36),(0xb5333a4c7dd5a300f62,14,47),(0xea27dd7f78a469f5b4,14,53),(0x1c8621ef7788aaf04de0,16,45),(0xcf4a84784eae7168c6,16,48),(0xaa77f2706e0c3bfa9c0,17,48),(0x139edb200c9399ca9d88,17,53),(0x17286509c2bc7d29248,18,25),(0x1efb848565ac0803c9e,19,45),(0x2102ef91f931f70326a,19,47),(0x1e235789f3c8a0a4a04,19,48),(0x49c955ec5cceabaa3da,19,55),(0x20a6548772f3cb7ae48,20,24),(0x8ed9422406f235102,20,43),(0x108bb2648ae9e7cb8932,20,47),(0x12a451b326c7375ad544,20,48),(0x1174e109e4dda0ad506,20,53),(0x23edc67ad625dc61d96c,20,54),(0x196ce8f5bb7b6d8e10b2,20,55),(0x1d83bbf8251f77ddb24,22,24),(0x105ea2e03bd23708421a,23,47),(0xbc5a1a0b18298f810c6,23,56),(0x12499d28d7242401f68,24,29),(0x164f1db82c9bb21966c0,24,36),(0x31941f8c59c41f40138,24,39),(0x1a282ffea60a20d6a510,24,45),(0x5cb517bdc0406519e68,24,47),(0x4b573d9e09aa3966d1c,25,25),(0x2378702e430aa57f92c,25,29),(0x1366ff8f5ba257a4d2,25,38),(0x466a79b79f5f058cc0,25,40),(0x1fae33522999e60296,25,42),(0x61d9d6f8c63fb3e3dc,25,43),(0x235ca89e21563a00e6,25,44),(0x35f4f8b156b497bd354,25,55),(0x6ed06770f6fc3a9e198,26,49),(0xd7ab9839783696e930,27,31),(0xa3441f191f3af5997a4,27,36),(0xb213184cc7c0dd23bb4,28,49),(0x26f4c9455617ee00b00,29,31),(0xf7430fff1ccec825a64,29,47),(0x1a458492b44c1d7f0d2,29,49),(0x5779dd8fb7bd099f67a,29,50),(0x5ef757e15186967118a,29,54),(0x33e39cef6373a4e1432,30,53),(0x5da54f0feee9e76b2ac,31,36),(0x3ca718c2d3ea205adf0,31,47),(0x3cb5b715fa7518351d2,31,56),(0x2689fc4b0e48827c18e,32,49),(0x212081b68ff4f2e12c38,33,47),(0x279d39fb16fbae1fe72,33,49),(0xf95c126afa13d3486c,34,43),(0x63f385a3a8786043b0,36,38),(0x64d25817269424b486e4,36,56),(0xe7f46a36c3e3653d29,38,49),(0x30aef3dfe809edb8,40,43),(0x3483903eaca00bea1d,40,54),(0x113bbd70ffe552882e0,41,47),(0x201ee2ed7889d9eb79a,42,47),(0x724026d602f2eee08b,43,45),(0x4ae283504c0a926560,43,47),(0xb5ef7d53581f1131c,43,50),(0x9e3d79f9f7ce688ad9e,44,48),(0x5c104e55627cf91822f,52,52),(0x32a0703a3865880d3ec0,52,54),(0x12d2c548b3fc019f61dc,52,56)]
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
theorem conclusion : AffineWireTree.Solves t1833 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1833

namespace W113Vega13.C08.N1834
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1834
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1834.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,33620,0x110010002111,[.raw 2 0x35f7fd5 6 0x13202013802]⟩,⟨2,50623,0x110010001112,[.raw 2 0x35f7f57 11 0x132021938012b012a1907]⟩,⟨2,17046,0x100100121100,[.raw 2 0x37df75f 8 0x12e020136020c04]⟩,⟨2,6558,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13802013202]⟩,⟨2,88639,0x102101011001,[.raw 2 0x37ddd7d 6 0x13102013302]⟩,⟨2,0x2c999,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x21cdf,0x1000100111200,[.raw 2 0x1fdf57f 21 0x13002053705360532052f0a23041b0218040e1411]⟩,⟨2,33042,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x1c862,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0203c233122b172a052905263221321a01e616088111]⟩,⟨2,0x4305a,0x1000100121100,[.raw 2 0x1fdf75f 28 0x130027d3619334b32192f322e4b2c012b012932231e1b460d029317]⟩,⟨2,15059,0x1010210100100,[.raw 2 0x1df77df 8 0x134020131020104]⟩,⟨2,42914,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1834.length) := [(16596,0,0),(32591,0,1),(33422,0,2),(32916,0,3),(32384,0,4),(30840,0,5),(31677,0,6),(31500,0,7),(31855,0,8),(31533,0,9),(31059,0,10),(33177,0,11),(31820,0,12),(16155,1,1),(31602,1,2),(32226,1,3),(32659,1,4),(31562,1,5),(32018,1,6),(32726,1,7),(32206,1,8),(31874,1,9),(32354,1,10),(32142,1,11),(31642,1,12),(53901,1,29),(16198,2,2),(31490,2,3),(32114,2,4),(32588,2,5),(32820,2,6),(31670,2,7),(30085,2,8),(31741,2,9),(30728,2,10),(33557,2,11),(33343,2,12),(15987,3,3),(32796,3,4),(30900,3,5),(32306,3,6),(32968,3,7),(32246,3,8),(31154,3,9),(32482,3,10),(32697,3,11),(31823,3,12),(0x1fd785,3,53),(16353,4,4),(30972,4,5),(31528,4,6),(32550,4,7),(32942,4,8),(31751,4,9),(32475,4,10),(31994,4,11),(31152,4,12),(16161,5,5),(33556,5,6),(31667,5,7),(33039,5,8),(31988,5,9),(32772,5,10),(32293,5,11),(33702,5,12),(15951,6,6),(31268,6,7),(31547,6,8),(33051,6,9),(31520,6,10),(31824,6,11),(32548,6,12),(16372,7,7),(33623,7,8),(32633,7,9),(33209,7,10),(30874,7,11),(30649,7,12),(16141,8,8),(32628,8,9),(33283,8,10),(30744,8,11),(30955,8,12),(0x47bdd0,8,47),(15703,9,9),(32952,9,10),(32299,9,11),(32851,9,12),(16837,10,10),(30358,10,11),(30993,10,12),(16591,11,11),(32560,11,12),(0x302b5,11,56),(16780,12,12),(0xf3fba,12,13),(0x1c8b1,12,43),(0x63ab90,12,47),(0x41939d,12,50),(0x92294,12,54),(16325,13,25),(0x2c698,13,56),(0x14af21,14,36),(0x6a396,14,49),(11768,16,43),(0x3eae6,16,47),(0x3ac65,16,55),(0x1dde6,17,47),(74702,18,24),(0x16183a,20,50),(0x3e55f,20,53),(19467,22,24),(0x28a67,22,53),(0x1bce58,24,36),(0xbe1ca,24,45),(0x213f9,24,53),(0x8ace5,24,56),(0x2405a,25,29),(8309,25,40),(2989,25,43),(22961,29,29),(63757,29,31),(0xd611b,29,36),(0x83a1f,29,45),(0x6b3c1,29,47),(19578,29,54),(12992,29,56),(42020,31,47),(72607,34,43),(0x800ce,34,50),(0x20a63e,34,54),(0x95972,34,55),(0x1b161c,35,49),(0x413989,36,47),(26905,36,51),(0x17f478,36,54),(0x12c785,36,55),(9597,38,47),(31862,38,49),(0x37b33,39,52),(20306,40,50),(8003,42,52),(29448,42,53),(55854,43,49),(75785,47,47),(0x193e9,47,48),(0x4d9445,47,49),(0x43cb1,47,52),(0xbede7,47,56),(0x2fc44,48,50),(0x117193,48,53),(0x2f25b4,49,50),(0x4d04b,49,52),(0xcd179,49,53),(0xb1da7,49,54),(0xa1e9f,49,55),(0x7b9c4,50,53),(0x67c25,50,56),(0x375e59,51,56),(11237,52,52),(0x367b6,52,53),(0x5f1e8,52,55),(0x4627e,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(592,![11,4,17,-37,-20,13,12,27,19,1,-37,-4,-40]),(26710,![2,-1,4,-1,-2,1,1,-3,-3,0,-4,3,3]),(580,![16,-10,36,-8,-16,9,14,-34,-35,-4,-40,34,35]),(12,![0,8,8,32,4,39,-36,-17,-19,40,-20,-25,-24]),(523,![22,-10,-40,-16,17,23,5,24,-39,-3,-3,3,3]),(207,![38,14,6,23,25,-40,-19,5,-8,-17,-17,19,-27]),(10040,![16,-11,-14,-5,9,-19,18,-13,13,40,-9,-4,4])]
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
theorem conclusion : AffineWireTree.Solves t1834 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1834

namespace W113Vega13.C08.N1840
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1840
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1840.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3a89890f9b85bd67f74480,0x2001100111000,[.raw 2 0x3f5f57f 25 0x13a0205360534192f192d012b28240221021f0219200e3715]⟩,⟨2,0xe6087dde1d689192e4800,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13a020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x3078431f77c89f621c6680,0x1000100211100,[.raw 2 0x1fdfd5f 15 0x1300219351933192f012b012a190b]⟩,⟨2,0x4d68ee89250db94fb7b380,0x200101111000,[.raw 2 0x3fdd57f 23 0x12f02193a193619333232012b012a0a1d0a181e0e4b13]⟩,⟨2,0xe6f219d5bb259e61c5680,0x2110011000111,[.raw 2 0x35f5fd5 25 0x5360534192f192d012b28240221021f0219200e3715013a02]⟩,⟨2,0x1e859ece9b7bc83bd580,0x1001210101100,[.raw 2 0x1f7775f 25 0x1390201962f01962d062b012902ac240a21781d3c0e02c511]⟩,⟨2,0x32aed47d63fedcf067300,0x210010001111,[.raw 2 0x3df7f55 19 0x132020a3a05340a2f052e021d0219060e0a0f]⟩,⟨2,0x71d1482875f244c278a00,0x110211000111,[.raw 2 0x35f5fd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013a02]⟩,⟨2,0x2bd38008438529dd4c6380,0x110201010011,[.raw 2 0x35fddf5 25 0x1962f01962d062b012902ac240a21781d3c0e02c511013902]⟩,⟨2,0x663019446667e9eb82e00,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13802012f02]⟩,⟨2,0x8f02df319569ace2bcf80,0x1211010000111,[.raw 2 0x1d77fd5 23 0x193a193619333232012b012a0a1d0a181e0e4b13012f02]⟩,⟨2,0xf2a1974815616749a5c80,0x1101001210001,[.raw 2 0x177ddfd 34 0x5ee3a193605ee2f202b102a012606d2230a1d0a1914120a1103d60e06d219012702]⟩,⟨2,0x9756e574f42d70353b780,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x8d473bd37852fabea5100,0x1010010102110,[.raw 2 0x1df77d7 6 0x12d02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1840.length) := [(0xc2ebda83cb65333d75900,6,41),(0x1894f566e76ffab8ef6500,13,14),(0x10fca72be401af6323400,13,17),(0xcb1856f9f1857b3685900,13,26),(0x262b98d2fcf551ec9d1a00,13,33),(0x46d2040108ae98015907e,13,43),(0x2ac58ba3834ed0ed0edd00,13,53),(0x1b83c87b60d9e9ea8a4200,13,56),(0x7437273634bc605d196100,14,14),(0x5b7f216aca3ae2c78f000,14,25),(0xa086b016586a05bff440,14,43),(0x941e873791a321b0ada2,16,43),(0x7f04c589a737d728dcf580,16,45),(0x511b0c7168ea59b9764800,16,53),(0x18c4cb265f0bcf75165c00,16,58),(0x23510f41dcbbded9c72200,17,54),(0x8602fa0cefe1002696f1e,18,43),(0x38af02e9f847fa88076600,18,47),(0x314bec13593a238249ee80,19,45),(0x1434428b513b2ce4b3e800,20,29),(0x21d92c5d5b8aceb63603e,20,43),(0x5a4ce8ced4ac2650f9000,21,25),(0xab793ee1b375dbdacba00,21,29),(0x279cda2a0eb052b4220e0,22,43),(0x119397ce8ae609339bcb80,22,45),(0x48210970364d6ca357000,23,29),(0x1ef3d85d935500648e022,23,43),(0xfe2eb89ef10d482d8a900,23,47),(0x150532092d22ab6a98ca00,23,50),(0x5d7a9d716851e6d5479480,23,51),(0x1371adba8e9eeb1c0b3700,24,27),(0x37219e841c10006d4b180,24,41),(0x2516fc93da6b67e85ae080,24,52),(0x2c3abdd24c31bc593f400,25,25),(0x5059be1b400abaf6ad000,25,26),(0xfa7edd59cdd0dd5041f00,25,29),(0xbbe9b8c587021d0ae2200,25,33),(0xc753f97c1393f2197a00,25,38),(0x3c2a2deffb16ff98dc5e,26,43),(0x1cb387d2315afa152fb00,26,47),(0x4a626c4414080061f2a280,26,54),(0x27e36c1bfb2162b7d8be80,27,39),(0xcec06f495c10cd65fa180,27,52),(0x185c5d77bd25368b609800,29,33),(0xb650865aab7966afdf980,29,42),(0x2dfb7ae09efc97fc23500,30,31),(0x4cf473beff8797376473e,30,43),(0x516db22935c7d0652a80,31,39),(0x421a4b1bc049c2af6723e,31,43),(0x126ba841ea16866fe45080,31,47),(0x4c9a3bb6ddf97e779a000,31,53),(0x21b6dec33976b90007ab00,32,36),(0x1970e513f77a113aa5100,32,54),(0x10c26fef299c08b8c3a600,33,35),(0xb49baecd9ed3adf8198800,33,47),(0x9522399b081ce9b86d1e80,33,50),(0xac263bc60517d63515480,33,54),(0x927d1af8f4194f2979c80,38,47),(0x891e4c7ade4143fbcd00,38,50),(0xd4ceff2f7fbe3b1a36f40,38,57),(0x8294bc06a9b019618b6b00,39,39),(0x1a820aab75102149c39280,39,52),(0xb9a7ebe9f409ac06e63,40,43),(0xa19dd6b6fc5dac765880,40,47),(0xba28906ce21fa622be00,40,48),(0x4a44c7e15dfea52c8f3c0,40,50),(0xbea544ea9409f2560130,41,43),(0x11016760503c0ccad33000,41,47),(0x1acf22f6eb1f400b19240,41,49),(0xa258cc057ca5848ffa5c0,41,53),(0x2144675b872825b795d80,41,58),(0xe8ff731754eef161a0500,42,45),(0x1afd1a523b02def1627b80,42,47),(0x3e081d69e60810232280,42,53),(0xe099181e0dd06d4b1e95,43,53),(0x29171f4be3eb43e9448340,48,53),(0x29631e0d4173d5954d1ac0,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1840 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1840

namespace W113Vega13.C08.N1841
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1841
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1841.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xc11bc17a8b597422412,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1330131013006013a02]⟩,⟨2,0xbfd24a82bb1d810dde,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13002013a0133013106]⟩,⟨2,0x2040c477bb4244f61c18,0x1000100121100,[.raw 2 0x1fdf75f 27 0x13002193a193519331932192f012b0126141d0a190a180a0d4b17]⟩,⟨2,0x3343db6000321a365fc,0x110011000211,[.raw 2 0x35f5ff5 10 0x13a0201330131013006]⟩,⟨2,0xec3a57084e45ffcad7c,0x200101111000,[.raw 2 0x3fdd57f 30 0x12f027d3901af3601963301af32062b012a461d14180a16018c0e02de15]⟩,⟨2,0xfb0c7991da8c3629cc4,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0203c233122b172a052905263221321a01e616088111]⟩,⟨2,0x1759588ae11f7e04231a,0x210011000111,[.raw 2 0x3df5fd5 10 0x13a0201360133013106]⟩,⟨2,0x5deb6a851b06ed96260,0x1001210101100,[.raw 2 0x1f7775f 27 0x13902053a0536192f192d012b3c240221181d0215080e020d4117]⟩,⟨2,0x71ff64e3700a2499f04,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xf343195b7752932e1e0,0x110201010011,[.raw 2 0x35fddf5 27 0x53a0536192f192d012b3c240221181d0215080e020d4117013902]⟩,⟨2,0x1bd826db2c78bb01260,0x1211010000111,[.raw 2 0x1d77fd5 30 0x7d3901af3601963301af32062b012a461d14180a16018c0e02de15012f02]⟩,⟨2,0x952f89b82d9b203b4a8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x5c3d05834c8042475aa,0x1010210100100,[.raw 2 0x1df77df 8 0x134020131020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1841.length) := [(0x802d4ad97c651215c0a,13,45),(0xc24613d1e028abb86c6,13,56),(0x10e400d2401f7f977ccc,14,45),(0x72e9b35b836f41ce55a,15,45),(0x6a2fda15b672836a4ba,16,45),(0x61d9c9e05ef3c4bc456,16,53),(0x53e4335c7c44c336726,17,54),(0x204be4b3092d2907e2b2,17,55),(0xf488cc263bdd60cdba6,18,45),(0x11166a279c953c30dd8e,20,53),(0xeb15915ddb8952aed10,21,29),(0x40c4e738af5c4098474,22,29),(0x1e2c617d8f99dc838fe,23,43),(0xd835b82fbdba4e27a9e,23,51),(0x3a400e720479bb74228,24,45),(0x28d0c022482e637163e8,24,52),(0x35884b8a45e3d835f94,24,53),(0x1e8af1c5f5d510ae8670,24,57),(0x2a7c92f4e745b5ffd3c,25,25),(0x321efc773cf1df307dc,25,29),(0x16533c07c5e983c91f0,25,52),(0x6a376f64422e46ff916,25,54),(0xd27720cdd829d18da2a,25,55),(0x6ba63f2629bb3316aa,26,43),(0x172cd7d888f94b33d49a,26,45),(0x34639b89f824b4c0f7f4,26,54),(0x8251e94362d8328f624,26,56),(0xd0e09f3444d7adc248,27,43),(0x855dd88530bbd260f36,27,47),(0x7f306b1f92b5babcdda,28,55),(0xb7533900d2623b20b34,29,31),(0x1341b1ed2886721b5520,29,39),(0x4f959b00909d0060d2,29,42),(0x1359d9113589a9db585c,29,47),(0x162cb9bb15524ea938a6,29,49),(0x23033d1f26fd7f98c882,29,55),(0x2bb73778e5cf85f41a,31,43),(0x175caf84e563d2bce3b4,31,47),(0x8d32cb39c52f1352d24,31,53),(0xf9e721269f865a688e0,32,36),(0x148ef6170d53eebb2dc6,32,48),(0x2547709cd8719906aaf6,32,49),(0x21fde64752ddcb74b6a4,32,54),(0x67f6b565e4c658121b0,32,55),(0x38527475acf744a72c88,33,54),(0x63bf44c82c47ac7cbbc2,35,48),(0x402c1f388d5bdc299b48,35,55),(0x1975dbba4152e3b34f452,36,58),(0x652052a161840321c7,38,55),(0x32d64b69ca506890673,38,57),(0xaff37f40ecdea71a8d4f,39,39),(0x48ec8fed0ea697daf2b,39,43),(0x2b35c89a330cf71369,40,43),(0xde2548e50aa28d656,40,45),(0x376b95313db435c7c78,40,47),(0x375066072ceb7443301,40,53),(0x44a4abf2e8fe37758c,41,43),(0x49981ddfdb87ebba945,41,47),(0x647f84125e35383ec1f,41,53),(0x13fa0e414eee2783dd,42,43),(0x709bd68ff3c1b2a05a7,42,47),(0x59858e0d02a5c0617a,42,53),(0x1a6c2e0b96b57b356d,43,43),(0x821bcaf2a0a065866d,43,49),(0x42c21cc9736d5dcfc32,43,53),(0x32a2684753b651e39ba,43,55),(0x237f775e4ff15a90ef7,43,57),(0xafea008105a4cb66639,45,56),(0x5bb6a96f6fb0408d73e6,46,48),(0x55be59048a90a73e6f41,46,49),(0x40dfa5e3a63272229f44,49,51),(0x54fabfb24f2a7ca3c89a,50,56),(0xa296ff282ab429997c49,51,52),(0x3fa6aba819447fb0b5fa,51,55),(0x38704fb0ff8b2e30a0ea,51,56),(0x2a21a93c3bec0f2bd2d,52,53),(0xefcbc6eba5ef6475b7b,52,58)]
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
theorem conclusion : AffineWireTree.Solves t1841 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1841

namespace W113Vega13.C08.N1842
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1842
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1842.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x7dd90e4585ec3ceb6,0x120101010001,[.raw 2 0x37dddfd 17 0x139013401310601380133012d012c0209]⟩,⟨2,0x82b6508efa2c80496,0x1000100121100,[.raw 2 0x1fdf75f 29 0x130021939193519331932192f012b01260a1d0a1b0a190a180a0d4b19]⟩,⟨2,0x4a3f8c07ad19ef77,0x101101012001,[.raw 2 0x375ddfd 6 0x13102012d02]⟩,⟨2,0x1a9b73125d9aa7697,0x101101011002,[.raw 2 0x375dd7f 11 0x13102192d012b012a1907]⟩,⟨2,0x26b01bbef7c4ca4,0x1001110121100,[.raw 2 0x1f5775f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013902]⟩,⟨2,0x46e936f3c3d32d590,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0203c233122b172a052905263221321a01e616088111]⟩,⟨2,0x28a82fab1a08952f4,0x100101121000,[.raw 2 0x37dd77f 21 0x12f020f390533012b022108180814080e020d1911]⟩,⟨2,0x99ce4858b3eaf166,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013802]⟩,⟨2,0x2457c7741a6d6b316,0x121001010011,[.raw 2 0x377ddf5 14 0x139013301310601380134012f06]⟩,⟨2,0x1871d2eca782bc444,0x111011002011,[.raw 2 0x3575ff5 6 0x13502013002]⟩,⟨2,0x8846452b4c334c9a,0x1020110101100,[.raw 2 0x1fd775f 14 0x1380134012f0601390133013106]⟩,⟨2,0xcce75f17687d7132,0x1011010001112,[.raw 2 0x1d77f57 11 0x13802192f012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1842.length) := [(0x8d61bd0d78d87714,6,42),(0x6c253cc373291c8da,6,54),(0x29f9c49e5712bc300,13,25),(0xff32b390dd17efa5e,13,47),(0xed5410ed2d6d84631,13,49),(0x104eaa44d996c68910,13,57),(0x8cbd643a7dde03684,14,14),(0x1baeae272ab342bf8,14,23),(0x3c52546fa8a83f70c,14,25),(0x60a6c7015d9318dec,14,47),(0x13c89826b993177a4a,14,48),(0x7971dbd75d10d8d4a,14,54),(0x32fd4335d6631bb42,16,53),(0x998921e87097f28a2,17,48),(0xcd2eaece7b1099e8,18,24),(0x9ef90571738b9a9c6,19,47),(0x79e9dbd814d3f3ad4,20,53),(0x5161ea95cf2e1b2c,21,43),(0x2f22cf9778bbef668,21,55),(0x16e0ae5ecbceb4160,22,22),(0x37bc09a994ebab96,22,43),(0x1d145db7aba770a14,23,25),(0xa370d2afd818c75f6,23,50),(0x1b7b9047257610b26,23,51),(0x3dfe6f2bb55f3005c,24,25),(0x291c5ede951cde1550,24,36),(0x101605830695dd8c,24,42),(0x82bcfba90c7bcb7de,24,52),(0xbc7a607c154c02fa6,24,53),(0xe819481394345594e,24,54),(0x106cfd234a01fe004,25,27),(0x776b516cdfe1fcbcc,25,29),(0xa77e25b4ea0c02c,25,38),(0x120ee5c4d1acf9ee,25,40),(0x974d2fd6dfedb50,25,41),(0x46e512d5ddb11024,25,43),(0x513b6e7ea1123a0cf,25,49),(0x35d56f351246cd1e2,25,52),(0x156db1fb611e4912e,25,54),(0x1a93bf1746527830d,26,49),(0x45187130a1b8bc4f4,27,29),(0x339460c6b4b810804,27,31),(0xff893d6543fb7a65,27,49),(0x2048ba3078dc6b28,27,53),(0x5d11e90e1df20f20,27,55),(0x1ca5e4c0fccae5aa4,29,29),(0x85fc20ca024a3217c,29,49),(0x3d36d4e651d4edf44,30,36),(0x468cc461fd5e7fa3,30,49),(0xbc0d15b23934b7bf2,31,47),(0x5da31a7a201daa0a,31,50),(0x1c7a74c40d49c4de72,31,57),(0x1499cce94f58cffd8,35,43),(0x3251e7a58d77ba764,36,38),(0x45dce0b51d6a5fd9e0,36,46),(0x1e2ea2b312581cf13,38,49),(0x9d733fd86e00663e,38,52),(0x99f5e36575ad54dc,39,42),(0x51d84cb193d1a1b6b,39,55),(0x27f24b204e8ff6c,40,43),(0x5720f136197ff61c,40,57),(0x9aa08692ad7675e4,41,53),(0x249800f8c1c1d8fc,41,57),(0x270afdcfa10ab3650,42,45),(0x4131e1a48a29e54,42,48),(0x6ef14077cd5201,43,43),(0x74c55f3b83aeb48f,43,48),(0x1d3944b1e7048b69,43,51),(0x6ef2c712ea04ee14,43,54),(0x84198405ff72129,43,55),(0xd903b2e6835424c9,43,57),(0x163f554cd639e493f8,45,54),(0x1c8e267a094e47bf1a,46,48),(0x243a5b763a0d6e2090,46,49),(0x14e7fa051d7c7b774a,50,54),(0x274ebdff72d16745db,50,56),(0x7a47fce4b7ee35fe9,51,52),(0x265e24c5f9c192b77c,52,57),(0x12700516c0a9a2d426,53,54),(0x40dd5727c6990fea9f,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t1842 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1842

namespace W113Vega13.C08.N1843
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1843
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1843.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3aa08d98d8a7f034bb2,0x1000100121100,[.raw 2 0x1fdf75f 27 0x130021938193519333232012b0126141d0a190a180a0d32064b17]⟩,⟨2,0x26430c878ab5ebbf9fe,0x210010001111,[.raw 2 0x3df7f55 12 0x13202013801330131020c08]⟩,⟨2,0x179b702c0107eac212c,0x1000100211100,[.raw 2 0x1fdfd5f 35 0x1300201e13804a635029333322c0d2b102a022901fa23019622321e1e1c1e1905a319]⟩,⟨2,0xadd80f9c35ce8b2b04,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x13801330131020c08013202]⟩,⟨2,0xeebb86b34039394cbc,0x1210010001111,[.raw 2 0x1df7f55 12 0x132020c0401380133013106]⟩,⟨2,0x884d805650c97befc8,0x200101110000,[.raw 2 0x3fdd5ff 23 0x138021937193632321931012b01260a160a141e0e4b13]⟩,⟨2,0x18cc9bf99b088bba578,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0203c233122b172a052905263221321a01e616088111]⟩,⟨2,0xc8f9851c7ae5c744de,0x100101211001,[.raw 2 0x37ddd7d 21 0x2ac2f092b042a281f0a1e2816321202c50f013302]⟩,⟨2,0x4ccab773503a74bf90,0x102101011001,[.raw 2 0x37ddd7d 6 0x13102013302]⟩,⟨2,0x6b7b1ddee58ba65fa,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xd27dc778d158552d68,0x1010210100100,[.raw 2 0x1df77df 8 0x134020131020104]⟩,⟨2,0x35399bbd48056e1cb0,0x1010010201111,[.raw 2 0x1df7f55 27 0x2932d082b032a281f28160a1528120a1002ac1101380133013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1843.length) := [(0x75fa7ab5e8d139a3e,3,38),(0x34b9f9614304019c4a0,6,14),(0x387199d4334ea7393a0,6,16),(0x22565b5241b97c43998,6,24),(0x4a17e2aa1cd23877be4,12,14),(0x3aaa4e0d7a68dc90b0,13,29),(0x11a22b544f7e79636a,13,43),(0xd75674b4900a25d942e,13,45),(0x9f5818ccdae59279af6,13,53),(0x5e9e56193b0978b38c,13,56),(0x4987eb4145bc9f5b44,14,43),(0x2e96cb81316e041a31e,14,45),(0x53cc6b2e61b44ce1764,14,48),(0x12ee4674596629ffa06,14,56),(0x201d6e81f703f7e144a,15,53),(0xdbe084ea91d0795c0,17,48),(0x4b3f5da575ccb0fbc0e,17,55),(0x6a7ab6e96a7fbdc52b0,18,56),(0x4d8eee63404d0c6c30,20,39),(0x3eaafb12e88b654f9ae,20,49),(0xfc2d55b882c2dbf0f6,20,53),(0xc80834e76a0f4dbcb2,22,55),(0x10827bd8b6442c715a8,23,29),(0x1a5cfcb0a18200ce250,23,56),(0xfc701ca9bc5ca68b68,24,29),(0xc625813144a51f39ee8,24,36),(0x92ca6ccdd4ebe9d68,24,43),(0x96a0294255a263682c4,24,45),(0x2e7952644ddd7e2f780,24,49),(0xe8bf4945cc726c3c4a,24,52),(0x82af691dc105be6b2ae,24,53),(0xb49eb90d70fbb0b720,25,25),(0x17beaa1bf0b0738793c,25,29),(0xa6ab40d8c54de2e554,25,36),(0xafcea05d79783ecac,25,42),(0x3bfe5c9fa844b35db6,25,43),(0x4e87bec622a18c521ce,25,52),(0x127f6238856ab634e04,26,52),(0x90684933f76c29ed64,26,55),(0x2cbe3c2e6baaaf5632c,29,29),(0x1238998a7ae8da01688,29,30),(0xcae351db1ebbab7088,29,31),(0xcdd0fd14676183836,29,41),(0x121d8f96ec2d5e2f2e2,29,44),(0x393a1f2539b7ed67a16,29,53),(0x14177d65a492a6a4178,29,55),(0xca3c7f4a9f715b91b8,31,31),(0x20ef04c4a1177085cbc,31,53),(0x1fea7d5314a574d41a8,31,56),(0x1344a18a59a912cd0ee,32,49),(0x3bc7cf814eee2c4b89e,32,52),(0x1b0617664d382a934ce,33,54),(0x7911bda1a552a7e202a,33,56),(0x14413891e01b0d88974e,35,55),(0x9d722e7e2b49becf04,36,43),(0x16679dd32389d8c66320,36,50),(0x11a290bb9b6071e3563,38,48),(0xb4920c372c58dded93,38,49),(0x1067d9fc1a5fc3adcb82,39,39),(0x3813b0b486749d806c1,39,52),(0x522a045a759e29786a,40,50),(0xa78996009374c3f332,40,53),(0x40488fa2556f828b36,40,56),(0x4f4a8880b2f6029c9c,41,56),(0x240a035c16c60fa315,42,55),(0x900112fd1c5673c34,43,43),(0xb4faee18c4589ac864,43,49),(0x1c8a8148e1e563c3a37,43,52),(0x13f46a44a23099382ac,43,53),(0x98f534b7e4e7781b07,43,54),(0x15d02ca0e05152d18e9,43,55),(0xaf90c29cd713c0a645,45,50),(0x34542fe5769dede4a1c,45,54),(0x50499444e989ebb32b9,46,55),(0x11f07fe8c78f01ca0383,49,51),(0x71f49d4681207a53d2,50,52),(0x1d8f8a4c5a743dc33b67,51,52),(0xf25398817b74be65351,51,55),(0x591603869f024fb5ce0,52,53)]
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
theorem conclusion : AffineWireTree.Solves t1843 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1843

namespace W113Vega13.C08.N1845
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1845
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1845.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4b39850e6cd2dbb70af9e8,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13301310130060137020104]⟩,⟨2,0x43d90ceaa99db5e52659ac,0x120101010001,[.raw 2 0x37dddfd 14 0x138013401310601330131012d06]⟩,⟨2,0xb02b50aed070c093e3510,0x1000100121100,[.raw 2 0x1fdf75f 27 0x1300205380537053505331e32052f01260e1d0c190418020d2817]⟩,⟨2,0x21a4fe7b0a7b4aa8d856a4,0x110011000211,[.raw 2 0x35f5ff5 12 0x13702010401330131013006]⟩,⟨2,0x3ce930024665b987ce00,0x101101011002,[.raw 2 0x375dd7f 11 0x13102192d012b012a1907]⟩,⟨2,0x3c62812212c471083c9028,0x210011000111,[.raw 2 0x3df5fd5 12 0x13702010401360133013106]⟩,⟨2,0x245086106bd3fd3f60dd6c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x35c08361fc3452a998bec8,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0203c233122b172a052905263221321a01e616088111]⟩,⟨2,0x3ade0516281de01ac1bd0c,0x120001010011,[.raw 2 0x37fddf5 12 0x13802013401330231012d08]⟩,⟨2,0x129f5e719dc9de51b3f72c,0x110001020011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x24161cd61cd08e7981b7a4,0x1020110101100,[.raw 2 0x1fd775f 14 0x1340131012d0601380133013106]⟩,⟨2,0x1d8f778efb73e497eb7c30,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1845.length) := [(0x24e341713dbd6de4fc05a,13,43),(0x86a2318f149c6d8e957d9c,13,56),(0x19fa75f6f80ed0264924c8,14,17),(0x47af227d03cc4c1ebea20,14,18),(0x739b31e032e4a6bb1b9f0,14,19),(0x189ea4bb1a1a01b8a0edf8,14,25),(0xdc61550b9a63046914500,14,26),(0x102ca732cc2f3186f38468,14,54),(0x5627cebfed46475fe66d24,14,56),(0x2aace01d7bb1651176ccbc,16,55),(0xe22e7e26501f7ceaed440,17,19),(0x32779fa402205af0eddbd0,17,46),(0x6a27f75b1115fc5aa0816c,17,49),(0x70e85bac675f35461309b8,17,54),(0x1842032367660bb9a0a240,18,25),(0x26a9b62e86ab833a60dd54,18,54),(0x738b2a0255b4ff701b58a0,18,56),(0x5046bc5b267c215525f68,19,49),(0x1d6fd92b08c55ed480d080,20,39),(0xcc27e43316bbdbee2711ec,20,51),(0x423c5838707a6c3bb986b4,20,53),(0xb01e789b519cc070f6890,21,54),(0x28667eb9287f5bdfc3efc0,22,22),(0x4a00e5f20e668b4c928d98,22,54),(0x2bc7a5c9e5baccbdfdc658,23,25),(0x2d5ff4a0f511d2c69ece84,23,47),(0x627136ef093933d3eb074c,23,50),(0x3a41526922169eb980c574,23,53),(0x1b4af7e96eddd4f9d767cc,23,55),(0x84e3e32806c8af4439580,24,25),(0x40d38929ad078b6eb686c,24,42),(0xae66da77f0cd21beff482,24,43),(0x8ef03c6c30a2acadbfbbc,24,46),(0x803303ee273770f642480,24,47),(0x34752632f56be6315fa5e8,25,29),(0x1915853ff95ef55ddae640,25,31),(0x2fe902435fce08dab72e0,25,42),(0x1bcadc33af6bff1f68274,25,43),(0x92a3cf376a0f33df4ea86c,26,54),(0x4373e02ad70bef968c0070,27,39),(0x259dff19cad84b22863868,29,29),(0xd87a2b680e027b54494f0,29,30),(0x2ec975daf82a08d7f40e2,29,43),(0x5663926e14f60c89390930,29,44),(0x5dddb26e2365214ef6578,29,47),(0x1576209761ca2a47d906fd0,30,36),(0x7affc9ee49d217cfa7c1b0,30,48),(0xaa8f19dce60cb95d21985c,31,50),(0x116355232158dbe7a08bab8,31,56),(0x595aa4d1cf84e3bc476f34,32,49),(0x3d0bd37ad1b4eaae097714,33,47),(0x4dbd11bb11e81a3f13454,33,50),(0x8ca33fe12d0c753cf5c06c,33,54),(0x504076e3271973a651e24,33,55),(0x401a356e485496c01b0c0,35,40),(0xedb8071d2ada2b7123c,35,42),(0x15f4ed195bbae7b3bea7e,38,47),(0xc82004d6068771fb52756,38,48),(0x1161fe3aedf47288d813a8,38,49),(0x2ed1ce055b11e4f90c476,40,45),(0x22e47410fe41064787b90,40,50),(0x71da04335475d1973ce90,40,53),(0x2521bcd29dbf699530048,40,56),(0x19790e4b2e957d8334d7,41,43),(0x11020b0d891b3ed0d96a46,41,47),(0x17dd5dfb776a92e6d6b24a,41,48),(0xa93444485447c4889a788,41,55),(0x14f7196463f3ba52307da,42,45),(0x5f6dc636239aba4b49a6a,42,47),(0x122a401e3dad574a13f912,42,53),(0x97887eb4e73ecdd830a00,42,55),(0xd3130a1721db31049ad3,43,43),(0x28f5cffbab49a3da395af,43,44),(0x692523f307c2823232086,43,47),(0x3ec2673c720fe78f31090,43,50),(0x691ef36d4711cd289d37d,43,51),(0x877d14031284991ea3510,43,53),(0xaed34b851ef67b4ab29a2,46,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1845 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1845

namespace W113Vega13.C08.N1846
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1846
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1846.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,81066,0x1001100111200,[.raw 2 0x1f5f57f 12 0x13301310130060137020104]⟩,⟨2,0x263aa,0x110201010011,[.raw 2 0x35fddf5 19 0x5370536052d0a240221061d02190f0f013802]⟩,⟨2,20845,0x110011000211,[.raw 2 0x35f5ff5 12 0x13702010401330131013006]⟩,⟨2,893,0x1000100111200,[.raw 2 0x1fdf57f 12 0x13002013701330131020108]⟩,⟨2,0x20c6d,0x1000100121100,[.raw 2 0x1fdf75f 25 0x130020537053505330a32052f0220061d04190418040d1415]⟩,⟨2,23621,0x200101111000,[.raw 2 0x3fdd57f 30 0x12f027d3801af3601963301af32062b012a461d14180a16018c0e02de15]⟩,⟨2,0x280ed,0x210011000111,[.raw 2 0x3df5fd5 12 0x13702010401360133013106]⟩,⟨2,0x26b98,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0203c233122b172a052905263221321a01e616088111]⟩,⟨2,0x1a690,0x1001210101100,[.raw 2 0x1f7775f 19 0x1380205370536052d0a240221061d02190f0f]⟩,⟨2,49815,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,78847,0x102101011001,[.raw 2 0x37ddd7d 6 0x13102013302]⟩,⟨2,23203,0x1010210100100,[.raw 2 0x1df77df 8 0x134020131020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1846.length) := [(5891,0,0),(13186,0,1),(13182,0,2),(12261,0,3),(11782,0,4),(12181,0,5),(12144,0,6),(11981,0,7),(12356,0,8),(12007,0,9),(12117,0,10),(11875,0,11),(11960,0,12),(6085,1,1),(11768,1,2),(10441,1,3),(12244,1,4),(13431,1,5),(13732,1,6),(12923,1,7),(11705,1,8),(11474,1,9),(11783,1,10),(11281,1,11),(11412,1,12),(0x1ab4df,1,36),(0x19def0,1,54),(0x4cc40,1,55),(5845,2,2),(11713,2,3),(12965,2,4),(12463,2,5),(12432,2,6),(12284,2,7),(11985,2,8),(12078,2,9),(12048,2,10),(11850,2,11),(11976,2,12),(0xea1be,2,54),(5542,3,3),(11890,3,4),(13082,3,5),(13299,3,6),(13881,3,7),(10508,3,8),(11987,3,9),(11433,3,10),(12911,3,11),(12913,3,12),(0x27746a,3,50),(5804,4,4),(12420,4,5),(12354,4,6),(12688,4,7),(11520,4,8),(12055,4,9),(11911,4,10),(12191,4,11),(12209,4,12),(5737,5,5),(11771,5,6),(11323,5,7),(13362,5,8),(12291,5,9),(12649,5,10),(12405,5,11),(12279,5,12),(5820,6,6),(10947,6,7),(14056,6,8),(12611,6,9),(13237,6,10),(11667,6,11),(11618,6,12),(0x1e2e3a,6,54),(5484,7,7),(13664,7,8),(13033,7,9),(13185,7,10),(12321,7,11),(12244,7,12),(7554,7,43),(0x511c6,7,45),(5554,8,8),(11389,8,9),(11375,8,10),(12437,8,11),(12419,8,12),(6055,9,9),(11708,9,10),(13116,9,11),(13028,9,12),(0x109c60,9,54),(5751,10,10),(12918,10,11),(12828,10,12),(6139,11,11),(12330,11,12),(6191,12,12),(0x4fb29,12,47),(9238,13,22),(0x43ec6,13,49),(0x37375,14,45),(0x7aac9,14,48),(81023,16,45),(0x266e2,17,47),(60709,17,54),(2549,20,43),(0x5df09,20,47),(85834,21,25),(12832,21,47),(31744,22,24),(0x51d00,22,29),(0x758a9,22,45),(0x1cf05,23,47),(9420,24,43),(0x1e7bf,24,47),(17425,24,52),(0x1145ee,24,56),(0x1f959,25,29),(1066,25,40),(1289,25,43),(0x3c79c,25,45),(0x65f32,25,53),(0x18adf,25,55),(15191,26,43),(0x4e6aa,26,45),(12108,26,54),(0x29cd4,27,47),(0x464e3,29,31),(97442,29,39),(0x56848,29,47),(0x7e1fd,29,56),(0x53118,33,47),(36073,34,43),(0x43162,34,53),(0x86dad,35,48),(0x14d552,35,49),(0x22902c,35,54),(70513,36,43),(0x130e54,36,45),(0x2f5ec9,36,47),(0x22f983,36,50),(0x1d5fe2,36,55),(2588,39,43),(389,40,43),(851,41,43),(6759,42,53),(5149,43,52),(0x3df3b,45,45),(0x75523,45,50),(0x871ca,45,52),(0x1540fa,45,54),(0x1a27dc,45,56),(0x6cd61,47,48),(63316,47,52),(0xa691e,48,55),(0x2a4ce5,49,54),(0x1b264,50,53),(0x80208,50,55),(0x2c9aa,51,52),(0x29900,51,53),(0x3d9f5,53,53),(0x160a62,53,55),(0x4d24b,53,56),(0x1283b2,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(246,![2,-36,-15,-3,-9,35,-5,6,7,29,33,-40,-33]),(459,![10,40,6,-21,-8,11,26,-8,19,-20,0,-22,-23]),(575,![2,-26,-5,-40,-13,25,35,38,-40,-17,-25,7,8])]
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
theorem conclusion : AffineWireTree.Solves t1846 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1846

namespace W113Vega13.C08.N1849
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1849.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x71ba824b068d7a3f4,0x121101010001,[.raw 2 0x375ddfd 10 0x1380134013106012d02]⟩,⟨2,0x27ea3ea00f22f12f8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xc0ed9b164ba346628,0x1000100111200,[.raw 2 0x1fdf57f 19 0x130020a3605350a2e0a23041b040e020d190f]⟩,⟨2,0x2bb2623e267c27d14,0x1000100121100,[.raw 2 0x1fdf75f 30 0x130027d387d374b351933192f062b0129052632231e1b3219140d029319]⟩,⟨2,0x61083191ffbaa2508,0x1020110101100,[.raw 2 0x1fd775f 10 0x1340131012d06013802]⟩,⟨2,0x39f11a74972fdacd4,0x100100111200,[.raw 2 0x37df57f 8 0x12e020136020c04]⟩,⟨2,0x7c0c3513698df99bc,0x100102111000,[.raw 2 0x37df57f 8 0x12f020136020c04]⟩,⟨2,0x15a6f23892c4383a4,0x1100100111200,[.raw 2 0x17df57f 8 0x130020b04013602]⟩,⟨2,0x4723f262670a22610,0x101101011002,[.raw 2 0x375dd7f 11 0x13102192d012b012a1907]⟩,⟨2,0x8a0a5565f0a935cd4,0x121001010011,[.raw 2 0x377ddf5 10 0x1380201340131012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1849.length) := [(0x203369f63423856f78,12,13),(0x31cb86f931f90cd6b0,12,14),(0x227da0e6938c79cb28,12,24),(0x4456bde98734ba2ea0,12,50),(0xce04afea287347be,13,43),(0x1ee11b8412cf816204,13,47),(0xb7561742d18a27fd8,14,14),(0x155aa8e1486a121bf8,14,36),(0x58f43fdf8dd2858b4,14,50),(0xad2effd61fa3532f8,14,52),(0x589a0dac4fd121098,15,36),(0x384eb5f68be9bb82,15,43),(0xb050639a40459dfb0,16,36),(0x79cf5878e47b83a2,16,43),(0x28f1f41b43a0d383f4,16,45),(0x26a2ac8b6c26227a84,16,47),(0x56db4324211dd43c8,17,25),(0x8a1d56998cbb5660,17,43),(0xd57b7c78c4c71bc24,17,48),(0x9708aa5d9792786,18,43),(0x4db385716ddcc0a98,18,45),(0x82987695fda0df7f8,18,50),(0x702549ad8e416f70,20,25),(0xb9ef9da808abc8ffc,20,47),(0x13bd5a14cd2bb97dcc,20,54),(0x248113fecc70005d8,21,25),(0x5b42b1fcff1800e9c,21,52),(0x4da062e4df0567d80,22,25),(0x74c1b11ac5a835258,23,35),(0x166ed02a5a2563ddb0,23,47),(0x4da062e4df0567d80,24,25),(0x6e9d1f315e0e8d928,24,29),(0x1602e76530c8792a94,24,47),(0x58d5d1b0702d591c,24,53),(0x282a6b5882c89c188,25,29),(0x1e8a05e1b75ed246,25,43),(0x2562314fe84cf8f24,25,51),(0x5da6eadee697fd5ec,25,56),(0x7b75934070d24e36,26,43),(0x6f8399cb283cd6cd8,26,48),(0x1c0c4ae030e9ca8fec,26,49),(0xe5ab31c9c184542f4,27,49),(0x10ef71708559bf74ec,28,48),(0x6e9d1f315e0e8d928,29,29),(0x963f515130acaf118,29,54),(0x3afc9f543194ae27c,29,55),(0x2c03f727b1219c92,30,43),(0x144bac7bbb0e28845c,30,49),(0xee118a395c54f310,31,47),(0x3b5b620c143fdf748,32,36),(0x34234d821e689c844,32,48),(0x9d48de7f07040bc6c,32,49),(0x1ed8f4a51754e1cbdc,33,47),(0x199d70b29afcf5b09c,34,45),(0x392ab1aff3d5b2b8d8,34,54),(0x144eb1bd833e67c170,35,36),(0xc4ea2d52af1f4ce2,35,43),(0x1092ab97fb20749b48,35,48),(0x2af66317036f9e38c,36,42),(0x6f66c4a860984fd364,36,46),(0x26ca7938159946bd14,36,50),(0x6ad2b9961cb99e01c,36,56),(0x8e22e91a4d155b6,38,48),(0x1968f6386987906d6,38,49),(0x136044bf3d5975e3,40,43),(0xb26c29450d2e247c,40,45),(0x11517ffbcff6bb84c,40,47),(0xa12896dffdfa230,41,43),(0x15466cc8ef4f42534,41,47),(0x25072914fda3f3af6,42,45),(0x405322e0cf2f074c8,42,47),(0x3b65708a7ffa16664,42,54),(0x842a4420d79e6c5,43,46),(0x8c4b1657d8f92108a,45,52),(0x1a90336b7781313818,46,48),(0x4b05316f7c4615e1a,48,51),(0x53c77773a6b9f256e6,49,56),(0xe52ed08720f1937e6,50,50),(0x6e4f900e26d4a74fc,53,55)]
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
theorem conclusion : AffineWireTree.Solves t1849 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1849

namespace W113Vega13.C08.N1850
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1850
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1850.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x96a1cd2e23644104ae50,0x100100111200,[.raw 2 0x37df57f 8 0x12e020136020c04]⟩,⟨2,0x9be3dde3c36d88c183b0,0x1000200111100,[.raw 2 0x1fff55f 23 0x13002323819373235012b012a19251e1d0a1b0a196413]⟩,⟨2,0x1886754f6c41ca1866870,0x1000100211100,[.raw 2 0x1fdfd5f 15 0x1300219351933192f012b012a190b]⟩,⟨2,0x16a410ad6e5c73dc8b590,0x100102111000,[.raw 2 0x37df57f 8 0x12f020136020c04]⟩,⟨2,0x2a0e44983aad50b84758,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0203c233122b172a052905263221321a01e616088111]⟩,⟨2,0x878c3f03240f5a4230b8,0x1000210101100,[.raw 2 0x1ff775f 23 0x1380201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x1ac4a5bdc8edfbc87b648,0x1000120101100,[.raw 2 0x1fdf75f 28 0x138024b3719363235192e032b032664231e1d0a1b1e191e0d01af17]⟩,⟨2,0x12f81f9bb1dc6506dfd8,0x11012000111,[.raw 2 0x3d77fd5 8 0x13602012f020c04]⟩,⟨2,0x5b1e11933833e9ada368,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xcbaaa5e5b66d18628228,0x1010010102110,[.raw 2 0x1df77d7 6 0x12d02013102]⟩,⟨2,0xf2b30dd881f95f424f70,0x110201010011,[.raw 2 0x35fddf5 31 0x1962f01962d062b012a02ac240a21781d320e0a0d02c51301380133013106]⟩,⟨2,0xd95dcd334bc1d3060c98,0x1011210000111,[.raw 2 0x1d77fd5 30 0x3db38152b012a0a2101c81d0a180a1701d2140a1001d20e048d15012f02]⟩,⟨2,0xb06948f5bab46d131f20,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x964518ee765a9f830218,0x101101011002,[.raw 2 0x375dd7f 11 0x13102192d012b012a1907]⟩,⟨2,0x11689cb23ea9ceb655b0,0x1000100110102,[.raw 2 0x1fdf5df 11 0x1930012b012a1907013502]⟩,⟨2,0x1cdda15ad70f376e05f0,0x111021010011,[.raw 2 0x357ddf5 28 0x4b3719363235192e032b032664231e1d0a1b1e191e0d01af17013802]⟩,⟨2,0x6b8854ff6b2d403db78,0x111001210011,[.raw 2 0x357ddf5 27 0x12a02b62314200a1e481d0a1c141a0a160a13140d01cd15013802]⟩,⟨2,0x47a3c2410aff7b927bc8,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1850.length) := [(0x336a2ebec286760f8008,1,42),(0x227a692a8054f04340e00,13,14),(0x7961d606c30914fd6900,13,17),(0x9fe5658ee38c5e253ad0,13,25),(0x120212e0c9cae85e6c560,13,26),(0x25f971d6c5dc31d697650,14,14),(0x67f8d8db7f5b215995f0,14,18),(0x3ebe353eb7cf033d6d00,14,19),(0x1f3c8c15051a44261e60,14,43),(0x2a199ff5a13cd9d16d4e0,16,50),(0x967c9cbbb9d662a7a4a0,17,18),(0xfee181a05dcc56784438,17,49),(0x319d59bc493c3e2b8ab0,18,19),(0x2cf247ea11b66faca480,18,25),(0x7a462a14f841be8c3a,18,43),(0x80d9eafc1bcfa9161f8,19,43),(0xbbe57766f01c5598db40,19,47),(0xcdf653e8fea950b63a60,19,50),(0x69e2bc14f952e57d1230,20,35),(0x25514dc8df1dbd71b2328,20,54),(0x4eefbf76b0652b18d340,21,25),(0x8747b6458203ce9a1180,22,25),(0x7cf5de49c793020f878,22,39),(0xe96126446ede384a36f8,22,55),(0x4adf87ccdfced2ef0f10,23,26),(0x79e59ebd069abfc1e230,23,44),(0x366f15e02ccca88d4e500,23,46),(0x45fabc1d426b45ac640,24,38),(0x1b6bb3e087289efdb9ed0,24,53),(0x2b1408c97b68d37b16f0,25,33),(0x1423c953be44ccda15a0,25,43),(0x2164ae77f66d69f2ea300,26,45),(0xc6e331625f53ab6b6808,26,48),(0xd518bf56f354ec183c90,26,56),(0x909446c38eb560c7190,27,29),(0x21dcbea0eded33720da,27,43),(0x244015f3a416c639035c0,27,54),(0xa780f04cd62f9841a1a0,28,29),(0xa00f830c166ee7ddb368,28,54),(0xf23cf64375eb34f56aa0,29,30),(0x1861465c016aa21cab68,29,42),(0xb9bb3d92776d7c9b8790,29,47),(0x279f8f5b2becf39bdd7d0,29,54),(0xd8fb73d6e6d4dfa36e60,33,46),(0x5111c58f9a02bb2b7a3b0,33,47),(0x4932a46b98737e06d0568,33,50),(0x3a8cb6b6dd85d94e928,35,40),(0xf9fd0d496b5f2c483d8,35,41),(0xa1117dacccd3cc49b34,38,45),(0x974df9deff01d704e2a0,38,47),(0x26de258e70fffab16f24,38,53),(0xd95e9cd1c17cc1aa7c14,38,56),(0x7c0f1b10a680407ff40,40,43),(0x8191bb18452cfe79674,40,44),(0x399c23b7a7b0b1d22ac0,40,46),(0x25037d459e545b41f4cc,40,47),(0x1687c509f1520c31d9ec,40,51),(0x76cefde0b31d5edc627c,40,53),(0x3b75c67009a1ababbec0,40,54),(0x32115f0c328d91c08064,41,45),(0x2fdc4c8ad1b2d5de56d8,41,47),(0xf6a366ee3b8b8bafc5c,41,50),(0xe0af6b801a094378374,41,53),(0x2ce1d09364f7b0512e7,42,43),(0x8d4fa23b91ce5ced0e50,42,47),(0x75d4466e23e4331d2b50,42,48),(0x99be4fded3f527ecc74c,42,54),(0x88e7527e3d98039ef218,42,56),(0x140f0a50e84ec0eb2bc,43,43),(0x260afa7616b183ef5668,43,44),(0xee476a19013cea5d69c,43,47),(0x1fbffb6fa26cad2fbc17,43,49),(0x1857da4abf5187e58670,43,53)]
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
theorem conclusion : AffineWireTree.Solves t1850 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1850

namespace W113Vega13.C08.N1851
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1851
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1851.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,78367,0x100100111200,[.raw 2 0x37df57f 8 0x12e020136020c04]⟩,⟨2,0x22a2d,0x110010001112,[.raw 2 0x35f7f57 25 0x13202233705340a311930012a0a240a1d0219081702143c15]⟩,⟨2,16374,0x1001101110002,[.raw 2 0x1f5d5ff 25 0x233705340a311930012a0a240a1d0219081702143c15013202]⟩,⟨2,0x46e6c,0x1000100121100,[.raw 2 0x1fdf75f 30 0x130021936193532334b324b2f022b02261e1d0a1b14190a181e0d019619]⟩,⟨2,50856,0x1000100111200,[.raw 2 0x1fdf57f 21 0x130020a360532052e052c0a23041b040e020d1911]⟩,⟨2,50930,0x110110201100,[.raw 2 0x35d7f5f 12 0x1340132012c060137020104]⟩,⟨2,52092,0x1100102111000,[.raw 2 0x17df57f 8 0x12f020c04013602]⟩,⟨2,61389,0x101101012001,[.raw 2 0x375ddfd 6 0x13102012d02]⟩,⟨2,0x21821,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,6177,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020137020b04]⟩,⟨2,6414,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,21229,0x101201011011,[.raw 2 0x377dd75 8 0x131020104013402]⟩,⟨2,61359,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,25284,0x1010210100100,[.raw 2 0x1df77df 8 0x134020131020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1851.length) := [(18436,0,0),(37540,0,1),(37583,0,2),(37024,0,3),(37784,0,4),(38563,0,5),(37063,0,6),(37470,0,7),(37752,0,8),(37523,0,9),(36960,0,10),(36764,0,11),(38514,0,12),(17944,1,1),(38014,1,2),(38339,1,3),(36833,1,4),(37550,1,5),(37579,1,6),(37957,1,7),(37543,1,8),(37866,1,9),(37444,1,10),(36884,1,11),(37131,1,12),(82056,1,29),(18847,2,2),(37271,2,3),(36416,2,4),(37098,2,5),(38272,2,6),(37349,2,7),(37481,2,8),(37490,2,9),(37456,2,10),(38379,2,11),(36821,2,12),(18717,3,3),(37201,3,4),(37155,3,5),(37587,3,6),(37384,3,7),(37493,3,8),(37354,3,9),(37865,3,10),(38088,3,11),(37407,3,12),(0x19653d,3,47),(0x20c3bc,3,50),(0x16d656,3,51),(18884,4,4),(37437,4,5),(37532,4,6),(38149,4,7),(37732,4,8),(37951,4,9),(38157,4,10),(37414,4,11),(37506,4,12),(18304,5,5),(37956,5,6),(37314,5,7),(37226,5,8),(37362,5,9),(37588,5,10),(38167,5,11),(36517,5,12),(18550,6,6),(37066,6,7),(37311,6,8),(37179,6,9),(36755,6,10),(36923,6,11),(37914,6,12),(18541,7,7),(37232,7,8),(37071,7,9),(37425,7,10),(37456,7,11),(37642,7,12),(18634,8,8),(37286,8,9),(37401,8,10),(37436,8,11),(37283,8,12),(0x56ed9b,8,47),(18562,9,9),(37252,9,10),(37467,9,11),(37545,9,12),(18782,10,10),(36902,10,11),(37929,10,12),(18193,11,11),(38054,11,12),(18214,12,12),(0x832bf,12,14),(0x9a919,12,47),(0x163066,12,50),(77308,13,20),(27483,13,34),(0x864c8,13,36),(0x2b4df,13,45),(0x52aec,13,47),(0x1f097,13,48),(0x21cc6,13,55),(0x375e5,14,36),(0x88a2c,14,49),(66972,15,47),(18145,16,43),(66206,16,47),(62970,16,48),(2195,16,50),(0x232e9,16,54),(0x3182c,18,47),(84109,20,24),(12329,20,38),(6660,20,43),(66580,20,47),(0x360a9,20,54),(66719,24,34),(0x4d7ca,24,36),(466,24,43),(0xbd8e0,24,45),(0x45104,24,53),(0x818f6,24,55),(0x2d668,25,29),(0x30119,25,55),(0x5a558,29,34),(0x2383c,29,35),(36703,29,46),(17131,29,49),(38638,29,50),(0x57ab5,29,53),(0x2a745,31,47),(10953,33,47),(0xcbf4b,34,54),(63746,36,43),(0x1302dc,36,46),(0xd08ff,36,47),(0x254666,36,51),(0xede27,36,54),(5802,38,47),(30830,38,49),(21571,38,50),(2740,38,53),(44130,40,47),(957,41,43),(86827,43,49),(21740,43,52),(27566,43,53),(0xa1824,45,50),(0x73cc0,45,51),(0x1fca49,46,48),(0x114be8,46,49),(0x25b7b,48,50),(0x38bf3,48,51),(0x6fd70,49,49),(0x452b9,49,52),(0x1d9c16,49,54),(0x2d2f1,50,50),(0xfc369,52,54),(0x1eb15,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(950,![17,6,37,-17,-33,12,24,-17,-4,-3,-40,6,-11]),(803,![5,-18,16,24,-8,-7,-4,-29,-26,-8,19,40,34]),(97,![5,-40,5,18,-20,-1,9,19,4,16,7,-9,-11]),(0x3aae8,![3,-2,-3,-1,3,1,1,0,-4,2,-3,-1,2]),(368,![40,9,-30,-18,-3,-37,25,2,-3,2,20,39,-39])]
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
theorem conclusion : AffineWireTree.Solves t1851 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1851

namespace W113Vega13.C08.N1856
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1856.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x84e57f3f39ee05a551bc,0x2001100111000,[.raw 2 0x3f5f57f 32 0x13602193302932f02932d0b2b012803f4240a210a1f0a190a1002d40e04bf17]⟩,⟨2,0x267be43fe4369b2fc2d2,0x1001200111000,[.raw 2 0x1f7f57f 19 0x136021933012b012a141f0a1e0a1b0a0d4b0f]⟩,⟨2,0x41c758319900798aec6,0x1100111200,[.raw 2 0x3f5f57f 32 0x13402193302932f02932d0b2b012803f4240a210a1f0a190a1002d40e04bf17]⟩,⟨2,0x1ed5c127110ef04a6e78,0x1101001210001,[.raw 2 0x177ddfd 32 0x7d35193319327d2f322e022b012a0129192532230a1d0a19500e01af1b012702]⟩,⟨2,0x2ac9c3ac3869a639fe16,0x1100121100,[.raw 2 0x3f5f75f 34 0x13402193302932f02932d0b2b012803f4240a210a1f0a190a106e0e01e60d04bf19]⟩,⟨2,0x13d058d9242183748e78,0x100101211000,[.raw 2 0x37ddd7f 25 0x12f021934192d022b022a32220a160a150a140a0e0a0d6415]⟩,⟨2,0x1b2a3ebf1aef46f77842,0x1110011020011,[.raw 2 0x15f5ff5 34 0x193302932f02932d0b2b012803f4240a210a1f0a190a106e0e01e60d04bf19013402]⟩,⟨2,0xc3d3370638013bf5624,0x10110201110,[.raw 2 0x3dd7f57 32 0x127027d35193319327d2f322e022b012a0129192532230a1d0a19500e01af1b]⟩,⟨2,0x3fc77ae59d02e82ae50a,0x100101121000,[.raw 2 0x37dd77f 34 0x12f02193303db2d162b02260a2101be1d0a1b141a01b4181e1401c80e140d04a619]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1856.length) := [(0x190e76665b24641018c0c,3,16),(0xcb725d7c46f88f5ac26,7,40),(0x25cb067389bad87f416c,13,13),(0x3419c23f92d459afa39c,13,14),(0x1376317f947593c2e8a4,13,18),(0x1eedcda77ca0f7a2bc0,13,25),(0x153b2191d3793ed92a7c,13,26),(0x2af44d6cbf8f7d0fc58,13,28),(0x2475dda99946414bda4c,13,30),(0x9868a84fa982149c84,13,31),(0xa2f50677cadada2e914,13,33),(0x5feb79d15e294f36c80,13,43),(0x19772a08fe85a3838f20,13,47),(0x17be7011e3912b2dcfec,14,14),(0x8af5407751257f20214,14,26),(0x1c1c2c11e2acc1a885a88,14,35),(0x2b2c5c7f1accd63271e8,14,44),(0xe80178d80dae57c490c,15,45),(0x214177def892effa5120,16,31),(0x3b651c1fd9d817e4410,16,43),(0xb78896fc23d3266a9442,16,45),(0x49ffc5675a8b0c6dc6d6,16,47),(0x67ec8fa14ad0561cd062,16,54),(0x12ce368a69d698e6deba,17,46),(0x99b08cc7575452a0a06,18,43),(0x579426665760d806f230,18,47),(0x3a82b2f0bb60d339b05c,18,54),(0xf4f7855cd93b765c5e4,19,53),(0xa30e9c4a5b14fe761fe,20,43),(0x96ae2420d22af69a99bc,20,45),(0x2a945ff7284c0b23899a,20,51),(0x70917d4114ca9059c24,21,29),(0x9aa504456f24d62dac0,21,35),(0x34945b0543878941d354,21,52),(0x31dfb0b213cf0482556,22,43),(0xc2a99a16864c901991c,22,51),(0x693ab297e04c669237be,23,45),(0x27971a7e47379711e44c,23,51),(0x23635068a9c89ac819f4,24,45),(0x6f10e172a49b16c26576,24,47),(0x3bfc155ba88c67bd728,25,29),(0x213107ebc59dab22a76,25,41),(0x156b6a621703832bf382,25,52),(0x3f244653f58824eeb0e8,26,35),(0x7266c3f76099254f204,26,43),(0x342fae6099a8fbdf58ee,26,45),(0x2505ca6872419342cb16,26,51),(0x2c591d3813a97ca74b8,27,29),(0x5b90c6cb5fc708baf178,27,35),(0x1926d2b3389dbcd6cea,28,43),(0x3bfc155ba88c67bd728,29,29),(0x2f9f687c9a96a48ec1a8,29,30),(0x2eb014d538a6270b7f2,29,38),(0x2a7042eecec67cd7286,29,41),(0x12e96d5aed164e604a,29,43),(0x64def1f29a6351f6142,30,43),(0x280cfc74acc39616d134,31,31),(0x4627bd15ee702d5f338,31,43),(0xa6a80e7cc8fa154825e4,31,47),(0x26e72f4c2bdcb7d8e7e6,31,51),(0x790c0c758e9ab7f24f0,33,43),(0x7ae5264fce18319b1b92,33,45),(0x1af61ee87d9596c3a03e,33,46),(0x6a6a2b9491cb5b06e71a,33,47),(0x5941bc186d77ba1af54,33,51),(0xbda1b59c6758613ebac,35,38),(0x3c4c2484f47cf09e7fd,38,39),(0x1e55a2ab93ea7f4b54f,38,52),(0x8f70055384289ad603db,39,39),(0x11a171f29d7183fc260b,39,41),(0x9e7a3ec90219216a43,40,43),(0x1c6efb47736dde6aa08,40,54),(0x11ce09804357e92f5ba,41,50),(0x1286ac377911a904470e,41,54),(0x6b8b4d1c316e57adba9,42,45),(0xcbe40d61d92d66e976e,42,52),(0x1b2e9b43c39c2efc8da,42,54),(0x134ab4855cadc0af10fdd,49,51),(0x12c902816ef79551f2d62,51,52),(0x7cc83139a8a5940c426f,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1856 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1856

namespace W113Vega13.C08.N1857
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1857
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1857.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x202f257aeffbf8426c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1320131012d06013602]⟩,⟨2,0x7a6d5fcf281f830b4,0x1001100111002,[.raw 2 0x1f5f57f 24 0x7d3519334b31022b012a0128642428140a1301af13013602]⟩,⟨2,0x789e2538345eb99af4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020136020904]⟩,⟨2,0x42b13f6678ffc5d778,0x1100111200,[.raw 2 0x3f5f57f 32 0x13402193302932f02932d0b2b012803f4240a210a1f0a190a1002d40e04bf17]⟩,⟨2,0x3a571fe68ada43ad8,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1320201360131012d06]⟩,⟨2,0x201d911920a6a357b0,0x101101011002,[.raw 2 0x375dd7f 11 0x13102192d012b012a1907]⟩,⟨2,0x1921c69b02c4b6f7d4,0x1110011020011,[.raw 2 0x15f5ff5 34 0x193302932f02932d0b2b012803f4240a210a1f0a190a106e0e01e60d04bf19013402]⟩,⟨2,0x3cd53be40962c4f8cc,0x1101001210001,[.raw 2 0x177ddfd 32 0x7d35193319327d2f322e022b012a0129192532230a1d0a19500e01af1b012702]⟩,⟨2,0x18654733755982ee40,0x110110201110,[.raw 2 0x35d7f57 12 0x127020b0401360135013206]⟩,⟨2,0x204969812e668d480,0x10110201110,[.raw 2 0x3dd7f57 32 0x127027d35193319327d2f322e022b012a0129192532230a1d0a19500e01af1b]⟩,⟨2,0x1cb3519bb5dcf2c5c,0x110012000111,[.raw 2 0x35f7fd5 10 0x1360201320131012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1857.length) := [(0x4cbe14f905167d2d6c,3,43),(0x19a0bee851e642e34,12,43),(0x199c2ed5c6e4152b28,13,13),(0x13eee4a053f137eed0,13,16),(0x8720d8965f1002360,13,20),(0x16f1777e781c840a70,13,24),(0xaf8cf918d40dc05348,13,36),(0x9697a1d7488b528c0,13,43),(0xa0cc8de0260bbf55d8,13,45),(0x6da7ae13a0a4087a34,13,47),(0x20a78487e124c26b48,13,48),(0x4d664262ac98f876ac,13,53),(0x12407d3212f7216c20,14,14),(0x3aa10660b7f1a99e58,14,49),(0x87b49fb2f0b6cf7ac,14,51),(0xb914b5089922ab58,15,29),(0xd1779cddf70ade10,16,16),(0x1820cb4fa83db3a7e8,16,33),(0xe47a1d6d14dbccb0,16,43),(0xef567e1fbeac753df8,16,45),(0x11e09e96287e78ff5b4,16,47),(0xb950861cfdd5d5e26c,17,53),(0x2e2dfbdeb3c04ddf5a,20,29),(0x275ef157b29fef64,20,38),(0x78fd2b533d8054988,20,43),(0x14bfddd89b427ab7754,20,45),(0x11bcc11d26b9c674d8,20,47),(0xb9123ea3842c69b14,22,51),(0x2eb36b42c93b1ab7bc,23,47),(0x95a1e3aafcf2d9f48,24,24),(0x92445ff76342011e8,24,29),(0xd1fa5c7e6354fcc,24,38),(0x141c96e3f17b925bc98,24,39),(0x70531d0874bc52884c,24,47),(0x77eeb8f91fd5f37c18,25,50),(0x16d6e0b22808e8b768,25,53),(0x35d83b399b0d8d60,26,29),(0x46b73f581046274728,26,47),(0xd7a2ead0d05c39d88,26,49),(0x3a33102b04551a22bc,26,51),(0xbdf76a966503ee3ea4,26,53),(0x88c29f019df2a71c,27,42),(0x60e161b2d905548,27,51),(0x1822319fb31d728eaa,29,30),(0x87735a4d6ae9685a5f,29,39),(0x6d87c21c505676c78,29,41),(0x235f6246eb601db31,29,43),(0x3de55efdbb90120248,29,46),(0x5de8d5b3241533cddc,29,52),(0x121cf89cd6521e798,31,31),(0x31d2bc5cad85b1f828,31,47),(0x81c4a6e0e840cbb640,32,49),(0x31d76450359fb4318c,33,45),(0x10c3d611fbd2eb671a8,33,47),(0x102d500a35efa3d038,33,48),(0x8c932ede7609eadec,33,49),(0x833c79cefe151df8,35,40),(0xec4d0f8ebdb9faae48,35,50),(0x4b17b2e962e5cb150,36,38),(0x327deeec07aba4fb30,36,43),(0x9ff87a46f55285eb6,38,39),(0xbfe45b2832efebf9c,38,50),(0x3fc66e6d1229c9596,38,51),(0x152705359a5b5d0450,38,53),(0x9b0b6d2234949b06,39,40),(0x833c79cefe151df8,40,45),(0x6f18403f4477ea606,40,47),(0x1d5811d7c19193ab0,40,52),(0x751d5ce3ec65aed24,41,47),(0x4a1cb02371b56bd08,41,52),(0xb67d26c5c31953794,41,53),(0x260912ec3d21ef948,42,52),(0xe49b1fd48f7321378,42,53),(0x26a92942bb9b32e1fe,42,54),(0x739ce110520bdbdee,43,45),(0x9218917cd65c5bba8,43,48),(0xfc3fbcc8e7b92f5cc,43,53),(0xc2b47492ad22a34df2,46,48),(0xa2398b99868a8332ce,46,51),(0x1639c9e9df12e8a2f34,50,52)]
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
theorem conclusion : AffineWireTree.Solves t1857 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1857

namespace W113Vega13.C08.N1860
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1860
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1860.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1b3b0bf03f6f3f38dca,0x1102111000,[.raw 2 0x3f5f57f 34 0x1360131012d06323302932f02ac2d0b2b012803c2241e1f0a1302ca0e0a0d04bf15]⟩,⟨2,0x203538ca752b6209078,0x100111200,[.raw 2 0x3fdf57f 28 0x1370131012d06012a02260a210a1f0a1a0a160a13380e0a0d01a513]⟩,⟨2,0x952f8f32fad2929eb06,0x100121100,[.raw 2 0x3fdf75f 26 0x1370131012d06012902260a210a1f0a1a0a160a13420d01a511]⟩,⟨2,0x12115a6aacedd22df96,0x1101210000,[.raw 2 0x3f5ddff 27 0x136023c2f032b14230220041f021a1c16041222101c0e020d5517]⟩,⟨2,0xe221a5d3067d6f9356,0x1101211000,[.raw 2 0x3f5dd7f 37 0x1360131012d06492b252a01280dd62314200a1e141a0a160a1305da1002f20e0a0d0ea119]⟩,⟨2,0x1afe4d8c47c5caea0cc,0x101102011001,[.raw 2 0x375fd7d 23 0x13102283605350532192f462d012b282402151a0e3213]⟩,⟨2,0x2bf2aa78f9d6f041552,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x190910034644889b684,0x101101011002,[.raw 2 0x375dd7f 11 0x13102192d012b012a1907]⟩,⟨2,0x3b42e78604d40d5e156,0x101101021001,[.raw 2 0x375df7d 26 0x1310201c33701c32d022902261421141a0a150a104e0d01dc13]⟩,⟨2,0x895a0bc2be6c10e42e,0x100101210001,[.raw 2 0x37dddfd 13 0x192f012b012a1907012d020904]⟩,⟨2,0x2adf5117b1dafdd51c2,0x1101120000,[.raw 2 0x3f5d7ff 29 0x136020a353c310a30192e552d032b0221041d06181010140e100d4119]⟩,⟨2,0x13d8e0fd9d53286278,0x1110010021111,[.raw 2 0x15f7f55 29 0xa353c310a30192e552d032b0221041d06181010140e100d4119013602]⟩,⟨2,0x1a1a192cdffac0d2a86,0x100101121000,[.raw 2 0x37dd77f 25 0x12f02053705340a2d012b0221021d04180614080e060d1915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1860.length) := [(0x4778f0d6c608531d2,1,40),(0x18d8b3eae28b821312,11,40),(0x5bb40af947112f797c,12,41),(0x192627344a58e64a294,13,16),(0x1452e36a227cddceff0,13,18),(0x688f385793043e40094,13,22),(0x6395dbeb087ef7ee270,13,25),(0x79ec8ab894623a1d120,13,29),(0x13f4a5877c2822d05b0,13,31),(0x158e57b48de554e5e3c8,13,36),(0xd69eb82d7fa7c2918c,13,40),(0xf56c3ef2dd68550b20,14,25),(0x1f5147f50d43d280cc,14,40),(0x8025a18744d901e6c6,14,42),(0x109bec57e23bd1ca5e6,15,47),(0x4066e98fbaab524e5d8,16,16),(0x33e5b6a0107d0b7db28,16,31),(0x27ae3af5af6167e45d8,16,33),(0xc8683c6d6d88ca4668,16,43),(0x6afd523080fccd2534c,16,45),(0x154dfb7a36d5c273072e,16,47),(0x2dbd25b842147781d12,16,48),(0x1184c2c92e5f5e6068d8,17,36),(0x36c694ac6750f8b890e,17,55),(0x8ef1e1ad8c10a63a4,19,25),(0x19c501457ae5940fe5a,19,47),(0x4ce699b0f4bd2ff33e,19,50),(0x1a09c065de61307f7c,20,38),(0xd5ba75246be00af45da,20,45),(0x10238ad5b75e4961449e,21,55),(0xbf3f3d85a789b53237c,22,34),(0x20366730df8d3c5a5194,22,35),(0xa94edebe5eb688b562,23,53),(0x59ceadc6f1e562f57e0,23,55),(0x12aa0e50dd778f6a360,24,25),(0x1cb92cfa46f8bb8b18,24,31),(0x1064aef736d3ac012d0,24,36),(0x208f90e505a6fc4b1698,24,45),(0xc19eacbca0ac842bb60,24,47),(0x25f39c1010980f22e66,24,48),(0x213c93e9b216dac0340,25,29),(0x2b2c2488ac3abc31e2,25,41),(0xb208b4a7d0c528c6356,25,49),(0x1ca530e2a66d547f8d6,26,54),(0x3c5d764204996a99822,26,55),(0x496c34ec0138bcad170,27,54),(0x342bd6a906453aa6fd0,28,55),(0xc12867b98180c499e4,29,32),(0x27fff1d3c873f0c5fc,29,33),(0x31b485f4b2b7d703c,29,40),(0x1eac96b8770185728400,29,45),(0x7573cb5aa8a08339d74,29,47),(0x121355820049f64aa0a,29,50),(0x43235a7987dea8fa160,29,54),(0x185fa49149076a70540,30,49),(0xd75debf90343ebd549c,31,36),(0x226247bf95550551c4a,31,51),(0x1d93de248609325290c,31,53),(0x7d66bbffb6e9749aa06,32,49),(0x185347168fb4cad57a0,32,55),(0x20af4810ae7df3d60a4,33,36),(0x6a365a449a986dd2a16,33,49),(0x68deff5aa72d2a9c27a,33,55),(0x8391d611baf31746a6,34,38),(0x1a31f99a4b84d5ba060,34,43),(0x8dc26880760895b746,36,38),(0x1b15bc8d97dd0df5fda,36,41),(0x99c64ab2a8196b8310,38,49),(0x85f6d0815ae49b43c7,38,54),(0x7dcd7d986390d41886,39,43),(0xb9c6ade0a33588132c,41,45),(0x1276a4d4a48f35e8bb4,41,47),(0xdef1a744bac052c60e,42,55),(0x47ccb9d5a0de4ef84a,43,44),(0xdd657939872c44b813,43,46),(0x377f9b9cfcf89567c8,43,47),(0x14e7c3b0e8bc74974e3,43,49),(0x39e9040f96d51ad843e,46,47),(0x5b3b46cc8b286db7587,52,54)]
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
theorem conclusion : AffineWireTree.Solves t1860 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1860

namespace W113Vega13.C08.N1861
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1861.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xc384d7b,0x1100111200,[.raw 2 0x3f5f57f 30 0x13402323302932f02ac2d0b2b012803c2241e1f0a1302ca0e0a0d04bf15]⟩,⟨2,0x6a9d9f4,0x1102110000,[.raw 2 0x3f5f5ff 25 0x136022d372d302d2f372d022b161f02120211260e020d6415]⟩,⟨2,0x28063a,0x1102111000,[.raw 2 0x3f5f57f 34 0x1360131012d06323302932f02ac2d0b2b012803c2241e1f0a1302ca0e0a0d04bf15]⟩,⟨2,0x2aee5f5,0x1101210000,[.raw 2 0x3f5ddff 29 0x136020a37052e052d022b3c230220081f021a081608121a100c0e4619]⟩,⟨2,0x16b7a3d7,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x53145e4,0x2000100110100,[.raw 2 0x3fdf5df 6 0x13302013702]⟩,⟨2,0x3842b1a,0x100100211100,[.raw 2 0x37dfd5f 15 0x12e0219371936192d012b012a190b]⟩,⟨2,0x46f48cb,0x1100121100,[.raw 2 0x3f5f75f 30 0x13402323302932f02ac2d0b2b012803c2241e1f0a13640e01f00d04bf15]⟩,⟨2,0x20558c1,0x1101120000,[.raw 2 0x3f5d7ff 29 0x136020a353c310a30192e552d032b0221041d06181010140e100d4119]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1861.length) := [(0x74490,0,0),(0xe8bec,0,1),(0xe90cc,0,2),(0xe8b26,0,3),(0xe8764,0,4),(0xe8bf2,0,5),(0xe8a6a,0,6),(0xe89ee,0,7),(0xe8a2b,0,8),(0xe897e,0,9),(0xe8ae5,0,10),(0xe8ad6,0,11),(0xe8b0e,0,12),(0x745b2,1,1),(0xe8903,1,2),(0xe8d6b,1,3),(0xe8e14,1,4),(0xe8a3d,1,5),(0xe8b54,1,6),(0xe8c48,1,7),(0xe8c08,1,8),(0xe8c3a,1,9),(0xe8b39,1,10),(0xe8b28,1,11),(0xe8ad6,1,12),(0xb249e2,1,40),(0x74548,2,2),(0xe89ef,2,3),(0xe8e4c,2,4),(0xe8bf7,2,5),(0xe89be,2,6),(0xe8931,2,7),(0xe88eb,2,8),(0xe8c20,2,9),(0xe8948,2,10),(0xe8b7f,2,11),(0xe8a2f,2,12),(0x744a6,3,3),(0xe8eda,3,4),(0xe8ccb,3,5),(0xe88bc,3,6),(0xe8d4a,3,7),(0xe88a5,3,8),(0xe8ba6,3,9),(0xe8c73,3,10),(0xe881d,3,11),(0xe8adc,3,12),(0x74573,4,4),(0xe896d,4,5),(0xe8a1a,4,6),(0xe8ca3,4,7),(0xe8b18,4,8),(0xe8afa,4,9),(0xe8bbe,4,10),(0xe89e4,4,11),(0xe89eb,4,12),(0x74663,5,5),(0xe8b5e,5,6),(0xe8a65,5,7),(0xe8a6d,5,8),(0xe8ed8,5,9),(0xe8a07,5,10),(0xe8e6d,5,11),(0xe8b0d,5,12),(0x746ec,6,6),(0xe8c28,6,7),(0xe8df9,6,8),(0xe88e0,6,9),(0xe8d3b,6,10),(0xe8b06,6,11),(0xe8d8c,6,12),(0x7468a,7,7),(0xe8cdf,7,8),(0xe8c22,7,9),(0xe8c30,7,10),(0xe8b5b,7,11),(0xe8b72,7,12),(0x57679a6d,7,49),(0x7474b,8,8),(0xe885d,8,9),(0xe8dcb,8,10),(0xe8a35,8,11),(0xe8d81,8,12),(0x74757,9,9),(0xe8b1b,9,10),(0xe8b12,9,11),(0xe8ad8,9,12),(0x8d9e361,9,43),(0x190222eb1,9,54),(0x74600,10,10),(0xe8c13,10,11),(0xe8c16,10,12),(0x1d4b81c5,10,54),(0x74566,11,11),(0xe8c9b,11,12),(0x299998ab,11,14),(0xcd819fd,11,51),(0x7464d,12,12),(0x1f12328e,12,53),(0x1067d7e,13,22),(0x6c19b6f,13,23),(0x1054e63,13,25),(0x2a91c8d2,13,34),(0x4647a6,13,40),(0xcb286b,13,42),(0x843a1f,14,25),(0x7970b53,14,29),(0x226042cc,14,34),(0xefbf902,14,36),(0x6e61ad56,14,49),(0x164bfdbc,14,54),(0x3c516,15,43),(0x1dc0a5ce,16,45),(0x727669,18,43),(0x131ad8f,20,43),(0xab6e290,20,54),(0x60e6bc,22,43),(0x5e630c4,22,54),(0x67ac82,23,43),(0x3b4b9a5,23,49),(0x2dfd212,24,29),(0x1fade,24,40),(0x380fa83c,24,45),(0x29916695,24,47),(0x8a31bdc,24,49),(0xe157d2f,24,54),(0x2e9516d,25,29),(0x3e7201f,25,47),(0x516f023,25,51),(0x5ddce4,27,43),(0x8df6449,27,47),(0x4d50344,29,31),(0xf22e990,29,35),(0x8da75f,29,43),(0x63c2c5e,29,45),(0x397c30db,29,47),(0x6a81e,29,51),(0x1674da09,31,49),(0x7d9d17,34,38),(0x600a884,34,43),(0xafb064ce,34,45),(0x80937640,34,46),(0x54e98b96,34,47),(0x17f0455f,34,51),(0x19ef2c23,34,53),(0xae450bba,35,49),(0x9b9d99e8,35,54),(0x127e5ed6f,36,47),(0xc2f8c51f,36,51),(0xce3f1a9c,36,53),(0x1f7ce,40,43),(0x6b2ce2,40,46),(0x3bb3cc,40,49),(0x2ade9b,40,53),(0x1ee72c,41,43),(0x396f992,41,47),(0x902a29,41,51),(0x6f297c,42,47),(0x90bed2b,43,49),(0x674f1,43,55),(0x4c23f17f,45,49),(0x479f492c,45,54),(0x13a973f74,47,49),(0xf24d776,47,51),(0x77c8a310,49,51),(0x42cc06a,50,53),(0x1d489584,52,54),(0xb608cf9,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x59007,![29,-31,20,-37,-40,15,15,-33,0,-14,-10,23,14]),(0x13249fa,![2,0,2,-2,-2,1,2,1,0,-1,-4,1,-1]),(0x62c702b,![2,-3,3,-4,-3,1,2,1,0,-2,-3,2,-1]),(0x5dae8,![1,-3,21,13,-3,30,-31,-9,-40,40,-19,8,-16]),(0xf727f,![14,-17,-7,40,-1,-23,16,-9,19,20,-15,32,-7])]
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
theorem conclusion : AffineWireTree.Solves t1861 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1861

namespace W113Vega13.C08.N1866
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1866
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1866.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xf5ba4338f547e8eab120,0x2001100111000,[.raw 2 0x3f5f57f 34 0x13a021936323302c52f02c52d0c2b0129012804a6240a21141f0a1903860e05a319]⟩,⟨2,0x193b0fe79a1533cb1e24,0x1001200111000,[.raw 2 0x1f7f57f 24 0x13a0203c235122b172a05290526322101e61f321a088111]⟩,⟨2,0x21485a08ae3f198483ca,0x100101211000,[.raw 2 0x37ddd7f 25 0x12f021934192d022b012a012932220a160a150a14140e6415]⟩,⟨2,0x49523b8d9b4b8d38b962,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13a021939312b182a08cc23142003ea1e0a1914160a1301fa0e09b015]⟩,⟨2,0x527a44805c8bdfb8ed0,0x1100111200,[.raw 2 0x3f5f57f 34 0x134021936323302c52f02c52d0c2b0129012804a6240a21141f0a1903860e05a319]⟩,⟨2,0xd681fa7dfc6021c5f072,0x100101121000,[.raw 2 0x37dd77f 27 0x12f0205350f340533142d022b0221041d06180a140e0e0a0d2d17]⟩,⟨2,0x94ccb7c2ab957c35c34,0x1101001210011,[.raw 2 0x177ddf5 27 0x193a0536192f012b3c23021d02190c130211140e32013c17013702]⟩,⟨2,0x2cb2a34c5597e1fb449a,0x1001200110001,[.raw 2 0x1f7f5fd 15 0x193a012b012a190701350131012d06]⟩,⟨2,0x94ee3542f8cde50257e0,0x20110101100,[.raw 2 0x3fd775f 23 0x137022d3a2d2f372d022b161d02120211260e020d3713]⟩,⟨2,0xc200a32c28c9c8561c4,0x121101010001,[.raw 2 0x375ddfd 35 0x1c83a01fa3732334b3101af2f092b0328012632230a20018c1d01be0e02f719012d02]⟩,⟨2,0x911e0df3441bffb3cc6,0x2110011000111,[.raw 2 0x35f5fd5 34 0x1936323302c52f02c52d0c2b0129012804a6240a21141f0a1903860e05a319013a02]⟩,⟨2,0x124750e4b4843437dd94,0x1101001210001,[.raw 2 0x177ddfd 32 0x3a93a19391933193203c22f132b092a04a6230a1d1e1202a20e04a617012702]⟩,⟨2,0x40ed0d4b1c4b3255b5b6,0x1121001010011,[.raw 2 0x177ddf5 23 0x2d3a2d2f372d022b161d02120211260e020d3713013702]⟩,⟨2,0x8925ac04a91f6509a956,0x1100121100,[.raw 2 0x3f5f75f 36 0x134021936323302c52f02c52d0c2b0129012804a6240a21141f0a19780e028e0d05a31b]⟩,⟨2,0xc84c0bb3a953d89afca,0x110211000110,[.raw 2 0x35f5fd7 21 0x1350202ac3a092b042a281f28160a14321202c50f]⟩,⟨2,0x23932273c203071bdc1c,0x1010010101210,[.raw 2 0x1df7777 21 0x12d02143414331431142f012b0a1b0211100e2d11]⟩,⟨2,0x29f8676d68978f336cac,0x1001100211010,[.raw 2 0x1f5fd77 28 0x13a02010402ac3702ac2f0d2b072a012602de230a1f01b40e02c511]⟩,⟨2,0x1a2e66df961edd1e6ba0,0x1110011020011,[.raw 2 0x15f5ff5 36 0x1936323302c52f02c52d0c2b0129012804a6240a21141f0a19780e028e0d05a31b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1866.length) := [(0x10f7a9c36ba83a77199c,3,41),(0x1a7cbd73c3ee5e12b4d8,3,42),(0xb225e1e8f162d5e079d8,13,13),(0x30ec5ef4c65aefbe6230,13,25),(0x22db8ad79b835b2d2e2,13,43),(0x39a9f02d2029337f120,13,57),(0x124ca12ce7ced6bd3d8e8,14,14),(0x7f85d7a4eb369abbbdc,14,17),(0x32b1ee65d5d312b63e8,14,25),(0x46d9643f03295ee5bde0,14,28),(0xc3116208f3d5b0df7e8,14,43),(0xb6049ac3fd61f3501b82,14,44),(0x7ea01ba10749bf107e1c,14,57),(0xff8dcc09884f2008a59c,15,49),(0x1001bc8428b18c6ffdcdc,16,31),(0x19cd34a110e7ad5b1f3f2,16,45),(0x751f714ca5532b5011dc,16,58),(0xa0bbe638d759346de3c,17,43),(0x31f8d7c3d8508e316d20,17,57),(0xf472db1221dfb992b60,18,43),(0x6b4ca643addb2777e136,18,54),(0x1e5c907c605c56b38fdf6,19,58),(0x1b5c83737a70191beaa0,20,43),(0x340f9ee90207c495b7a,20,45),(0x1ee1423ab0570376d40,20,51),(0x751f714ca5532b5011dc,23,51),(0x4a4a9d73685639ba4ee0,24,32),(0x2c4b8c02d8130e32c6bec,24,35),(0x231c33579222d4feb1b0,24,45),(0xead217e96e1195eec70c,24,47),(0xc1332f72bbd417ef5720,25,27),(0xed7e98b5c97c4e2036,25,38),(0x6c8dc3809b23470fc6a,25,42),(0xb62bed81c1afbc60f5c,26,26),(0x193848435e1e29cbe12a,26,43),(0x2870ae99e954cad8ae2e6,26,45),(0x3626240473a1a8f9f708,26,46),(0xc81fa85652ca5ec8c6e0,26,51),(0x23d4f2765b32399482c,26,57),(0x710c43c1639824d1694,27,29),(0x23a2b69971bd43d7f7980,27,35),(0x29afaf122b61f6a579e,27,43),(0x14b17f5c8984e8c8a92e,28,43),(0xa772da23ce1a8fa65f00,28,53),(0x227f35caca2cf3fcf940,29,30),(0x516a50551daee710d82,29,38),(0x4a64be910a9b737b2dc,29,42),(0x661f8fbaeeeb4ca56846,29,55),(0x1767f1ba8a83a7ac7fe4,31,43),(0x26b43f17c0630827eceda,31,47),(0x3e028bbebd26c950890c,33,33),(0xa8e508c3ef8c54d62614,33,51),(0xcabc02609fb275b872c8,33,53),(0x3863732bd954cc933f34,33,54),(0xb2b5ecd95a052297f8a,35,42),(0x5cc3a403d47d82662a,38,47),(0x173ff947e126dcdd1a9a,38,52),(0x7f548022900319ed6d9,38,57),(0x28847600257538e200f,40,43),(0x4d47037af5e5f82bbb7d,40,45),(0x19408bc543507afb16cb,40,47),(0x96cf7cd469d69267833,41,47),(0x5121cb7c5201e37c127,41,49),(0x11b5cb038a6edb8188e5,41,58),(0x55504b35643162c58c8,42,45),(0x3723f62f3e8288586c44,42,52),(0x2a6c31446d13a244901a,42,55),(0x82c0bb38094910af548,42,58),(0x2274d5f129537008d22,43,44),(0x1a504049b55dcabea547,43,49),(0x4ff48c6c8d4db04f150,43,57),(0xdd56808b9229c93d51ba,51,52),(0x273b33be9637b7a89cc20,55,55)]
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
theorem conclusion : AffineWireTree.Solves t1866 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1866

namespace W113Vega13.C08.N1867
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1867
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1867.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x14d9ea334509f5ab3a,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1320131012d06013a02]⟩,⟨2,0x2d3d7643baf54b6e38,0x1000100121100,[.raw 2 0x1fdf75f 23 0x130020a3a0539053705340531052d041d0219040d0f13]⟩,⟨2,0x8a604d279d380baa6,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x13202013a0131012d06]⟩,⟨2,0x10bb43c2083cbf61d4,0x2110010001111,[.raw 2 0x35f7f55 6 0x13602013202]⟩,⟨2,0x224e4ed9d601b44040,0x100101211000,[.raw 2 0x37ddd7f 25 0x12f021934192d022b012a012932220a160a150a14140e6415]⟩,⟨2,0xce710178498d129e4,0x1100111200,[.raw 2 0x3f5f57f 34 0x134021936323302c52f02c52d0c2b0129012804a6240a21141f0a1903860e05a319]⟩,⟨2,0x7116c24158405a078,0x110012000111,[.raw 2 0x35f7fd5 10 0x13a0201320131012d06]⟩,⟨2,0x5c40573f189869db4,0x110012001111,[.raw 2 0x35f7f55 10 0x13a0131012d06013202]⟩,⟨2,0xa1d8a0c6874fd652c,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13802013a02]⟩,⟨2,0x63198b635a38697f4,0x101101011002,[.raw 2 0x375dd7f 11 0x13102192d012b012a1907]⟩,⟨2,0xa9c94522b0ebf92e0,0x101101012001,[.raw 2 0x375ddfd 6 0x13102012d02]⟩,⟨2,0x217f02c6c363ee485c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x41a4bb49a42489db8,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1867.length) := [(0x1177d614aa1cf3b8a,3,43),(0x20acdceedeaaa5323c,13,29),(0x45cb11cbe7f9429954,13,45),(0x3b18948539200673b0,13,47),(0xdb243a699baaaf516,13,49),(0x1ff17c386ac1bf687c,13,57),(0x21f7543329ad0fe20,14,50),(0xb04dc9d04aaaa915e,14,51),(0x7abe2b5162851387f4,15,45),(0x4a75793b9f2e8393a,16,43),(0xa0e8aa1fad050bed6a,16,47),(0x11f26642deea7dbfa6,17,51),(0x3196e99647107d0ad8,18,47),(0x379973ef117f034e8,18,57),(0x223076e1057db277a8,19,47),(0x20849a44ef0b5bd5a4,20,29),(0x2276a8100bb99ca20,20,43),(0x1261a3b3eda6cf61e34,20,45),(0x70e8f1bded9cb1b226,20,52),(0x19d8277eae3dd57270,20,57),(0xed771be6b3a6ca46c,22,29),(0x69c0d07dd32eb2722,22,43),(0x1ea523ba4536279238,22,57),(0x1b26d4e943ba1514ba,23,47),(0x2bdf5e11d799203a14,23,57),(0x773dd32efdc23b200,24,45),(0x404d0812970e9a31aa,24,47),(0x1c1dad879bc5d2960,25,25),(0x1325614acfdffd8ab0,25,27),(0x17ed5abc0cbc41ad98,25,29),(0x294fa45fef8a6b508,25,43),(0x7b230dbed071f43bc8,25,50),(0x3f7d37a26976ef5b20,25,55),(0x259bb5f7860a44506c,25,56),(0x19eced820c5f88eee,26,43),(0x2e03f75c8982e86160,26,51),(0x5571b3b2aea4c3d18,26,57),(0x2314cc8d830ef4fd8,28,29),(0x38691b4a908624c888,29,30),(0x51d9968a57f9b8058,29,32),(0x76d12b3ae94a1b180,29,33),(0x32a8dd013aa8ac770,29,40),(0x6fe682a47f0ce46ea,29,43),(0x4e70cbca43e57b786,29,45),(0x597594719e071d95f0,30,49),(0x3c5a055bde25a7dc8,31,43),(0x222e5ec6f455bd24d6,31,47),(0x504b2c89e1b0d79a7c,31,53),(0x56921cf8b8d0c3bd9c,32,49),(0x54a4413a1c484dafc,32,50),(0x539fad540f8d2cb1cc,32,51),(0x2d63bd04e29fc538d2,33,47),(0x18e6b759af48d3b74e,33,49),(0x3547204d0f8b5d03de,33,51),(0x443b5dc887bae4c144,33,57),(0x136e8320966e394656,35,51),(0x10e626981f983b8a216,36,53),(0x8b3dc98806dc17b97,38,49),(0x6bf68a0c75ded3ca32,39,53),(0x371053950fbf7ee9,40,43),(0x1c0a303c4d703ca2d,40,49),(0x295dbc69e389254f8,40,57),(0x1d086cd7b4fc7183b,41,52),(0x581bbb0a4c424415,42,52),(0x3f36b7839b4393cee,43,47),(0x936334e009af014b1,43,49),(0x63f787a3341505a53,43,56),(0x1ef2a9be2b89b1e3,43,57),(0x1ce35aa8e9ae7f3d6b,45,56),(0x4cafc4b811eb78c104,45,57),(0x14c4fd16137fc30a94,46,51),(0xf96bcbdad40a5f484,47,49),(0x57e4ce5bdec5728c8c,50,52),(0xe6065320f341c0487,51,52),(0xedf493e8316b75fbb,51,58),(0x2abc949946dd1f1592,53,55),(0x5711ce1fcdedcec9a,53,56),(0x93bd734d0ed0102138,55,55),(0x2cd287c5b1f312a475,56,58)]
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
theorem conclusion : AffineWireTree.Solves t1867 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1867

namespace W113Vega13.C08.N1869
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1869
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1869.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x25c11000c2c1a0c3b290dc,0x1000210101100,[.raw 2 0x1ff775f 23 0x13a0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x86e8a46c6c7bade51418,0x1001210101100,[.raw 2 0x1f7775f 26 0x13a02090401963901962f062b01290a213c1d3c103c0d02c511]⟩,⟨2,0x2cad3d7a321ab9bca04b7e,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13a02012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0xcaea35e090c35644fd3b2,0x1100111200,[.raw 2 0x3f5f57f 34 0x13402323a4b391936323301af2f642d062b0128141f0a191e1001960e1e0d02ac1b]⟩,⟨2,0x23b418b2ff1b1d35dd89b0,0x100101211000,[.raw 2 0x37ddd7f 25 0x12f021934192d022b012a012932220a160a150a14140e6415]⟩,⟨2,0x29070a80fc00799c360e2a,0x1100121100,[.raw 2 0x3f5f75f 34 0x13402323a4b391936323301af2f642d062b0128141f0a191e101e0e01960d02ac1b]⟩,⟨2,0x99cfab93bd9c1dd18394,0x111001010211,[.raw 2 0x357ddf5 29 0x41342d2f052e322d022b142306210220181d0219300e040d4b19013a02]⟩,⟨2,0x8f63843f8021c58af5a2a,0x111001210011,[.raw 2 0x357ddf5 29 0x12902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17013a02]⟩,⟨2,0x3d24df0c208d236a3056,0x110201010011,[.raw 2 0x35fddf5 26 0x1963901962f062b01290a213c1d3c103c0d02c511013a020904]⟩,⟨2,0x5769508f691153a0dc51e,0x101101010201,[.raw 2 0x375ddfd 21 0x143414331431142f012b0a1b0211100e2d11012d02]⟩,⟨2,0x7e9f00a824f056a6c65c4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x63927b0456b4f3958f584,0x101101011002,[.raw 2 0x375dd7f 11 0x13102192d012b012a1907]⟩,⟨2,0x1576071349b6d2af103952,0x100201111000,[.raw 2 0x37fd57f 34 0x12f0207cf3a32332e2b012a1e1f03ae1d1418141703d6140a12141003cc0e08fe19]⟩,⟨2,0x9c0f4172b19a88e6c006a,0x1011210000111,[.raw 2 0x1d77fd5 34 0x7cf3a32332e2b012a1e1f03ae1d1418141703d6140a12141003cc0e08fe19012f02]⟩,⟨2,0x3a0173332780d2533a994,0x110201000111,[.raw 2 0x35fdfd5 8 0x139020b04013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1869.length) := [(0x9eb704af0fb0403e19828,3,16),(0xff9da832381f394cb8650,3,41),(0x100c00df20ee80e2eab8c,13,25),(0x2c608fc1b2795d77871548,13,35),(0x8f393409013c696a92ba,13,40),(0x207b27d38477745cfd8aa0,13,47),(0x29cbee75c49da623051ed4,14,25),(0x445e936f6ec5c3d89fee0,14,31),(0x119a3bfd5c616d288faec,14,40),(0x8d1986a1956b20e94be4,15,25),(0x2b36a8a7b131c0bf6b926,15,49),(0x2ea8181f08f0e2e20eac,16,43),(0x118fcf7a745a16321a3bee,16,45),(0x29cf2c9fae4231149c018,17,25),(0xe8be8fa02b324f6f3d272,17,47),(0x19c23668ee058b8b49336c,18,54),(0x61c2501673a5ddde5d9c,19,25),(0x3613726010798b2fb3a64,19,49),(0x7a087660759e230259fc30,20,35),(0x4181810f135f46d1af27a,20,43),(0xc8290b938357ef7782a06e,20,45),(0x6805370196979bdd776b2,20,52),(0x1b22bff36246fc92362c24,21,29),(0x1035081cde981acc557694,22,26),(0x389240f6157f112f02a450,22,29),(0x5e7b1167f86b88c52270e,22,43),(0x1e6bc400af22e664c13f2,23,43),(0x1eb9f5e49a388531863ff8,23,46),(0x7cc261a42ce89895a1d50,23,51),(0xe8e946644ddbaef509218,23,53),(0x119b6e2546b90eed4d61d8,24,25),(0x5de5b8ed8e2d59424ac054,24,35),(0xe1e603cea4f972fd91128,25,29),(0x21f70db77b076989494a,25,41),(0x22ce8b6f459ead7a062e6,25,43),(0x4e29ddb3e773c9d725020,25,51),(0x2b57368b21c5430aee48,26,26),(0x2b85dfc37d15210f10034e,26,45),(0x3613726010798b2fb3a64,27,35),(0xeea899f24c5fc696ece,27,57),(0x1e3fee5cfd651a380a9f2,28,43),(0x4210fec99a9fc008e7430c,29,29),(0xb718faa2b9d74e7e99d9c,29,30),(0x15be5087787f6f5e8d51b4,29,57),(0x5c1637efb6344003a7ae,30,43),(0xc1052fa521abc41e03e94,30,57),(0x20883fe6d4495977aa926e,31,45),(0x1274a68585be3da46b70a0,31,54),(0xf6049c98d7bbfd0e2a7e,32,43),(0xff8337ca58b0506e6805e,32,49),(0xf69daf827c229dda5f7c,32,52),(0x103c848d0336f150716fa4,32,53),(0x1010774d359c14cbbbc1f0,33,33),(0xa8e0641e33399733cd76,33,43),(0x6df634fe52a33fe127e224,33,46),(0x6c0575621f432f1b2dd8e0,33,47),(0x52a42226aa1a1c1bcb972,35,40),(0xe8341fb0ef3121f1d4564,35,41),(0x9cdfea08d3d90e89e970,38,47),(0x1762ad9d90c09832152d,38,52),(0x2d8b750d92f1c646ebcb3,38,58),(0xa1e43c73ed633deee62,40,43),(0x4eb9b493641dd63510c7e,40,45),(0x20416210aa5770d3b98ce,40,53),(0x2e1c2f4b2dcc18fd0e8b,40,54),(0x1bd33d6c6474a06843b9,41,43),(0x9fc6e9a7855de79203a5c,41,47),(0x5ce7838a276cde965577f,41,49),(0xae7b014c42ac7f3ddc59b,42,45),(0x9bca3b63195d20fbaeb9f,42,52),(0x8b9f5a25c778fb57dec45,42,57),(0x2c97bb6e9861fd41925,43,43),(0x5d770bc3cbf5d466b0a54,43,45),(0x22879eb95c68447b723a72,51,57),(0xafed31e8cb59919e051164,52,52),(0x5042c644f3732a8981ba3d,54,54)]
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
theorem conclusion : AffineWireTree.Solves t1869 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1869

namespace W113Vega13.C08.N1870
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1870
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1870.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x11075c643d011b1a022,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13202013602]⟩,⟨2,0x1b39220f240b585dc02,0x20110101100,[.raw 2 0x3fd775f 8 0x13702013a020c04]⟩,⟨2,0xa717bcf54c22187c36,0x1121001010011,[.raw 2 0x177ddf5 8 0x13a020c04013702]⟩,⟨2,0x2872937bf8818d25862,0x121001010011,[.raw 2 0x377ddf5 8 0x13a020137020c04]⟩,⟨2,0x1df60703811538c7884,0x1100111200,[.raw 2 0x3f5f57f 36 0x1340219391936323301af2f01962d062b012801c824141f0a190a1001be0e0a0d02de1b]⟩,⟨2,0x2eb1fe4ca6bb8317a96,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002013a020704]⟩,⟨2,0x16681a27f2e6050c848,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f02193a192d092b032a012602de220a1a0a1646155014460e03a917]⟩,⟨2,0x6c1cba5a9f2306d6ea,0x1000110121100,[.raw 2 0x1fd775f 29 0x1936193519330530192f192d012b021f021916180a17020f5519013a02]⟩,⟨2,0x1822db50a5a17676236,0x101101011002,[.raw 2 0x375dd7f 11 0x13102192d012b012a1907]⟩,⟨2,0x1dc813af06fee00fc7e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x68ca6ca072fd5694e6,0x2110010001111,[.raw 2 0x35f7f55 6 0x13602013202]⟩,⟨2,0x4e65b886a47636633a,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020c04013a02]⟩,⟨2,0x228c4dc79111713bcb8,0x100101121000,[.raw 2 0x37dd77f 27 0x12f0205350f340533142d022b0221041d06180a140e0e0a0d2d17]⟩,⟨2,0x101cbaa99b6c6695fc0,0x1100121100,[.raw 2 0x3f5f75f 36 0x1340219391936323301af2f01962d062b012801c824141f0a190a10320e01960d02de1b]⟩,⟨2,0x58d6d58d61bdfd0352,0x1001210111000,[.raw 2 0x1f7757f 8 0x138020139020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1870.length) := [(0x56ea3d79cdb6bbaf20c,3,29),(0xeea92cb7dd854da104,13,13),(0x384f94434438e2343a,13,45),(0x5b4c2f783dfdff9bd5e,13,49),(0x24d6bacd85752902d6c,14,25),(0x1ee6f4f5b73e09949f0,14,48),(0x229bb135bef149471aa,14,51),(0x17738a90814400c51c8,16,31),(0x1cbb997ec3a869d262,16,43),(0xca9519595edf7a9d4,16,45),(0xa0bb051cfa12604f714,16,47),(0x2f1dfdf1366f45ef58e,16,54),(0x2f1dfdf1366f45ef58e,16,55),(0x4d7e659f9a909a54830,17,51),(0x198ccb5f75fa4b3d36,18,43),(0x22dbe4c4ea38112103a,18,46),(0x160240e97de0005e272,18,53),(0x2970400b4b28cc166b4,19,47),(0x77e1f9b88341a03fc98,20,45),(0x61aa7b071571e83dc54,20,52),(0xcb037806d1d99a2c18,22,25),(0x4dae03bc2c232498380,22,34),(0x44843d920aa134db24,22,43),(0x17ce655dd252424e7e0,22,52),(0x3d6f052da2a1b622e78,24,25),(0x9e7ecb047e20323fcb0,24,35),(0x730397d1ae9ca4d49de,24,47),(0x3035a1f75ee9bcd814,25,25),(0x37af86c79b3b44fc2d8,25,29),(0x12d6b76e5205dacf94,25,40),(0x38b4e6cf26c44b0d5a,25,42),(0x4471d52a7fca595fd58,25,49),(0x122b66f82135e7ed73a,25,52),(0x2871664807444ba760,26,43),(0x1813fb8d2c24cba1916,26,52),(0x2a3aaddb2060d889b42,27,47),(0x535153cb5108b7a08c8,27,57),(0x15a7dc64749afc3084,28,43),(0x16140d32fae886cafc,29,49),(0x75d9804414b2365d938,29,58),(0x560ab313a89bfb2618,31,34),(0x1b67c214b46d3a69ae,31,42),(0x255955f8a07070a5d7c,31,46),(0x93c50bb19f86fd123ce,31,47),(0x430133fa770ad41cb74,31,51),(0x1b2e9fe7ffb1a88b7ec,32,51),(0x930bde122a287086af4,33,49),(0x28d7d762b2c9b9bbefc,33,51),(0x24cd302750eef343fe,34,43),(0xc3260819e150a36da2,38,49),(0x319c096e0bb5074143,39,43),(0x7b9f41f286a2f7817,40,43),(0x6d581d455ad05d92b2,40,53),(0x158a147ce8b7b3338,41,43),(0xd3967a970958eb39c0,41,45),(0xbb4062ba9c1a51ae99,41,47),(0x2e85a57e6e99c3a5d,42,43),(0x3821279665aaa7337b,42,55),(0x4a1b5b92e7fa9a8a04,42,57),(0x4ec796d875b09064a5,43,44),(0x355965986fae210f7a,43,46),(0x9c2448e474ec6c3f91,43,47),(0x5a521b9bc465dbeca09,44,49),(0x5c256474f487a2b78d,45,51),(0x2ebb62f0f846abc968a,46,48),(0x1dcd5458c3e47cb6d7,46,51),(0x5a258d33c344f88dcd4,46,57),(0x6af898ff15a281e2682,47,49),(0x3c48b6435290087c79a,47,53),(0x689568883608a38a7c5,48,51),(0x208e34fd0a35be628b1,51,57),(0x4a990fcc55ad960f1e6,52,52),(0x34fa392b3bd351cdb24,53,57),(0xf83fc6d66e7f3a5c758,54,54),(0x36c1c9424f5390f6725,55,55),(0xc383417f42614ddde43,56,58)]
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
theorem conclusion : AffineWireTree.Solves t1870 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1870

namespace W113Vega13.C08.N1871
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1871
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1871.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x19ad6,0x1001102111000,[.raw 2 0x1f5f57f 12 0x1320131012d060138020704]⟩,⟨2,0x5bf30,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201380209020706]⟩,⟨2,87964,0x1100111200,[.raw 2 0x3f5f57f 30 0x13402193819363233322f322d012b01283224141f0a193c0e0a0d019619]⟩,⟨2,0x20b8f,0x101101012001,[.raw 2 0x375ddfd 6 0x13102012d02]⟩,⟨2,0x39932,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,48251,0x1110010001211,[.raw 2 0x15f7f75 29 0x136024b381937193564344b32192f012b01260a1b14190a180a0e7d19]⟩,⟨2,12131,0x110012001111,[.raw 2 0x35f7f55 12 0x1380131012d020708013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1871.length) := [(20599,0,0),(41492,0,1),(42108,0,2),(40229,0,3),(40057,0,4),(41505,0,5),(41328,0,6),(41758,0,7),(41338,0,8),(40885,0,9),(40324,0,10),(41278,0,11),(40624,0,12),(20571,1,1),(40691,1,2),(41654,1,3),(42338,1,4),(40752,1,5),(40806,1,6),(40549,1,7),(40833,1,8),(41128,1,9),(41548,1,10),(40856,1,11),(41409,1,12),(0xb3c9b,1,45),(20408,2,2),(40742,2,3),(41636,2,4),(41180,2,5),(41236,2,6),(41290,2,7),(41074,2,8),(41033,2,9),(40784,2,10),(41100,2,11),(40849,2,12),(21382,3,3),(42282,3,4),(40526,3,5),(40643,3,6),(40118,3,7),(40808,3,8),(41379,3,9),(42569,3,10),(40947,3,11),(42103,3,12),(63681,3,24),(0x13cb96,3,34),(20964,4,4),(40504,4,5),(40382,4,6),(40055,4,7),(40702,4,8),(41050,4,9),(42028,4,10),(40737,4,11),(41793,4,12),(20795,5,5),(41595,5,6),(41823,5,7),(41483,5,8),(41235,5,9),(40679,5,10),(41435,5,11),(40848,5,12),(20778,6,6),(41809,6,7),(41476,6,8),(41230,6,9),(40750,6,10),(41428,6,11),(40899,6,12),(21096,7,7),(41643,7,8),(41191,7,9),(40315,7,10),(41532,7,11),(40589,7,12),(541,7,40),(20711,8,8),(41283,8,9),(40936,8,10),(41384,8,11),(40995,8,12),(20665,9,9),(41402,9,10),(41277,9,11),(41347,9,12),(21161,10,10),(40988,10,11),(41953,10,12),(20684,11,11),(41026,11,12),(20882,12,12),(75460,12,43),(0x192b2,13,18),(0x2a7eb,13,22),(63971,13,25),(0x114b26,13,34),(0x176636,13,36),(15097,13,43),(73005,13,45),(0x31ffd,13,47),(0xce9ca,13,50),(54954,13,51),(0x20fb76,14,49),(47622,15,47),(15637,16,43),(0xde0cd,16,47),(0x3f4a3,18,47),(0x1890f,20,24),(6436,20,43),(0x2abf0,20,47),(0x95625,23,47),(64642,24,29),(0x33b71,24,34),(0x1a6ab,24,36),(1970,24,40),(10999,24,43),(0x173e2b,24,45),(0x5ac1a,24,47),(0x53ebf,24,50),(0x22a32,25,29),(4652,25,35),(8050,25,40),(0x676a6,25,49),(24583,25,50),(0x296fe,25,51),(67897,25,52),(0x18d53,25,56),(0x1cadb,29,31),(0x291a8,29,45),(0x118adb,29,47),(0x562cb,29,55),(0x2c701,31,47),(0x1da434,34,35),(0x1a16a,34,43),(0x2881cf,34,45),(0x264018,34,52),(0x69625,34,55),(0x2078be,34,56),(0x24e299,35,49),(0x2d9c16,35,50),(0x12d18e,36,46),(0x1cf7d6,36,47),(0x1be697,36,52),(0x12b4f8,36,53),(0x40b8d,37,56),(211,40,43),(9054,41,56),(30493,42,56),(64533,43,48),(0x2eefd,43,49),(11528,43,54),(0xa16b6,44,49),(0x4fcea,45,45),(0x8a631,45,51),(0x2338d,46,50),(0x1d7751,47,48),(0x1efb1f,47,49),(0xfba21,47,54),(0xcbd53,49,50),(0x211688,49,52),(0x61202,49,53),(0x15a4a3,49,55),(0x20c252,50,52),(0x4882c,50,56),(0x6b637,51,53),(0x401a2,53,55),(0x47012,55,55),(0x3b5a9,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1269,![23,-17,8,-40,-33,19,18,31,12,-3,-33,10,-23]),(60541,![1,-3,1,1,-1,1,1,-1,-4,0,-1,3,4]),(7832,![0,3,3,-3,1,-2,1,-4,0,-2,-3,0,1])]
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
theorem conclusion : AffineWireTree.Solves t1871 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1871

namespace W113Vega13.C08.N1872
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1872
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1872.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x36d72,0x1100111200,[.raw 2 0x3f5f57f 30 0x134021937323301af2f01c82d072b0129012801fa241e1f01d20e02f715]⟩,⟨2,0x23c34,0x101101012001,[.raw 2 0x375ddfd 6 0x13102012d02]⟩,⟨2,0x6d963,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,29137,0x2001101110000,[.raw 2 0x3f5d5ff 6 0x13202013602]⟩,⟨2,0x21bfe,0x100101211000,[.raw 2 0x37ddd7f 25 0x12f021934192d022b022a32220a160a150a140a0e0a0d6415]⟩,⟨2,2624,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013702]⟩,⟨2,10024,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1872.length) := [(4014,0,0),(5687,0,1),(7011,0,2),(5906,0,3),(5820,0,4),(6347,0,5),(5727,0,6),(6477,0,7),(7561,0,8),(7150,0,9),(6726,0,10),(5536,0,11),(5963,0,12),(3678,1,1),(6415,1,2),(6692,1,3),(5481,1,4),(6413,1,5),(6470,1,6),(6499,1,7),(6352,1,8),(7279,1,9),(6835,1,10),(6351,1,11),(6877,1,12),(3388,2,2),(6080,2,3),(5511,2,4),(6685,2,5),(6409,2,6),(6390,2,7),(6976,2,8),(6392,2,9),(6395,2,10),(6311,2,11),(6007,2,12),(3402,3,3),(6620,3,4),(6173,3,5),(6476,3,6),(6524,3,7),(6239,3,8),(6253,3,9),(6326,3,10),(6592,3,11),(6925,3,12),(0x30118d,3,49),(0x55e24,3,52),(4736,4,4),(6020,4,5),(6597,4,6),(6352,4,7),(4920,4,8),(5628,4,9),(6107,4,10),(6757,4,11),(6710,4,12),(3417,5,5),(6614,5,6),(6172,5,7),(6301,5,8),(6330,5,9),(6391,5,10),(6625,5,11),(5870,5,12),(3401,6,6),(6302,6,7),(6073,6,8),(5821,6,9),(6236,6,10),(6952,6,11),(6334,6,12),(3165,7,7),(6724,7,8),(5798,7,9),(6251,7,10),(6569,7,11),(6677,7,12),(0x1421ab,7,35),(0x174797,7,49),(4013,8,8),(6087,8,9),(6238,8,10),(6042,8,11),(6375,8,12),(4521,9,9),(7318,9,10),(5450,9,11),(6126,9,12),(59719,9,43),(0x694c3f,9,50),(3299,10,10),(6086,10,11),(6281,10,12),(3551,11,11),(6493,11,12),(3611,12,12),(11205,13,43),(0x870e7,13,49),(0x7e817,13,50),(0xb8138,14,39),(27273,14,43),(0x9d7b7,14,47),(0x9d492,14,53),(0x605d2,16,47),(34831,17,43),(15288,18,43),(47482,18,53),(8332,22,29),(0x29bd9,22,53),(31065,23,29),(0x2b5a4,24,35),(606,24,40),(0x2cbfd,24,45),(58617,24,50),(28267,25,29),(5691,25,32),(0x2aac5,25,35),(212,25,38),(1131,25,40),(0x1aa0d,25,52),(1014,28,43),(67883,29,31),(0x37e32,29,35),(2070,29,43),(0x4a4ed,29,47),(0x76c85,30,49),(0x4d15c,31,34),(45791,31,37),(5508,32,47),(0x27eda,34,43),(0x6d308f,34,45),(0x47790f,35,49),(0x14229a,35,53),(0x172247,36,36),(0x1710b0,36,47),(0x4ac4c,36,51),(47290,37,43),(0x30dc7,37,47),(2348,38,43),(6665,38,49),(331,38,50),(13417,39,40),(0x6ecce,39,49),(0x9c5c0,39,51),(8373,40,50),(68,40,51),(5839,40,52),(42655,42,47),(12021,42,53),(2524,43,43),(0x1aa47,43,49),(0x18907,43,55),(0x3bf2a,45,49),(80537,45,51),(0x722bb,46,47),(0x3fd20,46,49),(0x161d6b,47,47),(0x2219b,47,51),(0x128ab0,47,53),(50155,47,54),(0x1c809b,49,52),(0x15cce3,49,53),(0x18983,50,50),(0x17768c,50,52),(0x18c69,50,55),(0x2c40d,51,53),(0x3eb23,52,55),(43609,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(33965,![1,0,0,-2,-1,3,3,2,-2,2,-1,0,-4]),(70,![10,3,4,-20,-10,27,26,20,-22,17,-13,0,-40]),(51922,![3,2,-2,-1,-2,-1,2,2,4,-4,-1,-1,0]),(976,![31,10,5,-4,-24,-8,-20,-6,17,40,14,-25,-1]),(451,![33,-18,24,-16,-36,12,0,7,40,-27,-11,-1,-21]),(1065,![4,-1,8,-20,-7,28,13,-9,-27,33,6,-1,-40])]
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
theorem conclusion : AffineWireTree.Solves t1872 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1872

namespace W113Vega13.C08.N1874
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1874
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1874.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1746cc9,0x1101201010001,[.raw 2 0x177ddfd 12 0x13401330131020908012702]⟩,⟨2,0x1c79d4f8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020134020904]⟩,⟨2,0xaf4fda3,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f02192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,0x6bc773f,0x101101011002,[.raw 2 0x375dd7f 11 0x13102192d012b012a1907]⟩,⟨2,0x1c59e0d,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x6ed4921,0x2101101010001,[.raw 2 0x375ddfd 12 0x13401330131020908012d02]⟩,⟨2,0x2a65ab4,0x1101001210001,[.raw 2 0x177ddfd 14 0x13401330131022302090a012702]⟩,⟨2,0xa1d17b,0x110211001011,[.raw 2 0x35f5f75 12 0x13401310127060133020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1874.length) := [(0x41cf5,0,0),(0x83c2a,0,1),(0x84000,0,2),(0x83d03,0,3),(0x83a5d,0,4),(0x83c42,0,5),(0x83deb,0,6),(0x83c7d,0,7),(0x83f76,0,8),(0x839e9,0,9),(0x83ca1,0,10),(0x84168,0,11),(0x841a9,0,12),(0x42143,1,1),(0x83746,1,2),(0x8409b,1,3),(0x8417b,1,4),(0x83efc,1,5),(0x83a9b,1,6),(0x84193,1,7),(0x83b62,1,8),(0x8429f,1,9),(0x8415d,1,10),(0x83982,1,11),(0x83d2f,1,12),(0x420b8,2,2),(0x8397b,2,3),(0x83d75,2,4),(0x83bc2,2,5),(0x83cd6,2,6),(0x83b7b,2,7),(0x83c8d,2,8),(0x83915,2,9),(0x83af1,2,10),(0x8414e,2,11),(0x83f61,2,12),(0x7151ed7a,2,50),(0x42127,3,3),(0x840f0,3,4),(0x83fab,3,5),(0x838e7,3,6),(0x83d80,3,7),(0x839a0,3,8),(0x8418c,3,9),(0x83f64,3,10),(0x83c29,3,11),(0x83e9e,3,12),(0x69f0db8e,3,24),(0x3a4f2d76,3,29),(0x41c76,4,4),(0x841ea,4,5),(0x83f04,4,6),(0x83f64,4,7),(0x83e23,4,8),(0x8433b,4,9),(0x83f48,4,10),(0x83a4c,4,11),(0x83b22,4,12),(0x41d6f,5,5),(0x837b5,5,6),(0x83c4a,5,7),(0x83df8,5,8),(0x83c07,5,9),(0x83e4a,5,10),(0x83e25,5,11),(0x84120,5,12),(0x4208b,6,6),(0x83d74,6,7),(0x83fbb,6,8),(0x836f9,6,9),(0x83c81,6,10),(0x84276,6,11),(0x83fd4,6,12),(0x161dbf26,6,29),(0x4206a,7,7),(0x840ee,7,8),(0x83fce,7,9),(0x84032,7,10),(0x838e7,7,11),(0x83aa8,7,12),(0x41e59,8,8),(0x84064,8,9),(0x83ee5,8,10),(0x83c33,8,11),(0x83a68,8,12),(0x4200b,9,9),(0x841c4,9,10),(0x83924,9,11),(0x83e6a,9,12),(0x1a3543a,9,25),(0x5bda812b,9,39),(0x3526000,9,43),(0x9554e1dc,9,50),(0x42017,10,10),(0x83927,10,11),(0x83b26,10,12),(0x4207b,11,11),(0x83c79,11,12),(0x41cfc,12,12),(0x91ce2,13,43),(0xd085645,14,47),(0x198a1e0a,14,49),(0x244ee4e,20,24),(0x1a58a3c,20,43),(0x1906fc0f,20,47),(0xe661a52,20,51),(0x123aec1,22,24),(0xd0ea39,22,29),(0x23fd976,23,29),(0xbd713a,24,25),(0x1ed61710,24,39),(0x1460339,24,43),(0x69d9fb6,24,45),(0x36ed351e,24,47),(0x22906d6a,24,50),(0x1d55de47,24,52),(0x7df57b4,25,35),(0x16c6d0,25,38),(0x18de41,25,43),(0x60658f,25,50),(0xcb93f32,27,47),(0x31e92ad,27,50),(0x6bc6b19,29,35),(0x1e3fe2d9,29,39),(0x90db0,29,40),(0x12de105,29,43),(0x32ccdace,29,47),(0xca75c73,29,49),(0x1a0946e6,29,50),(0x33e5599d,29,52),(0x11f07ca1,31,47),(0x458ce9eb,32,34),(0xc0b2b57,32,39),(0x1b2f0d34,32,49),(0x23d83691,32,52),(0x3e5b631e,34,35),(0x564aee5,34,43),(0x3824d300,34,45),(0xb4a4fbe3,34,53),(0xfc367a0,35,39),(0x4a17429e,35,49),(0x2e1ec446,35,50),(0xdb70be64,35,52),(0x3ad2a2,38,47),(0x1c27cd1,38,49),(0x1fbe7d8,38,52),(0x15600df0,39,45),(0x74e193c4,39,46),(0x12bdac24,39,51),(0x1bf40cac,39,53),(0x98ef1,43,43),(0x2b2a4b2,43,49),(0x33e3cba,43,50),(0x3ccfb65,43,52),(0x18cce9e1,44,49),(0xee6aafa,44,50),(0x2d760263,44,52),(0x99682d5b,46,49),(0x29093f66,46,50),(0x6b588086,47,47),(0x5cb2fd65,47,49),(0x88c38260,47,51),(0x9fdc3c4d,47,52),(0x743d801a,49,53),(0x5634eff,50,53),(0xa29ac0e,51,51),(0xa018549d,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x9f7d3,![7,0,-29,14,6,33,6,11,-40,26,16,-8,-20]),(0xc7e97,![8,-23,40,-38,-17,-18,18,1,38,-21,-13,-5,-14]),(0x3ecf766,![1,-1,-1,-4,0,1,2,1,-4,-1,-1,3,1]),(0x61084,![15,-25,33,13,-4,15,-40,-36,-19,-8,-21,10,17]),(0x42cb6,![21,4,27,-3,-33,25,31,-5,6,18,-14,-27,-40]),(0xc2012,![14,-6,-15,-7,-3,13,3,10,-40,28,0,14,6]),(0x6c007,![14,-26,15,-16,-17,-10,29,-23,-10,-37,-25,40,13])]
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
theorem conclusion : AffineWireTree.Solves t1874 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1874

namespace W113Vega13.C08.N1876
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1876
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1876.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x7e5924a2471255d5a,0x2001100111000,[.raw 2 0x3f5f57f 30 0x1360264345f30042b0221021f261e0219021502110210020f500e01cd19]⟩,⟨2,0x3d32af2c1840f3158,0x1001200111000,[.raw 2 0x1f7f57f 19 0x136021933012b012a141f0a1e0a1b0a0d4b0f]⟩,⟨2,0x18bf002daf72d373a,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020134020904]⟩,⟨2,0x6203f4e0e4a23808c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020134020904]⟩,⟨2,0xc9d48178f8469a9c,0x1000200110100,[.raw 2 0x1fff5df 12 0x13302013401310127020908]⟩,⟨2,0x541427f0a0f9eff4,0x100100211100,[.raw 2 0x37dfd5f 21 0x12e0205350534052d021d02190217021602150f11]⟩,⟨2,0x233bfe918ecad8c1e,0x110211000111,[.raw 2 0x35f5fd5 19 0x1933012b012a141f0a1e0a1b0a0d4b0f013602]⟩,⟨2,0xd7b81adc16db8b28,0x2110011000111,[.raw 2 0x35f5fd5 30 0x64345f30042b0221021f261e0219021502110210020f500e01cd19013602]⟩,⟨2,0xa8f9c5fdf8c4a842,0x110211001011,[.raw 2 0x35f5f75 12 0x13401310127060133020904]⟩,⟨2,0x119e9ffe3b2f6b86a,0x111211001011,[.raw 2 0x3575f75 12 0x13401310127020908013302]⟩,⟨2,0xce74d04c52afaf48,0x1101001210001,[.raw 2 0x177ddfd 27 0x14360a35053405330f2f0a2e012b1e2304190612120e2817012702]⟩,⟨2,0x2ae062e3c9c20d45c,0x1101201010001,[.raw 2 0x177ddfd 30 0x4b3619357d3401963301e131012b01290a1d14180a133c0e01fa17012702]⟩,⟨2,0x79a15f3066846a1e,0x1100201010001,[.raw 2 0x17fddfd 12 0x13401330131060127020904]⟩,⟨2,0x265bbf45b89dc062,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x8ef26d34a64524cc,0x1011010020111,[.raw 2 0x1d77fd5 34 0x193303db2d162b02260a2101be1d0a1b141a01b4181e1401c80e140d04a619012f02]⟩,⟨2,0x154175edcf82b5296,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x5b342336686b74830,0x100101121000,[.raw 2 0x37dd77f 34 0x12f02193303db2d162b02260a2101be1d0a1b141a01b4181e1401c80e140d04a619]⟩,⟨2,0x4532def63ae914f2,0x1000010210111,[.raw 2 0x1ff7dd5 31 0x5340f330f2e0f2d012b021f041b041a0a190410040e231701350131012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1876.length) := [(0x8edb1517e446c578,1,38),(0x17997aca09011fa568,3,16),(0xb42a606698a8dd4a,9,41),(0x2e9f6da243e7ee4b8,13,13),(0xf73fc8eae0704b00,13,26),(0xca432786ab77ee0,13,43),(0x93dea1dc08cd7c27e,13,45),(0x135f3e6246d3420f90,13,49),(0x92c649adbd47cb1b0,14,14),(0x150509fc283e7bfd0,14,25),(0x2e474e5a29187a7718,14,35),(0x398f74d478b4dce30,15,45),(0x1587440205d2ffdec,15,49),(0x233b8dbaf7242978,16,43),(0x148e6816cca1f968e,16,45),(0x16af9a6159a936c968,17,54),(0xb7586f7fca9fea74,18,43),(0x22283039c165897b2,18,46),(0x1dfe00a8c11767910,20,25),(0xcb0ef31add6637a6,20,43),(0xa8900c5e944164f4,20,45),(0x36aac6391bbd9b7d0,21,29),(0x21131a401678b1cc,22,43),(0x8e6458ab466174a6a,22,45),(0x1625bab5b9a704f3a,22,51),(0x59b6d74aa3beed8c,24,25),(0x1bf5e3fc707456ff0,24,34),(0xca37a1db765223ac6,24,39),(0x308f78983e667a88,24,41),(0x8854ea110e9a61446,24,53),(0xa8284fe141f3dfe8,25,25),(0x15001533b662d83bc,25,27),(0x1ea0423db8795eff4,25,29),(0x44dd374e6abb5640,25,43),(0x3ce442642d4246be,25,51),(0xfff3983afc6bd4ec,26,26),(0x52f5d0c8a6c768a6,26,43),(0x630e5f10e4e6f4acc,26,45),(0x3c097bf3ee2f8c87a,26,52),(0x232df5de25e109304,27,29),(0x5efebd816376619e2,27,39),(0x11db62a2fc88d8af0,29,29),(0x31e34a5a312383e60,29,30),(0x23301144ba0c5cac0,29,32),(0x4632d7ec4d526f86,29,41),(0xe80d13b1c00d8f6,29,42),(0x57883f79374dca36,29,43),(0x232dab5d55553371c,30,31),(0xc2cd9d1a9a7b6dbb0,30,39),(0x5d674aab0caac7d0,30,43),(0xb15301fa56d6edc0,31,43),(0x52da2114c68881a4a,31,46),(0x871cd30e9a19d6068,31,47),(0xfd706c800e6303a8,32,34),(0x6829a523d5e9b968,32,52),(0x2efd6fbde4cee08a0,33,34),(0x9713ef3a1e281331a,33,45),(0xbdb33da4aec658534,33,46),(0xb5500fe684faf8d42,33,52),(0x1e619e00e59ca69a,35,38),(0x10b8cab56b8ec812,38,39),(0xa69c7ea07fc3ecdd8,39,39),(0x2b0e46cdeea55cc1,39,41),(0x120a1ff36cb77333,40,43),(0xcc15e851827095a6,40,45),(0x1e66c7e929db489b,41,43),(0x167cd7ae4d52e9ec7,41,44),(0x3a785312a5ac702aa,41,45),(0x6b49882e3fa9c85b,41,49),(0xb5de3b68dac955af,42,44),(0x7be4a3acdbc24133,42,47),(0xb6243563660e9bd1,43,49),(0x972c46e1fca643366,50,53),(0x147e96a9acfe094e84,51,54)]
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
theorem conclusion : AffineWireTree.Solves t1876 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1876

namespace W113Vega13.C08.N1877
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1877
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1877.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,75736,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020136020904]⟩,⟨2,31687,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013602]⟩,⟨2,0x5c5dc,0x2000100111100,[.raw 2 0x3fdf55f 8 0x130020134020904]⟩,⟨2,7110,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1320131012d06013602]⟩,⟨2,49788,0x110211001011,[.raw 2 0x35f5f75 12 0x13401310127060133020904]⟩,⟨2,50607,0x101101011002,[.raw 2 0x375dd7f 11 0x13102192d012b012a1907]⟩,⟨2,88265,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x22a64,0x101101012001,[.raw 2 0x375ddfd 6 0x13102012d02]⟩,⟨2,0x24875,0x110012000111,[.raw 2 0x35f7fd5 10 0x1360201320131012d06]⟩,⟨2,19480,0x110012001111,[.raw 2 0x35f7f55 10 0x1360131012d06013202]⟩,⟨2,7450,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1877.length) := [(7362,0,0),(16036,0,1),(17037,0,2),(17485,0,3),(15643,0,4),(16014,0,5),(16220,0,6),(16131,0,7),(17120,0,8),(15864,0,9),(16852,0,10),(16244,0,11),(17446,0,12),(8109,1,1),(16450,1,2),(16881,1,3),(15796,1,4),(16610,1,5),(16124,1,6),(16605,1,7),(16386,1,8),(16626,1,9),(17050,1,10),(16272,1,11),(16080,1,12),(0x48a7f,1,13),(0x43009,1,14),(48000,1,29),(54287,1,38),(0x676c9,1,46),(0x1fcb06,1,54),(6956,2,2),(15472,2,3),(18694,2,4),(16145,2,5),(16279,2,6),(16710,2,7),(16326,2,8),(16676,2,9),(16879,2,10),(14391,2,11),(16277,2,12),(6753,3,3),(17908,3,4),(17259,3,5),(16793,3,6),(16234,3,7),(15826,3,8),(17002,3,9),(14303,3,10),(15709,3,11),(16007,3,12),(0x2f5de4,3,39),(0xa3d10,3,47),(7261,4,4),(16153,4,5),(16151,4,6),(15798,4,7),(16397,4,8),(15667,4,9),(15997,4,10),(17827,4,11),(16503,4,12),(0x17008a,4,49),(7532,5,5),(16489,5,6),(16347,5,7),(16859,5,8),(15543,5,9),(17458,5,10),(16890,5,11),(17246,5,12),(8023,6,6),(16513,6,7),(16396,6,8),(16532,6,9),(17008,6,10),(16126,6,11),(16104,6,12),(0x36421b,6,34),(0x16be55,6,53),(8187,7,7),(16438,7,8),(16318,7,9),(16365,7,10),(16883,7,11),(16565,7,12),(16365,7,43),(7893,8,8),(16788,8,9),(15786,8,10),(16506,8,11),(15525,8,12),(7880,9,9),(17012,9,10),(17176,9,11),(17077,9,12),(7222,10,10),(17046,10,11),(15892,10,12),(7143,11,11),(16114,11,12),(7440,12,12),(0x19b4c7,12,47),(5828,13,43),(0x724cd,13,49),(44867,14,52),(0x2cfa9,14,53),(13568,16,43),(67049,16,47),(0x1ffea,20,24),(0x604ee,20,29),(16262,20,43),(16241,20,45),(0x4ff0e,20,47),(0x305b0,22,29),(47000,24,43),(0x217973,24,45),(0x7dd9e,24,47),(0x5470c,24,49),(64615,24,50),(0x62792,24,52),(0x892fc,24,53),(0x90347,25,45),(0x5ae11,25,49),(0x245b2,26,49),(6792,27,43),(0x1eb29,29,36),(0x2e794,29,39),(42141,29,43),(0xc9937,29,45),(0x171a57,29,47),(0x8bc9a,29,50),(0x873a9,29,52),(49909,29,53),(46200,32,52),(97751,34,43),(0x32b148,34,45),(0x192561,34,47),(0xf91bb,34,48),(0x805ec,34,50),(0x103153,34,54),(0xb93b6,35,49),(0x945d6,36,46),(0x13a62b,39,45),(0x29b7b8,39,46),(0x4c282,39,54),(167,40,43),(445,41,43),(68158,43,49),(0x2ab0c,43,52),(13260,43,53),(0x29b6e3,44,52),(0x9338a,44,53),(0x60719f,45,52),(0x2b33b,45,53),(0x56ce6,46,49),(0x2ddfd,46,52),(0x2856b3,47,48),(0x23b369,47,49),(0x50219,47,50),(0x15e2d9,47,52),(0x18785,47,53),(0xf017a,49,54),(0x26c473,52,54),(0x123b65,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x336d5,![0,0,2,-1,-1,-2,1,3,4,-2,-1,-2,-3]),(404,![12,6,32,-24,-21,19,8,-6,-14,6,-40,29,-13]),(662,![26,-23,9,32,-4,8,-20,2,-19,6,13,-3,-40]),(1327,![18,2,-37,-40,38,28,2,9,-13,27,-21,-40,-22]),(145,![40,19,-20,3,17,-36,19,2,-14,-19,-6,23,-5])]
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
theorem conclusion : AffineWireTree.Solves t1877 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1877

namespace W113Vega13.C08.N1879
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1879
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1879.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4c384,0x1000100121100,[.raw 2 0x1fdf75f 19 0x130020a3405330a23061d021b020d0a070f0f]⟩,⟨2,39025,0x100100211100,[.raw 2 0x37dfd5f 15 0x12e0219331932192d012b012a190b]⟩,⟨2,0x313de,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,31999,0x1001101210000,[.raw 2 0x1f5ddff 15 0x132021933192e192d012b012a190b]⟩,⟨2,0x2ef24,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f02192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,33025,0x1001010121100,[.raw 2 0x1f7775f 27 0x13402090401962f01962d062b012902ac240a21781d3c0e02c511]⟩,⟨2,49359,0x110101020011,[.raw 2 0x35ddff5 27 0x1962f01962d062b012902ac240a21781d3c0e02c5110134020904]⟩,⟨2,80504,0x101101011002,[.raw 2 0x375dd7f 11 0x13102192d012b012a1907]⟩,⟨2,17469,0x111011020011,[.raw 2 0x3575ff5 19 0xa3405330a23061d021b020d0a070f0f013002]⟩,⟨2,21147,0x1011011200011,[.raw 2 0x1d75ff5 15 0x19331932192d012b012a190b012e02]⟩,⟨2,13766,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,7526,0x110010201111,[.raw 2 0x35f7f55 15 0x1933192e192d012b012a190b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1879.length) := [(2584,0,0),(8497,0,1),(8134,0,2),(9079,0,3),(6872,0,4),(8337,0,5),(8155,0,6),(8172,0,7),(8757,0,8),(6922,0,9),(8390,0,10),(8009,0,11),(7996,0,12),(3667,1,1),(8214,1,2),(7711,1,3),(7709,1,4),(7883,1,5),(8112,1,6),(7776,1,7),(8060,1,8),(8129,1,9),(7077,1,10),(8142,1,11),(7468,1,12),(8775,1,40),(2516,2,2),(8404,2,3),(9058,2,4),(6935,2,5),(9117,2,6),(7402,2,7),(7786,2,8),(7736,2,9),(8875,2,10),(8809,2,11),(6894,2,12),(3104,3,3),(8137,3,4),(7851,3,5),(7414,3,6),(8494,3,7),(6521,3,8),(7623,3,9),(7356,3,10),(7558,3,11),(8768,3,12),(3403,4,4),(8046,4,5),(8273,4,6),(7882,4,7),(8699,4,8),(7765,4,9),(7016,4,10),(8265,4,11),(7602,4,12),(3644,5,5),(8378,5,6),(7731,5,7),(8024,5,8),(8196,5,9),(8160,5,10),(8184,5,11),(7317,5,12),(2662,6,6),(7867,6,7),(7089,6,8),(7824,6,9),(8481,6,10),(5504,6,11),(9059,6,12),(0x12345c,6,34),(0x174ce4,6,50),(3420,7,7),(8285,7,8),(9089,7,9),(8003,7,10),(8027,7,11),(7008,7,12),(3170,8,8),(7341,8,9),(7884,8,10),(7153,8,11),(8703,8,12),(3268,9,9),(8293,9,10),(7468,9,11),(8833,9,12),(3230,10,10),(8839,10,11),(7803,10,12),(2851,11,11),(9169,11,12),(0x1bcd95,11,47),(3366,12,12),(0x171691,12,29),(57346,12,32),(42893,12,43),(0x3574cb,12,52),(0x1d555,13,47),(0x53e44,13,51),(0x120f6e,14,36),(21771,14,43),(0x481ae,14,47),(0xb817e,14,49),(14547,14,50),(82564,16,35),(90058,16,47),(0xb8020,16,51),(2331,18,29),(1592,22,43),(52087,24,35),(0x8d0be,24,45),(0x391b0,24,47),(0x265e5,24,51),(27810,25,29),(2057,25,40),(45340,25,50),(14799,25,51),(0x4ee96,27,36),(1091,27,40),(0x77be5,27,49),(0x85cea,27,50),(0xb5980,29,34),(0x228485,29,36),(14210,29,43),(0x52e04,29,45),(0x70a18,29,47),(0xa223e,29,50),(0xdf764,29,51),(17040,31,34),(58900,32,34),(0x2a497,32,36),(99976,32,49),(0x1f48f,34,39),(0x2123e,34,43),(0x49907,34,45),(0xf4c0a,34,51),(0x31a332,34,52),(0xa81bc,35,36),(0x142fc1,35,50),(0x309fd5,36,46),(0x26478b,36,47),(0x434d9b,36,52),(0x31926,37,47),(168,40,43),(4682,41,47),(2872,42,52),(23,43,43),(65364,43,49),(50151,43,50),(0x1aa28,43,51),(0xced7b,46,48),(0x2a123e,47,49),(77045,47,50),(0x239a6,49,49),(0x20aeeb,49,52),(92987,50,50),(0x2c345,50,51),(0xc9fd8,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(708,![11,0,35,-6,-8,-6,4,-40,-18,-2,-22,37,27]),(1514,![6,-5,-34,18,0,-16,40,-21,20,21,-3,39,-35]),(326,![26,-40,39,-9,-30,8,7,-2,17,11,-21,-5,-17]),(595,![4,-14,10,-10,-1,-12,13,-14,-18,-16,2,40,28]),(513,![7,0,-18,-12,-3,-3,24,40,-1,-12,-15,7,-9]),(1304,![5,23,9,-17,-18,-4,-10,-6,29,-40,29,15,-27]),(593,![40,7,-4,-28,13,-19,-11,-3,-14,11,8,-13,0]),(187,![18,-18,34,-20,-17,5,12,-1,-3,10,-40,23,3]),(660,![6,-7,26,27,-8,7,-36,-23,30,40,-5,-34,-20]),(544,![29,6,-12,-19,30,8,-18,-20,-40,16,-6,-8,3])]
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
theorem conclusion : AffineWireTree.Solves t1879 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1879

namespace W113Vega13.C08.N1881
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1881
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1881.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2f3cf862fa3c2a821be7c,0x1001200111000,[.raw 2 0x1f7f57f 27 0x135020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x970b5ad33b648379d2b00,0x2001100111000,[.raw 2 0x3f5f57f 34 0x13502193003f42f03f42d152b012807e8240a210a200a1f1419141005800e08b319]⟩,⟨2,0x27760c5c6479ef4af01b8,0x1000100211100,[.raw 2 0x1fdfd5f 10 0x1300201340223020706]⟩,⟨2,0x19445e145f5f10888b84,0x100100211100,[.raw 2 0x37dfd5f 15 0x12e0219331932192d012b012a190b]⟩,⟨2,0x251176cb2a8358daa2aa4,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f02192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,0x11966217be75d21a4ad0c,0x111211000011,[.raw 2 0x3575ff5 8 0x134020704013002]⟩,⟨2,0x1409967cadd0151baec0c,0x1101001210001,[.raw 2 0x177ddfd 30 0x3db35193203db2f192e142b092a012904a623141202b60e04a615012702]⟩,⟨2,0x17e6c8da65d8c033b5a6c,0x1011011200011,[.raw 2 0x1d75ff5 15 0x19331932192d012b012a190b012e02]⟩,⟨2,0xb6450736538c5cb0e79c,0x110211000111,[.raw 2 0x35f5fd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013502]⟩,⟨2,0xccd414b3b44f5e460250,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1f8e95aa1df503596d2c4,0x1000210111100,[.raw 2 0x1ff755f 25 0x530192f192d012b3224021f02191618020f0a0e3c15013402]⟩,⟨2,0x2243870c15ef2cb81f670,0x100101121000,[.raw 2 0x37dd77f 27 0x12f025f2d042b0221281d021a281802150214020f280e020d6917]⟩,⟨2,0x619fe16a2c05cbef6c54,0x10110201110,[.raw 2 0x3dd7f57 30 0x1270203db35193203db2f192e142b092a012904a623141202b60e04a615]⟩,⟨2,0x6857e3ab93362dc88854,0x110010201111,[.raw 2 0x35f7f55 15 0x1933192e192d012b012a190b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1881.length) := [(0x71b3aad441dff58711d8,1,40),(0xaec4071144f7b3b1e6a0,13,13),(0x29149902d46f6b6adf730,13,17),(0x1db55589f236b233b6df8,13,33),(0x168ff4c76fce20a2ba3778,13,45),(0x270eb698bf77e499b4ebc,13,46),(0x92d3efe6699ef3ba38768,13,47),(0xf120aef26107985ba1314,13,51),(0x40003deaba39af11c4c58,14,14),(0x25067ff2d3fb46014f8d0,14,26),(0x5d67782ba6636b676ff0,14,33),(0x1ea053363c678bc56607f0,14,35),(0x65d703680838592ee2c0,14,43),(0x13eadcc2535ffc8886260,14,45),(0x1ab2985f66a73c62f1920,14,51),(0xfaa94eff379d3cb5e600,16,33),(0x4f01dec7cdf9b0293f64,16,43),(0x6b68d717b6c352b5b7c9c,16,45),(0x315a59c1dc02f1aa8a288,16,46),(0x35f7a67d6cec19a4c47f8,16,47),(0x3832cf4d7f1f11b3d26a0,16,48),(0x784c9402cb505f193dec4,16,51),(0x9215a17bdb2cd1b7f784,17,53),(0x1b6b99429de416143214,18,43),(0x8deec219a08d65d594a04,18,45),(0x4f87b7743379b1fd05d20,18,46),(0x62ed131045e93de201410,18,47),(0x34d221e59ec0990bddfb0,19,35),(0x12a885b04574dbab2aa6c,19,46),(0x1e1018f9e5dcf420412a4,19,53),(0x42fadc2b5bcd7aebde2e,20,43),(0x106a507ea4ae7bee8be78,21,25),(0x1c55b7bad3e8901dee1a8,21,29),(0x2216786f2cbd4042c4f68,21,50),(0x2258fd351f339e4ed650,22,25),(0x367f2b3874ae1fe2ba2a,22,43),(0xd0ae3694447e86b9fec0c,22,45),(0x503703cc95a71f4534294,22,50),(0x98b3220638bbca1d8408,24,25),(0x8be59cd1c10d446c3ccf8,24,34),(0x6f6de6ff166d005d5dad0,24,35),(0x24dab8408b98d6f0620f0,24,37),(0x71fd63c5a46822f43aa4,24,41),(0x83c515a977f00c5862dc,24,47),(0xe36755a883bfeb0e23b0,25,25),(0x40c527c9a338da8e2b480,25,29),(0x2417ade76ddb2bb0c5a08,25,35),(0x6a1a3c0255232c560132,26,43),(0x1e6a4a730211541313fa4,26,45),(0x25fde4e3646129052ae60,26,53),(0x58516e0ea90e839c26608,27,35),(0x1f4d5352435365f9d72a,27,43),(0x2e3772b2d28990dd36ec0,28,50),(0x3e95bd61bf827c36c88d8,29,29),(0x371b903551697e3a6c8,29,41),(0x6ebe42da1e0c4d0e71b4,29,42),(0x2df36af284bdef695647c,29,51),(0x1a1eca15abc6839845c8,31,43),(0x8bb9b6f59406ea5f68c78,31,47),(0x624edf496a09be0aa3adc,31,51),(0x67db53a3019da84ac67ac,32,52),(0x2825614eeb36b98560f00,33,35),(0xbdb05d33c7c71bd12b5e,33,43),(0x985c60699242b881ebc94,33,45),(0xb61a12ff764ddbfa8cf28,33,47),(0xe639cc561ead38f03a4c,35,42),(0x4b902c3047cf9e00a558,38,50),(0x260f70abcd3f6bfdd3e2b8,39,39),(0x4e4ef9f3d35188e34576,39,42),(0x16b2a8cee3dcf86d1ff7,40,43),(0xed274c122d2b4b355d74,40,45),(0x90182992be76e6746956,40,47),(0xcda3685920a32b88cc7,41,43),(0xb1f3993739701dcdb5da,41,53),(0x6bcb25a9b49f253aa67,42,43),(0x1b31033ca4044b1c1644,42,50),(0x203a9e58bd960d8539584,42,51),(0x1bcc60daaad7f96b49745,43,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1881 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1881

namespace W113Vega13.C08.N1882
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1882
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1882.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x422d0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020135020904]⟩,⟨2,9027,0x1000200111100,[.raw 2 0x1fff55f 8 0x130020134020704]⟩,⟨2,0x2ab9d,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304013502]⟩,⟨2,33894,0x100100211100,[.raw 2 0x37dfd5f 15 0x12e0219331932192d012b012a190b]⟩,⟨2,82803,0x111211000011,[.raw 2 0x3575ff5 8 0x134020704013002]⟩,⟨2,0x25cd9,0x111011000211,[.raw 2 0x3575ff5 8 0x135020904013002]⟩,⟨2,0x1d2e0,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f02192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,19182,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x20e0f,0x121101010001,[.raw 2 0x375ddfd 11 0x1934012b01261907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1882.length) := [(2744,0,0),(5993,0,1),(5836,0,2),(5365,0,3),(5405,0,4),(5355,0,5),(5559,0,6),(5411,0,7),(5382,0,8),(5485,0,9),(5445,0,10),(5541,0,11),(5420,0,12),(2657,1,1),(5354,1,2),(5497,1,3),(5988,1,4),(5493,1,5),(5422,1,6),(5481,1,7),(5453,1,8),(5422,1,9),(5480,1,10),(5436,1,11),(5488,1,12),(26510,1,34),(0x74c72,1,39),(2882,1,40),(0x6cc96,1,50),(2693,2,2),(5529,2,3),(5861,2,4),(5537,2,5),(5475,2,6),(5514,2,7),(5497,2,8),(5471,2,9),(5506,2,10),(5474,2,11),(5516,2,12),(2816,3,3),(5360,3,4),(5638,3,5),(5636,3,6),(5657,3,7),(5634,3,8),(5636,3,9),(5637,3,10),(5605,3,11),(5613,3,12),(0x62351,3,29),(0x1f188c,3,47),(69092,3,50),(2675,4,4),(5362,4,5),(5560,4,6),(5422,4,7),(5408,4,8),(5515,4,9),(5448,4,10),(5534,4,11),(5405,4,12),(2821,5,5),(5624,5,6),(5652,5,7),(5644,5,8),(5620,5,9),(5636,5,10),(5626,5,11),(5625,5,12),(2757,6,6),(5590,6,7),(5593,6,8),(5572,6,9),(5590,6,10),(5530,6,11),(5609,6,12),(2819,7,7),(5615,7,8),(5608,7,9),(5607,7,10),(5599,7,11),(5657,7,12),(2830,8,8),(5649,8,9),(5626,8,10),(5600,8,11),(5644,8,12),(2790,9,9),(5578,9,10),(5588,9,11),(5597,9,12),(0x2becb,9,50),(2811,10,10),(5606,10,11),(5622,10,12),(0x11ff94,10,45),(2769,11,11),(5606,11,12),(2800,12,12),(0x41b77,12,13),(0x1fbb5,12,35),(24631,12,38),(2785,12,43),(0x27a11c,12,45),(0x10c6b0,12,47),(0x149d3e,12,50),(18868,13,43),(0x304cf,13,47),(0x7d787,13,48),(65367,13,49),(19701,13,50),(694,14,43),(0x1e1cc,14,47),(25376,15,43),(0x8f4c4,15,47),(8771,16,43),(0x99847,16,45),(0x5ad89,16,47),(5726,18,29),(0x5e0ca,19,51),(0x32c40,20,24),(25407,20,43),(0x445d0,20,51),(3476,22,43),(0x5c669,22,45),(89643,23,29),(2425,23,43),(0x60033,23,51),(440,24,24),(0x34d46,24,25),(0x2e91d,24,36),(0x38749,24,39),(4211,24,43),(7656,24,47),(0xdf0a1,24,52),(0x29946,25,29),(0xf8d2d,25,35),(0x1fa82,25,51),(18261,26,43),(16790,27,51),(0x203c8b,29,36),(0x6e46e,29,47),(0x39da2,29,50),(0x22c66,29,51),(0xc10b3,29,52),(43236,31,47),(88,32,52),(0xcb609,34,45),(0x1a585e,34,48),(11835,34,49),(0xb21ae,34,50),(0x3cce0,35,35),(0xcb011,35,48),(0x22701f,35,49),(0xc4adc,35,50),(0x429dbe,35,52),(0x20f9ef,36,45),(0x2237dc,36,46),(0x6034d,36,53),(0x66e69,37,45),(85729,39,39),(1406,40,43),(22047,40,45),(17443,41,51),(39711,45,52),(0x2a3557,47,48),(0x5f9ef,47,49),(0xb1162,48,50),(0x71537,50,50),(0xc297d,51,52),(0x282641,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x232f0,![0,1,0,2,2,-1,-1,-4,-2,1,0,2,4])]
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
theorem conclusion : AffineWireTree.Solves t1882 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N1882

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve1882 : AffineWireTree.Solves t1882 goal := N1882.conclusion
theorem solve1881 : AffineWireTree.Solves t1881 goal := N1881.conclusion
theorem solve1880 : AffineWireTree.Solves t1880 goal := AffineWireTree.combine t1880 l1880 goal solve1881 solve1882
theorem solve1879 : AffineWireTree.Solves t1879 goal := N1879.conclusion
theorem solve1878 : AffineWireTree.Solves t1878 goal := AffineWireTree.combine t1878 l1878 goal solve1879 solve1880
theorem solve1877 : AffineWireTree.Solves t1877 goal := N1877.conclusion
theorem solve1876 : AffineWireTree.Solves t1876 goal := N1876.conclusion
theorem solve1875 : AffineWireTree.Solves t1875 goal := AffineWireTree.combine t1875 l1875 goal solve1876 solve1877
theorem solve1874 : AffineWireTree.Solves t1874 goal := N1874.conclusion
theorem solve1873 : AffineWireTree.Solves t1873 goal := AffineWireTree.combine t1873 l1873 goal solve1874 solve1875
theorem solve1872 : AffineWireTree.Solves t1872 goal := N1872.conclusion
theorem solve1871 : AffineWireTree.Solves t1871 goal := N1871.conclusion
theorem solve1870 : AffineWireTree.Solves t1870 goal := N1870.conclusion
theorem solve1869 : AffineWireTree.Solves t1869 goal := N1869.conclusion
theorem solve1868 : AffineWireTree.Solves t1868 goal := AffineWireTree.combine t1868 l1868 goal solve1869 solve1870
theorem solve1867 : AffineWireTree.Solves t1867 goal := N1867.conclusion
theorem solve1866 : AffineWireTree.Solves t1866 goal := N1866.conclusion
theorem solve1865 : AffineWireTree.Solves t1865 goal := AffineWireTree.combine t1865 l1865 goal solve1866 solve1867
theorem solve1864 : AffineWireTree.Solves t1864 goal := AffineWireTree.combine t1864 l1864 goal solve1865 solve1868
theorem solve1863 : AffineWireTree.Solves t1863 goal := AffineWireTree.combine t1863 l1863 goal solve1864 solve1871
theorem solve1862 : AffineWireTree.Solves t1862 goal := AffineWireTree.combine t1862 l1862 goal solve1863 solve1872
theorem solve1861 : AffineWireTree.Solves t1861 goal := N1861.conclusion
theorem solve1860 : AffineWireTree.Solves t1860 goal := N1860.conclusion
theorem solve1859 : AffineWireTree.Solves t1859 goal := AffineWireTree.combine t1859 l1859 goal solve1860 solve1861
theorem solve1858 : AffineWireTree.Solves t1858 goal := AffineWireTree.combine t1858 l1858 goal solve1859 solve1862
theorem solve1857 : AffineWireTree.Solves t1857 goal := N1857.conclusion
theorem solve1856 : AffineWireTree.Solves t1856 goal := N1856.conclusion
theorem solve1855 : AffineWireTree.Solves t1855 goal := AffineWireTree.combine t1855 l1855 goal solve1856 solve1857
theorem solve1854 : AffineWireTree.Solves t1854 goal := AffineWireTree.combine t1854 l1854 goal solve1855 solve1858
theorem solve1853 : AffineWireTree.Solves t1853 goal := AffineWireTree.combine t1853 l1853 goal solve1854 solve1873
theorem solve1852 : AffineWireTree.Solves t1852 goal := AffineWireTree.combine t1852 l1852 goal solve1853 solve1878
theorem solve1851 : AffineWireTree.Solves t1851 goal := N1851.conclusion
theorem solve1850 : AffineWireTree.Solves t1850 goal := N1850.conclusion
theorem solve1849 : AffineWireTree.Solves t1849 goal := N1849.conclusion
theorem solve1848 : AffineWireTree.Solves t1848 goal := AffineWireTree.combine t1848 l1848 goal solve1849 solve1850
theorem solve1847 : AffineWireTree.Solves t1847 goal := AffineWireTree.combine t1847 l1847 goal solve1848 solve1851
theorem solve1846 : AffineWireTree.Solves t1846 goal := N1846.conclusion
theorem solve1845 : AffineWireTree.Solves t1845 goal := N1845.conclusion
theorem solve1844 : AffineWireTree.Solves t1844 goal := AffineWireTree.combine t1844 l1844 goal solve1845 solve1846
theorem solve1843 : AffineWireTree.Solves t1843 goal := N1843.conclusion
theorem solve1842 : AffineWireTree.Solves t1842 goal := N1842.conclusion
theorem solve1841 : AffineWireTree.Solves t1841 goal := N1841.conclusion
theorem solve1840 : AffineWireTree.Solves t1840 goal := N1840.conclusion
theorem solve1839 : AffineWireTree.Solves t1839 goal := AffineWireTree.combine t1839 l1839 goal solve1840 solve1841
theorem solve1838 : AffineWireTree.Solves t1838 goal := AffineWireTree.combine t1838 l1838 goal solve1839 solve1842
theorem solve1837 : AffineWireTree.Solves t1837 goal := AffineWireTree.combine t1837 l1837 goal solve1838 solve1843
theorem solve1836 : AffineWireTree.Solves t1836 goal := AffineWireTree.combine t1836 l1836 goal solve1837 solve1844
theorem solve1835 : AffineWireTree.Solves t1835 goal := AffineWireTree.combine t1835 l1835 goal solve1836 solve1847
theorem solve1834 : AffineWireTree.Solves t1834 goal := N1834.conclusion
theorem solve1833 : AffineWireTree.Solves t1833 goal := N1833.conclusion
theorem solve1832 : AffineWireTree.Solves t1832 goal := AffineWireTree.combine t1832 l1832 goal solve1833 solve1834
theorem solve1831 : AffineWireTree.Solves t1831 goal := N1831.conclusion
theorem solve1830 : AffineWireTree.Solves t1830 goal := AffineWireTree.combine t1830 l1830 goal solve1831 solve1832
theorem solve1829 : AffineWireTree.Solves t1829 goal := N1829.conclusion
theorem solve1828 : AffineWireTree.Solves t1828 goal := N1828.conclusion
theorem solve1827 : AffineWireTree.Solves t1827 goal := N1827.conclusion
theorem solve1826 : AffineWireTree.Solves t1826 goal := N1826.conclusion
theorem solve1825 : AffineWireTree.Solves t1825 goal := N1825.conclusion
theorem solve1824 : AffineWireTree.Solves t1824 goal := AffineWireTree.combine t1824 l1824 goal solve1825 solve1826
theorem solve1823 : AffineWireTree.Solves t1823 goal := AffineWireTree.combine t1823 l1823 goal solve1824 solve1827
theorem solve1822 : AffineWireTree.Solves t1822 goal := AffineWireTree.combine t1822 l1822 goal solve1823 solve1828
theorem solve1821 : AffineWireTree.Solves t1821 goal := AffineWireTree.combine t1821 l1821 goal solve1822 solve1829
theorem solve1820 : AffineWireTree.Solves t1820 goal := AffineWireTree.combine t1820 l1820 goal solve1821 solve1830
theorem solve1819 : AffineWireTree.Solves t1819 goal := AffineWireTree.combine t1819 l1819 goal solve1820 solve1835
theorem solve1818 : AffineWireTree.Solves t1818 goal := N1818.conclusion
theorem solve1817 : AffineWireTree.Solves t1817 goal := N1817.conclusion
theorem solve1816 : AffineWireTree.Solves t1816 goal := AffineWireTree.combine t1816 l1816 goal solve1817 solve1818
theorem solve1815 : AffineWireTree.Solves t1815 goal := N1815.conclusion
theorem solve1814 : AffineWireTree.Solves t1814 goal := N1814.conclusion
theorem solve1813 : AffineWireTree.Solves t1813 goal := N1813.conclusion
theorem solve1812 : AffineWireTree.Solves t1812 goal := N1812.conclusion
theorem solve1811 : AffineWireTree.Solves t1811 goal := AffineWireTree.combine t1811 l1811 goal solve1812 solve1813
theorem solve1810 : AffineWireTree.Solves t1810 goal := AffineWireTree.combine t1810 l1810 goal solve1811 solve1814
theorem solve1809 : AffineWireTree.Solves t1809 goal := N1809.conclusion
theorem solve1808 : AffineWireTree.Solves t1808 goal := AffineWireTree.combine t1808 l1808 goal solve1809 solve1810
theorem solve1807 : AffineWireTree.Solves t1807 goal := AffineWireTree.combine t1807 l1807 goal solve1808 solve1815
theorem solve1806 : AffineWireTree.Solves t1806 goal := AffineWireTree.combine t1806 l1806 goal solve1807 solve1816
theorem solve1805 : AffineWireTree.Solves t1805 goal := AffineWireTree.combine t1805 l1805 goal solve1806 solve1819
theorem solve1804 : AffineWireTree.Solves t1804 goal := N1804.conclusion
theorem solve1803 : AffineWireTree.Solves t1803 goal := N1803.conclusion
theorem solve1802 : AffineWireTree.Solves t1802 goal := AffineWireTree.combine t1802 l1802 goal solve1803 solve1804
theorem solve1801 : AffineWireTree.Solves t1801 goal := N1801.conclusion
theorem solve1800 : AffineWireTree.Solves t1800 goal := N1800.conclusion
theorem solve1799 : AffineWireTree.Solves t1799 goal := N1799.conclusion
theorem solve1798 : AffineWireTree.Solves t1798 goal := AffineWireTree.combine t1798 l1798 goal solve1799 solve1800
theorem solve1797 : AffineWireTree.Solves t1797 goal := AffineWireTree.combine t1797 l1797 goal solve1798 solve1801
theorem solve1796 : AffineWireTree.Solves t1796 goal := AffineWireTree.combine t1796 l1796 goal solve1797 solve1802
theorem solve1795 : AffineWireTree.Solves t1795 goal := N1795.conclusion
theorem solve1794 : AffineWireTree.Solves t1794 goal := N1794.conclusion
theorem solve1793 : AffineWireTree.Solves t1793 goal := N1793.conclusion
theorem solve1792 : AffineWireTree.Solves t1792 goal := AffineWireTree.combine t1792 l1792 goal solve1793 solve1794
theorem solve1791 : AffineWireTree.Solves t1791 goal := AffineWireTree.combine t1791 l1791 goal solve1792 solve1795
theorem solve1790 : AffineWireTree.Solves t1790 goal := AffineWireTree.combine t1790 l1790 goal solve1791 solve1796
theorem solve1789 : AffineWireTree.Solves t1789 goal := N1789.conclusion
theorem solve1788 : AffineWireTree.Solves t1788 goal := AffineWireTree.combine t1788 l1788 goal solve1789 solve1790
theorem solve1787 : AffineWireTree.Solves t1787 goal := AffineWireTree.combine t1787 l1787 goal solve1788 solve1805
theorem solve1786 : AffineWireTree.Solves t1786 goal := AffineWireTree.combine t1786 l1786 goal solve1787 solve1852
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
    have v1212 : Valid t1212 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 5255 (by decide))
    have e1212 : evalLinear l1212 x = signedMass w 5294 := eval_mask w 5294 l1212 (by decide +kernel)
    have v1213 : Valid t1213 x := by
      refine push_valid 38 t1212 ⟨l1212, false⟩ x v1212 ?_
      change 0 ≤ evalLinear l1212 x
      rw [e1212]
      exact hpos 5294 (by decide)
    have e1213 : evalLinear l1213 x = signedMass w 2364 := eval_mask w 2364 l1213 (by decide +kernel)
    have v1214 : Valid t1214 x := by
      refine push_valid 38 t1213 ⟨l1213, false⟩ x v1213 ?_
      change 0 ≤ evalLinear l1213 x
      rw [e1213]
      exact hpos 2364 (by decide)
    have e1214 : evalLinear l1214 x = signedMass w 5767 := eval_mask w 5767 l1214 (by decide +kernel)
    have v1784 : Valid t1784 x := by
      refine push_valid 38 t1214 ⟨negLinear l1214, true⟩ x v1214 ?_
      change 0 < evalLinear (negLinear l1214) x
      rw [evalLinear_neg, e1214]
      exact neg_pos.mpr (hneg 5767 (by decide))
    have e1784 : evalLinear l1784 x = signedMass w 4412 := eval_mask w 4412 l1784 (by decide +kernel)
    have v1785 : Valid t1785 x := by
      refine push_valid 38 t1784 ⟨l1784, false⟩ x v1784 ?_
      change 0 ≤ evalLinear l1784 x
      rw [e1784]
      exact hpos 4412 (by decide)
    have e1785 : evalLinear l1785 x = signedMass w 2905 := eval_mask w 2905 l1785 (by decide +kernel)
    have v1786 : Valid t1786 x := by
      refine push_valid 38 t1785 ⟨l1785, false⟩ x v1785 ?_
      change 0 ≤ evalLinear l1785 x
      rw [e1785]
      exact hpos 2905 (by decide)
    exact solve1786 x (fun j => hw.nonneg _) (weights_mass w hw) v1786
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
