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
def t2012 := AffineClosure.negative t1784 l1784
def l2012 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t2046 := AffineClosure.negative t2012 l2012
def l2046 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t2047 := AffineClosure.positive t2046 l2046
def l2047 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t2048 := AffineClosure.positive t2047 l2047
def l2048 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2049 := AffineClosure.positive t2048 l2048
def t2050 := AffineClosure.negative t2048 l2048
def l2050 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t2051 := AffineClosure.positive t2050 l2050
def t2052 := AffineClosure.negative t2050 l2050
def l2052 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t2053 := AffineClosure.positive t2052 l2052
def l2053 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2054 := AffineClosure.positive t2053 l2053
def t2055 := AffineClosure.negative t2053 l2053
def l2055 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2056 := AffineClosure.positive t2055 l2055
def t2057 := AffineClosure.negative t2055 l2055
def t2058 := AffineClosure.negative t2052 l2052
def t2059 := AffineClosure.negative t2047 l2047
def l2059 : Linear 13 := ![-1,1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2060 := AffineClosure.positive t2059 l2059
def l2060 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t2061 := AffineClosure.positive t2060 l2060
def t2062 := AffineClosure.negative t2060 l2060
def l2062 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,1]
def t2063 := AffineClosure.positive t2062 l2062
def t2064 := AffineClosure.negative t2062 l2062
def l2064 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t2065 := AffineClosure.positive t2064 l2064
def t2066 := AffineClosure.negative t2064 l2064
def t2067 := AffineClosure.negative t2059 l2059
def l2067 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t2068 := AffineClosure.positive t2067 l2067
def l2068 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t2069 := AffineClosure.positive t2068 l2068
def t2070 := AffineClosure.negative t2068 l2068
def l2070 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t2071 := AffineClosure.positive t2070 l2070
def l2071 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2072 := AffineClosure.positive t2071 l2071
def t2073 := AffineClosure.negative t2071 l2071
def l2073 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2074 := AffineClosure.positive t2073 l2073
def t2075 := AffineClosure.negative t2073 l2073
def t2076 := AffineClosure.negative t2070 l2070
def t2077 := AffineClosure.negative t2067 l2067
def l2077 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2078 := AffineClosure.positive t2077 l2077
def l2078 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2079 := AffineClosure.positive t2078 l2078
def t2080 := AffineClosure.negative t2078 l2078
def l2080 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t2081 := AffineClosure.positive t2080 l2080
def l2081 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2082 := AffineClosure.positive t2081 l2081
def l2082 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2083 := AffineClosure.positive t2082 l2082
def t2084 := AffineClosure.negative t2082 l2082
def t2085 := AffineClosure.negative t2081 l2081
def l2085 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t2086 := AffineClosure.positive t2085 l2085
def t2087 := AffineClosure.negative t2085 l2085
def t2088 := AffineClosure.negative t2080 l2080
def t2089 := AffineClosure.negative t2077 l2077
def l2089 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t2090 := AffineClosure.positive t2089 l2089
def l2090 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,-1]
def t2091 := AffineClosure.positive t2090 l2090
def l2091 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t2092 := AffineClosure.positive t2091 l2091
def t2093 := AffineClosure.negative t2091 l2091
def l2093 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2094 := AffineClosure.positive t2093 l2093
def l2094 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t2095 := AffineClosure.positive t2094 l2094
def t2096 := AffineClosure.negative t2094 l2094
def l2096 : Linear 13 := ![1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t2097 := AffineClosure.positive t2096 l2096
def l2097 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2098 := AffineClosure.positive t2097 l2097
def t2099 := AffineClosure.negative t2097 l2097
def t2100 := AffineClosure.negative t2096 l2096
def t2101 := AffineClosure.negative t2093 l2093
def t2102 := AffineClosure.negative t2090 l2090
def l2102 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t2103 := AffineClosure.positive t2102 l2102
def t2104 := AffineClosure.negative t2102 l2102
def l2104 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,-1,1,1,1]
def t2105 := AffineClosure.positive t2104 l2104
def l2105 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2106 := AffineClosure.positive t2105 l2105
def t2107 := AffineClosure.negative t2105 l2105
def l2107 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t2108 := AffineClosure.positive t2107 l2107
def t2109 := AffineClosure.negative t2107 l2107
def l2109 : Linear 13 := ![1,1,1,1,-1,1,1,-1,-1,1,-1,-1,1]
def t2110 := AffineClosure.positive t2109 l2109
def t2111 := AffineClosure.negative t2109 l2109
def l2111 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2112 := AffineClosure.positive t2111 l2111
def t2113 := AffineClosure.negative t2111 l2111
def l2113 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t2114 := AffineClosure.positive t2113 l2113
def t2115 := AffineClosure.negative t2113 l2113
def t2116 := AffineClosure.negative t2104 l2104
def l2116 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2117 := AffineClosure.positive t2116 l2116
def t2118 := AffineClosure.negative t2116 l2116
def l2118 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t2119 := AffineClosure.positive t2118 l2118
def t2120 := AffineClosure.negative t2118 l2118
def l2120 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2121 := AffineClosure.positive t2120 l2120
def t2122 := AffineClosure.negative t2120 l2120
def l2122 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,-1,-1,1,-1]
def t2123 := AffineClosure.positive t2122 l2122
def t2124 := AffineClosure.negative t2122 l2122
def l2124 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2125 := AffineClosure.positive t2124 l2124
def t2126 := AffineClosure.negative t2124 l2124
def t2127 := AffineClosure.negative t2089 l2089
def l2127 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2128 := AffineClosure.positive t2127 l2127
def t2129 := AffineClosure.negative t2127 l2127
def l2129 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2130 := AffineClosure.positive t2129 l2129
def l2130 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t2131 := AffineClosure.positive t2130 l2130
def t2132 := AffineClosure.negative t2130 l2130
def t2133 := AffineClosure.negative t2129 l2129
def l2133 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,-1]
def t2134 := AffineClosure.positive t2133 l2133
def t2135 := AffineClosure.negative t2133 l2133
def t2136 := AffineClosure.negative t2046 l2046
def l2136 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t2137 := AffineClosure.positive t2136 l2136
def t2138 := AffineClosure.negative t2136 l2136
end W113Vega13.C08

namespace W113Vega13.C08.N2049
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2049.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x7820da47c7a4ac4b24f166,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x57d4cf1658a9d2a619c4da,0x1000120111100,[.raw 2 0x1fdf55f 27 0x5322d2f2d2d022b5a24021f021928180210020f120e6917013002]⟩,⟨2,0x609326c0ba0693ec8b0f12,0x1001200111000,[.raw 2 0x1f7f57f 25 0x1340219320b2b012903c2240a1f641e6e1b0a10640e048d13]⟩,⟨2,0x1ad93bf2265b661689bdb6,0x2001100111000,[.raw 2 0x3f5f57f 28 0x13402193201fa2f01fa2d0b2b012903c2240a1f0a1002b60e048d13]⟩,⟨2,0xdb613345ccf14d63a0bb6,0x201100111000,[.raw 2 0x3f5f57f 32 0x1340130012e06193201fa2f01fa2d0b2b012903c2240a1f0a1002b60e048d13]⟩,⟨2,0x3deac569d9215111f9de0e,0x1001100211000,[.raw 2 0x1f5fd7f 31 0x13402492b242a012901280dd623142005e41e141a0a160a1302fc0e0ea117]⟩,⟨2,0x8f7c7a53b33a6460076124,0x1101001010021,[.raw 2 0x177ddfd 6 0x13302012702]⟩,⟨2,0x9fff642002a721245c298,0x1101001210001,[.raw 2 0x177ddfd 28 0x2ac34193302ac2f0d2b072a012602de230a1201b40e02de13012702]⟩,⟨2,0x5604b6e1a0f43da581b62,0x2110011000111,[.raw 2 0x35f5fd5 28 0x193201fa2f01fa2d0b2b012903c2240a1f0a1002b60e048d13013402]⟩,⟨2,0x63fbe2d108b27a6f8b31e4,0x110211000111,[.raw 2 0x35f5fd5 25 0x19320b2b012903c2240a1f641e6e1b0a10640e048d13013402]⟩,⟨2,0xbf1acdb2b26528097bff4,0x211011000011,[.raw 2 0x3d75ff5 8 0x13002012e020c04]⟩,⟨2,0x1df5b117767e27b3c88998,0x1011010020111,[.raw 2 0x1d77fd5 27 0x5f2d042b0221281d021a281802150214020f280e020d6917012f02]⟩,⟨2,0xd0a6613a8f7263cceb81c,0x110011200111,[.raw 2 0x35f5fd5 31 0x492b242a012901280dd623142005e41e141a0a160a1302fc0e0ea117013402]⟩,⟨2,0x182f9be9916d5986fc192,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x169847f1b6d9298c281562,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017012f02]⟩,⟨2,0x377a54a113c4458fd5bc64,0x110201010011,[.raw 2 0x35fddf5 25 0x1962f01962d062b012902ac240a21781d3c0e02c511013102]⟩,⟨2,0x8877e6ac82519bc69d610,0x10110201110,[.raw 2 0x3dd7f57 28 0x1270202ac34193302ac2f0d2b072a012602de230a1201b40e02de13]⟩,⟨2,0xe0c19a70a0701b014f4b8,0x110010200111,[.raw 2 0x35f7fd5 19 0x1930192e192d012b012a190b01340132013006]⟩,⟨2,0x79fc1e13fecc27744d76be,0x100101121000,[.raw 2 0x37dd77f 27 0x12f025f2d042b0221281d021a281802150214020f280e020d6917]⟩,⟨2,0x2996a0a122112ef0cb8fa,0x100101210001,[.raw 2 0x37dddfd 13 0x192f012b012a1907012d020904]⟩,⟨2,0x43414391c43a584a2b17e,0x110211000011,[.raw 2 0x35f5ff5 10 0x1300224040134020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2049.length) := [(0x3f9b1db855b17507e1a62a,3,41),(0xe0312b0e3293828704c8e0,13,14),(0x24aa9f9a49accf772a4bd0,13,31),(0xaa9c22ea4259285e80d56,13,43),(0x2f33dd78c9255bb11101ac,13,51),(0x23c4b810693fa799908d4c,14,14),(0x131b565a7b6f051bba9e76,14,45),(0x2690fa7962297693147a60,14,48),(0x499f167da33d7cc2bb160,15,43),(0x113263f6ebf88a9fbc78b4,15,46),(0x1b474136f4cbdec0970984,16,31),(0xf4f780ed61d7b19982c208,16,33),(0x18fffd1350f6646af74ec,16,43),(0x65c11e12f41b642b50c94e,16,45),(0x169c514795c23a391a02ea,16,46),(0x56a238d4cb96183acfb9c,17,43),(0xbda312ce7b16f2d5c5dd42,17,47),(0x39099682b324b53c03b90a,17,52),(0x39eef23087cf21e02b5ddc,18,29),(0xced7bbe2edfeec9f67bc4,18,43),(0x56b1fab37faec3ba42204e,18,51),(0x7d179bd1aa6095e784910,19,46),(0x3102f53daa330a5af765e,19,51),(0x407d59c38cfbaf58a9dc4,20,21),(0x1f791df30f4e3cc83547cc,20,22),(0xc2beaceacf6816fd41e64,21,25),(0x1826aa1e83bca7ce0085e4,21,27),(0x4b2c3ec278eb52ba75995c,21,29),(0x16692d6389bd818e0bfb78,22,33),(0xd9f8e0c194afef6952e3c,22,50),(0x1404f900b8211556d8f958,24,24),(0x342890ffef4c4bcac9351c,24,25),(0x12e229a663fa7c0fe6dee,24,40),(0x4112e8a49f43acd2e5342,24,41),(0xaa4e589e2384b8388cc2a,24,42),(0xa2030eddf5fba36900de40,25,29),(0xfb7c61d9f1c42c1e51d7e,26,43),(0x25f644431d5a830169cb058,26,45),(0x18d7c284bdcf4eb5fbf130,26,51),(0x1a40bf27d289e150159418,27,32),(0x1a8822fd4890f55972ab74,28,29),(0x27ceb53e81bac4d8d67b9e,28,50),(0x1be7f1d898727f5bab678e,28,51),(0x34da37a7bf95adb140d394,29,32),(0xbc73c3630e1077688b52cc,30,31),(0x24fefd74da3cc7df3dbf4,30,43),(0x122b280799f2eb96c4fce0,31,31),(0x15e6b16d1c61dec12f347c,31,32),(0x2201ec6907ac9b2b44f0ae,31,43),(0x1902ee829812ffecc556524,31,48),(0xa732a3846679f3cab30c4,33,33),(0x6f25c9a3a5ed9472bc830,33,43),(0x2d993dd36946a07226973e,33,51),(0x2b35ff310f08eee63f8026,35,42),(0x83e9bbb579c5607d8455c,38,47),(0x2fa2f666a28fa2cfbf639,38,48),(0xc4e0ce2c3d63d57c525e2,38,49),(0x3a4def1c9c6330ce6b1bf0,38,52),(0xf2a4b66a541fc6f7575f4,39,40),(0x4196ce2130a51cde1d0108,39,42),(0x1b335944ebed0c6837572,40,43),(0x30d2cb78cba8d9a6bc9189,40,45),(0x2720f87a2166143e09c72,41,43),(0x26d1d7468a6ab0f78c786,41,45),(0x20a9611f2997a2307add1,41,46),(0x5bd1f91d74011a9c11beb,41,47),(0x780ac0e04b48e567a1a59,41,48),(0x4e78e1be0c027c886508e,42,45),(0xa54db0e5de0c9349c77fd,42,46),(0xcd5291d1f42ccca378383,42,48),(0x1b809d6a8cd18cad82e709,43,44)]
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
theorem conclusion : AffineWireTree.Solves t2049 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2049

namespace W113Vega13.C08.N2051
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2051
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2051.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5f6e00195a214a0a80,0x1101001010021,[.raw 2 0x177ddfd 6 0x13302012702]⟩,⟨2,0x5093e734154d638eb0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x26a7ab5c1b0d985230,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x4922cc3d9f846c784,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x96fdf260fbb8e99b88,0x110201010011,[.raw 2 0x35fddf5 23 0x193519341933322d012b012964240a20281d7d13013102]⟩,⟨2,0x2794048bc83074bd52,0x100101011002,[.raw 2 0x37ddd7f 29 0x13502192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,0x59b07423cb5671157e,0x100101012001,[.raw 2 0x37dddfd 8 0x13502012d020904]⟩,⟨2,0x42aa76ec020957ea08,0x1010010102110,[.raw 2 0x1df77d7 8 0x12d020135020904]⟩,⟨2,0x198f29f5e1f45d0e0,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f02192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,0x331421fe26f594a358,0x211011000011,[.raw 2 0x3d75ff5 8 0x13002012e020c04]⟩,⟨2,0x455a1827186d897f9c,0x1000120111100,[.raw 2 0x1fdf55f 29 0x53505340532142f192d012b3224021918180210020f080e4119013002]⟩,⟨2,0xd13e5fced6070f7b4,0x111021000011,[.raw 2 0x357dff5 29 0x13002053505340532142f192d012b3224021918180210020f080e4119]⟩,⟨2,0x2194144bd237ecf094,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017012f02]⟩,⟨2,0x1c82ec86508d8634,0x1011010020111,[.raw 2 0x1d77fd5 27 0x5f2d042b0221281d021a281802150214020f280e020d6917012f02]⟩,⟨2,0x41480df6527bdbe880,0x100101121000,[.raw 2 0x37dd77f 27 0x12f025f2d042b0221281d021a281802150214020f280e020d6917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2051.length) := [(0x2c2e281775230a7468,13,14),(0x7938989e33363ee188,13,51),(0x23f3f44beb9e525936,13,53),(0x447c9c77d42ed6b528,14,14),(0x13ea72eed69e0fbe30,14,22),(0x1195ecbe75b32a41a0,14,25),(0x5bf5fca26fe6a99d8,14,43),(0x3379fc4b8d7a3606f8,14,45),(0x2f2513df04a7065b88,14,48),(0x9fa7d507856508f0ac,15,45),(0x2b4feacc51fb41f026,15,53),(0x6123661a728484a8b8,16,33),(0x46c9237e47b6364ca,16,43),(0x121032dbbc4aad7dafc,16,45),(0x2b172cbc009b968ff4,16,46),(0x51d9710b7863fd7478,16,51),(0x40ddc61f7f78d4098,17,25),(0x514c1fa5fe18b7e70,17,36),(0x3ed44830561f0d2054,17,47),(0x8d51d7794908b91708,17,50),(0x1ae9808824a6dc7404,18,43),(0x8a6c2231e5cd970240,18,45),(0x5875d37f9abe43eb74,18,46),(0x11dc289353c0f3c740,18,51),(0x180f51a98ca629e6f4,19,50),(0x7293af5d5059884020,19,51),(0x725fde65a5f5f41580,21,29),(0x35fcbf9b23f5ed3af4,22,45),(0x291bed08f224b0a440,22,52),(0x25e2a12f522413d068,23,51),(0x113c784b33716f6cc8,24,25),(0x27f0c93ef7713be370,24,37),(0xc3a6d90dad90b7f90,24,40),(0x65ec3746b7c35abf4,24,41),(0x49544745f5fbdc520,25,38),(0xbf46c81a7b6da060,25,42),(0x5941f5f4246aeeac0,25,43),(0x363d2a84e53b713ad4,26,53),(0x6d09394b43108f057c,28,52),(0x2106769600983db77a,28,53),(0x224d3ba28f54ffc040,29,31),(0x9932b97f75278fe20,29,40),(0x533cd563007f939430,30,53),(0x10b5e4c3fab921d9f0,31,32),(0x13a5a99c786e975fd48,31,48),(0xa3809817b6a2f436fc,31,51),(0x8b7080bd78b86f944,32,42),(0x2b172cbc009b968ff4,32,49),(0x47889c40512fb4323c,32,53),(0x2633b5b0d835a34580,33,51),(0x18e53188c62ca2e879a,33,53),(0x8c0e687d1b569e9b6,38,47),(0x356112f27d42cafae8,38,49),(0x30fbc00a1624487ef8,38,53),(0x161c44ce0edba540b3,39,42),(0xdbc2879b57ee4bb3,40,43),(0x588ead9071a894720,40,45),(0xd72b7c1976520cc86,40,46),(0x158f590707e6f9aa72,40,48),(0x1c417f08dc1c93fa2,40,52),(0xae60b42267c0940bc,41,51),(0x15e94abc67fd5c5970,41,53),(0x3287729c64092435,42,43),(0x56613291d323152b2,42,45),(0x51479f92b198f806a,42,46),(0x11415c182fa331dc53,42,47),(0x196b38d00bffe984bc,42,50),(0x1d5870ec430c35183b,42,52),(0x121bf133be55b0354,43,43),(0x20c5d8c301773bff7e,43,45),(0x1477d64b4cde29b2f5,43,47),(0x13686c05892f1dfb91,43,50),(0xda35b149514681d8d,43,51),(0x295201d93172a591ce,43,52),(0x2c1a8be86ef917ffc,43,53),(0x6bb9efd60184f867e2,46,50)]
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
theorem conclusion : AffineWireTree.Solves t2051 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2051

namespace W113Vega13.C08.N2054
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2054
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2054.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x5aab74064ae79e900,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x9e3e15ab251211560,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x62863e64833cbb0f8,0x1001010101120,[.raw 2 0x1f7775f 38 0x1370131012d0602ac3402ac3301962f03c22d0c2b0129062809b0240a213c2003a41d09c917]⟩,⟨2,0x402f2d79586ba385c,0x1001210101100,[.raw 2 0x1f7775f 34 0x1310202ac3402ac3301962f03c22d0c2b0129062809b0240a213c2003a41d09c917]⟩,⟨2,0x351809b14a60960d4,0x1002110101100,[.raw 2 0x1fd775f 8 0x131020137020a04]⟩,⟨2,0xb13a69f0bfdee77e0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x38e919a48566df234,0x101001010021,[.raw 2 0x377ddfd 21 0x137021932322d012b012932240a1f1e140a107d11]⟩,⟨2,0x24bdfc43ae0eaecc,0x1101001010021,[.raw 2 0x177ddfd 6 0x13302012702]⟩,⟨2,0x15c2e9adce4f2cec2c,0x110101010021,[.raw 2 0x35dddfd 38 0x2ac3402ac3301962f03c22d0c2b0129062809b0240a213c2003a41d09c91701370131012d06]⟩,⟨2,0x28aa55db7e60fda60,0x1010110101120,[.raw 2 0x1dd775f 21 0x1932322d012b012932240a1f1e140a107d11013702]⟩,⟨2,0x121579eaa4b6fdf0c,0x1010110121100,[.raw 2 0x1dd775f 23 0x1932322d052b0129042632240a1f1e140a0f7d13013702]⟩,⟨2,0x179abf7723316065c,0x110101210001,[.raw 2 0x35dddfd 17 0x192f012b012a320a190901370131012d06]⟩,⟨2,0xd792eb5f43e7878f8,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0203c235122b172a052905263221321a01e616088111]⟩,⟨2,0x104d20aa228aabb7b8,0x1000120111100,[.raw 2 0x1fdf55f 21 0x32361932012b012932240a1f1e180a107d11013002]⟩,⟨2,0x1fa37087f0b8720b0,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013302]⟩,⟨2,0x342a3ff466f0a2334,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013302]⟩,⟨2,0xb36b919b92ea6c510,0x1011010200111,[.raw 2 0x1d77fd5 24 0x3c235122b172a052905263221321a01e616088111012f02]⟩,⟨2,0x506d50d3b34db7920,0x1011010020111,[.raw 2 0x1d77fd5 23 0xf360535012b0221061d02180814080e020d1913012f02]⟩,⟨2,0x83c60a790cb1b960,0x100101121000,[.raw 2 0x37dd77f 23 0x12f020f360535012b0221061d02180814080e020d1913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2054.length) := [(0x7d3841704d14f64690,3,14),(0x4e4f384fa0e5926520,3,16),(0x9665caf6cfe990958,3,40),(0x489b149fca1fdddc0,9,40),(0x1635a338216a1470c8,14,14),(0x9144c66a5fb123c40,14,31),(0x3abcb4195b8fbe8d4,14,45),(0xec79d7f25ef6bc7c4,14,47),(0x49e2cf0bf80c177c60,15,36),(0x2c80cc1e692dc336,16,43),(0x15cc7921b51d241964,16,49),(0x1215f9b52d4efebc10,17,36),(0x4dc8fb0772fe06f7e0,17,47),(0x192e4b9d8ef5ffdca,18,43),(0xb6efe8fb72d95edf8,18,49),(0x25c6c4b87b19f12158,18,54),(0x40257f31a0423dd8,20,36),(0x4dc0a2daf7758d6,20,43),(0x1f5c19655be546063c,20,45),(0x5b270d63a3d409e50,22,22),(0xbc7d727dfd41551e,22,43),(0x27a93d3233a16307f8,22,45),(0x266247ad6e78e829d4,22,49),(0x67d2f06c7d1499f88,23,29),(0x2c80cc1e692dc336,23,43),(0x7109f70145280da8,24,40),(0x1ec92b9a520509c928,24,50),(0x1bf4b50d5f1e260e6c,25,49),(0x1b6a55a858e77e9690,26,36),(0x7347a2212fe19e428,29,29),(0x3ade7a8a2a3dcda390,29,36),(0x423b8a385f1cc614,29,43),(0x14b871f5087ad3af5c,29,50),(0x1547b864000efaece,31,43),(0xf5e17f6a30655be30,31,45),(0x264f104ba4852b8b30,31,47),(0x27397585a9ca83c28,31,51),(0x54438200ff442bb3e0,32,36),(0x12224a67a894b9500,32,40),(0x19d881675deded15f4,32,49),(0x5792ac549966e8cb60,33,36),(0x1352cd75028e595ea,33,43),(0x10a176e2211299d228,36,38),(0x5af0c70bb89062180,36,41),(0x207405390e5f75e0,38,40),(0x12cb32e868b3e6b44,38,45),(0x1c69c2ac6c13e07d0,38,48),(0x345b2a674bdbf492,40,43),(0x2d55ba032573cf480,40,48),(0x31b26a5ceb937c3b0,40,49),(0x16347f0c078653274,40,54),(0x7c74c4d8b7fcd7f30,40,55),(0x39431f2cce6c3b58,41,43),(0x3141df5d50080fa84,42,50),(0xd50122e25b139bd,43,43),(0x728f4ad74b4fa4a01,43,45),(0xafebd356e8e868d2,43,51),(0x352cdd827739d2126c,45,49),(0x1cf883a0a7a73791ae,47,49),(0x27294c684dbb0799ba,47,51),(0x24989bb86c1af231f8,47,54),(0x435c1a356bad32b6,47,55),(0x65ae9cec011cb18f7c,51,51),(0x64b712e804ba3fb058,51,54),(0x3ad5aa9247c206f5e8,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2054 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2054

namespace W113Vega13.C08.N2056
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2056
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2056.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x58c1432a677a9f97c8,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370133012e06013002]⟩,⟨2,0x30a4ab511fec300588,0x1101001010021,[.raw 2 0x177ddfd 6 0x13302012702]⟩,⟨2,0x36f16bf3daee7ce4e8,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201370133013006]⟩,⟨2,0xad97e175640e494a30,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x453b131af4e7194058,0x1001210101100,[.raw 2 0x1f7775f 34 0x1310202ac3402ac3301962f03c22d0c2b0129062809b0240a213c2003a41d09c917]⟩,⟨2,0xc570c5c85d07d5290,0x1001010121100,[.raw 2 0x1f7775f 36 0x13602090402ac3402ac3301962f03c22d0c2b0129062809b0240a213c2003a41d09c917]⟩,⟨2,0x18ebf5e4ad4c8187c8,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0203c235122b172a052905263221321a01e616088111]⟩,⟨2,0x1a238ea86994bd6d8,0x1000120111100,[.raw 2 0x1fdf55f 21 0x32361932012b012932240a1f1e180a107d11013002]⟩,⟨2,0x3e7813cc647f01c050,0x1001120111000,[.raw 2 0x1f5f57f 19 0xf3805310a24041d021802170210140f013402]⟩,⟨2,0x3a83857e057cf14210,0x110021000111,[.raw 2 0x35fdfd5 19 0x134020f3805310a24041d021802170210140f]⟩,⟨2,0x772356a358d6f6eb40,0x1011010200111,[.raw 2 0x1d77fd5 24 0x3c235122b172a052905263221321a01e616088111012f02]⟩,⟨2,0x1905ed9d4cb3e6e7a0,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013302]⟩,⟨2,0x2553b7352bc8236d98,0x110201010011,[.raw 2 0x35fddf5 34 0x2ac3402ac3301962f03c22d0c2b0129062809b0240a213c2003a41d09c917013102]⟩,⟨2,0x5f43b61e92176e98,0x1011010020111,[.raw 2 0x1d77fd5 23 0x5350f2d012b0221061d08180214080e020d1913012f02]⟩,⟨2,0x908bafc9058d109c8,0x110101020111,[.raw 2 0x35ddfd5 30 0x4b36193532344b32192e032b032a2821461d0a1b14100a0e01c819013802]⟩,⟨2,0x1903c46b1c52e587a0,0x110121000111,[.raw 2 0x35ddfd5 21 0x32341932012b012932240a1f1e1b0a107d11013802]⟩,⟨2,0x8c8dd718ff41531d8,0x1001010121000,[.raw 2 0x1f7777f 30 0x138024b36193532344b32192e032b032a2821461d0a1b14100a0e01c819]⟩,⟨2,0x460707dda9874f6e20,0x100101121000,[.raw 2 0x37dd77f 23 0x12f0205350f2d012b0221061d08180214080e020d1913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2056.length) := [(0x997443f07305f1eb80,3,13),(0x8a680ac05f861ac220,3,16),(0xc0841209f6e8b1eb6,13,43),(0x8e9dc39c019f42ff68,13,51),(0x65426698f3d70def90,14,14),(0x448ca9fd7901658a40,14,31),(0x315b0a9e23a8410630,14,45),(0x100aff5a324d246230,14,52),(0x65aa542e618b0c8d0,15,45),(0x2460f4ccac21ff6f40,16,33),(0xba45760ae87457f0,16,43),(0xbd623442a9aabcda0,16,45),(0xe1fcccbadc04f6e18,16,46),(0xe1fcccbadc04f6e18,16,50),(0xab0ad9a50026c5e878,16,51),(0x3d5624cc5b5e4cdd38,16,54),(0x10175b069cabc4ba500,17,47),(0x40037f04531b64368,17,56),(0x498b4f5436a9f4e900,18,51),(0x92d4bc655bb97f3fe8,18,54),(0x28595a2599f5fd1f6,19,43),(0x120626d23ffc72a80,20,43),(0x3dc901585b703243658,20,45),(0x51a4e930a809006b00,21,29),(0xade46c3bbf5771f290,21,56),(0x3dc5e5284120a221b0,22,29),(0x1cde22bab1270966e0,22,43),(0x612a4a4385d478fcd0,22,53),(0x4a6cb7f68d48c7f9d0,23,29),(0x2376e178d35803ad70,23,51),(0x76f1e370cb0bd147f8,23,56),(0x5a1922977c9e080eb0,24,45),(0x10acb4d1f6ecca1bbb0,24,55),(0x12157f07bf1647cf0d8,24,56),(0x79450c789016f530e0,25,29),(0x1401e57f6a9997e8e48,25,49),(0x2e7b351bc78bf1c870,26,51),(0xa6f1773563a833e388,27,47),(0x4910c02ec99311740,28,43),(0x1b90ddaca6d5837b58,28,48),(0x15babc4dc5f414ce10,28,49),(0x6fcd6dfe79c66d30f0,29,29),(0x65a09b8ddf88f808,29,43),(0x121f0b2d1214c60568,29,48),(0x475d9d5a316b87488,30,43),(0xa96128c669bec0000,31,40),(0x20509552be73ac0488,31,46),(0x50e14bda39fd4c1d48,31,47),(0x12d08855e75844a9ef8,31,48),(0x491ece62c51d51cfb8,31,51),(0x1d72367068492c258a0,32,36),(0x1d8745f4f8e47f62ca0,33,36),(0x426b5d40c09937aa28,33,51),(0x5f9f8b7d6eb3deba0f0,36,46),(0x18ec2e956a56e5a9f0,38,47),(0x323526a1dc4720690,38,56),(0x1d4cb9e6f445636d400,39,55),(0x1fd80e42405a244f4,40,43),(0xcd4955b56f76a2988,40,49),(0x4a5ebb5fa5acb60d8,40,51),(0x2a748496f032d589,41,43),(0xdd6c700b6b03f344c,41,49),(0x6e70914efa4081c,42,47),(0x1c3a6568e88f22e1c8,42,50),(0x3aa1382711fd7b4e3c,43,45),(0x27a836989eb3fb5ec8,43,47),(0x2509424adee809d521,43,51),(0xa2a7554775fa0e4dc,46,47),(0x2d79f551a9c0677818,46,55),(0x3e5340ad858dfa8128,48,48),(0x12577f71cc6447e1b7c,50,51),(0x7ef37c0e406e002340,50,56),(0x23cc12a7801c973c144,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2056 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2056

namespace W113Vega13.C08.N2057
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2057
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2057.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x19176,0x1101001010021,[.raw 2 0x177ddfd 6 0x13302012702]⟩,⟨2,48991,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0203c235122b172a052905263221321a01e616088111]⟩,⟨2,0x23e53,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370133012e06013002]⟩,⟨2,78898,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702013302]⟩,⟨2,0x2deaa,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1fde1,0x1000120111100,[.raw 2 0x1fdf55f 21 0x32361932012b012932240a1f1e180a107d11013002]⟩,⟨2,39936,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013302]⟩,⟨2,25928,0x110201010011,[.raw 2 0x35fddf5 28 0x1963801962f01962d062b012902ac240a21781d3c0d03db13013102]⟩,⟨2,0x1b068,0x1011010200111,[.raw 2 0x1d77fd5 24 0x3c235122b172a052905263221321a01e616088111012f02]⟩,⟨2,0x1f0ac,0x110101000211,[.raw 2 0x35ddff5 8 0x138020136020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2057.length) := [(1638,0,0),(6216,0,1),(6255,0,2),(5232,0,3),(4559,0,4),(5624,0,5),(4854,0,6),(5778,0,7),(5754,0,8),(5352,0,9),(5474,0,10),(5541,0,11),(6402,0,12),(1943,1,1),(4958,1,2),(4307,1,3),(6042,1,4),(5384,1,5),(5542,1,6),(5985,1,7),(5686,1,8),(6645,1,9),(4946,1,10),(4585,1,11),(4312,1,12),(2195,1,43),(2473,2,2),(5452,2,3),(6389,2,4),(4696,2,5),(5293,2,6),(5475,2,7),(5050,2,8),(5162,2,9),(5425,2,10),(5630,2,11),(5140,2,12),(2137,3,3),(5661,3,4),(6048,3,5),(4972,3,6),(5715,3,7),(5961,3,8),(0xfcd82,3,9),(4453,3,10),(4928,3,11),(5677,3,12),(58939,3,14),(10443,3,15),(48304,3,16),(0x739f5,3,29),(53426,3,43),(0x71b6b,3,46),(0x3695d9,3,48),(0xc47ac,3,49),(0xac6d7,3,51),(0x193bea,3,53),(0x18e85f,3,55),(1733,4,4),(5877,4,5),(6161,4,6),(5604,4,7),(5733,4,8),(5883,4,9),(5528,4,10),(5544,4,11),(5073,4,12),(2454,5,5),(5854,5,6),(5495,5,7),(5189,5,8),(5894,5,9),(6353,5,10),(5309,5,11),(4658,5,12),(2236,6,6),(5012,6,7),(5558,6,8),(4768,6,9),(4964,6,10),(5193,6,11),(6560,6,12),(2393,7,7),(5127,7,8),(4291,7,9),(5176,7,10),(5793,7,11),(6235,7,12),(2586,8,8),(5198,8,9),(5848,8,10),(5523,8,11),(5295,8,12),(2171,9,9),(5591,9,10),(5169,9,11),(6418,9,12),(2270,10,10),(4643,10,11),(5729,10,12),(2899,11,11),(5753,11,12),(0x1ca5f,11,43),(1932,12,12),(0x13f57d,12,46),(67340,14,31),(0xe10ef,14,47),(0x97401,14,48),(0x268e6,14,56),(86305,18,31),(7067,18,43),(0x5db87,18,50),(0x68c2b,20,45),(0x22da2,20,54),(67877,23,29),(65378,23,46),(0x52fb0,24,45),(0x9f48a,24,47),(59,25,29),(4117,26,43),(11248,29,40),(0x62ebb,29,50),(0x311ed,29,54),(4199,31,43),(0x333a1,31,47),(0x12ca90,32,36),(35306,32,49),(59517,33,55),(0x2dbb8,34,50),(70052,34,54),(0x6076e,35,36),(31171,35,43),(0xffe84,35,49),(0x11571e,35,51),(0x29fa2,36,46),(2473,38,47),(19889,38,49),(0x5574c,39,55),(1910,40,43),(6148,40,50),(379,43,43),(36023,43,45),(14104,43,47),(38258,43,48),(34526,43,51),(0x6754c,45,46),(0x26c21,45,51),(71780,45,54),(0x14cf4a,46,47),(0x2d369,46,55),(0x1beaa0,47,47),(0x19226b,47,48),(0x55e22,47,49),(0x432d8,47,51),(0x37521,47,54),(0x2b9af,48,48),(53535,48,50),(0x75859,48,56),(0x4207e,49,50),(0x43f6e,49,51),(80521,50,51),(0xc2a65,51,51),(0x294c97,51,54),(0x1b963,51,56),(0x25f5eb,54,55),(55273,55,56),(0x78bec,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(246,![40,10,19,-1,-38,28,17,-23,1,-12,-23,-2,-7]),(374,![7,-19,19,0,-7,-25,-2,21,-7,-23,-20,40,14]),(384,![14,-30,-3,-2,-12,-12,27,24,3,35,5,0,-40]),(713,![15,28,-9,40,-1,-23,17,-10,-19,-12,33,17,-13])]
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
theorem conclusion : AffineWireTree.Solves t2057 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2057

namespace W113Vega13.C08.N2058
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2058
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2058.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xbab9152,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0xc827f34,0x1101001010021,[.raw 2 0x177ddfd 6 0x13302012702]⟩,⟨2,0x2a7f157,0x121101010001,[.raw 2 0x375ddfd 11 0x1936012b01261907012d02]⟩,⟨2,0x10ad474b,0x1000120111100,[.raw 2 0x1fdf55f 27 0x5322d2f2d2d022b5a24021f021928180210020f120e6917013002]⟩,⟨2,0x381c8dc,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x6a1a7cc,0x100101211000,[.raw 2 0x37ddd7f 24 0x12f0203c235122b172a052905263221321a01e616088111]⟩,⟨2,0x23f12fc,0x110201010011,[.raw 2 0x35fddf5 32 0x4b364b344b334b2f01962d062b012903c2240a211e20781d1e0d03db19013102]⟩,⟨2,0xdfde80,0x1011010020111,[.raw 2 0x1d77fd5 23 0x5350f2d012b0221061d08180214080e020d1913012f02]⟩,⟨2,0x2d51eb5,0x100101121000,[.raw 2 0x37dd77f 23 0x12f0205350f2d012b0221061d08180214080e020d1913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2058.length) := [(0x953e8,0,0),(0x12a512,0,1),(0x12a8c6,0,2),(0x12a609,0,3),(0x12a2d4,0,4),(0x12a776,0,5),(0x12a573,0,6),(0x12a536,0,7),(0x12a64f,0,8),(0x12a441,0,9),(0x12a495,0,10),(0x12a5a6,0,11),(0x12a3a9,0,12),(0x953b5,1,1),(0x12a3b2,1,2),(0x12a5bb,1,3),(0x12a6e2,1,4),(0x12a5e2,1,5),(0x12a563,1,6),(0x12a594,1,7),(0x12a689,1,8),(0x12a70f,1,9),(0x12a5c5,1,10),(0x12a3fe,1,11),(0x12a5e5,1,12),(0x16556c09,1,45),(0x13baf364,1,54),(0x95545,2,2),(0x12a561,2,3),(0x12a2e0,2,4),(0x12a4a8,2,5),(0x12a561,2,6),(0x12a540,2,7),(0x12a4b0,2,8),(0x12a292,2,9),(0x12a491,2,10),(0x12a936,2,11),(0x12a418,2,12),(0x10a023fdd,2,54),(0x952af,3,3),(0x12a5bf,3,4),(0x12a575,3,5),(0x12a5a2,3,6),(0x12a5c4,3,7),(0x12a595,3,8),(0x12a5f4,3,9),(0x12a5f8,3,10),(0x12a5cd,3,11),(0x12a593,3,12),(0x9d4aad3,3,13),(0x364396d0,3,14),(0x914bf34,3,15),(0x20b0d70,3,18),(0xf6ede3f,3,19),(0x895e9b3,3,20),(0x2132f2da,3,23),(0x6cdf850,3,24),(0xfa03fa6,3,26),(0x9b115ce,3,27),(0x1a401601,3,28),(0x95489,4,4),(0x12a4cc,4,5),(0x12a5dd,4,6),(0x12a6ac,4,7),(0x12a4ac,4,8),(0x12a6d8,4,9),(0x12a60b,4,10),(0x12a57e,4,11),(0x12a953,4,12),(0x9541c,5,5),(0x12a58d,5,6),(0x12a4bc,5,7),(0x12a70c,5,8),(0x12a71a,5,9),(0x12a5ff,5,10),(0x12a2b6,5,11),(0x12a322,5,12),(0x9c6b325,5,50),(0x9531a,6,6),(0x12a5e7,6,7),(0x12a5d8,6,8),(0x12a5ee,6,9),(0x12a640,6,10),(0x12a5ed,6,11),(0x12a5b4,6,12),(0x95338,7,7),(0x12a602,7,8),(0x12a5a8,7,9),(0x12a63b,7,10),(0x12a55e,7,11),(0x12a5d0,7,12),(0x953f4,8,8),(0x12a688,8,9),(0x12a618,8,10),(0x12a31d,8,11),(0x12a381,8,12),(0x95429,9,9),(0x12a6d8,9,10),(0x12a2c3,9,11),(0x12a5d7,9,12),(0x95380,10,10),(0x12a47f,10,11),(0x12a5b2,10,12),(0x955f9,11,11),(0x12a815,11,12),(0x954bc,12,12),(0x599421fc,12,24),(0x61905771,12,29),(0x6e43f97,12,43),(0xec04a0c5,12,45),(0xf76e31e4,12,46),(0x5eee8228,12,50),(0x2a07239c,12,51),(0x4e2488e,13,50),(0x23e205d,15,43),(0xf7439e6,15,47),(0x3b888d2,15,50),(0x309c191f,16,45),(0x118dce8,19,43),(0x14d677a,19,47),(0x17b6be,19,50),(0x286af34,20,43),(0xa7c348f,20,45),(0x6c7c3e7,23,46),(0xde03df,23,51),(0x1eefd649,24,36),(0x3e844ab9,24,47),(0x21fab8dd,24,49),(0xa96904d,24,54),(0xbe046e7,25,50),(0x15b7846,26,43),(0xd531acc,27,47),(0x255c27,28,43),(0x7713e5c,28,50),(0xeeb908,29,43),(0x2361690c,29,47),(0x6db0298,29,51),(0x2341c6e1,31,47),(0x1c02eabe,32,36),(0x83366c9,32,49),(0x35b8eac,32,54),(0x2502ca1,33,45),(0x248d5880,33,49),(0x2c3d9ab,34,43),(0x71a54f95,34,50),(0x39c1529c,36,44),(0x15bc0921,36,47),(0x1f987755,36,51),(0x33169fc7,36,53),(0x3acc7cc5,39,49),(0x8a4bc44e,39,54),(0x2380c2,40,51),(0xdc2176,41,47),(0x6efd4,41,50),(0x14a02e,43,45),(0xb5de75,43,46),(0x4aeef7,43,47),(0x106f242,43,50),(0x5cd503,45,45),(0x65744d69,45,46),(0x82670f33,46,47),(0x189b3e35,46,49),(0x3ee0d99e,46,54),(0x2a6bedf8,47,51),(0xbdc6ee05,49,53),(0x260e21e5,50,50),(0x1c28222f,50,53),(0x66026c5,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(16556,![25,-5,40,0,-29,5,-9,-21,-12,-20,-24,35,-5]),(70886,![23,-40,39,0,-26,4,10,-1,-15,-19,10,20,-19]),(0x1c92a4,![18,-9,40,0,-23,-20,-2,14,16,-38,-14,18,-22]),(0x28afb,![19,6,-4,0,-22,31,-2,-5,25,12,2,-40,-37]),(0x28adfce,![0,4,-2,-3,-1,0,2,-2,-1,-3,4,2,-2])]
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
theorem conclusion : AffineWireTree.Solves t2058 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2058

namespace W113Vega13.C08.N2061
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2061
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2061.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xbb99a39d43368420,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0x444d26fcc1447b498,0x1000120111100,[.raw 2 0x1fdf55f 29 0x53505340533192f192d012b2824021f02191618020f0a0e3c19013002]⟩,⟨2,0x354f80911ddba9210,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x2228faa3518bb4d0,0x10110201100,[.raw 2 0x3dd7f5f 14 0x13302013501340130022302090a]⟩,⟨2,0x3eec52e320f8c9520,0x100101211000,[.raw 2 0x37ddd7f 25 0x12f0219341930022b012a0126322214160a150a140a0e6415]⟩,⟨2,0x18208d0787a966898,0x1011010020111,[.raw 2 0x1d77fd5 34 0x193404a62d1c2b192703260a2101e61d141a01dc18281402840e140d05a319012f02]⟩,⟨2,0x28240cf280b6b5b08,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x551b730361ae96d10,0x110201010011,[.raw 2 0x35fddf5 33 0x4b35193403a92f03f42d162b02290784240a20281e03a41d01be0e08b317013102]⟩,⟨2,0x202c5f082ff2a430,0x211011000011,[.raw 2 0x3d75ff5 8 0x13002012e020c04]⟩,⟨2,0x39cfd823335df88,0x10210101100,[.raw 2 0x3df775f 12 0x13302013501340130020908]⟩,⟨2,0xab49486328d7b928,0x100101121000,[.raw 2 0x37dd77f 34 0x12f02193404a62d1c2b192703260a2101e61d141a01dc18281402840e140d05a319]⟩,⟨2,0x39432150fa11cab8,0x1101001210011,[.raw 2 0x177ddf5 14 0x13501340130022302090a013302]⟩,⟨2,0x1df4a5b76b33b10b8,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2061.length) := [(0x9a4a14e445ef23178,2,51),(0x5f1feca889ae2f0f70,3,34),(0x113b69b68034dbf8,3,40),(0x396c053676256348,3,42),(0x692ecacebfa06f090,12,25),(0x196a5ce3abe9c770,13,25),(0x163b1c13c061d5b4,13,43),(0x2a28a24f3fc47f13c,13,47),(0x225c81abb89eccc60,13,53),(0x7e7113048b53d5e9a,14,45),(0x219ac8af34a385fc8,14,48),(0x16f1688b486e7d4530,14,53),(0x58e61ad0b34fb478,16,43),(0x75fc0acc55bcc5de0,16,45),(0x3c5101112bbbc0c0c,16,52),(0x31a6b107047262b5e,17,47),(0xb42ba8395d58498,17,53),(0xb92da6e886069ee0,18,45),(0x81c2de59eaa48474,20,43),(0xec6b0156e0899f712,20,45),(0x8581c0426f1600c,21,43),(0x430ced277c68180d0,22,29),(0x840f433092b80620,22,43),(0x83451b389ba8d65c8,22,45),(0x18a1f8d134edc1f88,22,52),(0xe78f24b5a1f12140,23,52),(0x9d967d554c7a0690,24,25),(0x2d2ab28dd6ba80970,24,45),(0x86376e3fbac367504,24,47),(0x6bf3ea6d13fe45f28,24,49),(0xb755b7380192a4638,24,53),(0x162236026897a1d90,25,29),(0x1632532bb0e42fd8,25,38),(0x502493370465af48,25,43),(0xc159ac6dc0326568,26,45),(0x2379203961c733328,28,52),(0x43df132d17d180010,29,31),(0x50e3fd2e41c02c8dc,29,47),(0x4d3de6fc6276425a8,29,49),(0x192eaf5f000df32ec,29,51),(0x12118f77150f369e0,30,52),(0xd8e310d8de362b1f0,31,48),(0x3c7af8a059fdc7e0,32,36),(0xa5455a909512d6d8,32,48),(0x25737f2e70b6158c0,32,51),(0x1a1f6a5aaf505c0c8,32,52),(0x3d6c06e1631007300,33,34),(0x52a275b3119713670,33,36),(0x29f5ec42ac4f8d28,33,42),(0x2607ebc9ef8d53fec,33,51),(0xc791c52546c833a60,33,53),(0x114aba31e1b6767188,36,46),(0x8f2de23d18d23a6c,38,47),(0x58458f4964f2ff00,38,48),(0x2869efa9a03c3e76c,38,49),(0x532a669fd9b540160,39,52),(0xd023e0af15317fe,40,43),(0x37e0ced6957e7ae,40,52),(0x77175f4b9b4e586,41,43),(0xb98be82e7e8ce17f,41,47),(0x17ee0df964a9b2c8,41,52),(0x653e067b78536b1c,42,50),(0x5307475c2a0c344c,42,52),(0x5a433a1c3ba0ea6,43,43),(0x776a884102e0b84f,43,45),(0x762242ebee80eb6,43,50),(0x896343fee24f4c84,43,52),(0x1eef5e5826b3a3720,43,53),(0x1d6ece83a42f6d4d34,44,53),(0xf726f79fc6ba6624c,45,49),(0x2ee9eda75f3ea5e4c0,45,53),(0x4cc70899bbd408fc0,46,47),(0xda2f12651a83e5af0,46,53),(0x587350af35dd6a5c5,47,47),(0x2b3ebbc32b8feb4869,47,53),(0xc950b9d137030f93a,50,52),(0xdff29b6a8b9b70c56,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2061 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2061

namespace W113Vega13.C08.N2063
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2063
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2063.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x27e226ea4a3ac04,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x3065356d504c8f0,0x1000120111100,[.raw 2 0x1fdf55f 27 0x5322d2f2d2d022b5a24021f021928180210020f120e6917013002]⟩,⟨2,0x126e4c23cd9bc54,0x1001101210000,[.raw 2 0x1f5ddff 29 0x136024630462e032b018c231c1f021e021c021a1c161e10020e019117]⟩,⟨2,0x2baa64b07be8434,0x1001210101100,[.raw 2 0x1f7775f 27 0x1310201962f01962d062b012a02ac240a21781d320e0a0d02c513]⟩,⟨2,0x2fa7b78ab3ee0f8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1eda549d883f020,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f020196350196340c2b132a012907260a210a1a01fa163c0d068715]⟩,⟨2,0x2b132b2d4a1d70,0x1010010201111,[.raw 2 0x1df7f55 27 0x2932d082b032a281f28160a1528120a1002ac1101360130012e06]⟩,⟨2,0x1d1f26f43e66a7c,0x110010201111,[.raw 2 0x35f7f55 29 0x4630462e032b018c231c1f021e021c021a1c161e10020e019117013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2063.length) := [(0x476159cec5983a,1,46),(0x11a8fd574d165574,3,13),(0x65e809b0a4b75c8,3,15),(0x8df22564b289d34,3,16),(0x62be296a4e20f0,3,29),(0x2132007b88808a5c,3,34),(0x1afbf67a19a7526,3,37),(0x148b3a5834bc442,3,40),(0x6c5e983d2f2416a,3,53),(0x1403dcf46c9d17fa,3,54),(0x50276541871e1e0,12,13),(0xb2ef9b970a29290,12,14),(0x2b7cf26b5fb00058,12,45),(0x30e5812046bc400,12,52),(0x6c08e6bfda1f0b8,13,47),(0x18ef21e87001e0,14,14),(0x16576992d353ab0,14,18),(0x355856d4806a6c4,14,47),(0x349e47d6dffa0c,14,48),(0x2acf7a18b82b4b8,14,49),(0x3f767562d48e14,16,43),(0x1d4dc930f9d288,16,45),(0x8ded4580b89753c,16,46),(0x2792cb801892af4,17,47),(0x3fe7f94ae5ab6c,18,43),(0xb933641f04279ba,18,46),(0x2ca128b83580be,19,46),(0x4de1468583b044,20,43),(0xa3ac44cc8d15510,20,45),(0x33c64e38ffa1614,22,46),(0x47c1b59a5dee28,22,53),(0x368ba27cf31fc,23,43),(0x3323bcf6ff3278,24,43),(0x1390b95fe3545fc4,24,45),(0x8237a468adde034,24,47),(0xda53f7726b89504,24,49),(0x8f9b3d59ecec5f0,24,54),(0x3ae7d447f69f30,25,54),(0x3bc56b3c69b11e,26,43),(0x283363decc3a308,29,31),(0x2cb4188badbdb0,29,43),(0x9aef517178393bc,29,45),(0x13eeec1e5e67a64,29,46),(0x68c7b764946e40c,29,47),(0x1f2c4d799933b84,29,51),(0x1f2c4d799933b84,29,52),(0x7916e2a36be88d8,29,53),(0x135bb8524d3a568,31,31),(0x48d110ab8ead890,31,36),(0x7cd4ed7640417a8,31,47),(0x3a90d41d8d016e0,33,36),(0x20e640b2b50e06,33,43),(0x5047ffefbe9cc84,33,47),(0x1c3298ffab354ef8,34,45),(0x2ac3730acae293a8,36,46),(0xeb06e6bd98a7574,36,47),(0x1431c5dc571f9368,36,50),(0x815b95915f63674,36,51),(0x93c407e7dc75264,36,52),(0x22dbe3baf669c4d4,36,53),(0x5e3fba0cbdcb8,38,47),(0x5fa2452d75e83,40,43),(0x9f1f0c0398bce,41,43),(0xd69a7a8b1309,43,43),(0x4277e17788d20,43,44),(0xc3aac5803397ef4,45,45),(0x6e60f5aed2f852a,45,46),(0x934392b3e88df8,45,52),(0x3ca4b67a2274f7a,47,47),(0x162d12dc1cd7a516,47,54),(0x2c1b5492d72fad22,48,49),(0x7ab82e1e8fb884e,48,53),(0x11fa76e8b5127f5c,49,50),(0x80ce3c81554f508,49,53),(0x1655be76cc037f6,49,54),(0x934392b3e88df8,51,51),(0x934392b3e88df8,51,52),(0xe662b7bf8a1b21a,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2063 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2063

namespace W113Vega13.C08.N2065
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2065
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2065.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xf1f457eaa45ab075e8,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13702013602]⟩,⟨2,0x216c45b372e257ae9b0,0x1001210101100,[.raw 2 0x1f7775f 27 0x1310201962f01962d062b012a02ac240a21781d320e0a0d02c513]⟩,⟨2,0x2e73a78278477143cb8,0x110010002111,[.raw 2 0x35f7fd5 6 0x13602013702]⟩,⟨2,0xbf72e05a0922a60c0,0x110010001112,[.raw 2 0x35f7f57 11 0x136021937012b012a1907]⟩,⟨2,0x21d3daccd98855cc9f8,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x24dc936acb925c7968,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0x1b3b59a395e14486f10,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f020196350196340c2b132a012907260a210a1a01fa163c0d068715]⟩,⟨2,0x349d1f531f8f2e19ca0,0x1000120111100,[.raw 2 0x1fdf55f 27 0x5322d2f2d2d022b5a24021f021928180210020f120e6917013002]⟩,⟨2,0x86571b4556e03a56e0,0x111012000011,[.raw 2 0x3577ff5 6 0x13002013202]⟩,⟨2,0x3061ed906bc03d92d00,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xaeae5fe42952789048,0x1011010200111,[.raw 2 0x1d77fd5 29 0x196350196340c2b132a012907260a210a1a01fa163c0d068715012f02]⟩,⟨2,0x68b7f0396760fb5538,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x615951120b89b79348,0x110201010011,[.raw 2 0x35fddf5 27 0x1962f01962d062b012a02ac240a21781d320e0a0d02c513013102]⟩,⟨2,0x2212643d5871fa3080,0x1011011200011,[.raw 2 0x1d75ff5 15 0x19371930192d012b012a190b012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2065.length) := [(0xe1f53bff750aedc5f0,3,40),(0x2aa1e96fa1e96f3fd70,12,13),(0x24bae69f3d65d90f7f8,13,45),(0x22b08b8787515a1c4a8,13,54),(0x8bea5e4cc6c9dc5bde0,13,55),(0x4447e1fcc82f652400,14,14),(0xc75d38220f0d867f40,14,18),(0x32d3fa1ec715c15d670,14,54),(0x6161d324468b727e7d0,15,55),(0x402e9226d163e1f6e8,16,43),(0x79a2c77d729d6f4cb40,16,45),(0x49176a6c12a92234a70,16,52),(0xb7a3edf0c58b67d27d8,16,54),(0x8b76dc3dd12cf828ec0,18,46),(0x39949cb59538a00a30,19,47),(0x4568f9a65beafc8aa2,20,43),(0x819bed757ff3e4c88d8,20,45),(0x7dbdcc9291832342e50,20,53),(0x480728137321e90100,21,29),(0x2566fccd7b9859911e0,21,48),(0x17c6f978426420c898,22,43),(0x1ef34d25c523acde0e8,22,54),(0x9fd90cd5d43b041030,23,47),(0xe1a5cbd422d083a3db0,24,36),(0xaa55692342522cc1be0,24,45),(0x4450e70330d9844e440,24,47),(0x281b49abd3194ce69d0,24,49),(0x62f310b562f68a18a38,24,55),(0x250cabd4c0d2695e2a,25,43),(0xabcf620521ddeac298,25,48),(0x7f0212d56b5269826a0,25,49),(0x2f897128243c866aa2,26,43),(0x6d540587b47f8bf40c0,27,36),(0x15977555e6fed237778,27,48),(0x10729d0ed30d2e02ca0,29,31),(0x3ee0aec5b7a45a5c770,29,35),(0x1350f3d8e7df05a5f8,29,42),(0x54450004eb2740bacc,29,43),(0x8c08f932019d5e31750,29,45),(0x49c9ab030fcd83dd050,29,47),(0x1d36101ba0b394e990,29,48),(0x1b7537b8d9f62970a38,29,52),(0x1c6da1a669e05e1f0c0,30,52),(0x1e7513a8d336a047b68,31,47),(0x35e8d6454e95c3434e0,31,48),(0x7a33d98c6fe5f20828,31,51),(0x3f3fc0e15e551124a0,31,53),(0x524b586efb2e8c114c0,32,36),(0x53cd298b1e460010498,32,47),(0x2311f606e092f224670,32,52),(0xe4feafa1b06c5bba830,33,36),(0x450aff0624e955de0b8,33,47),(0x12666cdd5b8719fd6d58,36,46),(0x5223341b80318e24338,36,53),(0x839a593cb696c54364,38,49),(0x50f60a1182d01ae1a8,38,55),(0x4e230556aa710bcda,40,43),(0xd7a6d4edee786f38,40,47),(0x632782819979c1204,40,54),(0xb8f1f9f206372c3d1,41,43),(0x643dba9e77fb520184,41,47),(0x3e623c6217c44ddf44,42,47),(0x62ec06cb356a7a7d7,43,43),(0xe915067bfa135ffae9,43,45),(0x3ce2da96b91a0f99ed,43,47),(0x56eac70051aa9d382f,43,53),(0x1054208ed1e81ee4971,43,54),(0x3caac7b379ba5cfb638,45,45),(0x2ae1c93882c2a626fd0,48,55),(0x1f9fd89d75af460332c,49,51),(0x500f91d800542c75e8c,51,51),(0xb9dbcde6b144ae4364,51,52),(0x35513d3a8a8eb54d4c8,51,53),(0x25a4fff94c114deb258,51,55),(0x133b12179c2f7bc94f0,52,52),(0x495fb3a577bc5ba7c24,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2065 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2065

namespace W113Vega13.C08.N2066
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2066
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2066.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xac0d7313601a81b0b3a,0x210010000111,[.raw 2 0x3df7fd5 8 0x13702012c020c04]⟩,⟨2,0x37146126309d355070a,0x110010000211,[.raw 2 0x35f7ff5 8 0x137020132020904]⟩,⟨2,0x215a355cf4c71dede86,0x1210010000111,[.raw 2 0x1df7fd5 8 0x137020c04012c02]⟩,⟨2,0x88ee4148bad208a5226,0x1001210101100,[.raw 2 0x1f7775f 27 0x1310201962f01962d062b012a02ac240a21781d320e0a0d02c513]⟩,⟨2,0x82b20cf265b0b8c5500,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x7422768263eb7fa0722,0x1000120111100,[.raw 2 0x1fdf55f 27 0x5322d2f2d2d022b5a24021f021928180210020f120e6917013002]⟩,⟨2,0x62569d600a29d1763b6,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f020196350196340c2b132a012907260a210a1a01fa163c0d068715]⟩,⟨2,0xb2241615a6c65e730fa,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3d530b60b0a36fad2a4,0x110201010011,[.raw 2 0x35fddf5 27 0x1962f01962d062b012a02ac240a21781d320e0a0d02c513013102]⟩,⟨2,0x19ad286632064b0f28e,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x18b282e633636a023ac,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2066.length) := [(0x65f73903c30e346f5a0,3,13),(0x1660df19ae8936459efc,3,15),(0x8b716e987348f6c9b9c,3,16),(0x7c9ab4082ff1d7ef0ac,3,18),(0x98b51a20c36e23177b8,3,19),(0x22024a0b1da756f7bcc,3,40),(0x135fca29526f1408872,3,42),(0x24ae8f6276f4eadf80c,3,43),(0x730f6b6acde09c1b30c,12,17),(0xf2105e7715a1453de30,12,26),(0x36c42f08ebb3658d98c,13,31),(0x2e4c62f7bd1835f3e64,13,45),(0xb4a51e3e5d59d400810,13,50),(0x362d71f5e9ed5ae27c8,14,14),(0x20db258bc8d1a0c9b0c,14,31),(0x2a5a0528f483435d8c8,14,48),(0x13666034f6394bbdab8,16,43),(0x3317d8c2d69d86384b0,17,18),(0x108d6a285ea93fd731c,18,43),(0x1035e8f3dc54bb3b3206,18,47),(0xdc52f88afe37b21a4a,18,52),(0x10107a9d723e5fde056,20,43),(0x37eb2098341bce156752,20,45),(0x252e4566552673e0090,21,29),(0xa80369b43b18a8f0b0c,22,29),(0x76f75a390e22f153ba0,23,53),(0x3a1159d14ba3c17dc04,24,25),(0x1be65a4694d035e5242c,24,36),(0x10a206e277d122a5329e,24,45),(0x2b15b19c806aa5b4a54,24,49),(0xa2af082c2427c7acb18,24,50),(0x836631028d35e898bc0,24,51),(0xae03b09cf5cc7114b8,25,43),(0x58ac405c6b866e05634,25,48),(0xb8e0323f0a8adc016e0,25,49),(0xeea969b496ae089106,25,51),(0x2ec32d6a05cc0223b6a,25,53),(0x794e74a88b077361cfc,26,45),(0xbad338e0e5ec62fb694,28,47),(0x53039dc67ef5dd833bc,29,29),(0x299863084041d800744,29,32),(0x94604d9373f59873140,29,35),(0x6859accab1600bb31c2,29,45),(0x7c6107b7a3d9db26368,29,50),(0x9ed5e0ea17e296ed118,29,52),(0x1dc062b92f6cd5c6017c,31,36),(0xff95acbbaf7f20b77bc,31,48),(0x534b62479b25bed2326,31,50),(0x10cb8205fa7ba3c1eb84,32,36),(0xa0a9119882298da7cec,32,47),(0x296a9b3abab63710c0e,32,52),(0x18f140947f5acaf168e0,33,36),(0x3e99d5c57342ef815ba,33,45),(0x2ab87133ad2eb17a1268,33,47),(0xfce04c7ae21d3b6074,36,43),(0xce1611e1f17d4a47928,36,52),(0x629b56683d2750cf7cec,36,55),(0x2768a65991d33eb31d6,38,49),(0x63ad3a737274ef9485,38,50),(0x12a9f299e6b64d3703,40,43),(0x7b86d28cea5c047a47,40,52),(0x85456a0c2b6f97b6b7,41,50),(0x26321d64f6f064efea4,42,47),(0x32709576bd4e5d67e3,43,43),(0x315c185ee95a1e7dea4,43,45),(0xe067978f8f60b11f3e,43,47),(0x55ae4daff818ba7c5b6,43,48),(0x43e8b60c97c7b0ef48,43,49),(0x25e49d6657de08a511c,45,45),(0xc6680ad7de8bc0fa4d8,45,52),(0x1c39ccb9be9609201428,45,54),(0x315f88dbc615dd6a6d6,47,47),(0x2a69192e1d5d9901b8a7,47,52),(0x1271d354353d10b9117,48,48),(0xc10923d89a61e7aeb8c,50,52),(0x74e071e0aaa1649000d,51,51),(0x63309a71de57037f11a,51,52),(0x2a5067fb2ffe068263c6,51,53),(0x13c27ce246c3820eeaae,52,52)]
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
theorem conclusion : AffineWireTree.Solves t2066 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2066

namespace W113Vega13.C08.N2069
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2069
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2069.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1ec43,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,2744,0x1001210101100,[.raw 2 0x1f7775f 27 0x1310201962f01962d062b012a02ac240a21781d320e0a0d02c513]⟩,⟨2,0x34bdc,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f02192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,0x32300,0x110201010011,[.raw 2 0x35fddf5 27 0x1962f01962d062b012a02ac240a21781d320e0a0d02c513013102]⟩,⟨2,0x328ab,0x1000120111100,[.raw 2 0x1fdf55f 27 0x5322d2f2d2d022b5a24021f021928180210020f120e6917013002]⟩,⟨2,21959,0x1011010020111,[.raw 2 0x1d77fd5 27 0x5f2d042b0221281d021a281802150214020f280e020d6917012f02]⟩,⟨2,0x1e11c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,97500,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2069.length) := [(3009,0,0),(3558,0,1),(3529,0,2),(4001,0,3),(6080,0,4),(4053,0,5),(4088,0,6),(4226,0,7),(4060,0,8),(3936,0,9),(4011,0,10),(4129,0,11),(4049,0,12),(2327,1,1),(4750,1,2),(4522,1,3),(3548,1,4),(4646,1,5),(4684,1,6),(4653,1,7),(4552,1,8),(4600,1,9),(4541,1,10),(4431,1,11),(0x5c7a8a,1,12),(0x90245,1,29),(0x3fe2e,1,34),(0x96aa0,1,35),(10324,1,43),(0x438af,1,45),(0x183e98,1,48),(0x18856,1,52),(0x18c24a,1,54),(2404,2,2),(4616,2,3),(3564,2,4),(4596,2,5),(4645,2,6),(4418,2,7),(4544,2,8),(4660,2,9),(4579,2,10),(4563,2,11),(4829,2,12),(2063,3,3),(3894,3,4),(4562,3,5),(4437,3,6),(4798,3,7),(4708,3,8),(4312,3,9),(4501,3,10),(4237,3,11),(3931,3,12),(3136,4,4),(4028,4,5),(4140,4,6),(3976,4,7),(4081,4,8),(3897,4,9),(3946,4,10),(4066,4,11),(4165,4,12),(2210,5,5),(4417,5,6),(4302,5,7),(4408,5,8),(4560,5,9),(4485,5,10),(4525,5,11),(4543,5,12),(2278,6,6),(4162,6,7),(4418,6,8),(4422,6,9),(4471,6,10),(4441,6,11),(4665,6,12),(2290,7,7),(4288,7,8),(4560,7,9),(4570,7,10),(4684,7,11),(4207,7,12),(2151,8,8),(4584,8,9),(4408,8,10),(4528,8,11),(4685,8,12),(2227,9,9),(4498,9,10),(4338,9,11),(4241,9,12),(2233,10,10),(4408,10,11),(4461,10,12),(2118,11,11),(4149,11,12),(2223,12,12),(48577,12,43),(0xcd9aa,12,47),(0x6cf02,12,50),(9780,13,43),(0x3b1fa,13,47),(0x9a503,14,47),(0xfd1cc,14,54),(4790,16,43),(0x33580,16,45),(51994,17,47),(265,19,47),(25156,20,43),(0x8693a,20,45),(0x369f0,22,29),(14810,22,43),(55187,24,25),(0x2b9f4,24,34),(14443,24,35),(0x28cb9,24,36),(15231,24,45),(0xbbd6d,24,47),(0x75eee,24,49),(0xa96da,24,54),(30758,25,29),(12796,25,43),(31548,25,45),(0x2befe,25,46),(0x1fd7d,25,50),(83978,29,31),(0x7232d,29,36),(1661,29,42),(23823,29,43),(0xe5183,29,47),(28542,29,48),(0xc308d,29,49),(80566,29,54),(0x458e3,31,48),(0x6b302,32,36),(23031,32,49),(0x1c5d0,32,54),(0x60c9a,33,36),(0x19b45,34,43),(0x2b7d44,34,45),(0xfe265,34,50),(0x12d7cf,34,53),(0x43af3,35,53),(0x31821,36,45),(0x156faf,36,46),(0x147144,36,50),(0x217cd,37,47),(64546,38,49),(1230,40,43),(8190,42,53),(343,43,43),(29157,43,45),(96379,43,54),(60163,44,54),(76514,45,45),(0x1c4e6b,45,49),(0xee81e,45,54),(0xe2f43,46,47),(0x81fd9,46,49),(0x347f9,46,51),(0xa30cb,46,54),(0x15d116,47,47),(0x2080e1,47,54),(58634,48,48),(0x37265,48,54),(0x5de26,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(656,![14,6,21,6,-17,-9,-12,1,3,-16,12,19,-40]),(11,![12,40,-23,1,-1,-28,40,-2,-10,-34,15,21,19]),(602,![7,5,-12,40,5,-14,-7,-19,-24,18,0,26,30]),(345,![7,-9,-21,23,-13,-6,-24,40,-6,5,5,14,-40]),(609,![6,40,14,-1,-2,-14,-14,-32,16,-15,28,22,-29])]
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
theorem conclusion : AffineWireTree.Solves t2069 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2069

namespace W113Vega13.C08.N2072
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2072.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x793ec0c6827a570d1af4,0x121101010001,[.raw 2 0x375ddfd 21 0x32373234012b012832240a201e1d0a0e6411012d02]⟩,⟨2,0x3c5076b8c6552f7c76ba,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x2787ca20c4eb8b3cffca,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x567632a5e9ce4c29e344,0x1001210101100,[.raw 2 0x1f7775f 27 0x1310201962f01962d062b012a02ac240a21781d320e0a0d02c513]⟩,⟨2,0xbf23903971eec590d6c,0x1000120111100,[.raw 2 0x1fdf55f 27 0x5322d2f2d2d022b5a24021f021928180210020f120e6917013002]⟩,⟨2,0x1dee140502d3a7fa687c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1370135012d06013002]⟩,⟨2,0x1c6de10361a1bf479a74,0x1120111000,[.raw 2 0x3f5f57f 34 0x13801360135022408193201fa2f01fa2d0b2b012903c2240a1f0a1002b60e048d13]⟩,⟨2,0x144ea253bcbcb105059a,0x1001010121100,[.raw 2 0x1f7775f 52 0x46381936053419320f31192e052d012b0821021a06180211140e551b01962f01962d062b012a02ac240a21781d320e0a0d02c513]⟩,⟨2,0x61ad8129c410cefc008c,0x100101211000,[.raw 2 0x37ddd7f 32 0x12f02029337029336162b1b2a321d321a02fc1601a0156e10320f6e0d0cd917]⟩,⟨2,0x1cb8b4d5b6923f651606,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xbbfd6ba853238da00c4,0x112011000011,[.raw 2 0x35f5ff5 10 0x1300201370135012d06]⟩,⟨2,0xb07f801a3b180c057c4,0x1011010200111,[.raw 2 0x1d77fd5 32 0x29337029336162b1b2a321d321a02fc1601a0156e10320f6e0d0cd917012f02]⟩,⟨2,0x95ed5a447bb24cc4f76,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1b061a06b858339545f4,0x1011010020111,[.raw 2 0x1d77fd5 25 0x53705361e2d022b04210a1d0e180614100e060d3215012f02]⟩,⟨2,0xf525c08ee4394b0c12e,0x10210100110,[.raw 2 0x3df77d7 10 0x1360224040135020c04]⟩,⟨2,0x42f4ad8852f91af13104,0x110121000111,[.raw 2 0x35ddfd5 25 0x19320b2b012903c2240a1f641e6e1b0a10640e048d13013802]⟩,⟨2,0x390815918032807aca4,0x110101020111,[.raw 2 0x35ddfd5 30 0x32370a360a2e032b5a2426210e20101e181d0e190a10260e019b19013802]⟩,⟨2,0x1f27bb4a3229920ed898,0x1001010121000,[.raw 2 0x1f7777f 30 0x1380232370a360a2e032b5a2426210e20101e181d0e190a10260e019b19]⟩,⟨2,0x2a2c5ddddf54266dfe3e,0x100101121000,[.raw 2 0x37dd77f 25 0x12f02053705361e2d022b04210a1d0e180614100e060d3215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2072.length) := [(0x6df90a981f70bfe854,1,42),(0x1c627d7244be053e4e48,12,26),(0x2880e56cd212a3f121064,12,33),(0x7245b6f318768d2e74,13,43),(0xd25ef92aa4e76e74807e,13,53),(0x3873afd7996f158fb9ec,14,14),(0xe0ae2a42bf09804002a,14,52),(0x6d61f5562a841cb9da76,14,53),(0x32ed967ea7b295f1566,15,47),(0x3a0b2af89225b3c9f2b0,16,31),(0x4b364d60d09bc8aff90,16,43),(0x1061d1e48d9597f53c2ca,16,45),(0x66aa07c798e03e977e66,16,46),(0x1c0f2874fc3ee81ee2b8,16,50),(0xc228365c481482cf6d0c,17,36),(0x8bc30a40bf41a3b9dc62,17,47),(0x37ed6b8a97100c010e4a,17,56),(0x106fe8dfcaf7a76dcae,18,43),(0x767526464ba7c7ee7614,18,46),(0xcf3fc1181654f0a7604,18,50),(0x45268d5db00b15022ac,18,56),(0xd01e6713a12a2647468,19,50),(0x208630e2923e6ba6ce1c,20,45),(0x473f5a82e194526a78c8,20,55),(0xc13da61831a90c8d8e8,21,29),(0x2f817d995644292dcdba,21,54),(0x29316c570e47303f1ee0,21,55),(0x1d78c2bb92bb83a53a3c,22,43),(0x1726e9b58c4874d8b23a0,22,45),(0x1dfce8e26266b46e740,23,55),(0xf4d4b88ef722ce79508c,23,56),(0x40d9b015c2a381e98104,24,49),(0xcad1cfe613e2eb62410e,24,56),(0x24c4e8cdc14d70294860,25,29),(0x51b2a1086ea41cb8556,25,49),(0xd01e6713a12a2647468,25,52),(0x2fe328685885ad9d1910,25,55),(0x26544359241b3c6ae040,26,36),(0x2f6b0755d4408e5a380,26,43),(0x2949853010314f2ea26c,26,56),(0x5250ac9a6e8316b9cd7c,29,29),(0xddf9c4f0beb0fadd958,29,32),(0x12dba402636aad14191e,29,43),(0x916e6841d561ade70930,29,47),(0x7fd1faa953090de782ae,29,50),(0x3efe1e6880011e0dfb02,29,52),(0x174be9c854e253b08e62a,29,54),(0xcdd38801c380d0fb62e8,30,36),(0x326f380dcc28771cba08,31,36),(0x349b193ffdb5acf6034,31,42),(0x252f5ca64c448878cb334,32,36),(0xe69c777a677380505020,32,53),(0x13d26404d097750165824,33,36),(0x1adc4fca723d5a24b52,33,43),(0x1305168e1d18f7b9d4618,33,47),(0x175065c9d0f26b05b0a66,34,50),(0xb4fdf7e40d15cbc38f2,36,38),(0x3e9f732b58ecf8b1c14,40,56),(0x2c8a4e0990118749d6d,41,56),(0x1a45b6199778217339a7,42,50),(0x6b6f332f357903eda87,42,53),(0x13d98a4e6c169f68363d,42,56),(0x158d313bee5d8a7306a,43,44),(0x7eb7055875b8adace67,43,46),(0x1fe7149be8ae4cf5edd6,43,47),(0x66d37d7ae0156f0c273,43,52),(0x12022f0cc9c6637ae868,43,56),(0x28a8b55716d93b379606,46,47),(0x14cd411d435661d843ba2,49,54),(0xc3e4ee3e5ea91dc64d46,50,55),(0x2084c01b112e95fb2304,51,51),(0x147ed4b90082ab99ec908,51,54),(0x40692cd8f31ec62668bc,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2072 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2072

namespace W113Vega13.C08.N2074
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2074
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2074.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xaaf79c8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0xf47042b,0x1001210101100,[.raw 2 0x1f7775f 28 0x1310201963801962f01962d062b012902ac240a21781d3c0d03db13]⟩,⟨2,0x5861aa1,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390137013406013002]⟩,⟨2,0x9c07d29,0x100101211000,[.raw 2 0x37ddd7f 32 0x12f02029337029336162b1b2a321d321a02fc1601a0156e10320f6e0d0cd917]⟩,⟨2,0x3662c44,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x8773af1,0x121101010001,[.raw 2 0x375ddfd 29 0x4b387d37019634052b02280326192532240a205a1d320c02c517012d02]⟩,⟨2,0x2668c25,0x110201010011,[.raw 2 0x35fddf5 28 0x1963801962f01962d062b012902ac240a21781d3c0d03db13013102]⟩,⟨2,0xe91158,0x1011010020111,[.raw 2 0x1d77fd5 25 0x53705361e2d022b04210a1d0e180614100e060d3215012f02]⟩,⟨2,0x330af91,0x100101121000,[.raw 2 0x37dd77f 25 0x12f02053705361e2d022b04210a1d0e180614100e060d3215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2074.length) := [(59447,0,0),(0x1ce8d,0,1),(0x1cc7d,0,2),(0x1ce16,0,3),(0x1d0c9,0,4),(0x1cf50,0,5),(0x1d09c,0,6),(0x1ced9,0,7),(0x1cf86,0,8),(0x1d00a,0,9),(0x1d066,0,10),(0x1cef1,0,11),(0x1ce0c,0,12),(59857,1,1),(0x1d193,1,2),(0x1cdb6,1,3),(0x1cc45,1,4),(0x1ccbc,1,5),(0x1d0c3,1,6),(0x1cf43,1,7),(0x1d18c,1,8),(0x1c9d6,1,9),(0x1d259,1,10),(0x1d1aa,1,11),(0x1ccaa,1,12),(59359,2,2),(0x1cf2e,2,3),(0x1cd42,2,4),(0x1d01b,2,5),(0x1d03f,2,6),(0x1cf09,2,7),(0x1d0c6,2,8),(0x1cf75,2,9),(0x1d141,2,10),(0x1cdbb,2,11),(0x1ce3d,2,12),(59455,3,3),(0x1cffe,3,4),(0x1d193,3,5),(0x1cde0,3,6),(0x1cf13,3,7),(0x1ce0e,3,8),(0x1d27f,3,9),(0x1cd9e,3,10),(0x1cd7a,3,11),(0x1d03e,3,12),(0x19089ffea,3,36),(0x3d57e688,3,45),(0x2dcf18d5,3,49),(59557,4,4),(0x1cf59,4,5),(0x1cf83,4,6),(0x1cf4d,4,7),(0x1ceaa,4,8),(0x1d09d,4,9),(0x1ce2d,4,10),(0x1cff1,4,11),(0x1d0da,4,12),(59294,5,5),(0x1ce1e,5,6),(0x1d076,5,7),(0x1ce11,5,8),(0x1d0a8,5,9),(0x1cc5c,5,10),(0x1d074,5,11),(0x1d331,5,12),(59237,6,6),(0x1ce61,6,7),(0x1cfb4,6,8),(0x1ccbe,6,9),(0x1d036,6,10),(0x1cf17,6,11),(0x1ccf0,6,12),(59330,7,7),(0x1ce25,7,8),(0x1d0d4,7,9),(0x1cec1,7,10),(0x1ceb1,7,11),(0x1ce96,7,12),(59459,8,8),(0x1cc1b,8,9),(0x1d11a,8,10),(0x1cf52,8,11),(0x1cd18,8,12),(59879,9,9),(0x1c9e4,9,10),(0x1d014,9,11),(0x1d550,9,12),(59559,10,10),(0x1d0d5,10,11),(0x1cd70,10,12),(58863,11,11),(0x1cb9a,11,12),(0x183051e6,11,47),(59307,12,12),(0x206af685,12,14),(0x1df5ca46,12,24),(0x1406c3715,12,45),(0x7269bb0a,12,46),(0x54023110,12,47),(0x9965d9fb,12,50),(0x1fc7ea06,12,54),(0x6bf6bd5,12,57),(0xa490e3,13,43),(0x15861ca5,13,47),(0x229df53,13,49),(0x12dc270,13,52),(0x15b441,14,43),(0xc531c42,14,47),(0xa7cda7d,14,52),(0xef5172d,14,53),(0x394c2,15,43),(0xbb6dcf7,15,47),(0xe62f5d,16,43),(0x5c3df3c,16,45),(0x1f32be0f,16,52),(0x46037d4,16,57),(0x44b076,17,43),(0x3ff9c4d,17,47),(0x37e4e83,18,24),(0xcd291d,18,43),(0x33aefab,18,50),(0x61e8269,19,50),(0x12c93f9,22,43),(0x16cf71b0,22,45),(0xe94f14d,24,25),(0x7ce065d,24,49),(0x12f68d84,24,52),(0x4e636c5,25,52),(0x2ebc36d,25,55),(0x10d96d4,28,43),(0xe7b0f95,29,47),(0x4e5e92,31,43),(0x94a3259,31,47),(0xa7dbaf5,32,47),(0x943908,33,43),(0x1d3e13b8,33,47),(0x26c38fcb,34,50),(0x6e7c655c,34,57),(0xc7738cf4,36,46),(0x65e7b9cc,36,50),(0xdb5abc59,36,54),(0x125e4387,36,57),(0x3e0b635,38,49),(0x1ff85,40,43),(0xd313cd,42,50),(0x7478ab,42,57),(0xebcdd3,43,52),(0x32360fbf,45,46),(0x349f280c,45,49),(0xb782334,45,53),(0x1fb0a7be,45,56),(0x3300975,45,57),(0x2c6fbc15,46,49),(0x7fb90c8,46,57),(0x284455b6,47,47),(0x36fcd105,47,53),(0x129dc31,49,52),(0x2263241c,49,54),(0x78d60f0,49,55),(0xef6bde0,50,56),(0x12c3eeb5,52,54),(0xabb0ffb,52,55),(0x8ebe8ba,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x35ef6c8,![2,-1,3,1,-1,-3,2,2,1,-4,-3,2,3]),(0x30f7e,![5,16,13,-8,-11,-17,-7,-4,28,-29,25,0,-40]),(0x103d6ba,![1,1,-1,2,0,-2,-2,2,1,-1,-3,4,2]),(0xf18cc,![9,8,30,-8,-9,-22,6,-21,26,-40,20,8,-5]),(0x84b2a,![13,-4,2,16,0,-32,11,18,10,-28,-13,22,40]),(0x14d994e,![0,3,1,-3,-1,-1,2,0,1,-4,2,0,-3]),(0x6734d,![3,30,7,-26,-7,-12,22,-5,13,-40,22,0,-25]),(0x2122d,![15,-18,35,7,-10,-20,-7,-5,1,-28,-11,40,23]),(0xf7d4f,![4,35,1,-18,-8,-19,11,-1,17,-40,27,7,-36])]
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
theorem conclusion : AffineWireTree.Solves t2074 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2074

namespace W113Vega13.C08.N2075
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2075
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2075.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x99300ef,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0xfd6909c,0x1001210101100,[.raw 2 0x1f7775f 28 0x1310201963801962f01962d062b012902ac240a21781d3c0d03db13]⟩,⟨2,0xb4e2611,0x100101211000,[.raw 2 0x37ddd7f 32 0x12f02029337029336162b1b2a321d321a02fc1601a0156e10320f6e0d0cd917]⟩,⟨2,0x5b1af0e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x137020304013002]⟩,⟨2,0x1aa67eb,0x120101010011,[.raw 2 0x37dddf5 32 0x1963801962f01962d062b012902ac240a21781d3c0d03db1301370134012d06]⟩,⟨2,0x27f4023,0x110201010011,[.raw 2 0x35fddf5 28 0x1963801962f01962d062b012902ac240a21781d3c0d03db13013102]⟩,⟨2,0x66dbf75,0x121101010001,[.raw 2 0x375ddfd 32 0x193901963801c83701c834072b0628062632240a2001961d320c04a617012d02]⟩,⟨2,0x3a145a9,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xcebc63,0x1011010020111,[.raw 2 0x1d77fd5 25 0x53705361e2d022b04210a1d0e180614100e060d3215012f02]⟩,⟨2,0x229f9c5,0x100101121000,[.raw 2 0x37dd77f 25 0x12f02053705361e2d022b04210a1d0e180614100e060d3215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2075.length) := [(44352,0,0),(89544,0,1),(88247,0,2),(88612,0,3),(89142,0,4),(89357,0,5),(88682,0,6),(88642,0,7),(88979,0,8),(89703,0,9),(89383,0,10),(88091,0,11),(88384,0,12),(43989,1,1),(89086,1,2),(89505,1,3),(89025,1,4),(88460,1,5),(89484,1,6),(89673,1,7),(88276,1,8),(88562,1,9),(88043,1,10),(89737,1,11),(90135,1,12),(0x1a72aaef,1,57),(43030,2,2),(89632,2,3),(89836,2,4),(90101,2,5),(89177,2,6),(89495,2,7),(88003,2,8),(91345,2,9),(88957,2,10),(87612,2,11),(89625,2,12),(0x10515dff,2,45),(44105,3,3),(88760,3,4),(89043,3,5),(88646,3,6),(88133,3,7),(89861,3,8),(88429,3,9),(89712,3,10),(88527,3,11),(0xf831a9cf,3,12),(0x124f9acc,3,16),(0x1e187a460,3,36),(0x72d41882,3,49),(44241,4,4),(88515,4,5),(88862,4,6),(88949,4,7),(89155,4,8),(88323,4,9),(88966,4,10),(89267,4,11),(88797,4,12),(44119,5,5),(89065,5,6),(89074,5,7),(89124,5,8),(87826,5,9),(88687,5,10),(89982,5,11),(89166,5,12),(44010,6,6),(88196,6,7),(89673,6,8),(88901,6,9),(89591,6,10),(88895,6,11),(88116,6,12),(43902,7,7),(90026,7,8),(88496,7,9),(89788,7,10),(88593,7,11),(87460,7,12),(43896,8,8),(89794,8,9),(87951,8,10),(89158,8,11),(90586,8,12),(0x150b6b38,8,45),(43295,9,9),(88959,9,10),(90176,9,11),(88322,9,12),(43899,10,10),(89808,10,11),(90446,10,12),(0x15b0097,10,43),(43673,11,11),(88123,11,12),(43301,12,12),(0x37a884,12,14),(0x7725823,12,24),(0xc9853598,12,46),(0xe17e9f55,12,50),(0x358ed4fb,12,54),(0x20cacd02,13,47),(0xe5b856a,13,49),(0x31e9216,14,36),(0x624b2e,15,43),(0x1b858a,16,43),(0x12d47169,16,45),(0x3f6ecce,17,49),(0x40cb5f3,18,24),(0x7450e3,18,43),(0x11e9c04d,18,45),(0xa3cde2,19,43),(0x845f2c0,19,50),(0xea0063,20,43),(0x9e4ee6,22,24),(0x63f4fa,22,43),(0x17a6740a,22,45),(0xba8a214,24,25),(0xb0d72cf,24,45),(0x1120b917,24,49),(0x84dbeda,24,52),(0x19882c2d,24,57),(0x10deee7,25,46),(0x14632a30,25,53),(0x80bd95f,25,55),(0x192eb9f,25,57),(0x437b67,26,43),(0x9066fc9,26,45),(0xcd59d0f,27,47),(0x47c16d,28,43),(0x34bcb6,29,43),(0x7e62a62,29,47),(0x4f350c0,29,57),(0x10dcbccb,30,47),(0x4e05718,32,47),(0x1133d10,33,43),(0x2097cb3f,33,47),(0x1897e07,34,43),(0x2c329e50,34,50),(0x2fde9f9,35,43),(0xc02150dc,36,46),(0x6eb92c83,36,50),(0xa4a866d,36,52),(0xae01c8c3,36,54),(0x1e1d3c5,38,49),(0x3c3410c3,45,46),(0x23e3825b,45,49),(0x11bd2b12,45,55),(0x21c4e136,46,47),(0x29cb3e0d,46,49),(0x733a509a,46,53),(0x2784da8e,47,47),(0x5582fe3,47,54),(0x3cab0ad8,47,55),(0x43b457b,49,50),(0x3415c28f,49,54),(0x409b5fe2,49,55),(0x208b71a1,50,56),(0xb9b9c24,50,57),(0x238b542,53,55),(0x211b0436,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1fea7,![16,-17,40,4,-11,-18,13,9,-8,-30,-25,31,19]),(0x35c04b2,![0,1,4,-2,-1,-1,-2,-3,3,-3,3,0,-4]),(63622,![2,-11,-38,23,10,6,23,32,-33,27,-25,-2,40]),(0x3c255,![15,6,5,11,-4,-36,15,40,10,-40,-32,28,31]),(0xd0b29,![3,24,11,-15,-10,-14,3,-3,26,-32,22,-5,-40]),(0xbc4db,![17,-27,20,4,-13,-27,27,26,2,-40,-5,16,17]),(0x7b6f8,![1,-31,-27,28,7,7,-1,16,-30,34,-13,8,40]),(0x57543,![13,-7,12,17,-7,-23,-16,9,3,-18,-12,40,19])]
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
theorem conclusion : AffineWireTree.Solves t2075 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2075

namespace W113Vega13.C08.N2076
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2076
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2076.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1ed00,0x1001210101100,[.raw 2 0x1f7775f 27 0x1310201962f01962d062b012a02ac240a21781d320e0a0d02c513]⟩,⟨2,0x3ed85,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x1cba7,0x100101211000,[.raw 2 0x37ddd7f 23 0x12f021936192d032b022a012614160a140a130a0e6413]⟩,⟨2,3461,0x211011000011,[.raw 2 0x3d75ff5 8 0x13002012e020c04]⟩,⟨2,0x18ab5,0x101101012001,[.raw 2 0x375ddfd 6 0x13502012d02]⟩,⟨2,17792,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,64154,0x1000120111100,[.raw 2 0x1fdf55f 27 0x5322d2f2d2d022b5a24021f021928180210020f120e6917013002]⟩,⟨2,46010,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x215b4,0x110201010011,[.raw 2 0x35fddf5 27 0x1962f01962d062b012a02ac240a21781d320e0a0d02c513013102]⟩,⟨2,29161,0x1011010200111,[.raw 2 0x1d77fd5 23 0x1936192d032b022a012614160a140a130a0e6413012f02]⟩,⟨2,54617,0x102101011001,[.raw 2 0x37ddd7d 8 0x135020136020c04]⟩,⟨2,45840,0x1011010020111,[.raw 2 0x1d77fd5 29 0xa360532552d052b0421221d26180a14021102102a0e080d7319012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2076.length) := [(2911,0,0),(6411,0,1),(5333,0,2),(4977,0,3),(5871,0,4),(5895,0,5),(5685,0,6),(5840,0,7),(5909,0,8),(6053,0,9),(5935,0,10),(5628,0,11),(5424,0,12),(2576,1,1),(6060,1,2),(6674,1,3),(5936,1,4),(5324,1,5),(5684,1,6),(5785,1,7),(5274,1,8),(4564,1,9),(5756,1,10),(6225,1,11),(0x28e5e9,1,12),(0x235a6,1,35),(5834,1,42),(0xeba3d,1,52),(2932,2,2),(5530,2,3),(5668,2,4),(5974,2,5),(5880,2,6),(5559,2,7),(5860,2,8),(5962,2,9),(5776,2,10),(5775,2,11),(5702,2,12),(2275,3,3),(5582,3,4),(6276,3,5),(6632,3,6),(5563,3,7),(5490,3,8),(6602,3,9),(5534,3,10),(6153,3,11),(5554,3,12),(87765,3,43),(0x105e98,3,47),(2822,4,4),(5732,4,5),(5552,4,6),(5917,4,7),(5904,4,8),(5618,4,9),(5968,4,10),(5753,4,11),(6092,4,12),(2794,5,5),(5766,5,6),(5745,5,7),(5704,5,8),(5462,5,9),(5670,5,10),(5889,5,11),(6138,5,12),(2418,6,6),(5845,6,7),(6390,6,8),(5498,6,9),(6330,6,10),(4987,6,11),(4835,6,12),(2896,7,7),(5689,7,8),(6121,7,9),(5635,7,10),(5620,7,11),(5239,7,12),(2652,8,8),(6112,8,9),(5118,8,10),(6125,8,11),(6514,8,12),(3081,9,9),(5474,9,10),(5283,9,11),(5720,9,12),(2737,10,10),(6395,10,11),(6367,10,12),(2596,11,11),(4844,11,12),(2157,12,12),(0xf6d9b,12,24),(0x23868,12,43),(0x204e7c,12,45),(0x2ff9d,12,46),(0x16fe5f,12,47),(0x394e40,12,50),(0x62b43,12,54),(8725,13,43),(0x28f0c,13,47),(0xc5c07,13,49),(0x4d8be,13,55),(0x3c444,14,36),(77966,14,53),(0x8e808,14,55),(2588,15,43),(0x75a23,18,46),(10561,19,43),(1657,20,43),(9221,22,43),(9102,22,46),(49964,24,25),(0x25d54,24,35),(0x7cf4c,24,47),(0x46d92,24,49),(0x3fa41,24,55),(74602,25,29),(13071,25,43),(39499,25,46),(19230,25,53),(4923,28,43),(0x25454,29,47),(2703,29,49),(0x89242,29,55),(5899,32,43),(0x444c8,33,36),(3446,33,43),(68835,33,55),(0x13cd1e,34,45),(0x12863b,34,50),(0x35f814,36,46),(0x601bb,36,47),(0x186f03,36,50),(0xd63cc,36,53),(0x2bd0f9,36,54),(0x2368b3,36,55),(19865,38,47),(36794,38,49),(2741,38,55),(730,40,43),(792,41,43),(7028,42,46),(43581,42,50),(28918,42,53),(0x8e7ee,45,45),(0x12e003,45,49),(0x2ddf8,46,49),(0x8ec06,46,55),(0x35287,47,47),(0xe4af0,47,50),(0xf03db,47,53),(0x61ee0,47,55),(0x4cc89,48,50),(0x2283e,49,54),(0x42d52,50,55),(0x41f7a,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12415,![2,-2,4,-4,-3,-1,3,-1,3,-2,0,0,-3]),(1197,![8,-18,3,-6,0,-7,29,4,-23,3,-21,26,40]),(529,![9,-28,-20,12,-13,-10,12,37,-4,40,-14,-7,-33]),(616,![11,-24,11,40,-9,-12,-16,10,5,-24,8,-3,12]),(13272,![0,1,2,-3,-1,-1,1,0,3,-1,1,-2,-4]),(692,![0,5,15,-28,-9,-9,12,-4,32,-11,13,-18,-40]),(681,![6,-34,9,40,-16,-2,-33,31,-5,-1,4,-7,-38]),(3007,![4,27,-5,10,-3,-3,-4,1,-14,-40,21,16,-6])]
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
theorem conclusion : AffineWireTree.Solves t2076 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2076

namespace W113Vega13.C08.N2079
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2079
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2079.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x7511166239fb7be380,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x35f7461aa5e9c8ad80,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x63311898a7b79c0dc0,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f0202c5350d2b182a0926642301821d5a1a2818028416140e07cf15]⟩,⟨2,0x718cbcdaa2f328d800,0x1001010121100,[.raw 2 0x1f7775f 27 0x1370202041e35192f012b0a2402210a1f161d0212020d280c3c15]⟩,⟨2,0x672fa1a4aecd045d40,0x1001210101100,[.raw 2 0x1f7775f 25 0x131021e35192f012b0a2402210a1f161d0212020d280c3c15]⟩,⟨2,0x674201b09464d44a00,0x1011010200111,[.raw 2 0x1d77fd5 29 0x2c5350d2b182a0926642301821d5a1a2818028416140e07cf15012f02]⟩,⟨2,0x3decd1ab51ac07a080,0x1001120101100,[.raw 2 0x1f5f75f 27 0x131020f3719350a30192f012b0221081f061d0218060e040d1e17]⟩,⟨2,0x316826b40d343ddc80,0x121101011001,[.raw 2 0x375dd7d 28 0x293347d327d2e062b01260a216e1d3c140a1201fa0c02ac15013502]⟩,⟨2,0x279860e195696515c0,0x110101020111,[.raw 2 0x35ddfd5 23 0x19351932192e012b012a14210a1d0a1b0a0d4b13013702]⟩,⟨2,0x1c7706b6616683cd00,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x5eeafa6dd52b5adf40,0x110121000111,[.raw 2 0x35ddfd5 32 0x19361932172b032a07e8241e1f01dc1e01e61b0a0f01c80e140d08fe17013702]⟩,⟨2,0xa5d06b649d535bab80,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x4d6a31af3abaf88d00,0x100101121000,[.raw 2 0x37dd77f 28 0x12f0264377d350b2b01263221321d0a1a32183c14640e0a0d029317]⟩,⟨2,0x90cf7aaa241a035c0,0x1011010020111,[.raw 2 0x1d77fd5 28 0x64377d350b2b01263221321d0a1a32183c14640e0a0d029317012f02]⟩,⟨2,0x54f146eb4ce629f580,0x1001020111000,[.raw 2 0x1f7f57f 32 0x1370219361932172b032a07e8241e1f01dc1e01e61b0a0f01c80e140d08fe17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2079.length) := [(0x1f204170df96b0a9c00,12,14),(0x801821b2e657f7d000,12,17),(0x26311ef1f982455d380,12,26),(0x1d0cdd58ab7a30c0c00,12,33),(0x781d65a69c7f9bfde,13,43),(0x71f34946813092af80,13,52),(0xfdc96c3cfa8ac2f880,14,14),(0x4341ada7b54a5ffa80,14,16),(0x43793b9b0137ac1180,14,19),(0x742ebe59e785082000,14,36),(0x2613c093b4c8fa976,14,43),(0x26808cbe50a274cdb00,14,47),(0x6a05a48a8d7db67700,14,54),(0x1729c1f076a29ef3c0,14,55),(0x4341ada7b54a5ffa80,16,31),(0x6b9c490c5543ccc40,16,43),(0xa82432234539eff240,16,46),(0xa82432234539eff240,16,50),(0x319c8d0a523ce3c6fc0,16,52),(0x3c1ed02c869082c6200,16,54),(0x2b5a94e2eb7e3f66980,17,36),(0x2172ff377a238f22540,17,47),(0x17129979c34519de40,17,49),(0xd9439fbb27245b2e80,17,53),(0x162d19f221ce840c940,17,55),(0x129987f1e9fdbfa3a2,18,43),(0x8b96053dd73bc5c14,19,43),(0xa82432234539eff240,19,50),(0x3def8204a7d7cc9100,20,45),(0x146ddf640b6df768980,20,52),(0x51ee8cbe4003065ad00,20,53),(0xcc39069b26d1196640,21,49),(0x107b6b485310914fb80,22,29),(0xcfa9f5c9ff2cb4514,22,43),(0x1217750e07492436d00,22,53),(0x8f4b7a38bae34c1f40,22,54),(0xcc8d2232eaa9848f80,22,55),(0xa78b0013f3f7672000,23,55),(0x8c7393089290261380,24,49),(0x5aa6e8e18e47948080,24,52),(0xd87735e330778780,24,55),(0x7c0309ce3b66195700,25,29),(0xa5b0347f3e47f67b80,25,49),(0x263904ad8a7cb8340,26,52),(0x15be5ac60ca5b734f40,26,55),(0x58801b4142daac7b80,27,52),(0x323d1ce57ecfc09e,28,43),(0xd708a6a55486b03180,29,29),(0xa0da6e2dfdbb2d48e,29,43),(0x1d0e32fd1ae65f30780,29,47),(0xe405d4ba15d3c07a80,29,50),(0x49c0e7c5812c619940,29,52),(0x16b23b209450198300,31,31),(0xb586fe4c66766e8c0,31,47),(0x4236c2780fc6812c00,31,48),(0x8b4d2b18cb7246a500,31,52),(0x261c272631054edb380,32,36),(0x1671c8123510e6f800,32,53),(0xc596741e6dcb15d4,33,43),(0xc40abeea3e3a866c80,33,53),(0x4431c141dc98bc30c0,33,54),(0x48d56e812ef592bcce,35,43),(0x3f0d92cd39f5b9fad80,36,46),(0x3af744268a0aef43dc0,36,47),(0x1747a5977df3e08fa0,38,47),(0xb9b7ef85e940b2f00,38,49),(0x37a9562286190e1c0,42,47),(0x11ca0bc7a73edc53e0,42,49),(0x3f9a473b4ada511e,43,43),(0x7731e080900554f575,43,45),(0x29e043352cbebe8ba7,43,52),(0x3cac7b9d1be8d2edc0,45,54),(0x45ec4c843be8c0f180,49,55),(0x17efd264b26560da0,50,55),(0x5f8e8bb1da37cc820,51,51),(0x73af2bb0b2d21bee80,51,53),(0x1fd43ab7892aea09400,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2079 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2079

namespace W113Vega13.C08.N2083
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2083
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2083.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,64069,0x110101020011,[.raw 2 0x35ddff5 28 0x1963701962f01962d062b012902ac240a21781d3c0d03db13013a02]⟩,⟨2,0x2f9a8,0x1001210101100,[.raw 2 0x1f7775f 28 0x1310201963701962f01962d062b012902ac240a21781d3c0d03db13]⟩,⟨2,39760,0x1101201010011,[.raw 2 0x177ddf5 8 0x138020104013302]⟩,⟨2,80082,0x110101000211,[.raw 2 0x35ddff5 6 0x13702013a02]⟩,⟨2,53200,0x1001010121100,[.raw 2 0x1f7775f 28 0x13a0201963701962f01962d062b012902ac240a21781d3c0d03db13]⟩,⟨2,0x1a5d1,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201380130012d06]⟩,⟨2,69616,0x1200100111100,[.raw 2 0x1fdf55f 10 0x138012e012d06013002]⟩,⟨2,70999,0x121101010001,[.raw 2 0x375ddfd 33 0x1c83801963501af3401af33082b012a02260a2001a01d0a163c1103a917012d02]⟩,⟨2,20034,0x100101211000,[.raw 2 0x37ddd7f 22 0x12f02193a4b35032b062a02261e1d141a3c1601e111]⟩,⟨2,0x2444b,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013902]⟩,⟨2,9595,0x1000120111100,[.raw 2 0x1fdf55f 30 0x373841350a32412f372d032b1a1f381802170610020e020d019119013002]⟩,⟨2,8187,0x2011010001111,[.raw 2 0x3d77f55 10 0x1390201380135012f06]⟩,⟨2,25856,0x1011010020111,[.raw 2 0x1d77fd5 25 0x193a0a392335032b0a210e1d0e181014140e0a0d5515012f02]⟩,⟨2,59030,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,26115,0x110201010011,[.raw 2 0x35fddf5 28 0x1963701962f01962d062b012902ac240a21781d3c0d03db13013102]⟩,⟨2,21932,0x10210101100,[.raw 2 0x3df775f 8 0x133020138020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2083.length) := [(3006,0,0),(5993,0,1),(5759,0,2),(5940,0,3),(6050,0,4),(6086,0,5),(5919,0,6),(5734,0,7),(5800,0,8),(6129,0,9),(5872,0,10),(5701,0,11),(5646,0,12),(2913,1,1),(6058,1,2),(5877,1,3),(5825,1,4),(5779,1,5),(5904,1,6),(5929,1,7),(6041,1,8),(5674,1,9),(5861,1,10),(5968,1,11),(5885,1,12),(0xebecf,1,57),(2901,2,2),(5913,2,3),(6091,2,4),(5965,2,5),(5856,2,6),(6191,2,7),(5679,2,8),(6174,2,9),(5521,2,10),(5948,2,11),(5819,2,12),(2951,3,3),(5910,3,4),(5858,3,5),(5881,3,6),(5902,3,7),(5906,3,8),(5895,3,9),(5944,3,10),(5927,3,11),(5995,3,12),(2973,4,4),(5570,4,5),(5885,4,6),(5932,4,7),(6070,4,8),(5577,4,9),(5950,4,10),(6251,4,11),(5875,4,12),(3041,5,5),(6087,5,6),(5534,5,7),(6128,5,8),(5835,5,9),(6280,5,10),(5569,5,11),(5837,5,12),(2985,6,6),(5803,6,7),(5899,6,8),(6068,6,9),(5949,6,10),(5704,6,11),(5853,6,12),(3192,7,7),(5954,7,8),(5541,7,9),(5542,7,10),(6381,7,11),(5912,7,12),(0x13e75b,7,52),(2831,8,8),(6267,8,9),(5792,8,10),(5737,8,11),(5901,8,12),(2785,9,9),(6305,9,10),(5794,9,11),(5869,9,12),(3052,10,10),(5525,10,11),(6072,10,12),(45395,10,47),(3201,11,11),(6133,11,12),(0xe3479,11,54),(3150,12,12),(82607,12,14),(0x146895,12,54),(0x9e7c9,12,57),(13200,13,43),(0x1d3db,13,54),(0x36d49,14,14),(0x6dcf5,14,47),(0x2b0b3,14,54),(0x57bb9,14,57),(0x35630,15,52),(0x661de,16,57),(10580,17,43),(0x1d76f,17,47),(82122,19,50),(44412,19,52),(66596,20,29),(86592,20,47),(87855,21,47),(64190,22,50),(0x2e9db,22,53),(0x3af0c,24,52),(0xa618d,24,53),(31454,25,29),(53657,25,46),(52428,25,58),(5795,26,43),(0x74f67,26,47),(83209,26,52),(12985,27,47),(0x1e238,27,52),(0x20976,27,53),(53938,28,53),(0x1a18e,29,29),(24518,29,43),(0x237b6,29,47),(0x6360d,29,49),(0x2859d,29,50),(2548,30,43),(54541,30,52),(48946,31,46),(3566,31,55),(90407,32,53),(3662,33,43),(36722,33,45),(0x8e664,33,47),(0x189e9,33,52),(95590,33,53),(2185,33,55),(0x261be,34,50),(0x238d2,35,43),(0x1c759f,35,54),(0x312320,36,46),(0x339ed3,36,50),(55145,38,47),(0xca7c9,39,53),(3394,43,45),(35426,43,46),(1941,43,48),(10802,43,52),(92048,43,57),(0xd22d5,45,46),(0xc3a68,45,57),(15150,46,53),(0x69189,48,50),(0x3647af,49,58),(0xa26d6,53,58),(0x40f77,55,55),(0x1934eb,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(256,![13,-5,-14,-1,-16,30,14,-40,7,17,31,-40,-8]),(180,![7,9,19,-7,-13,8,9,14,4,1,-23,-14,-40]),(410,![19,-17,26,-5,-21,-21,5,-12,29,-40,20,9,0])]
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
theorem conclusion : AffineWireTree.Solves t2083 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2083

namespace W113Vega13.C08.N2084
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2084
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2084.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0xa95e4f3d5ac1cc1f4b61c6e,0x111021000011,[.raw 2 0x357dff5 30 0x13002373841350a32412f372d032b1a1f381802170610020e020d019119]⟩,⟨2,0x1ba4dc7c9570d692f72929b4,0x110201010001,[.raw 2 0x35fddfd 13 0x193a012b012619070131020104]⟩,⟨2,0x24c7580bc023e8b5df3bbb8e,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201380130012d06]⟩,⟨2,0x96d4e71b686756bf4c6da06,0x110201010011,[.raw 2 0x35fddf5 26 0x2ac3a0196360c2b012906260a213c1e3c1d3c0d03db13013102]⟩,⟨2,0xa63da6e1d0a575555d5e564,0x110201000011,[.raw 2 0x35fdff5 24 0x13a02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1e3061c3ccb5875d9289f45a,0x1000120111100,[.raw 2 0x1fdf55f 30 0x373841350a32412f372d032b1a1f381802170610020e020d019119013002]⟩,⟨2,0x1524a773cac10b18a57ece22,0x110101001012,[.raw 2 0x35ddf77 25 0x13a0139012f060d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0xd8e54bf413f0fd6fd4ffdc6,0x1200101110000,[.raw 2 0x1fdd5ff 14 0x1380135012f0601390130012e06]⟩,⟨2,0x79cc44d79a9c83e1db5d86a,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013902]⟩,⟨2,0x3797ca6425d867e0becdfca,0x2100101110000,[.raw 2 0x37dd5ff 10 0x1380135012f06013902]⟩,⟨2,0x4b438f5f90e288b828bde34,0x1001010110102,[.raw 2 0x1f775df 25 0xd2b072a012602ac230a1a78183c0e02c50f013a0139012f06]⟩,⟨2,0x55ee5db2bf73b2877d0e2ba,0x1001010111102,[.raw 2 0x1f7755f 32 0x2ac34193202933101fa2d222b0c2a0c2601fa1a0a166e110a0f078417013a02]⟩,⟨2,0x250a246b852785711b31538,0x1000210110100,[.raw 2 0x1ff75df 27 0xf3a0a382335192f012b021f021b1218060e1e13013a0139012c06]⟩,⟨2,0x2e2301917e7420d06b6ba70,0x1010210000111,[.raw 2 0x1df7fd5 21 0x283a143919382d35012b0a1f101802142d11012c02]⟩,⟨2,0xed5425f919c3a9dc205a3e,0x1101201010011,[.raw 2 0x177ddf5 8 0x138020104013302]⟩,⟨2,0x3c6c5ff448de3fedcb635de,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13902012f02]⟩,⟨2,0x144f58c25954046c6f54e6a4,0x1011010200111,[.raw 2 0x1d77fd5 29 0x2c5350d2b182a0926642301821d5a1a2818028416140e07cf15012f02]⟩,⟨2,0x5cfeb46cb83fb39bf148b38,0x1011210000111,[.raw 2 0x1d77fd5 30 0x3db3a1938162b012a01290a210a1f01c81801e61401d20e04a615012f02]⟩,⟨2,0x5dae9dc07775eaed63364f0,0x1101201010001,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,0x61542ac4debffd0556a0d60,0x120101000011,[.raw 2 0x37ddff5 25 0x13a02193919351934322d022b02263223141d14180a114b15]⟩,⟨2,0x25aa0f9961cd4919bad739c,0x120101010001,[.raw 2 0x37dddfd 15 0x193a012b0126190701390135012c06]⟩,⟨2,0x28e47afdea9416959e87cea,0x1001011210001,[.raw 2 0x1f75dfd 46 0x1c83801c83501fa34323201e13101af2f142b032a01280b26322301dc19461506871b013a01390135012e012c0a]⟩,⟨2,0x20c7556fb40e312facffa74,0x101121010001,[.raw 2 0x375ddfd 25 0xf3a0a3805351e30192f012b021f021b1218060e1e15012d02]⟩,⟨2,0x500c248349d7dc9335458d8,0x10210101110,[.raw 2 0x3df7757 6 0x12702013802]⟩,⟨2,0x6a2c7c1b2092b06e74ae32,0x110100200110,[.raw 2 0x35dffd7 32 0x13a0135012e02090801c83401af32192d012b06283c1a50190a180a1202f713]⟩,⟨2,0x3b14c93d4fad88a921c4bc,0x1010020101110,[.raw 2 0x1dff757 25 0x12d020f3a0a3805351e30192f012b021f021b1218060e1e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2084.length) := [(0x11d26606b9078b4a611ccd8c,13,13),(0x204675ddd4cc9b010bf5b2e0,13,56),(0x46ae85df2f9716e72e04db82,13,57),(0x2d8231bc2711249d03347a48,14,14),(0x1d93d63d941b21835f3dc34,14,40),(0x1ce85e7a73602caa2b5aec0,14,43),(0xd3af6771595a5dace62e1ca,14,52),(0x253eb600d087e5d53f4c55f0,15,45),(0x2053fdec21ac76ee9c9158ce,15,54),(0x11085d0b390b6c202f3b8540,16,33),(0x4419bf3ef8f43edd627e668,16,54),(0xb60d7eac73d201946e64292,16,57),(0x7fa73ee8d9d14783d0375d8,17,17),(0x3ccb53d1022a8fe18f7ec34,17,18),(0x17959eff7069f020265db5e0,17,25),(0x14f00a5f860e77c11590762,17,43),(0x7781c60e77b2669eff87878,17,47),(0x2285864a4397d6cf6b1ceebc,17,56),(0x2821c74a3eddbc349689c7a,18,43),(0x14e81a9026e3964f9d303614,20,51),(0xff274160bc4bc77d815bd0,21,21),(0x1660739e87cd1d73ed31077a,21,51),(0xbf47bd39cc25ddbd82a4502,21,53),(0x139ada9a2abb215bc40842c,22,25),(0x1baf9ee04b6583a7d0b23f1c,23,29),(0x1b24e005b192c19cc20c4326,23,53),(0x49055431946e6ad18c0d030,24,24),(0x68335126d3a312445863f7c,24,25),(0x297335018b3e680636b75c,24,41),(0x4f1c11692d75c6c1338fa68,25,25),(0x25dbf7c7389dca283b2c80c,25,29),(0x3410d6ebb2ffc49792fef8,25,43),(0xceadf788e34efdc32402c28,26,45),(0x3a22055d5c433a9b00b99ad6,26,53),(0xb64d1008e0959f7a90200fc,27,51),(0x13f173ba75985275ba9b6e00,27,52),(0x1d732e9bb21cb4572512a084,27,58),(0xb7e44f07db0462f1dfbf84,28,58),(0x1cdc453bdc8a8bf41f16a32,29,42),(0x104b05e6037551ae8b043364,29,51),(0xfdc69429510303795dcbe48,31,32),(0x1f66f73cfe8b92f7c9299a26,31,52),(0x147770c04597e1f75a77e0c,32,43),(0x44e89fa1146aba96075f006,32,50),(0x621d25f3055de4fe834b50c,33,45),(0x300254d8b75d80e2c6238a40,33,58),(0x1ce70db44ec3af7c4016591,38,45),(0x1fce611a5646f3305b719e8d,38,47),(0x1c78a5c10f10a871f80bbc8c,38,49),(0xa7e9ecb94022327a242b89d,38,53),(0xd5a558e42b542ec4c2ecfe3,38,58),(0xe6b9e4572d4f9a0e778c80,40,43),(0x3dac833facf78962339eeab,40,46),(0x275d331c19b7d04f8ea1100,40,52),(0x88c526ec41a05550b8d044d,40,57),(0x75599935563aa3acb7b4c86,41,47),(0xd38b00493132369bae02b7,41,54),(0x49a66fffa318ea264ec643,42,43),(0x595f9b5889d98761110780a,42,47),(0x219f211719a1a949084ff61,42,50),(0x14e0e5486bd5badf5409adf,42,52),(0xf2f7ceafcd7c81646d090db,42,53),(0x372ec655f59b4dde7ff119,43,43),(0x91ea3d6620c65bd361e827d,43,47),(0x2d7f9df7f01f38b87dfb4a8,43,50),(0xda06764e4622955d87cfcc3,43,53)]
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
theorem conclusion : AffineWireTree.Solves t2084 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2084

namespace W113Vega13.C08.N2086
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2086
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2086.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2abdd68a6444eb00e,0x110101020011,[.raw 2 0x35ddff5 30 0x1963701962f01962d062b012902ac240a21781d3c0d03db13013a020904]⟩,⟨2,0x22335c5f023a4a2fc,0x121101010001,[.raw 2 0x375ddfd 33 0x1c83801963501af3401af33082b012a02260a2001a01d0a163c1103a917012d02]⟩,⟨2,0x37e9c8b983e172d4,0x121101011001,[.raw 2 0x375dd7d 28 0x7d38019634062b01260a2132203c1d3c140a1201fa0302ac15013502]⟩,⟨2,0x278bf5023ee7d239a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x25ca26c5be3fa6fac,0x110101000211,[.raw 2 0x35ddff5 8 0x13702013a020904]⟩,⟨2,0x43d342debf75577ca,0x1001210101100,[.raw 2 0x1f7775f 28 0x1310201963701962f01962d062b012902ac240a21781d3c0d03db13]⟩,⟨2,0x2a46548c6b4d896c0,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201380130012d06]⟩,⟨2,0x26719cfdc21b51c1a,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1380135012e060134020104]⟩,⟨2,0x6ed25e6da6fff42a,0x1200100111100,[.raw 2 0x1fdf55f 10 0x138012e012d06013002]⟩,⟨2,0x183135c3f2ba26918,0x1001010121100,[.raw 2 0x1f7775f 30 0x13a02090401963701962f01962d062b012902ac240a21781d3c0d03db13]⟩,⟨2,0x16f9d529c96495dca,0x10210101100,[.raw 2 0x3df775f 8 0x133020138020104]⟩,⟨2,0x25f934c53375795f6,0x100101210000,[.raw 2 0x37dddff 20 0x13902022901260a210a1f0a1a4c160a1101a50f]⟩,⟨2,0x8cb10ea339f6ce34,0x1011010200111,[.raw 2 0x1d77fd5 29 0x2c5350d2b182a0926642301821d5a1a2818028416140e07cf15012f02]⟩,⟨2,0x10c48ef94d689e8dc,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x390723e772e676a8,0x1010010201111,[.raw 2 0x1df7f55 25 0x2932d082b032a281f28160a1528120a1002ac110139020904]⟩,⟨2,0xb3f4b0fc316e7fe4,0x110201010011,[.raw 2 0x35fddf5 28 0x1963701962f01962d062b012902ac240a21781d3c0d03db13013102]⟩,⟨2,0x19b77bad2184458f4,0x100101120000,[.raw 2 0x37dd7ff 23 0x13902192d012b02210a1d0c1802160a0e020d32031e13]⟩,⟨2,0x7a25c646cab2879e,0x1011010020111,[.raw 2 0x1d77fd5 29 0x193501c82d0b2b01260a215a1d0a1a5a181414640e0a0d029317012f02]⟩,⟨2,0x3f7db35b33f1d674,0x1011010021111,[.raw 2 0x1d77f55 23 0x192d012b02210a1d0c1802160a0e020d32031e13013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2086.length) := [(0xb2fe19a8ab75ee6,13,43),(0x40baf40d0cf3ad424,13,52),(0x10ed7a3cea70b501c,13,54),(0x231e6dff5ffd72c84,14,14),(0x48d6ab72c3fa20a98,14,31),(0x33e3d60683c154e4,14,43),(0x38139bb72a1e5e6a0,14,47),(0x6b8ab5e56fa4f7b16,14,54),(0x94b3a2ce73df5a020,14,56),(0x11790eb9f93673e24,16,47),(0x9dcf2f7caf8aeb98,16,50),(0x28208eb97378e8fea,16,54),(0x130d212c2a03ef2a32,16,58),(0x175a004fcd7cfdc2c,17,25),(0x3bba2986b42ae72aa,17,49),(0x63d7d0a0260d05354,17,56),(0x94c297d166e854082,17,57),(0x506b36fd1b82bc50,18,43),(0x7faf43d6fe45e46,19,43),(0x1a11dc3686dcc8edc,19,50),(0x9bb892e4c28823548,20,53),(0x64ff7a8d3d25b58,21,43),(0x4bb59c201f3db28da,22,53),(0xbd6303d374b0cbe4,24,24),(0x269d073e7acca9240,24,25),(0xd99ecf6787aa1d2f4,24,49),(0x10f135f5e9319eb374,24,52),(0x35bef379f01773cee,24,57),(0x631970be16d02124a,24,58),(0x11ba85b50871bdbc0,25,29),(0xe0eb282ec9c2010e,25,50),(0x319a5a8b5e8143288,25,58),(0x1d5bf601452dcb77c,26,53),(0x633d28a1e0af2b106,27,52),(0x2d6ea6cb23f93301a,27,53),(0x3e2f348a509c4949e,27,57),(0x2c65d1b0ed99e8620,29,29),(0xc82e6fdb7162b442c,29,36),(0x57ffaa38d632e654e,29,51),(0x6c09a297038d3e6,30,43),(0x28375cb28427d44a8,31,45),(0x3d93c274fdaee7fd6,31,47),(0x78c5e25a91b9fa886,31,52),(0x190f1d8fdaae6f3a70,32,36),(0x2fb40b3c6d2dba6f6,32,49),(0x929cbf7f695344cd4,33,36),(0x183355e22c2d2da2,33,43),(0x53bf09f3b456de600,33,45),(0x8887cb410e7c9c854,33,47),(0x1996879a911472d22,33,54),(0x142149cc22b998e6e,33,56),(0x14f8bdb7a83136b4e,34,50),(0x27f942a226d0bc4a6,35,43),(0x1050f533615707e940,36,46),(0x1a7ff26fff6e1e18,38,49),(0x5b3a3e91294fcea8,38,52),(0x2e6e77a3941117e5,38,57),(0x5b3a3e91294fcea8,40,54),(0x2b8bb79e6a50d83c,42,57),(0x9010853cbf42b2f,43,43),(0x13b05da9a19b77cb0,43,45),(0x13ef48fa4eca385e,43,47),(0xa0209b88e8fbfe14,43,48),(0x50a5b99150e54142,43,55),(0x25b42e090f67232611,45,55),(0x645164cfa0ae467c9,46,56),(0x431f1eda85bec0216,46,57),(0xa7c5edbd4189b5a7,48,50),(0x2232417581ac5a4a36,49,53),(0xff4d2416c85f2f89b,49,58),(0x96a49d4df77e44bdc,55,55),(0xa112b967c19eb743c,56,58),(0x6e93259a07e639c1a,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2086 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2086

namespace W113Vega13.C08.N2087
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2087
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2087.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xe0c3096,0x200100111100,[.raw 2 0x3fdf55f 10 0x12e0201380130012d06]⟩,⟨2,0x4ba3344,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1380135012e060134020104]⟩,⟨2,0x186c628b,0x1200100111100,[.raw 2 0x1fdf55f 10 0x138012e012d06013002]⟩,⟨2,0x444834,0x100101210000,[.raw 2 0x37dddff 20 0x13902022901260a210a1f0a1a4c160a1101a50f]⟩,⟨2,0x75893b7,0x110201010011,[.raw 2 0x35fddf5 28 0x1963701962f01962d062b012902ac240a21781d3c0d03db13013102]⟩,⟨2,0x4eb92e9,0x1101201010011,[.raw 2 0x177ddf5 8 0x138020104013302]⟩,⟨2,0x11100f4,0x121101010001,[.raw 2 0x375ddfd 11 0x193a012b01261907012d02]⟩,⟨2,0xef039f,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1df9035,0x1011010020111,[.raw 2 0x1d77fd5 29 0x193501c82d0b2b01260a215a1d0a1a5a181414640e0a0d029317012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2087.length) := [(0x42f57,0,0),(0x85ece,0,1),(0x85e48,0,2),(0x85c09,0,3),(0x8604b,0,4),(0x85bcd,0,5),(0x85b82,0,6),(0x85cce,0,7),(0x85b0c,0,8),(0x85cc6,0,9),(0x85c4f,0,10),(0x85c7e,0,11),(0x85e6a,0,12),(0x42de4,1,1),(0x85c3c,1,2),(0x85d69,1,3),(0x86035,1,4),(0x85d05,1,5),(0x85cf8,1,6),(0x85d58,1,7),(0x85c46,1,8),(0x85d12,1,9),(0x85da3,1,10),(0x85eaa,1,11),(0x85f5e,1,12),(0x47e4a709,1,50),(0x42da9,2,2),(0x85d73,2,3),(0x86041,2,4),(0x85ced,2,5),(0x85cf8,2,6),(0x85e08,2,7),(0x85d60,2,8),(0x85d56,2,9),(0x85e01,2,10),(0x85da4,2,11),(0x85eac,2,12),(0x541a4520,2,58),(0x42f31,3,3),(0x85c06,3,4),(0x85e56,3,5),(0x85e4d,3,6),(0x85e41,3,7),(0x85e5f,3,8),(0x85e27,3,9),(0x85e48,3,10),(0x85e61,3,11),(0x85e47,3,12),(0x79a2e52,3,38),(0x1c21299,3,43),(0x3c0b665c,3,46),(0x42efe,4,4),(0x85cb4,4,5),(0x85ca9,4,6),(0x85c21,4,7),(0x85cf3,4,8),(0x85cc1,4,9),(0x85ba0,4,10),(0x85aef,4,11),(0x85a4d,4,12),(0x42f3e,5,5),(0x85e07,5,6),(0x85e03,5,7),(0x85ddb,5,8),(0x85e1f,5,9),(0x85e88,5,10),(0x85ea1,5,11),(0x85f15,5,12),(0x42f11,6,6),(0x85e70,6,7),(0x85dfe,6,8),(0x85e4a,6,9),(0x85e6d,6,10),(0x85ed0,6,11),(0x85f42,6,12),(0x42f09,7,7),(0x85e64,7,8),(0x85ddc,7,9),(0x85dfd,7,10),(0x85e96,7,11),(0x85dcc,7,12),(0x42e79,8,8),(0x85dde,8,9),(0x85e43,8,10),(0x86056,8,11),(0x8610c,8,12),(0x42f12,9,9),(0x85e01,9,10),(0x85e80,9,11),(0x85e62,9,12),(0x80f75c64,9,36),(0xacdb845c,9,49),(0x5dffc6e7,9,56),(0x42f37,10,10),(0x85e63,10,11),(0x85dc3,10,12),(0x42e2c,11,11),(0x85b36,11,12),(0x42c70,12,12),(0x23c89dd2,12,24),(0x1c1410ee,12,46),(0x100b2df1c,12,50),(0x1c7653e8,13,54),(0x108887a,15,43),(0x18d53853,15,52),(0x2c863d41,15,54),(0x5676b0a,16,50),(0x10310eb,17,43),(0x29932cd0,17,47),(0x76733b8,17,56),(0x198ded4,18,43),(0x60eeed8,18,54),(0x18823819,21,54),(0xc0c2c5b,22,54),(0x2f20126,24,43),(0x1e85fea1,24,45),(0xf15842,24,47),(0x27179f53,24,49),(0x592d7aad,24,52),(0x4a8dbeb5,24,57),(0x5cb5aa08,24,58),(0x1639ee8,25,29),(0x1b9cafa9,25,51),(0x32e94862,26,54),(0x21fa81ee,27,52),(0xe6acec,29,43),(0x1c837640,29,47),(0x3849fad2,29,49),(0x1bb72cd4,29,52),(0x2fe77b18,29,53),(0x310b6a02,29,57),(0x25166489,29,58),(0x183c384c,30,52),(0x10a9427,32,43),(0x19fd5f16,32,45),(0x1fd9a343,32,47),(0x2ebe8ade,32,49),(0xa8acfeb,32,52),(0x1b0313d,33,43),(0x307a81a3,33,47),(0xd1ef202,33,52),(0x5e8de2a9,33,58),(0x2ce222b8,35,36),(0x3460e999,35,54),(0xcf4ecd17,36,46),(0x859379be,36,48),(0x2776ee,40,43),(0xc69e6,43,43),(0x6c99edb,43,47),(0x2d83cc2,43,50),(0x2e258d6,43,56),(0xc86a15e,44,49),(0xea78a97,44,52),(0x43a668dc,44,56),(0x1b46317c,45,50),(0x1d57296b,45,51),(0x55855baf,45,56),(0x6ce42d2f,46,47),(0xeda6d323,46,49),(0x120a14414,46,53),(0x7beb788d,46,58),(0x1d80c50d,47,47),(0x82c57bbb,47,50),(0xe118fb1d,49,50),(0xce1706aa,50,53),(0x7bedc47a,50,58),(0xd0611b29,51,53),(0xc6e55145,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1fc7f,![20,-8,40,0,-18,7,9,-22,-19,-10,-17,25,2]),(0xdcdac,![14,15,10,0,-16,5,7,-1,21,1,-3,-22,-40]),(0xf8857,![3,8,19,0,-3,-32,2,33,40,-18,-13,-7,-32]),(0xd1f0be8,![2,-2,4,0,-2,0,1,-2,-1,-1,0,1,0]),(0x125b04,![1,21,-10,0,-12,24,-17,-7,-9,-23,31,-12,-40])]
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
theorem conclusion : AffineWireTree.Solves t2087 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2087

namespace W113Vega13.C08.N2088
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2088.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,50617,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x358ff,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x4d056,0x1001210101100,[.raw 2 0x1f7775f 28 0x1310201963701962f01962d062b012902ac240a21781d3c0d03db13]⟩,⟨2,87467,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f0202c5350d2b182a0926642301821d5a1a2818028416140e07cf15]⟩,⟨2,0x268e8,0x121101011001,[.raw 2 0x375dd7d 30 0x7d360293347d33062b01260a216e1d0a140a12321101fa0c02ac17013502]⟩,⟨2,69294,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,19364,0x1011010200111,[.raw 2 0x1d77fd5 29 0x2c5350d2b182a0926642301821d5a1a2818028416140e07cf15012f02]⟩,⟨2,80462,0x100101121000,[.raw 2 0x37dd77f 25 0x12f0219381936322d062b01261e1d1e181414320e0a0d7d15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2088.length) := [(6117,0,0),(12177,0,1),(11943,0,2),(12131,0,3),(12422,0,4),(12664,0,5),(12168,0,6),(12440,0,7),(12245,0,8),(12812,0,9),(12654,0,10),(12209,0,11),(12321,0,12),(6066,1,1),(11932,1,2),(13092,1,3),(12429,1,4),(13123,1,5),(11605,1,6),(12667,1,7),(11886,1,8),(12593,1,9),(12691,1,10),(12258,1,11),(12892,1,12),(5768,2,2),(12788,2,3),(12553,2,4),(13557,2,5),(11359,2,6),(12555,2,7),(11840,2,8),(13011,2,9),(12825,2,10),(11964,2,11),(12822,2,12),(5771,3,3),(12355,3,4),(12165,3,5),(13141,3,6),(11673,3,7),(13672,3,8),(12629,3,9),(12957,3,10),(11790,3,11),(0x86a5f2,3,12),(0xa48a2,3,24),(9181,3,43),(0x23d92,3,45),(0x23aaaf,3,46),(0x16fa5a,3,47),(0x329b84,3,53),(6242,4,4),(12308,4,5),(12468,4,6),(12328,4,7),(12453,4,8),(12196,4,9),(12314,4,10),(12405,4,11),(12609,4,12),(5790,5,5),(13436,5,6),(12258,5,7),(13110,5,8),(11759,5,9),(11950,5,10),(12853,5,11),(12371,5,12),(5657,6,6),(13062,6,7),(11353,6,8),(13058,6,9),(12566,6,10),(12509,6,11),(12841,6,12),(5874,7,7),(13232,7,8),(12737,7,9),(12972,7,10),(11933,7,11),(11735,7,12),(5694,8,8),(12420,8,9),(12259,8,10),(12794,8,11),(13179,8,12),(6021,9,9),(11956,9,10),(13159,9,11),(12420,9,12),(0x221a95,9,49),(5974,10,10),(13105,10,11),(12589,10,12),(5882,11,11),(11896,11,12),(6091,12,12),(40518,12,14),(0x14617e,12,24),(0x5331c,12,45),(0xf25a4,12,46),(0xdfaf8,12,50),(0x1d6843,12,54),(0x25714,13,49),(0xa8e42,14,36),(0x4b992,14,52),(0x1d91f,15,47),(0x515a6,16,56),(3552,17,43),(0x56ff6,17,47),(0x82b27,17,49),(99568,18,24),(12702,18,43),(0x1e5e1,18,53),(2550,19,43),(0x63c8e,19,50),(28203,20,43),(0x39571,20,54),(0x21168,22,53),(0x3b140,24,25),(0x70677,24,47),(0x7bffa,24,49),(0x100429,24,52),(0x29894,25,46),(10151,26,43),(12511,28,43),(0xa77c9,29,47),(43936,29,50),(84743,29,54),(0x1910d,29,55),(0x86743,29,56),(2433,30,43),(0x28bec,31,52),(3622,32,43),(50651,33,36),(10212,33,43),(0x81544,33,47),(0x2cf46,34,50),(68610,35,43),(0x84e9b,35,53),(0x46b221,36,46),(0x1b9eca,36,50),(0x2d596b,36,56),(1006,40,47),(4887,43,46),(13724,43,54),(0x4bd30,44,47),(0x5ca86,44,49),(0x542ee,45,46),(0x29afd,45,49),(0x9a114,45,52),(0x69b79,46,49),(0xaced4,46,54),(55539,47,47),(0x7f313,47,52),(0x70e64,48,50),(0x2cd854,49,53),(0xaaf8e,49,56),(0x184cc1,50,53),(0x55bca,50,55),(0xbe780,52,54),(0x11fc3f,53,54),(40163,55,55),(0x50529,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2189,![0,2,1,1,1,-2,-1,4,-1,-2,-4,4,1]),(105,![1,-21,-11,-10,-9,21,6,-36,9,16,40,-35,-7]),(64773,![1,-1,2,-3,-2,-2,2,1,4,-2,0,-1,-3]),(0x1cc40,![0,2,-2,0,1,-1,0,1,2,4,-2,-2,-2]),(496,![22,1,29,35,-8,-27,12,24,-19,-36,-30,40,22]),(192,![7,25,31,-30,-3,-30,40,-21,37,-11,-1,-3,-20]),(406,![4,22,-17,40,0,-24,-19,14,22,-10,25,-9,-28]),(67,![20,-30,-24,-11,-25,-18,27,22,-14,35,7,30,-40])]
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
theorem conclusion : AffineWireTree.Solves t2088 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2088

namespace W113Vega13.C08.N2092
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2092
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2092.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x6303572b1e52ada3a26e8,0x1102110000,[.raw 2 0x3f5f5ff 27 0x1390205322d2f322d022b141f02120210280e020d500c64036417]⟩,⟨2,0x3faab8f1312c1b2e321a,0x1102111000,[.raw 2 0x3f5f57f 27 0x139020304323505322d2f022b141f02120210280e020d500c6415]⟩,⟨2,0x4be55f6bb543dfa0cd062,0x1101211000,[.raw 2 0x3f5dd7f 33 0x139020304492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117]⟩,⟨2,0x4cacd7d7d257cc9917fa0,0x1001101210000,[.raw 2 0x1f5ddff 37 0x139020c040f3401a53001af2e082b02c02302213c1f0e1e021a4a1604134810060e02e31b]⟩,⟨2,0xa4e8fa1292283e1cee610,0x1001210101100,[.raw 2 0x1f7775f 25 0x131021e35192f012b0a2402210a1f161d0212020d280c3c15]⟩,⟨2,0x4cfe6d3eaf720cfaf0760,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x877fc352f89dbfbbfef86,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x63de935ab6679d42834a4,0x1110012000111,[.raw 2 0x15f7fd5 27 0x323505322d2f022b141f02120210280e020d500c64150139020304]⟩,⟨2,0x12418b024950f7a79ca30,0x1210101100,[.raw 2 0x3f7775f 26 0x138021e35192f012b0a2402210a1f161d0212020d01a00c3c15]⟩,⟨2,0x5578e0b443371ff9221b8,0x1120101100,[.raw 2 0x3f5f75f 23 0x13802323505322d2f022b141f021202102a0d500c6413]⟩,⟨2,0x7bea44160672fb13dc206,0x100100211100,[.raw 2 0x37dfd5f 27 0x12e02053905350a34052d0a24021d02190216021502130a0c0f17]⟩,⟨2,0x4e16a02100978fb9a5986,0x100101211000,[.raw 2 0x37ddd7f 32 0x12f02323903db35132b222a0f26642201aa1d01961a141802fc16280e0b9117]⟩,⟨2,0x3298a4106b248f29f417e,0x101101010021,[.raw 2 0x375ddfd 6 0x13702012d02]⟩,⟨2,0x4de1e7d446ca966e4c336,0x121101010001,[.raw 2 0x375ddfd 24 0x7d36019633062b0128781d3c110a0e01fa0c02ac11012d02]⟩,⟨2,0x7af3c6eecdf9bf8591d6c,0x101101011021,[.raw 2 0x375dd7d 8 0x137020304013502]⟩,⟨2,0x278f36adcf5fdb6e5aa78,0x1010110201100,[.raw 2 0x1dd7f5f 10 0x133020c040137022304]⟩,⟨2,0x7cfb9a9534046944243e,0x1100101211000,[.raw 2 0x17ddd7f 34 0x12f020c047d3919380196350196307d2e062b012a0a200a1d321b0a1a6e1602ac19]⟩,⟨2,0x31b380a5d98798c73ad82,0x1000120111110,[.raw 2 0x1fdf557 27 0x14350532142f012b091f011913180310010d230c5f013217013602]⟩,⟨2,0x5896f453bee64cddad9ba,0x111021000011,[.raw 2 0x357dff5 28 0x1300205363c350f323c2f032b1a1f021938180810020d6e0c019117]⟩,⟨2,0x39a392d0a36a29698a6ac,0x1110010200111,[.raw 2 0x15f7fd5 33 0x492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea1170139020304]⟩,⟨2,0x1642b42d89e6c4ff225f0,0x10210101100,[.raw 2 0x3df775f 8 0x133020137020c04]⟩,⟨2,0x74aea32277516e3456be,0x110201010011,[.raw 2 0x35fddf5 25 0x1e35192f012b0a2402210a1f161d0212020d280c3c15013102]⟩,⟨2,0x3349a09b375926b3f820,0x1011011200011,[.raw 2 0x1d75ff5 27 0x53905350a34052d0a24021d02190216021502130a0c0f17012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2092.length) := [(0x1255ef05142a8f3a5db9c,3,38),(0x14341e57f692dedf99dd28,3,41),(0x17422d98929b905b165b64,12,25),(0x4bdc21f470eff565ba00,12,38),(0x3fb2370ecf1c124e458d4,13,14),(0x7d2abc30f781a1637310,13,43),(0x7858d572b34b67e08fe98,14,14),(0x633a1e8c4c52e05f9eee,15,43),(0x3af372ebf68f1a630dbfc,15,47),(0xa00a755d91558a598d48,16,31),(0x10864767cad6df5fd8100,16,43),(0x450402f6fcc51c6a6f82be,16,46),(0x67120439b35d3a89a2824,16,50),(0x1d38a534c55598bc6be14,17,18),(0xa0e8aa49910bc9ca969c,18,25),(0x1831838fa486b7cd0e5b3e,18,46),(0xfdf2d37d498cff5c2fbf6,18,50),(0x61b256fab88ed1c1ad558,18,53),(0x802952392fe92ed5632c,19,43),(0x1c6508612f5f7b0c5ea582,20,45),(0x1be2223e0de76e27ca6550,20,53),(0x1add9a691b496ffe60b52,22,43),(0x19b7c3a076b64c67224d2,22,56),(0x225fb0a7fe7eea7b88d70,23,24),(0x1034d9740b8bc4e601b178,24,25),(0x6436b51fb48de0c43b310,24,47),(0x34f4b99270036f7675aa2,24,52),(0x8a6414022bc8b379c244,25,25),(0x808a6ba9f7bc7bfc5de56,26,52),(0x3d18174b231a3e20e342e,27,54),(0xfe8f6fdbc9101d53f73e,28,43),(0x3acec74bf241aa253d48,28,56),(0x159219c6460554da024ac,28,57),(0x77b356e678d6b3858e0bc,29,30),(0x4179df95f63c4bb6c44a4,29,32),(0x16b4e9c36596395080ca2,29,43),(0x1d165859d245fb9a1528d4,29,47),(0x250bdaaad84f81c48a9336,29,48),(0xd388a87ad22f8b7237274,29,57),(0x3e6bf84e099afd095986c,31,31),(0xce0e55b1ab9c724df140,31,33),(0xc509008e1e7c38f227484,31,36),(0x55daa78868f762941dd1e,31,51),(0x3d920c2e4ccf33151804c,31,53),(0x4d9d7ab3852fab3161c588,33,36),(0x20022cbd116dd7041a7f1e,33,47),(0xc9fb9f0c754caad5f9de,34,43),(0x43c3a5ac2a35ca97fe45a,36,38),(0x76ab8a8cad40ec3bbd4d,38,47),(0x1e78af64aafa0a8282e1a,38,52),(0x229905008af22cde7091,40,50),(0x325b71c50c97a414d3e84,40,53),(0x24fde52ac0981634d2fde,40,56),(0x15a8901ae9a51b39b3,40,57),(0x39da3fcc5910740cedc4,41,43),(0x11057e9a7354195f7e684,41,47),(0xd7cbe16a13b446c7cbc8,41,57),(0x100309e4a6ff2996b2e50,42,46),(0x527c0e3d67f01616543a,42,47),(0x949888eb2e0c22e8890e9,42,53),(0x2bbbf6cba35d01e86672b,42,55),(0x1d501b37107cf6be3424f,42,57),(0x7f50a5a12cca73e280,43,43),(0x1a2476977785120f712b8,43,45),(0x1e83cc66bc5a88fe9865c,43,46),(0x3042b4fa6d42fafffa38,43,53),(0x2712f592750805a933add6,51,56),(0x67b9fb2b0962612cae41b0,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2092 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2092

namespace W113Vega13.C08.N2095
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2095
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2095.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x31bd2a2751e276e96d54,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x402fa250dca38a2f354c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x452f1876121cbbec8438,0x100100121100,[.raw 2 0x37df75f 35 0x12e0202c53b643602ac357d32082b032632210a1f01821d46196e180a0e6e0d04f11b]⟩,⟨2,0x483135ac7befe3860290,0x100100111200,[.raw 2 0x37df57f 28 0x12e02503b46384b354b32032b02211e1d021b041804153e0e01a517]⟩,⟨2,0x61ada4e293a53de2b44c,0x1110020001111,[.raw 2 0x15fff55 29 0x13902193b1e3832373c3655351e323c2f012b021f101d04191a184119]⟩,⟨2,0xd88f29659cf75fe124,0x1000120111100,[.raw 2 0x1fdf55f 33 0x1e13901e1357d3201e12f092b042603c224321f32190298180a0f06b917013002]⟩,⟨2,0x8a4568f99558573645d0,0x1001210101100,[.raw 2 0x1f7775f 32 0x131024b3b4b3901e13502ac2f092b042a03c224462101d21d140e280d05bc17]⟩,⟨2,0x1a0613a09f6b6ab942d8,0x211011000011,[.raw 2 0x3d75ff5 8 0x13002012e020c04]⟩,⟨2,0x2d162f748a94d46127d8,0x10210101100,[.raw 2 0x3df775f 8 0x133020137020c04]⟩,⟨2,0x711c80e86cff130695c,0x1210101100,[.raw 2 0x3f7775f 32 0x13802193b19397335642f032b01e6241a21561d1012140e100d03e00c029819]⟩,⟨2,0x7b9f7c8ec1788f0c7534,0x1011010200111,[.raw 2 0x1d77fd5 29 0x323602f7350d2b182a092601821d6e1a1418028416141107cf15012f02]⟩,⟨2,0x99bf8fb50135ca13980,0x1020010101110,[.raw 2 0x1ff7757 32 0x12d02323a01af36019633072b022632240a2001961d3c11140e01fa0c039017]⟩,⟨2,0x2f0bdda6396b8bf1c040,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f02323602f7350d2b182a092601821d6e1a1418028416141107cf15]⟩,⟨2,0x433140fcc8f0f6bb3354,0x111021000011,[.raw 2 0x357dff5 33 0x1300201e13901e1357d3201e12f092b042603c224321f32190298180a0f06b917]⟩,⟨2,0x2ef10e84284b92143e40,0x1121110000,[.raw 2 0x3f5d5ff 29 0x193b1e3832373c3655351e323c2f012b021f101d04191a184119013902]⟩,⟨2,0x13332e40e93532afa7c,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x5325990b1446b9bb51d0,0x110201010011,[.raw 2 0x35fddf5 32 0x4b3b4b3901e13502ac2f092b042a03c224462101d21d140e280d05bc17013102]⟩,⟨2,0x30c1d7ac0733cd30c48c,0x101101010021,[.raw 2 0x375ddfd 6 0x13702012d02]⟩,⟨2,0x3bbf144b238dfcd862f8,0x101101011021,[.raw 2 0x375dd7d 8 0x137020304013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2095.length) := [(0x41ff2644a0cc826070c,1,42),(0x2fa16f1f01fb1498db408,12,17),(0x2d1c4bb7671164847960,14,54),(0x2cfb6f9b6d6cf59b9f4,16,43),(0x124c12d6870a5a257e3f8,16,46),(0x10e967ae83f1d9194dd00,17,36),(0x966923be6f5cf3509aa0,17,47),(0x36200c43ece7bc3678ec,18,55),(0x7c3adc68e27a3cbc3cf8,19,50),(0x119a1b1a91dadf3737190,19,55),(0x1775f2549961f9fa63f0,20,43),(0x12524e9ba58aa607e9b84,20,47),(0x1cf3ddc90be599e6a2304,20,53),(0x12581b0ec4f9e8c388168,20,56),(0xaf706dfd071de5b89e40,20,59),(0x8dd0d1f438c3aa20f50,21,29),(0x160cab410695f035a214,21,53),(0x719a2a587a7f83f4df10,21,56),(0xac47a4bbbee19d2caea,22,43),(0x5fc469135af67370c528,22,47),(0x655c3cd09cf5e36a67e8,22,59),(0x1504915ea96516793640,23,59),(0x7152314266cfe9d90a88,24,25),(0xfd7243b9c22f2f0b5dcc,24,49),(0x32d377cfab7070567c44,26,47),(0x7d5ae4efc232bb59754c,26,53),(0x8836ae3fb89e27674fb4,26,59),(0x913f4b2544600f27c7e,28,43),(0x1a03d72ccb87960adf86c,28,53),(0x13846ea4bd98c960323cc,28,55),(0x2e838e100c6a4e4dc460,28,59),(0x3efb25b41cf88af30850,29,29),(0xba303557d085d74e6d08,29,31),(0xd002335cd42092ff2c8,29,33),(0x1b9fda2d5805f193f924,30,53),(0x26f48667fc14c9eb62dc,30,59),(0x11e3791580f3e717f180,31,32),(0x2fff6050ad69013988a0,31,33),(0x67ac7c735f4bbff27da8,31,56),(0x1d250b334bc477b96c068,32,36),(0x8ca23682d2c03f9fde2,32,43),(0x3e65df68866d240c3dd0,33,36),(0x95a3b5ce3e3e78e2898,33,42),(0x211523304432fda117814,33,47),(0x6564938599c302951720,33,51),(0x1554c92c8815e795784cc,33,53),(0x6a66a6ab3507a68e4508,33,54),(0x5973f0799c30f19845c2,38,47),(0x3c8eb6ccd6579b82a682,38,56),(0x938dd7c3f4b0b8b47ec,38,57),(0x1a958c18db13c6dd41d6,38,59),(0xf4a9698c9a677696bb,39,43),(0x42f5b3b23d2ddc833b,40,43),(0x1570f4f411b6c18511ca,40,56),(0x7280ce66d7dbcf6a5e4,40,59),(0x363685e02e9c6ffb096,41,43),(0x1fefa3c082cd9f989028,41,56),(0x2debd26919a6bae993b2,41,59),(0x13a905e7cbd008337b30,42,47),(0x1ea8a758766f6ba0038,42,50),(0x638c28958fe4ff0c0f68,42,53),(0x68d1826e87230997f20,42,55),(0x1b91b3e2662cc479447a,42,59),(0x169922d8b7aa5b7fc5a,43,43),(0x86f4aeb20a79545c71f,43,45),(0x962ff5412a74ad068c6,43,46),(0x3464e55c7a8d55c50548,43,47),(0x864471ba81c7166433d,43,51),(0x4c9d0d96d5ac96673d96,52,52),(0x4e23584e832e88812660,52,57),(0x751c57390ed5da719fe,56,59),(0x3ff5165926c275984164a,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2095 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2095

namespace W113Vega13.C08.N2098
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2098
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2098.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x29479,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,79950,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x32f39,0x1001210101100,[.raw 2 0x1f7775f 27 0x131020a35192f142d012b32240221021f161d0212080e020d3c17]⟩,⟨2,75456,0x110101020011,[.raw 2 0x35ddff5 27 0xa35192f142d012b32240221021f161d0212080e020d3c17013d02]⟩,⟨2,27374,0x121101010001,[.raw 2 0x375ddfd 30 0x193b323a1939643632333232022b0226501d0a110a0e320c01c819012d02]⟩,⟨2,0x19145,0x101101010021,[.raw 2 0x375ddfd 6 0x13702012d02]⟩,⟨2,0x1a34f,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,71723,0x1001010121100,[.raw 2 0x1f7775f 27 0x13d020a35192f142d012b32240221021f161d0212080e020d3c17]⟩,⟨2,91609,0x100101211000,[.raw 2 0x37ddd7f 22 0x12f02193d4b35032b062a02261e1d141a3c1601e111]⟩,⟨2,22553,0x1011010200111,[.raw 2 0x1d77fd5 22 0x193d4b35032b062a02261e1d141a3c1601e111012f02]⟩,⟨2,43491,0x100101121000,[.raw 2 0x37dd77f 25 0x12f02053d05350a2d012b0221061d06180414080e020d1915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2098.length) := [(6429,0,0),(10882,0,1),(10827,0,2),(10913,0,3),(12559,0,4),(10541,0,5),(10919,0,6),(11455,0,7),(10493,0,8),(10666,0,9),(10364,0,10),(11410,0,11),(9956,0,12),(5925,1,1),(11423,1,2),(11349,1,3),(10595,1,4),(11099,1,5),(12097,1,6),(11491,1,7),(11641,1,8),(11104,1,9),(11666,1,10),(10788,1,11),(10444,1,12),(0x707b9,1,53),(6460,2,2),(11286,2,3),(10327,2,4),(11205,2,5),(12354,2,6),(11475,2,7),(11289,2,8),(10351,2,9),(10682,2,10),(11470,2,11),(11796,2,12),(5638,3,3),(10797,3,4),(11287,3,5),(11266,3,6),(11329,3,7),(11275,3,8),(11301,3,9),(11300,3,10),(11290,3,11),(11324,3,12),(0x87b7c,3,16),(0xb70b2,3,25),(42759,3,43),(0x2370a,3,48),(0xc3175,3,53),(45594,3,55),(0x1eea1f,3,57),(0x8312e,3,59),(6439,4,4),(11144,4,5),(10394,4,6),(10240,4,7),(10909,4,8),(11143,4,9),(11248,4,10),(10602,4,11),(10841,4,12),(5575,5,5),(11190,5,6),(11624,5,7),(11247,5,8),(11375,5,9),(10932,5,10),(11336,5,11),(12039,5,12),(6409,6,6),(11154,6,7),(11880,6,8),(10545,6,9),(11805,6,10),(10293,6,11),(10541,6,12),(5368,7,7),(11269,7,8),(11261,7,9),(11728,7,10),(11406,7,11),(10343,7,12),(5868,8,8),(11271,8,9),(11768,8,10),(10518,8,11),(11284,8,12),(5986,9,9),(11557,9,10),(11277,9,11),(11468,9,12),(5868,10,10),(10416,10,11),(11195,10,12),(6400,11,11),(11597,11,12),(6914,12,12),(0xd416d,12,59),(0x32e809,12,61),(3924,13,43),(20367,13,47),(710,14,43),(15487,17,43),(0x94238,17,47),(13782,18,43),(0x1b42c,18,47),(2622,22,43),(84743,24,25),(0x74a0d,24,47),(77665,24,52),(0x4a8bf,24,54),(60250,25,29),(32054,25,56),(0x3e122,25,61),(0x1d385,29,36),(19819,29,43),(0xb7efd,29,47),(0x24288,29,50),(0x34ab0,29,56),(2878,29,58),(0x2e12e,31,47),(71655,31,50),(0x48dc9,31,54),(4370,32,43),(0x444cf,33,36),(5250,33,43),(0x402fa,33,47),(0x19627,35,43),(39694,35,56),(0x333286,36,46),(0x82e4d,36,61),(39576,38,47),(244,43,43),(4828,43,45),(15405,43,50),(0x6240f,45,45),(0x9f906,45,46),(8137,45,56),(0x68037,45,58),(0x94eb9,46,53),(0x671f7,46,60),(0x18aad,47,47),(0x1cbcad,47,50),(0x2b06c,49,53),(0x24df22,49,61),(0x1f548f,50,53),(0x159a40,50,54),(0x134eff,50,55),(0x11ecb4,50,56),(0x1ad443,50,57),(0x1039bc,50,58),(0x8f053,50,60),(0x4e2ed,52,55),(0x9cfa8,52,57),(0x3d19e,52,59),(0xae96b,53,56),(0x55a5b,53,58),(0x51642,54,56),(0xdc133,54,61),(0x2e31d,56,56),(0x7bbe5,58,61),(0x1fb45,59,60),(0x1bd2d,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(412,![5,-1,-8,0,-8,22,-16,-40,8,10,32,-14,-6]),(793,![9,-11,26,0,-8,-6,-4,17,-20,-15,-38,40,14]),(158,![10,21,22,0,-9,-14,40,18,6,-21,-3,-12,-36]),(84398,![1,-2,-1,0,0,-2,3,0,1,4,-1,0,1]),(3146,![22,2,-30,0,3,-8,-21,14,-12,13,-3,16,-40])]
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
theorem conclusion : AffineWireTree.Solves t2098 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2098

namespace W113Vega13.C08.N2099
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2099
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2099.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x3857f1f23bac72c1347ff16,0x1200100110100,[.raw 2 0x1fdf5df 10 0x13b020c040134020104]⟩,⟨2,0x4b3ec450412ffe8706e3396,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x1e74b2872bb19aacd365670,0x111021000011,[.raw 2 0x357dff5 33 0x1300201e13901e1357d3201e12f092b042603c224321f32190298180a0f06b917]⟩,⟨2,0x4926183c1f959e9d3e51e30,0x110201010001,[.raw 2 0x35fddfd 13 0x193d012b012619070131020104]⟩,⟨2,0x4488dd697cabf786f1c6352,0x1000120111100,[.raw 2 0x1fdf55f 33 0x1e13901e1357d3201e12f092b042603c224321f32190298180a0f06b917013002]⟩,⟨2,0x116dcbaa7e7bd466411c6f4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x130020c04012e02]⟩,⟨2,0x1b5f6f85d4458710e76a3d4,0x110201010011,[.raw 2 0x35fddf5 23 0x193d1935192f012b012932241421141d0a0d7d13013102]⟩,⟨2,0xd7a74b53765d39df810852,0x100100210100,[.raw 2 0x37dfddf 32 0x13b02693d0284345032029d2d01281e212a1d72192016141548144812039f19]⟩,⟨2,0x2abfc98b4f002ce282092fc,0x110201000011,[.raw 2 0x35fdff5 24 0x13d02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x231dd6f4c8ce79600bacda4,0x110101000012,[.raw 2 0x35ddff7 11 0x13d02193c012b01261907]⟩,⟨2,0x2e8a7e803e4e820f0f12784,0x110101001012,[.raw 2 0x35ddf77 34 0x13d02030401af3c01af3b7d367d351a2b072a09264619781846163211460e058a19]⟩,⟨2,0x1042c957ca6ed92b24ccf12,0x1001210101100,[.raw 2 0x1f7775f 23 0x13102193d1935192f012b012932241421141d0a0d7d13]⟩,⟨2,0x10a39434a2786bb00bc150c,0x1001210100110,[.raw 2 0x1f777d7 17 0x1370135013106193d012b012632031909]⟩,⟨2,0x2e1b438a637ab73cf3da3b8,0x100101211000,[.raw 2 0x37ddd7f 30 0x12f02193b019635062b0b2a05263c1d281a0a190a18018c160a0e03db17]⟩,⟨2,0x2a1b90531a8d986e4d0c704,0x1011010200111,[.raw 2 0x1d77fd5 30 0x193b019635062b0b2a05263c1d281a0a190a18018c160a0e03db17012f02]⟩,⟨2,0x598ffe901dfa2fcc4b597e,0x1000210110100,[.raw 2 0x1ff75df 33 0x143d0a3b05361e350532142f012b1e24021918180a0e020d2d19013d0209020306]⟩,⟨2,0x18fb8e030032cb8d8f69abc,0x1001010111102,[.raw 2 0x1f7755f 11 0x193c012b01261907013d02]⟩,⟨2,0x21e3662a8d0341ac749299a,0x10210100100,[.raw 2 0x3df77df 19 0x193d19381935012b0126190b0137020c020306]⟩,⟨2,0x1dbf534ed304a5a0bb5f566,0x1010210000111,[.raw 2 0x1df7fd5 31 0x1e13d0f3919350a32502d052b041f581802170a142c0e020d018219012c02]⟩,⟨2,0x1e153c8ff3bf3ef6e6efcf8,0x120101000011,[.raw 2 0x37ddff5 13 0x13d02192d012b012632091909]⟩,⟨2,0x14fd1a9a33e4832ab284fa0,0x100201111000,[.raw 2 0x37fd57f 30 0x12f0203db3d152b012a0a210a1d01c8180a1701d2140a1001d20e048d15]⟩,⟨2,0xa562730578378af2d392be,0x101101011021,[.raw 2 0x375dd7d 8 0x137020304013502]⟩,⟨2,0x13ed1218ad85f2e277c3d24,0x1010020100110,[.raw 2 0x1dff7d7 37 0x135027d3903a9377d3602ac3402932f062b012801821f0a1901f01828170a123c0d05d51b]⟩,⟨2,0x16e9823bf8da8e28083890a,0x1001010101112,[.raw 2 0x1f77757 11 0x13c02193d012b01261907]⟩,⟨2,0x8dbb032f422965cc3aa39a,0x111010200011,[.raw 2 0x3577ff5 8 0x130022204013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2099.length) := [(0x998d85e5e41626c96b0d50,3,40),(0x40e2cc10019a33f6cf22084,13,13),(0xde80a6f29906933c43de84,13,17),(0x67e71438c351f995f4d9168,14,14),(0x5d032aee517d94dca70830c,14,18),(0xa2f53d98563af46e76130,14,21),(0x33dc8e8ecdc785dc342a428,14,25),(0xdeadb2badd20cdaf80670c,15,45),(0x14416107cb446e87cd8b326,15,46),(0x25bd8a1b1b7cb3a89f6ea5c,16,33),(0x138bdc1572edf7f08696e8c,17,17),(0x3440283679cdd077f6f71d0,17,19),(0x291c89d82443e4a16741274,17,25),(0xd6847b0819f61caa9bf4cbc,17,47),(0x12c74528d16dbf61bd31faa,17,59),(0x738ddc47f889d00ba130be,18,43),(0x1a7b9db3874e20a3ab35058,18,59),(0x398475c001eddb8e19bbe20,19,59),(0x45ea86867f615f6074a6a2,20,56),(0x44e3063490fc026b062284,22,31),(0xbac8c7b46b1632ac4d9382,22,45),(0x4c122ed054790929b5afec0,23,29),(0x807209380c87e27edb2071a,23,53),(0xb67bdf2406fab137ada320,24,24),(0x2f60570a91561542ce5f7f4,24,25),(0x5fcc744c45a52c2ededdfc,24,38),(0x2d0b7846219d1a0bbb86c4,25,25),(0xa91ca30a2921029368e0a4,25,29),(0x19d95900d8db1e02cba108,25,43),(0x150d7632a8593e06e0c908aa,26,45),(0x7330aa26bd02a338f00608,26,53),(0x10faaadd21b99111f1379a8a,27,54),(0x62ae1377a6c9e1217709f70,27,61),(0x5878441e70437393739acc0,28,56),(0x187ec4f2fd902be2f6ace4,29,40),(0x127dd2a47dcc7d6f9ac598,29,41),(0x659ff475d45873de30c25dc,29,61),(0x346369fa071d7a598edddb0,31,32),(0x445e2c4c52b91a458d8eaf8,31,45),(0x1146eee567bb5e06ab7ee96,32,59),(0x2005f7fdd2ae16658a28e4,33,40),(0x3d09992670aa32780aa4c4c,33,57),(0xf1f112332dba5952cf694ce,33,61),(0x21c9a3f1c624470469e4faa,35,43),(0x2db5164af7983cf21fc1891,38,45),(0x2f58e1e3047d9f5a84c0970,38,47),(0x44a3f008c75554e21d5521a,38,49),(0x8848e0b9cb25d75eb31365,38,50),(0x38c4ff9bb12b057e70a915,38,57),(0x25a63de9d416fbc633b6d1d,38,61),(0x2304ab666aba9ef6539be8,40,43),(0x58f7fb19210f900cff5cf8,40,46),(0x79d9c3938b5c16fd6f28d5,40,52),(0x41249dbb6ba39775c2ea95,41,56),(0x12e2d517717fa8bb52c483,42,43),(0x1e74ce50c2f97e66e134131,42,45),(0x6fa047b39555b7e513b049,42,47),(0x1511bca08d517a71ef40531,42,50),(0x239cc193dbd90b68eb7312f,42,53),(0xb3782e19201d57e4a39601,42,56),(0x7036c508b7a970404541e,43,43),(0x13afda5f9f6ff78b2b4b99b,43,45),(0x13051a58781dc0d7b358c0c,43,47),(0x124cdb20c1fe5af9eac8df2,43,50),(0xdeb86fb2353748a51b0c24,43,53),(0x2ad702a879c0608c935eb7,43,57),(0xd2f8dfc73edcba3e1381ade,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2099 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2099

namespace W113Vega13.C08.N2100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x59501e67c30e355c2aba6,0x100101211000,[.raw 2 0x37ddd7f 30 0x12f02193b019635062b0b2a05263c1d281a0a190a18018c160a0e03db17]⟩,⟨2,0x1ef64ee45eca7e9eaa3fa,0x201101110000,[.raw 2 0x3f5d5ff 12 0x13c01370131022308013902]⟩,⟨2,0x879275ebf6dfc39ac2cb2,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x1f7fe9e0d06553e7c8282,0x1210010001111,[.raw 2 0x1df7f55 12 0x13902013c01370131022308]⟩,⟨2,0x75f7fd9c4d6e65a47ba16,0x120101010001,[.raw 2 0x37dddfd 25 0x3db3c0d2b072a01280a213c1f3c163c1203f411012d020904]⟩,⟨2,0x1af82fd49823949e634ec,0x110101020000,[.raw 2 0x35ddfff 20 0x13c02022901260a210a1f4c1a0a160a1101a50f]⟩,⟨2,0xad499d46ad6802fbd356,0x101101010021,[.raw 2 0x375ddfd 6 0x13702012d02]⟩,⟨2,0x37ed0a2c64a6e0365acb2,0x101101011021,[.raw 2 0x375dd7d 8 0x137020304013502]⟩,⟨2,0x10957cd364cfc75746142,0x101201010011,[.raw 2 0x377ddf5 29 0x137023c3c053a1e3905361e351e331e323c31052d01283c2416167819]⟩,⟨2,0x3c65a2451594962e92f2,0x1000120111100,[.raw 2 0x1fdf55f 29 0x143c1439053614351e320f31142f022b0a1f0a1920180e106419013002]⟩,⟨2,0x686fa45fdbd4fc4b67a3c,0x1010010201111,[.raw 2 0x1df7f55 29 0x2932d082b032a281f28160a1528120a1002ac11013c01370131022308]⟩,⟨2,0x23fa9d57328571b73cc,0x1101201010011,[.raw 2 0x177ddf5 8 0x137020c04013302]⟩,⟨2,0x53be3ebfd9d3d52295410,0x1001210100110,[.raw 2 0x1f777d7 32 0x137013501310602ac3c01963a01963401962d062b012846213c1f3c1203db13]⟩,⟨2,0x21e8c6b07666d6db5afd0,0x201101010011,[.raw 2 0x3f5ddf5 12 0x13702013c01390131022308]⟩,⟨2,0x587de05ddfb917a7ccd0a,0x1121110000,[.raw 2 0x3f5d5ff 32 0x1b93c01d238012b012902260a20141e141d0a1b681914180a17029d19013902]⟩,⟨2,0x1f739ea7929b84f61627e,0x10210100100,[.raw 2 0x3df77df 21 0x193c193819351933012b012a320d0137020c020306]⟩,⟨2,0x14c57a73fd27f4341c3a2,0x101102010011,[.raw 2 0x375fdf5 10 0x1370201360132012d06]⟩,⟨2,0x6ae206b6d903f8007ba4,0x100100121100,[.raw 2 0x37df75f 25 0x12e022d3c05340532022b022114191614120e040d50033715]⟩,⟨2,0x68eae6f150e3b94c1b3bc,0x110120000110,[.raw 2 0x35dffd7 34 0x13c01390138013701350a01c83401af32192d012b06283c1a50190a180a1202f713]⟩,⟨2,0xcdc9e810789dae1ca0a2,0x110210000110,[.raw 2 0x35f7fd7 16 0x13c01390138013701350a013a020604]⟩,⟨2,0x18e8d0894210d0bdc711e,0x100101121000,[.raw 2 0x37dd77f 29 0x12f0201c83c19350b2b01260a210a1d5a1a0a186414640e0a0d029317]⟩,⟨2,0x59904dce2d10d5584fee0,0x210101010000,[.raw 2 0x3ddddff 12 0x13c02013901370131022308]⟩,⟨2,0x13c1df87bd03f915813b0,0x210110001100,[.raw 2 0x3dd7f5f 14 0x13c013901380601370223020c06]⟩,⟨2,0x9c877a4ba7b8546bf97e,0x1001010120101,[.raw 2 0x1f777dd 30 0x1963b0196310d2b012a07260a1a3c193c163c0e02c513013c0203020106]⟩,⟨2,0x5119fad232b84e9dbf68,0x1001210100111,[.raw 2 0x1f777d5 31 0x2933702933503a9310c2b072a3c1f0a1a32160a143c1303c215013c020304]⟩,⟨2,0x105493bb8bec111f754d4,0x1001200110011,[.raw 2 0x1f7f5f5 29 0x13a01370135060f3c05390a3805340532052f052d041f0218040e1415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2100.length) := [(0x37f901adeb0c09b047388,1,42),(0x1e72140097a0a24f35a74,3,38),(0x2b1a683568a6181fe51ae,3,40),(0x141dc54b61d2139bf4482,3,41),(0xec4e19cdeec121e851798,13,14),(0x1611a640eeda160263f0c,14,14),(0x49f1321d6b64080caa9c4,14,23),(0x4da021003fece9dafe54c,14,31),(0x12a7a83adb56fabd295e,16,43),(0x1e56caf0ed2317e905e6d6,16,57),(0x11cd7626d4c968ae64ef7a,16,59),(0xb1853eaadbfd88169372c,17,19),(0x10fbb73f9994a58f267ee,17,47),(0xd67c69ef0badf864dd50,18,43),(0x3ce119276b5043c43850,20,25),(0x11ac52c12ab05df5c1b42,21,56),(0xcb2f30caf126ff65b516c,22,22),(0x3726fa0dee70b685fd38,22,43),(0x871fe31987f3be26f4796,22,54),(0xe63bf45b1f1788ff9066a,23,53),(0xdea99fefc82ab297fe4fc,24,25),(0x2a1fe7ecbd1ad3d8a0e04,24,31),(0x4e9c6d59cb62724dc3254,25,25),(0x622e730f8f9182ad1787c,25,29),(0x388e69314f9d2c3ad93a0,25,33),(0x38043e031ad6efdf18d6,25,43),(0x4f18fcaf09fcc7828ff34,28,56),(0x8be7c44890511fbae8314,28,60),(0x9042f595e8d57c977518,30,43),(0x13938be80d314d5709bde,30,56),(0x335d0737a77038a23aad6,30,60),(0x380fad4672a8e0dd8efc,31,31),(0x2dcf74a658ca7b1c695b4,31,33),(0x45ae8627697fc4c3c5dce,31,50),(0x1d7f85ce5d522b2ab9cbc,31,53),(0x56d95589e48c47a4a1998,31,59),(0x7cb26c70e47eeec1fc10,32,43),(0xf64365cc3118693a3ef36,32,56),(0x57fe0b7ba3d4b8896670a,33,47),(0x37f3dc00d5a004362b26a,33,50),(0x1bef0411c75f02dbf418be,33,60),(0x1a291b0095afe3c91eb30,35,43),(0xb47e20609b79bf0f9302,36,38),(0x2690d55e81f4b17146841,38,47),(0x2dbc85ed69762697c697b,38,50),(0x1445d6e769ab4cde1a48e,38,55),(0x434bd76792affd7b7f155,38,56),(0xd5f8afc1cdf6cf218872,38,60),(0x1d40a429abaeb7c767df,40,43),(0x17be845321fba16efe486,40,45),(0x2faca9aaed4099a91d528,40,60),(0x743a542d18cd82a9bbd,41,43),(0x7cb4d66064e3057f9a12,41,50),(0xc8660d6b41902395c558,41,55),(0x2989197343ac8eff48595,41,56),(0x1143f9cca69acb66d8d90,41,60),(0x1218323855bfda9be37f,42,43),(0xe985fa3801315ac4c348,42,45),(0x10401dc1328fdb55fd382,42,50),(0x2f4b6e9ae3e2fdb121260,42,53),(0x10b3a57066e1352661f76,42,56),(0x2e2fcc04e7b83a9276854,42,60),(0x1d83e1beb58eaaff4d44,43,43),(0x4cfe75656ef528fe213c,43,45),(0x1038be1909114d427b501,43,47),(0xa1e4365b8cd1da1f756,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2100

namespace W113Vega13.C08.N2101
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2101.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x5ca38e8ddff624db16696,0x1020010101110,[.raw 2 0x1ff7757 26 0x12d027d36019633062b0126781d0a1232110a0e01fa0c02ac13]⟩,⟨2,0xf7f284b661625995b5184,0x1010010101120,[.raw 2 0x1df775f 6 0x12d02013702]⟩,⟨2,0x11940489aadc1ea9ae48ea,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x7cc249e8e8d082567091e,0x121101011001,[.raw 2 0x375dd7d 31 0x196347d33062b01260a216e1d0a140a12321101fa0c01fa0302ac17013502]⟩,⟨2,0x2607191af73511de2b02,0x10210101100,[.raw 2 0x3df775f 8 0x133020137020c04]⟩,⟨2,0x8f5e57e7355d9b8051a6e,0x1010210101100,[.raw 2 0x1df775f 8 0x133020c04013702]⟩,⟨2,0xfb5226268a7b9db3fbbc,0x101101011021,[.raw 2 0x375dd7d 8 0x137020304013502]⟩,⟨2,0x14559eec1aba48559b77ee,0x101101010021,[.raw 2 0x375ddfd 6 0x13702012d02]⟩,⟨2,0x1bfaa9c4a76eeda6c5088,0x101201010011,[.raw 2 0x377ddf5 8 0x137020133020c04]⟩,⟨2,0x1157578895ccd093de7600,0x1001210101100,[.raw 2 0x1f7775f 25 0x131021e35192f012b0a2402210a1f161d0212020d280c3c15]⟩,⟨2,0x6ed0653409debcf1cf624,0x1210101100,[.raw 2 0x3f7775f 26 0x138021e35192f012b0a2402210a1f161d0212020d01a00c3c15]⟩,⟨2,0xb54e3d6cdc7bdbf371216,0x1001120101100,[.raw 2 0x1f5f75f 29 0x1310201c83a643001c82f642d132b04296427281f1e1e01960d04bf15]⟩,⟨2,0x143622e4fac78143fa6e36,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x2a7fe680a586a69e00b4a,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f0202c5350d2b182a0926642301821d5a1a2818028416140e07cf15]⟩,⟨2,0x115f9312929b652188214,0x201101011011,[.raw 2 0x3f5dd75 14 0x13702030401360135012e020c08]⟩,⟨2,0x23a109d38b5076b1f657c,0x100101121000,[.raw 2 0x37dd77f 23 0x12f02053a052d012b021d021806140211040e020d0f13]⟩,⟨2,0x133bf65d334a846a2058e6,0x1100101121000,[.raw 2 0x17dd77f 30 0x12f020c0402f73a112b022601961d0a1b141a018218018c161414039013]⟩,⟨2,0x29403604c78ab3e05fdfe,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x450752cd4b2786eb98994,0x110021000110,[.raw 2 0x35fdfd7 31 0x13a020a390f37053419310a2f022b01280619021802170c1402120410321b]⟩,⟨2,0x70431996a342e7f954486,0x110021010011,[.raw 2 0x35fddf5 29 0x1c83a643001c82f642d132b04296427281f1e1e01960d04bf15013102]⟩,⟨2,0x7895ab1d7e8eb5164cc66,0x1011010020111,[.raw 2 0x1d77fd5 23 0x53a052d012b021d021806140211040e020d0f13012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2101.length) := [(0x167efab7c1a8ccabce0e62,3,38),(0x93361661a7dc654e10cd8,3,40),(0x3b9ebf7cdec74b1ad0b20,3,41),(0x2f3f66d87e17cde193998,3,42),(0x10bfba296d41c2d6030448,12,17),(0x56f787948352507a1d910,13,25),(0xc198836875a465df352,13,43),(0x9a06e1444e029268563a8,13,52),(0x168d93c1d49c23cc443bbc,14,14),(0x19dc53915833f91506d07c,14,25),(0x2bdb5c54f71f96bf22f0e,14,43),(0x4a94ffdf294d7a1e44b1a,14,50),(0x1172787c1e5c57b8724270,15,47),(0xe476ebb099f08b8080186,16,47),(0x264e06b96dba21e3634244,16,50),(0xab51aa8ca6e55347d3d78,17,25),(0x3827306a8081e5868954e6,17,47),(0x38da76280aecf499f175c,17,50),(0x42d07ab716975de4a4d28,17,55),(0x37d6a6435eb5fe581bf86,18,43),(0x62879f68607050895a4aa,18,50),(0x210dd5969ac96616a8df6,19,43),(0xe4f0866db967affaea39a,19,58),(0x1592b1f14bca4a56068c5c,20,56),(0x64a98935d6daad7d6de8,21,43),(0x2604a7dcd022bf933db266,21,56),(0x1e6cb832385b6c1fb0718,22,25),(0x5b6aacfd4e0342ca09f6ea,22,45),(0x1ea4075691f3a6c35ea6c2,22,56),(0x1450181916b5f609a49c80,24,25),(0x88882dace650a6cf240a2,24,54),(0x47c82af3633bd63ce0170,25,29),(0xe4850df22611ff1a27c2,25,43),(0x2dd067162d0e1ae722408,26,43),(0x941c596b8a87c5d6b7fc4,26,52),(0x1ef9dd5079b27f1385e620,27,58),(0x3f7b4ba284ef3cc3c57c0,28,43),(0x399fe581e5a33c734ff96,28,58),(0x23020f55fb98e6ac1eb494,29,29),(0x1616fa170f324be57b42a,29,47),(0x4d959d6581684d31d6360e,29,50),(0xdf24f94384c443f743592,29,52),(0x3d0cbbc85d4dae3f0b56ec,29,54),(0xd62a4eb07cb7d1e0b09dc,29,58),(0x2b0205bbd204051bf2280,30,43),(0x27d7ca973d133821331ef8,31,46),(0x3087f8b7cd2f86f89ced4,32,36),(0x5c04694762e205dfc2a66,32,56),(0x3d70a6915e3e004f4deb40,33,36),(0x235bd29b4ac14820496fe,33,43),(0x9459693404bf849ee983c,33,47),(0x9d1beb1d75608385e9cb4,33,55),(0x674c72dd88ecbf430fddaa,33,58),(0xdd048fae3f28bc39fcacba,36,46),(0x8db3a539cc963b6cc476,38,43),(0xab5b394c8c4970d7289f6,38,49),(0x1cccf76d14c50a9c0e83e,38,52),(0x6680fe18b8225ea1ae2f3,38,58),(0x2593f14ba7c99e85d68f,40,43),(0x1e72fdae52aa0f526091e,40,56),(0x8691b6e3d2fa3aa9fe768,40,58),(0x6210d13d533e7ce200c22,41,56),(0x188b36d7b5f3711cdbb12,41,58),(0x3720146974b8c1d54e392,42,47),(0x5588b77f4a5722c90b18d,42,50),(0xd762ae93e294a1f4db0d,42,56),(0x49d8f34d8ea146fd0ec3b,42,58),(0x14229c5b5f587b781276,43,43),(0x18c177014294a71a15ca3,51,56),(0x5fc310cf925154b87825aa,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2101 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2101

namespace W113Vega13.C08.N2103
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2103.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2721861405a472780223c2,0x1102110000,[.raw 2 0x3f5f5ff 27 0x13902233805341e31192f1e2d012b0e1f021a0211140e28033c17]⟩,⟨2,0x92d0200c658cd2459a184,0x1102111000,[.raw 2 0x3f5f57f 29 0x1390203042838053628350a322331282f022b121f02190610280e6417]⟩,⟨2,0x1a489bef2b51605646410c,0x1101211000,[.raw 2 0x3f5dd7f 33 0x139020304492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117]⟩,⟨2,0x1fafcb55618220b57e3548,0x20110101100,[.raw 2 0x3fd775f 8 0x133020138020904]⟩,⟨2,0x15e7deeb485874c87b31e4,0x1110012000111,[.raw 2 0x15f7fd5 29 0x2838053628350a322331282f022b121f02190610280e64170139020304]⟩,⟨2,0x22308d06f7733c88ed673a,0x1001210101100,[.raw 2 0x1f7775f 22 0x13102019638062b012902ac240a213c1e781d03db0f]⟩,⟨2,0x28c81bb57ccb38195e622a,0x2001110101100,[.raw 2 0x3f5775f 6 0x13102013802]⟩,⟨2,0x3566d2174de80f508fdd18,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380131012e06013002]⟩,⟨2,0x23131350bfe89ec9d2e70e,0x100101211000,[.raw 2 0x37ddd7f 32 0x12f02323903db35132b222a0f26642201aa1d01961a141802fc16280e0b9117]⟩,⟨2,0x1ee172e10b983992eec230,0x1000120111100,[.raw 2 0x1fdf55f 27 0x2838053628350a322331282f022b121f0219281806106417013002]⟩,⟨2,0x1d8ba917a25f6f9ca6609a,0x101101010021,[.raw 2 0x375ddfd 6 0x13702012d02]⟩,⟨2,0x1bf7bdfe69881cd7011ad4,0x121101010001,[.raw 2 0x375ddfd 25 0x7d387d360196337d31062b0128781d3c110a0e02ac13012d02]⟩,⟨2,0x1fd053285b74c9e00c3736,0x101101011021,[.raw 2 0x375dd7d 8 0x137020304013502]⟩,⟨2,0x14e4f305876b42c53d2704,0x100100211100,[.raw 2 0x37dfd5f 28 0x12e02643964384b34322d042a012832240a1f28192816141401c817]⟩,⟨2,0x1ddec77d802e20ebd5ceaa,0x111021000011,[.raw 2 0x357dff5 27 0x130022838053628350a322331282f022b121f0219281806106417]⟩,⟨2,0x6cff608cd2319285eb756,0x1110120100,[.raw 2 0x3f577df 36 0x7e83907cf3507b63007e82e282b02291927032603a41b1e1a068c180fe9170138020304]⟩,⟨2,0x177420d53993cac0d868da,0x1110010200111,[.raw 2 0x15f7fd5 33 0x492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea1170139020304]⟩,⟨2,0x2c99b47b2a9c910c547a4,0x10210101100,[.raw 2 0x3df775f 10 0x1330201380137013106]⟩,⟨2,0x42f160ab07eaf4638b26,0x110201010011,[.raw 2 0x35fddf5 22 0x19638062b012902ac240a213c1e781d03db0f013102]⟩,⟨2,0x2bf58595779dba8576ab6,0x1110010200101,[.raw 2 0x15f7fdd 23 0x1938193519341931192e012b012a190f01390203020106]⟩,⟨2,0x3da5a04db6e63d2ac5104,0x2110001010011,[.raw 2 0x35fddf5 6 0x13802013102]⟩,⟨2,0x48179b205b9b94ed68558,0x1011011200011,[.raw 2 0x1d75ff5 28 0x643964384b34322d042a012832240a1f28192816141401c817012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2103.length) := [(0xda42076a47991428a99ec,3,38),(0x5f7abdf975a059721c2d02,3,41),(0x313f4dfdb9c1a6c8ec5440,13,14),(0x10e5d12c4c61e9b002854,13,43),(0x1983cae4ce7d9dc8a8094a,13,56),(0x26cf92685b32d373889940,14,14),(0x45c132f3cb59179815730c,14,56),(0x3d54feee57afd9a5cc8d4,15,43),(0x3aa734fa0ac6c92cc2397c,16,31),(0x550536642b63d55d59342,16,43),(0x123d16237cb72d171c50cfe,16,46),(0x1ca28fce0885a815a85814,16,50),(0xb39ea6b87b38072a06d1f0,17,36),(0x2f6e30b9154daf13d5da84,17,56),(0x75f9c8cb6e1325c648208,18,24),(0xa38198e8d5b007534c4,18,26),(0x60fe69160cf1a90d92f278,18,46),(0x42cd8eb5f9ef9ef2b78872,18,50),(0xad5fe37cdba94e8b41f92,19,50),(0x4d1efbac057f894835df8,19,56),(0x32ccabb2d7f430c4770262,20,47),(0x100b67fe1927e1c257e2f5a,20,53),(0x2c06c9f026c1d3a299a80e,21,55),(0x75f9c8cb6e1325c648208,22,22),(0x1945cbc0967a4a9092cda0,22,26),(0x274b77c1eb5e89ba0303c,22,43),(0x52724ed5828d5d23f61b06,23,49),(0x30f5912af67ddb6e830c34,24,25),(0x41915ed53772dfdf02e7f0,24,50),(0xd25354466869a388df3cc,25,55),(0x2982d3c9dd5f0416529e6,26,43),(0xa0c4c1e06e18f5f9a226e,26,52),(0x787f18d3080a8161e0b98c,27,54),(0x62a4987acd23d9a815ed2e,27,57),(0x5c675ef63bc8f2f096db8,28,43),(0x1b90df3a46d071e88f73c,28,46),(0x290f02aa16920f0525e45e,28,57),(0x1cf4ff45808ec47b1b82e,29,43),(0x8ba9974421f6e614cfea30,29,47),(0x2bf951cf2223d75bb5c76e,29,48),(0xe1fa9023ece96a926a626,29,57),(0x2dbc90d9cdf2d80360504,31,32),(0x3300e56c5892033e10c6b8,31,33),(0x4463686da83aa4d9990096,32,55),(0x135b05448c73799be20b5f4,33,36),(0x57c4634a783a82df22104e,33,47),(0x136e17a6354f9ddb9c745c,33,56),(0x9a811cc1059c133258166,36,42),(0x1234518e8a075efb6a6d70,36,50),(0x4052439d7a773d042c6f,38,43),(0xc92c867cf55a41d7b18f2,38,47),(0x373f989388608de95a6dd,38,49),(0x2ec3e3d9dd0a056e8f722,38,52),(0x413790efa31d8f1d151b0,38,57),(0x96fcc56940f90f4b56255,40,45),(0x3f4d08953fbe850d5a7c5,40,46),(0x127d17ee3442732d5981af,40,53),(0x1618f7f7924bf951b3ae0,41,43),(0x826f17b7b0b3d73b95703,41,47),(0x96f19d8faf178d65be144,41,55),(0x6695de53bfef18b8b9a4c,41,57),(0xb4d160ec00eaed5f04671,42,46),(0x2aa769b2bb2937cb0b538f,42,53),(0x7c9267e35418a77f906df,42,57),(0x3280727ef37b0b633af21,43,46),(0x250df0835c6a50be08b426,48,52),(0x3ea58da4ba5a33164cdb86,51,51),(0x18a53f2fcc8b710129bbba,52,52),(0x25352db60aa3ee25aaf25d,52,54),(0x13b9a48e1afa13bedf227d3,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2103 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2103

namespace W113Vega13.C08.N2106
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2106.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x5a276e68394e075ba7f2,0x120101011001,[.raw 2 0x37ddd7d 25 0x373a1e331431192f012b0c1f161d0218021255130135020904]⟩,⟨2,0x603b7554a8e9d8b64074,0x101101010021,[.raw 2 0x375ddfd 6 0x13702012d02]⟩,⟨2,0x79d64afef25cfb5cf596,0x121101010001,[.raw 2 0x375ddfd 23 0x193a193619331931022b012a0126281d0a116413012d02]⟩,⟨2,0x1ee52ab0c72e1584fec4,0x101201010011,[.raw 2 0x377ddf5 23 0x137023c3a23353c332831012a3c24021d0a180a147813]⟩,⟨2,0x1ffd28d52c5c793ba11a,0x1101201011001,[.raw 2 0x177dd7d 14 0x13a013701310601370135013306]⟩,⟨2,0x1cffe512bffafcdc4350,0x100101211000,[.raw 2 0x37ddd7f 33 0x12f02323b02c535322e0d2b182a092601821d5a1a14180284161415140e07cf19]⟩,⟨2,0x98bb8766cf9992645ee0,0x1011010200111,[.raw 2 0x1d77fd5 33 0x323b02c535322e0d2b182a092601821d5a1a14180284161415140e07cf19012f02]⟩,⟨2,0xcd67c5d604205b7d78b8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x89e71dbfa8b00a2e0fc,0x1000120111100,[.raw 2 0x1fdf55f 30 0x2d3b2d3537322d2f042b5a24161f04193e181610040f120e01d219013002]⟩,⟨2,0xbc20f52dfebb90bb3334,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x9501576150e3145928be,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0xcfcfb46264fb46bb064,0x110120001111,[.raw 2 0x35dff55 18 0x1390137013306013b01370136013501320a]⟩,⟨2,0x69231c6f2d8233ee37fc,0x110101020111,[.raw 2 0x35ddfd5 31 0x193801963701af351932192e072b062a06260182210a1d141b02f717013b02]⟩,⟨2,0xc002423c0fb0c91706cc,0x1001010121100,[.raw 2 0x1f7775f 24 0x13b020204019638062b012902ac240a213c1e781d03db0f]⟩,⟨2,0x422f3d250de8b08d4774,0x110121000111,[.raw 2 0x35ddfd5 25 0x19371935022b012a01263224141f0a1e0a1b0a0e6415013b02]⟩,⟨2,0x1209d08d7c59de362cb0,0x1001010120110,[.raw 2 0x1f777d7 29 0x13b01370135020208373a1e331431192f012b0c1f161d021802125513]⟩,⟨2,0x15257806aa17d3ca9362,0x2001110101100,[.raw 2 0x3f5775f 6 0x13102013802]⟩,⟨2,0x1fd60cdd5583ae012d6a,0x1011010020111,[.raw 2 0x1d77fd5 29 0x193501c82d0b2b01260a215a1d0a1a5a181414640e0a0d029317012f02]⟩,⟨2,0x48aa7897a3d907b47490,0x1110020001111,[.raw 2 0x15fff55 16 0x13902013b023701360135013301320c]⟩,⟨2,0x41b0744e7c29ade32878,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x4fdaeebeae05c71631ba,0x10210100110,[.raw 2 0x3df77d7 14 0x1370135013306013a0137013106]⟩,⟨2,0x75afbb88e29c2dd4eb60,0x110021010011,[.raw 2 0x35fddf5 29 0x643b64374b3601e13532307d2f062b01262821321f320d01fa17013102]⟩,⟨2,0xb501209ba09a843f643e,0x100101121000,[.raw 2 0x37dd77f 29 0x12f02193501c82d0b2b01260a215a1d0a1a5a181414640e0a0d029317]⟩,⟨2,0xd78ff71f9da896762932,0x1001020111000,[.raw 2 0x1f7f57f 25 0x13b0219371935022b012a01263224141f0a1e0a1b0a0e6415]⟩,⟨2,0x6c026bd2547b30dc4770,0x1001010121000,[.raw 2 0x1f7777f 31 0x13b02193801963701af351932192e072b062a06260182210a1d141b02f717]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2106.length) := [(0x1168ee0124cb87b8bc40,1,42),(0x5fe9fd07f8cf98ea77c0,3,41),(0xeb4d06eeaaa19518672,3,42),(0x16ac347410b36b3dce310,13,58),(0x37b9c8e19a6ba1b92178,14,14),(0x77e453fbdc719e47048,14,18),(0x117a7a82b723a6a2b95a8,14,19),(0xe312aadedb6598001eb0,14,25),(0x669d02b9745959a773e4,14,31),(0x2755706086fead74c90dc,15,47),(0x3b7b61dbd497258adec0,16,31),(0xaa3d9545d768bd05b606,16,50),(0x107d5e922e823f8634dd8,17,47),(0x59ac33ae4d74a6370abe,17,50),(0x2340e0a9873f3544db942,17,56),(0x340650cb86a34e01ab64,18,43),(0x661a7c212f5253d611fc,18,46),(0xbb3d8a9b070090cad8c,19,43),(0x95e34112b2c2630db484,19,46),(0x190778c8189f9a3ed854e,19,50),(0x111160dd70181169e8dc,20,43),(0x38b4d8ab614f6fbb33994,20,53),(0xdc9f9d795efe7cd72e78,21,29),(0x3b1952709b921abbf2a,21,43),(0x148fcbfa440217cc6538,21,49),(0xe4402c09556fba7e184e,21,54),(0x15ae3e6c68f57ef9d42c,22,22),(0x1e8429ac19e83901b7c,22,26),(0x66fa1e794e6669258fa2,22,39),(0x7b46cdaae490af4a9c6,22,43),(0x269bf30405fb95c3c620,22,45),(0x32465a2cfc0f3f9d7fdd6,22,53),(0x36339c0f0665bd70926e,22,59),(0x303fab7241c8f367fb66,23,53),(0x284cd162c4ee25a1a1b1c,23,59),(0xc4d10a4fffd8f0e9069c,25,29),(0x1db3fa538df65d57765e0,25,49),(0xb2b6b29c98e8ad309f2,25,55),(0x14b425f6ced9bf7a35742,25,59),(0x8374bf9ddd7c850d9ffa,27,53),(0x1edbe3c0d853b174427de,27,54),(0x10e4bc4094146c53acf1c,29,29),(0x64d547bad574b59570e0,29,31),(0x13846a2a89333547a986,29,43),(0x5e031837bdf332ed530c,29,54),(0x1881a6b49f6591ebb740e,29,58),(0xba349ada4050667d7e8,31,46),(0x98023e4d78672763dca6,31,53),(0x504a62263fb18133e51a,31,54),(0xd961d52d186056aa0796,31,56),(0x6a9969051f9338e964d6,31,58),(0x434af0e4872b722437774,32,36),(0x58dbb0cc105863b9bcfc,33,56),(0xb059f528c98d8be26e26,35,43),(0x46ef283ec03f508b2d5a,38,49),(0x3598ddb212234ebad0b,38,50),(0xf8d69760bbc5ec2540f,38,54),(0x7cc230b4eac8d395a46,38,58),(0x45457ca12c47c913a02f,41,55),(0x24254d909084d37b61f4,42,45),(0x2b47fe26fe1d2dba5fb9,42,50),(0x369106d91a30a9f36ee3,43,52),(0x4586a372054b2e18acb7,43,53),(0x94e523a97db4271da33,43,54),(0x4349c2476f924297608c,43,56),(0x63a3e143b448844c3c56,43,59),(0x5d8471d82f983082014f9,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2106 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2106

namespace W113Vega13.C08.N2108
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2108
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2108.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x8bee0ab56f07cd3af06,0x110021010011,[.raw 2 0x35fddf5 29 0x643c64374b3601e13532307d2f062b0126321f2818320d01fa17013102]⟩,⟨2,0xe4afa73969164a2c008,0x121101010001,[.raw 2 0x375ddfd 23 0x193a193619331931022b012a0126281d0a116413012d02]⟩,⟨2,0x1c33c336f334e479704c,0x120101011001,[.raw 2 0x37ddd7d 25 0x373a1e331431192f012b0c1f161d0218021255130135020904]⟩,⟨2,0x2a6b913287acb399a7a,0x1101201010011,[.raw 2 0x177ddf5 8 0x137020c04013302]⟩,⟨2,0x99c787c5025e0b50d06,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x36aea13395b7cee496e,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x1657e44b52fc37dc0536,0x1000120111100,[.raw 2 0x1fdf55f 30 0x193a0a393c3519323c2f032b4624141f0a194e1810100a0e01c319013002]⟩,⟨2,0x22c218eb607b9bd5d8a,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f0202c5350d2b182a0926642301821d5a1a2818028416140e07cf15]⟩,⟨2,0x635757880c6f3e1e16e,0x2001110101100,[.raw 2 0x3f5775f 6 0x13102013802]⟩,⟨2,0x51d4a800159603b40d2,0x20110101100,[.raw 2 0x3fd775f 8 0x133020138020904]⟩,⟨2,0x9739bedeb2e0b842f6c,0x1011010020111,[.raw 2 0x1d77fd5 28 0x643c7d350b2b01260a21321d0a1a5a183c14640e0a0d029317012f02]⟩,⟨2,0xfda7d18e41c9028860e,0x100101121000,[.raw 2 0x37dd77f 28 0x12f02643c7d350b2b01260a21321d0a1a5a183c14640e0a0d029317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2108.length) := [(0x2176cae1fa54db75212c,3,29),(0x21fc5800b77c04717f2,13,43),(0x20ac64937909f7467f96,13,47),(0x221a6c7a4e579a32a6a0,13,55),(0xd21b5a01b080feee934,14,14),(0x81e944d633c3fe6dd2c,14,25),(0x1619bd913d9de2c4d74,14,31),(0x10136508eea185ecd18,14,43),(0xfd15042863e91205354,14,55),(0x24c04f2daea7bd50f38c,14,57),(0x4b84b88ab7d83e4a3224,14,58),(0xa3868905a6fd785387e0,16,60),(0x663c8760ffced0dfcbc,17,25),(0x30878a4ff93e6b3f5932,17,47),(0x3aa1eafb7505238ab208,17,49),(0x2b1caf2cc063e65f2174,17,55),(0x189ae813a324bbf3abce,17,60),(0x3f931f3d6a900493a2a,18,46),(0x58cec4d07066ed74a622,18,53),(0xd1a0a34028496ad5fc0,18,60),(0x207fcd96452ca402404,19,43),(0x6f9c440a357465bb328,24,25),(0x13f987b88c80e6291bc8c,24,36),(0x633c6c85b5ee00a1578,24,49),(0x627a8ae470a52ccac52c,24,58),(0x163620e4ed31eb944a6a,24,60),(0x105f2c773dcadeb989e,25,43),(0x73872837e1eb47143ba,25,46),(0x3c9265c3738357b6490,25,50),(0x171ea214d2cd4e559f9e,25,53),(0x1c3aadd67143d508452a,25,56),(0x8a66ee07622fbd67b3c2,26,49),(0x89372c991e30db07d4,26,58),(0x525a577642ff29f26ee,27,55),(0x1c200fc6ce8b8ca64dc2,29,47),(0x421d7c6912c6439744d6,29,49),(0x26016e54bf163e42097a,29,50),(0x1729253542a36edef438,29,52),(0x593b3a7b780de29277b6,31,53),(0x30ad8349ff53790adc38,31,54),(0x15edb22adfe6227c2f40,31,55),(0xd3e2559f00d65bb0134,32,36),(0x226c6172cbacc4c28e6,32,43),(0x1d7c1f9ffd6bd7440f54,32,49),(0x146c7908f5277272d5e4,32,59),(0x17143ff019a693992aa6,33,47),(0x42cc41ebe26b6efe25b0,33,55),(0x119a237a85c6dc5a4480,33,59),(0x829cbc1f8082a977c5c,35,43),(0x16d1366fa1dabf48c8098,36,46),(0x81bec3707f51eeb63e4a,36,50),(0x1656f0228d51d7d71640,36,53),(0x361050c7d387bebb8c4e,36,60),(0x17688d45a593ee14ad0,38,47),(0x208efea63cad3614c66,38,49),(0xe4b1cfb4b5e84a6429,41,50),(0x2d8899aba65066060d3,42,53),(0x348713791fcbbba60f,43,43),(0x4c67a9adeb9eb970da1,43,44),(0x3d1494c43eff17c463,43,46),(0x3499c09dd001538227,43,47),(0x17287c224aa2d7aea72,43,48),(0xe4be61f7ed8498a4990,43,60),(0x3b63535756a76bcbd25e,45,53),(0xec18c21f3623c60b58d1,46,49),(0x8963e6231403d66ade9,46,57),(0x6b3c8ba04a4a98fe275b,46,58),(0x2b9765949bf6f8afe27,46,59),(0x1972e262a73adf2cb06d,47,56),(0xc606894b30009ce7a05e,49,53),(0x62a64d3e190a5b977972,50,54),(0x5fd89e5f72d8916c1e4e,50,56),(0x38417dcedf4767ff2f4a,50,59),(0x44cd8b764bacd50baec3,52,55),(0x12550d4d39ae75413975,53,57),(0xe68583895a4fb93176df,53,59),(0x2263d2270bb980b76258,54,54),(0x44e4ccae38bdbac7eaf2,55,55),(0x70771a31a2f2486fe116,58,60)]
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
theorem conclusion : AffineWireTree.Solves t2108 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2108

namespace W113Vega13.C08.N2110
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2110.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1c3b1bb3c3a962023c940,0x1001210101100,[.raw 2 0x1f7775f 22 0x13102019638062b012902ac240a213c1e781d03db0f]⟩,⟨2,0x460c2804f1e9d5709d5d0,0x110201011001,[.raw 2 0x35fdd7d 25 0x373a1e331431192f012b0c1f161d021802125513013c020104]⟩,⟨2,0x1b1d7f9e44073d6724f90,0x110201010011,[.raw 2 0x35fddf5 22 0x19638062b012902ac240a213c1e781d03db0f013102]⟩,⟨2,0x26e215831fbfa41df4aa0,0x2110001011011,[.raw 2 0x35fdd75 8 0x13a020104013c02]⟩,⟨2,0x1127b4e52aee07cf1f730,0x1121001010011,[.raw 2 0x177ddf5 8 0x138020904013302]⟩,⟨2,0xb4e381c3cd1724c2e700,0x2001110101100,[.raw 2 0x3f5775f 6 0x13102013802]⟩,⟨2,0x19a33519cad9caaa5c420,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1380131012e06013002]⟩,⟨2,0x1254886ba36d5ce705640,0x2110001010011,[.raw 2 0x35fddf5 6 0x13802013102]⟩,⟨2,0x614302b769891b4168a30,0x1000120111100,[.raw 2 0x1fdf55f 32 0x193c193a1e3950353232502f042b3c241e1f0a195e1812100a0d02841b013002]⟩,⟨2,0x369dd74d4eed51b344680,0x211011000011,[.raw 2 0x3d75ff5 10 0x1300201380131012e06]⟩,⟨2,0x2480994d25d410f21b4d0,0x20110101100,[.raw 2 0x3fd775f 8 0x133020138020904]⟩,⟨2,0x2aed52c97399424417260,0x1101201010001,[.raw 2 0x177ddfd 10 0x13c013a013706012702]⟩,⟨2,0x40321e9cea383753a610,0x1101201010011,[.raw 2 0x177ddf5 10 0x1380137013106013302]⟩,⟨2,0x12e7e26ea991af841b8e0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x4a21bca99e7bf24c99720,0x100101121000,[.raw 2 0x37dd77f 29 0x12f02193501c82d0b2b01260a215a1d0a1a5a181414640e0a0d029317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2110.length) := [(0x1e7edcbf16e524d7e794c0,3,16),(0x89579fa304791a8b5f900,13,58),(0x6183840c9f36a38078720,13,60),(0x3a2449311756cf72638e,14,43),(0x197c0cda62323ea202c0,14,47),(0x1624b5e7ea545cf93f6b60,14,55),(0xcd77c084d61c031cef5f0,14,57),(0x7322d2267759b30419520,14,61),(0x1446d2385716c139f4a0,15,43),(0x5a502ab1fff07bc267290,15,47),(0x3975aedc9f6844305fa80,15,61),(0x26f384968c402d4c798e,16,43),(0x100d75a596904956422e90,16,45),(0x182d723595797e70bd520,16,52),(0x14e8c5f4d73e882c0230,17,43),(0x1d577f1b63bef58351e50,17,47),(0x548785ed1d0ba773833a0,17,57),(0x6d8c882cf317ebfd19a70,17,58),(0x4c4c644919163d767ad0,18,43),(0xb55abbf5878a47867d40,21,61),(0x3283794c226e13af5e70,22,43),(0x15907bc3ac187719d1170,22,61),(0xc7fa065c1a0aa65953b80,24,49),(0x13cd2531c884d795d6a640,24,55),(0x5c40063a8ddf3f6fefa80,24,57),(0xf5ae51048ccfe52f490,24,60),(0x1c2f67c517518d3b4f520,25,25),(0x76a26f06d87e55a16e2e,26,43),(0xcf3eb29f7e7e610ebdbb0,26,47),(0xc2e66740c7707501460,26,61),(0x846adc2fe8527df11f0e0,27,47),(0xc042bc00fbec4cdb7dd40,27,54),(0x48c7a26d4d6d748726f80,29,31),(0x1db999f06bd86e6131b8a0,29,36),(0xc4e106dd2f3bfbb9832c0,29,47),(0x5370e303478a0bb0c6060,29,59),(0x284927dae14e7bea0d2f0,29,60),(0xdfe75ee87db92dd00ccd0,29,61),(0x26ed898088da896aea6d0,31,48),(0x16f621547756fd0fc744a0,31,53),(0xa256c041c35b5b635fae0,31,54),(0x19d6e8a9cbaab2f61ae300,32,36),(0x2af8ecaa842e81eb94180,32,54),(0x4d1bc15a6aeab76347320,32,61),(0x1691a6820efe13a7b873e0,33,36),(0x4e78d6a114c9c94df19e,33,43),(0x1005dfb91b2628148ed5b0,33,47),(0x7272549db0703ef2f6e90,33,57),(0xb5f41c9cc9063d79a4530,33,61),(0x832f42e04bd9f604f46cd0,36,46),(0x59f974da750c9012556b0,36,53),(0x239b54f351c89a14a2b0,38,47),(0x122278f0186a8f168f50,38,54),(0xb3acce09e0deacf3b458,38,61),(0x160f2bd660bf1eb67ea3,40,43),(0xd2157a12614addd90b8,42,43),(0xbcf683f6c0a68807a710,42,53),(0xdaf8d9cc7236edf0bf20,42,61),(0x122fa02cb85a970fe27d0,43,50),(0x1579b01211fb9de3920b5,43,57),(0x1fd651c1d179c08ea3b8,43,61),(0x166cdb4f6b144340cbea20,45,49),(0x1844a3e28e8e32e70cfa20,45,60),(0x7abfc58a32aa5885ff038,46,47),(0xa4dc5951cf8e2e2afb1c0,46,52),(0x3cd840c6a066a366c42e8,50,57),(0x326edc955c5973ac27bff8,50,60),(0x7c9690cec4ccd2bef71a8,51,54),(0x4fe54a7cec8d2382d9f28,52,52),(0x98f3da48afd689ab1f638,52,57),(0x8169f25ec91fe5c2f8930,53,58),(0x1fcb49a9f93b63ea33c28,53,59),(0x334a6e4bb473b5daedec8,54,54),(0x28380b189b9553a50caf0,55,55),(0xe02bf7c9bd3155ac51a68,56,58),(0x93946402546616384050,56,61),(0x397eb8803a793e6e13e60,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2110 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2110

namespace W113Vega13.C08.N2112
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2112.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x24bba58b735b3a14054d97ba,0x1001010110002,[.raw 2 0x1f775ff 39 0x6b93e01c83d089a3c03903904f1363b2b092809e2235a1a02ca195a105a0d10b419013b020304]⟩,⟨2,0x14a2a4c5b18ff9e4131ff7b2,0x2001100110010,[.raw 2 0x3f5f5f7 14 0x13e013701350601390136013206]⟩,⟨2,0x30e1c5a5aa6bec3ddc0ad882,0x2001100111000,[.raw 2 0x3f5f57f 28 0x13e02193a0a393c3519323c2f032b4624141f0a191010580e01c317]⟩,⟨2,0x30864bbde7bb51732eadcc2,0x1200100110100,[.raw 2 0x1fdf5df 14 0x13c0138012e0601370134012d06]⟩,⟨2,0x27c7d7083f58a9e0b9658588,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13e020130020204]⟩,⟨2,0x1dfcfa6929e8efcb415f1e22,0x1000120111100,[.raw 2 0x1fdf55f 29 0xa3d053c0f390f3519320f2f012b061f04191418021706104619013002]⟩,⟨2,0x71071425bc854ee5cab6cfe,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13e020204013002]⟩,⟨2,0xcb66ddbce7ddb988a1ca226,0x1002100111110,[.raw 2 0x1fdf557 12 0x13e0137012d020208013602]⟩,⟨2,0x2e3b02886e8fca50bc25002,0x1001200111000,[.raw 2 0x1f7f57f 40 0x13e0203903d01af3501af3201af2e092b222a01b42103861f141e018c1b01a01914185a0e0cc01b]⟩,⟨2,0x1d7d6241d6a0e60e39f0a62a,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13e02492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x32688ba7f38366e26c1d50c4,0x200100111100,[.raw 2 0x3fdf55f 21 0x12e020a3e053805360530021f02190210040e0f11]⟩,⟨2,0x677d9b1cf5d5fd4112cf2164,0x200101111000,[.raw 2 0x3fdd57f 32 0x12f02373e233d193c3739233719351430372e012b0a220a1d1a163e0e01961b]⟩,⟨2,0x58d5987d91427f47bc439aa4,0x110201000111,[.raw 2 0x35fdfd5 29 0x13b02323e143d0f34052c061f021a0c190e18041702140810020d5019]⟩,⟨2,0x16db94da0ebd62d955f22736,0x1001010210001,[.raw 2 0x1f77dfd 41 0x6b93e01c83d089a3c03903904f1363b2b092809e2235a1a02ca195a105a0d10b419013b012d012c06]⟩,⟨2,0x11497e61ee0378313a3345a4,0x100101210010,[.raw 2 0x37dddf7 27 0x1370135012f06193a193619331931022b012a012628160a116413]⟩,⟨2,0x11ddd75532494b5484c98ae0,0x1001010210011,[.raw 2 0x1f77df5 47 0x1873e283d2d3c053905375a3501af30052e072b421a36192013221002d91b013e023b023502340132012e012c020f]⟩,⟨2,0x234cbd0822585e3a8fce554,0x112011000011,[.raw 2 0x35f5ff5 8 0x13002013e020204]⟩,⟨2,0x7721147cc9eb972d14e4a86,0x101100210000,[.raw 2 0x375fdff 35 0x13e013701360135012e0a1e3a1e32282d012b141f0c1e0c190e161415081202106917]⟩,⟨2,0x309a858f9790a9bcf8f1c04,0x1001201110000,[.raw 2 0x1f7d5ff 40 0x13e01370136013501320a323e3c3d193c193b4b393c371430372e012b14273a1f2616021001c31b]⟩,⟨2,0x193ad2bde7d4e569212eab7e,0x110210001111,[.raw 2 0x35f7f55 40 0x323e3c3d193c193b4b393c371430372e012b14273a1f2616021001c31b013e01370136013501320a]⟩,⟨2,0x771c756daf44d0da19f72f4,0x1121001010011,[.raw 2 0x177ddf5 25 0xa3e053a0a38052d0a23081d021a0211060e020d1e15013302]⟩,⟨2,0x866656086a1f2d90be88a94,0x1011010020111,[.raw 2 0x1d77fd5 29 0x193501c82d0b2b01260a215a1d0a1a5a181414640e0a0d029317012f02]⟩,⟨2,0xb9a32d9f2a9ffff57736f4a,0x112011000001,[.raw 2 0x35f5ffd 12 0x13602013e0137012d020208]⟩,⟨2,0x6948af64e290ba7c98229bde,0x110201010001,[.raw 2 0x35fddfd 47 0x5d53e0ac63d0cc03b0b913a0cc03602c53504a6330ac63206eb2f592b2c2a06a02405f81d26bd1b01370131012d06]⟩,⟨2,0x9d89773dd19c62fa2da503a,0x1000210110100,[.raw 2 0x1ff75df 42 0x783d01913c053919375535019b323c2e062b0e1f261912181a10160e029d1b013e013b01370134012d0a]⟩,⟨2,0x991ee2ea4017b9aa069bf0e,0x2110001010011,[.raw 2 0x35fddf5 6 0x13802013102]⟩,⟨2,0x3829d1ccfc6087307159d22,0x2111010000011,[.raw 2 0x3577ff5 14 0x13e01390137013601350a013202]⟩,⟨2,0x523b92fa29dafb166bcf1ec,0x20110101100,[.raw 2 0x3fd775f 25 0x133020a3e053a0a38052d0a23081d021a0211060e020d1e15]⟩,⟨2,0xfd01eedb4cf862029d635e,0x1001210100110,[.raw 2 0x1f777d7 45 0x13701350131060e883e7d3d01fa3b0f853a03f43603f4337d3203f42f3e2b1b2802f22008c21f04ec1d24aa1b]⟩,⟨2,0x2a644b02f54f68eda93dcfe,0x1000210110110,[.raw 2 0x1ff75d7 38 0x3c3d053c323902a23702d4357d32322e032b50241a1f2e195a18201002d91b013e013b013406]⟩,⟨2,0xca70525e6126465cbc1a81a,0x10110200110,[.raw 2 0x3dd7fd7 35 0x1370135013306503e193b233a05371e34502f012b018223181a1c1202112c0e01a019]⟩,⟨2,0x4b54052962d638699acd10c,0x1120001010011,[.raw 2 0x17fddf5 8 0x138020133020904]⟩,⟨2,0xd406135e451bc7078e4df30,0x10210101110,[.raw 2 0x3df7757 10 0x12702013c013a013706]⟩,⟨2,0xec2bd52db01f5dc57b18bbc,0x1011210000111,[.raw 2 0x1d77fd5 23 0xf3e0a3c0535012b0a24061f041d08140a0e1913012f02]⟩,⟨2,0x18f3052232428e678056eb54,0x100200111100,[.raw 2 0x37ff55f 32 0x12e0201a03e053d053c0a3b053732364b351932012b341f121d14191c0e461b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2112.length) := [(0xb1775c22980d02ba7bb87e70,13,14),(0xac8690f5df5eee04c4ce19e0,14,14),(0x3c6aafabe393a1a15886aac8,16,26),(0x5e41d8912e2b340f4f7c9570,16,33),(0x6083ec987e018f0fc3f9b28,17,17),(0x457b68199034473e1fbdadac,17,19),(0xbb3a9d03d624fc0a005bdae,18,43),(0x2823c1b9087dbbf8a9e19826,18,56),(0xcb9dac5506198e05e441430,20,25),(0x756fa5b6548f2576489db6c,20,30),(0x2823c1b9087dbbf8a9e19826,20,53),(0x40015abb5d4c35f49f283244,22,61),(0x6aa5649c128b763fe08ce908,23,53),(0x56d2c415edd34dc2da4a2f4,24,42),(0x13ccb4720b7f70a1da9f7620,25,29),(0x337cd2bd32089c7341e513e,25,43),(0x6ef0de45b85d97d56d962caa,26,53),(0x85b6b1cf30e5edfe69de434,28,43),(0x128fa59bc96626ece343e6bc,29,29),(0xee846bc9c0bb0e088047a5c,29,31),(0xd67e13de51e0d42f34c03e4,29,33),(0x11f598871160922d86c424ce,29,42),(0x4063ec358f4d11cda0ec3840,31,32),(0x113806ec42a77e78b6d772,31,43),(0x450af954480d9d6f0231a716,31,61),(0xa5bdde21251b719df6833c,32,42),(0x3858b0800c7314ba475f2b0,33,40),(0x17267ae88f34793856eb07be,33,56),(0x3db3745c13f1918c55866336,33,58),(0x128169b3a0c175bf994df391,38,45),(0xa0baa87663279ecf4cedb29,38,46),(0x259c544fe255eec7383efafd,38,47),(0x10812186c39e387152b4846b,38,49),(0x736db3bae01b3d3b0c66b91,38,52),(0xec7a20463c42f39e9c1ea3e,38,60),(0x3a7e72e8eb7a2f8c6407032e,38,62),(0x1ae5efe97d10f45246da991,40,43),(0x16efae1395ada364d6baf23b,40,45),(0x11fb8c5c60caa567490a5484,40,52),(0x471fbf9e5a602bdfda8f05,41,43),(0x1c4a04650d79a6176ae1621f,41,47),(0xdf2d6c542aeafae8a0a7da7,41,50),(0xd2685d99701178b907b28a3,41,52),(0x637aec3a657cdc8a4e2a426,41,62),(0xbd295c341ee66331c2bd4a,42,43),(0x1c7bfef54270d7e06a59a724,42,45),(0x1ef71e3403d449f2bbbfd96a,42,47),(0x19689d6795352d839abd3fb1,42,51),(0x1562a82822eed2d36b0b31ee,42,53),(0x1a0575d71210b39798083ab4,42,54),(0x356225982c4333ceb2eba54,42,61),(0x10c778b05fb1a932b06dadbe,42,62),(0x3401ebeebeb9e71372743a,43,43),(0xacadedea2ffcb502c697cb,43,47),(0x2add555e258d076fbcb2b,43,48),(0x2a2af8d1c405f3a38cd8d44,43,56),(0x88f283e9a2eb77b910e0cfb4,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2112 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2112

namespace W113Vega13.C08.N2114
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2114.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xb76c0955614f48223499eae,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x3ca741d57fdd20d2054d346,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x1202a77c67fccc113943aca2,0x110201010001,[.raw 2 0x35fddfd 43 0x7d3d01913c01af3b029d3a01af3641356e337d3201af2f0c2b032a01a02401981d05b71b01370131012d06]⟩,⟨2,0xbdcbd8a22ed7de33826ca94,0x110021010011,[.raw 2 0x35fddf5 32 0x3c3f283e323d1435142e012b0c210c20021e081d041a1c19160d019b1b013102]⟩,⟨2,0x38a54f39798c7954a126166,0x100101211000,[.raw 2 0x37ddd7f 30 0x12f02643c04f135192b2c2a1526642301fa1d01d21a03f416140e0ed315]⟩,⟨2,0x2141a92d329233b2d3b75e,0x1011010200111,[.raw 2 0x1d77fd5 30 0x643c04f135192b2c2a1526642301fa1d01d21a03f416140e0ed315012f02]⟩,⟨2,0x82ba0327415e33cae3e85f6,0x210011001011,[.raw 2 0x3df5f75 12 0x13f02013c0138012e020908]⟩,⟨2,0x1f565f241b208788b4e558,0x1201100110100,[.raw 2 0x1f5f5df 12 0x13c0138012e020908013f02]⟩,⟨2,0x455953f8b88bfed39b9bcd8,0x1001120101100,[.raw 2 0x1f5f75f 32 0x131023c3f283e323d1435142e012b0c210c20021e081d041a1c19160d019b1b]⟩,⟨2,0x82539b58ad2f7abff3e2228,0x1001120110100,[.raw 2 0x1f5f5df 23 0x193d3235022b022a0a1d0a1b0a19321814117d13013f02]⟩,⟨2,0xb6dad57efcd048f5e844446,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x5f10b44abe6949b8f48bd20,0x1210011000011,[.raw 2 0x1df5ff5 12 0x13f013c013806012e020904]⟩,⟨2,0x7c27f1a6fb3bfb823072bba,0x10210101100,[.raw 2 0x3df775f 8 0x133020137020c04]⟩,⟨2,0x9e318cbbff41d92331eda8,0x1001100110102,[.raw 2 0x1f5f5df 29 0x2d3c0a3b0a3a05350a320a2e022b0a1d0c160214041308113219013f02]⟩,⟨2,0x158caa192170ce71f63590c,0x1101201010001,[.raw 2 0x177ddfd 10 0x13c013a013706012702]⟩,⟨2,0x598a843b2d14afaed7ab08e,0x1011010020111,[.raw 2 0x1d77fd5 29 0x193501c82d0b2b01260a215a1d0a1a5a181414640e0a0d029317012f02]⟩,⟨2,0xb48f3adbf91842e98b593c0,0x120101010001,[.raw 2 0x37dddfd 41 0x7d3d01913c01af3b029d3a01af3641356e337d3201af2f0c2b032a01a02401981d05b71b012d020904]⟩,⟨2,0x48cac73049908d05404a12a,0x101201010011,[.raw 2 0x377ddf5 37 0x1370205a33c06a03a02933506a033019632062b012801fa243c1f321701dc146e100cd919]⟩,⟨2,0x854d83f32e9437bfd2a7ea,0x1000101211100,[.raw 2 0x1fddd5f 8 0x132020130022204]⟩,⟨2,0x36fd4b07b02e0fd384509c0,0x100101121000,[.raw 2 0x37dd77f 29 0x12f02193501c82d0b2b01260a215a1d0a1a5a181414640e0a0d029317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2114.length) := [(0x2fd2b5401af8f41e1b7acc3e,13,63),(0x60e2309c65e1c0385193f20,14,19),(0x50b6a495c43519e314cb628,14,25),(0x6b780220f7c8099b34916,14,50),(0x29d49a46402f87b9c7cdf404,14,56),(0x6a180101813f39ebea887de,14,58),(0xc2355a93db6b656737982fc,14,59),(0x10024a03fa89aa62783a804,15,43),(0x97f465aa25d40b6e84e2b82,15,63),(0x14d0fc2ac0f7a641c70a90,16,43),(0x225de39e97edd63f182d3510,16,45),(0x128ac1ca1493a0feece9c98,16,46),(0x1cacc6f95d3085e14d8e5c4e,17,47),(0x1ee935d38405c4e2622092b2,17,55),(0x345b66f9d19a4ec95b30cda0,17,56),(0xe67814215f280b837244f30,18,46),(0x3e26e2b746612781245faa0,19,46),(0xa892793cf5398b97966ba2e,19,50),(0x9110eb94766217bff5fe142,19,55),(0x92b8e348194efb7ef9c66f8,20,53),(0xa89403311908383e1623e3c,20,60),(0x1ca29b8b81461de4bb0b444,21,22),(0x1be7e80e7584640184a9be0,21,54),(0x6792a537af77ae805260bb0,21,59),(0x25a62f5bffda301987a2c68,22,31),(0x11b7fd34bb5f44828d994fb6,22,54),(0x4994e03505c5d1e636f7276,23,46),(0x1868c0c7925bd3e714e96378,23,53),(0x1204193128c420a61119468,25,29),(0x155661525087facc4210fc6,25,43),(0x1b8170dd6e63488dc82ab1a,25,55),(0x815c8210820579d4edf108e,26,56),(0x17a993382e44cd5ee8eb4664,27,59),(0x587231b834af228b3e5abf2,27,63),(0x7332cf006d34d408b758e98,29,31),(0x130999982ad878ebfe0b0bda,29,54),(0x12b006be59b5d517dee0289e,29,59),(0x100b74849756221066577c5a,29,60),(0x171d7771e9fab06d04eaafa,29,62),(0x2963db8e93091289e4e4a3e,30,43),(0xf6a1bd71bf32688074840,31,43),(0x2fef15e505076c351024fd56,31,53),(0x47da5f17297dcf4595ddb8c,31,54),(0x1513f6042a5e9f86566e2800,31,63),(0x245e04f518c9ffcd986deeac,32,47),(0x23aad7b7e2644a7d2d4ae4be,32,59),(0x3d8914331db1a3cf941a81c,32,60),(0xde31c4679b27d205b41712a,33,57),(0x17906c9dbc69e6906b06e554,33,60),(0x11f53a683851e5b0a8937188,33,63),(0x17fe4e67b4e44931280c834,38,47),(0x16b12e959d1bfde116e8b68,38,49),(0xa9a1cbbaa5f20dd1227b14,38,50),(0x11841dced843e5b936ffb09,38,59),(0x7b962ce97ed41a628063718,38,60),(0x586c17ac335a92325411ff6,38,63),(0x3ef4d881e6fb875378a4a2,40,43),(0xe9c8fcc2a06d80eb431993,40,63),(0xd67a2e792c25a454ff3ea6,41,50),(0x4f05c77360a695b3d4d495e,41,55),(0x373b312a9961b4b9e06567,42,43),(0x88d160a66f094cd1e3d3d6b,42,45),(0x15338f663e1c3bd8fcba73,42,50),(0x6d598c163089698cd8d335,42,53),(0x3b7df593afbe6cd65de711,43,43),(0xcdbbfa515992dca265a24d,43,47),(0x5a8998ac24e57896dd8b56d,43,56),(0x148438cd3319f4000acb6f8,43,58),(0x3d8ff568a951f6e45a36e,43,61),(0x7392d1a0ad08afff1e900aa,46,47),(0x1de78d2bedba171ff4837fa7,52,52),(0xf1bddb21576145d015b4998,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2114 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2114

namespace W113Vega13.C08.N2115
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2115.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x1ab9fbb9163b795ea624a,0x1210010001111,[.raw 2 0x1df7f55 10 0x13902013f0130012f06]⟩,⟨2,0x12fc480fab26723a1d800,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x8c1ee1b222f5dc3bef1e,0x1200100110100,[.raw 2 0x1fdf5df 14 0x13c0138012e0601370134012d06]⟩,⟨2,0xdaa7ef2b25e4d68cb71a,0x201101110000,[.raw 2 0x3f5d5ff 10 0x13f0130012f06013902]⟩,⟨2,0x440571381aab7447e0d70,0x200101111000,[.raw 2 0x3fdd57f 10 0x12f02013f0139013006]⟩,⟨2,0x29e1e6e1a92000c6f9790,0x1001100111200,[.raw 2 0x1f5f57f 8 0x13f020304013e02]⟩,⟨2,0x27733145b6b50a28aad84,0x110011000211,[.raw 2 0x35f5ff5 8 0x13e02013f020304]⟩,⟨2,0xe68b682551f9957d8012,0x1002100110100,[.raw 2 0x1fdf5df 10 0x13f0201370134012d06]⟩,⟨2,0x7c8753a54452debd7a50,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13f020304013002]⟩,⟨2,0x3b709313173cb989bcb2c,0x110021010011,[.raw 2 0x35fddf5 25 0x143e143d1430142f142d012b0821021e08190a0d4115013102]⟩,⟨2,0x1c9b4e07a1a3498c3d11c,0x110201010001,[.raw 2 0x35fddfd 43 0x7d3d01913c01af3b029d3a01af3641356e337d3201af2f0c2b032a01a02401981d05b71b01370131012d06]⟩,⟨2,0x8d719cb7bac27f799ec4,0x110021010001,[.raw 2 0x35fddfd 41 0x3db3e03db3d02933a02f73664346432642f642d162b072628201e1e01961908e51b01370131012d06]⟩,⟨2,0x9360141036f3fc3ab724,0x20110101100,[.raw 2 0x3fd775f 8 0x133020138020904]⟩,⟨2,0x83b0f8fc98c31d5a37a2,0x2001110100100,[.raw 2 0x3f577df 10 0x13c02013a0137012d06]⟩,⟨2,0x95875a21285b59479e90,0x1001210100110,[.raw 2 0x1f777d7 27 0x13c0137012d06373a1e331431192f012b0c1f161d021802125513]⟩,⟨2,0x273760cf0295c5469eef8,0x1010010201111,[.raw 2 0x1df7f55 27 0x2932d082b032a281f28160a1528120a1002ac11013f0130012f06]⟩,⟨2,0x4b1f9f20e16db47ed0a,0x10210100110,[.raw 2 0x3df77d7 14 0x1370135013306013a0137013106]⟩,⟨2,0x947a65d94780103b085a,0x10210101100,[.raw 2 0x3df775f 8 0x133020137020c04]⟩,⟨2,0x56c38bc0cad83a49104e,0x201101010011,[.raw 2 0x3f5ddf5 21 0x13702013c013a013901360135012e012d012c0211]⟩,⟨2,0x288759dbd1fbcd7b8c9a0,0x120101010001,[.raw 2 0x37dddfd 41 0x7d3d01913c01af3b029d3a01af3641356e337d3201af2f0c2b032a01a02401981d05b71b012d020904]⟩,⟨2,0x141e072f5751020678294,0x120101010011,[.raw 2 0x37dddf5 26 0x19638062b012902ac240a213c1e781d03db0f013f0134012d06]⟩,⟨2,0x2b8fa9723d00f1fc5ed50,0x1101201010001,[.raw 2 0x177ddfd 10 0x13c013a013706012702]⟩,⟨2,0x310c0ec92335b6599042,0x100101121000,[.raw 2 0x37dd77f 29 0x12f02193501c82d0b2b01260a215a1d0a1a5a181414640e0a0d029317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2115.length) := [(0x95333c84fa28ca55de4,1,42),(0x350bc8ff26d986bffabf0,3,40),(0x129d6b034e51cf9867d10,3,41),(0x5821180212e71b080c70,13,43),(0x31b3a1a16470edf93a5f4,13,50),(0x85a6758aee2bfb098c4a6,13,55),(0x176a480606beb1e488c54,14,25),(0x174afd42013c00da8912,14,43),(0x23c3dc9fb8dcdd26aa12,14,50),(0x8cae6d4dea91426a8700e,14,55),(0x962f77860f376810748d8,14,56),(0x13ef45fe4cc3f04f12a2a4,14,58),(0x3a03ca18e1d9c74d0a32,15,43),(0x375b2736c305a63665e6,16,43),(0x8294d1f111cc7d182dfa2,16,45),(0x7fcbb14b259f79c25c05a,17,55),(0x1d6371a7b7ae9e3d4fba6,17,56),(0xb3972455cda5eb8c630,18,43),(0x6b86221e0ffadd2fbeb6,19,43),(0x38757da33f357c52e1412,19,47),(0x56c527e01759173af9a48,21,54),(0xbd3b51ca817e44bdd66c,22,53),(0x3df268f13fb286de6798,22,54),(0xa21b9ec80fead0ad200a6,23,53),(0x373b387157a0b4e0f3594,23,54),(0xac47c1add93a48337128,24,49),(0x517ad8f2ab457d651da0e,24,60),(0xb0cb79bd3b647bcaea58,25,25),(0x235be525d8adb25bc8780,25,29),(0x5fb0febcb88894558bdc,25,43),(0x3e701d16cd6a03d3d728,25,55),(0x31b3a1a16470edf93a5f4,25,59),(0x3d299d2b32eb753eb7a60,26,36),(0x6f49b211800c19614e394,26,56),(0x40a9f58d532353d237f6e,29,51),(0xac13a55beebf7d7aa6f24,29,54),(0x777e3a81c214b794dcb3e,29,59),(0xd2910b87709e792b94a2,29,60),(0x2903d04e730f0bda1730,30,43),(0x2ce96fd999b7799efb7c,31,43),(0x11bcd2f32a96a510da10a,31,45),(0x2b8077d5b31193c3e4df8,31,48),(0xa74c5e477c92732455862,31,53),(0x3739fd6f4e4c11d791b20,31,61),(0xc3d5b21194019acab4340,31,62),(0x131a98f480a68921af83f4,32,47),(0x45e912df79a02be43296a,32,59),(0x1107ceec2f12a6456ac40c,33,36),(0x3e68c31754525d987cb5a,33,47),(0x73430aced430bb521dcc,33,55),(0xaa69c2d6a063fdfe4cb36,36,62),(0x27f273f1a40f36869269,38,55),(0xb13ebede7ee45aeedef,38,60),(0x102d586f360512cd0ac8,40,43),(0x1deaae49f0a1cd6de9a2a,41,47),(0x18c2cd8078b7af36a7b13,42,53),(0xb1c5385cae61fb70bb2,42,55),(0x98835450e80045e6860,43,43),(0x13717f028ad3a5bf38d1e,43,47),(0xada1fe4464fa5db208aa,43,58),(0x450f7b8deb33405b438a6,46,50),(0x40a78dc117a18d4ed1305,46,58),(0x2e18c29a1ccaac2bc6a09,48,59),(0x500f3d74a49559e8ea3f7,51,52),(0x145c560557fdf814f13c8,54,54),(0x8e78e763174fdfa75e971,57,58),(0x64ab840c1ee4621fa6f07,63,63)]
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
theorem conclusion : AffineWireTree.Solves t2115 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2115

namespace W113Vega13.C08.N2117
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2117.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x51cff2cef4db8b5b9893c,0x121101010001,[.raw 2 0x375ddfd 24 0x7d36019633062b0128781d3c110a0e01fa0c02ac11012d02]⟩,⟨2,0x2e0b8c7caef6bafa0760,0x101201010011,[.raw 2 0x377ddf5 8 0x137020133020c04]⟩,⟨2,0x2c187a70010a5468543fc,0x101101010021,[.raw 2 0x375ddfd 6 0x13702012d02]⟩,⟨2,0x43533f697a2ff1e7785d8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x752e379d6634d2b6fff4,0x1020010100110,[.raw 2 0x1ff77d7 29 0x135020196347d33062b01280a216e1d0a143c1101fa0c01fa0302ac15]⟩,⟨2,0x1d1d5d0ff5e3767e74db8,0x110101020111,[.raw 2 0x35ddfd5 31 0x1963a01af3819351932192e072b062a06260182210a1d141b02f717013b02]⟩,⟨2,0x4024583290cd806bdfc1c,0x2001110101100,[.raw 2 0x3f5775f 6 0x13102013802]⟩,⟨2,0x4bf39e3d08eb99f4a0418,0x1001010121100,[.raw 2 0x1f7775f 24 0x13b020204019638062b012902ac240a213c1e781d03db0f]⟩,⟨2,0x21a48ff560a03f16b6a98,0x1110020001111,[.raw 2 0x15fff55 29 0x139024b3b4b3a4b3619354b32192f012b012632240a1f1e1d0a196419]⟩,⟨2,0x70a68040f39e680750a58,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x438eaeaf5e5de70e77718,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x31ff6334ba78fda9b1280,0x10210101100,[.raw 2 0x3df775f 8 0x133020137020c04]⟩,⟨2,0x4268758bd3175a3d76268,0x100101211000,[.raw 2 0x37ddd7f 30 0x12f02193b193a01fa350b2b122a08265a1d461a01c8160a110a0e05d517]⟩,⟨2,0x48bd0dcd67d096ac08154,0x1011010200111,[.raw 2 0x1d77fd5 30 0x193b193a01fa350b2b122a08265a1d461a01c8160a110a0e05d517012f02]⟩,⟨2,0x3fb5e14e0357013980034,0x110121000111,[.raw 2 0x35ddfd5 25 0x193a1938022b012a01263224141f0a1e0a1b0a0e6415013b02]⟩,⟨2,0x28c72aba7b1c1745c2920,0x110021010011,[.raw 2 0x35fddf5 27 0xf3b0f3a0a380f3619350530192f012b0821081f0c0d2d17013102]⟩,⟨2,0x102dd84163b43a3e94aec,0x110120001111,[.raw 2 0x35dff55 35 0xf3a1e390f3405310f2e012b14240a1f081d061404103717013b013a0138013601320a]⟩,⟨2,0x2797e1eb994427631bae0,0x1011010020111,[.raw 2 0x1d77fd5 29 0x193501c82d0b2b01260a215a1d0a1a5a181414640e0a0d029317012f02]⟩,⟨2,0x164e8529ab58b42b47404,0x1001010120010,[.raw 2 0x1f777f7 28 0x13b013a0138067d36019633062b012878213c110a0e01fa0c02ac11]⟩,⟨2,0x3c31231d968b9fc72227c,0x1001010121000,[.raw 2 0x1f7777f 31 0x13b0201963a01af3819351932192e072b062a06260182210a1d141b02f717]⟩,⟨2,0x22e23a4606bb2f24c27b4,0x1001020111000,[.raw 2 0x1f7f57f 25 0x13b02193a1938022b012a01263224141f0a1e0a1b0a0e6415]⟩,⟨2,0x3661937ff8810bcd5b060,0x100101121000,[.raw 2 0x37dd77f 29 0x12f02193501c82d0b2b01260a215a1d0a1a5a181414640e0a0d029317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2117.length) := [(0x11e3f2c1b2d610a00ab70,3,40),(0x57d77d12f68ef70eac270,3,41),(0xce7cd983c5d530fa0504,3,42),(0x4893ed7b5667e66fb1428,13,52),(0x283e6801230a094605d24,13,54),(0x30823f8fc8a6ee3691a8,14,14),(0xb8b9ad5578210cf577e0,14,18),(0x555badb1614901358b538,14,25),(0x1043d314674c76ef948360,14,56),(0x10a566f6200e67f1d28d0,15,47),(0x234ddb6dad7f3ece606a0,16,31),(0x77a81e064285b8c756720,16,46),(0x35d6307313400e5a60624,16,47),(0x592e57a8bcd0564a787e8,16,50),(0x9897d85c9d841bc02bdc8,17,36),(0x1525e56c4ecfbd5b2ef1f8,17,47),(0x51d86c0ef3419a55ad4c,17,55),(0xc02a096d1e8c375a5d140,17,56),(0x165e052039956099b2ae0,18,33),(0x118cd38fc60f3902b2382,18,43),(0x6071c0921b32e209e8acc,18,46),(0x325cdf62300e04aa2106c,18,50),(0x174e133418b8725557874,18,58),(0x4866f1232b5a008cf282,19,43),(0x14d82b4b4229f40aa8278,19,50),(0x3251e43ed3e44884914c,19,55),(0xf5fead90b946cb24d6d80,19,56),(0x11362accff9b1c6ade6768,20,53),(0x4cf06c4008709bff24d08,21,29),(0x1619f9cabe8de31967d94,21,59),(0x17a1429cfda79e030eb0e,22,43),(0x113d99cd0343aa0c8f27dc,22,45),(0x9f377e0fef392ddddd3cc,22,53),(0x59cefedb6a0a15b202f28,22,58),(0xa5471099cceb018a2d82c,23,59),(0x1619f9cabe8de31967d94,24,59),(0x564545b9841099e7ea9d8,25,29),(0xd957bee3bbd6d2bb2b954,25,49),(0xf9b1ad2656f7ae2e9b28,25,54),(0x101a68d324a5427351cd00,25,59),(0x53d1078dcba7927be750,26,57),(0x8be66cf9f7b6ff9c9f8e8,29,29),(0x14e679b84eb3fc6f72100,29,43),(0xa291a7a8a193fa042a8b0,29,54),(0x281504c13075eb5112a44,30,52),(0xb02b260561524044688,30,54),(0x9cd7fc494d9164c3b1014,31,54),(0xbd70bc39a1b5756f7ec10,31,56),(0x29c383cd997c9d7e90a68,31,57),(0x2d5213115dcb425424f1b8,32,36),(0x313041314e4fa3afb4130,33,47),(0x8d60f94990bd1923d67d4,33,56),(0x1e4e4e423902248b91644,35,43),(0x573d946a41881fb47658,38,49),(0xa7a31ae6c3c76d41757c,38,54),(0x5fe328e7c64c1a609700,40,58),(0x4604f47f2859cbee23a0,41,50),(0x161da070f75028a6bc182,42,50),(0x16f2cc47dde9c90b8670e,42,58),(0xaa099b8b9a0c622f5263,43,45),(0x2db9c2a745a633ad533ef,43,47),(0x299e74088a584af402cbd,43,53),(0x210069c89045a1bd31019,43,54),(0x10cb3385f1061e8aea2d3,43,56),(0x38bb666b6cd50122d6ec7,43,59),(0x54550a5a491a2fa4879fc,46,47),(0x6baab60a85f3a3c8601a0,51,51),(0x7e2edd8580fc40cb2634c,52,52),(0xb5e0a7ce903120b48ffa4,55,56),(0x22295a6c2c7da767202ee6,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2117 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2117

namespace W113Vega13.C08.N2119
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2119.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,19300,0x20110101100,[.raw 2 0x3fd775f 8 0x133020138020904]⟩,⟨2,25234,0x1101201010011,[.raw 2 0x177ddf5 8 0x137020c04013302]⟩,⟨2,41712,0x101101010021,[.raw 2 0x375ddfd 6 0x13702012d02]⟩,⟨2,0x2a678,0x121101010001,[.raw 2 0x375ddfd 28 0x193b0196367d33072b01280126781d0a143c1101fa0c02c515012d02]⟩,⟨2,31079,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,83939,0x1001210101100,[.raw 2 0x1f7775f 22 0x13102019638062b012902ac240a213c1e781d03db0f]⟩,⟨2,0x1a209,0x2001110101100,[.raw 2 0x3f5775f 6 0x13102013802]⟩,⟨2,0x4bc75,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x1c7aa,0x100101211000,[.raw 2 0x37ddd7f 26 0x12f02193a6435052b072a03261e1d141a5a160a110a0d02ac15]⟩,⟨2,37679,0x110201010011,[.raw 2 0x35fddf5 22 0x19638062b012902ac240a213c1e781d03db0f013102]⟩,⟨2,53313,0x1011010200111,[.raw 2 0x1d77fd5 26 0x193a6435052b072a03261e1d141a5a160a110a0d02ac15012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2119.length) := [(355,0,0),(995,0,1),(1024,0,2),(1052,0,3),(792,0,4),(1162,0,5),(798,0,6),(912,0,7),(959,0,8),(1024,0,9),(863,0,10),(853,0,11),(1136,0,12),(389,1,1),(1057,1,2),(917,1,3),(857,1,4),(815,1,5),(919,1,6),(965,1,7),(992,1,8),(791,1,9),(972,1,10),(962,1,11),(815,1,12),(4138,1,43),(375,2,2),(872,2,3),(1161,2,4),(953,2,5),(964,2,6),(809,2,7),(695,2,8),(987,2,9),(816,2,10),(976,2,11),(1067,2,12),(460,3,3),(1047,3,4),(833,3,5),(946,3,6),(869,3,7),(838,3,8),(886,3,9),(922,3,10),(960,3,11),(869,3,12),(0xa6f7c,3,16),(0x1786d2,3,46),(0x164911,3,53),(0x95f0c,3,57),(321,4,4),(1024,4,5),(830,4,6),(962,4,7),(1145,4,8),(867,4,9),(972,4,10),(926,4,11),(994,4,12),(398,5,5),(926,5,6),(880,5,7),(897,5,8),(801,5,9),(906,5,10),(1002,5,11),(932,5,12),(498,6,6),(940,6,7),(952,6,8),(953,6,9),(927,6,10),(1013,6,11),(958,6,12),(494,7,7),(957,7,8),(993,7,9),(1000,7,10),(808,7,11),(752,7,12),(443,8,8),(1029,8,9),(925,8,10),(788,8,11),(756,8,12),(399,9,9),(1008,9,10),(945,9,11),(754,9,12),(0x274c7,9,43),(491,10,10),(762,10,11),(734,10,12),(0x21868c,10,47),(595,11,11),(1276,11,12),(658,12,12),(0x1a3350,12,24),(0x1fa70a,12,45),(0x43c2d,12,53),(13650,13,43),(0x5bb67,13,47),(0x545d5,14,36),(0x36855,14,47),(2777,16,43),(44777,17,36),(0x23e91,17,47),(5823,18,43),(0xb6b19,18,50),(0x5817b,18,53),(36807,18,58),(5470,18,60),(0xad2cc,19,60),(12361,20,43),(11272,22,43),(0x35136,22,50),(0x42b5f,24,25),(0x22c7f,24,36),(0xa379f,24,47),(0xc57b4,24,54),(17277,24,55),(17262,24,56),(0x3f95e,24,59),(0x32dcd,25,46),(70483,25,50),(27786,25,58),(0x4e6be,26,49),(0x3ad97,29,47),(0x45dae,29,49),(0x3da6f,29,58),(0x72ef8,31,54),(0xdbe71,31,60),(99518,32,47),(0x2e6da,32,49),(0x18ebc,34,43),(0x12cd27,34,49),(17939,35,43),(0x4de201,36,46),(0x2a1131,36,50),(0x2c3e96,36,58),(0x1494ae,36,60),(13933,41,60),(5802,43,45),(5946,43,52),(53249,43,56),(30074,43,60),(58657,45,47),(0x1cafc7,45,49),(0x172f8a,45,53),(0x13f07a,46,47),(0xe672f,46,49),(0x28c41,47,53),(0x27121,47,56),(0x3551c,49,53),(0x98024,49,58),(0x4951e,50,54),(0x52341,50,55),(0x1e93c,50,57),(0x2cf5d,50,58),(0x52cbe,50,59),(0x1d9b72,53,59),(0x117faa,54,55),(99004,54,60),(0x5db25,55,58),(0x3fb4d,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20066,![2,1,2,0,-1,0,1,0,-2,-1,-4,4,2]),(387,![26,-40,39,0,-31,-29,-1,7,32,-40,17,18,-21]),(55630,![1,0,0,0,-1,-2,3,4,1,-2,-2,1,0]),(1827,![8,0,11,0,2,6,2,-15,-15,-6,-17,27,40]),(1947,![4,11,-5,0,5,-12,14,-9,10,40,-17,4,-2])]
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
theorem conclusion : AffineWireTree.Solves t2119 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2119

namespace W113Vega13.C08.N2121
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2121.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x11759ff13ad58cd4673e1de0,0x2001100111000,[.raw 2 0x3f5f57f 30 0x13d023c3c3c3955386e3532326e2f042b0128361f0a190610720e02c019]⟩,⟨2,0x10c458932b64b65224a45830,0x1002100111000,[.raw 2 0x1fdf57f 24 0x13d02323a19343730012b0a211620021b0c1a2a0e018713]⟩,⟨2,0xf4204ca61e760a2322015e0,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13d02492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0x2ab8a9cee51ad7741fb54c0,0x1000120111100,[.raw 2 0x1fdf55f 33 0x1e13901e1357d3201e12f092b042603c224321f32190298180a0f06b917013002]⟩,⟨2,0x10e12bfac420adb005d044d0,0x200100111100,[.raw 2 0x3fdf55f 21 0x12e020a3d053805360530021f02190210040e0f11]⟩,⟨2,0x798af321d75fa448c921d70,0x1001010110002,[.raw 2 0x1f775ff 38 0x1aa3d019b3c323901aa360f350f2e0b2b018c230e1a44191c100e0f0e0d02e81b013b020304]⟩,⟨2,0x2967b7630bb4a791d211a90,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13c0138012e060134020104]⟩,⟨2,0x4060f59df7c0b229dc3c320,0x1000120111110,[.raw 2 0x1fdf557 33 0x283a0f3941381932282f282d022b1e24141f0a193e180e1001b401019b1b013602]⟩,⟨2,0x112bc1dc0999b6b404d517d0,0x110201000111,[.raw 2 0x35fdfd5 33 0x13b0201d23d193a4b360f350a33322f192d022b281f181936181810220d01dc1b]⟩,⟨2,0x80772536e8faf205921f420,0x110211000111,[.raw 2 0x35f5fd5 25 0x193c193b193a1938022b012901261e1f0a1e0a0e6415013d02]⟩,⟨2,0xb6c44005d7393e5834b9b80,0x1001010210011,[.raw 2 0x1f77df5 56 0x143d0f3a0a39053605350530012b1422041a0c1902130410060d371b193d2d3b053a1e360a3405330a320f2f0a2e232d0a2304200611321b]⟩,⟨2,0x2841b668dd067efb9404440,0x1001210100110,[.raw 2 0x1f777d7 44 0xf3d0a3c193a05390a380532021f02190210040e1e1502ac3d019638019636062b01280a213c20781f02c511]⟩,⟨2,0x790387c83623626cc33f8a0,0x20110101100,[.raw 2 0x3fd775f 27 0x13302143d19380534052d0a2302200a1d041a02110a0e020d2d17]⟩,⟨2,0x15aa0cb9226fd21fde7430,0x100101211000,[.raw 2 0x37ddd7f 28 0x12f02193a6435052b062a012903261e1d141a5a160a110a0e02ac17]⟩,⟨2,0x1b861542d0d6543a1820b970,0x200101111000,[.raw 2 0x3fdd57f 33 0x12f0201823d413a6439413623355f2e052b1a1d0c160c141810720e0c0d01ff1b]⟩,⟨2,0x3d38b7b263858731578fbf0,0x110201010011,[.raw 2 0x35fddf5 22 0x19638062b012902ac240a213c1e781d03db0f013102]⟩,⟨2,0xc725364a344f442c297fa0,0x1110001020011,[.raw 2 0x15fdff5 29 0x138021e3a14340a2d0a2c012b04210620021e021d021a1418020d3719]⟩,⟨2,0x494125f3263b059c517c630,0x2111010000011,[.raw 2 0x3577ff5 14 0x13d013a0139013801360a013202]⟩,⟨2,0x29669691a798f5652edb250,0x1210101110,[.raw 2 0x3f77757 40 0x13a02030406eb3d03a93c04bf3b01963908fe3804d836019632172b052817260784246e1f0a9419]⟩,⟨2,0x9f45803a149358344ca8f0,0x2110101110,[.raw 2 0x3fd7757 28 0x13a020304048d3d02933801fa360b2b012664200a1c01dc0e04a611]⟩,⟨2,0x13fe7be02352e5c5a801d0,0x1011010020111,[.raw 2 0x1d77fd5 29 0x193501c82d0b2b01260a215a1d0a1a5a181414640e0a0d029317012f02]⟩,⟨2,0x312d881b209a3552e37ab70,0x1011010200111,[.raw 2 0x1d77fd5 28 0x193a6435052b062a012903261e1d141a5a160a110a0e02ac17012f02]⟩,⟨2,0x27593edeab188cf5f5c2720,0x1011210000111,[.raw 2 0x1d77fd5 23 0xf3d0f3c05380535012b081f041d0814080e1913012f02]⟩,⟨2,0x3114c251b2aaf33af8afa40,0x1000210110110,[.raw 2 0x1ff75d7 25 0xa3a0f380535052e0a24021f021906180f11013d013b013406]⟩,⟨2,0x230d65a64b7166f4d5ae9a0,0x111201000011,[.raw 2 0x357dff5 37 0x13d013b01300601e13901e1357d3201e12f092b042603c224321f32190298180a0f06b917]⟩,⟨2,0x280fbf5405a618603fc2930,0x100201111000,[.raw 2 0x37fd57f 23 0x12f020f3d0f3c05380535012b081f041d0814080e1913]⟩,⟨2,0x55c56a72f8c7302b125d590,0x120101010011,[.raw 2 0x37dddf5 28 0x19638062b012902ac240a213c1e781d03db0f013d0136012d020208]⟩,⟨2,0x5f4505ed02e7351f0d060d0,0x1101001210001,[.raw 2 0x177ddfd 33 0x1af3d193c1938193601af2f082b032a01fa230a130a120a116e0e01fa19012702]⟩,⟨2,0xeec78c3f28f5ec6cb78190,0x1101001210011,[.raw 2 0x177ddf5 21 0x53d05380537052f1423021a0413040e1411013302]⟩,⟨2,0xb3a35d4f77164b682e66170,0x1110001010012,[.raw 2 0x15fddf7 35 0x13802733b01af3a0191341e33028431692f0a2e0c2b101f3a1604151412081102c01b]⟩,⟨2,0xb298119fdd7addccbdce10,0x101100210000,[.raw 2 0x375fdff 50 0x13d013a01380136012e0a323902c538029334058a320dd62d162b022801962004f61f02981901aa1603e01502de1213c41b]⟩,⟨2,0x77bab57d90b61c06cc84710,0x100200111100,[.raw 2 0x37ff55f 30 0x12e0201913d0a3c0a3a0f38323641351932012b321f121d1019180e4119]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2121.length) := [(0x3e4550ba6b27508aa572b040,13,14),(0x2bbeb3d0f48800d6dfa90ea0,14,14),(0x7f94ea4070f95a2368498b0,15,57),(0x188cac37814bb4a50af4d300,16,26),(0x9d30e2aa4537f7bbc0895c0,16,31),(0x105c86d2f1d1b93c730c2a40,16,33),(0x84f46cce48f6e23c6592040,17,17),(0x240999faa3d0af45de9024a,17,43),(0x1c8b56cfd4c2d7c68b2bbe4,18,43),(0x2ca60467f75eb7732f73840,20,25),(0x3ce1c947bec2fff1df3dfe0,20,30),(0x2154c422a92edf74c63448c0,20,53),(0x174eb4f7f8d71e95b3b7940,21,43),(0x1d710a133629531fe964caa0,21,58),(0x272ad66ce6b2dfbe3fb0700,22,24),(0x22ddb7817185d61b9a3a4a0,22,26),(0x28e722e929e9effb956a5d0,22,38),(0x1287e80bd4a2247610cd15e,22,43),(0x75ccf066e7c1a94a7761ea0,25,25),(0x4e166a89b58946a934f5440,25,61),(0x653b475a99cc980dbcb06c,26,43),(0x817359a1a69d03cbd2c0b90,26,53),(0x26284a11c570a067db54bb90,27,54),(0xcaab579afccd9b15e23270,28,43),(0x26a380e77938fad9f927300,29,29),(0x81ee5413542413988bc4f40,29,32),(0x5ead59b18436b0ca8a7030,29,41),(0x26ddfcd722b0e0ff72c6120,29,42),(0x1db89e0729b0b8627be07ae,30,43),(0x71738eb9fff78eda2c038d0,30,51),(0xe79194a2ea4847097265800,31,32),(0x2867c503c6c93a1ae40452,32,43),(0xf0f9000fbb008390f43520,33,40),(0x230e2c0e0a50563032df650,33,41),(0x322e5b16fa393511218dfa,33,43),(0x100f70e55c1072b9b29e500,38,46),(0x13130dda1f1e8ca1041c3db0,38,47),(0x300935196413f04048b0478,38,51),(0x68d77ac13a95d335db68de0,38,53),(0x5fa854d513aa1b237877f50,38,54),(0x121483cf173b942326b6d60,38,58),(0x255de492199ce9a1e6e57f0,38,59),(0x6fb4443b41e569842c552a0,38,60),(0xe5a2e7dd660ca5bb768f1e0,38,61),(0x5ea3a915f035d03f16d0a1,40,43),(0x8d4bc263a514af3c350f940,40,45),(0x926a1d1e616a0ca25968e0,40,52),(0x79facf716cd70161601ce6,41,43),(0x6266b4e06a408beb47066b8,41,47),(0x4d410dfc8623750be7d6c18,41,50),(0x82b46b02e2df9d67305a018,41,52),(0x4877279bbaa2b4597efa2c8,41,58),(0x603ca2c6ad38dce68f5eb48,41,61),(0x1599b77959363fccafa0b3,42,43),(0x7b94c1b547f84b1f094d2e8,42,45),(0x9b8491f2e0af2756aed2350,42,47),(0x3bc6e985b897088b2e0df88,42,52),(0x634fde7c673a9bb6599d958,42,53),(0x6f42926a5ab9ca5c3f51e90,42,58),(0x5bc0f15d74e6af3083555a8,42,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2121 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2121

namespace W113Vega13.C08.N2123
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2123.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5163c,0x1210010001111,[.raw 2 0x1df7f55 8 0x13902013e020904]⟩,⟨2,8971,0x20110101100,[.raw 2 0x3fd775f 8 0x133020138020904]⟩,⟨2,90203,0x1001210100100,[.raw 2 0x1f777df 27 0x13c021938192f052d012b02210a1f0e1d0217081402103c033c17]⟩,⟨2,5984,0x1200100110100,[.raw 2 0x1fdf5df 14 0x13c0138012e0601370134012d06]⟩,⟨2,0x3a063,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,50304,0x100101211000,[.raw 2 0x37ddd7f 26 0x12f02193a6435052b072a03261e1d141a5a160a110a0d02ac15]⟩,⟨2,0x23a64,0x110201010011,[.raw 2 0x35fddf5 24 0x193e3238012b0129192732240a210a1f1e1d019613013102]⟩,⟨2,7136,0x1011010200111,[.raw 2 0x1d77fd5 26 0x193a6435052b072a03261e1d141a5a160a110a0d02ac15012f02]⟩,⟨2,90588,0x101101010021,[.raw 2 0x375ddfd 6 0x13702012d02]⟩,⟨2,634,0x121101010001,[.raw 2 0x375ddfd 28 0x193b0196367d33072b01280126781d0a143c1101fa0c02c515012d02]⟩,⟨2,29123,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2123.length) := [(14056,0,0),(27345,0,1),(27144,0,2),(27231,0,3),(28043,0,4),(27304,0,5),(27426,0,6),(27107,0,7),(27314,0,8),(27443,0,9),(27657,0,10),(27265,0,11),(27183,0,12),(13745,1,1),(27505,1,2),(27450,1,3),(27452,1,4),(27305,1,5),(27557,1,6),(27748,1,7),(27547,1,8),(27368,1,9),(27488,1,10),(27366,1,11),(27382,1,12),(13793,2,2),(27540,2,3),(27226,2,4),(27531,2,5),(27516,2,6),(27632,2,7),(27580,2,8),(27516,2,9),(27542,2,10),(27440,2,11),(27496,2,12),(13781,3,3),(27260,3,4),(27535,3,5),(27495,3,6),(27542,3,7),(27514,3,8),(27495,3,9),(27524,3,10),(27522,3,11),(27526,3,12),(0x13e6c5,3,15),(0x37c55,3,38),(14063,4,4),(27057,4,5),(27469,4,6),(27542,4,7),(27322,4,8),(27206,4,9),(27113,4,10),(27549,4,11),(27440,4,12),(14038,5,5),(27328,5,6),(26771,5,7),(27519,5,8),(27935,5,9),(28138,5,10),(27150,5,11),(27247,5,12),(13765,6,6),(27725,6,7),(27480,6,8),(27313,6,9),(27173,6,10),(27699,6,11),(27611,6,12),(14368,7,7),(27514,7,8),(26916,7,9),(26615,7,10),(27913,7,11),(27934,7,12),(13736,8,8),(27420,8,9),(27316,8,10),(27642,8,11),(27602,8,12),(13899,9,9),(27861,9,10),(27261,9,11),(27358,9,12),(13816,10,10),(27572,10,11),(27529,10,12),(13673,11,11),(27335,11,12),(13732,12,12),(0x39633,12,43),(5788,13,43),(43413,18,53),(36409,18,58),(0x1b601,18,62),(0x24bf5,19,50),(90973,20,43),(0x6c5ce,20,45),(0x45e3c,20,47),(0x3ce15,20,50),(60578,21,58),(90462,22,29),(0x1abbf,22,53),(0x22f9a,22,58),(0xc238a,22,62),(21456,23,45),(0x1b123,23,53),(48075,24,25),(0x4700a,24,54),(0xa1170,24,59),(0xafba1,24,60),(12899,25,43),(0x2e348,25,50),(0x30af2,25,55),(0x308f5,25,56),(0x6e801,25,57),(84987,26,53),(0x4e6e8,27,45),(0x45fb3,27,53),(0x1e957,29,29),(12617,29,43),(0x13728c,29,47),(0x74049,29,52),(0x94239,29,54),(0x155139,29,58),(0xab737,29,59),(0x55a37,31,54),(0x2901f,33,54),(0x35ca8,33,59),(14882,36,43),(0x1a7fc4,36,57),(0x6eaa2,36,58),(0x1b3e92,36,61),(11282,40,58),(40844,42,45),(6235,43,43),(0x25cfb,43,47),(51947,43,48),(87386,43,54),(52103,43,56),(17537,43,62),(0x624c8,45,51),(0x79955,45,54),(0x343be,45,60),(0x189475,46,62),(0x1b40ab,47,50),(0x9a85f,47,51),(26234,47,60),(0xbaf6d,48,50),(0x82fd9,49,56),(0x5117b,50,54),(37612,50,58),(0xa8ff4,50,60),(70086,51,52),(0x75ade,51,58),(0x109020,52,54),(0x86e64,52,58),(0x1bb5e,53,55),(0x2c187,53,58),(0x8e5e5,54,58),(35469,55,59),(0x11f4bb,56,59),(0x98b22,57,57),(0x1156bb,59,62),(0x464c3,60,61),(0x9a35b,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(910,![7,-6,-1,0,-10,27,-10,-40,-3,20,24,-10,-9]),(47,![15,19,8,0,-9,18,-16,-19,-16,3,-40,37,29])]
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
theorem conclusion : AffineWireTree.Solves t2123 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2123

namespace W113Vega13.C08.N2125
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2125.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xd3239d4c7fa1954e82,0x110101020011,[.raw 2 0x35ddff5 22 0x19638062b012902ac240a213c1e781d03db0f013f02]⟩,⟨2,0x5f32b6527a3c11189a,0x20110101100,[.raw 2 0x3fd775f 8 0x133020138020904]⟩,⟨2,0x2fc0edcafaaabb3ab0,0x1101201010011,[.raw 2 0x177ddf5 8 0x137020c04013302]⟩,⟨2,0x13fb498ed677669e64,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x23f2c4cd428efaac72,0x1200100110100,[.raw 2 0x1fdf5df 14 0x13c0138012e0601370134012d06]⟩,⟨2,0x117b5568db26a06efd0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0xcb1c91a324def8ffa,0x1001210100100,[.raw 2 0x1f777df 27 0x13c02053919381e2f052d012b02210a1f0e1d02170a1432033c17]⟩,⟨2,0x5bdee6a82a2d55be90,0x1001210101100,[.raw 2 0x1f7775f 22 0x13102019638062b012902ac240a213c1e781d03db0f]⟩,⟨2,0x7012529913e58503c0,0x110101000211,[.raw 2 0x35ddff5 6 0x13b02013f02]⟩,⟨2,0x225ad9b33302c9039e,0x1001010121100,[.raw 2 0x1f7775f 22 0x13f02019638062b012902ac240a213c1e781d03db0f]⟩,⟨2,0x7deee3dd97de8f5576,0x100101110200,[.raw 2 0x37dd5ff 14 0x137013601350132012e0a013e02]⟩,⟨2,0x7760313bfcf35cc2c,0x120101110000,[.raw 2 0x37dd5ff 27 0x4b3c323832367d3501962f022b02282820321d0a1401c815013e02]⟩,⟨2,0xe9f2aecbc0520cf1fe,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x237d20a0a6ac60d808,0x101101010021,[.raw 2 0x375ddfd 6 0x13702012d02]⟩,⟨2,0x6c03867f260662439e,0x110201010011,[.raw 2 0x35fddf5 22 0x19638062b012902ac240a213c1e781d03db0f013102]⟩,⟨2,0xfefc1de4e1741db48,0x10210101100,[.raw 2 0x3df775f 8 0x133020137020c04]⟩,⟨2,0x86d2907218ccac11e,0x1011020001111,[.raw 2 0x1d7ff55 32 0x13e02323d01963c643a4b367d3503a92f062b012664241e1f14185a0d02ac19]⟩,⟨2,0x3b2660599d06cca5ca,0x1011010001112,[.raw 2 0x1d77f57 11 0x13e02192f012b012a1907]⟩,⟨2,0x3ccb3221aea3f4028c,0x1011010020111,[.raw 2 0x1d77fd5 25 0x193f0a3e2335032b0a210e1d0e181014140e0a0d5515012f02]⟩,⟨2,0x19fac3f3c75004bbb0,0x1011010001211,[.raw 2 0x1d77f75 14 0x13e020137013601350132012e0a]⟩,⟨2,0x26e3b750bf3afc257e,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x817fb2b016173a5c0e,0x1001010111200,[.raw 2 0x1f7757f 6 0x13f02013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2125.length) := [(0xa94107232e5782bf64,14,25),(0x53cb33e05bedd8d89a,14,47),(0x8236f3530ec30980e,14,49),(0x3e8364c1256578b064,14,55),(0x38d04e4b0116be62cc8,14,57),(0x2203d6516ba46f02162,15,47),(0x755bb3db1d8e1138cc,17,25),(0x2e9f89a2734186690c0,17,56),(0x14aa6135e43b62306a6,17,60),(0x214dc2a8180200ca8,18,43),(0xf69cac478bababd5ba,18,50),(0x11eaef72ab2f89c0f68,19,50),(0x52704a376ec6c8b6e8a,20,53),(0x3e56b1483c0a2db34,21,54),(0x121a9a71f1559e57300,22,45),(0x3035d66692bcb2191a,22,50),(0x3b79aea0e52e80a09e,22,62),(0xdc7040ce8361ec3ec,23,54),(0x29eb6b9a4ad1a6aa14e,24,54),(0x1db12de6097b441907c,24,56),(0x78b49c0158084aa1f0,25,29),(0x5010322fa0acde3640,25,35),(0x6d8d423d03609cc26,25,43),(0x72b1c9088513e67e20,25,46),(0x31274d58a218d1deb4,25,52),(0xacebdbafc8ec945622,25,54),(0x15ecba592a6264278f6,25,55),(0x3d2df5f33e3bd0069c,25,63),(0x2a81b2493d5f18e8bc8,26,47),(0x1b5e5337995f6df3952,26,56),(0x26ee67ef094a3fb19b4,27,54),(0x5180a8825c48d12cb0,29,29),(0x1a33146622844ce4240,29,52),(0x1c97ece457a0181d70,29,58),(0x15ef8682baf8b1d872,30,47),(0x191ea5554cc2fb24d0,31,52),(0x5d8fbaf061f11fa6260,32,36),(0x2afa91be4bf501fd48c,33,47),(0x11e5980722e94b4b846,33,52),(0x9da5514fab294002e6,34,43),(0x6a3a8e37a204c75036,35,43),(0x1071c7ae932144e6604,36,50),(0x41fcebc8f7eb7e1d53,38,47),(0x14c03dc2a63745e5bd,41,47),(0x2797b5ed77fb253f24,42,47),(0x3073a4f963d7b2b86c,43,45),(0x46a97ffa8eda33829,43,47),(0x3070416e181fd7b7ac,43,48),(0x304c8c1de78bc4f53d,43,49),(0x1560b12350066c7d7,43,52),(0xe9a02e4582a767b29,43,54),(0x73a5a5a227257723f3,43,56),(0x83a4c67be2dd12c7a,43,57),(0x220e51739b29a1767e,43,63),(0x23bae26abe194bc599c,45,59),(0x69ad37b72f8c3e6fe82,46,49),(0x2053cf57aeead1a15f8,46,56),(0x1300a6541c42410ddc04,49,63),(0xaf299c2fd67cf08b0e,50,53),(0x2c39714db78a50887b4,50,54),(0x1a25ca6441427bfa853,50,60),(0xef62a476d3c75b00ff,52,52),(0x13ef10b9657de51b7fc,53,59),(0xd5c7530215f15214ea,54,54),(0xb20b92694034af62a1,54,58),(0x15eb74bbb9b149fd53,55,63),(0xf28735f8148a19303d,56,57),(0x11ebc76954cb1c03b50,57,57),(0x578e5087978b4feaee0,59,59),(0x22c2bcfb9d928ae1bce,60,63)]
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
theorem conclusion : AffineWireTree.Solves t2125 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2125

namespace W113Vega13.C08.N2126
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2126.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x100360f76ee2b2e9f1b5108,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x575e15568ebc858a8665ba,0x111021000011,[.raw 2 0x357dff5 33 0x1300201e13901e1357d3201e12f092b042603c224321f32190298180a0f06b917]⟩,⟨2,0x80727663bdd3d353a119e2,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0xd953748e1dd6bb5a420876,0x110201010001,[.raw 2 0x35fddfd 15 0x193f012b0126190701370131012d06]⟩,⟨2,0x3e4a21a51f458541e1eb12,0x100100211100,[.raw 2 0x37dfd5f 32 0x12e023c3f1e38413605350532372d01280c1c30190216201524140c1201cd1b]⟩,⟨2,0xfd957a1afc62abe7a146c,0x2110001010011,[.raw 2 0x35fddf5 6 0x13802013102]⟩,⟨2,0xf38e9fdd8ddf6e4cb14720,0x110201000011,[.raw 2 0x35fdff5 26 0x13f02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0xbf0f9abdc26dbfedfba73e,0x110101001012,[.raw 2 0x35ddf77 25 0x13f02030402ac3c192b072a0d2602ac2301821a3c0e04f10f]⟩,⟨2,0x11b66b1b47d790ca233e620,0x1000120111100,[.raw 2 0x1fdf55f 33 0x1e13901e1357d3201e12f092b042603c224321f32190298180a0f06b917013002]⟩,⟨2,0xe6f5550536aa470db5197e,0x1110001020011,[.raw 2 0x15fdff5 29 0x13802193a0f340a300a2d0a2c012b04210620021e021d021a16183719]⟩,⟨2,0x726cb4d258021508904bdc,0x1200101110000,[.raw 2 0x1fdd5ff 14 0x13c0138012f06013e0130012e06]⟩,⟨2,0x4a47bd06dc531b026b466,0x1000102111100,[.raw 2 0x1fdf55f 6 0x13202013002]⟩,⟨2,0xac9fdbec48de97fdfcce6c,0x100201111000,[.raw 2 0x37fd57f 30 0x12f0203db3f152b012a0a210a1d01c8180a1701d2140a1001d20e048d15]⟩,⟨2,0xcf335b81e14943993291e,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013e02]⟩,⟨2,0x2af981835a8405889ab222,0x100100111200,[.raw 2 0x37df57f 14 0x12e02013e01370136013501320a]⟩,⟨2,0x5622529f12c55222651920,0x100101211000,[.raw 2 0x37ddd7f 28 0x12f02193a6435052b062a012903261e1d141a5a160a110a0e02ac17]⟩,⟨2,0x7ff4f0bef30d8d8f39107e,0x1001010110102,[.raw 2 0x1f775df 25 0x2ac3c192b072a0d2602ac2301821a3c0e04f10f013f020304]⟩,⟨2,0x2647d5b837444bf0a46c18,0x1001010111102,[.raw 2 0x1f7755f 41 0x3db3907cf3403f4320af831192e01862b282a01284e26078423099c1a01c81601be1121fe1b013f02]⟩,⟨2,0x69303bad31292fc603b11e,0x1110001010012,[.raw 2 0x15fddf7 35 0x13802733b01af3a0191340a33029831692f0a2e0c2b0820101f3a160415141202c01b]⟩,⟨2,0x17e2e3319b3621e2eab232,0x111021000001,[.raw 2 0x357dffd 34 0x136020f39193801823728351932282f01822d022b1e24141f0a193e180e10019b1b]⟩,⟨2,0x4a24863328eb0dcc5a1ae8,0x1021010001111,[.raw 2 0x1f77f55 27 0x13e024b3c323832367d3501962f022b02282820321d0a1401c815]⟩,⟨2,0xa81eae408e21423e9c1fe0,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13e02012f02]⟩,⟨2,0x2de8e3b8a879c100128388,0x1011010200111,[.raw 2 0x1d77fd5 28 0x193a6435052b062a012903261e1d141a5a160a110a0e02ac17012f02]⟩,⟨2,0x3804da45faf31ae537d214,0x1010210000111,[.raw 2 0x1df7fd5 21 0x283f143e1435012b3224101802140a0e2d11012c02]⟩,⟨2,0x410677b16bef290112fee4,0x1210100110,[.raw 2 0x3f777d7 23 0x13a020f3f053e14380a3405330532052e081802120f13]⟩,⟨2,0x176980f515a5f213615e6,0x110100200110,[.raw 2 0x35dffd7 32 0x13f0135012e02090801c83401af32192d012b06283c1a50190a180a1202f713]⟩,⟨2,0x5f9aa412045b8d235795a2,0x10210101100,[.raw 2 0x3df775f 8 0x133020137020c04]⟩,⟨2,0x7e56ab21f07f1383d8fe20,0x120101000011,[.raw 2 0x37ddff5 23 0x13f02193e19364b2d022b02263223141d14180a114b13]⟩,⟨2,0x671ec4904cdc96815da23e,0x120101010001,[.raw 2 0x37dddfd 15 0x193f012b01261907013e0135012c06]⟩,⟨2,0x421a2730528badf9e8331e,0x1010210100100,[.raw 2 0x1df77df 12 0x13c01380133060137020304]⟩,⟨2,0x2103cebb0a8570424466be,0x1010020101110,[.raw 2 0x1dff757 29 0x12d027d3c01963701963601962f062b01293c1f46180a0e320d02ac15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2126.length) := [(0x428651a927b0f9cd30c10a,3,41),(0xf3787fa56918e56990e7fc,13,14),(0xaf3a7f600cc3b585045752,13,62),(0x12d4c5bb719c344845a1ff8,14,14),(0x1fb7ac53afd93d878deda,15,43),(0x1dda166362391330b9e8e7c,15,45),(0xc08b19f8a673f898dd584c,16,33),(0x774d39a103c14e5c0395d0,16,46),(0xf40769f6373590598ca0c,17,17),(0xca86fe5723576465062f98,17,19),(0x442c290e69401c8c1d1920,17,24),(0x20107881ab0b8a162d23b0,17,25),(0x2d8d565d9418c4a82108bc,17,43),(0x9feaea667de9090e577b0,18,43),(0x1ab381387f39c206b323688,21,53),(0x50292d442b9cd93770d938,21,54),(0x2396a8a2bfa20eceeccfc7a,23,53),(0xbed74ab1dffbfc1bb671c4,24,24),(0xbec12562d252a9e2e38604,25,29),(0x103ae5494ca248b1aab682,25,43),(0x88fb295d1ecf6d39afe408,26,53),(0x203e5fc3b64ab8b5c6ad66c,27,52),(0x32dd50f2e84e002d71d43e0,27,54),(0x5f9aa5b86443f3d7244732,28,54),(0x352a7bf0d10f68d8842964,29,31),(0x175b0d8c51371d1ad1919e,29,40),(0x38d7df5b02ef8b99e4fb1c,29,54),(0x32f442dfbf14948d3bd94fc,29,63),(0x16133bfa1e78dc6e1d550d8,31,32),(0x9881dad0fb77d5daa4a1e8,31,52),(0x9094d24d7b76decc4e1a0,32,43),(0xc3402503d6e66ea81ddbd8,32,51),(0xa290d229b3472852c4d48,33,57),(0x2eeff22c49f314b468c6b28,33,63),(0x2df070247d7d066629e545,38,45),(0x18312cb59bad3ae824f3393,38,47),(0x77d7d9f35543f50d384042,38,49),(0x153085ca49a2bcb8d809c7,38,50),(0xae52bd7048d804698d5cd,38,58),(0x732ce3520437d8a7872d6e,38,60),(0x5c2b4934db612160727577,38,63),(0x9dd6e4928dc7d3fc65003,40,43),(0x10c6093f1fcde29b30b21a,40,45),(0x1d34a3eab4659f3e6352b3,40,46),(0x2253a85d3bd4c8d1803d35,40,52),(0x15685bae95609fd3667191,40,58),(0x6d4cba64d8431b71d271a8,40,62),(0x2af13038b37ca8e10b56,41,45),(0x4639a5790ff7df05c0c990,41,47),(0x621b08bea654adc1399a0,42,43),(0x787d7d67d4c11d5ff49c3a,42,45),(0x21f95186f5dc371d6abb92,42,47),(0x5f4f182033c984e263b172,42,50),(0x2fdeff53dde3acec8f66ac,42,53),(0x79c63916b5962a772a66ab,42,58),(0x3757696d51e0d6905dda7,43,43),(0xaa73b433a3bd14abc927b5,43,47),(0x1b00f9bf1c5265b9b46c68,43,50),(0xa657b2ddcfca47f7f5ec82,43,53),(0x2314a84461bd1063b0188a,52,52),(0x1f2a8013cf66b62f0a31594,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2126 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2126

namespace W113Vega13.C08.N2128
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2128.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x93b36c53c6a6a81be,0x120101010011,[.raw 2 0x37dddf5 31 0x5370535192f142d012b32240221021f161d0213080e020d3c190137020904]⟩,⟨2,0x879769b2e79658714,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x959c321d29c80f208,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x4e24e2ad1bc64f0b2,0x121101010001,[.raw 2 0x375ddfd 33 0x3db3703db3602c5311a2b072a0e2602ac24462104c41d461278110a9417012d02]⟩,⟨2,0x89873073b47e74fa8,0x1001210101100,[.raw 2 0x1f7775f 29 0x1310205370535192f142d012b32240221021f161d0213080e020d3c19]⟩,⟨2,0xf9dbd0e5c61f10280,0x110121000111,[.raw 2 0x35ddfd5 27 0x19320b2b012a03c2240a1f641e6e1b0a105a0e0a0d048d15013802]⟩,⟨2,0xfc1fbf2b1591bd3aa,0x1001010121100,[.raw 2 0x1f7775f 31 0x13802020405370535192f142d012b32240221021f161d0213080e020d3c19]⟩,⟨2,0xaeb209de0d6789f5e,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f02323602f7350d2b182a092601821d6e1a1418028416141107cf15]⟩,⟨2,0x129b7a26ad809348c,0x1001120101100,[.raw 2 0x1f5f75f 27 0x13102143819350530192f012b0221081f061d021b060e040d1e17]⟩,⟨2,0x8d5c4b926a094b81c,0x1011010200111,[.raw 2 0x1d77fd5 29 0x323602f7350d2b182a092601821d6e1a1418028416141107cf15012f02]⟩,⟨2,0xa6078779e6ccd3f10,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xb761d77e111e8a7c,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x3b7a5399774447fc8,0x1020010101100,[.raw 2 0x1ff775f 23 0x1370201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x38b49dde2b29002cc,0x1020010101110,[.raw 2 0x1ff7757 33 0x12d0203db3703db3602c5311a2b072a0e2602ac24462104c41d461278110a9417]⟩,⟨2,0x4148adc58dbcbd636,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1380219320b2b012a03c2240a1f641e6e1b0a105a0e0a0d048d15]⟩,⟨2,0x3929cb2903db24e1a,0x1001010121000,[.raw 2 0x1f7777f 23 0x1380219351932192e012b012914210a1d0a1b0a0e4b13]⟩,⟨2,0x51a497a2d587b4dec,0x100101121000,[.raw 2 0x37dd77f 29 0x12f02193501c82d0b2b01260a215a1d0a1a5a181414640e0a0d029317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2128.length) := [(0xf869c9671424508a4,1,18),(0x17742ed479ce81c870,1,22),(0x77a07c21c7746bb13c,3,16),(0x3fb96b75bee72f366,3,41),(0x264d548aee2147e98,3,43),(0x6a2e429fb95d47ae,11,43),(0x182134679b81a29b20,12,13),(0x3a3b4b78b086f89704,12,14),(0x22cc2ab52877c63cac,12,26),(0x44eafc0d4032a67254,12,33),(0x4c13dcb65918dfe44,12,43),(0xfc7fb0c05a2d1a5ac,14,14),(0x7b41f19c31861cb58,14,16),(0x43aa47ca45d248108,14,18),(0x299cdaf5853084890,14,19),(0xc6f2ef5fea0d1fb20,14,31),(0xa9095e2a421347e56,14,46),(0x1750ce0272eba07ec2,14,47),(0xd9197e4f347a949fc,14,56),(0x4f96acc3a50c177de,15,47),(0x8f6203be4f04c6d5c,16,31),(0x1984d0fc49a655d68c,16,46),(0x18d978d6d18d6782d4,16,50),(0x4f3b166212cf4c103c,17,36),(0x1a800fd1a911c24986,17,47),(0x6c32c7b57e28379a2,17,53),(0x1a0a399cdd7ea61b2,18,43),(0x31d80668d4d96c526,18,50),(0x3885c2d1ab4bbab64,18,53),(0x112d8758197eaebdc4,18,56),(0x1ab5633c7e9092358c,19,50),(0x427523e5132f32b1b4,20,53),(0x2b6c67f3be222b3300,20,55),(0x5fd3d5cb87d201a98,22,22),(0x373d66345473b27a,22,43),(0x2a7be853c632bda08,22,45),(0x975d56e255a1aa558,22,53),(0x3dc4fbf3500bdbc16,22,56),(0x1357df0c8f69261d40,23,54),(0xe75de6d8e270ba312,24,49),(0x1563d8a307755784f8,24,54),(0x120deb128d300d0a86,24,56),(0x95ceeb8c698db6c64,25,29),(0x16675095bc58bf1166,25,49),(0x10104383425657d94,25,56),(0x2c169262cd8cc32030,26,56),(0x6b838624a960753c0,27,49),(0x1935f297cfc8ac9088,29,29),(0x14e94fb2de6f76554,29,43),(0x55c0ef24677412498,29,51),(0x9a0c4baaa4723bee4,29,52),(0x13c26ec7355d81a094,29,54),(0x6cc8350e5b1354f92,29,55),(0x13e9f194cba83ec0fe,31,52),(0x432815a6b6432f7bac,32,36),(0xb0d8556337911e5cc,33,36),(0x291c00f8fa860a3a88,33,47),(0x58df1c334461425ae,35,43),(0x3573f71f350340590,38,47),(0x411a0d22c93e529bc,38,49),(0x2a57ab3b8913ea123,39,55),(0x36abf23f8b374c91,40,47),(0x6bd5a04078715e6d,40,56),(0x38266cbc9df1784d,41,55),(0x2e1c98aaf2c138c83,42,46),(0x132eaf04dfdbe7b84,42,56),(0x169a5f7d78d1df75,43,43),(0xbd40e3fac8f095c45,43,45),(0x2d78872bd55a07d9a,43,46),(0x34a4881fd3ce7bed0,43,52),(0x1767d02484513d187,43,56),(0x1ac5c5dac3e53d14c,46,50),(0x24b9cf5b2f6becf31c,49,53),(0x1269ca77d5e28e3cbe,50,54)]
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
theorem conclusion : AffineWireTree.Solves t2128 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2128

namespace W113Vega13.C08.N2131
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2131.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x64dc148e857c21efdb0,0x110101020011,[.raw 2 0x35ddff5 30 0x1963801962f01962d062b012902ac240a21781d3c0d03db13013a020c04]⟩,⟨2,0x3138db7033ab619ac90,0x120101010011,[.raw 2 0x37dddf5 30 0x1963801962f01962d062b012902ac240a21781d3c0d03db130137020904]⟩,⟨2,0xee625ccbc0fc9e52f0,0x1020010101110,[.raw 2 0x1ff7757 21 0x12d021938193719361931022b0226281d0a126411]⟩,⟨2,0x184d0affe7c5875150,0x121101010001,[.raw 2 0x375ddfd 21 0x1938193719361931022b0226281d0a126411012d02]⟩,⟨2,0x4964c1ef246ad4c20c0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x2621ff604e171cb94f0,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x6ae63b328f56f7cd5e0,0x1001210101100,[.raw 2 0x1f7775f 28 0x1310201963801962f01962d062b012902ac240a21781d3c0d03db13]⟩,⟨2,0x1294e52e863adb82530,0x110101000211,[.raw 2 0x35ddff5 8 0x13802013a020c04]⟩,⟨2,0x5818a9eed97323201b0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1195ecc9801e13870a0,0x1001010121100,[.raw 2 0x1f7775f 30 0x13a020c0401963801962f01962d062b012902ac240a21781d3c0d03db13]⟩,⟨2,0x3bbb43fd79c19206ad0,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013902]⟩,⟨2,0x3eecb52f73f0f663e0,0x100101211000,[.raw 2 0x37ddd7f 32 0x12f02193a01af35072b0c2a012904263c1d281a0a18018c160a110a0e03f419]⟩,⟨2,0x17efe9c12e822548660,0x100201111000,[.raw 2 0x37fd57f 21 0x12f020f390f352331012b28240e1d04140a0e2811]⟩,⟨2,0x2a23ce30d22cf7af350,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x3f50a292930f70bc520,0x1001010111200,[.raw 2 0x1f7757f 8 0x13a020c04013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2131.length) := [(0x11e34c8ad6f9e05ea880,12,14),(0x2df111cdf5cc37911660,12,17),(0x2bf35d4217fdb4dd1f20,12,24),(0x1808c0676597909c7a40,12,26),(0x20bea790d69f08173d70,12,46),(0xa81b5d738c49eef72c,13,43),(0x15e3e4a088b4f8857f0,13,47),(0xa5e04ee8bf54e303fb0,13,49),(0x8374ce9b01b5acb60b0,13,57),(0x5fd19fb4281c0243d20,14,14),(0x349b89137aa80b24d20,14,16),(0x2b41f0d544fb3e521a0,14,31),(0x94707ec7c802f0452c,14,43),(0x879812d167e74b4d1e0,14,47),(0xd6515932dc5d6dccc30,14,52),(0x1645f78b119aa2b62510,15,47),(0x580c0d9db5f3c7d7e,16,43),(0x110d00539ce68522e50,16,46),(0xbe004b3a93d038b8c0,16,50),(0x1c2f81a8ff962db6b00,16,55),(0x140a3b3d1dd258cedd10,16,57),(0x3c02003d28599993800,17,25),(0xaf9ecef1289a5838340,17,36),(0xa536e62e82c6b3f06c,17,43),(0xd025485401aaefa6d00,17,49),(0x338e97c68fa5d647780,17,53),(0x38887b1c52212830270,18,55),(0x4c001e176e5349e380,19,25),(0xf473f6b0b2bbbadff0,19,45),(0x4bdb7995023fc468ba0,19,50),(0x66bf874b4d6e9426950,19,55),(0x5228040a4c9b1b750e0,19,58),(0x14d222cab8d2ec6dc760,20,53),(0x1f8cee1c72d78d4f2f70,20,55),(0xf59349694fda239ae0,22,43),(0xbd17b386ccb4ca7f5c0,24,47),(0xcef097f195c99895830,24,49),(0x1e54719bf3a038befa40,24,54),(0x2529ca5d0c75b704a60,25,29),(0x6df6c8394b82132e350,25,44),(0x218854b9f531ac96da,26,43),(0x9ed40be2fab22f38160,29,29),(0x395cfd3d6dc424beba0,29,51),(0x2aaff8262deb3a0e190,29,54),(0xb3f0b7687d9fc6e30a0,29,55),(0x1af97e6aaf74113f250,29,56),(0x3f0bec82b48b43f9f0,31,47),(0x1ec7430b58f1275dca0,31,54),(0x68ae84880d89bc58a,32,43),(0x143437175ad02fd0c500,33,36),(0x1e00460e1af462820490,33,47),(0x181d62b6e41d34a9a40,33,55),(0x19e0ea1fc24f87f4bd0,34,50),(0x1efacced825ced4f13c,35,43),(0x131e00c55d7b5e7fead0,35,57),(0x45b8ac20e6550d1d970,36,46),(0x4cf87c07d0ffe7d69d0,36,50),(0x29bd710e440de6ed2df0,36,55),(0xaaf76656091a87a5a0,38,47),(0x7910fa901b80927d30,38,49),(0x39cfaf404c1e9873b8,40,47),(0xf035f5431a4d69c2a8,42,47),(0x109d660f92ebbc84ce,43,43),(0x24a8e738155896c0fe9,43,45),(0x8cdb64328abc2f7b55,43,46),(0xd34d9527ea57742cc6,43,52),(0x12f44ffe95debfecd9a,43,55),(0x958dc8120dbdd22fb70,45,57),(0x2010118da88045a590,46,53),(0xb76df369d608c60c580,49,53),(0x409f468793a4f217e750,49,58),(0x3f273822edad2005358,50,53),(0x121cb7fdc2baf662b670,50,54),(0x7b3ffa69c4c26b22788,52,52),(0x67eecc1155b97e611e0,54,54),(0x27f49bc0269b64b367f0,55,56),(0x1b5a93adf4d637c81b08,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2131 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2131

namespace W113Vega13.C08.N2132
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2132.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x893cd84fcae5fb09769a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x20515f1e4d64d6014920,0x111021000011,[.raw 2 0x357dff5 32 0x13002233a0a372d351432502f192d042b161f04194c180c100e0e040d01a51b]⟩,⟨2,0x1bdf0271ac0167dd9af4,0x211011000011,[.raw 2 0x3d75ff5 8 0x13002012e020c04]⟩,⟨2,0x76d9780db3ec7242d18a,0x1000120111100,[.raw 2 0x1fdf55f 32 0x233a0a372d351432502f192d042b161f04194c180c100e0e040d01a51b013002]⟩,⟨2,0x4330bcf012cab67879e0,0x1000120111110,[.raw 2 0x1fdf557 33 0x233a2d351432502f232d042b161f04194c180c100e0e040d02b60101a51b013602]⟩,⟨2,0x73d9b7d436803595c23c,0x110201010011,[.raw 2 0x35fddf5 27 0x4b3a4b354b2f062b012901962428211e1e5a1d1e0d039015013102]⟩,⟨2,0x1e23b5c4a254178a9da4,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f0202c5350d2b182a0926642301821d5a1a2818028416140e07cf15]⟩,⟨2,0x1d56342abe19f28c540a,0x100101112000,[.raw 2 0x37dd5ff 6 0x12f02013902]⟩,⟨2,0x1f6a451dcc2624089e38,0x100201111000,[.raw 2 0x37fd57f 25 0x12f02143a0f390f350f31012b061d081b08180414020e2815]⟩,⟨2,0x5b1dea9741d47f0729c6,0x120101010011,[.raw 2 0x37dddf5 29 0x4b3a4b354b2f062b012901962428211e1e5a1d1e0d0390150137020904]⟩,⟨2,0x1d018d173e2e54cf052,0x120101011001,[.raw 2 0x37ddd7d 30 0x1963a01963701963401962f062b012846213c1d3c1802c5130135020904]⟩,⟨2,0x58212447c7a3833cbc6,0x1011010200111,[.raw 2 0x1d77fd5 29 0x2c5350d2b182a0926642301821d5a1a2818028416140e07cf15012f02]⟩,⟨2,0x3ce0c43edd0c5702016e,0x1011210000111,[.raw 2 0x1d77fd5 25 0x143a0f390f350f31012b061d081b08180414020e2815012f02]⟩,⟨2,0x19863bbd3af7a3839c44,0x1021010001111,[.raw 2 0x1f77f55 34 0x13902193a01c837323601fa3503a92f082b072a06260a2001aa1d14180a1103a919]⟩,⟨2,0x58053eca1d63a1769ca,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x184dcfe9988e2d734a1a,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2132.length) := [(0x230d746a1dfc007584dc,1,40),(0x11008bfc8862b3c3a770,13,43),(0x694d34023ea1ec3612d0,13,58),(0x71becadde29a52e2da30,14,14),(0x18de79b92bbc5c5c3668,14,31),(0x69506947f9bd1d297c84,14,47),(0x1b16e6f6e0d9618fa42f8,14,57),(0x48896e284553baa52c36,14,58),(0xbf37579a4af45db146a,15,43),(0x248a6c476980f77627a,16,43),(0x19b6f8278c7151f3ce724,16,45),(0x219e409e5038515812e0,16,46),(0x219e409e5038515812e0,16,50),(0x3d5a1bbbc1b56b0273c0,16,57),(0x423be4c0d9bd387eb6c8,17,26),(0x5146635eed920896104a,17,45),(0xe0fa0fc66e85a6a2668c,17,47),(0x6f52181c9eec50d78576,17,49),(0x464bb23d6150b7fe46a2,17,50),(0x159e2fab4f3b966a8c20c,17,58),(0x63ddd2e1703b7bcab62,18,43),(0x1042fb4766ad68850e8ca,18,45),(0x10ac6aa4e2b902e5035c,19,43),(0x4a579a343e6f2131522e,19,50),(0x1712803dcef48601f8c0,20,43),(0x7ea59caf0cb42bf9668e,20,53),(0x4badb32aaf692f166e98,21,55),(0x11d7d3019c3bcd8d93a8,22,25),(0x4ec5f284b76572cd788,22,35),(0x2307439bb1fc9f8d92c4,23,53),(0x8cb80586953c6dea143c,24,24),(0xd63487ff4d2ff40c42bc,24,49),(0xf8f509625c3052298b8a,24,58),(0x3ec914ebe93c6fd907cc,25,29),(0x219e409e5038515812e0,25,49),(0x170aa403dbecb2b22f1f6,26,49),(0x15618f670fa0de51c6a,26,50),(0xb6034c16092281b49772,26,55),(0x13e0bdf4ef5c2ad4a3c4,26,57),(0xfdc57a7e67a4a76fa5b6,26,58),(0x54a64b19afbc827f0d34,29,31),(0xbe5036a0a70ffbae26ec,29,47),(0x1a4f100f454b13ed0f4f0,29,49),(0x63c6027523186bba9cf6,29,51),(0xb6886d95e3ad824594de,29,56),(0x563dcfa81020fdfeaf8,30,57),(0x7ee1de4f57d1b3bbd62,31,46),(0xf03e07d04fed73a7424,31,48),(0x4bf69ef01b67b94fbc4,31,52),(0x49d560a2cc9338393d1a,31,54),(0x84e9411fb66a90d4e1a,32,43),(0x2639364870b29ed8b28ae,32,49),(0x420028fa39d63a079f40,32,56),(0x1db63f06dfbf8fdf63416,32,58),(0x8be21abfea680f69140,33,43),(0xbb371abf73c79e9ebbfe,33,45),(0x30f3100c0e0154e20e2,33,46),(0x1627cc28774f7872d4fce,33,47),(0x4bf69ef01b67b94fbc4,33,53),(0x7e0c24de100fb8583bbb,38,47),(0x29d66ed88556cc950719,38,49),(0xb95d30f11edf009632f,38,55),(0x1aa9042bd5ffce08ef9ee,39,56),(0x136a65ef8300ad9785b,40,43),(0x43ed81cf81d5ccfa9eb,40,53),(0x20043e4f39df6aace99d,40,57),(0xa28161d55c371d6be4d,42,47),(0xd4fb7abdc39deb2289d,42,55),(0x23b8d33df584a8ffd55,43,43),(0x26217ecb38a5e99aa0c0,43,45),(0x4a2b5294cb5783a07c58,43,47),(0x1a209035ee452f6b5b67,43,50),(0x1295fe84cac8b97b0284d,46,58),(0x2c085cd4350948c103955,50,53),(0x25b8ed0eccd67d915c7c4,51,51),(0xf6b3f97543762ec3b110,53,58)]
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
theorem conclusion : AffineWireTree.Solves t2132 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2132

namespace W113Vega13.C08.N2134
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2134
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2134.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x319998251708537bac,0x120101010011,[.raw 2 0x37dddf5 30 0x1963801962f01962d062b012902ac240a21781d3c0d03db130137020904]⟩,⟨2,0x3c4864b80dfdee125c,0x1001210101100,[.raw 2 0x1f7775f 28 0x1310201963801962f01962d062b012902ac240a21781d3c0d03db13]⟩,⟨2,0x2ebf24b3adef84b6c,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x138cb0ce4d6f7d2ba8,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x27b39882b624b9dcd4,0x1100111200,[.raw 2 0x3f5f57f 25 0x13a02323505322d2f022b141f02120210280e020d500c6415]⟩,⟨2,0x1cafb22d8794b733c,0x2100111100,[.raw 2 0x3fdf55f 8 0x13a020130020c04]⟩,⟨2,0x7d1d6f7784328a074,0x1110011000211,[.raw 2 0x15f5ff5 25 0x323505322d2f022b141f02120210280e020d500c6415013a02]⟩,⟨2,0x2c00f5225817bedc74,0x100101210000,[.raw 2 0x37dddff 20 0x13902022901260a210a1f0a1a4c160a1101a50f]⟩,⟨2,0x107785833d017f214,0x110211000011,[.raw 2 0x35f5ff5 10 0x130022404013a020c04]⟩,⟨2,0x20ae0ee8336f9d07c,0x1110211000011,[.raw 2 0x15f5ff5 10 0x1300224020c06013a02]⟩,⟨2,0x1a330e287f69e9bee0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x9532fa9e56c91675c,0x110201010011,[.raw 2 0x35fddf5 28 0x1963801962f01962d062b012902ac240a21781d3c0d03db13013102]⟩,⟨2,0x813249f1ddbe715d0,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xa9230970c9f6fcd94,0x100101120000,[.raw 2 0x37dd7ff 25 0x13902053a0f2d012b0221041d06180414080e040d28031915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2134.length) := [(0xa4ade6cd5cb85089a,3,38),(0x16f48836da02337ba0,12,14),(0xb4caac1de68c566e88,12,17),(0x59e1de8c33683d65c,13,25),(0x333ba217c5c5beab0,13,43),(0x926792cb367e388558,13,49),(0xe963b890e9e0a14d0,14,18),(0x37d2507e8685deb360,14,31),(0x3f5c976993b2880a8,14,36),(0x2d3e5fff9cdd1c0850,14,56),(0x233b90eb50ca4ca18,15,43),(0x370d126fae3c17bc58,15,47),(0xf913b342afaa67d6,17,43),(0x5b9ff67a35150402c0,17,57),(0xcfc090369dfbe1b04,18,25),(0x320cfee2e7befd0b8,18,26),(0x95ab0f9a961355b6,18,43),(0x276ec284bbac51190,18,46),(0x1dc151302a2aa23f8c,18,53),(0x8acf1f2bf21527194,18,58),(0x12b1643755ea2a723c,19,57),(0x2684013951fa6b6abc,19,58),(0xc0af39c11acc226c88,20,45),(0x10f6f2ded16895e724,20,53),(0x4a4100e4bbad1b4c00,20,55),(0x6dc42f6dd5ee86377c,20,58),(0x1fa1a86b7ded50fd8,22,25),(0x4610034c45d4aa2b6,22,43),(0xb1dc85e2cf608c150,22,45),(0x2e2cab04c0c575f68,22,58),(0x1dff2a603cf49631fa,23,57),(0x85ba72ad9d6f3b3e0,24,25),(0xb570d0ec6bbce2d1a8,24,49),(0x68209ee041abac1be8,24,54),(0x7c9c0144d18d820592,24,57),(0xa0590062d4fcd6a8c,25,26),(0x126137310726c11e6c,25,29),(0x190de80f7147818a5e,25,52),(0x3887925c625141c3c,26,43),(0x611920056d01ce0820,26,49),(0x7a2ac666569f1ed94,27,47),(0x373f85d7ae4cad3b3e,27,57),(0x11c7c42ade3dd3548,28,43),(0x926690f5ee2c89a68,29,29),(0x60439537b4209c6158,29,53),(0xb781c2999077cb3264,29,54),(0xb225726479e1c2da8,29,55),(0xb0da6c91055a3349e,29,57),(0xc23384147accc7e3c4,29,58),(0x6f9e400f2a8546868,31,31),(0x3c991d8c6dac1fe318,31,47),(0x4f14250cbad14a79c,31,50),(0x454fbe93f00006a464,31,55),(0x6612ad8be7e3a41a0,31,56),(0x186c122f8cb41cba9a,31,57),(0x423c2d66b2c245e52,32,43),(0x1547eb5f39f128d5520,33,36),(0x3a50c753466be7bba,33,43),(0xc31576f4c1217aad24,33,47),(0x6879a997a2fee64870,36,46),(0x752d178c20ebad0c3,38,47),(0x7b5d6d988fdaef760,38,49),(0x212f6cd2e255a3d3,40,43),(0x2635d970a8487cf6,40,58),(0x7a2630db3a5c949e2,41,47),(0xb70f51600293a78ba,42,55),(0xc7f96b2dfa7286a,43,43),(0xe825d4bd7657a5d20,43,45),(0xeb21958b5d4a2050,43,52),(0x10f4ccaf354d44a38c,45,56),(0x291e67fb4939cec14c,49,54),(0x15fb6f3ce925b4be0fc,49,55),(0x4788fe11fa266b5e1c,53,56),(0x21351db1dd13da812e,54,58),(0x215ba60d378f92024c,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2134 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2134

namespace W113Vega13.C08.N2135
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2135.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xbc9b9a5,0x120101010011,[.raw 2 0x37dddf5 23 0x193a1935192f012b0129322414211e1d7d110137020904]⟩,⟨2,0xfe9194d,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x2ac2a72,0x1000120111100,[.raw 2 0x1fdf55f 23 0x193a0f3519320f2f022b061f041e24180a105a13013002]⟩,⟨2,0x98bdd5a,0x110201010011,[.raw 2 0x35fddf5 21 0x193a1935192f012b0129322414211e1d7d11013102]⟩,⟨2,0x1ed7630,0x1001210101100,[.raw 2 0x1f7775f 21 0x13102193a1935192f012b0129322414211e1d7d11]⟩,⟨2,0x24cb04,0x100101210000,[.raw 2 0x37dddff 20 0x13902022901260a210a1f0a1a4c160a1101a50f]⟩,⟨2,0x4481056,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f0202c5350d2b182a0926642301821d5a1a2818028416140e07cf15]⟩,⟨2,0x598a0ab,0x1011010200111,[.raw 2 0x1d77fd5 29 0x2c5350d2b182a0926642301821d5a1a2818028416140e07cf15012f02]⟩,⟨2,0x572453b,0x1011010201111,[.raw 2 0x1d77f55 20 0x22901260a210a1f0a1a4c160a1101a50f013902]⟩,⟨2,0x24ab7d2,0x1010010201111,[.raw 2 0x1df7f55 25 0x2932d082b032a281f28160a1528120a1002ac110139020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2135.length) := [(0x81082,0,0),(0x101f44,0,1),(0x1020fe,0,2),(0x101f98,0,3),(0x101efd,0,4),(0x101dfd,0,5),(0x10200b,0,6),(0x101e9b,0,7),(0x1020e6,0,8),(0x1020c5,0,9),(0x10204e,0,10),(0x102004,0,11),(0x101def,0,12),(0x80ff5,1,1),(0x101f77,1,2),(0x101f5f,1,3),(0x101fbf,1,4),(0x101fac,1,5),(0x101dff,1,6),(0x102082,1,7),(0x101f4b,1,8),(0x101de8,1,9),(0x10203b,1,10),(0x101f56,1,11),(0x2a65280f2,1,12),(0x1e306761,1,20),(0x427c23e,1,43),(0x1fe9f764,1,47),(0x2b653974,1,53),(0x17d49d4c,1,55),(0xba2b2b16,1,56),(0x8111f,2,2),(0x101f59,2,3),(0x101e7d,2,4),(0x101d9d,2,5),(0x101df3,2,6),(0x101c8d,2,7),(0x102166,2,8),(0x101f8b,2,9),(0x1021e6,2,10),(0x1021c4,2,11),(0x101b1f,2,12),(0x1924524,2,56),(0x127dab956,2,58),(0x80fb4,3,3),(0x101fae,3,4),(0x101f6c,3,5),(0x101f8f,3,6),(0x101f76,3,7),(0x101f8a,3,8),(0x101f8c,3,9),(0x101f71,3,10),(0x101f8f,3,11),(0x101f6f,3,12),(0x355b1279,3,14),(0x4519d249,3,15),(0x43e152d2,3,22),(0x2bd92212,3,26),(0x109602a9,3,31),(0x81007,4,4),(0x102196,4,5),(0x101d8c,4,6),(0x101ffc,4,7),(0x101dad,4,8),(0x101e76,4,9),(0x102079,4,10),(0x101f39,4,11),(0x101f7a,4,12),(0x80ea0,5,5),(0x102118,5,6),(0x10253e,5,7),(0x10206f,5,8),(0x101d76,5,9),(0x101c15,5,10),(0x101e85,5,11),(0x1022fc,5,12),(0x80eee,6,6),(0x101f14,6,7),(0x101e8f,6,8),(0x102208,6,9),(0x102175,6,10),(0x101fb3,6,11),(0x101bdc,6,12),(0x80f41,7,7),(0x101aef,7,8),(0x101f58,7,9),(0x101f99,7,10),(0x101d6d,7,11),(0x102258,7,12),(0x80fc5,8,8),(0x102179,8,9),(0x1021fe,8,10),(0x1020c8,8,11),(0x101c21,8,12),(0x81182,9,9),(0x101e99,9,10),(0x101fa5,9,11),(0x101ec6,9,12),(0x47e7586d,9,56),(0x80f13,10,10),(0x101ff4,10,11),(0x102093,10,12),(0x80fff,11,11),(0x101f35,11,12),(0x80f6f,12,12),(0x11e5f8b1,12,43),(0x805b0d45,12,45),(0xbd0d2f9a,12,47),(0x3fe81de,12,50),(0x3983cd0e,12,57),(0x17ffea6a,14,36),(0x6766348,14,58),(0x594bae,15,43),(0x5c66bc03,17,49),(0x4c5e4b8,17,57),(0x1fa4e5be,17,58),(0xc20847,19,43),(0x4ee7466,19,53),(0x14a8241b,20,45),(0x49a2a9,21,43),(0x1c59686,22,43),(0x13052bc4,22,55),(0x1ffbe94,24,43),(0x491f086c,24,47),(0x4fab6b90,24,49),(0x1f562b5f,24,56),(0x1449afb2,24,58),(0x13868ee,25,29),(0x418718,26,43),(0x10327146,29,31),(0x1a703b4,29,43),(0x4fd8a3a3,29,49),(0xab2ad84,29,56),(0x1bec0be5,29,57),(0x63a6875,31,52),(0x5e5870,32,43),(0xf8f645,33,43),(0x15ae2ba4,33,47),(0x1197df06,33,49),(0x252e138d,33,57),(0x66deaff,36,43),(0x3bd4e8d,36,46),(0x941a32db,36,52),(0x52873907,36,53),(0x6df7b01e,36,54),(0x7b250c66,36,55),(0x3a05916,43,53),(0x1694f1f0,45,45),(0xcfc245d0,45,56),(0x2850fc,46,47),(0x16c7f166,46,49),(0x276523f2,46,50),(0x606a4f84,46,57),(0x2274e6b8,46,58),(0x1fe361e5,47,50),(0x1f540cb,48,56),(0x16b1450e,49,50),(0xe3dc2ee4,49,53),(0x52bca3dc,49,55),(0x73557f5,50,55),(0x3ca14c7d,50,57),(0x23e84605,50,58),(0x12adf47a,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(95438,![4,7,6,0,1,27,5,-40,-21,10,2,-2,21]),(0x3af43,![14,-14,-2,0,-3,-20,33,-4,13,40,-19,1,10]),(0x82ca4,![1,0,-1,0,-1,-1,1,4,2,0,0,-2,-4]),(0x94812,![6,0,-14,0,-10,-8,15,38,16,0,0,-23,-40]),(0x2bffc,![6,0,13,0,11,-34,40,7,24,10,-31,-2,32]),(0x94ec6,![4,0,40,0,-4,-7,0,-25,26,-20,17,-14,-16]),(0x14c42f,![2,0,-15,0,-7,-9,-14,36,6,9,-4,12,-40]),(0x1c7ab0,![14,0,40,0,-10,-25,3,-31,30,1,15,12,-29])]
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
theorem conclusion : AffineWireTree.Solves t2135 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2135

namespace W113Vega13.C08.N2137
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2137
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2137.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x66221508584c761fd4,0x1200100111100,[.raw 2 0x1fdf55f 8 0x12e020c04013002]⟩,⟨2,0x278fb2f9a98710499cc,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,0x3543728883c44a949c,0x201100111000,[.raw 2 0x3f5f57f 36 0x1330132012e06782f7d2d052b01fa2402210220021f041902120210020f019a0e028419]⟩,⟨2,0x11c7c4cf69f1e84a3d8,0x1002101111000,[.raw 2 0x1fdd57f 8 0x133020132020204]⟩,⟨2,0x3dc707a957a684d718,0x200101111000,[.raw 2 0x3fdd57f 21 0x12f0214320f2e012b081402110210100e1e0c2811]⟩,⟨2,0x89de75140dbac72a68,0x1001101211000,[.raw 2 0x1f5dd7f 28 0x1330264325f2e5f2d082b062a64230220281e021a0210140e01c817]⟩,⟨2,0xb64ff56fddc59e8e50,0x112010000111,[.raw 2 0x35f7fd5 8 0x132020204013302]⟩,⟨2,0x26f755375715375cab4,0x110210000111,[.raw 2 0x35f7fd5 10 0x1320224020206013302]⟩,⟨2,0x14eb2a5f1f49e991f60,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017012f02]⟩,⟨2,0x269038ea196b707ebc0,0x1000120111100,[.raw 2 0x1fdf55f 25 0x2d2f322d022b6424021f021928180211020f120e6915013002]⟩,⟨2,0x1d22fdd846ccce8f6b8,0x1001210101100,[.raw 2 0x1f7775f 27 0x1310201962f01962d062b012a02ac240a21781d320e0a0d02c513]⟩,⟨2,0xa80ef67fd3966b85e0,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f02192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,0x1e4771dbf6b0b0411bc,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x735df606d357304e88,0x110201010011,[.raw 2 0x35fddf5 27 0x1962f01962d062b012a02ac240a21781d320e0a0d02c513013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2137.length) := [(0xd6ea78f46d8b8b69a60,1,14),(0xd866e18b73e2b47bb8,1,16),(0x4a8863e0a0cd7bfc2d70,3,12),(0x43623cb6607d273ed8,3,13),(0x4c876d0fac0949be38,3,16),(0x43623cb6607d273ed8,3,18),(0x4eab62dc124bba41d38,3,50),(0xa21e5031bb75ed2ad8,12,17),(0x5d709fb790b1580b670,12,26),(0x4487594a69afce2fb28,12,33),(0x2ffb7db15d480d5e74c,13,45),(0xda8f9cb147387efc10,13,51),(0x3646f0e1ec542153730,14,31),(0x249d649a88b66262d10,14,50),(0x5c2038049f01d6e3c8,16,43),(0x8f4f58df6de93dfbf1c,16,45),(0x13d2c1633d17287a6c,16,46),(0xd8fcea26fcc3105c154,17,45),(0x6c5894f35b97b2f1688,18,46),(0x4e7fd475d952089c4f4,18,50),(0xba5600d8e1b7445cb8,19,29),(0x4a6f80d687dca09b828,19,46),(0x5e801856d2cdefeeba,20,43),(0x85ce91d8ba4dcc016b0,20,45),(0x160fde47cb4508a3ac,22,43),(0x2956e8b2b09b6161d78,22,50),(0x3f6b10b47234a358750,24,36),(0x20e393682484474ecec,24,45),(0x6db01ee722090b0369c,24,47),(0x11cee94934b3defbffc,24,49),(0x1b66bf0c45205ba1d20,24,51),(0x5c65f4949e85372e80,25,27),(0x7e8d4926c8367c6eae,25,43),(0x60856c7a194e05cc108,25,49),(0x3fe2de23f57dc3da8d0,26,36),(0x198ee0e50e4a65430e,26,43),(0x3195b87a62ace1e0b88,26,45),(0x418c3b2ab13e9ecf80c,26,50),(0x12906d6ad5a31401c68,27,36),(0xff682b04e91bceec84,28,47),(0xc8aa62f3b3274ced08,29,29),(0x80ad529c69a1ad70398,29,35),(0x1f69b8b85e6c040f0,29,42),(0x1a1f3971966a0655358,29,45),(0xab465a393d1908a0a8,29,46),(0xe749ba51f0dffa0510,29,47),(0x17fa465a5752cec6bf8,30,36),(0xab0a1a273b7dab19e,31,43),(0x2b88edfe7c8998d3894,31,47),(0x120056a66a889aaddd0,31,48),(0x2b5c8621d100a18229c,31,50),(0x33d229e16836e6b49d8,32,36),(0x8e345abd69e01cc01c,32,46),(0xec356619670d8532848,33,36),(0x789e424ff5a7c8f17c,33,43),(0x725585b6173ec2dedc,33,45),(0x8090fdf6e3a8294566c,33,47),(0x23fa5dbad2fc2e24840,33,50),(0xde01a4e7386e1e95638,36,46),(0xa5888ec3c0210389ca,38,49),(0x1a1b9bdb655d0768ead6,39,39),(0x5f927bc8bbd99210a,39,43),(0xb9ad20f16955699ac,40,43),(0x402bf29b8c702e4c34,42,46),(0x1d9a255157af58a2e,43,43),(0x15727089a652e059b27,43,45),(0x5319514c754e2c07cc,43,47),(0xae5411e56df49deed5,43,50),(0xe2bf028b15c0759e3e2,45,50),(0x43b9bc2576eb6edd45a,46,46),(0x24d07de590d07b65600,47,47),(0x676189a965465e6c088,47,51),(0xb35198da17854247e94,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2137 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2137

namespace W113Vega13.C08.N2138
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2138.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3b62a,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x35b8f,0x200100111100,[.raw 2 0x3fdf55f 8 0x12e020130020c04]⟩,⟨2,39884,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013302]⟩,⟨2,0x25796,0x1001210101100,[.raw 2 0x1f7775f 27 0x1310201962f01962d062b012a02ac240a21781d320e0a0d02c513]⟩,⟨2,83652,0x110201010011,[.raw 2 0x35fddf5 27 0x1962f01962d062b012a02ac240a21781d320e0a0d02c513013102]⟩,⟨2,42576,0x100101211000,[.raw 2 0x37ddd7f 29 0x12f02192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,39407,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017012f02]⟩,⟨2,8927,0x1000121111100,[.raw 2 0x1fdd55f 31 0x7d2f01962d062b012602ac240a1f0a196e180a11320e04a60602ac17013202]⟩,⟨2,0x29343,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2138.length) := [(1542,0,0),(2883,0,1),(2314,0,2),(2191,0,3),(2235,0,4),(2635,0,5),(1641,0,6),(2211,0,7),(1716,0,8),(3171,0,9),(3034,0,10),(1987,0,11),(3364,0,12),(1373,1,1),(3335,1,2),(2116,1,3),(1666,1,4),(1444,1,5),(2044,1,6),(3070,1,7),(2039,1,8),(2680,1,9),(2917,1,10),(2250,1,11),(0x1866a9,1,12),(87284,1,13),(3841,1,38),(99968,1,43),(0x2ed88,1,48),(81556,1,50),(1263,2,2),(2100,2,3),(2002,2,4),(2871,2,5),(2030,2,6),(2158,2,7),(2041,2,8),(3251,2,9),(2991,2,10),(1783,2,11),(2656,2,12),(0x43dde,2,36),(1428,3,3),(2812,3,4),(2694,3,5),(2908,3,6),(1609,3,7),(2674,3,8),(2036,3,9),(1968,3,10),(3132,3,11),(0x8192f5,3,12),(54869,3,13),(0x546d1,3,14),(50426,3,25),(0x70c80,3,29),(0xeb972,3,35),(4346,3,38),(7687,3,45),(0xf31e0,3,50),(1461,4,4),(2566,4,5),(2951,4,6),(2286,4,7),(2867,4,8),(2019,4,9),(2108,4,10),(2917,4,11),(2435,4,12),(749,5,5),(3165,5,6),(2851,5,7),(3206,5,8),(1528,5,9),(2016,5,10),(2906,5,11),(2045,5,12),(1262,6,6),(1726,6,7),(3005,6,8),(1838,6,9),(1969,6,10),(2744,6,11),(1973,6,12),(0xa0f87,6,14),(29960,6,21),(0x6017c,6,22),(0x3c639,6,33),(0x368688,6,36),(3199,6,42),(0x8fea3,6,51),(2072,7,7),(2085,7,8),(2793,7,9),(2450,7,10),(1060,7,11),(512,7,12),(1700,8,8),(2163,8,9),(2181,8,10),(2093,8,11),(1073,8,12),(1310,9,9),(2966,9,10),(1896,9,11),(2983,9,12),(81450,9,45),(1561,10,10),(1581,10,11),(2671,10,12),(2022,11,11),(3401,11,12),(2632,12,12),(0x2fce0,12,49),(7,13,43),(84013,13,49),(2451,16,43),(8523,17,36),(0x77d59,17,47),(2749,17,49),(2668,18,43),(0x25a0a,21,24),(0x2d288,21,29),(0x46dbe,21,47),(99640,22,24),(46715,22,29),(14264,22,43),(0x622af,22,47),(10681,24,25),(0x3324a,24,45),(24264,25,33),(8505,25,43),(82078,25,49),(66863,29,31),(0x51151,29,36),(0x99fad,29,47),(23512,29,49),(5925,31,43),(0x1a218,31,45),(0x473e4,31,50),(48972,32,36),(50629,32,45),(37105,32,47),(0x969f3,33,36),(10127,33,43),(0x30f7b,33,45),(0x9d3b0,33,47),(0x55d61,33,48),(14904,35,43),(0x203d70,36,46),(38451,38,49),(0x1b957b,39,45),(2877,40,43),(25105,43,45),(70811,43,47),(41447,43,50),(26729,45,46),(0x1317cc,45,49),(0x55a2c,45,50),(960,45,51),(0x851c1,46,47),(0x15d08f,47,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(253,![7,6,-2,4,0,19,-1,-40,9,15,17,-14,12]),(44,![11,-1,-3,10,-5,-10,0,-14,-19,-7,-11,37,40]),(994,![12,-17,21,-1,-12,-40,4,37,2,-19,-6,14,7]),(5498,![1,0,-1,0,-1,1,0,2,1,1,1,-2,-4]),(220,![6,-2,-5,0,-13,5,-3,20,9,6,7,-20,-40]),(1688,![1,8,1,6,8,4,1,-40,-7,11,7,8,31]),(0x1a8bc,![0,2,1,-1,0,-2,0,-1,1,-4,2,2,-1]),(683,![13,2,-4,-4,-4,-16,40,3,-5,14,-2,9,-3]),(812,![40,37,34,-33,-33,-37,-40,36,-40,34,36,-36,34])]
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
theorem conclusion : AffineWireTree.Solves t2138 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2138

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve2138 : AffineWireTree.Solves t2138 goal := N2138.conclusion
theorem solve2137 : AffineWireTree.Solves t2137 goal := N2137.conclusion
theorem solve2136 : AffineWireTree.Solves t2136 goal := AffineWireTree.combine t2136 l2136 goal solve2137 solve2138
theorem solve2135 : AffineWireTree.Solves t2135 goal := N2135.conclusion
theorem solve2134 : AffineWireTree.Solves t2134 goal := N2134.conclusion
theorem solve2133 : AffineWireTree.Solves t2133 goal := AffineWireTree.combine t2133 l2133 goal solve2134 solve2135
theorem solve2132 : AffineWireTree.Solves t2132 goal := N2132.conclusion
theorem solve2131 : AffineWireTree.Solves t2131 goal := N2131.conclusion
theorem solve2130 : AffineWireTree.Solves t2130 goal := AffineWireTree.combine t2130 l2130 goal solve2131 solve2132
theorem solve2129 : AffineWireTree.Solves t2129 goal := AffineWireTree.combine t2129 l2129 goal solve2130 solve2133
theorem solve2128 : AffineWireTree.Solves t2128 goal := N2128.conclusion
theorem solve2127 : AffineWireTree.Solves t2127 goal := AffineWireTree.combine t2127 l2127 goal solve2128 solve2129
theorem solve2126 : AffineWireTree.Solves t2126 goal := N2126.conclusion
theorem solve2125 : AffineWireTree.Solves t2125 goal := N2125.conclusion
theorem solve2124 : AffineWireTree.Solves t2124 goal := AffineWireTree.combine t2124 l2124 goal solve2125 solve2126
theorem solve2123 : AffineWireTree.Solves t2123 goal := N2123.conclusion
theorem solve2122 : AffineWireTree.Solves t2122 goal := AffineWireTree.combine t2122 l2122 goal solve2123 solve2124
theorem solve2121 : AffineWireTree.Solves t2121 goal := N2121.conclusion
theorem solve2120 : AffineWireTree.Solves t2120 goal := AffineWireTree.combine t2120 l2120 goal solve2121 solve2122
theorem solve2119 : AffineWireTree.Solves t2119 goal := N2119.conclusion
theorem solve2118 : AffineWireTree.Solves t2118 goal := AffineWireTree.combine t2118 l2118 goal solve2119 solve2120
theorem solve2117 : AffineWireTree.Solves t2117 goal := N2117.conclusion
theorem solve2116 : AffineWireTree.Solves t2116 goal := AffineWireTree.combine t2116 l2116 goal solve2117 solve2118
theorem solve2115 : AffineWireTree.Solves t2115 goal := N2115.conclusion
theorem solve2114 : AffineWireTree.Solves t2114 goal := N2114.conclusion
theorem solve2113 : AffineWireTree.Solves t2113 goal := AffineWireTree.combine t2113 l2113 goal solve2114 solve2115
theorem solve2112 : AffineWireTree.Solves t2112 goal := N2112.conclusion
theorem solve2111 : AffineWireTree.Solves t2111 goal := AffineWireTree.combine t2111 l2111 goal solve2112 solve2113
theorem solve2110 : AffineWireTree.Solves t2110 goal := N2110.conclusion
theorem solve2109 : AffineWireTree.Solves t2109 goal := AffineWireTree.combine t2109 l2109 goal solve2110 solve2111
theorem solve2108 : AffineWireTree.Solves t2108 goal := N2108.conclusion
theorem solve2107 : AffineWireTree.Solves t2107 goal := AffineWireTree.combine t2107 l2107 goal solve2108 solve2109
theorem solve2106 : AffineWireTree.Solves t2106 goal := N2106.conclusion
theorem solve2105 : AffineWireTree.Solves t2105 goal := AffineWireTree.combine t2105 l2105 goal solve2106 solve2107
theorem solve2104 : AffineWireTree.Solves t2104 goal := AffineWireTree.combine t2104 l2104 goal solve2105 solve2116
theorem solve2103 : AffineWireTree.Solves t2103 goal := N2103.conclusion
theorem solve2102 : AffineWireTree.Solves t2102 goal := AffineWireTree.combine t2102 l2102 goal solve2103 solve2104
theorem solve2101 : AffineWireTree.Solves t2101 goal := N2101.conclusion
theorem solve2100 : AffineWireTree.Solves t2100 goal := N2100.conclusion
theorem solve2099 : AffineWireTree.Solves t2099 goal := N2099.conclusion
theorem solve2098 : AffineWireTree.Solves t2098 goal := N2098.conclusion
theorem solve2097 : AffineWireTree.Solves t2097 goal := AffineWireTree.combine t2097 l2097 goal solve2098 solve2099
theorem solve2096 : AffineWireTree.Solves t2096 goal := AffineWireTree.combine t2096 l2096 goal solve2097 solve2100
theorem solve2095 : AffineWireTree.Solves t2095 goal := N2095.conclusion
theorem solve2094 : AffineWireTree.Solves t2094 goal := AffineWireTree.combine t2094 l2094 goal solve2095 solve2096
theorem solve2093 : AffineWireTree.Solves t2093 goal := AffineWireTree.combine t2093 l2093 goal solve2094 solve2101
theorem solve2092 : AffineWireTree.Solves t2092 goal := N2092.conclusion
theorem solve2091 : AffineWireTree.Solves t2091 goal := AffineWireTree.combine t2091 l2091 goal solve2092 solve2093
theorem solve2090 : AffineWireTree.Solves t2090 goal := AffineWireTree.combine t2090 l2090 goal solve2091 solve2102
theorem solve2089 : AffineWireTree.Solves t2089 goal := AffineWireTree.combine t2089 l2089 goal solve2090 solve2127
theorem solve2088 : AffineWireTree.Solves t2088 goal := N2088.conclusion
theorem solve2087 : AffineWireTree.Solves t2087 goal := N2087.conclusion
theorem solve2086 : AffineWireTree.Solves t2086 goal := N2086.conclusion
theorem solve2085 : AffineWireTree.Solves t2085 goal := AffineWireTree.combine t2085 l2085 goal solve2086 solve2087
theorem solve2084 : AffineWireTree.Solves t2084 goal := N2084.conclusion
theorem solve2083 : AffineWireTree.Solves t2083 goal := N2083.conclusion
theorem solve2082 : AffineWireTree.Solves t2082 goal := AffineWireTree.combine t2082 l2082 goal solve2083 solve2084
theorem solve2081 : AffineWireTree.Solves t2081 goal := AffineWireTree.combine t2081 l2081 goal solve2082 solve2085
theorem solve2080 : AffineWireTree.Solves t2080 goal := AffineWireTree.combine t2080 l2080 goal solve2081 solve2088
theorem solve2079 : AffineWireTree.Solves t2079 goal := N2079.conclusion
theorem solve2078 : AffineWireTree.Solves t2078 goal := AffineWireTree.combine t2078 l2078 goal solve2079 solve2080
theorem solve2077 : AffineWireTree.Solves t2077 goal := AffineWireTree.combine t2077 l2077 goal solve2078 solve2089
theorem solve2076 : AffineWireTree.Solves t2076 goal := N2076.conclusion
theorem solve2075 : AffineWireTree.Solves t2075 goal := N2075.conclusion
theorem solve2074 : AffineWireTree.Solves t2074 goal := N2074.conclusion
theorem solve2073 : AffineWireTree.Solves t2073 goal := AffineWireTree.combine t2073 l2073 goal solve2074 solve2075
theorem solve2072 : AffineWireTree.Solves t2072 goal := N2072.conclusion
theorem solve2071 : AffineWireTree.Solves t2071 goal := AffineWireTree.combine t2071 l2071 goal solve2072 solve2073
theorem solve2070 : AffineWireTree.Solves t2070 goal := AffineWireTree.combine t2070 l2070 goal solve2071 solve2076
theorem solve2069 : AffineWireTree.Solves t2069 goal := N2069.conclusion
theorem solve2068 : AffineWireTree.Solves t2068 goal := AffineWireTree.combine t2068 l2068 goal solve2069 solve2070
theorem solve2067 : AffineWireTree.Solves t2067 goal := AffineWireTree.combine t2067 l2067 goal solve2068 solve2077
theorem solve2066 : AffineWireTree.Solves t2066 goal := N2066.conclusion
theorem solve2065 : AffineWireTree.Solves t2065 goal := N2065.conclusion
theorem solve2064 : AffineWireTree.Solves t2064 goal := AffineWireTree.combine t2064 l2064 goal solve2065 solve2066
theorem solve2063 : AffineWireTree.Solves t2063 goal := N2063.conclusion
theorem solve2062 : AffineWireTree.Solves t2062 goal := AffineWireTree.combine t2062 l2062 goal solve2063 solve2064
theorem solve2061 : AffineWireTree.Solves t2061 goal := N2061.conclusion
theorem solve2060 : AffineWireTree.Solves t2060 goal := AffineWireTree.combine t2060 l2060 goal solve2061 solve2062
theorem solve2059 : AffineWireTree.Solves t2059 goal := AffineWireTree.combine t2059 l2059 goal solve2060 solve2067
theorem solve2058 : AffineWireTree.Solves t2058 goal := N2058.conclusion
theorem solve2057 : AffineWireTree.Solves t2057 goal := N2057.conclusion
theorem solve2056 : AffineWireTree.Solves t2056 goal := N2056.conclusion
theorem solve2055 : AffineWireTree.Solves t2055 goal := AffineWireTree.combine t2055 l2055 goal solve2056 solve2057
theorem solve2054 : AffineWireTree.Solves t2054 goal := N2054.conclusion
theorem solve2053 : AffineWireTree.Solves t2053 goal := AffineWireTree.combine t2053 l2053 goal solve2054 solve2055
theorem solve2052 : AffineWireTree.Solves t2052 goal := AffineWireTree.combine t2052 l2052 goal solve2053 solve2058
theorem solve2051 : AffineWireTree.Solves t2051 goal := N2051.conclusion
theorem solve2050 : AffineWireTree.Solves t2050 goal := AffineWireTree.combine t2050 l2050 goal solve2051 solve2052
theorem solve2049 : AffineWireTree.Solves t2049 goal := N2049.conclusion
theorem solve2048 : AffineWireTree.Solves t2048 goal := AffineWireTree.combine t2048 l2048 goal solve2049 solve2050
theorem solve2047 : AffineWireTree.Solves t2047 goal := AffineWireTree.combine t2047 l2047 goal solve2048 solve2059
theorem solve2046 : AffineWireTree.Solves t2046 goal := AffineWireTree.combine t2046 l2046 goal solve2047 solve2136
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
    have v2012 : Valid t2012 x := by
      refine push_valid 38 t1784 ⟨negLinear l1784, true⟩ x v1784 ?_
      change 0 < evalLinear (negLinear l1784) x
      rw [evalLinear_neg, e1784]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e2012 : evalLinear l2012 x = signedMass w 3155 := eval_mask w 3155 l2012 (by decide +kernel)
    have v2046 : Valid t2046 x := by
      refine push_valid 38 t2012 ⟨negLinear l2012, true⟩ x v2012 ?_
      change 0 < evalLinear (negLinear l2012) x
      rw [evalLinear_neg, e2012]
      exact neg_pos.mpr (hneg 3155 (by decide))
    exact solve2046 x (fun j => hw.nonneg _) (weights_mass w hw) v2046
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H4 := W113Vega13.PhysicalCase.solution
