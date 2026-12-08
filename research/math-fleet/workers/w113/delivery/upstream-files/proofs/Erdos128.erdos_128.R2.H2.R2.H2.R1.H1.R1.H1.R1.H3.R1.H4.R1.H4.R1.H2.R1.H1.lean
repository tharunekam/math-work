import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
def t3354 := AffineClosure.negative t1212 l1212
def l3354 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t3355 := AffineClosure.positive t3354 l3354
def l3355 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,1]
def t4607 := AffineClosure.negative t3355 l3355
def l4607 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t4608 := AffineClosure.positive t4607 l4607
def l4608 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t4609 := AffineClosure.positive t4608 l4608
def l4609 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t4610 := AffineClosure.positive t4609 l4609
def l4610 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,1,1]
def t4611 := AffineClosure.positive t4610 l4610
def l4611 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,1,-1,1,1,-1]
def t4612 := AffineClosure.positive t4611 l4611
def l4612 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4613 := AffineClosure.positive t4612 l4612
def l4613 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t4614 := AffineClosure.positive t4613 l4613
def l4614 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t4615 := AffineClosure.positive t4614 l4614
def t4616 := AffineClosure.negative t4614 l4614
def l4616 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t4617 := AffineClosure.positive t4616 l4616
def l4617 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t4618 := AffineClosure.positive t4617 l4617
def t4619 := AffineClosure.negative t4617 l4617
def t4620 := AffineClosure.negative t4616 l4616
def l4620 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t4621 := AffineClosure.positive t4620 l4620
def t4622 := AffineClosure.negative t4620 l4620
def t4623 := AffineClosure.negative t4613 l4613
def l4623 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t4624 := AffineClosure.positive t4623 l4623
def l4624 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t4625 := AffineClosure.positive t4624 l4624
def t4626 := AffineClosure.negative t4624 l4624
def t4627 := AffineClosure.negative t4623 l4623
def l4627 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t4628 := AffineClosure.positive t4627 l4627
def t4629 := AffineClosure.negative t4627 l4627
def t4630 := AffineClosure.negative t4612 l4612
def t4631 := AffineClosure.negative t4611 l4611
def t4632 := AffineClosure.negative t4610 l4610
def l4632 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4633 := AffineClosure.positive t4632 l4632
def t4634 := AffineClosure.negative t4632 l4632
def t4635 := AffineClosure.negative t4609 l4609
def l4635 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t4636 := AffineClosure.positive t4635 l4635
def l4636 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4637 := AffineClosure.positive t4636 l4636
def t4638 := AffineClosure.negative t4636 l4636
def l4638 : Linear 13 := ![-1,-1,1,1,1,-1,-1,-1,1,-1,1,1,1]
def t4639 := AffineClosure.positive t4638 l4638
def l4639 : Linear 13 := ![-1,1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t4640 := AffineClosure.positive t4639 l4639
def t4641 := AffineClosure.negative t4639 l4639
def l4641 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t4642 := AffineClosure.positive t4641 l4641
def l4642 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,1]
def t4643 := AffineClosure.positive t4642 l4642
def t4644 := AffineClosure.negative t4642 l4642
def l4644 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t4645 := AffineClosure.positive t4644 l4644
def t4646 := AffineClosure.negative t4644 l4644
def t4647 := AffineClosure.negative t4641 l4641
def t4648 := AffineClosure.negative t4638 l4638
def t4649 := AffineClosure.negative t4635 l4635
end W113Vega13.C08

namespace W113Vega13.C08.N4615
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4615
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4615.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xcf6a9aa018a822b6d020,0x1101001010021,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x92938308de797a6135a8,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1c0ac372c73db3745cb0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x12eb12909298865c3a65c,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x1bace8ba6e2549b4fcd8,0x111011020011,[.raw 2 0x3575ff5 29 0x193601af2f01962c072b01280126501e0a1d0a1a018c0d02f715013202]⟩,⟨2,0x11652fcc9fb03c936e3ec,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x1e8a6747f7142fb138b0,0x101101010002,[.raw 2 0x375ddff 14 0x12d02012f02240223020c02030a]⟩,⟨2,0xb3c2322719d10230bcb0,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x2dc64ca94b742acf0d7c,0x110110101120,[.raw 2 0x35d775f 27 0x193001af2f01962c062b0128501e0a1d0a1a018c1002f713013702]⟩,⟨2,0xb0107af20dc141108f4,0x112110101100,[.raw 2 0x35d775f 12 0x130012f0125020308013702]⟩,⟨2,0xf806448401cd51bddb24,0x1001001020011,[.raw 2 0x1f7dff5 29 0x13702193001af2f01962c072b01280126501e0a1d0a1a018c0f02f715]⟩,⟨2,0x8a05802d2741bfb63608,0x1001001010021,[.raw 2 0x1f7ddfd 27 0x13702193001af2f01962c062b0128501e0a1d0a1a018c1002f713]⟩,⟨2,0xd00d63f310fdc32c18,0x1000100121100,[.raw 2 0x1fdf75f 29 0x13202193601af2f01962c072b01280126501e0a1d0a1a018c0d02f715]⟩,⟨2,0x6ce66c354b96f1a7b9a8,0x1000100111200,[.raw 2 0x1fdf57f 29 0x13202193602932f01fa2c0b2b0126781e0a1c0a1b0a1a01e60e04d815]⟩,⟨2,0x32a62cf9a85951fdcd78,0x1000101111200,[.raw 2 0x1fdd57f 10 0x132020604012f020b04]⟩,⟨2,0xc83fd52f08ba7aaf1f8c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x68be1ef8c6c696ac6504,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x17a9053d0174e77a21f4,0x1011011200011,[.raw 2 0x1d75ff5 16 0x137012f01250224022302030c013002]⟩,⟨2,0xf27fca1111e46574f0,0x112110100100,[.raw 2 0x35d77df 12 0x130012f0125060137020304]⟩,⟨2,0x99d197e3ffa91a6ddb0c,0x1001000110021,[.raw 2 0x1f7f5fd 8 0x137022204013402]⟩,⟨2,0x13f0913d3d5b6b49907c,0x1001000110201,[.raw 2 0x1f7f5fd 14 0x132012f012d0223020c0a013402]⟩,⟨2,0x2aef39f7a799205b3f40,0x110111001120,[.raw 2 0x35d5f5f 8 0x134020137022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4615.length) := [(0x4ff31f35caf24f76f8a,3,43),(0x21627c35d4e638ef0794,6,42),(0xfbe83b328354e5f35d8,14,31),(0x24808d601b9b7629e2ca,14,43),(0x2dce18f2c585f63e60c48,14,51),(0x1228ec0b9539403b6448,15,40),(0x29534299ff513e426c2d0,15,50),(0xac85735fb77863dcdaa0,16,16),(0xcf97eb50d0be7d0016c0,16,31),(0x1d0bc4c96d350a059f74,16,40),(0x743937f7cb73fb21e22,16,43),(0x1095de66a7946371fad38,16,51),(0x787883e88c3e9db90698,18,49),(0xded2c4b08951b234e6e4,18,51),(0x1e6f86cd40a688e5ca148,18,54),(0x49837f0a2c274f30f478,20,25),(0x3e323d57722e423ff5c,20,40),(0x5bacac6bc2a1b9848f08,20,47),(0x79dc0f01bb6055f91ec04,21,47),(0x3b205b82ecbf62f0cab0,22,24),(0xb1b9b9afcebbe65fbb8,22,40),(0x18a9d0f3270a8d296f4,22,43),(0x23ab1b335835e4dde2e38,22,50),(0x5188acba5c312fb242904,23,44),(0x69e4d0f06b7ba303e2e8,23,47),(0x80615bb2d46dbc557f4,24,40),(0xc5a91f9017bcaa09b2c4,24,55),(0x40dc6a44b6706ed2b354,25,45),(0x26c3c79dc62880ecbf94,25,50),(0x1281713c03fa4991e31c,26,40),(0x2393e831ee40900478df4,26,50),(0x408a37716b679151c190c,26,55),(0x344efcd77e069761e860,27,31),(0x146381a872047d6b6874,27,40),(0x779f7c7721b8c179aa8,28,40),(0x355261a93f6f0081f43cc,28,55),(0x7c9b01aef58d3f665b68,29,31),(0x1a4f4031e8fe91f035a6c,29,45),(0xd6234e1f83d049af99c,29,51),(0xa3f45097089b2c1d9908,30,32),(0x34139ee77ddb5ae62338,30,40),(0x157a525c90e51a8723a4,30,45),(0x3b205b82ecbf62f0cab0,31,31),(0xbe46a3c0cd6753e453a8,31,45),(0x24689ed168ad43b8e5830,31,54),(0x1fc93a975c359ee684b8,32,32),(0x1a3e20df8578e6ddb70,32,42),(0x37f97bd30320c9b57378,32,45),(0x4214dd986e4908a55230,33,51),(0x63a16da2de614a34719c,35,38),(0x99f944954e07212fa484,35,41),(0x4dedee82b915f8c47380,36,38),(0x67f29c019e3dfccb0b94,36,42),(0x80f79b9e1e32e60115,38,43),(0x5fe98d9153430dcb5d8e,38,45),(0x3a40a5fdf71063078e68,38,50),(0x5e18b17378b26b1ee92,39,42),(0x3735c8761d3b8e96544,40,40),(0xdea9a012055f0fcada,40,41),(0xc39b3cc1e9fd490f410,40,43),(0x7f5789cb4726503d39d6,40,47),(0x5b3a5ceb8b00a72b0aaa,41,50),(0x8a9cf88238f7d34524fe,41,55),(0x32a8cd2f5aab8ada263c,42,55),(0x2f78b158afe2c9a07bb7,43,47),(0x78fbfacd7f5767b6507d,43,48),(0x24c70e93124e1c1c2221,43,49),(0x5b0f858689b5b4a50f86,43,50),(0x1ffd557fdd41d056204d,43,51),(0x8124b1d1dcd7fb3277c7,43,53)]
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
theorem conclusion : AffineWireTree.Solves t4615 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4615

namespace W113Vega13.C08.N4618
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4618.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x1d41a8349864f26e48c31e,0x101201010001,[.raw 2 0x377ddfd 29 0x12d02323932321931012b01280196240a190a160a153214141001af17]⟩,⟨2,0x1a081755e1661f2c0da30,0x101101010002,[.raw 2 0x375ddff 37 0x12d0201fa39323219310b2b012807b62403f423141f0a1902c0160a15141003f40c06b91b]⟩,⟨2,0x1724fba518848619d807b6,0x1100100111200,[.raw 2 0x17df57f 10 0x132020b04012f020604]⟩,⟨2,0x2d175cd0886133b312b7da,0x1101001010021,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x1015f9f81f3a8b70fd6e08,0x201001010011,[.raw 2 0x3f7ddf5 8 0x136020137020c04]⟩,⟨2,0x22d54ddfe046f4ab2151a,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x16b4d03c61d271874afb8c,0x110011000211,[.raw 2 0x35f5ff5 13 0x1939012b012a19070132020904]⟩,⟨2,0x7f9de83d5c530f951d4a6,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x1595d167f8e4ece23be70,0x1010210101110,[.raw 2 0x1df7757 29 0x323932321931012b01280196240a190a160a153214141001af17012d02]⟩,⟨2,0x1bec5317c4aedd05dbe778,0x102001010011,[.raw 2 0x37fddf5 12 0x136020132012f0125020308]⟩,⟨2,0x144008b1070cf2cb84b9f0,0x1010010101112,[.raw 2 0x1df7757 37 0x1fa39323219310b2b012807b62403f423141f0a1902c0160a15141003f40c06b91b012d02]⟩,⟨2,0x4b6eac7abaa932a6ade26,0x110120101100,[.raw 2 0x35df75f 6 0x13702013802]⟩,⟨2,0xec08c90253e89b825efea,0x100101111200,[.raw 2 0x37dd57f 25 0x53905320530052d0120011e0119011501120a13012f020c04]⟩,⟨2,0xea856869f763a96782196,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x274239a6c0771cb099414,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x2f314825e0a169283836,0x100100121100,[.raw 2 0x37df75f 28 0x1300219397d384b326431322f042801260a1d0a151e140a0e019617]⟩,⟨2,0x623880084fde8e10da7f6,0x110100121100,[.raw 2 0x35df75f 10 0x1370132012e06013802]⟩,⟨2,0x89844302eab48b695c39a,0x1110011000211,[.raw 2 0x15f5ff5 17 0x1939012b012a320c19090132012f012c06]⟩,⟨2,0x2737b52617233851c5ec4,0x1010110001112,[.raw 2 0x1dd7f57 14 0x12f0224020c020308012d022304]⟩,⟨2,0x52324a7a5969eb5b34956,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x24359541954d90a2ccd8,0x10110001112,[.raw 2 0x3dd7f57 14 0x12f0224020306012d0223020c06]⟩,⟨2,0x1e240d0019d19cde14e050,0x110011001210,[.raw 2 0x35f5f77 36 0x139027d3507cf3204f12f1c2b212a7d2501fa23018c1d018c1828160196125a1108b319]⟩,⟨2,0xb64e9c6ca9aadb5164e8,0x1000101111200,[.raw 2 0x1fdd57f 10 0x132020604012f020b04]⟩,⟨2,0xa48685b6d06ed29d096e8,0x1011010000112,[.raw 2 0x1d77fd7 14 0x12f020c04012d02240223020308]⟩,⟨2,0x9c22b6f0f8e93e06f7b60,0x201100110001,[.raw 2 0x3f5f5fd 10 0x12d0222040139020c04]⟩,⟨2,0xb3c753f7a0c1e395038a2,0x1010010100112,[.raw 2 0x1df77d7 14 0x12f02240223020c08012d020304]⟩,⟨2,0x59fb01ef8a5d0ea4d6c00,0x1000200111100,[.raw 2 0x1fff55f 14 0x132020136012f0125022402030a]⟩,⟨2,0x4ff19dce9c7c98b84d162,0x1100110201,[.raw 2 0x3f5f5fd 17 0x1932192f192c012b012a190b0139020c04]⟩,⟨2,0x76938232f418cfd6c8e20,0x110001020011,[.raw 2 0x35fdff5 26 0x13102012a01290128032614210a1f1e1a66180a140a13029815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4618.length) := [(0x56d396418543e05bc430e,3,38),(0x277bd9d456d8fe13c17e0,3,42),(0x127e417b74d87e0750beb2,13,57),(0xa835dace4d9451c8e2094,14,14),(0x1b6dfd4dd06acef378088,14,31),(0x232f131651fdea1dc67d2,14,43),(0xa772383abc66d454f0174c,15,50),(0x47b7f76dcb37d56601196,15,57),(0x2ab0bc9f43b078bc9d857c,16,31),(0x4261057131e01b1cc17e2,16,43),(0x2334ffba265b1ecb9bb8d8,20,24),(0x3b64846df1c8b59d24b40,20,40),(0x71c3b9efe7fd2e769fca4a,20,47),(0x743d509bf1ff86350d1b32,21,47),(0x2d16fdbac92998908b282,22,43),(0x7f22c2489bf84bacaee,23,37),(0x4399cbc164926697ba1bc,23,40),(0x22bbaef02a669cb207348,23,42),(0x10d9f46586ff47d6050b2a,23,47),(0x111c5d67d1eb5275999b8,23,54),(0x14893137637373156a26,24,40),(0xada72c830a87c0b78861c,25,25),(0x59b91c9b290929db2c72,25,40),(0x2bae84e0dcd0773b1506e,25,42),(0x4c2b01304452c08ffd4b86,26,50),(0x255882afb0ad52973182e,29,40),(0xe05a03652b67c4763dce,29,43),(0xa7e78f2c116b12bd6a326c,29,45),(0x10823c9cfffd84976ea7dc,31,35),(0x68e3c7691e58a2cdf50046,31,49),(0x28d0be423fdb4db871399e,31,55),(0x6545c155568a7d4036ec4,31,57),(0xa9800ea5ef74487431d4,32,32),(0x26f5e1996cc17486934296,33,49),(0x68b04afc448b303792fe9a,33,57),(0x23ec9b243ffdaf96f606a,35,41),(0x8d45a63b9250830bc78be,36,42),(0x2198678a024f8b9daa88,38,43),(0x473d62e24462911afb835,38,44),(0x8097faab88e38b1a455d,38,45),(0x8b53ab092e6eaf21b0ca6,38,49),(0x12cd5bebe346a0f37b58,38,57),(0x6a9f2f4f7865c7f57908a,39,40),(0xac79e5ba89dfbbb93543a,39,42),(0x1077090c5aa0eba68bb0,40,40),(0x1aae633327df067419b9e,40,43),(0x7bebf29ce6ecefd3ae013,40,44),(0x52a35ca25e894618f7293,40,47),(0x2a06818c92f43560b382a,40,56),(0xe300ac69c791a7675c550,40,57),(0x454faf3234460d3b79cbe,41,49),(0xf64ca14ea5154fa0131fe,41,50),(0x4ed8850d971bdd491e60c,41,54),(0x30a78657e1948085bf58b,41,57),(0xb251263fd0d534c268db5,42,49),(0x4de872f68eec489adf8dd,42,57),(0xd026ce6e5d092226429e,43,46),(0x1126e8ec80e88cb63061a5,43,47),(0x13365c4f2b2faa9b2d3e9f,43,48),(0x9f76a2f5d7a646936f5f2,43,51),(0x1454131ea4554a51b8e735,43,53),(0x4ea0fe2501c730983562,43,57),(0x3422b5181f0fb1be230326,53,53)]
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
theorem conclusion : AffineWireTree.Solves t4618 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4618

namespace W113Vega13.C08.N4619
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4619
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4619.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x6db3c31f263ff8160,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x583244cd66ddf994e,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x1717c0ce9b47a4914c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0xaccbe7e5512fa2e56,0x1000100111200,[.raw 2 0x1fdf57f 29 0x13202193602932f01fa2c0b2b0126781e0a1c0a1b0a1a01e60e04d815]⟩,⟨2,0x312acc1ed8e89bdea,0x201001010011,[.raw 2 0x3f7ddf5 8 0x136020137020c04]⟩,⟨2,0x48ea2035b4dca1e36,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x3cbec6a3771827d86,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x15a5785f77910bb8a,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x1d73ab5f330b2973c,0x102001010011,[.raw 2 0x37fddf5 12 0x136020132012f0125020308]⟩,⟨2,0xc2cf23642200b392,0x110120101100,[.raw 2 0x35df75f 6 0x13702013802]⟩,⟨2,0x3bdf9d017e9181e9c,0x100101110002,[.raw 2 0x37dd5ff 14 0x12d0224022306012f020c020306]⟩,⟨2,0x406d066d8dd4839e,0x1000100121100,[.raw 2 0x1fdf75f 29 0x13202193601af2f01962c072b01280126501e0a1d0a1a018c0d02f715]⟩,⟨2,0x21b6326763841460,0x111011020011,[.raw 2 0x3575ff5 29 0x193601af2f01962c072b01280126501e0a1d0a1a018c0d02f715013202]⟩,⟨2,0x8b39e126b19c5440a,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0xba600b71daa98511c,0x110211001110,[.raw 2 0x35f5f57 6 0x13402013902]⟩,⟨2,0x7c3585a143d24db4,0x111211000011,[.raw 2 0x3575ff5 14 0x136012f0125022402030a013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4619.length) := [(0x554c472c340efc8dc8,3,16),(0x38f9e353117ccf28d4,3,20),(0xa86d2aa3049858644,3,24),(0x499c477161b45d980,3,29),(0x9fe2183f27eb9f186,3,40),(0x38bbac3c8d2a0b38,3,41),(0x5c48896fcaef6c34c,3,42),(0xf06a0a705e22cc76c,3,43),(0x34e40aef9033ac2a34,6,20),(0x2f17a650deb4c361c8,6,29),(0x8c809001343c93718c,6,57),(0xc272c7c67188f7d1a,12,43),(0x653b71dd5342ab05b0,12,47),(0x32612970c3dece8798,14,36),(0x1cec7526cda5f7c6,14,43),(0x29735a934623468b08,14,47),(0x11d8cb27f1aee3819a,15,49),(0x2523fcc3e0bacbc9ac,15,50),(0x9a7f2beb4d4fcb002,16,51),(0x669888967331aca90,20,47),(0xaf5fda00d48b9692,21,40),(0xcb94b36602e417fbe,21,47),(0x41ed3b065c55ab1d6,21,57),(0xa5f4066c370303a,22,40),(0x1a1665aaa450ef632c,22,47),(0x15b85f9581318bceee,22,50),(0x1331965344e841dda8,23,37),(0x172eb745917e48f93e,23,44),(0x169295c1d0c2367570,23,54),(0xd993ef43f1af1a846,24,51),(0x40371c1408014b45a,25,37),(0x22e5247a02fb85486,28,45),(0x13056e50c3b11a5198,30,36),(0x20740a3d40e75526ee,31,54),(0x80a544c90bfc903c6,31,55),(0x1db9a5dbf6a5d700c4,32,54),(0x9c6bf898283591f68,35,36),(0x14a2138c8228eb2f2,35,40),(0xf01eea4b03e27d8e,36,38),(0x1e42d1087412ff65c,36,42),(0x24afc1044e02cfaa46,36,44),(0xfd627ab5d863f46cb8,36,55),(0x5e514da900040b130,37,56),(0x7060398a2563acb,38,43),(0x172648d2c4cdda3f,38,49),(0x1f650a6aadffb9f40,38,50),(0x19c9256ec657b517,40,40),(0xf3cc6d78fbc4ade5,40,45),(0x682392ccc3e1f62b7,40,47),(0x439044b5bb38ce4b1,40,49),(0x5ee7ccd6b3bd585b5,40,50),(0xd8d59501003ea40,40,57),(0x1beb596680b92a9df,41,49),(0x438a3b23ee964dbf0,42,49),(0x2e7b5aad0dbb66899,43,45),(0x19cd7a5bf65bf14b4,43,49),(0x248f2fe0a32696063,43,50),(0xc88e2a7a09d051fb,43,53),(0x3d47041bab9c25297f,44,45),(0x4e35fc4c141ac8fb4,45,45),(0xd926cc1b6dac4b5f3,45,49),(0x221f3d834fd68ef341,47,50),(0x1e705205d9aa98a084,47,57),(0x5103e382f604edbe1b,48,49),(0xccad0c1eb707764b8,48,50),(0x211d536a941ab1cb3c,48,51),(0x928bfa7594eedcac0,49,49),(0x5fc2279d8e6bbc6075,49,51),(0x3cad0c56dbdbf702de,49,53),(0x1bc064fc11d5d8003f,49,54),(0x6e2240a6cf3e911c40,50,53),(0x500a9382d61155c893,50,57),(0x349a4a939759727106,51,51),(0x11c69e45c3f9e41433,53,56),(0x9831d3a63a908c4a1,55,55),(0x30b48fc1bf4a3ea392,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4619 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4619

namespace W113Vega13.C08.N4621
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4621
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4621.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x203aa4358,0x110100201100,[.raw 2 0x35dff5f 26 0x13802012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x153879b51c4,0x1101001010021,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0xc0622db2a8,0x210110001110,[.raw 2 0x3dd7f57 10 0x13902012d0223020c06]⟩,⟨2,0x322b0a58e8,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013602]⟩,⟨2,0x189e2529ee,0x1000100111200,[.raw 2 0x1fdf57f 29 0x13202193602932f01fa2c0b2b0126781e0a1c0a1b0a1a01e60e04d815]⟩,⟨2,0x510b6c19b4,0x100101111002,[.raw 2 0x37dd57f 25 0x14380a360533053205310a24021f041904170f13012f020c04]⟩,⟨2,0xc3210afd34,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x2d52683156,0x1000100121100,[.raw 2 0x1fdf75f 29 0x13202193601af2f01962c072b01280126501e0a1d0a1a018c0d02f715]⟩,⟨2,0x11f659c4c4,0x100101110002,[.raw 2 0x37dd5ff 14 0x12d0224022306012f020c020306]⟩,⟨2,0x7aedb71a5c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4621.length) := [(0xa0d204ee94,3,21),(0xe021c5b640,3,28),(0x5b2e161fdc,3,32),(0xd7cf4aba634,3,35),(0x3ad69fd5c6,3,38),(0x4fb7feec78,3,40),(0x575ed3ec54,3,42),(0x283e0b9414,3,43),(0x1cbbe18dc3e,3,55),(0x38ea12d98b6,3,56),(0x44911a51c58,6,27),(0x26eed0b320,6,30),(0xe2c00a7e10,6,39),(0x4c0c6394d20,6,44),(0x15c2d54a0bc,6,45),(0x13f4917f028,6,48),(0x39b53548912,6,56),(0x3ad00a88224,6,57),(0x95f24bc60b0,12,12),(0x29343ef76c,12,23),(0x12d0c4c880,12,25),(0x1d192e0175ac,12,47),(0xd4ca19038,14,47),(0xca4529d604,14,49),(0x2ff75e07dc,15,50),(0xa78a198b8c,18,23),(0x446d86ac48,18,47),(0xd693b722c,18,49),(0x35c0651158e,18,50),(0x31ca5f3818,20,23),(0x1858262ac,20,43),(0x544504261e,20,45),(0x10568bff00e,20,56),(0x5f13ea1ed0,21,23),(0x1970859e750,21,47),(0x8fd72532a0,22,23),(0xae4e722674,22,47),(0x53a3d27bfc,23,25),(0xe09249b68,23,40),(0xf84999f72c,23,53),(0x2f21bba6b6,24,49),(0x6bdca88994,24,51),(0x69844ec9ea,25,45),(0x13694c9b3ca,26,49),(0x455deacb2e,29,45),(0xb8a71dfe92,29,56),(0x2367a20c5d0,30,36),(0x484cc7fd78,31,36),(0x9b72c98728,31,47),(0x1f0e13f6474,35,49),(0xfc9360df7fa,36,56),(0x1bf9e693a,38,43),(0x1ea5b0f6c,38,49),(0x2ef0f4a6f0,38,50),(0x165cc350484,39,56),(0x1f3fa928,40,40),(0x4b5325b61c,40,45),(0x626429920c,40,49),(0x301033f9c8,40,50),(0xbe037c2ec,40,54),(0x9d4d55fb0,40,56),(0x3803057d41,42,49),(0x2a6383fdf6,42,50),(0x3287bbaa5d,43,49),(0x4789189848,43,50),(0x39d5e2298a,43,57),(0x8ea14802ee,44,45),(0x4dfe7c4d440,45,47),(0x82ec707da2,45,50),(0x50a46854639,45,54),(0x47f3c327f9d,47,56),(0x1ff92e88698,48,49),(0x1644e6a84f3,48,50),(0x26693fb6f66,49,51),(0x7c09819a572,49,53),(0x29dea571ec3,49,54),(0x1199579f34c,50,50),(0x17c46690573,50,51),(0xb4066a10f7f,50,53),(0x11800c5402c,51,51),(0x834eba6f946,51,57),(0xf5c8d65830,52,56)]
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
theorem conclusion : AffineWireTree.Solves t4621 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4621

namespace W113Vega13.C08.N4622
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4622
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4622.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x37fa763933d6f274ee13f96,0x1101001010021,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x4341d8e874dc0a2bc38f56c,0x201001010011,[.raw 2 0x3f7ddf5 8 0x136020137020c04]⟩,⟨2,0x2108858c9a6bd6adc79963c,0x102001010011,[.raw 2 0x37fddf5 12 0x136020132012f0125020308]⟩,⟨2,0x8188412240b0465efe8dfc,0x1110001020011,[.raw 2 0x15fdff5 32 0x131020c0404f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad15]⟩,⟨2,0x30f89b218690b504c2ec3f0,0x110110001112,[.raw 2 0x35d7f57 25 0x538053605330f2f0f2d012b0a1f04140e1014032815013902]⟩,⟨2,0x12747c6131d18dca89630da,0x110112001110,[.raw 2 0x35d7f57 6 0x13402013902]⟩,⟨2,0x6ad65bbafeb07992f03e86,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x111c55e99cd2552984879d6,0x110001021011,[.raw 2 0x35fdf75 27 0x13102030405360a32053105300a2f0a250a2402190618020e0f15]⟩,⟨2,0x13439784df70ce285798826,0x110110000112,[.raw 2 0x35d7fd7 30 0x64376436193401e12f7d2d062b012a0390246410280e02de150139020304]⟩,⟨2,0x4e16f2a811f20ea10dedc04,0x1000100111200,[.raw 2 0x1fdf57f 29 0x13202193602932f01fa2c0b2b0126781e0a1c0a1b0a1a01e60e04d815]⟩,⟨2,0x199039ccfcc52ca85505ab8,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xaea5318c30efedc004c186,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x6125bd6aa49aaea8e943d8,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013502]⟩,⟨2,0x4f463e7cdc49bbfa7a27b12,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x139020a3705360527021e021d021a0410140f]⟩,⟨2,0x95cd7471c02fa8c60660a0,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x13902013402]⟩,⟨2,0x110fe60261e8dc2f7aaef40,0x1001011110002,[.raw 2 0x1f755ff 16 0x13902070401380135012f022402030a]⟩,⟨2,0x1c573eaf551fd42f358372,0x1001011111002,[.raw 2 0x1f7557f 16 0x139013301270601380135012f022408]⟩,⟨2,0x15a611e25041116d398540,0x1110121100,[.raw 2 0x3f5775f 32 0x4f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad150131020c04]⟩,⟨2,0x11305d323a616b2312e7ace,0x1100121100,[.raw 2 0x3f5f75f 14 0x132012f012c060131020c020706]⟩,⟨2,0x13823efa5da0fc6b19737d2,0x1000200111100,[.raw 2 0x1fff55f 14 0x132020136012f0125022402030a]⟩,⟨2,0x1eee82d929662c77a06df00,0x111010000211,[.raw 2 0x3577ff5 25 0x193819374b364b2f012b01280a181410140e64130132020604]⟩,⟨2,0x3475e46431412453c602a,0x101001011012,[.raw 2 0x377dd77 16 0x13602030401390137012f0224020c0a]⟩,⟨2,0x118e585fb61da25db71724,0x1001000110201,[.raw 2 0x1f7f5fd 27 0x4139143814352d3214302d2f012b322208180211120e5a17013402]⟩,⟨2,0x90ba1a08002229acd1e5b0,0x1011010000112,[.raw 2 0x1d77fd7 25 0x12f020c0414380a360533053205310a24021f041904170f13]⟩,⟨2,0x4935a29fa125b831864b94,0x11010001112,[.raw 2 0x3d77f57 36 0x12f0203040196397d3864354b3319314b30022b022a322503c2241e190a100a0e01fa1b]⟩,⟨2,0x140b6299b4ad1be588cc7d4,0x1021110100100,[.raw 2 0x1f577df 12 0x132012f0125060131020304]⟩,⟨2,0x6229162aea28b1af244a4c,0x21010001111,[.raw 2 0x3f77f55 12 0x12f02030401320131012506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4622.length) := [(0x2619c35c670b711bf320f06,3,38),(0x223eb9e5c240d3086b08332,3,40),(0x6cbde254bb772fe60f8c14,3,43),(0x57c60debd84b4a05283bd82,12,43),(0x38550549169ed5d97b7cc20,13,22),(0xa52a9bbf041b3164e5fef2c,13,49),(0x1e5bcb3153705694c8e5338,13,51),(0x258ecb11ca24ba8634022d4,14,22),(0x4371ecb108f22e3edadf990,15,49),(0x132f55399bdcdedc748f27a2,15,50),(0x7094a18bcb29032fcc3d1c8,16,16),(0x254f88d2e8ac4a1e803302e,16,49),(0x75f7ff30ffcb76126e0f4,18,50),(0x3c2739e9ead5812f83d4a78,18,53),(0x40ccdd46db2e2ae8c441b78,19,54),(0x378c09ef7110a189c25c4,20,40),(0x5eca240a0d627f989f650da,20,47),(0x13de838132ed0d77ca15a2,23,38),(0x48fa1ed154726aee0fbae7a,23,44),(0x124b85a0c27d8969ef736544,23,47),(0x72876d32cb5b3e92483fa0,24,40),(0x141ea8661006865192891f4,24,56),(0x2e5024fae2499d3ee1d0296,24,57),(0x46e342ab05d9f18eab422c,25,25),(0x322ccf12448a6b1f3c6880,25,38),(0x4d032d5578ecfef4151a2c,25,40),(0x67d8222818a0162e996b578,25,57),(0x1005c7d761ef5d90b7f3e70,26,50),(0x3671a28f7569b31d15f8ea,26,51),(0xb42ad9cec20da573393d00,27,31),(0x20e4e6d502f8b32e4df2670,27,47),(0x24aafbbfc6efaef109c5fcc,29,31),(0x2dc292ca0fa797b7f3ae96,29,43),(0x7dad2f4e07c96d2bc229bc4,29,45),(0xbd0649d496875b2efba52,30,38),(0x4915eb63751d98ca5c460,30,45),(0x30b1fccbdbb31e38eb9a5c0,31,31),(0x1dce471a6254d6c5f5b7da4,31,32),(0x6a8c8aee541756d5bd990,31,38),(0x12df8f76b412e87a060596,31,43),(0x614224f870afd07eb4e52ba,32,45),(0x6487d70ed5d7b64c8bca4a,33,51),(0x1084c4afbfe529d0b992dee,33,54),(0x90b8b0c4ca8a6e05a74ff40,33,56),(0x1859da6abbe8efb5a0d8daa,36,38),(0xba0e1f7df501c308916b12,36,43),(0xdacb5ba8f0687f68524883,38,52),(0x62382b00f183da0ac2e7fd,38,57),(0x66266e9729f31976db8258,39,40),(0x7dcd6b33ba503e8e7722f,40,40),(0x14c3b1e94a76642c87e75c1,40,49),(0xc60ed9a394516b6121c8bb,40,50),(0x2e7a1160bcab3a5cbdaff6,40,52),(0xfab1130a837acd665646d,41,49),(0x155532720f61cd8fa330cd9,41,56),(0x230b34539a9b77f5a862ef6,41,57),(0x9e0a3d93154e3702644955,42,47),(0x4c091a91413cda7a069842,42,49),(0x1e65b8287110eeac7afcd9,42,50),(0x5333fc819d0fa3bda21ff8,42,54),(0x50eab60a2c432bb03712,43,43),(0x1ceb087a9804d38d773cf5,43,49),(0x15e73d66bfb4334ef516bd4,43,51),(0x450566d74922bd709cd246,43,53),(0xee63c9bc826191a6ed174c,43,56)]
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
theorem conclusion : AffineWireTree.Solves t4622 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4622

namespace W113Vega13.C08.N4625
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4625
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4625.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x19c84826a37f414,0x1010210101100,[.raw 2 0x1df775f 10 0x136020135012d012706]⟩,⟨2,0x190b5a130cee7ff0,0x110101020001,[.raw 2 0x35ddffd 35 0x1360131012d0646382d3719355032232f02265a23061a1c1908180e14040e040d691b]⟩,⟨2,0x3c04895610467d10,0x1101001010021,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x2644b3e34b9883c0,0x100100111200,[.raw 2 0x37df57f 12 0x1300201360135012f020608]⟩,⟨2,0x293f154f4f8456fc,0x210110001110,[.raw 2 0x3dd7f57 12 0x1380201360135012d022308]⟩,⟨2,0xc41a5d462233ac,0x100101111200,[.raw 2 0x37dd57f 12 0x13002060401360135012f06]⟩,⟨2,0x1bdf1b6fed3590c,0x1010010101112,[.raw 2 0x1df7757 16 0x13702360135012f022402230c012d02]⟩,⟨2,0xf2e12c137ffb468,0x1000100111200,[.raw 2 0x1fdf57f 21 0x132021937192f012b012632230a1e141b140e6411]⟩,⟨2,0x192c9975807d40e0,0x100101111002,[.raw 2 0x37dd57f 18 0x1370136012d022402230a01360135012f06]⟩,⟨2,0x1f56bea118c32c58,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1360135012f06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4625.length) := [(0x24de872777fda7e0,3,25),(0x127eccf39bbf9cc6,3,42),(0x20be1ac3ee509118,6,14),(0x35b688823dfadb18,6,27),(0x8018f766c826160,6,38),(0x125d30f98e04ca30,6,42),(0x13e19c053b0505394,6,45),(0x77731ba5a8f1b1d0,6,47),(0x8728bcfe226eeb68,14,47),(0xad6e314379bf6f1c,14,49),(0x42e528eb3f08e3de,15,50),(0x23967955c478e874,16,49),(0x1399b61650330864,17,50),(0x1a6411df2b838db8,18,23),(0x5705991f9cb13774,18,47),(0x6a722c755bd285fa,18,49),(0x3ba9fbde2e1dff0e,18,50),(0x9e3bf2bbe20a198,18,54),(0x522f42531e83740a,18,55),(0x9b2d50a5a318d0,19,50),(0x6a584c40dfe4cac,20,23),(0x2ee8e2aeb69d06c,20,25),(0x77b837503d1d3130,20,35),(0x107e21b71bb44650,20,36),(0x15cbb7ad9f981c,20,43),(0x94a8be26f100c2ce,20,45),(0x3061120eabe089b0,21,54),(0xcc60cc1f3ca2cb0,22,49),(0xd952972d5499b584,22,54),(0xdb3d8106f2268b60,23,35),(0xc55369b88a915c,23,40),(0xc063556f3a32a3c,23,44),(0x418d867048db034a,24,50),(0x40088cb5e414e4ec,24,51),(0x44ae3ee3b863d3a0,25,35),(0x291026d524ee9888,25,53),(0x429ddddcab060a04,25,55),(0x5660d03d4f4991c,28,49),(0x1e87d090654a671e,28,55),(0x124bd936e7557f8,29,35),(0x66d7d552074aa0c,29,45),(0x3776edc86a4d84c8,29,54),(0x315ebf744bc8d4d0,30,36),(0x1b6f04d42827304,31,47),(0x315b807b9c648d5c,31,56),(0x25bd88b92cd3ab20,32,36),(0x6e63ffabb80a8d0,32,49),(0x3723c38945b7c6f8,32,55),(0x93e1a2c944e04234,35,52),(0xe8337a9a0da04efa,35,55),(0x1072c0d4abbce56fc,35,56),(0xd323937e47b363c,36,38),(0x12cbf556831203a4c,36,44),(0x7f5f20dfe977cd4c,36,56),(0xc9b19c402f582,38,43),(0x315dbeb0149684,38,51),(0x2c431beb6141952,38,55),(0xfd19be827614284,40,45),(0x11619b5c1ee29b7f,40,49),(0x8db46c930360111,40,50),(0xac9afc88919c988,40,54),(0x565f81f95af1371,40,55),(0x23d8365d3fd15cf,42,49),(0x81817deaa3391b9,42,50),(0x20adbb87f0ebb9,42,54),(0xee1ae553e27e7b0,43,49),(0x1c275b4729f92be,43,50),(0x63bf8735616b77e,43,53),(0x4e3b9f0e1649e72c,44,45),(0x40fb575e1f8c92c0,44,55),(0x5daba9eecfbd0a6c,45,54),(0x1ddee45ffc305c0e,47,51),(0xc667ac448a6ace90,47,53),(0x11c2bb6c1204b2d7e,48,49),(0x9dba227be00ebbff,48,50),(0x9bb723087f689162,50,51),(0x15ee5057d38d52e1f,50,53),(0x7a39c5aafe4bde1c,51,51),(0x17523e6178b7972a0,51,56),(0x3cd62f40ec514bf8,52,56),(0xc073b891c7d1ccd4,53,53)]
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
theorem conclusion : AffineWireTree.Solves t4625 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4625

namespace W113Vega13.C08.N4626
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4626.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x2c963dc42270394b81cd2,0x1101001010021,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x3e8661078f75737bde28,0x1102001010011,[.raw 2 0x17fddf5 10 0x135020136012f012c06]⟩,⟨2,0x174f84530a54b8f55d28c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013602]⟩,⟨2,0x2cbc24771c87b39fd52e8,0x1000100111200,[.raw 2 0x1fdf57f 21 0x132021937192f012b012632230a1e141b140e6411]⟩,⟨2,0x7e7a7515f68011ad848a,0x100100111200,[.raw 2 0x37df57f 14 0x130020138013601350134012f0a]⟩,⟨2,0x2adac3f40691f3d0c7de8,0x1001001210001,[.raw 2 0x1f7ddfd 26 0x1380232377d307d2f0229032832273c1e0a1d0a1a501002c515]⟩,⟨2,0x1146648b18cd726dbec8c,0x110110001112,[.raw 2 0x35d7f57 21 0x19371932322f192d012b0128141f1e104b11013802]⟩,⟨2,0x64ec586bb1e5b6766f48,0x100101111200,[.raw 2 0x37dd57f 14 0x138013401300601360135012f06]⟩,⟨2,0x61825d3783d807b368c6,0x1001001110002,[.raw 2 0x1f7d5ff 21 0x1380219371932322f192d012b0128141f1e104b11]⟩,⟨2,0x99fbbad9b167a6404838,0x1001001111002,[.raw 2 0x1f7d57f 27 0x1380137013606053305310530192f0f2d28240a230810020e1913]⟩,⟨2,0x7c7e42503a378b1005b0,0x102101111000,[.raw 2 0x37dd57f 10 0x12c0201360135012f06]⟩,⟨2,0xcd8e385c044768e44f9a,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013502]⟩,⟨2,0x1bce4a997d937e82bd76a,0x101201010001,[.raw 2 0x377ddfd 19 0x12d02053605320531021f0219041402100f0f]⟩,⟨2,0x90c3658c3119cbff4086,0x110112001110,[.raw 2 0x35d7f57 6 0x13402013802]⟩,⟨2,0x17340684676f9af0d65d2,0x111010000211,[.raw 2 0x3577ff5 12 0x12f020b0401380134013206]⟩,⟨2,0xde9b07315ff47c03682,0x1000101111200,[.raw 2 0x1fdd57f 12 0x1380134013206012f020b04]⟩,⟨2,0x16d5f03eb1fd84db2104,0x110110021110,[.raw 2 0x35d7f57 21 0x537053605340f31052f052d061804100a11013802]⟩,⟨2,0x5d15feeeee64da65d040,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1360135012f06012c02]⟩,⟨2,0x8dad1f3dd33047544786,0x111211000011,[.raw 2 0x3575ff5 12 0x137012f0125022408013202]⟩,⟨2,0x14bec49c3f0a33dcead2,0x1110121100,[.raw 2 0x3f5775f 34 0x4f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad1501360135013106]⟩,⟨2,0x1c622002150835d08ac,0x110001020011,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x9ce0e014fdb9c4c35f16,0x120001010011,[.raw 2 0x37fddf5 8 0x131020136020904]⟩,⟨2,0x2f6ce33fba15cf75d0ce,0x21110101100,[.raw 2 0x3f5775f 14 0x136012f012c0601360135013106]⟩,⟨2,0x851622b0da2a260588b0,0x1000200111100,[.raw 2 0x1fff55f 12 0x132020137012f0125022408]⟩,⟨2,0xdc592ee920bcac09498,0x1010010101112,[.raw 2 0x1df7757 16 0x13702360135012f022402230c012d02]⟩,⟨2,0xb76246dc62a0498f98e4,0x1010010100112,[.raw 2 0x1df77d7 18 0x1360135012f022402230a01370136012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4626.length) := [(0x524291aa192606bda4e6,3,40),(0x353f9dbbc358f5541b92,3,43),(0x2872d23d3b83f116d721e,13,51),(0x239b56de6dc2fe9049904,13,55),(0x31682bafb8e6ee2c5710,14,14),(0x2295df4b5beb4b9c5160,14,31),(0x2e27bbea6caa727d3ec4,14,43),(0x192eb2c3d90a07c6cf566,14,47),(0x7afafa51b03a5f2dd1cca,15,49),(0xc6ab2784264d0598f4cca,15,50),(0xc922208e9bc7ac6f1918,15,54),(0x3f234d21290e518d02e40,16,16),(0x245a1073f20fc042d0e8,16,43),(0x4d51a7bfd3e42a7686ce,17,55),(0xf58c6922d60eca6d9c06,19,56),(0x6dd1023b44015bd6753de,20,47),(0x2b9bbe7170cc5939d2aa2,21,47),(0x46b98872988663ec280d6,22,51),(0x5272d8fadf093f7d7fe,23,38),(0x7e677ed20e66bb499fdfc,23,44),(0x865df7d7060728bf49ea0,23,47),(0x1797e1af47c5fe57e94a,24,40),(0x19c55dfa37805f90211ae,24,56),(0x11d2bae9f057d3362d84,25,37),(0x2b0f4ed604217890f0c8,25,38),(0x3e292852180523f7746c,25,44),(0x3cc69a153115bd9f71272,25,56),(0x174d2d2d39b1d42461556,28,45),(0x3491450e5418b144176,29,40),(0x4180b118922b35e6a357e,29,45),(0xe64ce2d6a7fd8c224fa6,29,47),(0xb7eb79e4cfe48cbf2dac,30,30),(0x14061ca9cf673930665a0,31,31),(0x8a8d9fb0076c92db513c,31,32),(0x323d3f75ff59e65adb11e,31,45),(0x3293b3945c780a07a0296,31,47),(0xdc3b6817708eed02808,32,32),(0x2f1b6144b920396506924,32,45),(0x4e2f38ca382f3f195d62,33,49),(0x49137145fc1b0b4a59b2a,33,55),(0xea8521988d8c2788a1c4,36,38),(0x1938f85f9118c5e9b65a,38,49),(0xa30003210cda170d0d43,38,52),(0x72338d73dcce59a921ed,38,55),(0x32db84bb6609da2aeef3,38,56),(0x28f0d77c44cd4bd84bde,39,40),(0x92f92a3a399c59b04,40,40),(0xc7f4bac3626730e9660,40,43),(0x1e79fc5dd09eccc69a8e,40,47),(0x3d21cf682b7e7779f9ed,40,49),(0x2c6d1cc6c1329a8b046a,40,52),(0xc72e823b4a0dcaf403b9,40,54),(0x8746cda11a1e48652300,41,55),(0x80ee78e0af9f3fbcf55a,41,56),(0x130b20cf788a46118c6,42,45),(0x9c3efe11c26d7b5510ef,42,47),(0x92f2e0e632d926f921d8,42,49),(0x2f6092707d48833f6a0c,42,54),(0x24c70f153c8b4188d2e5,42,56),(0x7ac51484ad857fe5421,43,45),(0x1e9f695800d9e0b1231e,43,47),(0x4e480276a4e1bcbe667e,43,49),(0x47903a8e7b1524b63ed3,43,50),(0x6021d43e993be02548e8,43,51),(0x14a7ad4f90b3f98674266,43,53),(0xad7a892a7adce298655,43,54)]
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
theorem conclusion : AffineWireTree.Solves t4626 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4626

namespace W113Vega13.C08.N4628
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4628
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4628.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x73ffd44b0ab000f19daabbac,0x1101001010021,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x579d321e573f73f12036cd4,0x1102001010011,[.raw 2 0x17fddf5 10 0x135020136012f012c06]⟩,⟨2,0x15799ea6b168a12d57ad23ac,0x2101001011011,[.raw 2 0x377dd75 8 0x135020304013702]⟩,⟨2,0x21d97dde6599c11dc65c0188,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013602]⟩,⟨2,0x205e4643cc5c4fe9d236277e,0x111011020011,[.raw 2 0x3575ff5 30 0x4f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a04920d0aad15013202]⟩,⟨2,0x32a731926c47cef7e66841c,0x1000100121100,[.raw 2 0x1fdf75f 30 0x1320204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a04920d0aad15]⟩,⟨2,0xa3609d9cb05f502cfc0acbda,0x1000100111200,[.raw 2 0x1fdf57f 30 0x1320204f12f192e04f12c1a2b0126028e1e0a1c141b141a04920e0ac615]⟩,⟨2,0x2c4488d623c520a5c60bcca6,0x100100111200,[.raw 2 0x37df57f 14 0x130020138013601350134012f0a]⟩,⟨2,0x37c8d69359f57b42da69b160,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013502]⟩,⟨2,0x10a3f3028020820430cf7280,0x102101111000,[.raw 2 0x37dd57f 10 0x12c0201360135012f06]⟩,⟨2,0x10ddaf30b667d553dd0e7fca,0x110112001110,[.raw 2 0x35d7f57 6 0x13402013802]⟩,⟨2,0x295f04b5bb2856fc47bbc27a,0x110110001112,[.raw 2 0x35d7f57 27 0x5330530322f282d022b161f021d02140212261050036417013802]⟩,⟨2,0x48823583a8694a9a210a5802,0x101201010001,[.raw 2 0x377ddfd 19 0x12d02053605320531021f0219041402100f0f]⟩,⟨2,0x86b7b9604ee336977b05ec8,0x110110000112,[.raw 2 0x35d7fd7 29 0x5370535053305310530192f0f2d1e240a23021f081019170138020304]⟩,⟨2,0x17b14d63292f9949d49456d6,0x1001002110001,[.raw 2 0x1f7f5fd 6 0x13802013402]⟩,⟨2,0x37bc7f115ac917731b751748,0x1001001111002,[.raw 2 0x1f7d57f 29 0x13802030405370535053305310530192f0f2d1e240a23021f08101917]⟩,⟨2,0x73821b7ebd1c0a4e4cd91076,0x1001001210001,[.raw 2 0x1f7ddfd 27 0x13802193001af2f01962c062b0128501e0a1d0a1a018c1002f713]⟩,⟨2,0xa3a6f360c9bf60f927d3460,0x10110120100,[.raw 2 0x3dd77df 35 0x2ac37029331193001962f7d2c072b192702263c1e0a1d0a196e1802c5190135020304]⟩,⟨2,0xddb357f7c6579ad34aac4ce,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1360135012f06012c02]⟩,⟨2,0x2a731e039fbb07ec89a3470,0x110110021110,[.raw 2 0x35d7f57 19 0x5340f31052f052d061804100a030a0f013802]⟩,⟨2,0x76da2dfeeaa03d897f873a8,0x1010210000111,[.raw 2 0x1df7fd5 12 0x1360135012f022408012c02]⟩,⟨2,0x4106d52dec3a06e2153779a8,0x111010000211,[.raw 2 0x3577ff5 12 0x12f020b0401380134013206]⟩,⟨2,0x1b22309814a7f1ee2bef6528,0x120001010011,[.raw 2 0x37fddf5 8 0x131020136020904]⟩,⟨2,0x152b1efef7ea34898cdf6594,0x110001020011,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x87c85d424fbf5e23f6f7a0e,0x21110100100,[.raw 2 0x3f577df 16 0x137012f012c06013601350131020308]⟩,⟨2,0x1877b527328b596b3846e9da,0x1010010100112,[.raw 2 0x1df77d7 16 0x1360135012f022402230a012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4628.length) := [(0x46caae3fa7521a5215c22c96,3,38),(0x28010e95fc4b0feab7170900,3,40),(0x2069ba8fc8bd4a21aa210532,3,41),(0x3371ddeb6d9a7458b3e454d4,12,43),(0x1b380eb74a85e8361ed83ff8,13,35),(0x3cd786488712cff1d655381c,13,51),(0x10084f47a644f57d951b01dc,14,14),(0xa1dbe3bfe335a67176fc620,14,31),(0x1d1a0b36e0bd206677ab46e4,14,47),(0x291a8127407163e0754fe0,14,49),(0x15078ba3eb451c72e8444af96,15,49),(0xc11293d07e1706a0827c5140,15,50),(0x98be119d91a1ce5a8ed72724,16,16),(0x5c29555d923bbf6bf7fcb88,16,43),(0x1c059e33970282d6b3b1bb58,16,49),(0xef3a068dcfd75256945f1458,20,47),(0x551547f8f4d4fd8e1db49984,21,47),(0x6bdcb5881dd8c13745f62704,22,51),(0x272853443fa791fbf73c0bce,22,53),(0x156dfe4da5bd09814b215162a,23,44),(0x1c99dddb5b34d3c90e75abade,23,47),(0x1acf98221bb6ad3ef3eb3fba,24,50),(0x6f1579886c5463d132376b2c,24,55),(0x6d9f611473b9b67fba12ce6,24,56),(0x4eec72c9e85af7ef6510c4a0,25,35),(0x89f6d958437d5a2a2ece79e,25,38),(0x4cc06140ee62d6fb5ce0ba,25,40),(0x522f62b14ae002652c64e34a,25,44),(0x1452f8ce2775b3cec37a047a,25,51),(0xc3af5d6fc577afa51b237074,25,56),(0x22fc47dae6d7815aa8081900,26,49),(0xe2d281a56a8fb3b5c3a17d28,26,50),(0x54948db2b7c8e44b1c465640,27,45),(0xc568b6fb81fee0f07b560b4,28,49),(0x1025d8f7ff695f1fc41000f88,29,45),(0xaec7d37975593b21f329d0,30,30),(0x7f027332e6ffcefc54654fea,30,44),(0x2dce23602f0d0071f78f3c78,31,31),(0x25e2ec441edc5123b656ed34,31,32),(0x245ec3a87f32e7ccbe4dac1a,31,45),(0xced650ee85b6dc2337c196ae,31,47),(0x2461605dc4833838e659fb2c,31,51),(0x116f68f99ff82e266121714c4,32,45),(0x578ad9ce1baf06007ed4376a,32,52),(0x47aee4cc64a949f26c39d5c4,33,49),(0x49d125855003b1fe69e6ed2,35,41),(0x18f02ddb12d39fc13fc8788a,36,38),(0x91b1530e4ed127c82025e61,38,50),(0x898fc6fed26056423055971,39,40),(0x25f26821c813f3c8c13c074,40,43),(0x1cc0e7c9cca2a226a3650210,40,50),(0xef5b8eaa01d6c058185ffdb,40,54),(0x1066653b47f70d90a887685f,41,56),(0x2335974f48aaed6dfc0a33e7,42,47),(0x8b7aa62a2bd52d8e0080410,42,49),(0xe0f43e61f3bb36cb9ea030,42,50),(0xcdc026bc5e7735df3cc9719,42,56),(0xe9a025ec203335bac2f0512,43,47),(0x1ce8b8e4a356ba2e9483508,43,49),(0x7dd86e5d88a7d65a5887baa,43,50),(0x1109479277568ac54aca15c3,43,51),(0x3e7227ca8b8cdbbcf6e3972b,43,53),(0x35227c9cb1b0664f30b5afed8,48,50),(0x5b34b07cb16d06917a75a0dd,51,51),(0x108f598c72c5698bf77ea0eaa,53,53),(0x2e8eff31f03c282aae206d1f,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 118
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t4628 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4628

namespace W113Vega13.C08.N4629
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4629
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4629.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1249a544d35320,0x110101020001,[.raw 2 0x35ddffd 31 0x1360131012d0605380a35053405320531052f14230219061802140a030f17]⟩,⟨2,0x34591a7af03ee0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x1df13cdbe5f5c0,0x100100111200,[.raw 2 0x37df57f 12 0x1300201360135012f020608]⟩,⟨2,0x1d56fe4aa5e80,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602013502]⟩,⟨2,0x27575bf9e6f590,0x210110001110,[.raw 2 0x3dd7f57 12 0x1380201360135012d022308]⟩,⟨2,0xe636d0fa058a0,0x1000100121100,[.raw 2 0x1fdf75f 30 0x1320204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a04920d0aad15]⟩,⟨2,0x18d44ba314df80,0x100101111002,[.raw 2 0x37dd57f 16 0x12d0224022302030801360135012f06]⟩,⟨2,0x1e6a0054d18a80,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1360135012f06012c02]⟩,⟨2,0x250e238968cb0,0x1010210101100,[.raw 2 0x1df775f 10 0x136020135012d012706]⟩,⟨2,0xc8864cc51cf0,0x1010010101112,[.raw 2 0x1df7757 16 0x1360135012f0224022302030c012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4629.length) := [(0x3272af47352c80,3,18),(0x5ad492865e63a0,3,21),(0xb7b3437c1c8420,3,25),(0xdc7d44426bf5e0,3,28),(0x4aff6e6f175d9a0,3,35),(0x61cc652519f150,3,37),(0x1ad42cfcc72000,3,40),(0x131f6a8e691d30,3,42),(0x7ee862890c1e0,6,14),(0x528cefec77c20,6,17),(0x19b44bd8c9b8e0,6,24),(0x54d26be16c88a0,6,27),(0x39346d916eb10,6,38),(0xffe1a0f324790,6,42),(0x77ab78c1612b20,6,47),(0xb769a3170ad670,12,47),(0x13a8ab57c2b4c40,12,55),(0x3fcb91f8a1fcf8,13,50),(0x6515aef1e18a0,14,25),(0x773ba2b45d0750,14,47),(0xc3d86b4b5b5790,14,49),(0x510d6177f19e88,14,50),(0x611ae9a67aab00,16,49),(0x14bd8c0548167a,17,50),(0xd30c376cced0,18,45),(0x3b754b583297f0,18,47),(0x2499aa76c28b50,18,49),(0x7f47401585aa68,18,50),(0xb2152b14b4da0,20,35),(0x121ddfc5e92b20,20,36),(0x23ab3ab7cf150,20,43),(0x5377994bba6990,20,45),(0x3f1eb1cdb92f80,21,45),(0x7a235b0d72d9d0,22,54),(0x2a562948b46490,22,55),(0x23c18577a14140,23,35),(0x2376da962b6c30,23,53),(0xa9b69f8cced60,24,51),(0xf748d0b6001140,25,35),(0xbb29f28cf680,25,38),(0x1ebef7d46a6a0,25,40),(0x876de27b84730,25,44),(0x116c724f8cf160,25,45),(0x30bb0392f18340,25,53),(0x672fb563cc3620,29,35),(0xdb8e597402a2,29,50),(0x5573b586d980,30,36),(0xce23c130661f0,31,49),(0xf98d1008537e2,31,50),(0x3eb1940b8c7e60,31,56),(0x1d6424ff4f3ee0,32,36),(0x1048787ed94190,32,49),(0x96b84bfedbaee,33,50),(0xd283998e5abd00,35,36),(0x11e710eb233800,35,52),(0xf0d494c15f2d70,35,56),(0x21edfc59bb325c0,36,44),(0x100b5018e5b5180,36,55),(0x146c3222317e08,40,45),(0xe191e4eb258e8,40,49),(0x5907d7624520,43,47),(0xfdddf677e6ba0,43,49),(0x2a608eee7fe51,43,50),(0x12f9aaf9e5dc0,43,53),(0x96f02fbce594d0,44,45),(0xf6b9e447ee21e0,45,49),(0x2eb2b63516ec2b,45,50),(0x4ac4e7a3b122c8,47,51),(0xa11b7f25482040,47,53),(0x8994e017800960,47,55),(0x68ba5081de4dc0,48,49),(0x109f80219c6cd70,48,50),(0x489b098557b58,49,49),(0xd4ff619728ff0,49,55),(0x116f60f04805928,50,51),(0xc1bdf972b806f0,50,53),(0x9cd52b18dc9e60,51,51),(0x17b9ef7710d2058,51,56),(0x3a2925121e2018,52,56),(0x9988865da84b60,53,53),(0x8df42f06c8f520,54,55)]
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
theorem conclusion : AffineWireTree.Solves t4629 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4629

namespace W113Vega13.C08.N4630
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4630
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4630.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,55426,0x101201010001,[.raw 2 0x377ddfd 21 0x12d02053505320531021f0219041402100a0c0f11]⟩,⟨2,13259,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1ed50,0x20110101100,[.raw 2 0x3fd775f 8 0x13502012e020c04]⟩,⟨2,0x247dd,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13502012d0223020c020108]⟩,⟨2,2391,0x10210101100,[.raw 2 0x3df775f 10 0x13502012d020c020106]⟩,⟨2,12033,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013502]⟩,⟨2,94306,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013502]⟩,⟨2,95106,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,51025,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,89734,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,11055,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013502]⟩,⟨2,89172,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,49001,0x1000100111200,[.raw 2 0x1fdf57f 30 0x1320204f12f192e04f12c1a2b0126028e1e0a1c141b141a04920e0ac615]⟩,⟨2,0x1b5fe,0x1000100121100,[.raw 2 0x1fdf75f 30 0x1320204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a04920d0aad15]⟩,⟨2,18520,0x1100101110002,[.raw 2 0x17dd5ff 14 0x12d02240223020c08012f020304]⟩,⟨2,1655,0x1010210000111,[.raw 2 0x1df7fd5 10 0x12f0224020c06012c02]⟩,⟨2,29435,0x110111001210,[.raw 2 0x35d5f77 14 0x134020132012f012d0223020c0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4630.length) := [(5052,0,0),(10791,0,1),(10947,0,2),(11106,0,3),(10955,0,4),(10747,0,5),(11489,0,6),(11179,0,7),(11714,0,8),(10874,0,9),(11732,0,10),(11751,0,11),(11442,0,12),(5208,1,1),(11300,1,2),(11181,1,3),(10650,1,4),(10802,1,5),(10721,1,6),(11170,1,7),(11773,1,8),(10659,1,9),(11865,1,10),(11502,1,11),(10619,1,12),(5316,2,2),(11129,2,3),(11553,2,4),(11268,2,5),(11017,2,6),(11262,2,7),(10615,2,8),(11420,2,9),(10777,2,10),(11057,2,11),(11485,2,12),(5522,3,3),(11094,3,4),(11059,3,5),(11096,3,6),(11080,3,7),(11048,3,8),(11083,3,9),(11074,3,10),(11061,3,11),(11059,3,12),(3025,3,13),(0x10974c,3,15),(0x120b01,3,16),(0x1282b8,3,17),(0xef0ec,3,18),(0x612c9,3,20),(0x1302af,3,29),(0x247bc,3,33),(0x9dcff,3,46),(0x56f6c,3,51),(5258,4,4),(10824,4,5),(11154,4,6),(10988,4,7),(11829,4,8),(10548,4,9),(11632,4,10),(11511,4,11),(10589,4,12),(5414,5,5),(11165,5,6),(10996,5,7),(11581,5,8),(10899,5,9),(11673,5,10),(11234,5,11),(10803,5,12),(5280,6,6),(11189,6,7),(11026,6,8),(11027,6,9),(11226,6,10),(10947,6,11),(10646,6,12),(0x3d823,6,16),(0x2d01b,6,47),(5453,7,7),(11157,7,8),(11213,7,9),(11221,7,10),(10804,7,11),(10979,7,12),(5012,8,8),(11717,8,9),(10072,8,10),(10454,8,11),(11616,8,12),(5215,9,9),(11509,9,10),(11772,9,11),(10722,9,12),(0x2fa03,9,25),(4887,10,10),(10752,10,11),(11680,10,12),(5012,11,11),(11093,11,12),(5213,12,12),(0x1d089c,12,45),(0x72331,12,47),(0x27829,13,45),(0x452b9,14,36),(0x61e3b,15,50),(0x1fd56,16,45),(0x6936a,16,49),(0x6f420,16,50),(0x5adec,17,36),(0x945f6,17,45),(0x270b1,17,50),(0x1e720,18,25),(0x967a8,18,45),(0xd7ac9,18,47),(0x52b17,18,50),(17237,18,51),(0x58f0a,19,50),(1780,20,25),(71134,21,47),(37623,22,25),(35102,22,50),(0x29275,23,50),(0x5ef78,24,49),(0x2e540,24,50),(0x5278f,25,34),(0x1c195,25,35),(716,25,40),(0x86cd0,25,44),(48217,26,50),(0x1c6d7,28,50),(90204,29,45),(0x2d1d1,30,45),(0x3888a,32,45),(0x2d8bd,33,45),(0x1f18a5,35,36),(0x1cbfc8,35,50),(0x1ae5b9,35,51),(0x15037d,35,52),(0x1d64d5,36,44),(0x2a384,36,45),(0x2a5c8f,36,49),(10553,40,49),(0x3a99b,44,44),(0x64651,44,45),(0x9b91b,44,49),(0x4fb3b,44,52),(0xee8a6,44,53),(0xf6d43,45,49),(0x1bd15,48,52),(0x9cab4,49,49),(0xfe4ae,49,51),(31366,49,52),(0x8a522,49,53),(0xad652,51,51),(0x142385,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(585,![19,-5,0,0,-9,19,-13,24,-7,-33,-34,40,-5]),(534,![9,28,38,0,-26,-1,40,-20,11,-6,-23,-3,3]),(507,![28,4,-10,0,-8,-24,-11,1,18,-9,5,-2,40]),(11767,![4,-1,2,0,-1,0,-3,-1,0,0,0,-3,-3]),(349,![40,-7,17,0,-9,1,-26,-9,-3,0,3,-28,-32]),(379,![21,26,-18,0,28,19,2,1,-40,27,-39,-25,23])]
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
theorem conclusion : AffineWireTree.Solves t4630 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4630

namespace W113Vega13.C08.N4631
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4631
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4631.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x106a7103174a8cdeb74,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x15b4ecaf7347b564dbc,0x1000100111200,[.raw 2 0x1fdf57f 30 0x1320204f12f192e04f12c1a2b0126028e1e0a1c141b141a04920e0ac615]⟩,⟨2,0x488868782b9a817464,0x1000100121100,[.raw 2 0x1fdf75f 30 0x1320204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a04920d0aad15]⟩,⟨2,0x186d7bd1a6ce7696b8,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x8fa4b511a62c18d1b8,0x110110201110,[.raw 2 0x35d7f57 29 0x193001af2f01962c062b0128501e0a1d0a1a018c1002f7130134020604]⟩,⟨2,0x6eaf6076865f8f7b42,0x111011020011,[.raw 2 0x3575ff5 30 0x4f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a04920d0aad15013202]⟩,⟨2,0x6338ceffdb896b2b3c,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x1bfdcf56d169c51780,0x101101010002,[.raw 2 0x375ddff 14 0x12d02012f02240223020c02030a]⟩,⟨2,0x35c21e50e3209ddf3c,0x110001020011,[.raw 2 0x35fdff5 26 0x13102012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x15f37b89554333cc06,0x1100100111200,[.raw 2 0x17df57f 25 0x53405330f3205310a30052d02110610020e1913012f020604]⟩,⟨2,0x84587adaf14a4179a4,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x2e46f87cfa310ae800,0x1101001210001,[.raw 2 0x177ddfd 21 0x143405330531052c0a24041e0211040e0f11012702]⟩,⟨2,0x32935c7978e302e1ba,0x110110001112,[.raw 2 0x35d7f57 29 0x5330530322f282d022b161f021d021402122610500364170134020604]⟩,⟨2,0x9de4cb26de4e16369e,0x1110001020011,[.raw 2 0x15fdff5 32 0x131020c0404f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad15]⟩,⟨2,0x43fe7498a6d4c1fd5a,0x110111001112,[.raw 2 0x35d5f57 20 0x12902260a214c1f0a1a0a160a1301a50f013402]⟩,⟨2,0x4fe3b72b76b9819714,0x10110201110,[.raw 2 0x3dd7f57 21 0x12702143405330531052c0a24041e0211040e0f11]⟩,⟨2,0x29b3069a90c24bb78,0x101101011002,[.raw 2 0x375dd7f 14 0x12d020304012f02240223020c08]⟩,⟨2,0x544973c5f322f2c2fa,0x120001011011,[.raw 2 0x37fdd75 12 0x1310203040132012f012506]⟩,⟨2,0x737ceb2d527903664,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x7ad892d37267175e,0x101201111000,[.raw 2 0x377d57f 10 0x12c02012f0224020c06]⟩,⟨2,0x4ee3c953a9206f0f0a,0x111010000211,[.raw 2 0x3577ff5 10 0x12f020b040132020604]⟩,⟨2,0xa9a69b8ed36bffc0b0,0x1001000110002,[.raw 2 0x1f7f5ff 20 0x13402012902260a214c1f0a1a0a160a1301a50f]⟩,⟨2,0x97f818843eb161dbea,0x1001000111002,[.raw 2 0x1f7f57f 29 0x1340203040b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4631.length) := [(0x1820d3cbe6c050b28d4,3,13),(0x652ca92c6e25e7e02e4,3,14),(0xdc0a478b3361c0f5af0,3,15),(0x40e6200ac002b809e44,3,18),(0x544a10e46c2c15888,3,40),(0x12b877e0cb43b1c14a,3,43),(0x670b33a12120ef162ce,3,51),(0x341974fec6c17fe6758,6,20),(0xc3623c04329a9b78e,6,38),(0x1774bdae9d41816b64,13,49),(0x2af7e194f65f3069a0e,13,52),(0x1c946079859f8072238,14,14),(0x85911f8b4fbd511080,14,31),(0x2cc507f644e9ea6b6bc,14,50),(0x25d4e0bef4e6414b760,14,52),(0x100077276dccde7b7c4,15,50),(0x7a3f4047c23850a4b8,16,16),(0xa59e5b476cc42f8808,16,48),(0x5d4797b0ad62ce09008,16,49),(0x1221f462fa566257056,16,50),(0x8c329242fd6aa1844,17,17),(0x174cad16bee5dfc1920,17,45),(0x2c5b9ba327b76133de,17,50),(0x1b7c682d48d5e645dbc,17,52),(0x25d755d9a1ecb69bbce,18,45),(0xf8fc7bb62d9aaffe70,18,49),(0x268bc815d45ee56efc,18,50),(0x11936f2ba0db96058c8,19,50),(0x568e2a1d35db41814,20,25),(0x22c93316c65baab235c,20,35),(0x76fdaaa15a1167eae,23,38),(0x28417009bbd65d991e2,23,52),(0x26ee172b6368eaf7c8,24,25),(0x9d70cd5b1e89ef0ea,24,40),(0x62cad2255e9e3461e8,25,25),(0x9e11503bca96ba364,25,38),(0x752691c38482486ca8,25,52),(0xda3e3e142c08f7ea08,29,31),(0x1e1ca605318e7b667e4,31,45),(0x9bf5764d726bb16542,31,47),(0x11a2fa1e31e3f302cee,32,44),(0x23df327e1ee4d7f4c2,32,51),(0x14f74e9addb180a3732,33,45),(0x264a30cc1dd86ac1d40,33,49),(0x120d28eafaabb4fdb0,33,51),(0x11838437378d061b600,36,38),(0x854c3b2e5e7b8f94fee,36,47),(0x4ffd7be32b55d4319b4,36,48),(0x584a259444ad8335832,37,47),(0x76d7662d12725b57d7,37,52),(0x1149e4c68a287c5def,38,39),(0x2506dc0f984252b7c2,38,44),(0xb7d6939bddfd6b5f,38,52),(0xc595a44abd3c68c3d,40,49),(0x6dec8506c80884af91,41,49),(0x38e632128fdbae6dab,42,45),(0x6e127255a4da21fc1,42,52),(0xf13206e70ca631eb9,43,49),(0x28f6a2d0e5eec7f4cc,43,50),(0x3c3bd01011ab9dd892,43,51),(0xe7bfdc36b6e2bd7eb5,44,44),(0x1a65657c13554b8a1d7,44,51),(0x2ad515933d7e57b93,45,45),(0xa4796f23480e1804c3,45,48),(0x759a6f09d5ea53ce35f,48,50),(0x18419f8c24b53f93596,49,49),(0xefbb24128baaea4ee5,50,51),(0x287a0971218f215ac19,50,52),(0x61cb2610ae5f87ae391,52,52)]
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
theorem conclusion : AffineWireTree.Solves t4631 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4631

namespace W113Vega13.C08.N4633
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4633
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4633.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x29a88,0x1000100121100,[.raw 2 0x1fdf75f 30 0x1320204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a04920d0aad15]⟩,⟨2,52736,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013402]⟩,⟨2,13627,0x1001101111200,[.raw 2 0x1f5d57f 10 0x1320209020606013402]⟩,⟨2,0x2303a,0x110010000211,[.raw 2 0x35f7ff5 10 0x1340201320209020606]⟩,⟨2,59738,0x201101111000,[.raw 2 0x3f5d57f 8 0x12c020134020c04]⟩,⟨2,14243,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,74962,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x1ef78,0x110011000211,[.raw 2 0x35f5ff5 10 0x1340206040132020904]⟩,⟨2,60472,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704012e02]⟩,⟨2,83931,0x111011020011,[.raw 2 0x3575ff5 30 0x4f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a04920d0aad15013202]⟩,⟨2,34634,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,40747,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,49051,0x1101201011001,[.raw 2 0x177dd7d 12 0x12d020c0203060133020704]⟩,⟨2,48584,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,26386,0x1110001020011,[.raw 2 0x15fdff5 32 0x131020c0404f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a0492180aad15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4633.length) := [(6882,0,0),(11192,0,1),(12435,0,2),(11933,0,3),(10770,0,4),(12388,0,5),(11603,0,6),(11824,0,7),(11641,0,8),(10837,0,9),(10590,0,10),(12831,0,11),(11890,0,12),(6819,1,1),(13125,1,2),(11525,1,3),(11504,1,4),(11188,1,5),(11817,1,6),(11588,1,7),(11745,1,8),(11695,1,9),(11732,1,10),(11233,1,11),(11402,1,12),(6630,2,2),(11602,2,3),(10727,2,4),(11463,2,5),(11952,2,6),(11647,2,7),(11728,2,8),(11164,2,9),(11025,2,10),(11856,2,11),(11435,2,12),(5971,3,3),(12059,3,4),(11983,3,5),(11986,3,6),(0x10ee65,3,7),(11954,3,8),(12002,3,9),(11997,3,10),(11966,3,11),(11997,3,12),(0x11673a,3,13),(0x6568e,3,15),(0x406d6,3,29),(0x354ce,3,31),(0x1b3b64,3,39),(0x1e8dd,3,40),(0x299e0,3,41),(23613,3,43),(0x324620,3,44),(0x6a0f99,3,49),(0x4b86bf,3,52),(6648,4,4),(12090,4,5),(11503,4,6),(12192,4,7),(12061,4,8),(12593,4,9),(13070,4,10),(11231,4,11),(11964,4,12),(6255,5,5),(11233,5,6),(11236,5,7),(11475,5,8),(12017,5,9),(11820,5,10),(12313,5,11),(12446,5,12),(6784,6,6),(12913,6,7),(12734,6,8),(12084,6,9),(11833,6,10),(11968,6,11),(11533,6,12),(0x30da0,6,16),(0x11616d,6,44),(7038,7,7),(13039,7,8),(11119,7,9),(11902,7,10),(11281,7,11),(10538,7,12),(0x19d5f,7,40),(0x572b26,7,51),(6275,8,8),(11730,8,9),(12025,8,10),(11566,8,11),(11265,8,12),(6580,9,9),(12761,9,10),(11930,9,11),(12767,9,12),(6480,10,10),(11415,10,11),(12192,10,12),(6398,11,11),(12569,11,12),(0xb83eb,11,50),(6529,12,12),(0x37af6a,12,35),(19547,12,40),(0x2b30ad,12,49),(0x291f70,12,50),(0x3cb90,13,25),(6753,13,40),(0x238b1,13,51),(0x529fc,16,35),(682,16,38),(5679,16,43),(0x1e9aa,16,49),(66848,16,50),(83275,18,44),(0x2e0e7,18,45),(74245,23,44),(45152,24,25),(67072,25,25),(16475,25,40),(0x6d171,25,44),(0x642f1,25,47),(0x490bd,25,49),(24582,25,51),(0x4bf56,25,52),(47760,29,51),(94145,30,51),(81831,31,49),(0x1af3b9,35,45),(9694,36,43),(0xfcb63,36,47),(0x7a14c,36,49),(71131,36,51),(0x235303,36,52),(16695,37,40),(0xe5cd3,37,45),(0x42184,37,47),(0x1255e3,37,49),(0x7b480,37,51),(53,38,40),(10,40,40),(1054,40,44),(14053,40,45),(33257,40,52),(43538,42,49),(0x54acd,44,44),(0x129143,44,50),(0x184be6,44,51),(0xd60e4,45,45),(0x22fb5c,45,49),(0x66165,45,52),(0x80cca,48,50),(0x116bcf,49,49),(0x15a737,49,51),(0x1790fb,49,52),(0xb595b,51,51),(0x3b27c,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(784,![40,-12,11,0,-27,17,-14,-26,-17,-11,-25,27,16]),(656,![15,-16,-16,0,25,15,-40,14,-4,-23,1,-15,-16]),(615,![22,-1,15,0,-20,-13,25,40,20,-29,-22,-1,-29]),(62,![15,14,-18,0,-40,24,-4,11,-9,20,32,-10,-20])]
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
theorem conclusion : AffineWireTree.Solves t4633 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4633

namespace W113Vega13.C08.N4634
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4634
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4634.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,25252,0x1000100111200,[.raw 2 0x1fdf57f 30 0x1320204f12f192e04f12c1a2b0126028e1e0a1c141b141a04920e0ac615]⟩,⟨2,47649,0x1002101111000,[.raw 2 0x1fdd57f 8 0x13402012f020b04]⟩,⟨2,89281,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x25b2f,0x1000100121100,[.raw 2 0x1fdf75f 30 0x1320204f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a04920d0aad15]⟩,⟨2,0x27d88,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,66958,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x22780,0x110210000111,[.raw 2 0x35f7fd5 10 0x12f0224020b06013402]⟩,⟨2,15445,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,84514,0x1000110121100,[.raw 2 0x1fd775f 8 0x132020704012e02]⟩,⟨2,69710,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,48635,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,81646,0x111011020011,[.raw 2 0x3575ff5 30 0x4f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a04920d0aad15013202]⟩,⟨2,5781,0x112010000111,[.raw 2 0x35f7fd5 8 0x12f020b04013402]⟩,⟨2,6321,0x111001020011,[.raw 2 0x357dff5 8 0x12e020132020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4634.length) := [(3919,0,0),(6950,0,1),(7651,0,2),(7046,0,3),(6099,0,4),(6611,0,5),(6638,0,6),(8152,0,7),(7126,0,8),(7897,0,9),(7012,0,10),(6376,0,11),(6961,0,12),(2938,1,1),(7300,1,2),(7081,1,3),(7735,1,4),(6829,1,5),(6952,1,6),(6990,1,7),(8205,1,8),(7089,1,9),(6159,1,10),(7411,1,11),(6893,1,12),(2900,2,2),(7020,2,3),(8211,2,4),(6615,2,5),(8300,2,6),(6003,2,7),(6831,2,8),(6336,2,9),(7169,2,10),(8467,2,11),(6544,2,12),(3524,3,3),(7051,3,4),(7108,3,5),(7134,3,6),(7135,3,7),(7071,3,8),(7120,3,9),(7088,3,10),(7082,3,11),(7104,3,12),(0xda57c,3,13),(93118,3,16),(0xec79d,3,24),(0x495fe,3,26),(0x58d93,3,34),(0x39fc5,3,37),(0x1a9f1,3,40),(32692,3,41),(0x7dc2d,3,44),(0xbc92d,3,45),(0x193be0,3,46),(0x1845c3,3,47),(0x2ac8a2,3,48),(3212,4,4),(7915,4,5),(6053,4,6),(7563,4,7),(6788,4,8),(6917,4,9),(7138,4,10),(6196,4,11),(7502,4,12),(3650,5,5),(7511,5,6),(6550,5,7),(7444,5,8),(6544,5,9),(6691,5,10),(7801,5,11),(7003,5,12),(2957,6,6),(8118,6,7),(7211,6,8),(7653,6,9),(7011,6,10),(5881,6,11),(7535,6,12),(3854,7,7),(7272,7,8),(6740,7,9),(6526,7,10),(8434,7,11),(6271,7,12),(0x584fc,7,51),(3073,8,8),(6659,8,9),(7624,8,10),(7156,8,11),(7119,8,12),(3798,9,9),(7802,9,10),(7060,9,11),(7085,9,12),(3541,10,10),(6630,10,11),(7341,10,12),(3120,11,11),(7313,11,12),(0x2a2d7,11,43),(3611,12,12),(0x73dfd8,12,35),(1662,12,40),(62142,12,43),(26997,13,25),(8659,14,40),(0x3d03c,14,45),(8621,16,25),(0xa6f1a,16,36),(0x98821,16,49),(0x5b8b1,18,45),(0x62346,18,49),(72353,24,25),(0x76eef,24,35),(0x407ed,24,36),(0x3858a,24,51),(0x2f94f,25,34),(12494,25,40),(0x3286d,25,45),(0xbbf09,25,47),(52591,25,48),(0x54430,25,49),(0x27a82,30,44),(44247,30,48),(0x2ea72,31,44),(11245,31,45),(0x249c9,31,49),(31876,34,43),(0x361bc,34,49),(2143,35,38),(19145,35,40),(0x218ffd,35,45),(0x27fff,35,47),(0x907cc,35,50),(0x29598d,36,47),(0x1a4c71,36,48),(0x117a52,36,49),(15224,38,51),(950,40,43),(9965,40,45),(8400,40,49),(2950,40,50),(5884,40,51),(0x70f48,44,50),(0x1334b2,44,51),(0x2e0b7,44,52),(0x63efa,45,45),(0x3c807,45,47),(0x1adfb4,45,49),(70821,45,51),(0x13265f,45,52),(0xa70cc,47,49),(0xfd71e,47,51),(0x48c4e,49,49),(0x6a57a,49,51),(0x7b4f1,50,50),(0x97b5e,50,52),(0x4ca7a,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c791,![2,0,4,0,-2,-1,1,-3,-2,0,-3,2,3]),(747,![6,11,4,0,1,7,0,40,5,-21,-28,23,-18]),(923,![40,-8,-8,0,-19,-25,6,21,-3,25,7,-7,-8]),(3188,![5,40,-8,0,-13,12,3,4,-36,-12,25,-2,2]),(1377,![17,-1,-40,0,29,-15,38,-28,-2,-12,2,37,-13])]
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
theorem conclusion : AffineWireTree.Solves t4634 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4634

namespace W113Vega13.C08.N4637
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4637
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4637.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3b09c03,0x1211011000011,[.raw 2 0x1d75ff5 8 0x132020c04013002]⟩,⟨2,0x12c090f2,0x1101001010021,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,0x1e75cb5,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x4f2fd21,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x7fb381,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x5f9eafb,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013202]⟩,⟨2,0x2d44e00,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x3cf6cdb,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0xab06554,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x5990e27,0x1210010000111,[.raw 2 0x1df7fd5 8 0x133020c04012c02]⟩,⟨2,0xcbc31c,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x149b4a,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x817fc,0x110001020011,[.raw 2 0x35fdff5 26 0x13102012a01290128032614210a1f1e1a66180a140a13029815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4637.length) := [(0x55825,0,0),(0xaad55,0,1),(0xaad70,0,2),(0xaac1b,0,3),(0xaad48,0,4),(0xaa978,0,5),(0xaabd4,0,6),(0xaade8,0,7),(0xaac11,0,8),(0xaabb4,0,9),(0xaacaf,0,10),(0xaab89,0,11),(0xaad75,0,12),(0x55652,1,1),(0xaab8c,1,2),(0xaacd8,1,3),(0xaae76,1,4),(0xaad72,1,5),(0xaace1,1,6),(0xaaadc,1,7),(0xaad74,1,8),(0xaad4b,1,9),(0xaac56,1,10),(0xaabfa,1,11),(0xaad1f,1,12),(0x5550a,2,2),(0xaacfc,2,3),(0xaaa2c,2,4),(0xaaec2,2,5),(0xaae4a,2,6),(0xab17a,2,7),(0xaab2d,2,8),(0xaab58,2,9),(0xaadd0,2,10),(0xaaf81,2,11),(0xaa867,2,12),(0x55676,3,3),(0xaac43,3,4),(0xaacef,3,5),(0xaacdf,3,6),(0xaad10,3,7),(0xaacdd,3,8),(0xaad16,3,9),(0xaad0b,3,10),(0xaace0,3,11),(0xaad15,3,12),(0x15305060,3,16),(0x24d92e70,3,18),(0x10fe72c8,3,20),(0x1627af4c,3,22),(0xde734b1,3,28),(0x56188116,3,34),(0x15ef1f,3,40),(0x3427494,3,42),(0x36acc53f,3,49),(0x9d4107ed,3,50),(0x55654,4,4),(0xaaf1b,4,5),(0xaad4b,4,6),(0xaa9b0,4,7),(0xaad7b,4,8),(0xaad8d,4,9),(0xaac3a,4,10),(0xaac8a,4,11),(0xaacc2,4,12),(0x55748,5,5),(0xaabdd,5,6),(0xaa82b,5,7),(0xaad5d,5,8),(0xaad78,5,9),(0xaab8b,5,10),(0xaaaf9,5,11),(0xab009,5,12),(0x55659,6,6),(0xaac47,6,7),(0xaace3,6,8),(0xaaceb,6,9),(0xaac8a,6,10),(0xaacc0,6,11),(0xaad42,6,12),(0x1a3d5fc9,6,29),(0x67855df,6,32),(0x3ff9a9b,6,34),(0x371bfad0,6,37),(0x51201415,6,39),(0x7dfa9f,6,40),(0x20b30833f,6,44),(0xe448f56,6,45),(0xb1d1dbd0,6,47),(0x55caa,7,7),(0xaa6c9,7,8),(0xaa6a9,7,9),(0xaae92,7,10),(0xaae32,7,11),(0xaaa98,7,12),(0x512475f8,7,49),(0x558b1,8,8),(0xab199,8,9),(0xaac43,8,10),(0xaabea,8,11),(0xaae94,8,12),(0x558ae,9,9),(0xaac65,9,10),(0xaac0b,9,11),(0xaae4b,9,12),(0x556d4,10,10),(0xaac93,10,11),(0xaae1a,10,12),(0x5571d,11,11),(0xaab62,11,12),(0x557eb,12,12),(0x3a2680e,12,24),(0x5b7a8c79,12,25),(0x4746185,12,43),(0x3205a7a,14,25),(0x1c01c108,17,49),(0x169be44,18,23),(0xcd4a375,18,24),(0x311e108,18,25),(0x55bb1b,20,43),(0x65be3ed,20,45),(0x3223599,21,24),(0x4a0c7ba,22,24),(0x9d60c5,22,25),(0x12484201,23,36),(0x3556250,23,49),(0x2d61214,23,51),(0x16419348,23,52),(0x78b8fc9,24,52),(0x17f0811,25,32),(0xf826e4a,25,36),(0x2febb3d0,25,47),(0x2b59634,25,51),(0x1eb2421e,30,36),(0x1ab16bf1,31,49),(0x33414e9,32,45),(0x65efd9db,34,36),(0x4deabebb,35,36),(0x89f2146,35,44),(0x7f69a404,35,49),(0x2f0461a,36,40),(0xdbc2122,36,44),(0x1197d60,36,45),(0x4248844,36,47),(0x6684fd5d,36,50),(0xa47a4c6c,36,51),(0x9ba047,37,43),(0xa9eb5,38,43),(0x171d55d,38,47),(0x36911d,40,43),(0x2ade61b,40,47),(0x1fdd3e3,40,49),(0x426daac,43,44),(0x9b777d,43,49),(0x50dfff0,43,52),(0x11ee6f33,44,49),(0x31ff0386,45,49),(0x738e3a0a,47,50),(0x1cf8cc47,48,49),(0x2909cae8,49,51),(0x5cd14219,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x62141,![14,-17,8,0,-15,-26,-1,40,-11,-11,11,18,-14]),(0x8919e,![3,-7,-40,0,-14,36,10,6,1,1,5,15,-24]),(0x1308cd,![2,4,35,0,-1,-31,-1,40,-27,-27,0,2,-5]),(0x79236,![28,-3,-7,0,-5,-22,-12,17,17,17,4,-26,40]),(0x1ff4bb5,![0,1,0,0,1,-2,0,-4,3,3,0,-1,2]),(0x7f8d7,![2,8,4,0,13,-18,0,-40,26,26,-4,-6,16]),(0x1fc5c6,![17,9,1,0,5,-11,-5,12,-12,-12,14,-23,40]),(0xb4da2,![14,9,20,0,-18,-40,-1,23,11,11,3,-3,-21])]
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
theorem conclusion : AffineWireTree.Solves t4637 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4637

namespace W113Vega13.C08.N4640
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4640.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x241208a2dec7c,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x7fb7390598d0,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013302]⟩,⟨2,0xce5b2c69b3d4,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x83477352b9b8,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,0x114c28144c20,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x87ad180aef4c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013202]⟩,⟨2,0x4c7894891ff4,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020132020c04]⟩,⟨2,0x69e809375188,0x1101001210011,[.raw 2 0x177ddf5 14 0x1360133012d0223020c0a013402]⟩,⟨2,0x8497a59c7b14,0x10110201100,[.raw 2 0x3dd7f5f 14 0x1340201360133012d0223020c0a]⟩,⟨2,0x9e31b5f144d4,0x101201010011,[.raw 2 0x377ddf5 12 0x1360133012d060134020c04]⟩,⟨2,0x77f01c209eec,0x211011000011,[.raw 2 0x3d75ff5 8 0x132020130020c04]⟩,⟨2,0xee8cb768f400,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013402]⟩,⟨2,0x8ab23e6b7ae0,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020134020c04]⟩,⟨2,0x4b32c93bf80,0x110001020011,[.raw 2 0x35fdff5 26 0x13102012a01290128032614210a1f1e1a66180a140a13029815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4640.length) := [(0x45162908940c0,3,13),(0x4c80972a50260,3,16),(0x163d6417a1f80,3,18),(0x5979368c1ca8,3,22),(0x11cd4165ba358,3,26),(0x41026ac818a30,3,29),(0xf1741676f7808,3,34),(0x80d6845cd0b0,3,43),(0xe20d26fb8ac5c,3,50),(0x2a417253a5f998,3,51),(0x2428cb3dedd00,3,53),(0x2da9b484d8530,6,20),(0x1c2c0c3051c0,6,30),(0x1e71d7fa420f4c,6,44),(0x123da07e1a7a0c,6,50),(0x1a32c8eabb92c,6,53),(0x2ebab2715bd30,12,12),(0x1f54bca8e4b28,12,43),(0x87134e7cd628,13,49),(0x6ee4115e1da4,14,14),(0xb6a691e1726c,14,49),(0xdca6f9548f8,14,53),(0x1aea56bd20fe4,14,54),(0x21f932ab52d70,15,49),(0xebd53b931f8,16,25),(0x7308aac7210,16,36),(0x23ab7575508,16,43),(0x273caf25fc23c,16,49),(0x1a4f23814474,17,17),(0xdfe55b29a768,17,53),(0xdfe55b29a768,17,54),(0x879e7a7697ec,18,49),(0x89bdc6dbadb30,18,54),(0x2665de9a480d0,19,54),(0x17c4c7797e70,24,25),(0xbaf5a240e040,24,47),(0x5fe332767c74,24,49),(0x9c383fda58b8,24,51),(0x20234dd3f2b4,25,43),(0x3ce44d14a382c,25,47),(0x5994890008698,25,51),(0x10db1d7e526d4,27,49),(0x51ce27aafe78,29,45),(0x6c3f0a3a4f48,31,31),(0x3234220f4104,31,49),(0x7c48e5d0f69c,31,50),(0x1d5dcaeefe7d4,31,54),(0x7fc5ec3683c08,34,36),(0x299c93880d908,34,45),(0xa6375a948c2e0,35,36),(0x9a1da4696b164,35,54),(0x59da13dc80f10,36,36),(0xbcf2a46413430,36,50),(0x12017b5f07f254,36,51),(0xb7c1ab2502be4,36,52),(0x76e9f9787e6,40,43),(0x532f71fb100,42,54),(0xc19cf11de78c,43,44),(0x22dd0ba918a6,43,49),(0xe6f911f9974,43,50),(0x28f835c0f00e8,44,47),(0x3a5416f34ed84,45,45),(0x5ed4f6c4890f0,45,47),(0x4e14ad184d33c,45,48),(0x7dc152cda744a,45,49),(0x3d52c2ad8af48,45,50),(0xdb7000ed93bae,45,51),(0x44fd85443014a,45,54),(0xdf2d011a8bbaa,47,50),(0x8de55c307cfce,47,54),(0x3070d5dc7b42d,48,48),(0x3d2b49488a684,48,49),(0x45e011a27498,49,51),(0x95e9cca7baa6,49,53),(0x78f5d83943f87,51,51),(0x8c83e8a436644,52,52),(0x496801940b1ac,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4640 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4640

namespace W113Vega13.C08.N4643
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4643.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2d67dfd4acb78531938,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13402012d0223020c020108]⟩,⟨2,0x48f0b7c1ab13169f402,0x20110101100,[.raw 2 0x3fd775f 8 0x13402012e020c04]⟩,⟨2,0x1970c9b62eed3fa799e,0x100100111200,[.raw 2 0x37df57f 8 0x130020138020904]⟩,⟨2,0x1795410207c62e3369e,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,0x434ae3b9ae10e32de7e,0x1100101111200,[.raw 2 0x17dd57f 10 0x130020c020606012f02]⟩,⟨2,0x2e6a4ce007b8060349a,0x101201010011,[.raw 2 0x377ddf5 10 0x12d0201040134020c04]⟩,⟨2,0x15a0583e2cb2a05f912,0x101101010002,[.raw 2 0x375ddff 23 0x12d021938012b05271e242823101602120a1028034113]⟩,⟨2,0x14503694e50de6ffae2,0x101101011002,[.raw 2 0x375dd7f 10 0x12d0203040138022204]⟩,⟨2,0x9b83c3268ecb9d1826c,0x101201010001,[.raw 2 0x377ddfd 23 0x12d0205380535052714240a230219061402100a031913]⟩,⟨2,0x100d48df2a43b832dcee,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x84d86b9fcb89462ed2a,0x210110001110,[.raw 2 0x3dd7f57 10 0x13702012d0223020c06]⟩,⟨2,0x2d9dbec6b6de2bcff88,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013402]⟩,⟨2,0x3cd6cea05c964a3b6e0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x132020c04013002]⟩,⟨2,0x8d8c8137ea1fef4b9fc,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x7093024d35063996542,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020132020c04]⟩,⟨2,0x4468a546771357d0e4c,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x54d33d2f128e5c598c6,0x120001010011,[.raw 2 0x37fddf5 10 0x131020134020c020906]⟩,⟨2,0x6dc708ca1eb934d5a16,0x110001020011,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4643.length) := [(0x1ad7cd074e64fb04d484,1,17),(0x1c199e570ba625b069ac,3,13),(0x2c1c122e6f0e2cd76fa4,3,14),(0xb5d61f37fb4c3234104,3,15),(0x3f285989386531da5110,3,26),(0x102e7750b1b79be3852c,3,27),(0x1093b27ace5900fcbbe4,3,31),(0xb29f7a9ee73e4dd7364,3,40),(0x3f5d756c70fe7eb4926,3,41),(0x52faba2c3decacb38e4e,3,51),(0xa423c346d2774dd7064,12,43),(0xddab8e3c15c43078dd0,12,47),(0x105c029ef66e1076cd84,13,56),(0x4dbf810f23b8f53acae,14,49),(0x173134be64c65df907c2,14,56),(0xec70809968a9da93c1a,15,49),(0x2d81dbd5cb6570cf6550,16,36),(0xeb6bf3cb15506a9fec,16,49),(0xa506ef66b7f1455a3c,16,56),(0x372a09a80746ba04590,17,17),(0x1a781e6321dcf30ddd00,18,45),(0x8e64f03e2ef8fa9dd7a,20,56),(0x32bc85790e3a486b64c,22,45),(0xbcd056a4343fcb1fd66,23,45),(0x78d61aa160984bda30,24,24),(0xc415d9fb231853ef9dc,24,25),(0x1d6c8810d32870394412,24,54),(0x11d95d6d886be33cc8f4,24,55),(0x91534f7d4f2af5b7eaa,24,56),(0x7dcf3b300504f170c48,25,26),(0x1036395fabac016aef4,25,27),(0x52ad9ed5c68dd359dc,25,28),(0xa1c9bde18812a801740,25,30),(0x68053aac56bbc1a0ac,25,40),(0x266e4ae5f80cf168c,25,41),(0x18112334676df07288,25,42),(0x357ebcb3d4ae520b82,25,43),(0x1350a27255ba649d49e,25,44),(0xe827f3dae1e082c582c,25,47),(0x1ac091aed239fa98b1fc,25,54),(0x105cfdc511abcc818dbe,26,49),(0x1b851a563146dc06d79e,29,45),(0x120edf56c93d9740701e,29,56),(0x1e77ee2953fcafc1b1c,30,35),(0xa22159b6bd1ece09456,30,48),(0x1c592e2dcf5879c33828,30,49),(0x19d8a37a6d295c0468b8,31,49),(0x19eae828b28988f21c8,32,44),(0x1a640f56b97c4f54144c,33,44),(0xd4c57c57b87a97b459b8,35,36),(0x5724a97baf86eb7e8f2,35,55),(0x75a56ac76cb179f5214,36,52),(0x18ca880d8ad060607c49,37,47),(0x21bdfaab3f9a678ddda,38,48),(0xb88c1ecbbebf23106a,38,55),(0x3a8cdbce5f346bfdb0e,38,56),(0xf1f62bc43b0a39594,40,43),(0x1642b872129a539740e,40,45),(0x442d7c96162183efd0,40,47),(0x160865ed5adabc6a762,40,49),(0x2b5ba6781640af1f24c,41,49),(0x97a88d7f9b274324f6,42,49),(0x124f5a82aafd5941790,42,56),(0x39f59a00b9a0f0858c1,43,49),(0x20c576fb528d3181ab,43,50),(0x11e157dba79b0a85d45,43,54),(0x466c530c097e0b6d372,44,48),(0x5288e156c32324d093b9,47,50),(0x2c8972c0bd9cbafede56,49,51),(0x5d0edf53dda9c2c1f217,52,52),(0x17d3d0a3662e335bb67b,54,54),(0x551dd8bd53d559a4cb8b,54,55),(0x28e9e6a689355bd1e49e,55,55),(0x515d927bb4dc1b274818,55,56)]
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
theorem conclusion : AffineWireTree.Solves t4643 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4643

namespace W113Vega13.C08.N4645
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4645
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4645.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2cbf860e66a0,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0xbdc68eb92f4,0x1012011000111,[.raw 2 0x1df5fd5 10 0x12f020c020606013802]⟩,⟨2,0xea7da1fe7a4,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x15ae1518690,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013402]⟩,⟨2,0x1eb0b8d3ef78,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x212488241d0,0x101201010011,[.raw 2 0x377ddf5 10 0x12d0201040134020c04]⟩,⟨2,0x535ee828970,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013402]⟩,⟨2,0x658e9738f0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013202]⟩,⟨2,0x32e4a8b55328,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020132020c04]⟩,⟨2,0x13722dd0b08,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x3ea83fdbc88,0x1211011000011,[.raw 2 0x1d75ff5 8 0x132020c04013002]⟩,⟨2,0x35b6311c828,0x120001010011,[.raw 2 0x37fddf5 10 0x131020134020c020906]⟩,⟨2,0x1a1577d37150,0x110001020011,[.raw 2 0x35fdff5 26 0x13102012a01290128032614210a1f1e1a66180a140a13029815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4645.length) := [(0x43e9fa91451f0,1,1),(0x1b485174eaa0,1,17),(0x174d74ce1b268,1,57),(0x5071c4e81da0,3,13),(0x9b0c77256a60,3,18),(0x2bdcfb577250,3,24),(0x35e873606080,3,26),(0x80d415195770,3,27),(0xd86b7d33cef0,3,29),(0x15897bf83620,3,31),(0x312f8b095d8,3,38),(0xd47b33246e8,3,40),(0xea6f6df75e0,3,43),(0xf5510bd18e98,3,56),(0xc1e4e1c3f248,6,20),(0xa4dc4fb5448,6,21),(0x386aff20ca18,6,30),(0xafaf4d0a6ef8,6,39),(0x82b5218233b4,6,47),(0x678eb0a99628,6,52),(0x25f37ab57a870,6,57),(0x1c946b6c96bd0,12,36),(0x1f1ffe3c27488,12,45),(0x80b5e6667c00,12,57),(0xea1ed7bcae4,16,25),(0x895ecd650b20,16,36),(0x316ecf592710,18,45),(0x5bd96e250a0,20,36),(0x1db1ff3b8c0,20,43),(0x1998d44ede4c,21,49),(0x66c999d009c,24,25),(0x9b8d243f5b90,24,47),(0x31d534ab0be0,24,54),(0x3bf3531a0b8,25,29),(0xabb4c01d83c,25,31),(0x1d863f391a6,25,32),(0x67751082fc2a,25,36),(0x1df6cfd3ba1,25,40),(0xc9047d4801,25,42),(0x6fb591c5e4b,25,43),(0x44f0c5d4fe86,25,45),(0x189df48ce97,25,48),(0x199593a6e545,25,52),(0x391f0338693,25,53),(0x1bbd0a677234,27,49),(0x535a7ce75688,28,49),(0x322bc24981d8,29,45),(0x666e2cc30b30,29,47),(0xbdb20c38a050,32,36),(0x308e4941e300,32,49),(0x85d6aeae2968,35,44),(0xa116ee4ef380,35,56),(0xac0f05dff410,36,36),(0x6eef91a91b0,36,38),(0x68298bac4f0,36,40),(0x8a4363b6fe78,36,52),(0x49d3b9258920,36,53),(0x2c31aa87139e0,36,56),(0xaa17091a24b0,36,57),(0x377a1690eb70,39,48),(0x2259a3119c6,42,49),(0x3f6177f40d4,43,49),(0x74b30f37ba4,43,52),(0xb8fe9dc0698,43,56),(0x194a7a30db34,43,57),(0xc3bbbf7835b8,45,45),(0xc5b6378b93f0,45,47),(0xa0605a32720,47,47),(0x8334344aeb92,47,49),(0x19087972dd09c,47,52),(0x29936ce4b050,47,55),(0x2326bbef81c50,47,57),(0x75dcc535b23c,48,52),(0x25c61c1954e4,52,52),(0xa174d416e708,53,57),(0x5b585cc25fa0,54,55),(0x116eeb282fcb8,55,57),(0x75aa2190b014,57,57)]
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
theorem conclusion : AffineWireTree.Solves t4645 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4645

namespace W113Vega13.C08.N4646
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4646
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4646.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x813ac7949ac669b30,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x227622ac324c19ea2,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0xb7e50ee12c6434e4,0x1100101111200,[.raw 2 0x17dd57f 10 0x130020c020606012f02]⟩,⟨2,0x2c7b1d4abf611a74,0x101201010011,[.raw 2 0x377ddf5 10 0x12d0201040134020c04]⟩,⟨2,0x115d80fc446378f80,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013402]⟩,⟨2,0x91ddbb626f260fb9a,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020132020c04]⟩,⟨2,0x2c9dda91e571612e6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013202]⟩,⟨2,0xc7eeabf454b5723c4,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0x43915d5007393f620,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x1147cfafdd124d630,0x1102100111000,[.raw 2 0x17df57f 10 0x138020c04012f020604]⟩,⟨2,0xd50743a172ae5c2a0,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x3641c80d72be181ea,0x110010000211,[.raw 2 0x35f7ff5 10 0x133020139020c020606]⟩,⟨2,0xa0f93eac56b6041a4,0x110011000211,[.raw 2 0x35f5ff5 10 0x1330206040139020c04]⟩,⟨2,0x2330afdaa24fecdb8,0x20110101100,[.raw 2 0x3fd775f 8 0x13402012e020c04]⟩,⟨2,0x69c83a99c31faf62,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13402012d0223020c020108]⟩,⟨2,0x2c63a906d11b10654,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0xcb4628607ea638f8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x2827c26229112561c,0x112011000011,[.raw 2 0x35f5ff5 8 0x132020139020c04]⟩,⟨2,0x86372748be48ace2,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x7620b46db75fd7832,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020134020c04]⟩,⟨2,0x5fb5f43eb7897e3e0,0x110001020011,[.raw 2 0x35fdff5 26 0x13102012a01290128032614210a1f1e1a66180a140a13029815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4646.length) := [(0x677bffcb1131ae6a00,3,13),(0xe6a20298c9dd81530,3,15),(0x19ea2a844a425a3644,3,16),(0x67f56cb88691dc2c84,3,18),(0x593ea566a0e45fe820,3,30),(0x2bb67586463e7e45d4,3,31),(0x182c7bea9df87d546,3,40),(0x350a99520b36c0ff0,3,41),(0x4534d4ded547ba528,3,42),(0x815d7bae6746f2150,3,43),(0x2c27a93824ce08541c,6,29),(0xa770c244ed5520e10,6,30),(0x7852e572b03de0572,6,42),(0x23bdeb3696be317e0c,6,56),(0x539f96cdf55b8084c,12,17),(0x66db61466d3527ad4e,12,45),(0x9d5fb9ef1c822fe762,12,56),(0x80cbe92dde2d7516,13,49),(0x489c7724da40d0cd0c,16,36),(0xea47b11d08f97deda,16,57),(0x187739f189f1156022,17,49),(0x830d376d14f2a43a8,18,45),(0x19877248f0cf561924,18,49),(0x7a684a679f72fdc2c,20,25),(0xfbb7face0a2591f08,20,57),(0x7679b2adab850ee8,21,25),(0x188d2e7401f45ff8f0,22,36),(0x195043ded7948d3ebe,22,45),(0x3e1857e2c43251478,23,25),(0x9fe0f99106f027378,23,45),(0x676e298a4901a3466,24,49),(0xacf91b6b337a88d8,25,25),(0xf7cd8e6259f44fec,25,29),(0x18e563ac674729088,25,32),(0x4130c05eeea35dcb4,25,36),(0x69b26b797b0d53a6e,25,39),(0x8a3d2579cb4fb25e,25,42),(0x32c881ce540ed28aa,25,43),(0xa5903f048b2ef9b54,25,52),(0x78064ed0a85709ff4,25,57),(0xa6986f3b5f869d5ec,26,36),(0xa3fa860f9e728cba,26,49),(0xfd8595fa1557336,29,49),(0x2a41f190f1e5763458,30,36),(0x71f08e57bfb207656,30,57),(0x23ff172e4f429b772a,31,49),(0x1fdefe0fd943a0e924,33,49),(0x3f55b5d9c991b3a2c,36,38),(0x3ac5c56587311d4f0,36,41),(0x3a51f2bf8f322ee00,36,42),(0x5aa9ba128d4c1e97fe,36,54),(0x5964beb1cf8edeb53e,36,56),(0x107cbbb301c1dba1,40,43),(0xa46764ddd2584591,40,47),(0x10471567743164801,40,49),(0x6543b0cbb04f5277c,41,49),(0x6afa9c60f251e852,43,50),(0x273e46f3b0f9b26bb,43,52),(0x287ffd5557a6d37ae,43,54),(0x21805d7f101154b7e,43,55),(0x3e0da260a24e34352,43,56),(0x5ed366fef9abd51a78,44,57),(0x6f0412a7f6c09a3262,45,45),(0x8fe2641121b2f56737,47,50),(0x1ed93984c1b8aaa66,47,54),(0x46d2505df0733ae55,47,56),(0x8e0ba15847973297f,49,55),(0x2ca0f647c77bd246d4,49,56),(0x3446666c6de2659111,52,52),(0x44ccc9db3bd0eff692,56,57)]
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
theorem conclusion : AffineWireTree.Solves t4646 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4646

namespace W113Vega13.C08.N4647
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4647
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4647.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xe42d85a516ec9fb9c,0x110010000112,[.raw 2 0x35f7fd7 21 0x133020f37052d0a24022102170414021214031411]⟩,⟨2,0xe48b6251810f2cd8a,0x110010001112,[.raw 2 0x35f7f57 25 0x1330203046437192d012b012a64240a1d0a1714140a117d13]⟩,⟨2,0xae71ab248ca3a2ea8,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020137020b04]⟩,⟨2,0xba95ad11739beb584,0x1001101111002,[.raw 2 0x1f5d57f 21 0xf37052d0a24022102170414021214031411013302]⟩,⟨2,0x4dd095c91565351b4,0x20110101100,[.raw 2 0x3fd775f 8 0x13402012e020c04]⟩,⟨2,0x56eb746882d485bc8,0x120001010011,[.raw 2 0x37fddf5 30 0x1310223372336193532340f2f0a2d02260a173a1410120a0e140301a019]⟩,⟨2,0xbd2d8f13f0d7da4f6,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020134020c04]⟩,⟨2,0x2eb95912baa390a508,0x110001020011,[.raw 2 0x35fdff5 26 0x13102012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x169b47aa02e475cf30,0x211011000011,[.raw 2 0x3d75ff5 8 0x132020130020c04]⟩,⟨2,0x1b7ede71ce51aef22c,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,0xd0833b2c781aae518,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020132020c04]⟩,⟨2,0x41ae6079a34909b18,0x1200100111100,[.raw 2 0x1fdf55f 8 0x130020c04013202]⟩,⟨2,0x1480ab0cade86f51f0,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x291e484b0eb9b8954,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x14d7d01a71d698df76,0x1001001210001,[.raw 2 0x1f7ddfd 25 0x1370205330a320a300a27041e021d021c021a021808102315]⟩,⟨2,0x22988674008bb9c68,0x1101001210001,[.raw 2 0x177ddfd 8 0x137020b04012702]⟩,⟨2,0xfb565cc9b8da75790,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,0x888495d6e7f1ef53e,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x75bac11e820601b00,0x110110201100,[.raw 2 0x35d7f5f 23 0x1e3605341930052c01280a1e0a1402103c110137020104]⟩,⟨2,0x815de4446bd206bee,0x110110201110,[.raw 2 0x35d7f57 25 0x5330a320a300a27041e021d021c021a021808102315013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4647.length) := [(0x1a4e89ddc9a2b612b4,1,16),(0xbb812e8708fe10652c,1,17),(0xab5481cb50cdd4e0fc,3,13),(0x1b311cb20c5f3eb7ec,3,14),(0x1bee397bcb7c7c0dd8,3,17),(0x111f04859e86b0ba38,3,19),(0xb6e65deb4f00ccbbf0,3,26),(0x5d914a1976a8e6ee68,3,27),(0xc4c98deb062ed0b28,3,38),(0x26c881712f824d13d2,3,40),(0x64a3dd51935f88b76,3,43),(0x17088e6339569d8cd0,6,31),(0xa852a3a2c76b754d0,6,38),(0xcccb5c4c35eeefaf64,6,47),(0x3b1e904bdb3c0981a,12,43),(0xe3bcf503ef9d5cc6c4,12,47),(0x5de55a89ebaa66efa,13,45),(0x2d62f5c4122f8d0b0e,13,55),(0xf7ed78b364c56465c,14,14),(0xc8d4f05a709612578,14,31),(0x4978649230dd7edb02,14,49),(0x8ea8ed720fa1b58a40,16,49),(0xef9b0d28af561b0e4,17,17),(0x5f9c3001dcc6bff92,17,45),(0x66bed51bfb3e98f08,18,45),(0x8bc4d4a845c24d5a,18,49),(0x2d62f5c4122f8d0b0e,18,55),(0x796b77e86d188f4254,20,36),(0x80b536dffb13667528,22,36),(0x38605153dc41b5a15c,23,45),(0x2092c3975512f75c0c,24,25),(0x20558c6f75934fb94,24,45),(0xa439e70a7beb536fe2,24,54),(0x1a4a881b824273b410,25,25),(0xf47d43f810ed44ea,25,43),(0x14b84f60cd702081e4,25,45),(0x5bf372bb5fbabab200,25,47),(0x1d75a4ee99bc4ba934,25,52),(0x83e6c576d10eea886,25,54),(0xe40bcb781f1f51ea6,25,55),(0x12503205c427753b38,28,36),(0x2e63521677f691b258,29,44),(0x1234cb55e1a471f51e,29,45),(0x142db2ddf71b15bfe6,30,39),(0x169faa20e9635050a0,30,47),(0xbed7239062a587c10,30,52),(0xd8e61fb152ce68162,31,47),(0x683a150c15e7fe798a,31,49),(0x2039889b7bf398395a,33,44),(0x207b81cdbf69ca5260,33,49),(0x72948be96c1a8e8be,36,38),(0xa4289f176fcd2b840,36,40),(0x863841db6f67e6296,36,41),(0x35c6ba4897f9fddf6e,36,50),(0x2a31ceb7731c280926,36,52),(0x334f15052d826ed2e,38,47),(0x29546b7045646896b,40,49),(0x606897169a7995cf1,40,55),(0xaa697628a280a7b78,41,49),(0xfc0a07b2ec088cca,42,49),(0x14b71083060398801,43,45),(0x5ec53b78483755fa0,43,49),(0x2ce006bb499d982,43,50),(0x8fa6b17f171e621f,43,54),(0x117866da311a1207a8,44,55),(0x62cbe67e3b42500e6d,45,45),(0x83944241a6e9138e0f,45,55),(0x2815713329b7208eaca,47,50),(0x18aa9bfd518acae6e3,48,48),(0x86f0fbc9fc9e391c45,49,49),(0xf992b2e664ee8f4c4b,51,53),(0x15ea3f62f8766ff86d,52,52)]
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
theorem conclusion : AffineWireTree.Solves t4647 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4647

namespace W113Vega13.C08.N4648
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4648.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3dc27,0x211011000011,[.raw 2 0x3d75ff5 8 0x132020130020c04]⟩,⟨2,26478,0x1211011000011,[.raw 2 0x1d75ff5 8 0x132020c04013002]⟩,⟨2,14371,0x1100100211100,[.raw 2 0x17dfd5f 10 0x130020c040135020a04]⟩,⟨2,0x3cc17,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020134020c04]⟩,⟨2,7406,0x1011011000211,[.raw 2 0x1d75ff5 10 0x12f020c020606013002]⟩,⟨2,18824,0x110101010002,[.raw 2 0x35dddff 20 0x1340131012d020c0801350130012f040c02030a]⟩,⟨2,22264,0x1110101010002,[.raw 2 0x15dddff 20 0x1340131012d040c0801350130012f020c02030a]⟩,⟨2,25617,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,19320,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,25572,0x201101111000,[.raw 2 0x3f5d57f 8 0x12c020133020c04]⟩,⟨2,0x35b45,0x210010000111,[.raw 2 0x3df7fd5 8 0x13302012c020c04]⟩,⟨2,39656,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013302]⟩,⟨2,8249,0x12010000111,[.raw 2 0x3df7fd5 8 0x12f02012c020c04]⟩,⟨2,54187,0x110001020011,[.raw 2 0x35fdff5 24 0x13102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,16260,0x110001011012,[.raw 2 0x35fdd77 18 0x131020304013501340130012f012d060c0c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4648.length) := [(16477,0,0),(32321,0,1),(32178,0,2),(31928,0,3),(32904,0,4),(32089,0,5),(32088,0,6),(31854,0,7),(31918,0,8),(31915,0,9),(31962,0,10),(31936,0,11),(31972,0,12),(15963,1,1),(31907,1,2),(32261,1,3),(32197,1,4),(31604,1,5),(0x2d340,1,6),(32465,1,7),(32662,1,8),(32779,1,9),(31945,1,10),(32435,1,11),(32245,1,12),(86786,1,14),(0x216cd9,1,45),(15992,2,2),(32298,2,3),(32284,2,4),(31753,2,5),(32334,2,6),(32328,2,7),(32637,2,8),(32770,2,9),(31954,2,10),(32340,2,11),(32264,2,12),(16132,3,3),(31926,3,4),(32259,3,5),(32278,3,6),(32280,3,7),(32302,3,8),(32276,3,9),(32269,3,10),(32265,3,11),(32285,3,12),(0x38527,3,16),(27407,3,18),(0x42c0f,3,20),(0x8d1b6,3,22),(0xc6598,3,26),(0x4743e,3,27),(0x3f065,3,28),(8640,3,37),(98793,3,41),(0x19bb03,3,46),(0x1eac7f,3,50),(16305,4,4),(32299,4,5),(31897,4,6),(32170,4,7),(31619,4,8),(31386,4,9),(32382,4,10),(31926,4,11),(31970,4,12),(16328,5,5),(32173,5,6),(32127,5,7),(32092,5,8),(32107,5,9),(32309,5,10),(32099,5,11),(32251,5,12),(0xf423a,6,6),(32569,6,7),(32002,6,8),(32045,6,9),(32385,6,10),(32235,6,11),(32252,6,12),(71699,6,17),(0x54bd3,6,20),(0xc565e,6,29),(0xb8e9b,6,45),(15887,7,7),(32645,7,8),(32752,7,9),(31938,7,10),(32316,7,11),(32271,7,12),(0x1f50cc,7,47),(16040,8,8),(32016,8,9),(32453,8,10),(32339,8,11),(32277,8,12),(15906,9,9),(32616,9,10),(32408,9,11),(32309,9,12),(16024,10,10),(32222,10,11),(32256,10,12),(16146,11,11),(32287,11,12),(16134,12,12),(0x6d7f2,12,15),(0x13cc7b,12,19),(0xf1d92,12,23),(94061,12,25),(0x1b25e7,12,39),(22249,12,41),(0x41594,13,49),(0x22a66,13,51),(0xa1035,13,53),(0xa38df,15,49),(0x78b92,16,36),(15119,17,17),(0x46c1c,17,44),(0x974a9,18,36),(0x753f3,18,49),(0x24fba,19,49),(0x225d5,20,45),(0x25e2f,20,51),(0x7cd1c,20,53),(0x95fe7,22,36),(0xa6665,24,45),(0x83b2b,24,47),(0x503f9,24,51),(0x3206d,24,53),(7256,25,43),(0x49ef4,25,45),(0xa032a,25,47),(31326,25,51),(0x8ff6a,27,49),(0x19c05,27,53),(80434,28,49),(0x3fa4e,28,53),(0x732e5,29,45),(0x1a2b3,29,53),(0x198465,34,36),(0x124dbd,34,53),(0x54ad1,35,53),(0x2f4d81,36,50),(0x21642f,36,51),(0x41688f,36,52),(20340,38,47),(14725,38,53),(18,43,43),(55597,43,44),(16264,43,49),(0xbc7b8,44,53),(50248,45,49),(0x305089,47,50),(0x90d42,48,49),(0x4ecc9,48,52),(0x7a436,49,51),(0x5bfdc,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(635,![11,-19,-25,0,40,-7,-6,-18,11,29,-27,-9,0]),(1656,![23,-28,-17,0,1,-19,-23,40,-11,-11,7,2,0]),(295,![5,26,19,0,-13,-40,3,16,16,16,-8,13,0]),(306,![9,-40,-30,0,14,-15,35,-14,33,33,-17,7,0])]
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
theorem conclusion : AffineWireTree.Solves t4648 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4648

namespace W113Vega13.C08.N4649
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4649
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4649.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x29fd5,0x110210000111,[.raw 2 0x35f7fd5 23 0x14321430282f142d012b5024021b1210080e4113013302]⟩,⟨2,65711,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,37436,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x19330,0x1001201111000,[.raw 2 0x1f7d57f 23 0x1330214321430282f142d012b5024021b1210080e4113]⟩,⟨2,14693,0x112010000111,[.raw 2 0x35f7fd5 8 0x12f020b04013302]⟩,⟨2,0x1c512,0x112011000011,[.raw 2 0x35f5ff5 12 0x1320201330130012f020c08]⟩,⟨2,23607,0x211011000011,[.raw 2 0x3d75ff5 8 0x132020130020c04]⟩,⟨2,11422,0x100100121100,[.raw 2 0x37df75f 14 0x1300201330131012f020c02070a]⟩,⟨2,53287,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x206f9,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,14131,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x19240,0x200100111100,[.raw 2 0x3fdf55f 8 0x130020132020c04]⟩,⟨2,3532,0x1002100111100,[.raw 2 0x1fdf55f 12 0x1330130012f020c08013202]⟩,⟨2,99992,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,49167,0x110001020011,[.raw 2 0x35fdff5 26 0x13102012a02290128022614210a1f1e1a66180a140a11029815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4649.length) := [(2440,0,0),(5662,0,1),(6193,0,2),(6087,0,3),(4684,0,4),(6579,0,5),(6383,0,6),(4971,0,7),(4273,0,8),(7073,0,9),(5151,0,10),(6175,0,11),(6632,0,12),(3340,1,1),(6824,1,2),(5522,1,3),(5000,1,4),(4721,1,5),(5213,1,6),(5998,1,7),(6789,1,8),(4246,1,9),(5553,1,10),(6313,1,11),(5208,1,12),(0x74f3f,1,24),(0x3e080,1,48),(3716,2,2),(5413,2,3),(4728,2,4),(4564,2,5),(5459,2,6),(5374,2,7),(6377,2,8),(4542,2,9),(4784,2,10),(6636,2,11),(5740,2,12),(2702,3,3),(5902,3,4),(5316,3,5),(5551,3,6),(5601,3,7),(5821,3,8),(5417,3,9),(5572,3,10),(0x88eebc,3,11),(5521,3,12),(0x358a4,3,13),(62421,3,14),(0x2067a,3,16),(76899,3,24),(0xafcf0,3,37),(0x24fb8,3,43),(0x80d17,3,45),(0x6e609,3,50),(2503,4,4),(6099,4,5),(6142,4,6),(6018,4,7),(5962,4,8),(6533,4,9),(6184,4,10),(5234,4,11),(5983,4,12),(2553,5,5),(5696,5,6),(5667,5,7),(6290,5,8),(5765,5,9),(5646,5,10),(4946,5,11),(5738,5,12),(2845,6,6),(5060,6,7),(4938,6,8),(5991,6,9),(5177,6,10),(5519,6,11),(5884,6,12),(0x714f4,6,34),(0x28dbe7,6,45),(0x73675,6,49),(3209,7,7),(6115,7,8),(4718,7,9),(6438,7,10),(5396,7,11),(4686,7,12),(0xeabc6,7,34),(0x1b1603,7,47),(2530,8,8),(4586,8,9),(6181,8,10),(5973,8,11),(4513,8,12),(3454,9,9),(4988,9,10),(4976,9,11),(6367,9,12),(3309,10,10),(5102,10,11),(4742,10,12),(3084,11,11),(5692,11,12),(3133,12,12),(0x5045a,12,25),(0x159c5c,12,35),(84917,12,43),(0x281c30,12,50),(0x2dc6d,13,49),(0x2dee3,14,45),(22223,14,49),(5633,15,49),(87298,16,25),(78511,16,31),(0xe58ff,16,36),(30766,16,43),(0x6b440,16,49),(0x975ae,19,49),(13464,20,35),(10240,24,25),(0x5a8f4,24,35),(0x17df9a,24,36),(0x228e6,24,47),(0x615f0,24,51),(94625,25,34),(5827,25,40),(5866,25,43),(0x86700,25,47),(0x2de42,25,48),(0x2f80c,29,35),(0x3be95,30,47),(0x3f4d3,30,49),(12243,31,34),(0x7d3d8,31,49),(0x3a8ad,31,50),(99306,32,49),(0x8da3d,34,35),(33409,34,43),(0x229eab,35,45),(0x2d38c,35,47),(0x43bda,35,51),(11919,36,40),(0x9e59a,36,47),(0x212fe3,36,48),(0x2ea3c5,36,50),(0x64da5,39,39),(0x66b2c,39,48),(33203,40,49),(3833,41,49),(2953,43,43),(30439,43,45),(55576,43,50),(0x429b9,44,47),(0x172a5e,45,45),(0x1875c2,47,50),(0x1cbee,47,51),(0x67fd6,48,48),(0x78e55,48,50),(0x2f9f4,49,49),(0xc9a7c,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(495,![23,15,40,-2,-20,-12,9,-25,-11,4,-35,24,23]),(12654,![2,0,-1,2,2,-1,-3,4,-2,-2,-1,2,2]),(228,![25,-36,-29,-1,17,11,13,-21,-29,40,-11,-16,21]),(630,![26,-13,-13,-9,-9,-29,5,5,40,-4,-3,-8,9])]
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
theorem conclusion : AffineWireTree.Solves t4649 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4649

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve4649 : AffineWireTree.Solves t4649 goal := N4649.conclusion
theorem solve4648 : AffineWireTree.Solves t4648 goal := N4648.conclusion
theorem solve4647 : AffineWireTree.Solves t4647 goal := N4647.conclusion
theorem solve4646 : AffineWireTree.Solves t4646 goal := N4646.conclusion
theorem solve4645 : AffineWireTree.Solves t4645 goal := N4645.conclusion
theorem solve4644 : AffineWireTree.Solves t4644 goal := AffineWireTree.combine t4644 l4644 goal solve4645 solve4646
theorem solve4643 : AffineWireTree.Solves t4643 goal := N4643.conclusion
theorem solve4642 : AffineWireTree.Solves t4642 goal := AffineWireTree.combine t4642 l4642 goal solve4643 solve4644
theorem solve4641 : AffineWireTree.Solves t4641 goal := AffineWireTree.combine t4641 l4641 goal solve4642 solve4647
theorem solve4640 : AffineWireTree.Solves t4640 goal := N4640.conclusion
theorem solve4639 : AffineWireTree.Solves t4639 goal := AffineWireTree.combine t4639 l4639 goal solve4640 solve4641
theorem solve4638 : AffineWireTree.Solves t4638 goal := AffineWireTree.combine t4638 l4638 goal solve4639 solve4648
theorem solve4637 : AffineWireTree.Solves t4637 goal := N4637.conclusion
theorem solve4636 : AffineWireTree.Solves t4636 goal := AffineWireTree.combine t4636 l4636 goal solve4637 solve4638
theorem solve4635 : AffineWireTree.Solves t4635 goal := AffineWireTree.combine t4635 l4635 goal solve4636 solve4649
theorem solve4634 : AffineWireTree.Solves t4634 goal := N4634.conclusion
theorem solve4633 : AffineWireTree.Solves t4633 goal := N4633.conclusion
theorem solve4632 : AffineWireTree.Solves t4632 goal := AffineWireTree.combine t4632 l4632 goal solve4633 solve4634
theorem solve4631 : AffineWireTree.Solves t4631 goal := N4631.conclusion
theorem solve4630 : AffineWireTree.Solves t4630 goal := N4630.conclusion
theorem solve4629 : AffineWireTree.Solves t4629 goal := N4629.conclusion
theorem solve4628 : AffineWireTree.Solves t4628 goal := N4628.conclusion
theorem solve4627 : AffineWireTree.Solves t4627 goal := AffineWireTree.combine t4627 l4627 goal solve4628 solve4629
theorem solve4626 : AffineWireTree.Solves t4626 goal := N4626.conclusion
theorem solve4625 : AffineWireTree.Solves t4625 goal := N4625.conclusion
theorem solve4624 : AffineWireTree.Solves t4624 goal := AffineWireTree.combine t4624 l4624 goal solve4625 solve4626
theorem solve4623 : AffineWireTree.Solves t4623 goal := AffineWireTree.combine t4623 l4623 goal solve4624 solve4627
theorem solve4622 : AffineWireTree.Solves t4622 goal := N4622.conclusion
theorem solve4621 : AffineWireTree.Solves t4621 goal := N4621.conclusion
theorem solve4620 : AffineWireTree.Solves t4620 goal := AffineWireTree.combine t4620 l4620 goal solve4621 solve4622
theorem solve4619 : AffineWireTree.Solves t4619 goal := N4619.conclusion
theorem solve4618 : AffineWireTree.Solves t4618 goal := N4618.conclusion
theorem solve4617 : AffineWireTree.Solves t4617 goal := AffineWireTree.combine t4617 l4617 goal solve4618 solve4619
theorem solve4616 : AffineWireTree.Solves t4616 goal := AffineWireTree.combine t4616 l4616 goal solve4617 solve4620
theorem solve4615 : AffineWireTree.Solves t4615 goal := N4615.conclusion
theorem solve4614 : AffineWireTree.Solves t4614 goal := AffineWireTree.combine t4614 l4614 goal solve4615 solve4616
theorem solve4613 : AffineWireTree.Solves t4613 goal := AffineWireTree.combine t4613 l4613 goal solve4614 solve4623
theorem solve4612 : AffineWireTree.Solves t4612 goal := AffineWireTree.combine t4612 l4612 goal solve4613 solve4630
theorem solve4611 : AffineWireTree.Solves t4611 goal := AffineWireTree.combine t4611 l4611 goal solve4612 solve4631
theorem solve4610 : AffineWireTree.Solves t4610 goal := AffineWireTree.combine t4610 l4610 goal solve4611 solve4632
theorem solve4609 : AffineWireTree.Solves t4609 goal := AffineWireTree.combine t4609 l4609 goal solve4610 solve4635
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
    have v3354 : Valid t3354 x := by
      refine push_valid 38 t1212 ⟨negLinear l1212, true⟩ x v1212 ?_
      change 0 < evalLinear (negLinear l1212) x
      rw [evalLinear_neg, e1212]
      exact neg_pos.mpr (hneg 5294 (by decide))
    have e3354 : evalLinear l3354 x = signedMass w 3667 := eval_mask w 3667 l3354 (by decide +kernel)
    have v3355 : Valid t3355 x := by
      refine push_valid 38 t3354 ⟨l3354, false⟩ x v3354 ?_
      change 0 ≤ evalLinear l3354 x
      rw [e3354]
      exact hpos 3667 (by decide)
    have e3355 : evalLinear l3355 x = signedMass w 6520 := eval_mask w 6520 l3355 (by decide +kernel)
    have v4607 : Valid t4607 x := by
      refine push_valid 38 t3355 ⟨negLinear l3355, true⟩ x v3355 ?_
      change 0 < evalLinear (negLinear l3355) x
      rw [evalLinear_neg, e3355]
      exact neg_pos.mpr (hneg 6520 (by decide))
    have e4607 : evalLinear l4607 x = signedMass w 2364 := eval_mask w 2364 l4607 (by decide +kernel)
    have v4608 : Valid t4608 x := by
      refine push_valid 38 t4607 ⟨l4607, false⟩ x v4607 ?_
      change 0 ≤ evalLinear l4607 x
      rw [e4607]
      exact hpos 2364 (by decide)
    have e4608 : evalLinear l4608 x = signedMass w 3155 := eval_mask w 3155 l4608 (by decide +kernel)
    have v4609 : Valid t4609 x := by
      refine push_valid 38 t4608 ⟨l4608, false⟩ x v4608 ?_
      change 0 ≤ evalLinear l4608 x
      rw [e4608]
      exact hpos 3155 (by decide)
    exact solve4609 x (fun j => hw.nonneg _) (weights_mass w hw) v4609
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
