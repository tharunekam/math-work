import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1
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
def t5776 := AffineClosure.negative t3354 l3354
def l5776 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t5954 := AffineClosure.negative t5776 l5776
def l5954 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t5955 := AffineClosure.positive t5954 l5954
def l5955 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t6079 := AffineClosure.negative t5955 l5955
def l6079 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t6080 := AffineClosure.positive t6079 l6079
def l6080 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t6081 := AffineClosure.positive t6080 l6080
def l6081 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6082 := AffineClosure.positive t6081 l6081
def l6082 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t6083 := AffineClosure.positive t6082 l6082
def l6083 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t6084 := AffineClosure.positive t6083 l6083
def l6084 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t6085 := AffineClosure.positive t6084 l6084
def l6085 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t6086 := AffineClosure.positive t6085 l6085
def t6087 := AffineClosure.negative t6085 l6085
def t6088 := AffineClosure.negative t6084 l6084
def t6089 := AffineClosure.negative t6083 l6083
def l6089 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6090 := AffineClosure.positive t6089 l6089
def t6091 := AffineClosure.negative t6089 l6089
def t6092 := AffineClosure.negative t6082 l6082
def t6093 := AffineClosure.negative t6081 l6081
def t6094 := AffineClosure.negative t6080 l6080
def l6094 : Linear 13 := ![-1,-1,1,1,1,1,1,1,-1,1,-1,-1,1]
def t6095 := AffineClosure.positive t6094 l6094
def l6095 : Linear 13 := ![-1,1,1,-1,-1,1,1,1,-1,1,-1,-1,1]
def t6096 := AffineClosure.positive t6095 l6095
def l6096 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6097 := AffineClosure.positive t6096 l6096
def l6097 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,-1,-1,1,-1]
def t6098 := AffineClosure.positive t6097 l6097
def t6099 := AffineClosure.negative t6097 l6097
def t6100 := AffineClosure.negative t6096 l6096
def t6101 := AffineClosure.negative t6095 l6095
def l6101 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,1]
def t6102 := AffineClosure.positive t6101 l6101
def l6102 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t6103 := AffineClosure.positive t6102 l6102
def t6104 := AffineClosure.negative t6102 l6102
def t6105 := AffineClosure.negative t6101 l6101
def t6106 := AffineClosure.negative t6094 l6094
def t6107 := AffineClosure.negative t6079 l6079
def l6107 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t6108 := AffineClosure.positive t6107 l6107
def l6108 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t6109 := AffineClosure.positive t6108 l6108
def l6109 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t6110 := AffineClosure.positive t6109 l6109
def t6111 := AffineClosure.negative t6109 l6109
def l6111 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t6112 := AffineClosure.positive t6111 l6111
def t6113 := AffineClosure.negative t6111 l6111
def t6114 := AffineClosure.negative t6108 l6108
def t6115 := AffineClosure.negative t6107 l6107
end W113Vega13.C08

namespace W113Vega13.C08.N6086
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6086
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6086.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2c0f089b07be503aae0234,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x133020132012f012e020a08]⟩,⟨2,0x4a7141526d81b5023741aa,0x1200100110100,[.raw 2 0x1fdf5df 14 0x13301320131020a08012f020304]⟩,⟨2,0x3a0b8297b625596bf9d2e2,0x1000120111100,[.raw 2 0x1fdf55f 28 0x7d3501963002932e0b2b06260a1f321e0a193c183c0f04bf15012f02]⟩,⟨2,0xb7c45979bd733d714a1b20,0x200100111100,[.raw 2 0x3fdf55f 8 0x13202012f020c04]⟩,⟨2,0xfd36752b7e9c0e23926ea6,0x110201011001,[.raw 2 0x35fdd7d 12 0x13802013301310127020908]⟩,⟨2,0xda4a757035471a59bf9a0,0x100100121100,[.raw 2 0x37df75f 8 0x132020135020a04]⟩,⟨2,0x256a507afd54366d58f07a,0x1001010120110,[.raw 2 0x1f777d7 10 0x1340133012706013802]⟩,⟨2,0xaa8c217c28f668118021f0,0x1101001010012,[.raw 2 0x177ddf7 27 0x1330214381431142f192e0f2d012b14270820021c021b10162d17]⟩,⟨2,0x147f3a024e6c5596c3be70,0x1000100111102,[.raw 2 0x1fdf55f 29 0x14380f33193114300f2e0f2d012b022106201016021202112d19012f02]⟩,⟨2,0x3cd7058a6c69d43e16a5b2,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x56da125a1caed76a5ec180,0x1001010120100,[.raw 2 0x1f777df 10 0x1340201380133012706]⟩,⟨2,0xa2172aaaff07ce4b79ee6,0x1001210100100,[.raw 2 0x1f777df 12 0x13102090401380133012706]⟩,⟨2,0x2c81a45bf1d1491e97621e,0x1001210100110,[.raw 2 0x1f777d7 12 0x13301310127020908013802]⟩,⟨2,0x2351609893b03fedb51416,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x3186d6523fe7b4ff0a820c,0x1011010020011,[.raw 2 0x1d77ff5 10 0x137020a040132020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6086.length) := [(0x113a1fad08dca67db058b2,3,38),(0x2f843b673cc4749928e5a0,3,41),(0x3bd8b3fcb271305c6a611e,6,42),(0x257e1ad8ffd3590c1ea9fe,13,51),(0x236c02f41a00f8e005b8e0,14,14),(0x118fe209c976b2dd3d7de4,14,43),(0xb88d705374efd4d6494de,14,47),(0x48cd6d1503630de8103214,14,54),(0x83abea02b46dc1402b781c,15,46),(0x18acf2547c3c5062e4dfdc,16,16),(0xd770956d82a6536f461cc,16,33),(0xbc49513372d6949d99d896,16,48),(0xc66d599c661ab7a1e616cc,18,32),(0x17be976a57f23477b5e0e0,18,43),(0xe11382bb0c6c35d423a18,19,48),(0x4af73f598cd45c12aa51b8,20,20),(0x84ac223a25e3b2c7d963fc,20,25),(0x27ca482e0ed872f1380924,21,21),(0x8f9297033ea03cda282adc,21,45),(0x29b9fb1e3062b35175ed94,22,22),(0x76b0c6a79b3835d823d44,22,33),(0x89b1382180a5d24524c0c,22,40),(0x8dc33e50a0adb42bccce,22,43),(0x7a5d2bda37884dfd7b07bc,22,54),(0x5637313861a16b23b94488,23,29),(0xa12a12465bb3e852484680,23,50),(0xed170d26b37e79b9e7c1fe,24,44),(0x38ffaee3c7c1bf5b088094,24,49),(0x1489170880c1e8916c80580,25,44),(0xf1ef358061ab2a887887da,25,49),(0x13b0d0803a091d63fa388a,25,51),(0x22854d3fced5246459b3ae6,25,52),(0x15bb95337814c2cbd1e548,26,44),(0x261584835e9376ba8e12468,26,46),(0x151c3711948303b0e886172,26,51),(0x5d5ddf4bd80ae428f804,27,44),(0x19fcbed49772f7fc07d2d2,27,45),(0x2ab57618937ef118248dd2,27,47),(0x4738cd8e6a5ed732223914,28,29),(0xf4808aa097ff8d55da2940,28,32),(0x20e4fea34dcbe783e39118,29,29),(0x417c418ef9a81aa029ec6,29,40),(0x8349b27b0c1bfd57399a1e,29,45),(0x1e8262a339fffafa5536d5a,29,54),(0x7424b0e8e3ae91aab0f09e,30,49),(0xa06d7fd2e0f296a75a6136,30,50),(0x30f3c84106fc7b52c02bed4,31,35),(0x20d03dae10f1b64c0a38ebe,31,47),(0x82b00e057dae092453ed6,31,50),(0xf1158168384de66363b96,32,42),(0x3325d4264de341d8e89600,32,45),(0x96e41b6a0a5675c0e8e4c2,32,46),(0xa89880b338cd77399fa00c,32,50),(0x3247b00592ca239957f884,33,35),(0x72e24ae02690bc73a76a0,33,42),(0x8df7e381fee2676dbd6248,33,46),(0x39a4f3c300a087b6150468,33,47),(0x1b916542d803c1dfb42e99c,33,49),(0x54f520bce4ffd4659aaa88,35,38),(0x3162f18609f9b9a556b490,35,42),(0xcdeaeeb0d422d684f5c2ba,35,43),(0xa46f6a3483348082799551,38,46),(0x3d4160ce41c6b80954366c,38,47),(0x9a48b2afcdb7ecf35fe14,38,55),(0x14dc72a649721058a3e48,39,42),(0x69b39930165e6140110bf,40,51),(0x2a23a085678edb26e633de,40,55),(0x2bf403bfb97f89cc56195,41,51),(0x3a4e49932896225a37a9b,41,55),(0x32a5b2eda45114d8c55318,42,49),(0x49a9614cfcbe52862032a0,43,46),(0x1e37e45926d0cc08189840,43,47),(0x2648f99824c35274d8ad74,43,49),(0xc482c626d50fb7a5e19f3,43,50),(0x7ef749825e5b963ddb0a4,43,51),(0x6f7974f2016d2d48fbc334,43,56),(0x1ac9453ae92d827217f7b3,48,48)]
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
theorem conclusion : AffineWireTree.Solves t6086 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6086

namespace W113Vega13.C08.N6087
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6087
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6087.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x4091a972fc66ad427bcdac,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13802012d020a020306]⟩,⟨2,0xd0949f81a3f45a9540740,0x1012010101110,[.raw 2 0x1df7757 10 0x138020a020306012d02]⟩,⟨2,0x8df731a1dbbdb3ba67b28,0x1001010200110,[.raw 2 0x1f77fd7 28 0x13802192f012b012801962464230a210a20141c0a12320a32037d17]⟩,⟨2,0x39e7ca14a555d7c46eea0,0x1200100110100,[.raw 2 0x1fdf5df 14 0x13301320131020a08012f020304]⟩,⟨2,0x1ec2d7d66073f0340c1bdc,0x200100111100,[.raw 2 0x3fdf55f 8 0x13202012f020c04]⟩,⟨2,0x12d23047c6bd70c8c07550,0x1001010100210,[.raw 2 0x1f777f7 32 0x1380201af2e01af2d072b012801265a2146200a16460e02ac0a02ac0302f717]⟩,⟨2,0x130aa2e64920521efdf89c,0x100100121100,[.raw 2 0x37df75f 8 0x132020135020a04]⟩,⟨2,0x9e8fa3a857f1d2bd40f0c,0x112101011001,[.raw 2 0x35ddd7d 10 0x12d020a020306013802]⟩,⟨2,0x8d6df648011da8d448c94,0x110100121100,[.raw 2 0x35df75f 8 0x132020a04013502]⟩,⟨2,0xd812de9edfaa8416e70f8,0x1010210100110,[.raw 2 0x1df77d7 14 0x13301310127020a08012d020304]⟩,⟨2,0xd1af7b432c9c412622b76,0x102101010001,[.raw 2 0x37dddfd 10 0x12d020138020a020306]⟩,⟨2,0x9baa22dedba0e503d942,0x102101011001,[.raw 2 0x37ddd7d 10 0x12d0203040138020a04]⟩,⟨2,0x37c3ed557ffc1f8ebd8fe0,0x1000210100100,[.raw 2 0x1ff77df 17 0x131020536052c0221041d021602100a0d]⟩,⟨2,0x14085b807f8bf304ae5e98,0x1000110200100,[.raw 2 0x1fd7fdf 32 0x13102193319304b2c012b02a2231421141e301d141c28161e0d01be0301dc19]⟩,⟨2,0x172445f7f7593250859ad4,0x2000110101100,[.raw 2 0x3fd775f 8 0x12e020133020a04]⟩,⟨2,0x4e4956a1a3519d1591ff0,0x1001020100110,[.raw 2 0x1f7f7d7 25 0x1380219371936192f192e012b012814200a1f0a1d0a103215]⟩,⟨2,0x263a2de1bf88dfae35ecb0,0x1101001010012,[.raw 2 0x177ddf7 25 0x133020531142f232e012b0820021f061d021c081602141915]⟩,⟨2,0x26317f4d775a6031599fc,0x10110120100,[.raw 2 0x3dd77df 29 0xf3719342d31142f022b3227012610200a1d020d280a46170133020304]⟩,⟨2,0x3cd91eb5df34092aac8ec,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013302]⟩,⟨2,0x18b9e53344a20e6a845d60,0x1001010020011,[.raw 2 0x1f77ff5 24 0x13702012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0x2dba70d449662357e796c,0x210110100100,[.raw 2 0x3dd77df 14 0x1320131012f020a080133020304]⟩,⟨2,0x3752d5ad309d8769e9af4,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12f020c04013202]⟩,⟨2,0x13e05679e495df70aa3a3c,0x110101010201,[.raw 2 0x35dddfd 28 0x32314b2e192d062b012814213c20281d0a143c0e01af150138020304]⟩,⟨2,0x25a6a755571f3164580208,0x110101011201,[.raw 2 0x35ddd7d 32 0x1af2e01af2d072b012801265a2146200a16460e02ac0a02ac0302f717013802]⟩,⟨2,0x1a53e533dc90bc29533e8,0x1001020010011,[.raw 2 0x1f7fdf5 26 0x13702282f412e012b012a032632231020141f141e0a1c018c15]⟩,⟨2,0x50d5daef6637c731fc83c,0x1001021010011,[.raw 2 0x1f7ddf5 12 0x135020132012f012e020a08]⟩,⟨2,0xcb07dc6770b20871a07cc,0x1001021011011,[.raw 2 0x1f7dd75 16 0x136013301270601320131012f020a08]⟩,⟨2,0x2bf1cbbb8864176570f90,0x1101011000012,[.raw 2 0x1775ff7 27 0x133012f012e0605310f2e012b02210820061d021c081602141913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6087.length) := [(0x8b40cc4fbd6e8f5607aa4,3,40),(0x98b566af95953213c30e4,10,40),(0x222b111dd774d702bae450,13,14),(0x719e066f883353070ffc8,14,14),(0x4c5e7c4594de0aa0769280,14,16),(0x3eae092593e4a98b512958,14,25),(0x42385d5f5516c905f83308,14,31),(0x8b188b8eebf7f004061a8,14,43),(0xc89020bccd1dd12ae4be8,14,51),(0x34a36f2540aa168ef12984,15,46),(0x237bb6eadadd39f473a010,16,16),(0x55f1acdbc6225274fe860,16,43),(0xc5a1161e6869ad310efc8,17,18),(0x1e55a0979473639a75330,17,19),(0x1d4e09e9a147b7ce88a478,18,32),(0x466ee09149c33fb280ea0,18,33),(0x2f74f17aad76724134cdc,18,43),(0x2411da25e27efa542fe6a4,19,45),(0x75db9554c1774bda17440,20,21),(0x14474daab7871f64116a50,21,22),(0xe6d8a758dcc6421acc2a8,21,29),(0x98f2e7dd162591cdcf990,22,22),(0x40f24f48d76ecc91af9b4,22,40),(0x1875aa372e50c6eff87ec,22,42),(0x2a129175916af8435fa138,23,32),(0x400a8e422af9b71ff5ddc,25,43),(0x2cbdc543312abe4197d3b4,25,45),(0x907ff74aef1e1bd04380b8,26,46),(0x4c3dfc0c6b8a89d59ed788,27,35),(0x9025237a39c2e1462fd10,28,28),(0x503afa29a50e0cbd486468,29,29),(0x6a8e8e96d24faa403f568,29,40),(0xb162fb228db7b825352f0,30,31),(0x2bc23dc910bddabc9bb7c,30,43),(0x4842b872c9d4a12ef538e4,30,45),(0x268929eb59fa974c6d2bd8,31,32),(0x65b74206533252034ca64,31,43),(0x12dc7a555dd9c30ae42dc0,32,32),(0x4aa759bd52d2d44503bd10,32,33),(0x4ec1f60ab5a566a5cf30,32,38),(0x90373ed8adf533938f914,32,40),(0xa2f50d593715bae39fff8,32,42),(0xa16b79c4a4ac285ec7c2c,32,43),(0x4916fe5bd11a4d8e7bc74,33,42),(0x371aaf3e9cf1f9841dd598,35,38),(0x1c0982dd4835e80e777d84,35,42),(0x3384a0aef957ee8f502acc,35,43),(0x3cec1af73140fe6b6b910,36,38),(0x1d8212ecb5a51d909f3772,38,46),(0x5c5f72b6452af6d9aec48,38,51),(0xfd25ab5c9551eadad8bc,40,43),(0xd3f36143ad91daba5f028,40,47),(0xc91739df52c5dc37bcdce,41,45),(0x18ab09b4002656a5b2357e,41,46),(0x18756582c8f3d466f92ae6,41,54),(0x10978026a36c087c8ce96,42,45),(0xe543f3213013da34be65,42,46),(0x1385b82c648aef486a703f,42,49),(0x13c08e0c8cfdc861dc050,42,51),(0xad5e7ac129d4c16e4fb34,42,56),(0xf7a7434a26897011a118,43,43),(0x1b64c8e5fb9881061309b2,43,46),(0x1a5258adbdd8fab65fdca4,43,51)]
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
theorem conclusion : AffineWireTree.Solves t6087 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6087

namespace W113Vega13.C08.N6088
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6088.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x137298dad61a67532e,0x2101001010011,[.raw 2 0x377ddf5 8 0x13302012e020a04]⟩,⟨2,0x23581fc4b797f63cf0,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x133020132012f012e020a08]⟩,⟨2,0xdaf36cb57c790d048,0x1101001010021,[.raw 2 0x177ddfd 6 0x13302012702]⟩,⟨2,0xa9fd4ded88daaeb0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x3b2c1bdd22e708114,0x1201001011011,[.raw 2 0x1f7dd75 14 0x13302030401320131012f020a08]⟩,⟨2,0x1bee689d68264a45e,0x111201011001,[.raw 2 0x357dd7d 14 0x12d020a02030601310130012f06]⟩,⟨2,0x48adbf3c5e4eb6a82,0x200100111100,[.raw 2 0x3fdf55f 8 0x13202012f020c04]⟩,⟨2,0x240810ffdb421002c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04012f02]⟩,⟨2,0x3fc310274500cac04,0x100100121100,[.raw 2 0x37df75f 8 0x132020135020a04]⟩,⟨2,0x627884e70fb6f6d58,0x1010210100110,[.raw 2 0x1df77d7 14 0x1310130012f020a08012d020304]⟩,⟨2,0x5d7153084cc273d64,0x1000100111102,[.raw 2 0x1fdf55f 29 0x2337053319311e30462e052b0a210e1d18160a120c113c0c7819012f02]⟩,⟨2,0xc8c1db281491653ae,0x1001010210011,[.raw 2 0x1f77df5 8 0x135022204013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6088.length) := [(0x1d35f0cbaafa9c660c,2,29),(0x5d63359129ecd895e4,3,33),(0x23be7d39daf2d4bad2a,6,45),(0x5d251bb2d7ccbf4ec0,9,21),(0x3f2bb399926c11ba14,9,29),(0xa15d92c3dc7c9480b4,10,10),(0xbd49ad3b2e9e66f46,13,46),(0x808801927121b8702,13,49),(0x3e2365c0767da8fc2,14,43),(0x2d69e69081bde4cdb4,14,48),(0x1e86e9a6358a8d5b40,14,51),(0x1f43ad699fd2dccee,15,43),(0x1cba634f68160e5f30,16,46),(0x390d150d277042ca2,16,48),(0x14664e4073b17160d2,16,51),(0xbb216f30e066999e4,17,54),(0x270c9b15e496e0d238,18,48),(0x92fed9f7d8b87133c,20,22),(0xa0a40a215f5d91d70,20,29),(0xcb6e5283adc20af66,20,54),(0x10ba285d50968a1a24,21,22),(0xeba1f4c1e9953571e,21,45),(0x6b352cefc771698d4,22,22),(0x1ada77b28df87042d4,22,29),(0x130c8fef1c1cb5802,22,43),(0x6b526bfa42344cfe74,22,48),(0x2e05759c4f1cf388b4,22,53),(0x63651039881b1113bc,22,54),(0x27ea13ce7ff031da8,25,45),(0x6d7b0b009d5ed92ca,25,50),(0x323144f83a876b1e,26,43),(0x424de46109eadd09d6,26,49),(0x2a8ae51ffb06b8a1f8,26,51),(0x1838ae51dafc962abc,27,35),(0x9434a2e07929df4a,27,43),(0x10531e9b9946b2f3c,28,43),(0xa7e598b99b2efffec,29,29),(0x266dd8a9930a5052b8,29,45),(0x19be01fb4fe998a982,29,48),(0x1b2c5305ef79761d36,29,52),(0x369ee257221de002b0,29,54),(0x8d2abd7e5915e5210,29,55),(0x48cf2a923527aab2f8,30,35),(0xff3f7d0770d72bd2,30,43),(0x2de7a59fedc0890856,30,47),(0x695cad1d4e4b0f6c,31,43),(0x7cd69eac76b98245d2,31,47),(0x11b49605bb21bced62,32,54),(0x48b5a20ad77fdbd9c,32,55),(0x42ee7eef501e62b4bc,33,46),(0x4e65501b3965d17b22,33,55),(0x3c8db3cca377776ad6,35,44),(0x8f4af626ddca856f20,35,47),(0x32bc2ca601370994,38,43),(0xf3a51abdb9ee2944,38,54),(0x29921b032cecbcc7d3,39,45),(0xfad7a30ac6d808d47b,39,46),(0x5d135e973cb619e016,39,49),(0xedfb73f6f0f8904ee2,39,55),(0x6f0f5314cc690d21,40,43),(0xc76625f362c6620,40,48),(0x2832e82312fc54d6,43,43),(0x2118a15df2a4e7c19,43,47),(0xceba02cffecc73c59,43,50),(0x74bc02f574680ebb5d,44,54),(0x68fa530d4d0cf6541f,44,55),(0x1f4b41a8b027634c9c,45,45),(0x94cd35b05e53c7c299,45,48),(0x68c9f4ce822ac8db40,45,53),(0x25591770334e1f536,46,48),(0x7cbc67bbd6bb0c0785,46,50),(0xeecd304a5eff1cc60,47,49),(0x4cae00292087758eb7,47,50),(0x7c3785d1eabebb25c4,47,55),(0x23578c9927509bdcd8,49,52),(0x2e016a9d943257adcf,50,51),(0xbf1509ebb72ae9d783,50,55),(0xa92ec946b44f7c872e,52,54),(0x132a5fc483bbadf813f,52,55),(0x111b39b81896d1eef9,54,54)]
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
theorem conclusion : AffineWireTree.Solves t6088 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6088

namespace W113Vega13.C08.N6090
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6090
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6090.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,14395,0x100100111200,[.raw 2 0x37df57f 8 0x132020137020604]⟩,⟨2,0x26088,0x100100121100,[.raw 2 0x37df75f 8 0x132020135020a04]⟩,⟨2,87339,0x1200100110100,[.raw 2 0x1fdf5df 21 0x1936193319321931012b0126320c320f012f020304]⟩,⟨2,55951,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04012f02]⟩,⟨2,42102,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,70692,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x133020132012f012e020a08]⟩,⟨2,10035,0x1201001011011,[.raw 2 0x1f7dd75 17 0x1330203041936192f192e012b0126190b]⟩,⟨2,93606,0x2101001011011,[.raw 2 0x377dd75 10 0x1330203040131020a04]⟩,⟨2,28575,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,68418,0x1001011020011,[.raw 2 0x1f75ff5 8 0x135020132020a04]⟩,⟨2,7062,0x1001011021011,[.raw 2 0x1f75f75 13 0x1350203041936012b01261907]⟩,⟨2,12343,0x2000110100100,[.raw 2 0x3fd77df 10 0x131020133020a020306]⟩,⟨2,0x194d9,0x1000210100100,[.raw 2 0x1ff77df 29 0x13102322c01281e210a1f3e1d0a1a0a1614140a12140d01d20301cd17]⟩,⟨2,10313,0x1010210100110,[.raw 2 0x1df77d7 19 0x136013501310127020c020a020d012d020304]⟩,⟨2,94188,0x100101111200,[.raw 2 0x37dd57f 8 0x132020604013702]⟩,⟨2,28551,0x1011010000211,[.raw 2 0x1d77ff5 8 0x137020132020604]⟩,⟨2,0x1c90d,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6090.length) := [(2076,0,0),(5080,0,1),(5610,0,2),(5237,0,3),(4704,0,4),(5456,0,5),(5158,0,6),(5212,0,7),(5020,0,8),(5240,0,9),(5369,0,10),(5220,0,11),(5334,0,12),(2574,1,1),(4916,1,2),(5099,1,3),(4770,1,4),(4919,1,5),(5189,1,6),(5246,1,7),(5359,1,8),(5134,1,9),(5069,1,10),(5114,1,11),(4976,1,12),(2358,2,2),(4976,2,3),(5294,2,4),(4658,2,5),(5082,2,6),(5218,2,7),(5346,2,8),(4968,2,9),(4887,2,10),(4940,2,11),(4714,2,12),(2507,3,3),(5141,3,4),(4996,3,5),(4995,3,6),(5040,3,7),(5053,3,8),(5041,3,9),(5022,3,10),(5047,3,11),(5048,3,12),(34234,3,27),(0x96f2b,3,29),(0xecd55,3,48),(0x1c7ffb,3,50),(0xf2843,3,51),(0xa4e78,3,52),(2566,4,4),(4988,4,5),(5184,4,6),(5358,4,7),(5246,4,8),(5086,4,9),(5143,4,10),(5068,4,11),(4932,4,12),(2229,5,5),(5272,5,6),(5538,5,7),(5611,5,8),(5049,5,9),(4958,5,10),(4958,5,11),(4608,5,12),(2499,6,6),(4788,6,7),(4849,6,8),(5063,6,9),(5064,6,10),(5112,6,11),(5232,6,12),(0xc3bdf,6,20),(0x75be7,6,29),(0x381ad4,6,35),(0xd3454,6,39),(3873,6,43),(0x3a5c0d,6,44),(0xfaba1,6,48),(0x9a8da,6,54),(2259,7,7),(4458,7,8),(5036,7,9),(5039,7,10),(5086,7,11),(5470,7,12),(2218,8,8),(5079,8,9),(5120,8,10),(5158,8,11),(5524,8,12),(2529,9,9),(5037,9,10),(5066,9,11),(5042,9,12),(2492,10,10),(5047,10,11),(5001,10,12),(0x510b2,10,39),(0x160e47,10,48),(2535,11,11),(5024,11,12),(2357,12,12),(0x5af2c,14,46),(0x3d2ce,15,46),(16446,16,43),(2635,17,43),(25325,19,46),(0x134a7f,20,35),(3721,20,43),(5036,21,43),(0x40957,21,49),(14540,22,43),(52810,22,48),(0x2aa29,22,49),(0x8ba18,22,55),(91937,24,46),(14722,25,43),(0x3a1df,25,49),(0x84eae,26,46),(0x19d6d,27,46),(8137,28,48),(0x1660d7,29,35),(0x577f8,29,39),(0x36802,29,44),(0x13eba3,29,45),(0x9e7f3,29,46),(0x18d462,29,48),(85323,29,52),(0x64870,29,53),(0x152f92,29,55),(36404,32,43),(0x3d03a,32,54),(0x6ce16,33,47),(0x2a09d,33,54),(46600,35,43),(0x164b5e,35,45),(0x2351b6,35,48),(0x2493ad,35,53),(0x2643c,35,55),(0x42d4b,36,45),(76536,36,50),(456,38,43),(0x14ee33,39,47),(3396,40,43),(4032,40,48),(24735,40,53),(12771,43,48),(0x4390f5,46,48),(0x16ed08,46,52),(0x32f3a,46,54),(0xa7493,46,55),(0x975f0,47,53),(0x137bd6,50,51),(0x950ba,51,51),(0x1a2295,51,53),(0x12ce29,51,55),(0x5a4b9,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(15122,![3,0,2,0,-2,2,3,-3,1,4,-2,-4,-3]),(0x27cc2,![1,0,4,0,-1,-2,2,0,-1,-3,-1,2,0]),(1313,![9,-13,-21,0,-13,-36,16,36,40,0,-4,-4,-28])]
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
theorem conclusion : AffineWireTree.Solves t6090 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6090

namespace W113Vega13.C08.N6091
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6091
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6091.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,4503,0x200100111100,[.raw 2 0x3fdf55f 8 0x13202012f020c04]⟩,⟨2,53523,0x1200100110100,[.raw 2 0x1fdf5df 21 0x1936193319321931012b0126320c320f012f020304]⟩,⟨2,0x1d611,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04012f02]⟩,⟨2,30111,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,17394,0x2101001011011,[.raw 2 0x377dd75 10 0x1330203040131020a04]⟩,⟨2,57132,0x111021010011,[.raw 2 0x357ddf5 29 0x1434322f142c012b142708210220021e021d021a0218140d4b19012e02]⟩,⟨2,66457,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,8621,0x111021011011,[.raw 2 0x357dd75 28 0x1434372f192c012b19270a210220021a0218160d0196035017013102]⟩,⟨2,0x2ae97,0x1201001010011,[.raw 2 0x1f7ddf5 12 0x133020132012f012e020a08]⟩,⟨2,45273,0x1000120110100,[.raw 2 0x1fdf5df 35 0x293340adf3104d8302e2b0229182601dc1e5a1d141b6e1801dc0d0da417012f020304]⟩,⟨2,0x3829c,0x100101211000,[.raw 2 0x37ddd7f 29 0x13702029336019634162b162a0526321a0298166e156e146e0d09e215]⟩,⟨2,58742,0x1000210100100,[.raw 2 0x1ff77df 29 0x13102322c01281e210a1f3e1d0a1a0a1614140a12140d01d20301cd17]⟩,⟨2,98947,0x1011010200111,[.raw 2 0x1d77fd5 29 0x29336019634162b162a0526321a0298166e156e146e0d09e215013702]⟩,⟨2,33150,0x100100121100,[.raw 2 0x37df75f 8 0x132020135020a04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6091.length) := [(16151,0,0),(32352,0,1),(32608,0,2),(33046,0,3),(32779,0,4),(32522,0,5),(33697,0,6),(32356,0,7),(33828,0,8),(31331,0,9),(32006,0,10),(34275,0,11),(31932,0,12),(16319,1,1),(32724,1,2),(32746,1,3),(32894,1,4),(32894,1,5),(33568,1,6),(32098,1,7),(33559,1,8),(32415,1,9),(32016,1,10),(33498,1,11),(32772,1,12),(16609,2,2),(32762,2,3),(32708,2,4),(32629,2,5),(33628,2,6),(31614,2,7),(33694,2,8),(31556,2,9),(31750,2,10),(34300,2,11),(32724,2,12),(16348,3,3),(32935,3,4),(32778,3,5),(32734,3,6),(32824,3,7),(32710,3,8),(32768,3,9),(32800,3,10),(32770,3,11),(32793,3,12),(0x35d66,3,16),(0x2cda1,3,27),(2771,3,38),(0x228433,3,44),(0xa136d,3,50),(16872,4,4),(33047,4,5),(32171,4,6),(32421,4,7),(32208,4,8),(34022,4,9),(33030,4,10),(31612,4,11),(33475,4,12),(0x223ae2,4,46),(16277,5,5),(32370,5,6),(33390,5,7),(32404,5,8),(32686,5,9),(33295,5,10),(32930,5,11),(33373,5,12),(15695,6,6),(33843,6,7),(31389,6,8),(32959,6,9),(34155,6,10),(32195,6,11),(33317,6,12),(0xa255f,6,29),(0xb170b,6,32),(0xb5277,6,50),(0x29a3c6,6,52),(0x1c473,6,54),(16811,7,7),(33740,7,8),(33291,7,9),(32544,7,10),(32332,7,11),(31479,7,12),(15690,8,8),(32984,8,9),(34110,8,10),(32180,8,11),(33322,8,12),(16367,9,9),(32809,9,10),(33249,9,11),(33726,9,12),(0x134503,9,29),(15933,10,10),(33122,10,11),(32034,10,12),(0x52a0d,10,35),(0xff39d,10,48),(77568,10,50),(16058,11,11),(32602,11,12),(16850,12,12),(0x2f3a9,12,43),(0xd21b9,12,48),(0x676fe,14,55),(18540,15,43),(99278,16,46),(505,17,43),(0x2d5b0,20,21),(1699,20,22),(0x9125e,20,35),(3669,21,43),(27033,22,43),(0x9a3c0,22,48),(0x5e1d8,22,53),(3988,24,43),(0x3b5ec,25,49),(0x2cfd1,27,46),(23447,28,43),(0xf56a9,29,35),(0x80c23,29,39),(2744,29,43),(0xb2a7f,29,45),(0x94c8f,29,48),(35927,29,49),(7561,29,52),(0x1dcd9,29,53),(94099,31,33),(0xc6204,32,36),(15491,32,43),(0x374bb,32,47),(0x2e11a,32,49),(0x27559,32,51),(42387,32,54),(0x941a3,32,55),(0xde840,33,47),(59265,33,49),(0x2ca49,33,54),(0x70dd5,35,53),(25404,38,55),(0x5e3de,39,49),(19043,40,48),(15270,40,53),(169,42,43),(893,43,48),(26956,43,52),(19382,43,54),(0x7e79c,44,46),(0x6bc17,45,48),(0x1a115e,45,53),(0x18467a,46,48),(0x1f6e6,46,50),(0x82f13,46,52),(0x89ab7,46,54),(0x19c3e6,50,55),(0x1545dd,51,53),(0xda796,51,55),(0x43d88,52,55),(0xc2fe5,53,55),(48687,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(396,![19,-1,11,0,-19,27,16,-27,14,40,-17,-37,-24]),(104,![32,11,40,0,-36,-11,3,-19,5,-40,-10,31,-23]),(2836,![9,-11,-20,0,-16,-1,6,40,4,-7,11,-7,-38]),(254,![27,24,28,0,-19,-6,-40,20,-40,17,36,-27,16])]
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
theorem conclusion : AffineWireTree.Solves t6091 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6091

namespace W113Vega13.C08.N6092
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6092
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6092.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3bd23,0x2101001010011,[.raw 2 0x377ddf5 8 0x13302012e020a04]⟩,⟨2,94232,0x2101001011011,[.raw 2 0x377dd75 10 0x1330203040131020a04]⟩,⟨2,0x4e462,0x1201001010011,[.raw 2 0x1f7ddf5 31 0x1330204d835193104bf2f01fa2e0b2b01280a1f781e0a1a7818780f078417]⟩,⟨2,0x20962,0x1101001010021,[.raw 2 0x177ddfd 6 0x13302012702]⟩,⟨2,78641,0x1200100111100,[.raw 2 0x1fdf55f 23 0x28353c3314321430282e012b0a110210100f6913012f02]⟩,⟨2,54823,0x200100111100,[.raw 2 0x3fdf55f 8 0x13202012f020c04]⟩,⟨2,29012,0x2111001010011,[.raw 2 0x357ddf5 8 0x133020a04012e02]⟩,⟨2,4161,0x111201011011,[.raw 2 0x357dd75 29 0x322c01281e210a1f3e1d0a1a0a1614140a12140d01d20301cd17013102]⟩,⟨2,5508,0x1000120110100,[.raw 2 0x1fdf5df 35 0x293340adf3104d8302e2b0229182601dc1e5a1d141b6e1801dc0d0da417012f020304]⟩,⟨2,5317,0x1000210100100,[.raw 2 0x1ff77df 29 0x13102322c01281e210a1f3e1d0a1a0a1614140a12140d01d20301cd17]⟩,⟨2,7359,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,21835,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6092.length) := [(5228,0,0),(11164,0,1),(10778,0,2),(11223,0,3),(10195,0,4),(11131,0,5),(10501,0,6),(10387,0,7),(10759,0,8),(11211,0,9),(9659,0,10),(10512,0,11),(9899,0,12),(6089,1,1),(10912,1,2),(10503,1,3),(10421,1,4),(10577,1,5),(0xd55c03,1,6),(10801,1,7),(11073,1,8),(10925,1,9),(10707,1,10),(9570,1,11),(10889,1,12),(0x784d2f,1,47),(0xacfbe,1,49),(0x4c861c,1,53),(5181,2,2),(10362,2,3),(11742,2,4),(10990,2,5),(10549,2,6),(10309,2,7),(10626,2,8),(11270,2,9),(10761,2,10),(9644,2,11),(10711,2,12),(0xea42c,2,35),(0xa7bec,2,51),(5171,3,3),(11227,3,4),(10525,3,5),(10544,3,6),(10581,3,7),(10523,3,8),(10531,3,9),(0x1d2a3,3,10),(10488,3,11),(10531,3,12),(0x90bb5,3,13),(0x2bc85,3,29),(0x529ba,3,33),(63131,3,38),(0x3eb90,3,39),(0x43090,3,49),(5327,4,4),(9874,4,5),(0x36c6c,4,6),(10266,4,7),(10477,4,8),(10226,4,9),(11597,4,10),(10072,4,11),(11406,4,12),(4878,5,5),(10781,5,6),(11111,5,7),(10682,5,8),(9781,5,9),(11043,5,10),(11158,5,11),(11073,5,12),(5346,6,6),(10753,6,7),(10728,6,8),(10739,6,9),(10768,6,10),(10649,6,11),(10733,6,12),(63494,6,24),(0x11ce60,6,27),(18158,6,31),(0x11d803,6,33),(0x1dbcd1,6,39),(0x63cd32,6,44),(0xbfac8,6,45),(0x44d220,6,47),(0x4c8170,6,50),(0x42c4dc,6,52),(5450,7,7),(10721,7,8),(10760,7,9),(10256,7,10),(11149,7,11),(10322,7,12),(5442,8,8),(10918,8,9),(10695,8,10),(10308,8,11),(10725,8,12),(5459,9,9),(11453,9,10),(9748,9,11),(11576,9,12),(0x6d411,9,25),(90890,9,29),(5901,10,10),(9423,10,11),(11492,10,12),(6534,11,11),(9439,11,12),(5682,12,12),(0x1d646d,12,48),(5791,14,25),(53958,15,43),(27695,17,43),(6701,19,43),(41002,20,25),(8165,21,43),(94024,21,44),(0x2bc3a,21,51),(0x444a6,22,25),(0x2b4fc,22,48),(53693,22,49),(18074,23,43),(6558,24,43),(740,25,43),(20823,25,52),(1531,26,43),(15571,27,43),(0x496af,29,39),(0x69242,29,45),(0x3e6b7,29,46),(0xab4dd,29,48),(0x5c0ca,29,52),(17316,30,43),(0x51881,31,47),(15265,32,43),(0xa02ff,33,35),(24447,33,43),(0xfa4a5,33,46),(0x151675,33,47),(0x7a4ce,33,51),(0xf33ca,33,53),(0xc9c2c,35,45),(0x7cd12,35,49),(0x6fe0a,35,53),(0x35a839,39,46),(23498,39,51),(0x2ee202,39,53),(737,41,43),(0x48c9e0,46,48),(0x1eee3a,46,52),(0x13c168,47,48),(0x1eba4d,47,49),(0x36c117,48,51),(0x19023f,48,53),(0xc0ff6,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(32,![37,17,22,0,-34,-40,1,16,5,-32,4,6,11]),(6208,![2,-1,3,0,-1,-1,0,-2,1,4,2,-4,2]),(85,![25,40,12,0,-19,-15,0,10,8,-22,-6,-5,-1]),(622,![26,26,5,0,-17,-5,0,-5,27,30,-4,-40,0]),(285,![32,2,-4,0,-40,-12,0,18,2,-10,-37,34,-23]),(5307,![8,18,16,0,4,-10,0,-4,5,21,16,-40,20]),(27100,![4,3,1,0,-4,-3,0,1,-1,-1,-3,2,2])]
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
theorem conclusion : AffineWireTree.Solves t6092 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6092

namespace W113Vega13.C08.N6093
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6093
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6093.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x78bdfc272795b5b83ad6,0x200100111100,[.raw 2 0x3fdf55f 8 0x13202012f020c04]⟩,⟨2,0x715d6f50cc04236e55e6,0x110201010011,[.raw 2 0x35fddf5 29 0x2d3428311e300a2f022b0a230c20081e181d020e140d5f17012e020904]⟩,⟨2,0x2ea9e9ed2fd8be539870,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x256dcbe5599c3b0a888e,0x111021000011,[.raw 2 0x357dff5 28 0x12f0201963002932e0b2b06260a1f321e0a193c180a0f320d03c215]⟩,⟨2,0x46c8e33cec2939e09a6,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x22b110605c272f25548,0x1001010110102,[.raw 2 0x1f775df 21 0xd2b072a012602ac230a1a78183c0e02c50f013402]⟩,⟨2,0x2795ed88fae0621f7bc6,0x1001210100110,[.raw 2 0x1f777d7 17 0x1310130012f0209081934012b01261907]⟩,⟨2,0x10e1f4f0ab86ef800f58,0x110101001012,[.raw 2 0x35ddf77 21 0x134020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x60059bb048879aaca0,0x1100201010001,[.raw 2 0x17fddfd 17 0x193419331931012b0126190b0127020904]⟩,⟨2,0x30612dd959bbcff49c0,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x57dbceb07f739c78072,0x11210101110,[.raw 2 0x3d77757 17 0x127020904193419331931012b0126190b]⟩,⟨2,0x20048becbfc0c9e4d36,0x1001200111110,[.raw 2 0x1f7f557 17 0x13002090419341931192f012b0126190b]⟩,⟨2,0x266a154e47e80a04a3c,0x110211000001,[.raw 2 0x35f5ffd 17 0x19341931192f012b0126190b0130020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6093.length) := [(0x49a25179059f11ba3e4,2,42),(0x273ab579dbda1049a604,3,38),(0xb88ee5515bd47dad242,3,41),(0xbf77a5c06d669d609870,6,29),(0x21793ed95b8cc5533ec2,13,46),(0x8c6ffe177bfb476a98c2,13,51),(0x63bde53691a42775c098,13,52),(0x5158838bdc7b9bf7a5c4,14,14),(0x1623e20917064f456398,14,31),(0x1ead210e7d6dffaf6a,14,43),(0x4e977a9b37bee7f7eb9c,14,46),(0xa7be698f533f7afeccd6,14,52),(0x1ed35595f58af200d516,15,46),(0x6c1ed62846f0ddb8a78,16,43),(0x1cfa1da6adad3e36f3ac,16,48),(0xb59a25838bf36e3de64,16,50),(0x13ae15b592ab3dcc31ae,17,51),(0x517bff717ab3fe55e4,18,24),(0x4a292362cfec8b69f0a0,18,32),(0x27c555f806a6a4beb8a,18,43),(0x2c56f654ede1580a1716,18,48),(0x270b14d7721a449fe90,18,51),(0xce72a56a49358ae49fa8,20,46),(0xdf599ea7ef314870c40,20,52),(0x1fc16fd439ab41ce7930,21,25),(0x23741e870a4ad44735a4,22,32),(0x1849343c02d3f74e198,23,35),(0x200f26e1c6811b4c3fe8,24,25),(0x4033971aa3c7f8621a0,24,40),(0x48e6105a84cebab20960,24,45),(0xd57627f1c7bc04339a8,25,26),(0x2027a0d1d629d31a580,25,27),(0x71b683a66b5227c27e0,25,29),(0x237ac726dbc2b19fe50,25,43),(0x5abd39eac8eb5b680d5c,25,50),(0x5afed2a894647aaeff54,26,35),(0x6e687a05119b9733f8c,26,46),(0x19068d2c4e53566fac4,26,49),(0x37f913138a6c1f8a66ce,26,51),(0x346efe69c6cd72c003c0,26,52),(0x249f850d50b7abc57218,27,49),(0x4133eae0d5ea4cf1a2f0,28,32),(0x984ebfed158e55266dc,29,31),(0x37f913138a6c1f8a66ce,29,45),(0x36fa9f7803c012c9f5a8,29,46),(0x1141fba25e6aeb3b41b0,29,52),(0xca2d08668aecae2104,30,43),(0x6fcae7ee3c9cfabf0a6,30,49),(0x3596731d6417bb7f77a2,30,50),(0xc90c58cb6e271e0d56d0,31,35),(0x447c6cef3d411522a38,32,42),(0x84590e4306c6179fc68,32,43),(0x12a115728d1a60ae1706,32,44),(0x99651392e358c9f31ba,32,45),(0x731d4871e209453afde2,32,46),(0x770b45076f35aded16da,32,49),(0x1a8f6e170c2b08bf2822,32,50),(0x13fa7b71653fa50469a34,33,35),(0x3cda292b0b9510ca0802,33,47),(0x87615fc3a9566a65ebce,33,49),(0xf9d89d7221f20258b58,33,50),(0x1866aa4a3e99de4938540,33,52),(0x12e304be1ef2a7702d0,35,40),(0xfc56364fd8c7bfeda1a,35,42),(0x858d1aecc4b3a5e5c44,35,43),(0x1cfe62d18d39e71f55d8,38,46),(0x5233673ebbbd20877133,39,52),(0x8708aff99f09195806,40,43),(0xa2ef15904c5e1d03e49,40,47),(0x470a082da361be29023,40,51),(0x506dcdb578277088bde,42,48),(0x12fa8b7456b4b167590,43,43),(0x167d7edb27a85ef76a40,43,46),(0x57bcc3c4793839ba3d3,43,49),(0xadb76097417a30663c0,43,51),(0xe4f3cf4f8dd99b15d88,43,52),(0xce50b18e02d864c3fd9,48,49),(0x30f75ad6d061e2beff87,48,50)]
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
theorem conclusion : AffineWireTree.Solves t6093 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6093

namespace W113Vega13.C08.N6098
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6098
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6098.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x276c393a0b38965fd8,0x200100111100,[.raw 2 0x3fdf55f 8 0x13202012f020c04]⟩,⟨2,0x28ed01ff2ffd51a290,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04012f02]⟩,⟨2,0x1c916a0757b6fccba0,0x1101201010011,[.raw 2 0x177ddf5 12 0x130012f012d020c08013302]⟩,⟨2,0x54c8ca64c6cf03a10,0x1000210100100,[.raw 2 0x1ff77df 29 0x13102322c01281e210a1f3e1d0a1a0a1614140a12140d01d20301cd17]⟩,⟨2,0x3c46efb6d49f7a95ac,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x2f1cd10a5c6cb0b4,0x1000120101100,[.raw 2 0x1fdf75f 29 0x12e021436322f142c012b142708210220021e021d021a0218140d4b19]⟩,⟨2,0x2af20c9e3accdb14,0x1000210100110,[.raw 2 0x1ff77d7 14 0x1310130012f06012d020a020306]⟩,⟨2,0x272c4f453d837b43c,0x1000120100100,[.raw 2 0x1fdf7df 28 0x131021436372f192c012b19270a210220021a0218160d0196035017]⟩,⟨2,0x30fdc4e8dda1719444,0x1000120110100,[.raw 2 0x1fdf5df 35 0x293360adf3104d8302e2b0229182601dc1e5a1d141b6e1801dc0d0da417012f020304]⟩,⟨2,0x1bfaf5a236ee4d4a8,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x6bf51f8f3a7f16a840,0x100101210000,[.raw 2 0x37dddff 20 0x13702012902260a210a1f0a1a4c160a1301a50f]⟩,⟨2,0x59653cb003a004a48,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x1fc3556ae0e5596d5c,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0xc3aba3997365a1f88,0x111021010011,[.raw 2 0x357ddf5 29 0x1436322f142c012b142708210220021e021d021a0218140d4b19012e02]⟩,⟨2,0xd09bd9c1083056348,0x111021011011,[.raw 2 0x357dd75 28 0x1436372f192c012b19270a210220021a0218160d0196035017013102]⟩,⟨2,0x24013c68413bc5b250,0x1011010201111,[.raw 2 0x1d77f55 20 0x12902260a210a1f0a1a4c160a1301a50f013702]⟩,⟨2,0xdc5e08f40caf073e8,0x1011210000111,[.raw 2 0x1d77fd5 31 0xa31642e052b0221021f2e1d02180217341402120210320e7d190137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6098.length) := [(0x44d144c5f229e0b898,3,38),(0x12f4602cca1b471660,3,40),(0x4c3f93bd60ab211e0,3,42),(0x1b5f8ed85175ae5698,12,13),(0xf53d4d47c7c1ec6e8,12,14),(0x3c0807e07e3d02d158,12,16),(0x4d0a30ead164947c,12,43),(0x1f74721b1a5d6721980,12,54),(0x8874c78f5966adf70,13,13),(0xdd60a3cd44ec39310,13,14),(0x77bd569e0fc08c24,13,43),(0x1d290c80068b23af0,14,14),(0x1ad2436681745fe0d8,14,33),(0x1bf0e731bcaf72f4c,14,43),(0x2874304f8deedbf40,15,43),(0x25ac9b39178bf0fae8,16,33),(0x37b59eeed4af7214c,16,43),(0x1b9c14caafdc354940,16,49),(0x92f9b9bd2c0d3dc9c,18,43),(0x7c8eac87a691aabd98,18,48),(0x27298648fca3042c74,18,53),(0x76e0dd4574ac960410,20,22),(0xa3fdc3ef4497540ac,20,43),(0x2c3f7aefa140dae8d4,20,48),(0x5307fb26e93a13ee44,20,49),(0x1244c056ea484637a0,21,33),(0x9258258bd8482c3c8,21,50),(0x9258258bd8482c3c8,21,51),(0x15523f2e65f80b2e98,21,54),(0x8dd86ea02c2211aa30,22,29),(0xabbf2a46a57386084,22,43),(0x8db163f7b8dd4e8820,22,48),(0x4aaadaf0c353987ac4,22,51),(0x6f17cd887d7455c138,22,53),(0x39a9258e2eadadabfc,23,53),(0x6580141a7d79e3537c,24,55),(0x3083a33571292ae834,25,50),(0x77c9924a569acbfb4c,25,54),(0x39680546b53c435fb0,26,46),(0x7f03b85207aebbce0,27,46),(0x51425ef4a865ac66ac,29,29),(0x7b7b7f52bfd46c9b4,29,43),(0x77b159f1f2a3916f94,29,44),(0x142108ee2c8683db8b4,29,45),(0x3a7041f4d97a02283c,29,48),(0x64f3deefe9d473e458,29,50),(0xb32e32e450ec9d0c48,29,51),(0x149c5e6ba53e6711cf4,29,53),(0x210548ce18f6a47440,30,49),(0x102ae13a3100e1398,31,32),(0x3ee21f9044b0ac20a4,31,47),(0x1b00df4ea5a414bfac,31,55),(0x718c99306e9b6a6ce8,32,36),(0x12c8bc1b74455302c,32,48),(0x48281a9d3c9163c40,32,49),(0x8befb49cd189d514c,33,33),(0x53be3458c272ff45f0,33,36),(0x30deed8a5a843af0,33,43),(0xa4b192b345b6ddc8e8,33,55),(0xc3fcdf8d2dade7c094,36,50),(0x11ba4b401a8505cbc4,38,46),(0x228beb38d1528f2d2a,38,55),(0x10d9c32f0ebcbcf84,40,43),(0x52f80c2e40ea3be92,40,48),(0xb0ca5f738bd1b5fbc,42,46),(0x71c1f816c7a3ebdfe,42,48),(0xc03b94069e12f24f,43,43),(0x1945b1d76f67537fa,43,48),(0x115bb81d539a2d6630c,45,53),(0x1e82971d01677e9632,45,55),(0x1fbd61c4fc98fe4e6f0,46,54),(0x8c060d28556420b7bf,48,48),(0xf20ead99ec49bc9d18,50,55),(0x15fbf623dbc830a80bb,51,51),(0xf58e4c54dee3d5ebb5,55,55)]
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
theorem conclusion : AffineWireTree.Solves t6098 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6098

namespace W113Vega13.C08.N6099
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6099
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6099.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xef97d9f,0x200100111100,[.raw 2 0x3fdf55f 8 0x13202012f020c04]⟩,⟨2,0xac0f1cf,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04012f02]⟩,⟨2,0x9be0a3b,0x1000120101100,[.raw 2 0x1fdf75f 29 0x12e021436322f142c012b142708210220021e021d021a0218140d4b19]⟩,⟨2,0x3826fd6,0x1000210100100,[.raw 2 0x1ff77df 29 0x13102322c01281e210a1f3e1d0a1a0a1614140a12140d01d20301cd17]⟩,⟨2,91503,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12f020c04013202]⟩,⟨2,0x5a3498e,0x1101001210011,[.raw 2 0x177ddf5 14 0x130012f012d0223020c0a013302]⟩,⟨2,0x6b651ce,0x1010210100110,[.raw 2 0x1df77d7 14 0x1310130012f020a08012d020304]⟩,⟨2,0x2ea9868,0x1010010101112,[.raw 2 0x1df7757 10 0x1370224022306012d02]⟩,⟨2,0x23ed260,0x1101201010011,[.raw 2 0x177ddf5 12 0x130012f012d020c08013302]⟩,⟨2,0x31b74ed,0x1011010001112,[.raw 2 0x1d77f57 10 0x13702012d0224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6099.length) := [(0x82ef1,0,0),(0x106176,0,1),(0x106234,0,2),(0x105fe9,0,3),(0x105df6,0,4),(0x105f79,0,5),(0x105f7a,0,6),(0x106116,0,7),(0x106067,0,8),(0x105f37,0,9),(0x1063ab,0,10),(0x1060c7,0,11),(0x105ecd,0,12),(0x82e69,1,1),(0x105ec6,1,2),(0x105fe8,1,3),(0x106182,1,4),(0x105f6f,1,5),(0x105e62,1,6),(0x105fd6,1,7),(0x1062fd,1,8),(0x106109,1,9),(0x10645d,1,10),(0x105def,1,11),(0x105c55,1,12),(0x82f68,2,2),(0x106014,2,3),(0x106249,2,4),(0x105f94,2,5),(0x105db3,2,6),(0x106101,2,7),(0x105fcc,2,8),(0x10601c,2,9),(0x106269,2,10),(0x105e58,2,11),(0x105f38,2,12),(0x83065,3,3),(0x106001,3,4),(0x106091,3,5),(0x106073,3,6),(0x10609f,3,7),(0x106068,3,8),(0x10606b,3,9),(0x106079,3,10),(0x10607a,3,11),(0x1060af,3,12),(0x1f4f54ea,3,15),(0x11e20d07,3,18),(0x2a4c1c79,3,22),(0x1a9f2266,3,26),(0x25cebbc,3,28),(0x5e1eb0e6,3,32),(0xbb096754,3,35),(0x599b3ea,3,42),(0x4dc846b,3,43),(0xaadaec6,3,52),(0x23887510,3,54),(0x82f41,4,4),(0x106078,4,5),(0x1062e0,4,6),(0x105e40,4,7),(0x106267,4,8),(0x1060c7,4,9),(0x105ebc,4,10),(0x106117,4,11),(0x105f83,4,12),(0x83090,5,5),(0x106194,5,6),(0x105fcf,5,7),(0x106095,5,8),(0x1060b5,5,9),(0x105f26,5,10),(0x106117,5,11),(0x106152,5,12),(0x831fd,6,6),(0x105d28,6,7),(0x10643d,6,8),(0x1063d5,6,9),(0x105b92,6,10),(0x105e1d,6,11),(0x1061c7,6,12),(0x45458c,6,14),(0xa947f2,6,32),(0x18df676a,6,45),(0x9d0b26eb,6,50),(0x83120,7,7),(0x105ef5,7,8),(0x105f16,7,9),(0x106473,7,10),(0x106107,7,11),(0x105e53,7,12),(0x8309d,8,8),(0x1061b2,8,9),(0x105a23,8,10),(0x105ef8,8,11),(0x1063d2,8,12),(0x8306b,9,9),(0x105d12,9,10),(0x1060ec,9,11),(0x1061ed,9,12),(0x830c2,10,10),(0x1060ff,10,11),(0x106170,10,12),(0x1f44f84e,10,48),(0x83005,11,11),(0x106104,11,12),(0x82efe,12,12),(0x26a9c3a,12,32),(0xcc9b619,12,43),(0xd2ffa94f,12,48),(0x4f8b1710,12,50),(0xdfe9500a,12,53),(0xdde41e,14,53),(0x311d1b,16,43),(0x1849f2,20,43),(0xe7ee89,20,48),(0x22efbe1,22,32),(0x4be8c40,22,33),(0x32862b19,22,46),(0xa33edba,22,48),(0x4104697,22,50),(0x18ef7008,22,53),(0x146c51ff,25,46),(0x80472c3,26,46),(0x692f318,29,32),(0x20c3097,29,33),(0x4ec08ca,29,43),(0xda51c5c,29,48),(0x8b17fc04,29,50),(0x156c2bd1,29,51),(0x37c49e80,29,53),(0x502e9728,32,35),(0x4758ddcd,32,46),(0x19463e9e,32,47),(0x15499d94,33,35),(0x5ec736c,33,47),(0xbbaa112,35,43),(0xb9fc0a2b,35,45),(0xd33edfdb,35,48),(0xcc25b6f7,35,50),(0x60c7123c,35,53),(0xf69a4a92,35,54),(0x476a518,35,55),(0x5ece38d,36,45),(0x424ff10a,36,50),(0x76b5a500,36,53),(0x1bb7d3,40,43),(0x6a7509d,43,46),(0x2c13658,43,47),(0xad40a9,43,51),(0x22a4bd3,45,47),(0x364d6ad7,46,48),(0x25f14a55,46,49),(0x123d79b34,46,50),(0x37c6f65d,46,53),(0x483528b7,46,54),(0xbeabd3f,47,48),(0x671b0007,47,53),(0x30d925ac,47,55),(0x121eb3d1,49,49),(0x1131609a,49,51),(0x5072174,49,53),(0xe5e4cc3,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2431ba2,![3,0,3,0,-3,1,0,-4,1,2,-1,0,0]),(0xb51991,![1,2,1,0,-1,-2,0,1,-1,-3,-1,4,3]),(0x18be7,![33,19,40,0,-37,0,2,-18,9,-4,-28,13,-34]),(0x3e6a09d,![3,1,4,0,-2,-2,1,-2,0,-1,-2,2,2]),(0x1e11b6,![9,3,5,0,-8,-1,-29,22,-40,-22,18,19,6]),(0x10a601,![20,1,-16,0,27,8,-10,-3,-22,8,-40,-13,26]),(0x1bb562e,![2,2,3,0,-3,-1,-2,-2,1,4,-2,0,0]),(0xd2864,![4,38,18,0,-6,-4,5,17,-40,-26,-20,24,29]),(0x2927d,![0,16,19,0,-23,-14,-15,17,3,-12,40,-3,-23])]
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
theorem conclusion : AffineWireTree.Solves t6099 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6099

namespace W113Vega13.C08.N6100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x289fd0025d504ed0ffdcc,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04012f02]⟩,⟨2,0x1791a9538039aa5dc9f68ac0,0x200100111100,[.raw 2 0x3fdf55f 8 0x13202012f020c04]⟩,⟨2,0x1594936829531034029c654,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x612e36c5164074998958808,0x111021000011,[.raw 2 0x357dff5 28 0x12f0201963002932e0b2b06260a1f321e0a193c180a0f320d03c215]⟩,⟨2,0x1923da6fc4f778fafcac284,0x211011000011,[.raw 2 0x3d75ff5 8 0x12f020132020c04]⟩,⟨2,0x78be557d6fa9ee282ec5c20,0x1001210100110,[.raw 2 0x1f777d7 17 0x1310130012f0209081936012b01261907]⟩,⟨2,0x7eaff5830929c09a1151374,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x44a420ba02e524403208ec,0x111021001011,[.raw 2 0x357df75 34 0x12f0203047d354b3204d83101c830152b4b270b26321e321d3218140f6e0d05d519]⟩,⟨2,0x31d13150cadb70306a86b10,0x110201011001,[.raw 2 0x35fdd7d 17 0x1936012b0126190701310130012f020908]⟩,⟨2,0x42af589336277cbf4378748,0x10210101100,[.raw 2 0x3df775f 12 0x133020130012f012d020c08]⟩,⟨2,0xc56a80148af599a50eb9d4c,0x110201010011,[.raw 2 0x35fddf5 29 0x143605350f310a30052f012b0620021e0a1d0210080d2817012e020904]⟩,⟨2,0x50ef342aa42c38b5ada798,0x1010210101110,[.raw 2 0x1df7757 21 0x5360a330a30052e021502140210040d1411012d02]⟩,⟨2,0x6c7d1fa649d396b1f920d0,0x1101001210011,[.raw 2 0x177ddf5 14 0x130012f012d0223020c0a013302]⟩,⟨2,0x4a690d0dc42a0bc04b86dc0,0x110101001012,[.raw 2 0x35ddf77 21 0x136020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0xe0635921580737681ae880,0x101201010011,[.raw 2 0x377ddf5 12 0x130012f012d06012e020a04]⟩,⟨2,0x1104c7f57fa629990bdc494,0x1010010101112,[.raw 2 0x1df7757 29 0x143605350f330f30142e012b1e2302200a160210060e080d2819012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6100.length) := [(0x6eef3ffc7af77c3f7042804,3,38),(0x519c0c9a5a04c1a81ea3144,3,41),(0xa967875eb66ecd918881fc,9,40),(0x4701d9ae7ccf9d5a09902e0,13,13),(0x3ac998c8a554c2ac5fa6620,13,14),(0x922f0a6cde49597e3ed4,13,43),(0xce1ae03ee3f3625a8dbcaf0,14,14),(0xc9335c68b28bb42408c4a0,14,16),(0x35513c24fe89a5c2428fba,14,43),(0x95bea21184b007867dc51c8,14,46),(0x1c743998b9b433128ce9730,14,49),(0x23b7cc6aa418c3cc641a94b0,14,54),(0xe8061b14686c26ada768c7c,15,46),(0x393d72d513581da853ed68c,15,54),(0xced6a23341f776d8f3468a,16,43),(0x673be5852b43d9246c616d4,16,48),(0x2482406692ad3dd280f2e18,16,50),(0x51ba1193cef7b8984441e8,17,17),(0x3338afec267a04c8e1641e8,17,22),(0x26a576c0b3bb77d2792b774,17,48),(0x2217cb4f85a21602f1664a0,18,22),(0x6595935204812f88da7b8b0,18,32),(0x13d4bd50972c5a54b12e008,18,43),(0xe9966160a7fbfb0b6808c0,18,48),(0x7ef5ad98097d3bab6021448,18,50),(0x2bc051e6088461832160610,19,32),(0xd01511b1345490957da2b50,19,48),(0x3729935718b353bb9882028,19,50),(0x183561e22346dcc9b76b93c,20,45),(0x191d11e60ec1f5be5151d4e4,20,46),(0x16dfcb19d088b41bc1d22b0,20,54),(0x6d50c0aada6ee69cbccb144,21,50),(0x5b022e04d8f5d5b07fcf508,22,31),(0x2d797227b9295902fdadfa8,22,32),(0x67ffcd1d157789e266b541c,22,46),(0x610304ed108586b151b98f0,23,29),(0x94fdd99de0e1481b3d7d2b8,23,35),(0x97538f96767decb0d3aa6d8,24,25),(0x10c344e83e7fe2dbd8812bc,24,44),(0x3c760b33b791ae3b61f656,25,43),(0x48ce804447c1a8ca3bd832c,25,53),(0x1528109038ef1cf5b5637298,26,35),(0x6f930d8f5483c45b10f7f38,27,49),(0x7e2c73a55f03840bc7787f8,27,54),(0xbd46c3214bcb60a61950288,28,32),(0x7ac7f8affbe89142f2f0028,28,53),(0xee7d199ab8d80f43ecea7b8,29,45),(0x845cfc3585ecf83c8fa5a24,29,46),(0x919bf675eb8c764d9d19ab4,29,54),(0x7fe7d30282990adf6c493e0,30,35),(0x5d51f50f28f65c9f4e46b0,30,43),(0x11d5b26744d74688b6504b44,30,50),(0x13bdede6be36a7298d1fea48,31,35),(0x9995125d34766efd6d5fdc,32,42),(0xbf733fc4cf55b3297e5e9e,32,43),(0x1548c0f10b794cd0719b5b4,32,44),(0x26b8090edace43c9c43f93c0,32,49),(0x102a45bf428c49b509e0cfc,32,50),(0x1932bd058029fc905251990,32,54),(0x35fa55c6c7137c147302df20,33,35),(0xd0ed2de2303521728502fb0,33,49),(0x3ae99c9f6ebfe53151316978,33,54),(0x53c1a9284193a3490e6a34,35,42),(0x4148bd0ccb35ff2b375cfc4,35,43),(0x10e64aa93a72cab4f56cf04,38,45),(0x451a8e605b994e227a054f0,38,46),(0x172b1e4040b9d3c71865fec,38,54),(0x10733bf5ffab3bb16a8f7e,40,43),(0xbf09ded3e2e69e28bd36c8,40,50),(0x6a475c337229e640957a5,42,43),(0xbfa70f16227e8b4add2cc,42,50),(0x35b8660cb751cff3d88c4c8,42,53),(0x29c4d74c9780f9f3a908d3,43,43),(0x3cb03ab1bbd8352745a0019,43,49),(0x2ef788a31e82f6f4b5735bb,43,54),(0x1d08d481bc55133182a59638,51,51)]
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
theorem conclusion : AffineWireTree.Solves t6100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6100

namespace W113Vega13.C08.N6103
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6103.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4c429,0x200100111100,[.raw 2 0x3fdf55f 10 0x132020136012f012e06]⟩,⟨2,17017,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360132012e06012f02]⟩,⟨2,41113,0x1200100110100,[.raw 2 0x1fdf5df 12 0x1360132013106012f020304]⟩,⟨2,5768,0x1211011000011,[.raw 2 0x1d75ff5 10 0x136012f012e06013202]⟩,⟨2,15890,0x1000120110100,[.raw 2 0x1fdf5df 35 0x293370adf3104d8302e2b0229182601dc1e5a1d141b6e1801dc0d0da417012f020304]⟩,⟨2,20617,0x111021010011,[.raw 2 0x357ddf5 27 0x14341432322f012b14270220021e0a1d021a0218140d4b17012e02]⟩,⟨2,0x24a60,0x1001010120100,[.raw 2 0x1f777df 12 0x1370201350130012f020608]⟩,⟨2,0x225e3,0x10210101100,[.raw 2 0x3df775f 14 0x1330201360130012f012e012d0a]⟩,⟨2,0x30c91,0x110201011001,[.raw 2 0x35fdd7d 14 0x13502060401310130012f020908]⟩,⟨2,9363,0x110201011011,[.raw 2 0x35fdd75 14 0x1350130012f0206080131020904]⟩,⟨2,60659,0x1010210100110,[.raw 2 0x1df77d7 12 0x1360131012706012d020304]⟩,⟨2,26504,0x1101201010011,[.raw 2 0x177ddf5 14 0x1360130012f012e012d0a013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6103.length) := [(715,0,0),(1435,0,1),(1518,0,2),(1583,0,3),(1460,0,4),(1557,0,5),(1442,0,6),(1527,0,7),(1467,0,8),(1421,0,9),(1482,0,10),(1501,0,11),(1552,0,12),(746,1,1),(1539,1,2),(1502,1,3),(1453,1,4),(1438,1,5),(1500,1,6),(1390,1,7),(1544,1,8),(1504,1,9),(1523,1,10),(1646,1,11),(1597,1,12),(690,2,2),(1454,2,3),(1517,2,4),(1579,2,5),(1529,2,6),(1639,2,7),(1437,2,8),(1475,2,9),(1480,2,10),(1253,2,11),(1234,2,12),(0xca867,2,46),(718,3,3),(1551,3,4),(1445,3,5),(1451,3,6),(1449,3,7),(1472,3,8),(1475,3,9),(1481,3,10),(1464,3,11),(1469,3,12),(0x7903c,3,15),(0x6ee85,3,28),(0x7b563,3,30),(90125,3,38),(0xf6714,3,50),(711,4,4),(1601,4,5),(1487,4,6),(1594,4,7),(1452,4,8),(1446,4,9),(1437,4,10),(1382,4,11),(1477,4,12),(636,5,5),(1399,5,6),(1330,5,7),(1520,5,8),(1536,5,9),(1507,5,10),(1762,5,11),(1775,5,12),(739,6,6),(1396,6,7),(1527,6,8),(1545,6,9),(1525,6,10),(1703,6,11),(1690,6,12),(0xb3220,6,14),(0x36b6f,6,18),(82486,6,22),(0x27df96,6,29),(0x48a0e0,6,35),(0x2c0c48,6,45),(0x65072,6,48),(0xc7468,6,53),(633,7,7),(1546,7,8),(1510,7,9),(1457,7,10),(1764,7,11),(1781,7,12),(745,8,8),(1522,8,9),(1505,8,10),(1404,8,11),(1401,8,12),(749,9,9),(1509,9,10),(1500,9,11),(1443,9,12),(764,10,10),(1511,10,11),(1474,10,12),(526,11,11),(969,11,12),(424,12,12),(93829,12,43),(0x206028,12,48),(0x54b7c,12,55),(0x2c0f0,14,14),(40285,14,32),(795,14,33),(0x211ff,14,46),(0x29556,14,50),(78035,17,48),(33192,18,45),(0x1f703,19,48),(91058,20,44),(61292,21,45),(0x3956b,21,49),(47839,21,53),(7074,22,32),(0x1f650,22,44),(24131,25,25),(57489,25,44),(5180,25,49),(0x37fba,25,55),(49071,26,46),(0x50656,26,49),(0x211b4,29,32),(6209,29,43),(0x19caa,29,45),(0x3714e,29,48),(0x170efa,29,50),(0x5a810,30,46),(13287,30,48),(28708,31,46),(0x681fd,32,35),(0x322e6,32,45),(0xecc5c,32,46),(0x645cb,32,47),(69826,32,48),(0x93b1b,32,49),(0x147737,33,35),(0x588cc,33,46),(0x24ef6,35,43),(0x18738c,35,45),(0xded2c,35,46),(0x7b664,35,48),(32314,35,49),(0x551568,35,50),(0x20cd7e,35,52),(35314,43,46),(35854,43,53),(0xdf656,44,48),(34583,44,51),(0x149545,44,55),(0x78194,45,45),(0x17919b,45,53),(0x23828c,46,50),(0x22088d,46,55),(0x18c0b,47,50),(0xaccd4,47,51),(0x1b1b8e,47,55),(13064,48,48),(45079,48,49),(0xdd58a,49,49),(0xdea1c,49,52),(45050,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(29732,![4,-1,4,0,-3,1,3,-4,1,-1,0,-1,-1]),(505,![1,9,-17,0,-6,21,13,22,-7,-2,-1,-36,-40])]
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
theorem conclusion : AffineWireTree.Solves t6103 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6103

namespace W113Vega13.C08.N6104
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6104.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1822f9f47735f9ec3c1876,0x200100111100,[.raw 2 0x3fdf55f 10 0x132020136012f012e06]⟩,⟨2,0x1275db1fef66c97a541f24,0x110201010011,[.raw 2 0x35fddf5 29 0x2d3728311e300a2f022b0a230c20081e181d020e140d5f17012e020904]⟩,⟨2,0x1e91cffce9415677ef1c6,0x110201011001,[.raw 2 0x35fdd7d 17 0x1937012b0126190701310130012f020908]⟩,⟨2,0x86837dbe46e6ff1cc6d9c,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x814a5e5999cb9922eb678,0x111021000011,[.raw 2 0x357dff5 28 0x12f0201963002932e0b2b06260a1f321e0a193c180a0f320d03c215]⟩,⟨2,0xa48a4ab5f3a64e9f2820,0x211011000011,[.raw 2 0x3d75ff5 10 0x12f0201360132012e06]⟩,⟨2,0x2b9842e980e5a7901a336,0x110101001012,[.raw 2 0x35ddf77 21 0x137020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0xd29d0ab8059bc1912ce8,0x10210101100,[.raw 2 0x3df775f 14 0x1330201360130012f012e012d0a]⟩,⟨2,0x1ad3167442db749b59ff0,0x10210101110,[.raw 2 0x3df7757 10 0x127020136012e012d06]⟩,⟨2,0x901584124ab7a0940866,0x1001010110102,[.raw 2 0x1f775df 21 0xd2b072a012602ac230a1a78183c0e02c50f013702]⟩,⟨2,0x91d03aeae89bb45b9cf38,0x1001210100110,[.raw 2 0x1f777d7 17 0x1310130012f0209081937012b01261907]⟩,⟨2,0xd95c7720c17749fe734c,0x1000100111102,[.raw 2 0x1fdf55f 27 0x5370a350a310a300a2e012b022104160415021206111e17012f02]⟩,⟨2,0x3894642206e05a9a6d36,0x1101001210001,[.raw 2 0x177ddfd 12 0x136012e012d022308012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6104.length) := [(0x102c68789da8b92c6fa6a,2,42),(0x7e207e31660e950735e6c,3,38),(0x2c27c9c89f6c5e906aae6,3,41),(0x23efd3367c135c1d99b08,13,13),(0x248c2d2387a8e20dcfd20,13,14),(0xbb324e7f2ed6c4cf034a,13,43),(0x12732103e99b2d600cc508,14,14),(0x2a36b71fb6b5f2a14fd98,14,25),(0x6ab0c340c5affa1432318,14,46),(0x3a77c8fc29bd5458c9742,14,49),(0x3b46b9214a27b04cd02cb0,14,55),(0x6f144c13834867486e9c,15,55),(0x85a4e7057205ed2a5942,16,43),(0xcf58777dfa330b66da284,16,48),(0x25548e07f790d57191d64,17,32),(0x685ef6ad4ff13955e47d8,18,32),(0x1593c94326ea86474b9b4,18,43),(0x2e13d2bd74e3094e025c2,18,48),(0x8928e13c513155c935086,18,50),(0x41d927cc38cd4a0e9c0c8,19,48),(0xd21c8206e22eaa8b92f36,19,52),(0xa935f4548c4d91e8dc808,20,45),(0x2a57f0c6dd2ffb68eb51ea,20,46),(0x30b3042dce24920ecf654,21,32),(0x8b6d85793ff984bfe11b6,21,45),(0x252ed71c43b1f3b2ba116,21,50),(0xa82dd2df6cec7c4288b08,21,51),(0x7c19fff894406baddfd0,22,31),(0xa28c7b33865718a0a2868,22,32),(0x506838b8b771da559972,22,44),(0x91a5962bf98fbc750f78,22,51),(0x7691019ceb6e44a52a78a,22,52),(0xa1fe7de7d5de68c0069d0,23,35),(0x5a47788d80650da30b5c0,24,25),(0x41c09f73b8b449b8e9dc0,25,26),(0x799fe38b3b99c5ba35dd0,25,29),(0x67dfee9df2539e96282a,25,43),(0x523abd7fe8a016c1c5d20,26,35),(0x5cbe09e9e0dfbe1fbeea4,26,55),(0x12dc79d822e398fdd38ece,27,49),(0x4ddd6a851e2dffd21110,27,55),(0xa306fab799f6d6e4f8838,28,32),(0x18a8bc3353368ceca99828,29,45),(0xf8b165d8233e51c27e33e,29,46),(0x40b7b8903017141855c44,29,52),(0x1db0b0318b0bdd6cf4e4fe,29,55),(0x32e733a3c70053d655ec8,30,35),(0x12e92a992d62232e704edc,30,50),(0x1767576fbbc53baa87f0f8,31,35),(0x55589a2c3e9e223d39700,31,47),(0x14a55f522bfe815ff43d4,32,43),(0xde0d16763cdd7ad79f33c,32,44),(0x27afa87507b66c20328fe,32,45),(0x38663a32d715f95c0beb9c,32,49),(0xd624e22af0bb4794aade4,32,55),(0x41c71c486887b1ef4f5e08,33,35),(0xd7c65290d166a29c02a46,33,49),(0x4096d92552232cab9e6164,33,55),(0x447a7fecfaf8f6c2fe65e,35,42),(0x2ea6067e591493b96ee7e,35,43),(0x278599bda1b20b90d4820,38,45),(0x52e9f3bf366b2c599b737,38,46),(0x10dda9fca2ae39bd87f14,38,55),(0x1da3dd61141de1b76486ef,39,55),(0x4d76897eb83c441828f6,40,50),(0x18a79a8fbbc5b5d5b76f,41,48),(0x2025b57bd2f0b2535512d,42,48),(0x27f01def8c7b29dbb86,42,50),(0x1cd0231b7833a24175ed,42,52),(0x2bffd0b26e1181f78e61,43,43),(0x39ace9b4a4226f3bbbeb3,43,46),(0x1f8058e76e1c9e349037,43,48),(0x2e9e4bcbbdbaa6b72d879,43,49),(0x21aec36fe95fdb519516d,43,50),(0x9b42aa1e54ab22762eb,43,53),(0x4c52eb8a2bec24ed00ae8,43,55),(0x2fd98034f143e245870b7,50,55),(0x87375fa45faea83b0bc43,51,51),(0x5cf519c6a93ce13ed12b7,53,53)]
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
theorem conclusion : AffineWireTree.Solves t6104 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6104

namespace W113Vega13.C08.N6105
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6105.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x6cf0d,0x200100111100,[.raw 2 0x3fdf55f 8 0x13202012f020c04]⟩,⟨2,0x30319,0x1010210101100,[.raw 2 0x1df775f 12 0x12e020a040130012f012d06]⟩,⟨2,7270,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,55012,0x1001210100110,[.raw 2 0x1f777d7 14 0x1310130012f0209080135020604]⟩,⟨2,10159,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,44668,0x10210101100,[.raw 2 0x3df775f 12 0x133020130012f012d020c08]⟩,⟨2,11937,0x1000120100100,[.raw 2 0x1fdf7df 32 0x1310214341432372f052c012b192702210220081d021a0218160d019603501b]⟩,⟨2,44497,0x1000120101100,[.raw 2 0x1fdf75f 27 0x12e0214341432322f012b14270220021e0a1d021a0218140d4b17]⟩,⟨2,74630,0x110201011001,[.raw 2 0x35fdd7d 14 0x13502060401310130012f020908]⟩,⟨2,74444,0x110201011011,[.raw 2 0x35fdd75 14 0x1350130012f0206080131020904]⟩,⟨2,31981,0x1111021010011,[.raw 2 0x157ddf5 26 0x129012801260f21051e0f1a051405130a0e3d0d01a515013602]⟩,⟨2,1781,0x1101001210011,[.raw 2 0x177ddf5 14 0x130012f012d0223020c0a013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6105.length) := [(19700,0,0),(38606,0,1),(39353,0,2),(38525,0,3),(37895,0,4),(38712,0,5),(38826,0,6),(37679,0,7),(38810,0,8),(38635,0,9),(38339,0,10),(38850,0,11),(38517,0,12),(19360,1,1),(38666,1,2),(38606,1,3),(38438,1,4),(38551,1,5),(38645,1,6),(38751,1,7),(38515,1,8),(38753,1,9),(38530,1,10),(38531,1,11),(38785,1,12),(0x3d2e9,1,48),(45826,1,54),(19667,2,2),(38604,2,3),(37873,2,4),(38713,2,5),(38764,2,6),(37861,2,7),(38703,2,8),(38707,2,9),(38307,2,10),(38704,2,11),(38643,2,12),(19321,3,3),(0x1eef4b,3,4),(38634,3,5),(38590,3,6),(38622,3,7),(38603,3,8),(38611,3,9),(38614,3,10),(38593,3,11),(38618,3,12),(0x11b29b,3,15),(0xc1f12,3,24),(0x26787,3,26),(0xe2f5c,3,27),(0xaa30e,3,33),(0x536c6,3,48),(0x55284,3,50),(19699,4,4),(38521,4,5),(38441,4,6),(39099,4,7),(38627,4,8),(38376,4,9),(38947,4,10),(38631,4,11),(38382,4,12),(19341,5,5),(38607,5,6),(38377,5,7),(38655,5,8),(38546,5,9),(38573,5,10),(38653,5,11),(38538,5,12),(19350,6,6),(38422,6,7),(38579,6,8),(0xd93e5,6,9),(38512,6,10),(38658,6,11),(38625,6,12),(53148,6,14),(0x6721a,6,32),(0x18f1d,6,43),(0xa34fa,6,48),(59866,6,50),(0xa5a8d,6,53),(19919,7,7),(38325,7,8),(38783,7,9),(38836,7,10),(38256,7,11),(38861,7,12),(19314,8,8),(38505,8,9),(38534,8,10),(38625,8,11),(38519,8,12),(19400,9,9),(38508,9,10),(38471,9,11),(38803,9,12),(0x20f040,9,44),(0x11e2c8,9,47),(19362,10,10),(38566,10,11),(38571,10,12),(19372,11,11),(38483,11,12),(19400,12,12),(0x1b3b34,12,14),(41188,12,24),(0x1f40a,12,43),(0x4775e3,12,52),(0x23b74,14,14),(5074,14,22),(0xae068,14,29),(12712,14,32),(0x30bac,14,33),(0x1230d1,14,35),(0x128949,14,46),(5533,14,48),(0x56ec0,15,54),(0x628bd,17,29),(60543,17,35),(0x1f236,17,54),(0x29a89,18,32),(0x5f819,18,48),(0x45733,19,54),(20306,20,45),(0x30315,20,47),(0x10d0a7,21,54),(26952,22,47),(0xa17ab,24,46),(2267,25,43),(52188,26,54),(0x4c235,29,29),(0x5c6a5,29,32),(0xd287a,29,35),(63040,29,43),(0x199ae2,29,48),(0x557d4,29,50),(0x24e05,29,52),(0xf86ee,29,54),(0xd046a,32,46),(0x95a12,32,47),(0x26f52,32,49),(0x7e3a9,32,54),(40303,33,33),(0xf141f,33,35),(0x5bc4c,35,35),(0x2b5b4,35,43),(0x1c6fd6,35,45),(0x4b7870,35,48),(0x43e393,35,50),(0x417854,35,52),(0x4f4d4,35,54),(35987,43,44),(86613,43,46),(62544,43,47),(27217,43,49),(72194,43,53),(0x27e6d4,46,48),(0x2c5903,46,50),(0x853d6,47,52),(0x5179a,48,48),(0xac11f,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(624,![36,0,34,0,-31,7,8,-40,7,1,-13,8,-2]),(50520,![3,-1,-2,0,2,0,1,0,0,3,-4,-4,-2]),(342,![4,-25,-14,0,40,11,-7,-36,11,-34,11,18,-33])]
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
theorem conclusion : AffineWireTree.Solves t6105 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6105

namespace W113Vega13.C08.N6106
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6106.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x35393b9161ea3085eaa0,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04012f02]⟩,⟨2,0x32bfc6004204377f998ee,0x1211011000011,[.raw 2 0x1d75ff5 8 0x12f020c04013202]⟩,⟨2,0x12f684f6426ebe98050410,0x200100111100,[.raw 2 0x3fdf55f 8 0x13202012f020c04]⟩,⟨2,0x543e21f328eae3b546c2c,0x211011000011,[.raw 2 0x3d75ff5 8 0x12f020132020c04]⟩,⟨2,0x59be2448036ffa3a0921e,0x111021001011,[.raw 2 0x357df75 33 0x12f020304053232310f30052f012b05270820021e021d02190a18020e0c0d371b]⟩,⟨2,0x3dd67abc6eb9b39ed800c,0x110201010011,[.raw 2 0x35fddf5 21 0x5340a2402210220021d0219020d0f0f012e020904]⟩,⟨2,0xe35ccdf7d74563854df1a,0x110201010001,[.raw 2 0x35fddfd 19 0x1934012b0126320619090130012f012e020908]⟩,⟨2,0x3d93eb107706e12ada2e,0x110201011001,[.raw 2 0x35fdd7d 21 0x1934012b012632063203190b01310130012f020908]⟩,⟨2,0x9f961c376bc70e476ed4a,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x48e18f2cb57995934da6,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x8eaa83d510c717157ca2e,0x1001210100110,[.raw 2 0x1f777d7 21 0x1310130012f0209081934012b012632063203190b]⟩,⟨2,0x50faa8c02a662f41e7242,0x1001010110102,[.raw 2 0x1f775df 25 0xd2b072a012602ac230a1a78183c0e02c50f01340206020306]⟩,⟨2,0x513a20a47a8d92bf8912,0x1001010111102,[.raw 2 0x1f7755f 33 0x3a92f03a92e242b012a14260a1f01c81a01b4160a1201aa11079d150134020604]⟩,⟨2,0x5ec1feb3b61c7913f6cc,0x110101001012,[.raw 2 0x35ddf77 25 0x13402060203060d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0xaad12bf2aeeaa68cc9c4,0x1000100111102,[.raw 2 0x1fdf55f 31 0x19340f303c2e042b0821062008160a150614081210111e0c0a035a1b012f02]⟩,⟨2,0x647b060dd70f096bf4f8,0x110200010011,[.raw 2 0x35ffdf5 29 0x2ac3464326430082b64270326321d0a0f500d03a913012e0209020606]⟩,⟨2,0x132af193714a87e06b008,0x111200010011,[.raw 2 0x357fdf5 19 0x5340532041d02180216020d0a0d012e020604]⟩,⟨2,0x99f83db501216ea437e0,0x1000211100100,[.raw 2 0x1ff57df 21 0x13102060405340532041d02180216020d14030a0f]⟩,⟨2,0x29276581da11e62dbb724,0x1010010200111,[.raw 2 0x1df7fd5 25 0x143414331430142e012b28230a150210080e080d2d15012c02]⟩,⟨2,0xbddbd79a7266d318b24a,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x76012a3d93a24da72846,0x111010200001,[.raw 2 0x3577ffd 21 0x1934192f192e012b012632233209190f0130020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6106.length) := [(0x46a5c48d66a0a6da7a7300,3,13),(0x70390463a0554341ad0f8,3,33),(0xdb0919b97673b852b2096,3,38),(0x263a488163069a6c75072,3,43),(0x1511e7c9ec248e8f2c39c,6,14),(0x10caa402b126d245e90090,6,33),(0xab07bc32995b8530d2c0c,6,43),(0x86167c9d48ffcd8f5e414,12,43),(0x2445fb8a7f660fc5413c,13,13),(0x113de91997c459da867b8,13,25),(0x136669bb846cccc4aeb138,14,14),(0x1072470e6fcc27378fcd8,14,18),(0xb0f2f30b0b36bf4ac63ac,14,25),(0x1e00f4808428d616bb0e4,14,31),(0xf4f7eb29677eb5078f44,14,40),(0x2b65878ed33cbe090b4752,14,46),(0x4d3512ba3f701948815a0,14,52),(0x150aa42a93b176c02a1a9c,15,35),(0x24508b4070f309d5dd5de6,16,48),(0x1d804a8f64e89369ca118,17,25),(0xf12d87b9eb5916c5bee5c,18,32),(0x9d588f87830171b7acf2,18,43),(0x97c910e5af68ba593692e,18,48),(0x58e2b982dee1a6661b220,19,48),(0xddcddafb15f1b095b408,20,30),(0x40a3c6bf002df8b84144e,20,46),(0x237dc0de415de0e3df68e6,20,49),(0xec02547b27449b4e508c,21,21),(0xff3a654436aa08a162cdc,21,32),(0x1dfb9ac9f1461c94addac,22,30),(0x38c4bbb0cbc1aa572076c,22,31),(0x3e42ad4e7b3fee30815a0,22,51),(0xaefb235bc6cc5c7800190,24,24),(0x20f8786d492444045107c0,24,25),(0x103c195d41b3dc42ff7e78,24,44),(0x468d6259bedef1defa21e,24,49),(0x19d907c7431aa5beb56764,24,52),(0x6d17ec8d71117c2cc7964,25,26),(0xf0c9b1cdbe912cb4fa0a8,25,29),(0x69d171def264ee3fa652,25,38),(0x68ef330b0874e4447af94,26,35),(0x122de4875614b75f77b2e4,26,46),(0x35fc9a4ad8e4454b4eac4,27,51),(0x6edf45786252823696374,29,45),(0x708c234dc066d1afd5050,29,49),(0x124032297d91bcf8975f78,30,35),(0x1db9ac9d80fac92c6790c,31,32),(0x1fb47f9a092eb2cd55cb2a,31,52),(0xa5d7a89327138c900dfa0,32,32),(0x1d4603872e4e340971eec,32,43),(0xa37d339fef710cefcf250,32,44),(0x15447e051daf6b93ff56ec,32,45),(0x44108d0487fdb178324778,32,46),(0x630c67982d61e54923190,32,50),(0xab15888fe6822795407c8,33,52),(0x1319380e3094308e83a9a,35,38),(0x30c4e6d485e3aa2b4b88,35,40),(0x3b33ca0137ed000a59290,35,42),(0xc3bad89e47b7e5784fa44,35,43),(0xdb48d5a5ced1af31c050,38,44),(0x6a0267b725eb5d6140c4e,38,46),(0x5feaee13b61d635e6e6e0,38,52),(0x429a512013fb58bec305e,39,51),(0x20cfe4a7b28d3aa4052a,40,43),(0x17f76fae2c5212150b568,40,47),(0x44e8275a7024dd36389d,42,49),(0x3104daf8bd129c25db59,43,43),(0x8099b361325766a1a9ac2,43,46),(0x96fe692441065d95d7ae3,43,52),(0x61a83554a36126c9f531,49,49),(0x15c4e49e36bce194454806,51,51)]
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
theorem conclusion : AffineWireTree.Solves t6106 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6106

namespace W113Vega13.C08.N6110
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6110.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x323f8777a8bc72a238,0x1101001010021,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x280ae79728a9b2e0fc,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x36de759f333cdcf98,0x1101001020011,[.raw 2 0x177dff5 11 0x13502012b192701261907]⟩,⟨2,0x31b3bcd8f790fb8dc8,0x1101001010012,[.raw 2 0x177ddf7 27 0x1350205340531142f282e012b05270820021f061d041c08161e17]⟩,⟨2,0x160ea5a3e6f7135e9c,0x111201010001,[.raw 2 0x357ddfd 12 0x12d020a040130012f012e06]⟩,⟨2,0xb1502553866f3d250,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x17f167ae6b6425161c,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xf94a417426347485c,0x1000120110100,[.raw 2 0x1fdf5df 27 0xf336e311930022b0e200a1e0a1d041a0e18180d6e15012f020304]⟩,⟨2,0x34317b9dc6172370ec,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x9086f524d3683a1c,0x1000210100110,[.raw 2 0x1ff77d7 14 0x1310130012f06012d020a020306]⟩,⟨2,0x54fd7b7bb3871e14a8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402012c02]⟩,⟨2,0xd031bc7f3eab4e8e0,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x558a5373061f6984,0x1000100111102,[.raw 2 0x1fdf55f 27 0xf35053405310530232e012b02210820061d081604121e17012f02]⟩,⟨2,0xd5e444e83ba6bbd18,0x1011010001112,[.raw 2 0x1d77f57 12 0x134020304012d0224022306]⟩,⟨2,0x186581d8e37f7e14f0,0x1001020111100,[.raw 2 0x1f7f55f 8 0x13302012f022404]⟩,⟨2,0x317bdb698666c240,0x1010210000111,[.raw 2 0x1df7fd5 23 0x3734323237312d2e022b1621141d021716106913012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6110.length) := [(0xa3de5e4f3fb343cd8,3,40),(0xc5d5b624f0429177c,3,41),(0x6ad8f73d69a6dee828,13,35),(0x406bf19171fa59fe2,13,43),(0xe9cc5fec74fb04a7a,15,43),(0x7b0d2068f9b099e4ac,15,46),(0x21ce7672a89f00d68,16,16),(0x5443a387765ae66c50,16,30),(0x11d43eb07e9f048b0,16,31),(0x21ce7672a89f00d68,16,32),(0x1022d89afc4361ae78,16,35),(0x62476f53043e2fb3e,16,43),(0x877dff0b22636e9cb4,16,46),(0x57ed693e16d757f80c,16,53),(0x48cfe1c2075e12f8a,17,43),(0x4733d0d77af367d7c0,17,48),(0xd11eae274459a8434,18,43),(0x35f1d2f83e12786aac,18,47),(0x292e2145010d98a3c0,18,53),(0x16e1825bc63e28510,19,43),(0x94769532eae990a130,20,48),(0x288a06e8a13b5b0b20,20,49),(0x8ee3d448e06521bd6,22,43),(0x619e6d53a2babb684,22,48),(0x1548508a0a92ab27314,22,50),(0x860c603312a0b13338,23,44),(0x818833bcd0e1c3b48,23,45),(0x26d4e6c6e4582b2470,24,32),(0x8f08498dfdd9ae63fc,24,46),(0x4acbf74a43a5629828,24,48),(0xa28c49e8871affb218,24,50),(0x91551e7796cc250c8,25,44),(0xc64a9ae5a125a9d0a0,25,45),(0x53d1f44992e3e3538,26,32),(0x4b3a1d100054a47ac0,26,46),(0x22660efdf90a2fe0ac,26,49),(0x52a526bc2c7e7fd688,26,50),(0x6b132dfdb87601268c,26,53),(0x242d6f66388888a378,27,32),(0x50239e77a27771c764,27,46),(0x314e6b0df52e28b24,27,49),(0x7d84d96024d4c0cc74,27,50),(0x4a5cdcf4ed16f0fa38,29,29),(0x6563fe53df4926248,29,33),(0x4cca50d95cf212622,29,43),(0xca8cc2dc776f7eda00,29,46),(0x8d76fb687bd65bbf84,29,49),(0xa71e289f1025293408,29,50),(0x112065f636ed520e4a8,30,35),(0x451c8c3c3b371055d0,30,47),(0x120088000ccbf92898,31,31),(0x36ac3f3ff8a969d5f8,31,32),(0x554546313e01d4e558,31,35),(0x7a5ed46d2e87155c18,31,47),(0x1da6c2f238c495b6ec,31,53),(0x2063ad5f2f2f71f3b0,32,39),(0x22b665d6c65772722,32,43),(0x45881d363bd4cac82c,32,47),(0x22339287512b2773b0,32,51),(0xa3bdab7b9f7dead080,32,52),(0x1a694c8993bc38a794,34,50),(0x15ef8afa3f1772550c,35,41),(0x352be21e04154cef8,35,42),(0x74cdbe6725cb9f55,38,43),(0x66ebe20705e090552,38,48),(0x612da5202c2c0784e,38,49),(0xf7e119d62b661f94,40,53),(0x23e16064bcbfa4cea,41,46),(0x4c26191678e5a4e89,43,48),(0xdbca96d0a069b5a5a,43,53),(0x16f78a588c642d6d10a,44,44),(0xe4258ba42691ac9b20,45,50),(0x1b5f6f44f63b1211c2a,50,51),(0x2c081dd2020dbecade,50,52),(0x5c04ec6550dff28716,51,51),(0xe00ef719b73122dcb8,52,52)]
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
theorem conclusion : AffineWireTree.Solves t6110 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6110

namespace W113Vega13.C08.N6112
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6112.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x22f18882c18f2e7d56358,0x1002010101110,[.raw 2 0x1ff7757 8 0x13602012d020a04]⟩,⟨2,0x4283d5f3f3df2bc4da040,0x1001010101210,[.raw 2 0x1f77777 33 0x1360201963402ac3101962d0d2b012a0628012601822101b4203c1d780e04f117]⟩,⟨2,0x1b496af273840b3c0a5b8,0x1001020101110,[.raw 2 0x1f7f757 13 0x13602192f012b012632241909]⟩,⟨2,0xf48c0abb4e670fc2c4d0,0x10210101100,[.raw 2 0x3df775f 12 0x1350201320130012d020b08]⟩,⟨2,0x2b5a9a5f2d6343c28e362,0x1000110200100,[.raw 2 0x1fd7fdf 23 0x131020f3632230621081d081c02190210040d1e032313]⟩,⟨2,0x4fa6af7db8894cce99482,0x1000210100100,[.raw 2 0x1ff77df 15 0x13102193601280a210c1d0a031e0b]⟩,⟨2,0x1be1c86d3e5e126de7b4,0x1010210100100,[.raw 2 0x1df77df 14 0x131020a040130012f012d020308]⟩,⟨2,0x26002f8d712ea114b204c,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0xdb340ab1ddb7ce093d84,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3301962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0x17a041b3cbec389ce2830,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402012c02]⟩,⟨2,0x94d54de14445ba9553ac,0x111001210011,[.raw 2 0x357ddf5 25 0x322f012902842328203e1d141a141614130a0d01cd13012e02]⟩,⟨2,0x14db61fd93cd9582b8aec,0x1010010100112,[.raw 2 0x1df77d7 27 0xa3414321e31012b3c230821041d041602150a102d15012d020304]⟩,⟨2,0xa74d325219890adc8ab8,0x110101010201,[.raw 2 0x35dddfd 33 0x1963402ac3101962d0d2b012a0628012601822101b4203c1d780e04f117013602]⟩,⟨2,0x8c22c520bb0f8a2286f4,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x1320130012d0223080135020b04]⟩,⟨2,0x888a6274616d43f5d808,0x110121010001,[.raw 2 0x35dddfd 13 0x192f012b012632241909013602]⟩,⟨2,0x2c198dbbc1f578c22d38,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xa88214edc5547b253718,0x1101201010011,[.raw 2 0x177ddf5 12 0x1320130012d020b08013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6112.length) := [(0xe5a658948ec40501a0dc,3,40),(0xbe69b05fc359560befa4,3,42),(0x7849b032c7aee3ce5708,13,13),(0xb0001225e9e8ecd7a828,13,32),(0x4e7b686b5caa0ca35684,13,38),(0x67601eabb8c093ab17f4,13,43),(0x2746ce3614fc0c8acfdb8,14,14),(0x9ca0f572b8fb63c0beab8,14,16),(0x7013f37ad28914e640d00,14,25),(0x5f1440fb0ab97f3ba7980,14,33),(0x8274df84c41e35bf60a80,14,35),(0x1bda042c6525f36f83c8,14,43),(0xaffc6ab8879bad1da024,14,50),(0x46fb38ea87d2ebbfded44,15,46),(0x1d658555afd11e9081ce4,15,49),(0x5c2234e9ddb183db68c0,16,16),(0xa71e2ac861d8faa4b620,16,17),(0x3564275241646efc9026c,16,32),(0x109d24acdaa929ca8b53c,16,43),(0x2fb783854d71a145305d0,17,25),(0x3be7c61835c0f065ca848,17,48),(0x11430e15a829ed6d39798,18,18),(0x5b703f02892487722dc0,18,43),(0x47406a4a39ca39d870358,20,49),(0x1f2ad1b5c3ebeb2f0436c,20,54),(0x1d658555afd11e9081ce4,21,50),(0x29ac4a23218b8de4d3e8,22,43),(0xb806d0e9a863a0dcf4bc,22,50),(0x20febd06db14f19964024,23,32),(0x400297d4d8643d607290,24,32),(0xbbf7b744868093f4f098,24,49),(0xcd6c3a16b794c7504560,25,43),(0x16e29a63f829b4d4698b4,25,52),(0x427eb1ec64d6bba3b68b0,26,49),(0x9c83ca72478c6d15810c,26,54),(0xbc883900d20791d7a7ff0,27,35),(0x44ce97290630bf052942c,27,49),(0x5d2e121df2522c033c738,27,50),(0x2e4eb35f01d828c79124,28,50),(0x82480ed3f93524b9e5f10,29,29),(0x4b0e6934dff5d11c14194,29,44),(0x2d7b5b8468a66d5442c12,29,49),(0x1ca8798fb65b5524eb77c,30,46),(0x38063d205ea792adeba50,31,32),(0x669b51ebaf6d24f25d610,32,33),(0x3ba9d4cfd2aeaa3a15b0,32,40),(0x5b3df93e99d4a509346e,32,41),(0x933c011eca2d3ed3a9d8,32,43),(0x7c1b5d7d3335e4a1f218,33,43),(0x72e5326f814b6422e6a8,33,48),(0x57822a4d291e86a08eb6a,33,49),(0x3b2ec122285475a8d815c,35,38),(0x2855015591e6be9626d44,35,40),(0x16445bf4310ce3e0bd978,35,42),(0xeb5bde11d772120bebac,35,43),(0x10890d770046aed9caac,36,38),(0x193be04c61d775eca39e,38,44),(0xf127f111bca2f7b69ce8,38,46),(0x4a2b4fda637330866856,38,48),(0xce116029bdfc033bcb77,38,49),(0x1e8c033cbc5149c2e14,40,43),(0x6826f709662e8955b678,40,45),(0x42319cea72a5a54912be,40,46),(0xa6a5cc1d0eeebe9b5630,40,47),(0x147804df9df6ecc47a10,40,50),(0x8f001eb879d75465c0e6,41,45),(0x3fb8d2fecd2d75a0c8a2,41,46),(0xdff07f5cd31642b04e7d,41,49),(0xd0337a832cd3c7d14dc6,41,54),(0x5189fcd1d5e1de70513a,42,48),(0x98bf9f763fd4f894c4a,43,43),(0x12869282d0bb2e73cfb9e,43,46),(0xa37b2b479273680539a8,43,50),(0xe4f38ed85618bc131314,48,48),(0x55313f4560285a329d6d2,53,53)]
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
theorem conclusion : AffineWireTree.Solves t6112 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6112

namespace W113Vega13.C08.N6113
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6113.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,94971,0x1001010100112,[.raw 2 0x1f777d7 18 0x1340130012f012e012d02230c0136020304]⟩,⟨2,0x18e9c,0x1001010101112,[.raw 2 0x1f77757 18 0x1340130012f012e012d022302030e013602]⟩,⟨2,13575,0x1000120110100,[.raw 2 0x1fdf5df 27 0xf336e311930022b0e200a1e0a1d041a0e18180d6e15012f020304]⟩,⟨2,0x4baa1,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,11563,0x111021000011,[.raw 2 0x357dff5 28 0x12f0201963002932e0b2b06260a1f321e0a193c180a0f320d03c215]⟩,⟨2,28197,0x1001010121100,[.raw 2 0x1f7775f 10 0x1330201360130012f06]⟩,⟨2,73600,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3301962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0x1ad88,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402012c02]⟩,⟨2,13749,0x1000210100110,[.raw 2 0x1ff77d7 14 0x1310130012f0601360209020306]⟩,⟨2,59613,0x1000210100100,[.raw 2 0x1ff77df 29 0x13102322c01281e210a1f3e1d0a1a0a1614140a12140d01d20301cd17]⟩,⟨2,19620,0x110201010001,[.raw 2 0x35fddfd 12 0x136020130012f012e020908]⟩,⟨2,8357,0x110201011001,[.raw 2 0x35fdd7d 14 0x13602030401310130012f020908]⟩,⟨2,40065,0x110101010002,[.raw 2 0x35dddff 18 0x1360201340130012f012e012d022302030e]⟩,⟨2,14903,0x110101011002,[.raw 2 0x35ddd7f 18 0x13602030401340130012f012e012d02230c]⟩,⟨2,33294,0x10210101100,[.raw 2 0x3df775f 12 0x1350201320130012d020b08]⟩,⟨2,27873,0x110201010011,[.raw 2 0x35fddf5 12 0x1360130012f06012e020904]⟩,⟨2,12397,0x101101211000,[.raw 2 0x375dd7f 25 0x12c020a3414321e31012b3c230821041d041602150a102d15]⟩,⟨2,26299,0x1101201010011,[.raw 2 0x177ddf5 12 0x1320130012d020b08013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6113.length) := [(19107,0,0),(38908,0,1),(38785,0,2),(38687,0,3),(38296,0,4),(38686,0,5),(39133,0,6),(38777,0,7),(38744,0,8),(39351,0,9),(38632,0,10),(38649,0,11),(39071,0,12),(19138,1,1),(38153,1,2),(38669,1,3),(39280,1,4),(38713,1,5),(38190,1,6),(38798,1,7),(38706,1,8),(38648,1,9),(38892,1,10),(38065,1,11),(38414,1,12),(0x10fdea,1,17),(0x1d5121,1,52),(18963,2,2),(38690,2,3),(39557,2,4),(38636,2,5),(38220,2,6),(38925,2,7),(38574,2,8),(38871,2,9),(38739,2,10),(38076,2,11),(38881,2,12),(0x7c74a,2,50),(19364,3,3),(38699,3,4),(38705,3,5),(38660,3,6),(38667,3,7),(38665,3,8),(38681,3,9),(38659,3,10),(38674,3,11),(38685,3,12),(0x10ceba,3,13),(0x74f58,3,22),(0x3a318,3,30),(18816,4,4),(38656,4,5),(39432,4,6),(38573,4,7),(38719,4,8),(38585,4,9),(38460,4,10),(39829,4,11),(39027,4,12),(19394,5,5),(38633,5,6),(38658,5,7),(38721,5,8),(38901,5,9),(38780,5,10),(38252,5,11),(38430,5,12),(19006,6,6),(38799,6,7),(38638,6,8),(38016,6,9),(38851,6,10),(38586,6,11),(0x1a9e49,6,12),(0x7877b,6,16),(0x65e53,6,50),(19290,7,7),(38637,7,8),(38453,7,9),(38598,7,10),(39057,7,11),(38688,7,12),(19383,8,8),(38875,8,9),(38796,8,10),(38264,8,11),(38391,8,12),(18712,9,9),(39210,9,10),(38585,9,11),(37299,9,12),(19364,10,10),(38121,10,11),(38420,10,12),(19804,11,11),(40289,11,12),(19598,12,12),(0x1c0fc,12,43),(0x193ecb,12,51),(0x35c31,13,45),(0x39233,13,48),(23575,14,14),(0x163650,14,35),(0x3d82f,15,46),(83552,15,48),(6259,16,33),(0xd2fc0,16,35),(0x1f8d9,16,45),(38593,17,47),(0x2c6f9,17,49),(61890,17,50),(54968,18,48),(0x24cc5,19,35),(0x2228b,19,48),(2388,19,49),(65747,21,49),(0x3008b,22,46),(0x1ed5b,23,35),(0x84d03,24,35),(0x97199,24,48),(0x75bef,24,49),(0x48a4d,25,35),(0x7f81c,26,35),(0x4f9f2,26,46),(0x622b6,27,46),(9753,29,44),(0x1b57b,29,48),(0x6c041,29,49),(2395,30,35),(0x3aa2d,32,34),(0x6de90,32,46),(16948,32,47),(45044,32,50),(0x42f60,33,48),(58098,33,50),(22631,34,43),(19321,34,44),(42982,35,42),(0xe66db,35,47),(0x17b41d,35,50),(0x1b653d,35,51),(0x85f97,39,46),(3185,42,49),(974,43,43),(0x1bbc6,43,44),(21674,43,48),(1914,43,49),(20496,43,54),(0x1ebd8a,44,44),(57400,44,45),(0x13c5fc,45,50),(0xa9b76,45,51),(0x14d841,46,51),(34776,46,52),(0xadc0a,47,52),(85952,48,48),(57202,48,54),(0x98e89,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(922,![1,8,1,0,-13,10,-3,-5,10,15,14,-40,-35]),(1043,![7,-28,-36,0,40,-3,-26,12,-3,-1,6,-24,5]),(435,![16,-4,6,0,-1,2,-16,-4,2,-40,10,13,-25])]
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
theorem conclusion : AffineWireTree.Solves t6113 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6113

namespace W113Vega13.C08.N6114
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6114.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2a0eee0275c2abb3702e,0x100102111100,[.raw 2 0x37df55f 8 0x134020204013202]⟩,⟨2,0x52856a33442adfb62b96,0x1011010200111,[.raw 2 0x1d77fd5 27 0xb2b012a04a6220a1d0a1a0a1678156e140a0f6e0e04d815013402]⟩,⟨2,0x1def3301eebb7e8d8b54,0x111021010011,[.raw 2 0x357ddf5 23 0x7d3301962f062b01263c1e3c1d0a1a3c0d02ac11012e02]⟩,⟨2,0x15d86af427cc857472a2,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x48ddd0e0ec4cad2b3022,0x100102111000,[.raw 2 0x37df57f 8 0x134020132020204]⟩,⟨2,0x74dc793570bd81c0c920,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0x2f797d7363187c49c366,0x110201011011,[.raw 2 0x35fdd75 30 0x293340293320b2b0128018221781d0a19781004d80304d8130131020904]⟩,⟨2,0x164c88731d8a28da16d6,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x32c91ce045baafca712,0x101201010001,[.raw 2 0x377ddfd 30 0x12d0264324130232e022b32271420061f061706151a142e10060f01e619]⟩,⟨2,0x88283553470e7d64314,0x101201010011,[.raw 2 0x377ddf5 12 0x130012f012d06012e020a04]⟩,⟨2,0x1fe77b1fd0670daf550,0x101101010002,[.raw 2 0x375ddff 27 0x12d0205342d322d2e022b502312210220021916161410020e5f17]⟩,⟨2,0x230630cdc184169930f8,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6114.length) := [(0x241da01adaa8bba488e0c,3,15),(0x192742dab7f897d0e594,3,16),(0x2d404d5a12dd64aa7364,3,26),(0x1f7b49d37540b4545cdc,3,28),(0x1a0140ad470721999b0c,3,42),(0x6a83ff4e1bf66a97d34,6,29),(0xc13dadbec476298beaf0,11,33),(0x15567e404ef88ff575cc8,12,51),(0xcc9a193a53204e2428,13,43),(0x1fe13177072eacab32f0,13,51),(0x4db158816e796e4ab9e0,14,14),(0x42f553a66f970ed66720,14,16),(0x38908432254ab037cf4,14,33),(0x2643f86e2f78bbdc8c8,14,43),(0x100cd3552a26d32d4ed40,14,50),(0x140cf95b94dc694a6dd4,14,52),(0x4bf2de17e87d9b90462,15,43),(0x1ffc38c9b95cfd054588,15,46),(0x19f22c5f351e3c19a79a,15,48),(0x2e5ca7531313037be2fc,15,52),(0x128b76213ad467cb2798,16,16),(0x7582ec16df833516a60,16,31),(0x2b41a580a15d2067ec7c,16,33),(0x424222e7bda5cf3c8f40,16,35),(0x4ee34fe372fc34b462a8,17,45),(0x4f60b776de53b58d327a,17,48),(0x7397efc4c1259a35c46,17,52),(0x41bace64fb56babaab8a,18,51),(0x1ff896b87c90694ff8c,19,35),(0x9f22180768811838896,19,43),(0x447ebd093b52c348f6fe,19,48),(0x5a5cffce51afb17c5c8,20,43),(0x41d8d2bec0298d5f79e0,21,29),(0x4de07ae128dcf9b68558,21,49),(0xb04abbd07bcfabb06c,22,22),(0x2f651caa1c20cc18cafe,22,39),(0x26f3b4926364e9af448,22,43),(0x1cdc5372a4537371a046,22,47),(0x3a556051cc3431f6f5ae,22,52),(0xc73a55aa938ce3cb31c,24,24),(0x61f404d96d7568dbe0b4,24,46),(0x84fb18760a44def605a4,24,48),(0x53ebe85313bfe392d420,25,35),(0x19f22c5f351e3c19a79a,25,50),(0x7c07ba932b9ec33fa368,26,52),(0x452a7ea1369d3d81d904,29,33),(0x32bdb9621a3e2b2d9bd4,29,44),(0x34e529219679ad98db64,29,45),(0x1310d619437409362c20e,29,46),(0x11c9df76d68c232dadc52,29,50),(0x56e90984d0aaedf6e1e,30,49),(0x12d33d86f88f9237c4e4,31,32),(0xf2b6ef74463779c3b54,31,34),(0x9466cec0d82d68856080,31,35),(0x245d98a6c4f7ad1d2628,32,33),(0x101f3a38d1811a2a90478,32,49),(0x7a5f448d32c699160ec,33,33),(0x569b196106b856de9c8,33,43),(0x1698a227b68f63debb4ee,34,50),(0xcf6595cc61b74a1806,35,41),(0x2954e4f4f90a53ed3812,35,50),(0x2cba2ebf3536395f7d,38,43),(0x473b9a72e0797fc1539,38,46),(0x12b9e49b635d9824ddda,38,49),(0x213779792ca530a17d93,38,52),(0x15adb686aa411eb0999e3,39,39),(0xb1d83cbff58b4aa927e6,39,49),(0x14430d46240b39dec10,40,43),(0x4e0a8846afa42596aa5,40,51),(0x1f1f63105c9fa0df7c,41,43),(0x81b63679e647fc32b0,41,48),(0x86122b54217d5c1ece0,42,48),(0x3d2364bba9d57965756,42,52),(0x28a88cf91304011404,43,43),(0x9c5bb8491f9b32a9f51,43,48),(0x1ec6b17f4338c4a3a85b2,44,44),(0xcfeca750b66d0988d1aa,46,51),(0xa98147a3505fa04534de,49,49),(0xd8652d7272d2443fc232,49,50),(0xdf83ba7e5ca0e2584c98,50,51)]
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
theorem conclusion : AffineWireTree.Solves t6114 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6114

namespace W113Vega13.C08.N6115
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t6115
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t6115.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1f05b0b007f06eeba,0x111021000011,[.raw 2 0x357dff5 28 0x12f0201963002932e0b2b06260a1f321e0a193c180a0f320d03c215]⟩,⟨2,0x56014fd760847e618,0x1000120111100,[.raw 2 0x1fdf55f 28 0x1963002932e0b2b06260a1f321e0a193c180a0f320d03c215012f02]⟩,⟨2,0xc752ff40eb68aa6,0x111021010011,[.raw 2 0x357ddf5 23 0x1430462f012b0a20021e021d021a0a180c0d3713012e02]⟩,⟨2,0x46656e84e21d79ce0,0x110201010001,[.raw 2 0x35fddfd 17 0x1933012b012619070130012f012e020908]⟩,⟨2,0x7762859e71ebde98,0x110201010011,[.raw 2 0x35fddf5 28 0x2ac330196300c2b012906260a213c1e3c1d3c0d03db13012e020904]⟩,⟨2,0x1b1826eec356c77a6,0x1001210100110,[.raw 2 0x1f777d7 19 0x1310130012f0209081933012b012632031909]⟩,⟨2,0x763b318ed0d6384a,0x1001010110102,[.raw 2 0x1f775df 23 0xd2b072a012602ac230a1a78183c0e02c50f0133020304]⟩,⟨2,0x5359516e00d284a0,0x1010010200111,[.raw 2 0x1df7fd5 31 0x1e33283232311430052b142778230820081606150c141610180e7d1b012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t6115.length) := [(0x75aa29bebee29d2c0,1,17),(0x205c711b5a9ff5840,3,13),(0xa61052a790c508654,3,14),(0x43bed3023f51fd3b4,3,15),(0xcdaba67d5f608d38,3,22),(0x9fd00c692530a484,3,38),(0x591bee081d089106,3,40),(0x4487308042982cef,3,43),(0x6877707e4e6cd2a94,6,22),(0x337c4e8a2392b56ec,9,25),(0x38ace463e4fc69a3c,9,50),(0x19201feaa86b61038,11,14),(0x695fafe8169ee74d,11,43),(0x8bc7ed3f3c1124040,12,14),(0x187a1c9e026960dd9,12,43),(0x22f6d97851d9ed404,13,17),(0x1a2e7e41b8dcc86c,13,34),(0x919b1f1e1195fdcbc,13,35),(0x60903bdf0d082f0,13,43),(0x2647a8174a2f1cf24,13,46),(0x5338e5dd8609b2d5c,13,48),(0x200dc4db0da85359c,14,14),(0xb19d0c990ea0d2c,14,17),(0x17cd9783aac1277290,14,35),(0xb99a2d6dd194ee7aa,14,46),(0xaecd00d1c23443626,14,51),(0x6edcfa34aa86b8f28,15,35),(0x2e6f797673deaf1f6,15,46),(0x264a019b6b8f6d72e,15,48),(0x1f1a1133d0cc4a8ec,16,35),(0xb90b3fd37cc6035,16,43),(0x2a6fb4daa6f4fe9c4,16,51),(0x2df3bb56b38311ac,17,25),(0x44be42cab0172858c,17,32),(0x4369996c16cd0ff0,17,33),(0x16c65aa6a13b203d6,17,44),(0xf0455ef504f51930,17,45),(0x3fc6bc65cbdd7671a,17,47),(0x414efb8b706f625b,18,43),(0x4d7d307da0047edc0,20,46),(0x30c49818bdd585960,21,35),(0x3c72a2faa7a16e038,22,32),(0x185d1f7b6eda9f9e4,22,46),(0x1741f22a91a0ada1e,22,50),(0x503bdb3ddf92e69ee,24,44),(0xa2f7deea26c872a12,24,48),(0xa77da039f985d6708,24,49),(0x1973a04d7e2b80b00,25,35),(0x154f598bcb734e1be,25,44),(0x224a3cff9ea5bcefc,25,48),(0x19ab833f135f783f8,28,32),(0x71d51cf9b14df2164,29,46),(0x1858d861df69973f8,29,49),(0x1a87e0322270020de,30,48),(0x3ddfa4988e445a6a4,31,35),(0x145b9dd7fa784198,32,32),(0x7ff893799d361064,32,34),(0x9837e49dcefd0d88,32,43),(0x21d94dd770a769220,32,44),(0x33a861cae95a75ce6,32,45),(0x128c90a5e2296e8d3c,32,46),(0x40d7ceb8dd9bdc64,32,49),(0x13b0a9a9eb53c82494,32,51),(0x1899ebaef38645bb6,33,51),(0x1309e4750a031d2c6,35,40),(0x627a451287a85884,35,42),(0xc8282bca2c82579,35,43),(0x2fe241cad1f7dd9e,38,45),(0x69c3793b5920543c,38,46),(0x1d1b7cf6006bc258,38,48),(0x68e2b68c503118c44,39,46),(0x7f3c9a85dd6f99f6,39,50),(0x2f427cbc1c65332d5,39,51),(0x37acab03c02ad19,40,43),(0xedd8931ae9da664,43,43),(0x7821830d51294c0,43,44),(0x1206c2453aff77d0d,43,46),(0x136a5433f479166f2,43,51),(0x1dfec5b99c12ec3ac,44,44),(0x7a201b7d349d0990c,44,48),(0x7d745ea551313cdac,45,50),(0x439fe7d8de3689c70,47,51),(0xe1c4877bd3c1ad3ec,48,48)]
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
theorem conclusion : AffineWireTree.Solves t6115 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N6115

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve6115 : AffineWireTree.Solves t6115 goal := N6115.conclusion
theorem solve6114 : AffineWireTree.Solves t6114 goal := N6114.conclusion
theorem solve6113 : AffineWireTree.Solves t6113 goal := N6113.conclusion
theorem solve6112 : AffineWireTree.Solves t6112 goal := N6112.conclusion
theorem solve6111 : AffineWireTree.Solves t6111 goal := AffineWireTree.combine t6111 l6111 goal solve6112 solve6113
theorem solve6110 : AffineWireTree.Solves t6110 goal := N6110.conclusion
theorem solve6109 : AffineWireTree.Solves t6109 goal := AffineWireTree.combine t6109 l6109 goal solve6110 solve6111
theorem solve6108 : AffineWireTree.Solves t6108 goal := AffineWireTree.combine t6108 l6108 goal solve6109 solve6114
theorem solve6107 : AffineWireTree.Solves t6107 goal := AffineWireTree.combine t6107 l6107 goal solve6108 solve6115
theorem solve6106 : AffineWireTree.Solves t6106 goal := N6106.conclusion
theorem solve6105 : AffineWireTree.Solves t6105 goal := N6105.conclusion
theorem solve6104 : AffineWireTree.Solves t6104 goal := N6104.conclusion
theorem solve6103 : AffineWireTree.Solves t6103 goal := N6103.conclusion
theorem solve6102 : AffineWireTree.Solves t6102 goal := AffineWireTree.combine t6102 l6102 goal solve6103 solve6104
theorem solve6101 : AffineWireTree.Solves t6101 goal := AffineWireTree.combine t6101 l6101 goal solve6102 solve6105
theorem solve6100 : AffineWireTree.Solves t6100 goal := N6100.conclusion
theorem solve6099 : AffineWireTree.Solves t6099 goal := N6099.conclusion
theorem solve6098 : AffineWireTree.Solves t6098 goal := N6098.conclusion
theorem solve6097 : AffineWireTree.Solves t6097 goal := AffineWireTree.combine t6097 l6097 goal solve6098 solve6099
theorem solve6096 : AffineWireTree.Solves t6096 goal := AffineWireTree.combine t6096 l6096 goal solve6097 solve6100
theorem solve6095 : AffineWireTree.Solves t6095 goal := AffineWireTree.combine t6095 l6095 goal solve6096 solve6101
theorem solve6094 : AffineWireTree.Solves t6094 goal := AffineWireTree.combine t6094 l6094 goal solve6095 solve6106
theorem solve6093 : AffineWireTree.Solves t6093 goal := N6093.conclusion
theorem solve6092 : AffineWireTree.Solves t6092 goal := N6092.conclusion
theorem solve6091 : AffineWireTree.Solves t6091 goal := N6091.conclusion
theorem solve6090 : AffineWireTree.Solves t6090 goal := N6090.conclusion
theorem solve6089 : AffineWireTree.Solves t6089 goal := AffineWireTree.combine t6089 l6089 goal solve6090 solve6091
theorem solve6088 : AffineWireTree.Solves t6088 goal := N6088.conclusion
theorem solve6087 : AffineWireTree.Solves t6087 goal := N6087.conclusion
theorem solve6086 : AffineWireTree.Solves t6086 goal := N6086.conclusion
theorem solve6085 : AffineWireTree.Solves t6085 goal := AffineWireTree.combine t6085 l6085 goal solve6086 solve6087
theorem solve6084 : AffineWireTree.Solves t6084 goal := AffineWireTree.combine t6084 l6084 goal solve6085 solve6088
theorem solve6083 : AffineWireTree.Solves t6083 goal := AffineWireTree.combine t6083 l6083 goal solve6084 solve6089
theorem solve6082 : AffineWireTree.Solves t6082 goal := AffineWireTree.combine t6082 l6082 goal solve6083 solve6092
theorem solve6081 : AffineWireTree.Solves t6081 goal := AffineWireTree.combine t6081 l6081 goal solve6082 solve6093
theorem solve6080 : AffineWireTree.Solves t6080 goal := AffineWireTree.combine t6080 l6080 goal solve6081 solve6094
theorem solve6079 : AffineWireTree.Solves t6079 goal := AffineWireTree.combine t6079 l6079 goal solve6080 solve6107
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
    have v5776 : Valid t5776 x := by
      refine push_valid 38 t3354 ⟨negLinear l3354, true⟩ x v3354 ?_
      change 0 < evalLinear (negLinear l3354) x
      rw [evalLinear_neg, e3354]
      exact neg_pos.mpr (hneg 3667 (by decide))
    have e5776 : evalLinear l5776 x = signedMass w 4412 := eval_mask w 4412 l5776 (by decide +kernel)
    have v5954 : Valid t5954 x := by
      refine push_valid 38 t5776 ⟨negLinear l5776, true⟩ x v5776 ?_
      change 0 < evalLinear (negLinear l5776) x
      rw [evalLinear_neg, e5776]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e5954 : evalLinear l5954 x = signedMass w 4414 := eval_mask w 4414 l5954 (by decide +kernel)
    have v5955 : Valid t5955 x := by
      refine push_valid 38 t5954 ⟨l5954, false⟩ x v5954 ?_
      change 0 ≤ evalLinear l5954 x
      rw [e5954]
      exact hpos 4414 (by decide)
    have e5955 : evalLinear l5955 x = signedMass w 3675 := eval_mask w 3675 l5955 (by decide +kernel)
    have v6079 : Valid t6079 x := by
      refine push_valid 38 t5955 ⟨negLinear l5955, true⟩ x v5955 ?_
      change 0 < evalLinear (negLinear l5955) x
      rw [evalLinear_neg, e5955]
      exact neg_pos.mpr (hneg 3675 (by decide))
    exact solve6079 x (fun j => hw.nonneg _) (weights_mass w hw) v6079
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
