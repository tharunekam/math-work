import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
def t2139 := AffineClosure.negative t1213 l1213
def l2139 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2383 := AffineClosure.negative t2139 l2139
def l2383 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t2787 := AffineClosure.negative t2383 l2383
def l2787 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3293 := AffineClosure.negative t2787 l2787
def l3293 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3294 := AffineClosure.positive t3293 l3293
def l3294 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3295 := AffineClosure.positive t3294 l3294
def l3295 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t3296 := AffineClosure.positive t3295 l3295
def t3297 := AffineClosure.negative t3295 l3295
def t3298 := AffineClosure.negative t3294 l3294
def t3299 := AffineClosure.negative t3293 l3293
def l3299 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3300 := AffineClosure.positive t3299 l3299
def l3300 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,-1,1,1]
def t3301 := AffineClosure.positive t3300 l3300
def t3302 := AffineClosure.negative t3300 l3300
def l3302 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3303 := AffineClosure.positive t3302 l3302
def t3304 := AffineClosure.negative t3302 l3302
def t3305 := AffineClosure.negative t3299 l3299
def l3305 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,-1,1,1]
def t3306 := AffineClosure.positive t3305 l3305
def l3306 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t3307 := AffineClosure.positive t3306 l3306
def l3307 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,-1]
def t3308 := AffineClosure.positive t3307 l3307
def t3309 := AffineClosure.negative t3307 l3307
def l3309 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t3310 := AffineClosure.positive t3309 l3309
def t3311 := AffineClosure.negative t3309 l3309
def t3312 := AffineClosure.negative t3306 l3306
def l3312 : Linear 13 := ![1,1,1,-1,-1,-1,-1,-1,1,1,1,1,1]
def t3313 := AffineClosure.positive t3312 l3312
def l3313 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3314 := AffineClosure.positive t3313 l3313
def l3314 : Linear 13 := ![-1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3315 := AffineClosure.positive t3314 l3314
def t3316 := AffineClosure.negative t3314 l3314
def l3316 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3317 := AffineClosure.positive t3316 l3316
def t3318 := AffineClosure.negative t3316 l3316
def l3318 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3319 := AffineClosure.positive t3318 l3318
def t3320 := AffineClosure.negative t3318 l3318
def t3321 := AffineClosure.negative t3313 l3313
def t3322 := AffineClosure.negative t3312 l3312
def t3323 := AffineClosure.negative t3305 l3305
def l3323 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t3324 := AffineClosure.positive t3323 l3323
def l3324 : Linear 13 := ![-1,-1,1,1,1,-1,-1,1,-1,1,1,1,-1]
def t3325 := AffineClosure.positive t3324 l3324
def l3325 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3326 := AffineClosure.positive t3325 l3325
def l3326 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t3327 := AffineClosure.positive t3326 l3326
def l3327 : Linear 13 := ![1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t3328 := AffineClosure.positive t3327 l3327
def t3329 := AffineClosure.negative t3327 l3327
def t3330 := AffineClosure.negative t3326 l3326
def t3331 := AffineClosure.negative t3325 l3325
def l3331 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t3332 := AffineClosure.positive t3331 l3331
def t3333 := AffineClosure.negative t3331 l3331
def l3333 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t3334 := AffineClosure.positive t3333 l3333
def l3334 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3335 := AffineClosure.positive t3334 l3334
def t3336 := AffineClosure.negative t3334 l3334
def t3337 := AffineClosure.negative t3333 l3333
def t3338 := AffineClosure.negative t3324 l3324
def t3339 := AffineClosure.negative t3323 l3323
def l3339 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t3340 := AffineClosure.positive t3339 l3339
def l3340 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,1,1,-1,1,-1]
def t3341 := AffineClosure.positive t3340 l3340
def l3341 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3342 := AffineClosure.positive t3341 l3341
def t3343 := AffineClosure.negative t3341 l3341
def t3344 := AffineClosure.negative t3340 l3340
def l3344 : Linear 13 := ![1,-1,-1,-1,-1,-1,1,-1,1,1,1,1,-1]
def t3345 := AffineClosure.positive t3344 l3344
def l3345 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3346 := AffineClosure.positive t3345 l3345
def t3347 := AffineClosure.negative t3345 l3345
def t3348 := AffineClosure.negative t3344 l3344
def t3349 := AffineClosure.negative t3339 l3339
def l3349 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3350 := AffineClosure.positive t3349 l3349
def l3350 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3351 := AffineClosure.positive t3350 l3350
def t3352 := AffineClosure.negative t3350 l3350
def t3353 := AffineClosure.negative t3349 l3349
end W113Vega13.C08

namespace W113Vega13.C08.N3296
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3296.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x305ef,0x110101020011,[.raw 2 0x35ddff5 27 0x1963101962d062b012902ac240a21781d3c0e02c5110132020204]⟩,⟨2,2031,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012e02]⟩,⟨2,2082,0x110101020111,[.raw 2 0x35ddfd5 25 0x12b322402210a200c1d021902100a0e3c0228013715013202]⟩,⟨2,98404,0x100102111000,[.raw 2 0x37df57f 8 0x13102012e020204]⟩,⟨2,78077,0x100101211000,[.raw 2 0x37ddd7f 29 0x13102192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,9704,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12e020131020204]⟩,⟨2,17450,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13302013102]⟩,⟨2,86509,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12e020204013102]⟩,⟨2,3812,0x1001010121000,[.raw 2 0x1f7777f 25 0x13202012b322402210a200c1d021902100a0e3c0228013715]⟩,⟨2,82886,0x1001020111000,[.raw 2 0x1f7f57f 27 0x132020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x1f46d,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,91124,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017013102]⟩,⟨2,0x292e8,0x1000120111100,[.raw 2 0x1fdf55f 25 0x2d31322d022b6424021f021928180211020f120e6915012f02]⟩,⟨2,33006,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3296.length) := [(1830,0,0),(3013,0,1),(4167,0,2),(3972,0,3),(4583,0,4),(3506,0,5),(3413,0,6),(3870,0,7),(4084,0,8),(3453,0,9),(2674,0,10),(2790,0,11),(4587,0,12),(2665,1,1),(2396,1,2),(3553,1,3),(4102,1,4),(4459,1,5),(2664,1,6),(2607,1,7),(4515,1,8),(5100,1,9),(4807,1,10),(1955,1,11),(0xa97466,1,12),(0x1d51c,1,22),(0x11c0e4,1,36),(4863,1,43),(0x9157d,1,48),(0x9907b,1,51),(2313,2,2),(3729,2,3),(3023,2,4),(3017,2,5),(4603,2,6),(4547,2,7),(2841,2,8),(2487,2,9),(2967,2,10),(5362,2,11),(4882,2,12),(0x15ecdf,2,36),(1342,3,3),(3574,3,4),(3561,3,5),(4607,3,6),(3402,3,7),(3431,3,8),(4611,3,9),(3266,3,10),(4095,3,11),(3863,3,12),(53819,3,34),(0xc741b,3,48),(1750,4,4),(3499,4,5),(3487,4,6),(3484,4,7),(3009,4,8),(3192,4,9),(4629,4,10),(4453,4,11),(2827,4,12),(1942,5,5),(3541,5,6),(3474,5,7),(3746,5,8),(4013,5,9),(4270,5,10),(3439,5,11),(3038,5,12),(1634,6,6),(4348,6,7),(3717,6,8),(2397,6,9),(3297,6,10),(3985,6,11),(4338,6,12),(1986,7,7),(3392,7,8),(3734,7,9),(2706,7,10),(4243,7,11),(4493,7,12),(1570,8,8),(3596,8,9),(4862,8,10),(4482,8,11),(2487,8,12),(1331,9,9),(5507,9,10),(3479,9,11),(2161,9,12),(1818,10,10),(1562,10,11),(3263,10,12),(1476,11,11),(5910,11,12),(0xa5e68,11,36),(0x8ebd9,11,46),(2209,12,12),(0x5b4ea,12,24),(0x81c78,12,27),(62553,12,43),(0xae73b,12,49),(6279,13,43),(93468,14,18),(2912,14,22),(0x3bb37,14,46),(0x79991,14,52),(2492,16,43),(11108,16,45),(91506,16,46),(0x340bf,16,49),(0x589f9,16,51),(48098,17,24),(0x68a1e,17,49),(0x570b1,17,50),(24893,18,43),(871,20,43),(30219,22,29),(15283,22,43),(27561,22,47),(0x8eab3,22,50),(79619,24,50),(68614,29,31),(0x85806,29,36),(19125,29,43),(0x3c7bd,29,45),(0x26fda,29,46),(0x894c5,29,49),(0x43b77,31,34),(29567,31,48),(0x1e3f64,32,36),(0x25bd9,33,36),(43410,34,45),(0x4d313,34,46),(0x1b0722,34,49),(0x24ddd,34,50),(0x2eda6,36,39),(0x173bb4,36,45),(0x259c3,36,47),(0x202215,36,50),(0x1c53a,39,45),(220,43,43),(1470,43,45),(8597,43,46),(59033,43,50),(25518,43,51),(0x1b572,45,47),(44296,45,50),(0x2e705,45,52),(22129,46,47),(0x37282,46,48),(94847,47,51),(0x314bb,48,52),(0x18f5b3,49,50),(0x2267e3,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(202,![17,-40,27,-2,-13,-14,24,27,-18,-25,-32,33,36]),(163,![19,0,-2,12,-24,-1,-14,-3,-24,-28,40,40,-37]),(1112,![6,17,-10,-23,0,-9,40,-17,-14,20,0,18,-3]),(98001,![1,4,1,1,0,-1,0,-3,-2,-2,3,3,-2]),(179,![9,40,13,11,-2,-7,0,-27,-21,-23,27,34,-22]),(433,![1,35,-40,-7,-8,16,-10,3,7,18,12,-30,-28]),(652,![27,6,-16,-15,-25,-9,22,14,-28,-14,10,40,-4]),(1881,![7,20,-9,-6,-10,7,8,-15,-9,-1,31,-2,-40]),(134,![12,-11,9,-32,2,1,21,-17,-4,40,-13,7,-1])]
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
theorem conclusion : AffineWireTree.Solves t3296 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3296

namespace W113Vega13.C08.N3297
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3297
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3297.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x22581,0x110101020011,[.raw 2 0x35ddff5 30 0x4b340196314b2e062b012901962428215a1d1e101e0e02c5150132020204]⟩,⟨2,1692,0x110121000111,[.raw 2 0x35ddfd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013202]⟩,⟨2,7453,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012e02]⟩,⟨2,0x2012d,0x1011010200111,[.raw 2 0x1d77fd5 29 0x2f73432300d2b182a092601821d6e1a1418028416141107cf15013102]⟩,⟨2,65413,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13302013102]⟩,⟨2,27840,0x1011010001112,[.raw 2 0x1d77f57 11 0x133021931012b012a1907]⟩,⟨2,73954,0x100101211000,[.raw 2 0x37ddd7f 29 0x1310202f73432300d2b182a092601821d6e1a1418028416141107cf15]⟩,⟨2,10037,0x1001010121100,[.raw 2 0x1f7775f 30 0x1320202044b340196314b2e062b012901962428215a1d1e101e0e02c515]⟩,⟨2,6198,0x101101211001,[.raw 2 0x375dd7d 23 0x3a92c0b2b062a3c1f0a1c0a1a32163c1203c211013402]⟩,⟨2,13811,0x110121000011,[.raw 2 0x35ddff5 10 0x12f0224040132020204]⟩,⟨2,0x38dbd,0x1001020111000,[.raw 2 0x1f7f57f 27 0x132020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,59713,0x1000120111100,[.raw 2 0x1fdf55f 27 0x2d342d31052d022b0a24141f021928180211020f5a0c6917012f02]⟩,⟨2,0x37228,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,3116,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3297.length) := [(4998,0,0),(10019,0,1),(8741,0,2),(8845,0,3),(9293,0,4),(9802,0,5),(9701,0,6),(9141,0,7),(8880,0,8),(9898,0,9),(10071,0,10),(9263,0,11),(8541,0,12),(5172,1,1),(9675,1,2),(8412,1,3),(10083,1,4),(8967,1,5),(10016,1,6),(8901,1,7),(9247,1,8),(10340,1,9),(8596,1,10),(10003,1,11),(0x402963,1,12),(0x5356c,1,17),(0xc6fcc,1,18),(80010,1,22),(0x32ae7,1,29),(0x21e3c,1,46),(0x145547,1,52),(4412,2,2),(8975,2,3),(10003,2,4),(9841,2,5),(8957,2,6),(8708,2,7),(10233,2,8),(9922,2,9),(10152,2,10),(8202,2,11),(9104,2,12),(4688,3,3),(9890,3,4),(10354,3,5),(9461,3,6),(10217,3,7),(8806,3,8),(10890,3,9),(8155,3,10),(8211,3,11),(10067,3,12),(0x24bfa0,3,36),(0x22d9d,3,52),(5165,4,4),(9251,4,5),(8800,4,6),(9017,4,7),(9662,4,8),(9722,4,9),(8933,4,10),(9172,4,11),(10294,4,12),(4629,5,5),(9408,5,6),(10193,5,7),(8714,5,8),(8844,5,9),(9010,5,10),(9996,5,11),(9721,5,12),(4590,6,6),(9111,6,7),(9697,6,8),(8435,6,9),(11336,6,10),(9428,6,11),(7865,6,12),(5015,7,7),(8676,7,8),(9219,7,9),(10162,7,10),(8734,7,11),(8592,7,12),(5648,8,8),(9033,8,9),(9511,8,10),(9993,8,11),(10437,8,12),(4034,9,9),(10232,9,10),(9857,9,11),(9221,9,12),(0x2139ea,9,46),(3686,10,10),(11179,10,11),(10646,10,12),(4184,11,11),(7795,11,12),(0x1c387,11,18),(0xf66f2,11,46),(4450,12,12),(9216,12,19),(0xbd669,12,24),(0x97ac5,12,27),(0x202aa8,12,36),(0x25789,12,43),(0x5dee6f,12,49),(0x4ea1d,14,18),(39814,14,19),(3072,14,29),(69726,14,51),(13539,16,36),(49096,17,24),(0x6a0a9,17,36),(8802,17,43),(0x740db,17,49),(0x2dbad,17,50),(19907,18,43),(57624,18,47),(0x189ca,18,50),(51466,19,29),(0x3e4bd,19,48),(0x1dfa4,19,51),(0x82790,20,52),(3984,21,50),(0x19a47,22,29),(22631,22,43),(0x5c7e6,22,50),(836,24,46),(0xbe554,24,49),(0x38e77,24,50),(31440,25,50),(13855,27,46),(0x1999d,29,31),(31933,29,43),(35011,29,45),(0x452ef,29,46),(0xd00ac,29,49),(0x59aea,29,52),(0x484ed,31,48),(0x25600,32,36),(2229,32,43),(36383,34,36),(9672,34,43),(0x365f7,34,46),(0xb7e47,34,49),(88938,34,52),(33722,35,43),(0x18701f,36,45),(0xab597,36,48),(0xd95ef,36,49),(9032,42,50),(20687,43,48),(9418,43,49),(69368,43,50),(9935,43,52),(0xa0a89,46,51),(0x118950,48,49),(0x139a42,49,49),(0xad870,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(221,![8,-11,14,-10,-7,-3,18,20,4,15,-40,17,13]),(590,![14,-9,26,11,-1,-20,15,9,-14,-14,-27,40,34]),(1748,![7,18,12,36,-5,-12,-25,-1,4,-40,26,9,-19]),(688,![12,-18,-15,15,-19,16,6,30,-40,0,-2,-1,-21]),(1215,![27,11,-8,-40,-24,-12,32,-11,7,-7,22,31,-28]),(822,![23,40,-4,-2,22,-6,-9,-12,-34,16,-6,-2,1])]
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
theorem conclusion : AffineWireTree.Solves t3297 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3297

namespace W113Vega13.C08.N3298
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3298
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3298.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x8dbdafe,0x110101020011,[.raw 2 0x35ddff5 24 0x1963301962e062b012946213c1d3c1002c50f0132020204]⟩,⟨2,0xfe7f1f9,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x321c84e,0x100101211000,[.raw 2 0x37ddd7f 29 0x13102192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,0x31adb3,0x110121000111,[.raw 2 0x35ddfd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013202]⟩,⟨2,0xf05b801,0x1001020111000,[.raw 2 0x1f7f57f 27 0x132020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x80c655,0x1011010201111,[.raw 2 0x1d77f55 29 0x22a0129022801261e210a1e1e1a0184160a140a110a0d02ca17013302]⟩,⟨2,0x39283df,0x1011012001111,[.raw 2 0x1d77f55 10 0x12e0203020206013302]⟩,⟨2,0x2a93ec2,0x1000120111100,[.raw 2 0x1fdf55f 25 0x2d31322d022b6424021f021928180211020f120e6915012f02]⟩,⟨2,0x1c4744a,0x1010010201111,[.raw 2 0x1df7f55 25 0x2932d082b032a281f28160a1528120a1002ac110133020904]⟩,⟨2,0x2858288,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12e020204013102]⟩,⟨2,0x5774f3f,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3298.length) := [(0x37ab9,0,0),(0x6f716,0,1),(0x6f747,0,2),(0x6f50d,0,3),(0x6f587,0,4),(0x6f2c2,0,5),(0x6f401,0,6),(0x6f636,0,7),(0x6f421,0,8),(0x6f45c,0,9),(0x6f69b,0,10),(0x6f46b,0,11),(0x6f6ae,0,12),(0x37fc8,1,1),(0x6fa35,1,2),(0x6f503,1,3),(0x6f78d,1,4),(0x6f0e1,1,5),(0x6f1fa,1,6),(0x6f2d1,1,7),(0x6f255,1,8),(0x6f474,1,9),(0x6f807,1,10),(0x6f4f5,1,11),(0x1684285ac,1,12),(0x159b0526,1,17),(0x10517f68,1,22),(0xb9bcdbf,1,29),(0x9320582,1,46),(0x1ce11a9d,1,48),(0x37e7f,2,2),(0x6f4ee,2,3),(0x6f555,2,4),(0x6f073,2,5),(0x6f578,2,6),(0x6f5b0,2,7),(0x6f259,2,8),(0x6f658,2,9),(0x6f563,2,10),(0x6f60f,2,11),(0x6f47f,2,12),(0x622791af,3,3),(0x6f4e8,3,4),(0x6f54d,3,5),(0x6f530,3,6),(0x6f52a,3,7),(0x6f567,3,8),(0x6f518,3,9),(0x6f527,3,10),(0x6f542,3,11),(0xc4fcbc68,3,12),(0x1b1f8c21,3,16),(0x1c588a43,3,17),(0xd6d15426,3,36),(0xafd0950,3,43),(0x97ca6b8f,3,49),(0x37c5a,4,4),(0x6f4f8,4,5),(0x6f69f,4,6),(0x6f12c,4,7),(0x6f4eb,4,8),(0x6f801,4,9),(0x6f33a,4,10),(0x6f561,4,11),(0x6f618,4,12),(0x37bdf,5,5),(0x6f408,5,6),(0x6f5b5,5,7),(0x6f764,5,8),(0x6f2e7,5,9),(0x6f55b,5,10),(0x6f5a5,5,11),(0x6f5aa,5,12),(0x37cc0,6,6),(0x6f2c3,6,7),(0x6f8e2,6,8),(0x6f679,6,9),(0x6f271,6,10),(0x6f74c,6,11),(0x6f56a,6,12),(0x37dee,7,7),(0x6f14e,7,8),(0x6f45a,7,9),(0x6f62b,7,10),(0x6f294,7,11),(0x6f51b,7,12),(0x37d1e,8,8),(0x6f5a2,8,9),(0x6f40c,8,10),(0x6f704,8,11),(0x6f20d,8,12),(0x37b51,9,9),(0x6f2cd,9,10),(0x6f553,9,11),(0x6f945,9,12),(0xb019f6e,9,14),(0x178902de1,9,46),(0x37c2e,10,10),(0x6f452,10,11),(0x6f304,10,12),(0x37c40,11,11),(0x6f193,11,12),(0xfac14cb,11,36),(0x37cdd,12,12),(0x9442118,12,16),(0x2591fbed,12,24),(0x572f2bcb,12,31),(0x1306c474,12,36),(0x7c66f25,12,43),(0x26c8f8,13,43),(0x1b8bc597,14,18),(0x6aae652,14,19),(0xe2b789,14,43),(0x3661753,14,46),(0x6b3367,16,20),(0xee524,16,43),(0x18478a1,17,18),(0x9b008e5,17,24),(0x166c079,17,31),(0x368e64b,17,36),(0x42a588,17,43),(0xf239aa4,17,50),(0x1518137,18,43),(0x282ca8e,18,48),(0xe6d3cc4,18,49),(0xff6c5eb,18,50),(0x32a15844,18,51),(0x33a7aa2,19,29),(0x5107cbc,19,48),(0x26796af7,20,45),(0x982fba0,22,29),(0x1a2ac6f,22,31),(0x1ebd75b,22,43),(0x1575600,22,46),(0x18024071,22,50),(0xe4160b9,24,49),(0xec4a537,24,50),(0x13248a2f,24,51),(0x2a306f0,26,50),(0x2d0ed20,29,31),(0x3091927,29,33),(0xb7766ce,29,36),(0x20feb13,29,43),(0x1b2a347d,29,45),(0x2b768bd,29,46),(0x1d48c94c,29,49),(0x26976539,29,51),(0x4c87827,31,45),(0x2562e136,31,48),(0xd29064a,34,46),(0x2dc81dd,34,50),(0x2438942,35,43),(0x395ba896,36,45),(0x31fead,43,45),(0xd3dac8,43,48),(0x423cae2,43,50),(0xe855a6,46,47),(0xa57cf70,48,49),(0x45b3f4e,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2d7324c,![1,0,1,0,0,0,2,1,-1,2,-4,2,1]),(0x42ccd,![17,12,-12,0,-14,35,-1,-6,-24,17,-5,-4,-40]),(0x40976,![2,40,4,0,23,-4,-3,-32,-3,9,-1,5,11]),(0x1407b4,![8,17,2,0,-7,-2,-25,32,-40,7,5,-28,34]),(0x99727,![19,31,21,0,-40,-26,21,10,-2,-15,27,22,-11]),(0x29270,![3,7,-31,0,-21,36,-32,6,-10,-26,27,0,-40]),(0x1d1e3,![7,19,-21,2,-3,-22,-9,-9,40,-25,37,-38,38]),(0x112a2e9,![4,3,-3,0,-2,0,3,-3,-1,3,1,4,1]),(0x94073,![12,32,40,-2,-5,-24,-11,8,-15,-8,16,3,-13])]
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
theorem conclusion : AffineWireTree.Solves t3298 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3298

namespace W113Vega13.C08.N3301
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3301
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3301.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x379e2,0x11012000011,[.raw 2 0x3d77ff5 27 0x1330205341431142d012b32240420021916110210080e0a0c3c17]⟩,⟨2,0x19eea,0x11021000011,[.raw 2 0x3d7dff5 25 0x1330205342d31022b021e161802131210040f120e0a0b3c15]⟩,⟨2,43007,0x11012000111,[.raw 2 0x3d77fd5 10 0x1330202040131020c04]⟩,⟨2,7978,0x111021000011,[.raw 2 0x357dff5 25 0x12f0205341431192d012b3c24022002191818020f080e4115]⟩,⟨2,65096,0x1100102111100,[.raw 2 0x17df55f 27 0x5341431142d012b32240420021916110210080e0a0c3c17013302]⟩,⟨2,77445,0x1100120111100,[.raw 2 0x17df55f 25 0x5342d31022b021e161802131210040f120e0a0b3c15013302]⟩,⟨2,0x2481b,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017013102]⟩,⟨2,25603,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,19005,0x1000120111100,[.raw 2 0x1fdf55f 25 0x5341431192d012b3c24022002191818020f080e4115012f02]⟩,⟨2,0x43f23,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3301.length) := [(9218,0,0),(18364,0,1),(17441,0,2),(16797,0,3),(15802,0,4),(15034,0,5),(17282,0,6),(18119,0,7),(15378,0,8),(15990,0,9),(16947,0,10),(17740,0,11),(17523,0,12),(9423,1,1),(17688,1,2),(0x60d60,1,3),(15728,1,4),(15201,1,5),(17280,1,6),(17713,1,7),(15136,1,8),(16069,1,9),(17158,1,10),(17270,1,11),(0x29a34b,1,12),(0x1f106d,1,20),(0x2ef80,1,24),(11246,1,43),(0x2057c5,1,48),(0x6b2e8,1,50),(8272,2,2),(15917,2,3),(15990,2,4),(15991,2,5),(17601,2,6),(16731,2,7),(16300,2,8),(16749,2,9),(17939,2,10),(17002,2,11),(16304,2,12),(0x353b48,2,36),(7845,3,3),(16387,3,4),(16740,3,5),(17420,3,6),(16320,3,7),(16972,3,8),(17368,3,9),(17941,3,10),(16524,3,11),(0x23873,3,12),(0x9b20d,3,14),(0x639ba,3,24),(0x2750c,3,25),(8654,4,4),(18009,4,5),(16719,4,6),(15668,4,7),(17831,4,8),(17509,4,9),(17100,4,10),(16114,4,11),(15859,4,12),(8799,5,5),(15785,5,6),(16412,5,7),(18613,5,8),(16699,5,9),(17390,5,10),(16067,5,11),(15669,5,12),(8260,6,6),(17715,6,7),(16445,6,8),(15620,6,9),(16367,6,10),(17582,6,11),(17605,6,12),(8600,7,7),(15275,7,8),(17794,7,9),(16424,7,10),(16870,7,11),(17123,7,12),(9044,8,8),(17496,8,9),(16079,8,10),(16394,8,11),(16330,8,12),(8197,9,9),(16562,9,10),(16486,9,11),(16789,9,12),(0x129ab7,9,36),(0x1dfe45,9,51),(0x22df0d,9,52),(7750,10,10),(16467,10,11),(18296,10,12),(9061,11,11),(16832,11,12),(0x1a438a,11,36),(87562,11,52),(8001,12,12),(0x56f2b,12,50),(0x2483f,13,20),(34303,13,43),(52438,14,16),(0x69a93,14,29),(0xf42cb,14,34),(0x2ef1d,14,36),(0x29c27,14,50),(0x2d7b2,14,51),(56779,14,52),(0x2d9f5,16,29),(31323,16,43),(0x8a369,16,45),(35420,17,29),(0x5c175,17,52),(0x64382,18,49),(0x1d441,19,24),(13640,19,29),(15994,19,43),(0x1b1a2,19,52),(22725,20,45),(0x94ba9,20,49),(323,20,51),(14662,22,43),(86947,24,29),(0xf5dca,24,34),(0x4c12d,24,51),(0x2b38e,25,29),(0x20c8b,25,52),(29739,28,43),(0x422ef,29,36),(9934,29,42),(31371,29,43),(0x195962,29,49),(0x5bec5,29,50),(0x8392c,29,52),(246,31,43),(15261,34,43),(0x3603c,34,49),(0x10c4c3,34,51),(0xbfcb7,35,36),(11529,35,43),(0x204f34,36,45),(0x14c06b,36,48),(8853,42,51),(8429,43,47),(29298,43,51),(36474,43,52),(0x53b44,45,50),(0x31309,46,51),(0x4e2c3,48,49),(0x269d0,48,51),(0xc2012,48,52),(0x5718b,49,50),(0x243b9,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(71,![20,5,7,-4,-16,35,27,-40,-22,34,-33,-9,16]),(2682,![27,20,-16,-20,-30,-26,12,40,-39,27,22,-21,-8]),(935,![5,-11,5,-14,-5,12,40,-32,-12,16,-15,-23,37]),(1994,![1,-3,-2,-1,0,0,1,2,1,3,-4,4,-1]),(839,![6,-25,-20,-7,-4,2,10,21,6,29,-40,36,-6]),(1236,![6,3,-32,-38,-19,-9,22,-2,-3,25,40,-12,-38]),(1970,![4,-4,-8,0,1,20,21,-17,-28,40,-28,7,18]),(2286,![4,-32,-4,1,-7,-4,21,-8,13,-16,-10,40,-13]),(404,![39,40,21,0,-24,-34,18,15,-32,-19,-2,27,21])]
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
theorem conclusion : AffineWireTree.Solves t3301 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3301

namespace W113Vega13.C08.N3303
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3303
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3303.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,33665,0x21011000011,[.raw 2 0x3f75ff5 29 0x133022d353234052d022b02211220021214111410020f020e5a0c6419]⟩,⟨2,0x3c06a,0x11021000011,[.raw 2 0x3d7dff5 23 0x133025031032b021f021a201802131e10040f200e5513]⟩,⟨2,0x19e97,0x11012000011,[.raw 2 0x3d77ff5 23 0x1330205351931192d012b3c240220021918110a0e3c13]⟩,⟨2,42804,0x11012000111,[.raw 2 0x3d77fd5 10 0x1330202040131020c04]⟩,⟨2,56603,0x1100102111100,[.raw 2 0x17df55f 23 0x5351931192d012b3c240220021918110a0e3c13013302]⟩,⟨2,44684,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021934012b012a0a1a0a160a150a100a0e4b11]⟩,⟨2,60142,0x1120100111100,[.raw 2 0x17df55f 29 0x2d353234052d022b02211220021214111410020f020e5a0c6419013302]⟩,⟨2,30784,0x1100120111100,[.raw 2 0x17df55f 23 0x5031032b021f021a201802131e10040f200e5513013302]⟩,⟨2,25519,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1934012b012a0a1a0a160a150a100a0e4b11013102]⟩,⟨2,0x1fa7f,0x1120010001111,[.raw 2 0x17f7f55 19 0x135020f340a33052e0a24042002190411140f]⟩,⟨2,3456,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x35e08,0x121101010001,[.raw 2 0x375ddfd 25 0x193419323230012b01260a21141d0a180a12320c6415012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3303.length) := [(1850,0,0),(3380,0,1),(2709,0,2),(2653,0,3),(3512,0,4),(3295,0,5),(3737,0,6),(2986,0,7),(3092,0,8),(3220,0,9),(3326,0,10),(3266,0,11),(3477,0,12),(1571,1,1),(3307,1,2),(3313,1,3),(3347,1,4),(3187,1,5),(3132,1,6),(3190,1,7),(3145,1,8),(3197,1,9),(3133,1,10),(3112,1,11),(3157,1,12),(0xd13ee,1,14),(0x4f99a,1,15),(50109,1,17),(0xcc855,1,18),(0x4246d,1,20),(0x4093f,1,23),(0x21284,1,27),(0x93874,1,29),(0x59cd0,1,33),(45663,1,42),(0x11df1e,1,50),(1742,2,2),(3843,2,3),(2800,2,4),(3372,2,5),(3520,2,6),(3330,2,7),(3164,2,8),(3457,2,9),(3161,2,10),(3022,2,11),(3655,2,12),(1841,3,3),(2707,3,4),(3431,3,5),(3379,3,6),(2987,3,7),(2949,3,8),(3319,3,9),(3527,3,10),(3450,3,11),(3184,3,12),(0x2fa86f,3,14),(0x125050,3,24),(0x19b4c,3,25),(0x1a36d0,3,45),(0x5fa493,3,49),(1783,4,4),(3026,4,5),(3358,4,6),(3245,4,7),(3543,4,8),(3317,4,9),(3311,4,10),(3552,4,11),(3081,4,12),(1875,5,5),(3945,5,6),(2636,5,7),(2747,5,8),(2909,5,9),(3181,5,10),(2656,5,11),(4101,5,12),(2477,6,6),(1681,6,7),(2170,6,8),(3271,6,9),(2737,6,10),(1823,6,11),(4774,6,12),(2122,7,7),(4144,7,8),(3369,7,9),(3392,7,10),(4151,7,11),(1775,7,12),(2224,8,8),(3768,8,9),(2750,8,10),(3478,8,11),(2418,8,12),(1811,9,9),(2772,9,10),(2878,9,11),(3177,9,12),(1762,10,10),(3490,10,11),(2947,10,12),(1952,11,11),(2162,11,12),(0x90b03,11,36),(2281,12,12),(0xe67c1,12,53),(17388,13,43),(86626,13,50),(0x1c811,14,29),(0xa5a81,14,34),(0x82b84,14,36),(0xe0f5a,14,50),(0x28bd5,14,52),(15022,15,43),(0x63eaf,16,36),(29240,18,43),(0x198ef,18,45),(0x5c50d,18,49),(0x2e767,19,24),(13390,20,43),(91225,20,49),(0x2b7e1,21,51),(0x19b4c,22,49),(39548,24,29),(0x5c4f0,24,34),(0x2be01,24,36),(2614,24,43),(43575,24,50),(0x3e84a,24,51),(0x3b782,24,52),(0x1ec23,25,29),(3633,25,51),(81,26,43),(10823,27,43),(0x2dfa4,27,49),(15165,29,31),(31453,29,43),(0x2a7b1,29,45),(0xf45bc,29,49),(27729,29,50),(5769,31,43),(0x56da8,31,52),(0x5eae4,32,36),(0x69019,33,36),(0x1c866,34,43),(0x3ca4f1,34,45),(0x150268,34,49),(0x77720,36,39),(0x452aa8,36,45),(0x91ccd,36,47),(0x1461b6,36,52),(0x103114,36,53),(468,40,43),(320,41,43),(12658,42,51),(369,43,53),(0x44975,45,50),(0x1c94d9,49,50),(0x1706eb,49,52),(0xdb82a,50,52),(0x18a5e5,51,51),(87307,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(790,![5,0,11,10,0,11,40,-33,-25,4,-6,-25,29]),(2425,![7,0,1,19,-10,-11,2,3,-7,-40,22,1,1]),(827,![11,0,-10,-9,-13,32,30,-26,-29,-29,10,-15,40]),(202,![1,0,-1,-29,6,9,22,-5,39,39,-40,-29,23]),(130,![4,0,36,-35,-9,6,7,-40,4,4,13,16,-30])]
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
theorem conclusion : AffineWireTree.Solves t3303 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3303

namespace W113Vega13.C08.N3304
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3304.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x10308b2d6289c834,0x1102111000,[.raw 2 0x3f5f57f 34 0x13502030478317d2d052b01fa2402210220021f041902120210020f019a0e028419]⟩,⟨2,0xa3ab16c51f05e48,0x1100102111100,[.raw 2 0x17df55f 33 0x78317d2d052b01fa2402210220021f0419021268110210020f320e02841b013302]⟩,⟨2,0x132b9e96404690c,0x1110012001111,[.raw 2 0x15f7f55 25 0x2d31372d022b161f02120211260e020d5a0c5a036415013502]⟩,⟨2,0x921586155191430,0x1100120111100,[.raw 2 0x17df55f 23 0x5031032b021f021a201802131e10040f200e5513013302]⟩,⟨2,0xc5e1dff0e358b04,0x11021000011,[.raw 2 0x3d7dff5 23 0x133025031032b021f021a201802131e10040f200e5513]⟩,⟨2,0x4586c3f94f6bbb0,0x1110012000111,[.raw 2 0x15f7fd5 34 0x78317d2d052b01fa2402210220021f041902120210020f019a0e0284190135020304]⟩,⟨2,0x184c81133ea1a2c,0x11012000111,[.raw 2 0x3d77fd5 10 0x1330202040131020c04]⟩,⟨2,0x109e9091f21c7eb0,0x111021000011,[.raw 2 0x357dff5 25 0x12f022d31322d022b6424021f021928180211020f120e6915]⟩,⟨2,0xd4c8b46c9f56438,0x1110010201111,[.raw 2 0x15f7f55 27 0x3c31032b14230220041f021a1c16041222101c0e020d5517013502]⟩,⟨2,0x19bc5359956030c,0x1010010201111,[.raw 2 0x1df7f55 25 0x2932d082b032a281f28160a1528120a1002ac110135020b04]⟩,⟨2,0x32cd36a033cd550,0x1000120111100,[.raw 2 0x1fdf55f 25 0x2d31322d022b6424021f021928180211020f120e6915012f02]⟩,⟨2,0x2d7c64f53e25c8c,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1934012b012a0a1a0a160a150a100a0e4b11013102]⟩,⟨2,0xcf9d9ef42114ab0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xaac3b95a85febfc,0x121101010001,[.raw 2 0x375ddfd 25 0x193419323230012b01260a21141d0a180a12320c6415012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3304.length) := [(0xdd015c956ce935d0,1,9),(0x26f1ea49993758d50,1,12),(0x8f44c3a1c77fd108,1,14),(0x111cf25e7b51528,1,18),(0x505005475af551f8,1,19),(0x4c1bb9945bedfa60,1,24),(0xcb74931126aa01d0,1,52),(0x63e2ede94dde11e0,3,14),(0x6d795d905a7ee1e8,3,17),(0x22e6b41b3d614048,3,25),(0x23094c3bcd818a90,3,26),(0x6c0fe140905afab8,3,35),(0x128b38efe2ee13eec,3,45),(0x7719991d853026dc,3,48),(0x23d9145612d418d8c,3,49),(0x2920615180b1a388,9,26),(0x1278724f7b76807d0,11,11),(0x49c101c442704258,12,14),(0x27ea5f791397d0a8,12,17),(0x592f70a38d26a78,12,24),(0x20631548c38080,12,33),(0x2b0192d28fcbc70,13,36),(0x1eac4379a381cec,13,43),(0xae29571207daf64,13,50),(0x1618e0d36af75970,14,29),(0x47dad1f7fde8d3e0,14,50),(0x141a192b61a45550,16,16),(0x12d5b8243427f7d8,16,31),(0x1c75f11d0b6a7ad8,16,33),(0x6adbff48559facc,16,43),(0x1199fa06dc103a00,16,45),(0x1183b3c7e032eb0,16,48),(0xfdfd5d46c4f8c78,16,49),(0x2257f4dfb1ace18,18,43),(0xa909f2d0a6b28dc,18,45),(0x195c8290dd11d864,18,49),(0x14269904b67096c4,18,53),(0xc8e2d6ab7d451e0,20,24),(0x178322caf5762d2,20,43),(0x68d14bde67b2444c,20,45),(0x3c6136040648b0b0,20,49),(0x563ab7f7c7b2888,20,53),(0x80d20150c63abe,23,43),(0x45aa22d40324628,24,24),(0x8b5445a80648c50,24,29),(0x62b48c0b383dd4e8,24,36),(0x726c03eb6be7b6,25,43),(0x1cdc96756c17284,26,43),(0x2a75ff62c87aa128,29,31),(0x39792165d5f2206,29,43),(0x3629ab04e5b57210,29,45),(0x755710893be503c0,29,49),(0x83f8804ad1f7904,29,50),(0xad45be1cd5a2c44,31,48),(0x306437bef94e42e,33,43),(0x3e07bbe3d14d662c,34,45),(0x31e17f68e91b6720,36,36),(0x1bb0b132cfb0ffc,36,38),(0x18428c4e9f4ea1af4,36,45),(0x3b21792adfc87104,36,49),(0x51646df7e57159,40,43),(0x9a23532755750,43,43),(0x28b5b16f060d9c1,43,45),(0x19c1c438ad5eb2,43,46),(0x374c91b3540f3e68,45,48),(0x7ad8eac90eeeffa,45,51),(0x2e5ab64c751cde40,46,46),(0x26d7d7832d0e4490,46,51),(0x12e8799221ede54,47,48),(0x15642ef61a25a72,48,48),(0xa8962ec724a42b4,48,49),(0x2bc94173b07f4b8,48,51),(0x814b72f9fa092750,49,50),(0x2f7fc2de1cccf06c,49,52),(0x697a18f206b87f0,50,52),(0x40a032f5708280b0,51,51),(0x559e6d579307701e,53,53)]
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
theorem conclusion : AffineWireTree.Solves t3304 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3304

namespace W113Vega13.C08.N3308
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3308
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3308.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2c62a1c7f4d24eae7500,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x13d39ec84518abfcda94,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x1ddd085fb398b645259e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12e020131020204]⟩,⟨2,0x8c9777b8242db56bd388,0x111021000011,[.raw 2 0x357dff5 31 0x12f0219341933643101962d072b022602de240a1e0a19018218280e02f717]⟩,⟨2,0x39a5324998fee04122ba,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x66125fe41a740c5bf32c,0x120100111100,[.raw 2 0x37df55f 21 0x5360a330530052d0a220420041d02180f11012e02]⟩,⟨2,0x14926d3b25d13a88624e,0x100101211000,[.raw 2 0x37ddd7f 29 0x13102192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,0x3670fc8673d31d363e48,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xa0429b265e365093efc,0x1011010002111,[.raw 2 0x1d77fd5 12 0x1360133012e020908013102]⟩,⟨2,0x4f3d9362d85391126f2a,0x1010010002111,[.raw 2 0x1df7fd5 10 0x1360133012e06012c02]⟩,⟨2,0x17b50f76616e62f8bbf8,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017013102]⟩,⟨2,0x3306095e1ce24987da6e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x7e385a7eb8cc577adf48,0x1000120111100,[.raw 2 0x1fdf55f 31 0x19341933643101962d072b022602de240a1e0a19018218280e02f717012f02]⟩,⟨2,0x8eda0c65faea387723ee,0x10010002111,[.raw 2 0x3df7fd5 10 0x136020133012e012c06]⟩,⟨2,0xd77b5cc8755496de12e,0x10010001112,[.raw 2 0x3df7f57 19 0x13602032b022a01261925141314120a117d0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3308.length) := [(0x3481d44b2fdb60586858,12,43),(0x118683471800675b5fa4,13,13),(0xcfedb6bb57cd7e2d4abe,13,46),(0xd292c2fde491eee61aa,13,51),(0x6905f87fc7e501fff358,13,52),(0x53c3a3a498f8f89983bc,14,18),(0x2ea98567344915ed09f2,14,46),(0x3ebcab7404f392fcd12c,15,29),(0xab0b6791bfb9d58a7420,16,16),(0x5c26b40b4a18eb4fd2ac,16,24),(0x190368bcc80a4d6f4ee0,16,33),(0x78af7da53c89432b0cec,16,36),(0x24792d14f27f960d7a18,16,43),(0x14de25d0ed259ab287e62,16,45),(0xb8528920e4182b8b150,16,54),(0x5e3ea41bc6b1584b4eca,17,49),(0x4c436ca9226aa7fbb22c,18,24),(0x17dce0056a623c24cbf0,18,25),(0x3dc5467be250cff8ddd4,18,48),(0x9e0eb35e75622b1c778c,18,49),(0x65eff4d17c7f00018d2c,19,36),(0x148065cc4a0e8aa2823b0,20,24),(0x114268106fbd2e6be40b0,20,25),(0xe40f63c75252051c2adc,20,32),(0x1fe0e031e46fb9065a64c,20,36),(0x18ae0010496684392abe,20,43),(0x1e6fd8b16143fa5c1f68,20,50),(0x9b4a8575c550e4819f94,22,36),(0x2399ddbcd26d6522f9c80,22,54),(0x71cca443a9a46d8f267c,23,48),(0x292fdacfca976e9d947c,24,24),(0xe8d3777dd8f2a76eac6,24,43),(0x23c435fce562a762d39c,25,29),(0x1aefd38c47ee5b32dfc18,25,34),(0x606ea3d9de9628afdcc,25,42),(0x5bd8af745b8d1060832,25,43),(0x70fbcca0c6626052df60,25,51),(0xd0300794036962c56500,26,36),(0x10090bf5b37735b4e9834,26,46),(0x1319b4e58cbd1e7b6ac84,27,54),(0xbcfc3d14056a68ec7cf4,28,36),(0x47eb88bd4b6ac6c284ae,28,49),(0x8e7363b2b3f542c75f84,29,30),(0x66d1894d670420d23f08,29,31),(0xda531499df43166a083c,29,36),(0x36635b3df6c2f7a667e,29,38),(0x160e195e08a5aeb398c,29,42),(0xe9d3757caa2bbc6a5b2,29,43),(0x226c26d11035752e313c,29,48),(0xd8d1c0f3d03f212e230,29,52),(0x85a2ea53effe6cbe332e,30,54),(0x47320abd6f3bc827f704,31,54),(0xa5dffc4d73b4c9fcf3c0,32,36),(0x981bbc6424bd772b94ee,32,45),(0xb85403c1aad86de44022,32,49),(0x1368c30738ecaf0bf0c6e,33,45),(0x33ce7c4b4eff72b5ca54,34,38),(0x6f6d0a47834cbb1fb80,34,42),(0x57b35a3f79054dc8120,35,42),(0x499ce9c42e220bc12d8,36,41),(0x840cfbd3e2be635d060,36,43),(0x79da07dba8376fd57fb,38,46),(0x61b9a061c356a4aae9f3,38,49),(0x114af698cc8cf99bdd52,40,54),(0xce366a5b8823380486,41,43),(0x2b39b5c190773ee5471f,41,54),(0x1a2002260634ead10ea7,42,49),(0x18117ea5ff91dd94565d,42,50),(0x55d6832435415bec63c,43,43),(0x1c29480b2913515fadfe,43,45),(0x293d65362be4265582e,43,46),(0x8b347b63c6199c77814b,43,49),(0xafe74277c4649d9d041e,46,48),(0x50367b9bdce7d561e71,47,48),(0x94b2facdf9140dc2dbef,48,48),(0x94b2facdf9140dc2dbef,48,52),(0x40d6a0e913e284f46471,51,52)]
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
theorem conclusion : AffineWireTree.Solves t3308 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3308

namespace W113Vega13.C08.N3310
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3310
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3310.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x50cef65a38b8120,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x193e55c534f05a40,0x111021000011,[.raw 2 0x357dff5 31 0x12f0219341933643101962d072b022602de240a1e0a19018218280e02f717]⟩,⟨2,0x1860f994437bd6e0,0x1000120111100,[.raw 2 0x1fdf55f 31 0x19341933643101962d072b022602de240a1e0a19018218280e02f717012f02]⟩,⟨2,0x2f40255ea284040,0x100102111000,[.raw 2 0x37df57f 8 0x13102012e020204]⟩,⟨2,0x5b54443275f8660,0x100101211000,[.raw 2 0x37ddd7f 29 0x13102192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,0xc643d7d5b9fc0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x9e82785c5f49660,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017013102]⟩,⟨2,0x9ca4a89ecbee580,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xbc61b2e9b2ae2a0,0x121101010001,[.raw 2 0x375ddfd 29 0x4b371932019630072b02261420461d0a1c1e181e141e11029317012d02]⟩,⟨2,0x3e341eb79521880,0x110001001112,[.raw 2 0x35fdf57 37 0x1350201e13703f430182b022a022903c22403c2225a1902b61814176e146e13141006b91b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3310.length) := [(0xedac9be88024f00,1,13),(0x47ef68bbbac04fc0,1,18),(0x25caf392f36e8740,1,29),(0x58141f763b764480,1,55),(0x1b25895e7173f340,3,52),(0x99cf7de5cbeaa180,9,25),(0x34b3514bc27e6340,11,52),(0xc079edf90eeb48,13,43),(0x81508b5c3ab1cd0,13,53),(0x13471f80617fbb00,13,55),(0x11be3dcc81741700,14,34),(0x4bce4c2412af1800,14,55),(0x2c74636adf21afe,15,43),(0x117b18473d92d50,15,45),(0x4426949e5be466e8,15,49),(0x57e5c25898ff0be0,16,45),(0x38a973deba8b800,17,24),(0x15da7bbb3902e8,17,43),(0x8bab6cde2fc9660,17,49),(0x2842cfd9fb83ce20,17,53),(0x3a5992130517e6,18,43),(0x19e24e9a9acd5260,18,49),(0x3ce6d82d2be9d0,18,53),(0x296bd447e81a2e0,19,43),(0xd0cc08b5356fde8,19,49),(0x250f2fa9df831ac0,20,24),(0x494036aeca358c0,20,25),(0x96fa255072c5480,20,32),(0x30c3f50b907ba18,20,43),(0x35fa5fc320cf2e70,20,45),(0x22b3c1fed1d62a0,22,46),(0x1de3d3b0643f8100,24,24),(0x872673c469cd380,24,25),(0x1b1dbf9f05be84c0,24,29),(0x2a7b8d8a1ebdc50,24,43),(0x1baed833c4cb9810,24,45),(0x18f71b39b0f25750,24,49),(0x11d4ca43c4033fa0,24,50),(0x39637107e1c0a2a0,24,55),(0x233601c7bffd700,25,29),(0x13c0c6cdf0b36880,25,54),(0x10f78f18667dbfc0,26,46),(0x2dedeb8975463fb0,26,53),(0x9348cd2557fe5d00,29,36),(0x22411e1790381980,29,46),(0x2ce99b16e365ff80,29,49),(0x30f19a380c28a130,29,53),(0x1a3332c9a43f5f0,31,45),(0x40e84f421b9fda0,32,39),(0x5fa075dbce82260,32,49),(0x290e22e547c51b20,32,55),(0x5f155c82ce1cee00,34,50),(0x1cb7fb654bf09940,34,52),(0xb8851c714b7dcfa0,35,46),(0xc64da1d5bddb6d40,36,45),(0x58ee1b240e1d8a0,39,39),(0x3ebf550a259db610,39,50),(0x2b582b7bc21ccd,40,43),(0x5e87b0a2ab97d8,40,45),(0x91ce0b858af944,41,49),(0xe9c8ea2ba101f8,42,45),(0x1f8ca7764088db0,42,49),(0x43d355d4e79860,43,43),(0xa51def5c44ed7a8,43,45),(0x12c4b2c315c49c,43,49),(0x1c97dde02575c5,43,51),(0x1674eea923ab338,43,55),(0xc4544d86d3a52b0,44,53),(0x132052ac76de6e28,45,46),(0x291086f910248b68,45,55),(0x18d64574cb846060,46,47),(0x1b53f647902e120,46,48),(0x197d7b1b3f138640,46,53),(0xa05675538180cf0,47,48),(0x123c85f9e9a4e90,47,52),(0x18b6fb456e1ca4c0,48,48),(0x18b6fb456e1ca4c0,48,52),(0x5924448bfb8fa158,48,53),(0x79bfa6e7e45c54c,49,51),(0x15801e5830cbab60,50,50),(0x16d66c29953943c0,51,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3310 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3310

namespace W113Vega13.C08.N3311
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3311.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x13a10cce52e3b556b5a,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x54423b3c2226709e734,0x110101020011,[.raw 2 0x35ddff5 32 0x1963201963101962d062b012902ac240a21781d3c0d03db1301370133012e06]⟩,⟨2,0x1311c4287b0f653d10c,0x111021000011,[.raw 2 0x357dff5 25 0x12f02193719341933322d022b022601c8240a19281801af13]⟩,⟨2,0x1fecda7b09f67e41074,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x1e88d4bfc2393845a64,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x18b226475c7442184fc,0x110101000211,[.raw 2 0x35ddff5 10 0x1320201370133012e06]⟩,⟨2,0xf49979ec067ae0824,0x1011012000111,[.raw 2 0x1d77fd5 25 0x19373232502e192d012b02210c1802150a110c0e5515013102]⟩,⟨2,0x19e439598c2f68c391a,0x100102111000,[.raw 2 0x37df57f 25 0x1310219373232502e192d012b02210c1802150a110c0e5515]⟩,⟨2,0x13da44b461bb9747f18,0x1001010121100,[.raw 2 0x1f7775f 32 0x1370133012e0601963201963101962d062b012902ac240a21781d3c0d03db13]⟩,⟨2,0x4b8a1cdb9efdfe1a16c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3dc66b1bfaa69d3921e,0x1011010200111,[.raw 2 0x1d77fd5 23 0x19371936322d032b032a0a1d14160a140a0e6413013102]⟩,⟨2,0x4967d24b18fba41fcc0,0x1000120111100,[.raw 2 0x1fdf55f 25 0x193719341933322d022b022601c8240a19281801af13012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3311.length) := [(0x6a37dfd3bdb268de2c8,3,13),(0x171fdf8e5088a0843e6,3,43),(0xa5f0163839cecde154,12,43),(0x4402b57890edea99970,13,36),(0x2f8e312a1c91a0bf42,13,43),(0x36948ee237de5fa0792,13,49),(0x46d3091de293ce9abf2,13,52),(0xfd431c87a20fc35334,13,53),(0x20ca69fe7ff20d667ec,14,18),(0x19e3aa9c39f3a54de60,14,19),(0x1fc5555c037819cdc0,14,20),(0x57fcfecda82effe6080,14,34),(0x9b6667a2b35bc1bc214,14,46),(0x18a604964de955b0276,14,52),(0x120d3683dda8ca08bae,15,49),(0x4f3f0b86409ee833cd8,16,29),(0x2f81d104e59cc4656e4,16,36),(0x5f2902ece083d88e4e,16,43),(0x116f36483f245162c2b8,16,45),(0xfdf3d8242a95bc4f0e,16,52),(0x8fa359b89589e3fc2e,16,53),(0xc40b9387d8ba455898,17,46),(0x6876c8222b7d91995b2,17,49),(0xa4e8b33f6a2e1a59a0,18,43),(0x2556bffeb0a49c56db6,18,48),(0xc4e9713b8ef88bdb150,18,49),(0x46b082e13280ed49920,18,52),(0x7d79d8e7294c9d1c55a,18,54),(0xb08f32fc75185c14402,18,55),(0x21eb3fb98f3a8bc3fa4,19,46),(0x2d22d6164e26856212a,19,51),(0x25159ef8f2f68abc110,19,54),(0x154669a9641390b326,20,38),(0x1485093952fa025bda58,20,45),(0x103a88b76661ea88e0f4,20,49),(0x417ac39f27d6628000,20,55),(0x847a321c164eeb0909a,22,46),(0x21c407e72a7203f3f6,22,52),(0x346839cf4330615c6a,23,48),(0x2a73e562b20640510fc,24,24),(0x13f0940171cdf2e19e4,24,48),(0x3752ac67b340f0a9ff6,24,49),(0x1a62cc458f074c8bb2,24,55),(0x84c0df786fd1143756c,26,46),(0x6b695f868c66c34116,26,48),(0xf232b66e4826bf52bc,26,52),(0x2f9acd1e386388569a8,29,29),(0x6a75f4fcc75bdd6a54,29,32),(0x7e0f64a86ec79922eec,29,36),(0xb1cbe8a9692e207b44,29,43),(0x10c50312f4586d278314,29,45),(0x14dde5288ac0f35a0520,29,46),(0xbca46a6b4de7f5c5532,29,49),(0x56457e0f812a310e37a,29,50),(0x341a583d7f3b73f2280,29,53),(0x54b5c4bffec09998d7c,31,48),(0x23d60c135935b5e558,31,51),(0x145a580d59940c091a,31,53),(0x17c7ad49e070dd1a4e4c,32,36),(0x23d450d000bcb0face,34,38),(0x243af394929ad690d0e,34,43),(0x5a516c9e7a2be53bc44,35,52),(0x34caa759d7237307e86,36,38),(0x4015b47dceb944c1a,40,43),(0x1ee12303431cd95c12,40,49),(0x533fb820eaacfdfa36,40,53),(0x9215bcde532babd639,41,53),(0x8219d0a2b7e5f0b1f6,42,53),(0x5adb292b1cfe66ded,43,43),(0x2515b6b2bd86954bec4,43,45),(0x4c2e4a26889357e72d,43,46),(0x56d4ff19fbc04257fb,43,49),(0x9d720468eeb33940436,44,48),(0x140c98f6301786311037,47,48),(0x150f75943555ff62c1f,48,52),(0x7396169be3d05778c90,48,55),(0x11bf6b319b1a93820422,51,52),(0x23e1be3f85017756256,52,53),(0x158ed19f8e3f88324efa,53,53)]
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
theorem conclusion : AffineWireTree.Solves t3311 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3311

namespace W113Vega13.C08.N3315
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3315.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xf4e7421ce929ff8630,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0xaa0004c110e38fb5ba0,0x111021000011,[.raw 2 0x357dff5 23 0x12f0214351934192d012b3c240a2002191818020f5513]⟩,⟨2,0x97f2d98843d8c687d00,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x139147be1c4127fc4e8,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017013102]⟩,⟨2,0x63e1cd0c90bc212e990,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12e020204013102]⟩,⟨2,0x1df0abb55d117d3cbf8,0x1011210000111,[.raw 2 0x1d77fd5 27 0x5380a360a3505340f320f2e012b021b04180a14020e2317013102]⟩,⟨2,0xea16789619f0b935330,0x100201111000,[.raw 2 0x37fd57f 27 0x1310205380a360a3505340f320f2e012b021b04180a14020e2317]⟩,⟨2,0x12366a5cb2d5bb0f1088,0x120100111100,[.raw 2 0x37df55f 37 0x2ac3802ac3301962d062b012601fa2302de2201be2001b41d0a1a32183c16068719012e02]⟩,⟨2,0x1bca88a14671795d1330,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x839d3911d7da2f0f08,0x1020010101110,[.raw 2 0x1ff7757 19 0x12d0219371930022b02261e1d0a140a12640f]⟩,⟨2,0xdc20de1dd6277c9a628,0x110201000111,[.raw 2 0x35fdfd5 8 0x132020135020304]⟩,⟨2,0x92231e2724209e16c50,0x111021000001,[.raw 2 0x357dffd 21 0x1300205380533052d0a2402210419041814010f11]⟩,⟨2,0x1af7c46b8d1849bbdd08,0x120101010001,[.raw 2 0x37dddfd 42 0x2ac38079d3702ac3503a9330784317d3005d52e04d82d2a2b0128062602e81d460d0bf51b012d020904]⟩,⟨2,0x49689682601fecc8d48,0x1000120111100,[.raw 2 0x1fdf55f 23 0x14351934192d012b3c240a2002191818020f5513012f02]⟩,⟨2,0x7f779e69b08825746a0,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x30054eb7e81a1e2e138,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1aac57bd7865b9b56f8,0x101121010001,[.raw 2 0x375ddfd 35 0x2f73502f73402f73102de30192c102b0128018c1d01aa1b0196180a0d068717012d02]⟩,⟨2,0x7b5b83d7c833ed72b98,0x1001210111000,[.raw 2 0x1f7757f 8 0x135020304013202]⟩,⟨2,0x3f09c8b6b8196f7e780,0x110120001100,[.raw 2 0x35dff5f 23 0x1380201290521051e0a1a2019051705150511050d6913]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3315.length) := [(0x2a2536ce0cdbe07e08c0,1,13),(0x239a3850cd593ee9b460,1,15),(0x11b726491815616fd1c0,1,33),(0xbc14be3f0186b6579b0,1,38),(0x23692aea24f2fa73510,1,41),(0x190a91afe309ea87d7a0,3,25),(0x2af34f397e686ecde00,13,43),(0x1e5bbb1f30cfd5c9eff8,13,46),(0x10ab7178167cdf4e7650,13,49),(0x30af08a3c38e33ffff30,13,52),(0xb28c113c305f1eb2e00,14,36),(0x481e9d6ab10abac50f0,14,50),(0x190a4ae7f143c9d3fb18,14,54),(0x3a918dfe7b971a22648,15,56),(0x518638c3cb8904903ee,16,43),(0x516d546a036ad61805f8,16,45),(0x1aa7eaf7e51f4c78f398,17,49),(0x2de710f09d3d1aab7858,17,53),(0x355683486b53552c630,18,25),(0x10b59bcac6432f721798,18,52),(0x1c808f3c63b7c02f2d50,20,25),(0x96d9c12651e2e1d2b950,20,45),(0x1aa5b5550e654de43c8,21,55),(0x61115cb1dd2b5d28fa,22,43),(0x512aad4365a5bec3100,22,46),(0x362e06c1d81672d9070,22,48),(0x122b571cf255e304b3e8,22,56),(0x196b20b418de3e1fd040,24,34),(0x45abfd7d21d18c7284e0,24,53),(0x1f1c0dc118e3524647b0,24,54),(0x1ac3b3aae0c0a50f9f50,25,29),(0x1780f964e45dd56a79e,25,43),(0x1009f5d931ce81355f38,25,46),(0x274c9498aacef041ef28,25,55),(0x37c4d6734e37b51f06b8,26,46),(0xac943311eea4dce0ec0,26,49),(0x6e175e4cb39b023abc0,27,46),(0x2cbda591301cfacca228,27,56),(0x2b3cbe30db00c3fe5ce,28,43),(0x6610f3a979a5144eb78,28,56),(0x4717bcc39e6107eccfd0,29,36),(0xbb4d8546e1a3f17ed0,29,43),(0x8f9f88b7777558032d48,29,50),(0x1c1ec848cf9c05d4db10,29,53),(0x497c3418e2e0ff2fe060,29,56),(0x7f7636ad43bea65488,30,43),(0x786c2b3f5a4953b6dc8,30,56),(0x41cfc126e30119c1a1a0,31,45),(0x17ee2849db59a1da1030,32,36),(0xcc6cffddbb4d49f8f70,33,34),(0x713fd9bc8b55926490,33,43),(0x546d5523f2119c982a8,33,45),(0x88907cd851ba26573f0,33,53),(0x1988fa3ed36fd001ac40,33,54),(0x170fa40eaf3ef885fe20,33,56),(0x450d369182cb4b9f7ca8,35,55),(0xca034528e7e8ba55d4,38,46),(0x8956a521dd5cf2bbc00,38,49),(0x4d5bd7c22a3615e7140,38,56),(0x156176402ad88bc69e48,39,55),(0xc68e6299eb52c4964c,40,46),(0x4da5c170fc028ba7e40,40,56),(0x32e90573790f62e859,41,43),(0x7517fa0ef3725641f8,41,56),(0x7759ef3589c13ae1d04,42,45),(0x7a19ddb78069885148,43,43),(0x1595db430ba469f74a44,43,45),(0x65ae4e61ce1a8171d99,43,49),(0xd29c2fc1074e4a7ced04,45,50),(0xaec4f3dfb0fdc9df178,46,47),(0x8487982af47ffc77bf60,46,48),(0x16648ae1badc420c5894,52,52),(0x58280bfd7c7fa12d315c,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3315 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3315

namespace W113Vega13.C08.N3317
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3317
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3317.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x286f1,0x110020001111,[.raw 2 0x35fff55 8 0x139020135020604]⟩,⟨2,92781,0x111021000011,[.raw 2 0x357dff5 23 0x12f0214351934192d012b3c240a2002191818020f5513]⟩,⟨2,22658,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,33729,0x110010001112,[.raw 2 0x35f7f57 27 0x139022d382d3719351431142e012b061802170a14081202114617]⟩,⟨2,0x2322d,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,47656,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012e02]⟩,⟨2,0x2724c,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12e020204013102]⟩,⟨2,25651,0x1000120111100,[.raw 2 0x1fdf55f 23 0x14351934192d012b3c240a2002191818020f5513012f02]⟩,⟨2,12909,0x110101001102,[.raw 2 0x35ddf5f 12 0x13702030401390138013506]⟩,⟨2,5322,0x10110201110,[.raw 2 0x3dd7f57 10 0x1270201380133013006]⟩,⟨2,85587,0x1001210111000,[.raw 2 0x1f7757f 8 0x135020304013202]⟩,⟨2,65088,0x121101010001,[.raw 2 0x375ddfd 21 0x19371930022b012801261e1d0a140a116411012d02]⟩,⟨2,0x1b1c1,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,4951,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12e020131020204]⟩,⟨2,22761,0x1001010111012,[.raw 2 0x1f77577 12 0x13901380135020308013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3317.length) := [(2080,0,0),(3792,0,1),(2735,0,2),(2667,0,3),(3929,0,4),(3175,0,5),(3540,0,6),(3452,0,7),(3535,0,8),(3298,0,9),(3689,0,10),(4040,0,11),(3323,0,12),(1765,1,1),(3737,1,2),(4121,1,3),(3563,1,4),(2797,1,5),(3088,1,6),(3246,1,7),(3133,1,8),(3064,1,9),(3525,1,10),(3996,1,11),(3035,1,12),(0x640ae,1,17),(0x6c91c,1,29),(0x2182f2,1,48),(0xb1a2b,1,51),(0xc774f,1,53),(0x1764e4,1,56),(2047,2,2),(4384,2,3),(2470,2,4),(3068,2,5),(3419,2,6),(3679,2,7),(3569,2,8),(3350,2,9),(3908,2,10),(4065,2,11),(2990,2,12),(1556,3,3),(2386,3,4),(3742,3,5),(3503,3,6),(3303,3,7),(4103,3,8),(2846,3,9),(3368,3,10),(3939,3,11),(3724,3,12),(0x88114,3,13),(0x20b847,3,45),(0x18c24b,3,53),(2014,4,4),(3632,4,5),(3647,4,6),(3445,4,7),(3470,4,8),(3709,4,9),(3444,4,10),(3509,4,11),(3850,4,12),(1870,5,5),(3481,5,6),(3505,5,7),(3051,5,8),(4116,5,9),(3218,5,10),(2589,5,11),(3736,5,12),(1689,6,6),(3400,6,7),(3291,6,8),(3492,6,9),(3261,6,10),(2928,6,11),(3311,6,12),(1742,7,7),(3558,7,8),(3217,7,9),(3339,7,10),(2944,7,11),(3089,7,12),(1615,8,8),(3467,8,9),(3608,8,10),(3231,8,11),(2779,8,12),(1763,9,9),(2833,9,10),(2562,9,11),(4086,9,12),(1691,10,10),(3415,10,11),(2902,10,12),(0xd8f54,10,49),(2367,11,11),(3187,11,12),(2312,12,12),(0x2685f,12,43),(0x5a71df,12,45),(16538,13,43),(8177,13,46),(0x2b194,14,20),(0x9d39e,14,46),(0x1bb03,14,49),(0xa848c,14,54),(910,19,43),(0x1be9a,20,24),(21016,20,43),(0xd3d95,20,53),(13693,22,45),(0x23fc6,22,49),(0x19a50,23,49),(0xd07e0,24,46),(70535,24,49),(0x42962,25,46),(10383,25,54),(0xa1258,28,49),(0x392eb,29,36),(0x8afc1,29,39),(16213,29,43),(0x8ad38,29,46),(0x6ac75,29,49),(0x92251,29,50),(0x20b2a,29,52),(24689,33,49),(52565,34,43),(69197,34,52),(47084,35,43),(0x19495,35,46),(0x48710,36,45),(0x1ad9b,36,48),(0x8582c,36,55),(0x2651fa,39,45),(0x29e30,39,53),(1563,40,43),(3190,40,49),(975,41,43),(17072,43,46),(16343,43,48),(46670,43,53),(29376,43,54),(0x5eac7,44,46),(15340,45,45),(22021,45,46),(0x172104,45,50),(0x64b04,45,54),(99944,45,55),(0x2c9ad,46,47),(0x141dc8,46,48),(0x8f282,46,49),(0xafa5a,48,57),(0x157e7b,49,54),(0x1bff7,49,55),(0x518c6,50,53),(0x28c4c,52,53),(38869,52,56),(0x6f4a6,53,56),(16878,55,57),(84116,56,56),(0x2b351,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(968,![2,10,-5,7,7,-1,-7,-19,-15,3,-11,30,40]),(413,![1,14,15,-40,-4,16,2,-9,21,-24,-13,-2,10]),(1312,![14,22,23,13,-9,-29,-10,-3,6,-30,13,40,-29])]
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
theorem conclusion : AffineWireTree.Solves t3317 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3317

namespace W113Vega13.C08.N3319
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3319.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x24efd5feec6ea2482a385ac8,0x121001010011,[.raw 2 0x377ddf5 14 0x13a02090401370135012d020308]⟩,⟨2,0x37fc9ab36931c44f3c4e98ec,0x120101010001,[.raw 2 0x37dddfd 14 0x13a01370135020308012d020904]⟩,⟨2,0x72eff241d698158a30a0e800,0x120001010011,[.raw 2 0x37fddf5 30 0x13a021939643719333230192d012b0328032628181e165a14320302ac19]⟩,⟨2,0xbad178dbd65417f5f1174fc,0x110001020011,[.raw 2 0x35fdff5 24 0x13a02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x61b01b8149ccc5c68fb3ae8,0x111001020011,[.raw 2 0x357dff5 27 0x13a02090405390f351434142d012b28240620021e1218020f4115]⟩,⟨2,0x7b23929706cfd961d712780,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x137bd5707a165b7624b2496c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3110968d406086b619ea9f78,0x1000120111100,[.raw 2 0x1fdf55f 25 0x5390f351434142d012b28240620021e1218020f4115012f02]⟩,⟨2,0x23df35338aadacaeee642e48,0x110012001111,[.raw 2 0x35f7f55 17 0x13a01340130012702030202020d013902]⟩,⟨2,0x423be8d879015e0416fb1f8,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012e02]⟩,⟨2,0x4ebad2022822e2b4a8603c0,0x121001011011,[.raw 2 0x377dd75 14 0x13a020902030601370135012d06]⟩,⟨2,0x1fb4f1c431d116d49342807c,0x110201000101,[.raw 2 0x35fdfdd 10 0x1370201350203020106]⟩,⟨2,0xb00897b4bdd99f8391bd2d0,0x1101001210001,[.raw 2 0x177ddfd 10 0x1380133013006012702]⟩,⟨2,0x1890272ed03d8a65deccba84,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017013102]⟩,⟨2,0x7586b5419a4f2e35bdd2a48,0x10110201110,[.raw 2 0x3dd7f57 10 0x1270201380133013006]⟩,⟨2,0x8902d2b54868f69811fbda0,0x1001101210000,[.raw 2 0x1f5ddff 19 0x13902013a013401300127042202030202020f]⟩,⟨2,0x81883eec464126c25644880,0x1011010020111,[.raw 2 0x1d77fd5 27 0x5f2d042b0221281d021a281802150214020f280e020d6917013102]⟩,⟨2,0xf40d920245ebaf4669756f8,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12e020131020204]⟩,⟨2,0xc1e69c06037ee4de232d77c,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1380201330130012706]⟩,⟨2,0x2d70e9644c836bfeb2fb198,0x1021010101110,[.raw 2 0x1f77757 14 0x12d020904013a01370135020308]⟩,⟨2,0x16a7dd8fd8ee167d62373d20,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xb82e0464cb658b5d9235b3c,0x1001210111010,[.raw 2 0x1f77577 10 0x1350203020106013702]⟩,⟨2,0xdb81c3044f3194585727d78,0x100101121000,[.raw 2 0x37dd77f 27 0x131025f2d042b0221281d021a281802150214020f280e020d6917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3319.length) := [(0x848e4f03ebcf6ddf07458ec,3,42),(0x6ce8d32205ac9232d574580,13,14),(0x5172dc11e293913b817e8b2,13,43),(0x25b3a523c6282ab397dd41a8,13,48),(0x9c1ba63097a84744bf178ae4,13,52),(0x8425534d182bb5dbe2278d8,13,58),(0x1bcd6df3ff9105c34e9d2428,14,14),(0x232b3672ee5ba19bd0e932a8,14,29),(0x5c2c88d7d03af2d34d6cc354,15,52),(0xa5132d9585624b60f66af08,16,16),(0x9825836cf62ad074461c908,16,22),(0xc00d6d0007a87218bcf11a8,16,31),(0x85eee3c389c7acc74554b394,16,45),(0x45729ae84edaeea9f55e4de8,16,55),(0x1c787026b144854ee5223af0,17,19),(0xfc48d113c47847a1d6a2b58,17,29),(0x248d54a441dfb0b23dba5984,17,49),(0x2cf441a258603ce47674714c,17,51),(0x2bca6e57ec903952522a2260,17,52),(0xfbf81225bbe12f26e50ed58,18,26),(0x28a413e7f8966e6c91f877d0,19,19),(0x243a41764bbd7b4a66c7704,19,43),(0x30f4d48befd0406423499e8c,20,45),(0x5d98c4c9b4c27ad45ee73ca0,21,48),(0x273f6899fdf4d4c0d9d4f3a8,22,22),(0x1493f5d267a32da1ac67f588,22,46),(0x839a14ab61fc36e49d8a328,23,34),(0x4b26b1a7f3bf9ed54dbf8c0,24,24),(0x31bee24eec51cbec57d6efb0,25,29),(0x2160d5b09fb8c3bd3303068c,25,56),(0x3059ee6fe63836c7bc057f00,25,57),(0xa66e20fdf1f4c350b85827bc,26,48),(0xaf6d410faa7274955c57bf70,26,52),(0x1ae1b2ba477354a50d46703c,26,55),(0x39a5055737368eab84dc0fd4,28,48),(0xc65797910baa00a28b24cb8,28,49),(0x3dc6c3a7713b83dd63309e28,28,52),(0x2d91b57343701c4dfc301e0,29,32),(0x152c06d4b0f373f2899d09f8,29,58),(0x6dddc8b29be9b5bc65fc480,30,31),(0x1ad0294385ff6b6008cd7c3c,30,54),(0x39a869e2e1f2062914cba8a4,30,55),(0x3e6d8c701a83e7114ba38b0,31,31),(0xf4f1f21894a945352badb58,31,32),(0x9ad7ceb1fc2f9ca308eea68,31,33),(0x60da3051f0f9333d473328e,32,43),(0x45793039a54b692a698b98ac,32,54),(0x8241de8d0cb24911680be7ec,33,48),(0x26e46d5966d5cc319d245d20,33,49),(0x4a8d43a95fc490399ef2c898,33,58),(0x2bde2fe9b865b88e492a34c,35,40),(0x2005673b7bdc5c29e778478,35,43),(0xef4f8419af5158ff4c629f,38,43),(0xb662d3dd8d0350ef426f3a,38,48),(0x2f3089c2a53127e90bd83710,38,49),(0x2a044560e064613b885dd20,38,52),(0x54b0105048943dc668918d0,38,54),(0x456f5b7e5f94babd9ee692,40,43),(0x3cb36665ab65bb607b5b630,40,45),(0xba64ec1ee8a783a590a8678,40,48),(0x5804c76e21d2bc11b8605c,41,43),(0x19d812c95118ef932c2880c,41,48),(0x59abdb50d0024261b49c52,41,57),(0xd193f58da0a37ac21f0a1e8,42,45),(0xee872121d1b940f1f0bfee,43,43),(0xdf65bd0c0ed8b3178ab5de2,43,49),(0x173ca3a6953af29daff99f36,43,51),(0x1d96fe8ea22a3898a009bb2,43,52),(0x103caa7939b37acdc6d8c6fd,43,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3319 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3319

namespace W113Vega13.C08.N3320
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3320.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x328a6fdd5aad46e66060,0x110201010011,[.raw 2 0x35fddf5 28 0x1963201963101962d062b012902ac240a21781d3c0d03db13013a02]⟩,⟨2,0x1cf3b925e0745eefacc0,0x1000120111100,[.raw 2 0x1fdf55f 25 0x5390f351434142d012b28240620021e1218020f4115012f02]⟩,⟨2,0xe60e22baffdece3c440,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x15ebb034fe58b4589520,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x6d33c40cae026ca8c80,0x111021000011,[.raw 2 0x357dff5 25 0x12f0205390f351434142d012b28240620021e1218020f4115]⟩,⟨2,0x1bef4e8951e699549660,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017013102]⟩,⟨2,0x900d6d02d3aa691eec0,0x1001210101100,[.raw 2 0x1f7775f 28 0x13a0201963201963101962d062b012902ac240a21781d3c0d03db13]⟩,⟨2,0x1c00c45efff4b5a2b2c0,0x100102111000,[.raw 2 0x37df57f 8 0x13102012e020204]⟩,⟨2,0x140de434a71cc4bc800,0x1001210111000,[.raw 2 0x1f7757f 8 0x135020304013202]⟩,⟨2,0x4fd35c7234cf56951e0,0x100101211000,[.raw 2 0x37ddd7f 29 0x13102192d082b022a012602de220a1d0a1a0a1646154614460e039017]⟩,⟨2,0x48fa376fb9697e086c0,0x1001210111010,[.raw 2 0x1f77577 10 0x1350203020106013702]⟩,⟨2,0x2d46e0243a51a49abc0,0x1020010101110,[.raw 2 0x1ff7757 19 0x12d0219371930022b02261e1d0a140a12640f]⟩,⟨2,0x123057cda082fd84f20,0x100101121000,[.raw 2 0x37dd77f 27 0x131025f2d042b0221281d021a281802150214020f280e020d6917]⟩,⟨2,0x3979d0ff0d2c190c1e0,0x110201000101,[.raw 2 0x35fdfdd 10 0x1370201350203020106]⟩,⟨2,0x21547230ff909720dec0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xdfeef8c1c6289d23c60,0x10110201110,[.raw 2 0x3dd7f57 10 0x1270201380133013006]⟩,⟨2,0x7bbfc9509b8a384dfe0,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3320.length) := [(0x2d3bdc5636df3713040,1,29),(0x580093cb1e60ecdc00,1,40),(0x17848e00f733c097520,1,41),(0x8b564dd6adfa08480100,1,46),(0x1923e8479c1d63d2a300,2,46),(0x184c753f51cbbae2d9520,3,47),(0x8d3180db48968014f08,3,52),(0x14ffe52519e66a842c656,11,52),(0x5e4ea9d21e2aac8fde0,13,43),(0x9fb77fc4ea512ba695c,13,52),(0x49ec1347b7944fe2f00,13,54),(0x695a383a6fd90e2d2520,13,58),(0x7e724466fa0a0c4a0900,14,46),(0x3ec412010b0098ca1368,14,52),(0x216ed4a5a4d915770ae0,14,56),(0x24109d7fda6d0ee3740,14,58),(0x6aafdc19efcb1b9f060,16,43),(0x74fc4b6583c59e1500e0,16,45),(0xf352506726f528dce0,17,46),(0x85f833eca0408fa8c780,17,49),(0x1f92ca31ec19fec1cebc,17,52),(0x179d9b1dde4e42172be0,17,57),(0x3e9abf95161b7c644c0,18,43),(0xc25899bcdb7def9be0,19,43),(0x525a48eff5c7e3cbcce0,20,45),(0x1c134ab91187379eea0,21,43),(0x43e0716e93cd42e25c0,22,43),(0x146f63e92dadaad2d600,22,45),(0x4408c107f902151e1ba,22,52),(0x3ce389498b4a81fd17a0,24,58),(0x1bedb29249546f1eb80,26,43),(0x6b8138220cc766fc8100,26,46),(0x9c922647c6bed51dea0,26,48),(0x68ead196e08902213680,26,49),(0x758396e790b7aec808c0,29,34),(0x459d420d019662aa2900,29,36),(0x2d74b8ac1f0c3e7f100,29,39),(0x2b3b6deb159c60fe4ee0,29,46),(0x63f8ff8ced2277da14a0,29,47),(0x54b52308aa9dea5bfb40,29,50),(0x8e17bdf4d0775de21d02,29,52),(0x66d6d9037adeebda8540,31,45),(0x13830a3a5a59cf3789e0,31,47),(0x38e23ecf07d1f4dccb60,31,48),(0xb33395740fda6fa98b80,32,36),(0x1edd7e3bdb69aad3860,32,43),(0x6148bd8cabae57d3860,32,46),(0x2de9c837555a7f10a900,32,54),(0x1199706cb2207b1950c0,32,55),(0xed5d42d8532aa8c6ac0,32,58),(0x5dbbf80f7389f713d600,33,36),(0x2b32ed8379cd379dba0,33,43),(0x1ba0a7108f5d915b7240,33,49),(0x251c279a763bc1893fc,33,52),(0xf3b518084bc6f1320,33,54),(0x26508b8d4446b1292ae0,35,46),(0x1c5a730388d108df468a,35,52),(0x32de97f91bda076df20,38,49),(0x9f1e860a0787ed71c30,38,58),(0x31e28da83f5cd4efb0,40,43),(0xbbfcff12f5a7aa12da0,40,49),(0x3e1f9bfe76e90960,42,43),(0x40da67c34af3dd0240,43,43),(0x2af983a69cf0c6cd5fd,43,52),(0x1a6461a1a6af10ae2940,44,48),(0x5448024ff1c82b8febb0,45,54),(0x32c7f4d32b1fd1922e60,47,47),(0x5b83a4ef8944f4535620,48,48),(0x35b42cc8235caaf02adb,48,52),(0x25c634975cbb58a730,49,54),(0x38740e4a76f9a00cecf0,50,50),(0x10e042104024b316a7965,51,52),(0x1eb528c9d6d285100af0,51,54),(0x1eb528c9d6d285100af0,51,57),(0x3f7474ac7aa7a3189cb,52,52)]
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
theorem conclusion : AffineWireTree.Solves t3320 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3320

namespace W113Vega13.C08.N3321
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3321
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3321.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xbc68dbcd719989e994,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x3c85918b22752ada0c,0x111021000011,[.raw 2 0x357dff5 23 0x12f0214351934192d012b3c240a2002191818020f5513]⟩,⟨2,0x53ccd478670dfe5d58,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012e02]⟩,⟨2,0x100eecead639fad9fe8,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12e020204013102]⟩,⟨2,0x9e2435fd79a7a29de4,0x110201000111,[.raw 2 0x35fdfd5 8 0x132020135020304]⟩,⟨2,0x7575d1238273642870,0x100102111000,[.raw 2 0x37df57f 8 0x13102012e020204]⟩,⟨2,0xcd1550a0544343b2bc,0x1001210111000,[.raw 2 0x1f7757f 8 0x135020304013202]⟩,⟨2,0x110bd7e7deaa30f7180,0x121101010001,[.raw 2 0x375ddfd 29 0x7d364b3101af307d2e062b0126322446205a1d3c18141202f717012d02]⟩,⟨2,0x1062a18c24c61f087a0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x12ff8c61edda7b903a0,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017013102]⟩,⟨2,0x90fa0911151c02c0c,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x13f45ddd3cebc0078c4,0x1000120111100,[.raw 2 0x1fdf55f 23 0x14351934192d012b3c240a2002191818020f5513012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3321.length) := [(0x163996dcae41b13110,3,14),(0x2bcbee1c2dac6e33a0,3,25),(0xb741afad3aaa60d663c,3,47),(0xb43f7f9e402f567b34,3,53),(0x816c0205d6bf7eac580,12,24),(0x2e688f01fa3a9bc0a8,13,43),(0xb7196e3ee7fb225af4,13,52),(0x9126c9bc3687e800c,14,43),(0x6b3406274cb82aee5c4,14,46),(0x3b889b5e71b27fb9468,14,49),(0x66ba24034758c21cfc,14,52),(0x6f8c25355011ea4c278,14,54),(0x1ba7f4cfaca0c6fefec,14,55),(0xfbad82109bd60437e8,15,36),(0x60bd0bedc796972f78,16,24),(0x2d885010761878ca90,16,36),(0x2225c281f23f758cca,16,43),(0x5f1d0468a5888ab4f40,16,45),(0x125bb4fb4e3eab9e344,16,52),(0x2f8b7991921903bb660,17,49),(0x111be594bc1b73cd6d0,17,55),(0x378caa5c29edd3713e,18,43),(0x396526bfaac3f63bc38,18,49),(0x330fbea22bd1234bac8,18,55),(0x751dfecc93581bb0,19,43),(0x4b0573eb7dc3a0daa98,20,45),(0x6e70b35ad88c0a59e0,20,50),(0x1b230e7e77e24300b2,22,43),(0x2a1e7183757b8a26a8,22,45),(0x2ddfb0f4ae29e371110,22,49),(0x1450d99311595a511f8,23,55),(0x10505abf9c0b8ff27cc,24,45),(0x70b83af1357139fade,24,46),(0x3ba668a31255252bb7c,24,53),(0x6e42465cb465acf52c,24,54),(0x97d6c780b59bf8809c,24,55),(0x19246fad657c372e16c,25,46),(0x19246fad657c372e16c,25,54),(0x28ea391d447b1608acc,26,46),(0x240c80500ff1cce51e,27,46),(0xc864c275c3f8b2b22,28,43),(0x442ec2c29a1f1f3518,29,29),(0x52b43455e319b6746c8,29,36),(0x22278eff58937a33e44,29,39),(0x241485244d5d6f83cc,29,43),(0x3f9fa99502f6f4fea90,29,49),(0x1f93df2b8531ee0d788,29,55),(0x20ef256fd9c0ddbec90,31,36),(0xea2b7bf489346b6680,31,48),(0x11931d32a704fb6c9d0,31,55),(0x841d64acecac3c1c628,32,36),(0x1d66eaa60d77abba78,32,46),(0x3b7974c652e026c17c,32,54),(0x1bbb6fd1e00c5a8c938,33,36),(0x11a36e520abbefb2f4,33,55),(0x1df32e1895001dc210,35,43),(0x35ab8b9dcbf28345c44,35,46),(0x44e2a01cb04889051c,38,49),(0x1e6b4876515ac52f80,38,55),(0x3073deb568e8d4c7e8,39,39),(0xf0fd2755140d2143f0,39,45),(0x1e63abb6292d7645f28,39,48),(0x138622f47dda231d1,40,43),(0x1b2e922eafeec71a48,42,45),(0x3858ae51ec50c36ffe,42,49),(0xb34029d9e7522899d0,43,45),(0x31a35fa0b6c5413fb5,43,54),(0x77f371010ef9f07838,44,46),(0x47fc36399c3593915aa,45,50),(0x39392324fb38c1ef6c3,46,48),(0x2144c90435d2a1c77f9,46,55),(0x4d3036b8cb93bf6406a,48,48),(0x17e8bfb2b9a7d2cd18a,48,49),(0x2c0c270b08aca77e34e,48,52),(0x309a70b7150923e7020,49,54),(0x5036d471727d569c8c,50,50),(0x2b095e7e304acd0973c,50,54),(0x57ecf5b8d8689ee6280,51,52),(0x90dea972592f34fe22,52,52),(0x555a6f3f6a3c8e4842,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3321 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3321

namespace W113Vega13.C08.N3322
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3322
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3322.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,43386,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x1916d,0x111021000011,[.raw 2 0x357dff5 33 0x12f0264367d346433643201e12d092b042605bc240a203219029818320f079d19]⟩,⟨2,0x1cafe,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x3281c,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12e020204013102]⟩,⟨2,0x53380,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,1699,0x1011010200111,[.raw 2 0x1d77fd5 29 0x192d082b022a012602de220a1d0a1a0a1646154614460e039017013102]⟩,⟨2,24704,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,42532,0x110201000111,[.raw 2 0x35fdfd5 8 0x132020135020304]⟩,⟨2,91721,0x1000120111100,[.raw 2 0x1fdf55f 33 0x64367d346433643201e12d092b042605bc240a203219029818320f079d19012f02]⟩,⟨2,27953,0x1001210111000,[.raw 2 0x1f7757f 8 0x135020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3322.length) := [(9254,0,0),(19438,0,1),(19343,0,2),(18236,0,3),(18149,0,4),(18216,0,5),(18271,0,6),(18540,0,7),(18482,0,8),(18203,0,9),(18610,0,10),(18352,0,11),(18375,0,12),(9616,1,1),(18446,1,2),(19085,1,3),(20020,1,4),(18371,1,5),(17825,1,6),(18515,1,7),(18257,1,8),(19684,1,9),(18400,1,10),(17824,1,11),(0x858868,1,12),(0xd2ed9,1,24),(0xa4b75,1,29),(0x276f02,1,36),(0x180eb6,1,45),(0x9a7dc,1,51),(9143,2,2),(18650,2,3),(19556,2,4),(18499,2,5),(18361,2,6),(18482,2,7),(18409,2,8),(18735,2,9),(18441,2,10),(18363,2,11),(18468,2,12),(9597,3,3),(18783,3,4),(18695,3,5),(18250,3,6),(18868,3,7),(18745,3,8),(19387,3,9),(18816,3,10),(18354,3,11),(18624,3,12),(26906,3,53),(0xee750,3,54),(9083,4,4),(18370,4,5),(18120,4,6),(18529,4,7),(18372,4,8),(19229,4,9),(18382,4,10),(18079,4,11),(18469,4,12),(9362,5,5),(18664,5,6),(18895,5,7),(18954,5,8),(18404,5,9),(19000,5,10),(18834,5,11),(18681,5,12),(9445,6,6),(18930,6,7),(19201,6,8),(17446,6,9),(19273,6,10),(19207,6,11),(18653,6,12),(9315,7,7),(18520,7,8),(19158,7,9),(18474,7,10),(18732,7,11),(18884,7,12),(9297,8,8),(18932,8,9),(18411,8,10),(18962,8,11),(18910,8,12),(9783,9,9),(19170,9,10),(17873,9,11),(18308,9,12),(0xf480e,9,46),(0x2b19e7,9,52),(0x1e8440,9,53),(9150,10,10),(18900,10,11),(18967,10,12),(9628,11,11),(18825,11,12),(43385,11,43),(0x9c483,11,46),(9347,12,12),(0x186a55,12,51),(25180,13,43),(0xd07e9,14,36),(0x5659c,14,46),(159,15,43),(0x207de,16,50),(8674,17,18),(0x4ee70,17,36),(1747,17,43),(29099,17,52),(0x202e4,17,53),(24232,18,43),(0x501a6,18,49),(93499,18,54),(35441,19,24),(91470,19,29),(0x2178c,19,48),(25558,19,51),(45319,19,52),(0x582ea,20,45),(0x1b608,20,51),(0xe377f,20,54),(0x4ccab,22,29),(21217,23,29),(0xb8c00,24,46),(6282,25,43),(98599,25,48),(53053,25,52),(4352,28,29),(0x61718,29,44),(0x61795,29,46),(0x69637,29,47),(0xc41ca,29,49),(0x11fa6e,29,50),(0x6bf88,29,52),(0xa71e0,29,54),(9037,30,43),(766,32,43),(0xc1c24,34,54),(17782,35,43),(0xcf97e,35,52),(0x94708,36,45),(0x74a6f,36,50),(0x27462a,36,51),(0xdab20,36,54),(1821,40,43),(8124,43,49),(7610,43,52),(15887,43,54),(43533,44,52),(0x73cbf,46,48),(38954,46,52),(0x4a8ff,46,54),(0x7f463,48,48),(0x16d38e,48,49),(0x6a8ee,48,50),(0x14702d,48,52),(0x155b2a,49,49),(0x5c40d,49,50),(38345,50,50),(0x43863,50,51),(0x3ed45,50,52),(0x2e4fc,50,53),(0x2b655,50,54),(0x8f000,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(24040,![1,-1,2,-2,-2,-1,-1,3,2,-2,0,0,-4]),(1928,![13,-7,-5,6,-5,18,38,-23,-26,40,-40,9,19]),(138,![4,-35,-8,-22,-17,4,25,-4,4,-40,1,23,6])]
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
theorem conclusion : AffineWireTree.Solves t3322 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3322

namespace W113Vega13.C08.N3328
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3328.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x36f7fd694c7525363a86,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0xfa99744f95df342c1102,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x1288d059452589ea900a8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0xdafc314c5fa6f4d736c4,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021934012b012a0a1a0a160a150a100a0e4b11]⟩,⟨2,0x73bcc3441e70c717e6c8,0x120100111100,[.raw 2 0x37df55f 35 0x1e3932370196367d3401af33032b192702de2230216e20081c0a16301004ec1b012e02]⟩,⟨2,0x11df3ef60c7b9fa481a5a,0x111021000011,[.raw 2 0x357dff5 28 0x12f0219337d3101962d062b012602ac240a1f0a197818320e02c515]⟩,⟨2,0x157ca758e5049b1e3c11a,0x110101001012,[.raw 2 0x35ddf77 21 0x139020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x2272c2d5a91dd88dab5f4,0x1000120111100,[.raw 2 0x1fdf55f 28 0x19337d3101962d062b012602ac240a1f0a197818320e02c515012f02]⟩,⟨2,0x1e9208aa3666224aab2e,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135022304]⟩,⟨2,0x1c5e72fee5fee74e008a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2007f58956fcca7cecea,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0xa73d4a23b34b26aa88aa,0x121101010001,[.raw 2 0x375ddfd 26 0x4b384b373234042b012a03280526501d0a16140e02c515012d02]⟩,⟨2,0x2d693b9102012813955a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12e020131020204]⟩,⟨2,0xf8dd68567d110576c46e,0x120101001011,[.raw 2 0x37ddf75 25 0x139021937193632341933322d012b012614190a18140e4b15]⟩,⟨2,0x2f3cbe576160ee37e38,0x1011010020111,[.raw 2 0x1d77fd5 29 0xa34552d042b0621201d021a02192618041402102a0e040d6919013102]⟩,⟨2,0xa5f3871369d86849952e,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1934012b012a0a1a0a160a150a100a0e4b11013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3328.length) := [(0x6c7cfb782291183d9a54,1,41),(0x42e4f55e3b86a4141a86,1,42),(0x151355b79f961f10de798,2,25),(0x2fdfff92ed1b5348882c,13,43),(0x2471e8e8ff56129ba5c6,13,45),(0x12cbcc1da0821bc200bb8,13,46),(0x1028d4b90fc9a33369de0,14,14),(0x28b7f852cc4155d3d59f0,14,25),(0x1a55e473a61ebe36db34,14,26),(0x1131963e9fddddbe5aa7e,15,49),(0x1d57e26fa190f5fefafe4,16,24),(0x173dc1a210b0ec17fdd4,16,33),(0x5c963c8ef643694f5e50,16,43),(0x30414029bbfbae52f8460,16,45),(0xf4395875860efe59fde6,16,49),(0x20fb6aa2f0b3b55da1c12,16,54),(0x23103b229d206e4e80038,17,25),(0x1d8299611184cd6579ffa,17,51),(0x192d004bcf78257f462c,18,43),(0x3d45a72671104fd846934,20,45),(0x6d7acbe6d12ab51bad7c,20,46),(0x207366b913372249193c,21,25),(0xfd0eade474e4b22c2040,21,45),(0x3596a1d622b969077066c,21,55),(0x7a152d2feadc1e3260,22,43),(0xd144119aa4c9871f182,22,45),(0x193a8861bcda977b2e724,24,24),(0x16cd02d9893dbf479e6a,24,43),(0x3abe184da93f083cfe82c,24,49),(0x7a5070eb42728f2b344cc,24,52),(0x471946e8556d4d01f474,24,53),(0x62550070daa67db1efc8,25,25),(0x2f93d9c6a1ad1dd85714,25,43),(0x8827e1ed9218d612b58c,25,50),(0x696564332cf54e2317616,25,52),(0xc8cf4b4179726cc89dbc,26,26),(0x445872e4d6b196567bfc,26,48),(0x14d8e9536d8c2ac51a90,27,48),(0xc2dae872b1629b807084,29,36),(0x4b6a5fe8fc546bd6b2f84,29,49),(0x8593a442a7dc904ecedc,30,52),(0x2951a8a6c33d729695050,31,34),(0x178f3cb8de42825df36,31,49),(0x25e0aab41be995919a42,31,52),(0x5c81b11fc6105f04e838,32,36),(0x4454362527d75ca34824,32,49),(0x4785f040d99f8ccb5ce2,32,52),(0x586961a20c538c084d2c4,33,36),(0x3aaaf4038836be0f2503a,33,52),(0x1b2675a702840bdde79fa,33,57),(0x2a593c9a7c9fa94a4492,34,43),(0x5a3a038459576debbc54,36,38),(0xf030c702a4655cfbfaf8,36,52),(0x7b86e54182caed4eb538,38,57),(0x1835d1e5e5ebd34389a38,39,52),(0x4bdf5be96e2d355233f89,39,55),(0x1c72ea28f49c46f24bf,40,43),(0xd1732a84201fa2725cd3,41,45),(0x7b1529b71a42be7fa738,41,49),(0x1d8d885e383accba605a,42,49),(0x33468d5c94099c2b2eae,42,50),(0x485ccb35c23d07a83ff,43,43),(0x8bd524e60d505a03e56b,43,45),(0x5119f50d08a9fe2b5bba,43,46),(0x3692fe492192c7d31544,43,51),(0x52a978050ca745a76ee5,43,52),(0x6cc597f45994a8d3e9dee,45,45),(0x3fffc2752703dea3e92db,46,52),(0x39d39e20bdce8b988e8c4,48,54),(0xb9d5d960e0366b17f1,48,56),(0x1fbc5390a0be7e778687,50,55),(0x8d1517726964e91e42539,51,51),(0xdd28cd0f54192878f9a1,51,57),(0x585093372947cda5097bb,52,55),(0x3722fec963117def47a50,53,54),(0x5a5ed26ec411c93a38bde,54,57)]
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
theorem conclusion : AffineWireTree.Solves t3328 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3328

namespace W113Vega13.C08.N3329
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3329.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x23a7250751671d195d30,0x110101020011,[.raw 2 0x35ddff5 32 0x1963201963101962d062b012902ac240a21781d3c0d03db1301390138012d06]⟩,⟨2,0x22298f77f9f4f1ad2450,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x2750333d18d2bec9360,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0xc665d49e623d98b8920,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x109d3fdcc5668f736790,0x101101012001,[.raw 2 0x375ddfd 6 0x13802012d02]⟩,⟨2,0x6488f6cbc1c3fc1ed70,0x121101010001,[.raw 2 0x375ddfd 26 0x4b384b373234042b012a03280526501d0a16140e02c515012d02]⟩,⟨2,0x2283601333eb15849430,0x2101101010001,[.raw 2 0x375ddfd 6 0x13502012d02]⟩,⟨2,0x81401c447d74f213ae0,0x110101021001,[.raw 2 0x35ddf7d 31 0x1e3814370a3605340a3319311e2e1e2d012b0a24041d041023190139020104]⟩,⟨2,0x4343f2ed6a1349589570,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021934012b012a0a1a0a160a150a100a0e4b11]⟩,⟨2,0x1e973084f39dc2a50460,0x110101000211,[.raw 2 0x35ddff5 10 0x1320201390138012d06]⟩,⟨2,0x1bf6d2ff6e80883b86f0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12e020131020204]⟩,⟨2,0x2344461922d010812fd0,0x1001010121100,[.raw 2 0x1f7775f 32 0x1390138012d0601963201963101962d062b012902ac240a21781d3c0d03db13]⟩,⟨2,0xe063528bbe0eb4c7a26,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12e020204013102]⟩,⟨2,0x793a95149cb40f0ca9a,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1934012b012a0a1a0a160a150a100a0e4b11013102]⟩,⟨2,0xe049b8ed6551a35e7b0,0x10210101110,[.raw 2 0x3df7757 6 0x12702013502]⟩,⟨2,0x1028bc4accab832a3ec0,0x1000120111100,[.raw 2 0x1fdf55f 28 0x19337d3101962d062b012602ac240a1f0a197818320e02c515012f02]⟩,⟨2,0x158332ff4fe406519370,0x1001010111200,[.raw 2 0x1f7757f 10 0x1390138012d06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3329.length) := [(0x8158a3ce68eb66c7ae0,1,13),(0x6ebaaa04af0e6b9da20,1,40),(0x1db6a7f5a366997011a0,3,43),(0x3434c6b9cd1662d10a90,13,46),(0xd00611de84b30f8780d0,13,56),(0xf315bcc6c3e70651744c,14,46),(0x1e65658e49169a937a80,16,33),(0x124e275943d9a8ba6ea80,16,45),(0x81398ea64b7b2975d2a0,16,46),(0x4100d75ec65783d87584,16,49),(0x7700b8f7c90e3a3de980,16,54),(0xe0ddc3bc78d1e7db760,17,19),(0x63b5710946002eb063c0,17,49),(0x2fbcb8199c3ee896070,18,43),(0x1f2b43946f9bcf86a8b0,18,45),(0x1fc398bbbae89fed7b26,18,49),(0x8f8101bbffcfb4bc4b0,18,51),(0x213c0a7277b5f5c06960,18,56),(0x6f34300c4cb2b1772730,19,45),(0x60656c25f40dd7a0d170,20,45),(0x1995a039a9f17ecc0e8c,20,46),(0xe8b96d352ad8b7b1e90,20,57),(0x58efd13288c5639a4d0,22,43),(0x19d1049619940fb7f60,22,46),(0xcfb4cbd00f1ce4387d0,23,53),(0x1bbc0d2dbbda07c4d100,24,24),(0x598ec876a4a443692ef0,24,48),(0x1f04ad82c5f0ffa92e0,24,49),(0x465856650ba1371a54d0,24,52),(0x5c98e80023f181e7760,24,53),(0x396616dce53525448c70,24,57),(0x48ce74e3e8d4148acb40,25,53),(0x35401ae0dcce52baeeb0,25,57),(0x13e3e7cfb227482e4c0,26,48),(0x1b84d400302a047d9740,29,29),(0x3640b5634303a6b62de0,29,36),(0xcad98e317e7285223f0,29,43),(0x19c13dfc0d20fee6d2f0,29,45),(0x89d97e676ee8397d4ea0,29,46),(0x1811476aa51b76baa1802,29,49),(0x681c5a7d63e4de5243a0,29,50),(0x4566e239771d87b9ebd0,31,48),(0x805c2723b763cf7f4286,31,49),(0x10a0cdeeea0c4265e590,31,53),(0x3e13ee47305c3202e900,32,36),(0x5155df0283b6d579a782,32,49),(0xe8a2dfe0af5f74ef1a8,33,49),(0x2f33075e45bd2bfee70,33,52),(0x6e94c0d47d9ed304190,34,43),(0x4cbbd6357dca12c832a0,34,54),(0x31f8cdc1166fd68746d0,34,57),(0x1442f7b9f0bb8d81e600,35,43),(0xf759da6b981727dd400,36,38),(0x191eec9434292738378,39,52),(0x7fc43eb628328c6a5e3,40,49),(0x1055ade325cb3bf1b1c,41,49),(0x17869691ea2f227e390,42,46),(0x7f3326837b5abc67847,42,49),(0x15ad6c7693c2c07fb40,42,57),(0x141e3f899630c65888,43,43),(0x2e34ca57f6a4d4535288,43,45),(0x185e9e6177d108111756,43,46),(0x4ab77451234f0e69620,43,47),(0xaf24944e22aad08b0e8,43,48),(0x1a0a7be0555e80f08e08,43,51),(0x14fdfb98635889afee110,46,52),(0x284c524d68c93da56a8,47,54),(0x8d7e085ae9be413c4058,48,56),(0x53224aec9067a9281790,50,55),(0x11e6d321428ff1b4dfb0,51,51),(0x1eea314356f6b8e35dc48,51,53),(0x489748870d05af793d50,52,52),(0x440b0745baa1ad78d48,54,56),(0x76003e9a919715008510,55,55),(0xdf15b845e90138eb5e90,56,57)]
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
theorem conclusion : AffineWireTree.Solves t3329 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3329

namespace W113Vega13.C08.N3330
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3330
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3330.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x61c6b,0x120101010001,[.raw 2 0x37dddfd 31 0x53814370a360a3505341931142e052d012b0a24041d04102319012d020904]⟩,⟨2,0x1a645,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,63826,0x120101011001,[.raw 2 0x37ddd7d 31 0x14370a360a3505341931142e0a2d012b0a24041d04103c0323190138020904]⟩,⟨2,59777,0x100101211000,[.raw 2 0x37ddd7f 26 0x1310202933832340b2b162a09265a1d6e1a01dc16140e06eb13]⟩,⟨2,0x28a76,0x100102111000,[.raw 2 0x37df57f 8 0x13102012e020204]⟩,⟨2,13170,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12e020204013102]⟩,⟨2,22649,0x100101211010,[.raw 2 0x37ddd77 39 0x13102010406b93802f73701963501963405a3301d2b0e2a052601d218039a165a1278110aad19]⟩,⟨2,0x2865c,0x1000120111100,[.raw 2 0x1fdf55f 29 0x7d387d3519337d3101962d062b012632243c1f0a19781802c517012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3330.length) := [(9589,0,0),(19398,0,1),(19573,0,2),(19493,0,3),(19138,0,4),(19602,0,5),(19433,0,6),(19339,0,7),(19374,0,8),(19439,0,9),(19436,0,10),(19396,0,11),(19239,0,12),(9693,1,1),(19349,1,2),(19389,1,3),(19397,1,4),(19385,1,5),(19381,1,6),(19389,1,7),(19362,1,8),(19400,1,9),(19370,1,10),(19372,1,11),(19390,1,12),(0x3be90,1,19),(0x260d8,1,23),(0x2125d,1,31),(0x4a76be,1,36),(20998,1,46),(0xb3965,1,50),(0x147a88,1,53),(9682,2,2),(19346,2,3),(19462,2,4),(19515,2,5),(19396,2,6),(19269,2,7),(19327,2,8),(19530,2,9),(19363,2,10),(19123,2,11),(19084,2,12),(9740,3,3),(19476,3,4),(19335,3,5),(19321,3,6),(19427,3,7),(18968,3,8),(19228,3,9),(19342,3,10),(19732,3,11),(19678,3,12),(0x1a051,3,26),(0x6dbc6,3,34),(0x1dd436,3,35),(0x17735b,3,45),(0x2211d7,3,47),(0x19464,3,48),(0x2d7374,3,51),(0xb2044,3,56),(9662,4,4),(19221,4,5),(19331,4,6),(19472,4,7),(19502,4,8),(19135,4,9),(19408,4,10),(19706,4,11),(19722,4,12),(0xb4df9,4,49),(10025,5,5),(19569,5,6),(19127,5,7),(19046,5,8),(19950,5,9),(19421,5,10),(18798,5,11),(18519,5,12),(9728,6,6),(19316,6,7),(19376,6,8),(19589,6,9),(19385,6,10),(19159,6,11),(19096,6,12),(28585,6,53),(9750,7,7),(19402,7,8),(19177,7,9),(19346,7,10),(19673,7,11),(19780,7,12),(10299,8,8),(19551,8,9),(19474,8,10),(18545,8,11),(18985,8,12),(10030,9,9),(19474,9,10),(18518,9,11),(18393,9,12),(9696,10,10),(19192,10,11),(19254,10,12),(10421,11,11),(20825,11,12),(10525,12,12),(8238,12,43),(30167,13,43),(0x19a92,13,49),(43366,14,14),(0x32977,15,49),(0x13f0e1,17,36),(0x40649,17,50),(0x9d663,17,53),(8585,18,43),(31720,19,24),(1533,19,33),(1665,19,43),(0x49067,19,49),(74356,19,54),(88099,19,56),(30256,20,56),(17708,21,49),(0x2734f,23,49),(36312,24,25),(0xceebb,24,36),(68533,24,50),(0x40272,24,52),(9249,24,55),(9743,25,43),(14453,25,49),(32178,26,54),(0x38f3a,27,46),(91015,29,31),(13388,31,52),(0x52d7b,31,54),(6484,32,43),(30862,33,34),(0x9a86c,33,36),(0xa818c,33,49),(0x1e1cc,33,50),(0x77c77,33,53),(0x173564,34,45),(0x18e5d,36,43),(0x1c54d6,36,46),(0x2ff06a,36,49),(24393,36,52),(0x254a2b,36,54),(0x386875,36,56),(27486,41,49),(3745,42,46),(2160,43,43),(18508,43,51),(25354,43,53),(40535,43,55),(10658,43,56),(0xafdfa,46,47),(0x2a97c,46,50),(0x3df50,46,51),(0x19c959,46,53),(0x137e65,46,56),(0xacc3b,49,52),(0xd3689,49,53),(0xea77c,50,56),(0xfc00a,53,54),(0x13fb9d,53,56),(72384,54,55),(0xdaf8d,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35930,![0,0,1,-1,-1,2,1,-1,2,2,0,-4,-4]),(34,![2,0,6,-8,-8,19,7,-9,15,24,4,-37,-40]),(1390,![6,0,4,10,-6,23,4,-6,-40,7,-2,10,-8]),(75019,![0,0,0,2,-1,1,-2,-1,0,-4,3,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t3330 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3330

namespace W113Vega13.C08.N3332
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3332
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3332.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x7bb7edcfce6186c4d54,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x897c71d985c1919f068,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0xdf523a782c411d82bd0,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x24380a8c7a07e9858eba,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021934012b012a0a1a0a160a150a100a0e4b11]⟩,⟨2,0x137cd45ff9a56fdc3764,0x110201000111,[.raw 2 0x35fdfd5 27 0x13202053814370a35053405310a301e240a220818021414032317]⟩,⟨2,0x1a2bcd27160d6b1608,0x110101000121,[.raw 2 0x35ddfdd 6 0x13202013702]⟩,⟨2,0x665bf8c4d94157a991a,0x110101020101,[.raw 2 0x35ddfdd 11 0x1932012b01261907013702]⟩,⟨2,0x422588bfa744a863076,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135022304]⟩,⟨2,0xd1cc36e1a14f84d96ee,0x1001010111020,[.raw 2 0x1f7757f 6 0x13702013202]⟩,⟨2,0x21fed1988ed0425d4ae0,0x1001210111000,[.raw 2 0x1f7757f 27 0x53814370a35053405310a301e240a220818021414032317013202]⟩,⟨2,0x18d7e8b5de6d7d2eb294,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x1da649111f3a682d5430,0x2101101010001,[.raw 2 0x375ddfd 6 0x13502012d02]⟩,⟨2,0x15769bd2d989d7a61e9c,0x121101010001,[.raw 2 0x375ddfd 40 0x2933802933605bc3503a93404a632019630162b052816263c1f02ca1d01dc1c321b12ae1b012d02]⟩,⟨2,0x1d14a38ba92ffa59a64e,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1934012b012a0a1a0a160a150a100a0e4b11013102]⟩,⟨2,0x13e61b7a19d76ed03196,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12e020204013102]⟩,⟨2,0x206a85cdbbd76a29722e,0x1000120111100,[.raw 2 0x1fdf55f 28 0x19337d3101962d062b012602ac240a1f0a197818320e02c515012f02]⟩,⟨2,0x1b37c1ea24661702d00,0x10210101110,[.raw 2 0x3df7757 6 0x12702013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3332.length) := [(0x6fd57ccb777b36699284,3,13),(0x1786425408eab810f5bb4,3,14),(0x12482b2550cbd0ba07d8,3,43),(0x31aadd3f7dbeb89acfde,3,54),(0x835c3b915c70a8a7462c,6,52),(0x146fb5096d198e43e3b8,14,22),(0xef6f930334599e9e94,14,43),(0x4c72230387b7c0be737a,14,46),(0x861faf4099eaaa3c2764,14,53),(0x59948cae0ff94b4ca586,14,55),(0x12dad4f21dfed2f857ac,16,31),(0x2d1034f8cbe3504ea6a,16,43),(0x5cab7bd1855f726a4b20,16,45),(0x1b241d1c78e6ef32ad08,16,56),(0x43dbd7c86450a2eb5584,17,36),(0x9e220f78529be46f9bc,17,52),(0x66b69a439354f01ac1e6,17,53),(0x41e58dd9d56a8d7c398,18,43),(0x4f7cb6576cb44f117782,18,49),(0x7f8fa2208e78f83eeab4,18,55),(0x23bbf51dc5c77fb655b8,18,56),(0x7e21f30e013bfb11a0d8,20,45),(0x3b2921455455e1c4117e,20,55),(0x9ad8b5de7bd4e3182da,22,43),(0x47be9607d43272c4aabe,22,45),(0x376e58bb24bd7f91169c,22,56),(0x34a2333cd5d09b8bdd9a,23,55),(0x71e0c4b3413a8f324648,24,36),(0x352b5adfcc57878759ec,24,49),(0x7097009f9e91baaeccba,24,52),(0x343c832a9a19a0fe3d6a,24,53),(0x5f93a868afb08114f2e,24,55),(0x300f8a773a6c2ce3beb2,24,56),(0x14e38677c2c0ecf26b4,25,29),(0x264ecda6bffd12eeaf12,25,50),(0x20ce5abc668a92ff5972,25,52),(0x2c2f2157ead542c76858,25,53),(0x7512c25da2d230e0f98c,26,55),(0x2757762b788a32b340a2,26,56),(0xaad2613632b929c1d84,29,43),(0x180a727b76760ac3512,29,46),(0x4e456911b9c73dd027d6,29,49),(0x5546d3a305652f3dcdf2,29,50),(0x1aa4088d17c6637f14a4,29,55),(0x2572a7a53417ffd58f06,31,48),(0x3efdb02aae82de8ede0c,31,49),(0x3b505de10509f71ce1fe,31,51),(0x70d4662451ec4e54432,32,49),(0x7c6db4e5985980a7500c,33,36),(0x440bf8da44d396776d62,33,49),(0x37bab6d6539b59c4567c,33,52),(0x115d360ce68786ea8e36,34,54),(0x3353a8e1dfd0736dfb8e,36,51),(0x1264558ded78a6f0fc10a,36,54),(0x8b0b41a360424cbf2dd,38,55),(0xb9d841f3371560f6c47,40,49),(0x4e9189e9cd751688fc,40,55),(0x2450ee3f8a6c0a35892,40,56),(0x3c0edc441d34686beac,42,56),(0x3869723f64392c931d,43,43),(0x137330bd09c69ad80453,43,45),(0x212c1ac4d41c269ce602,43,46),(0x39d1f04314c5126e949,43,47),(0x920e89247c4655118a3,43,48),(0x2342d94d13d9927926f9,43,51),(0xdc8082197f91e605cc15,45,50),(0x5eb57c8434d032733961,46,52),(0x575baae474c608c5c454,48,48),(0x75319eb39bc56d8e0ef,48,56),(0x380559de3406873f5061,49,49),(0xb7c4764e13689de8b133,50,50),(0x164a9743b32631215872,50,52),(0xe9a3eb6e9d9071978d21,51,51),(0x292812a7850e581457c5,52,52),(0xcc186b61a35e16207a0,53,53)]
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
theorem conclusion : AffineWireTree.Solves t3332 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3332

namespace W113Vega13.C08.N3335
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3335.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4f49f6be6ecba87e1285022,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x3c409575799501ea5e8cbb4,0x100102111000,[.raw 2 0x37df57f 8 0x13102012e020204]⟩,⟨2,0x5acaff085794b99e357a520,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021934012b012a0a1a0a160a150a100a0e4b11]⟩,⟨2,0x4da4958b4b1d0a8cbb14a3c,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x7201c88a385a7f062592d66,0x1000120111100,[.raw 2 0x1fdf55f 28 0x19337d3101962d062b012602ac240a1f0a197818320e02c515012f02]⟩,⟨2,0x8adf26055c283f2447b4bd0,0x1001010111020,[.raw 2 0x1f7757f 6 0x13702013202]⟩,⟨2,0x979cf6890201f3f3a085e4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0xf1bdec38a95e0b18e6a348,0x100101121000,[.raw 2 0x37dd77f 27 0x1310205380534502d042b04211e1d241802150614260e060d6417]⟩,⟨2,0x41ad30fdbe05440252662a0,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1934012b012a0a1a0a160a150a100a0e4b11013102]⟩,⟨2,0x186849ed7cfb2e9199a1fde,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12e020131020204]⟩,⟨2,0x4e8c94b1b86ad754a5b3004,0x1011021000011,[.raw 2 0x1d7dff5 25 0x12e022338143123300f2d012b1e24021e10180210080e2815]⟩,⟨2,0x34915e109990e250721f60e,0x120100111100,[.raw 2 0x37df55f 32 0xf3919381936323432330f321930052d022b042122200e16181001a01b012e02]⟩,⟨2,0xbb5457879778b71ce0e7ea6,0x110201000111,[.raw 2 0x35fdfd5 25 0x13202323a193719313230192e012b0128322428180a107d15]⟩,⟨2,0x72c35a6a1cd0eb3fa20eb4,0x1001010121010,[.raw 2 0x1f77777 11 0x137021932012b01261907]⟩,⟨2,0x1d4d0372993ecd0e7958248,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x2acc0492bff565cb0f704bc,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x56c726dc2376e7d06e3050c,0x121101010001,[.raw 2 0x375ddfd 28 0x19392335233432322330022b0128032604211e1d0a1601aa17012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3335.length) := [(0xe6e5e141bb2803b9ec1976,13,43),(0xece0579ea8537591e8a73a0,13,57),(0x87b2fbde08e62c06b34698,14,16),(0xdbad633c6ff8c93b7d4d99a,14,46),(0x1123b9fdccd32cb93ff03d34,14,53),(0x79368eef07e365dc3c29be8,14,55),(0x231f4e06d0b8a4680abfcc,14,57),(0xc08fc3b99aa1888049edccc,15,45),(0x17692b12bc074ee80cb1fe8,16,17),(0x551f8a8bd4551ef0f3cb16c,16,24),(0x71b8ad9d627af40b7a8a030,16,31),(0x6d020c43ce852b589a33370,16,33),(0x6afdd98868e567b665d684,16,43),(0xf57d4a9b19d0967cbd43a4e,16,45),(0x547369ef065c3a4db3d97c4,16,54),(0x76f53ee8e51d532ea3e69fe,17,53),(0xa7e786e5e2ac0fab32b031a,17,58),(0x121583b66ed838d72701918,18,43),(0x1b6d81ebdbed5f480200cecc,18,55),(0x55d74c9b5e67e45397d9a12,18,57),(0x1a07ff75efeac51ced4e084,22,25),(0x730d25e2db5cc021255484,22,26),(0x42b0522dab8a2d3016aa86,22,43),(0x141cea3f07872de55217db0a,22,45),(0xb585b8db5297de1a1b48652,23,48),(0x29b62fa0f0864ef460af418,23,51),(0x42feae5220c36b0031c74bc,24,24),(0xd4c10997dfdf5784e17616,24,48),(0x71cf52a56e2dc80edd23922,24,51),(0x1fc1b7ae870ac3cda3642626,24,52),(0x1ea71bba158c04c3fbc6b8c,24,54),(0x95958b1e35e3f46a10947b6,25,52),(0x95958b1e35e3f46a10947b6,25,57),(0x1efdc507b019393c842354d6,25,58),(0x6a6285754f4420390d41926,26,48),(0x23a47831e3a5332c3d4f4a6,26,58),(0x1727f45966773484f9de02fc,27,48),(0xd50128c5b34673e065ca50,28,43),(0xc95f794042fd8cd61726816,28,49),(0xfedc7210cc45c850133110,29,43),(0x1cb89dfee91d665ab1b8d068,29,50),(0x15c33ecb9b376244c1c16de4,30,58),(0xa3c09ab320dd81689650d44,31,48),(0x1475473851ad7eae4506d40,31,55),(0x804d061112057625889ca98,31,56),(0x251add3cb4de22581931aee,31,58),(0x5f6eb6c28b036d2ff2537b8,32,36),(0x42877e8bebd2899c917c322,32,52),(0x49adc3cad04341f6598e5c8,33,49),(0xa67581906ac103c9abd1bd2,33,58),(0x2d5c14b02e27c691f2c17fc,36,38),(0x10180adf7ab4a0ecfe10a31,38,46),(0x2f713d9bc2d1423ed66f34b,38,48),(0x420456945c91f4c03bd0470,38,49),(0x3ee734d32eab2b86baa46ea,38,58),(0xb112b7ff7739420ac13bbc5,39,52),(0x1c02f4f0e284c8c0f146f6,40,43),(0x1db29ab9ebbb07704ffcc69,40,45),(0x231c749f3f8a1528791728b,40,49),(0x59f6aa33d73aa1c4ee533,40,51),(0x2524df9cfae4dffc076566,40,54),(0x13e4748567e6c79588aecb,40,55),(0x2295b032c259e02b5592d6b,41,45),(0x61e998ec596016bb930b50,42,46),(0x2f14b5b3d4e798b32df84c,42,50),(0x3a242933aa76c56c5fef732,43,45),(0xf839122feba006b8133508,43,51),(0xd32fe55903296df9747f4,43,52),(0x80c36af856f86be2f3038c,43,54),(0x17d838f06839681aacbf3b7,43,58),(0x7ab55aef221299b7528c6a2,48,54),(0x77f4c9eea30f47a6a107398,48,57),(0x3e176d18554323dd91cbc8a6,51,51),(0x7a39b1e8d5ba2ad8f1c7384,51,53),(0x210a4c7d4c6acb5db58a66d9,54,55)]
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
theorem conclusion : AffineWireTree.Solves t3335 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3335

namespace W113Vega13.C08.N3336
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3336.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,62416,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,775,0x100102111100,[.raw 2 0x37df55f 8 0x131020204012e02]⟩,⟨2,0x25088,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,83281,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021934012b012a0a1a0a160a150a100a0e4b11]⟩,⟨2,49721,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12e020204013102]⟩,⟨2,56547,0x110101000121,[.raw 2 0x35ddfdd 6 0x13202013702]⟩,⟨2,85118,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1934012b012a0a1a0a160a150a100a0e4b11013102]⟩,⟨2,0x21053,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x248fa,0x121101010001,[.raw 2 0x375ddfd 28 0x19392335233432322330022b0128032604211e1d0a1601aa17012d02]⟩,⟨2,91153,0x1000120111100,[.raw 2 0x1fdf55f 29 0x53a053314311e2d012b3c24021f021918180211060e020d4119012f02]⟩,⟨2,30189,0x1001010121010,[.raw 2 0x1f77777 11 0x137021932012b01261907]⟩,⟨2,80943,0x1001010111020,[.raw 2 0x1f7757f 6 0x13702013202]⟩,⟨2,23166,0x1001020111010,[.raw 2 0x1f7f577 26 0x1370201e13a4b354b34022b052a0226019624501f1e1802de13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3336.length) := [(4462,0,0),(6928,0,1),(7385,0,2),(7964,0,3),(8632,0,4),(8094,0,5),(8007,0,6),(7931,0,7),(7539,0,8),(8113,0,9),(7871,0,10),(7862,0,11),(8158,0,12),(4971,1,1),(7969,1,2),(7762,1,3),(7726,1,4),(7692,1,5),(7793,1,6),(7819,1,7),(9437,1,8),(7609,1,9),(8415,1,10),(7740,1,11),(7772,1,12),(0x10dff8,1,48),(4249,2,2),(8169,2,3),(7218,2,4),(8272,2,5),(8244,2,6),(7884,2,7),(7928,2,8),(8146,2,9),(7913,2,10),(8135,2,11),(8432,2,12),(4021,3,3),(7869,3,4),(8043,3,5),(7969,3,6),(7947,3,7),(7683,3,8),(7989,3,9),(7810,3,10),(7994,3,11),(7937,3,12),(94795,3,45),(0x3b9c8,3,48),(0x34c98,3,51),(4428,4,4),(7756,4,5),(7787,4,6),(7992,4,7),(8189,4,8),(7773,4,9),(8068,4,10),(7866,4,11),(8028,4,12),(4139,5,5),(8099,5,6),(7702,5,7),(7598,5,8),(8166,5,9),(7750,5,10),(7792,5,11),(7948,5,12),(4070,6,6),(7716,6,7),(7768,6,8),(8068,6,9),(7780,6,10),(7991,6,11),(8267,6,12),(4219,7,7),(7652,7,8),(7938,7,9),(8007,7,10),(8139,7,11),(7468,7,12),(4492,8,8),(7500,8,9),(8169,8,10),(7701,8,11),(7862,8,12),(4102,9,9),(7781,9,10),(7869,9,11),(7772,9,12),(0x358deb,9,55),(4022,10,10),(7859,10,11),(7514,10,12),(4156,11,11),(8214,11,12),(4659,12,12),(0x2d689,12,43),(0x15ce88,12,49),(8110,13,43),(0x1c59d,13,46),(95490,14,57),(0x53280,15,49),(0x5c73d,16,45),(0x30a56,17,49),(0x8cdc1,17,53),(23992,18,43),(0x5eb80,18,49),(0x5dfc1,18,55),(28943,19,24),(25418,21,46),(9821,21,55),(24637,22,43),(0x43232,22,46),(29870,23,55),(0x5ffa4,24,52),(96229,25,52),(18989,25,55),(0x35d6c,26,46),(0x42745,26,55),(0x2c7e6,27,46),(17498,27,55),(91297,29,36),(22910,29,43),(0x63dc9,29,49),(41578,29,58),(68146,31,52),(0x2ea00,33,36),(92436,34,54),(0x214c05,34,58),(0x3328c,35,57),(0x5ccf2,36,36),(0x174aa6,36,45),(0x4e352,36,49),(0x9e751,36,51),(0x103f01,36,54),(0xdbe38,37,46),(272,40,43),(1390,40,46),(8,43,43),(16477,43,45),(31799,43,48),(30450,43,51),(23499,43,52),(18285,43,54),(35908,43,55),(0x6fd91,45,45),(0x1bf76f,45,51),(0x52792,45,52),(0x2e6ea,46,48),(0x77646,46,54),(34545,48,55),(53958,48,57),(39840,49,49),(0x3647e,49,51),(0xa6498,49,52),(0xa32ce,49,57),(0x39095,50,52),(0x1757e5,50,53),(0x43b6e,50,54),(58015,51,51),(91428,52,56),(0x1d8da,52,58),(0x705c3,53,56),(0x101e63,55,57),(0x1cb825,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(34,![19,-30,20,7,-21,40,20,-32,-25,28,-13,-25,4]),(68337,![0,1,-1,0,0,-2,-1,4,1,-3,-1,3,1]),(1244,![4,4,8,-2,6,-1,8,-17,8,-8,-9,4,40]),(1267,![6,-40,6,8,-8,5,6,11,-30,8,-8,15,12])]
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
theorem conclusion : AffineWireTree.Solves t3336 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3336

namespace W113Vega13.C08.N3337
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3337.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x2922727,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x8c09819,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x19d5361,0x121101010001,[.raw 2 0x375ddfd 26 0x3235193419323230022b02260a21141d0a1c0a14019615012d02]⟩,⟨2,0x6b73fcd,0x2101101010001,[.raw 2 0x375ddfd 6 0x13502012d02]⟩,⟨2,0x858c8a2,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x1dbf815,0x110101000121,[.raw 2 0x35ddfdd 6 0x13202013702]⟩,⟨2,0x1fa71bf,0x110101020101,[.raw 2 0x35ddfdd 11 0x1932012b01261907013702]⟩,⟨2,0x6ed6f64,0x100101211000,[.raw 2 0x37ddd7f 26 0x1310202933932340b2b162a09265a1d6e1a01dc16140e06eb13]⟩,⟨2,0x801c815,0x1011010200111,[.raw 2 0x1d77fd5 26 0x2933932340b2b162a09265a1d6e1a01dc16140e06eb13013102]⟩,⟨2,0x53e3e95,0x1000120111100,[.raw 2 0x1fdf55f 29 0x7d390196337d317d2e192d062b012632243c1f0a19781802c517012f02]⟩,⟨2,0x16049b8,0x1001010121010,[.raw 2 0x1f77777 11 0x137021932012b01261907]⟩,⟨2,0x6368557,0x1001010111020,[.raw 2 0x1f7757f 6 0x13702013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3337.length) := [(0x81b3c,0,0),(0x103abb,0,1),(0x1039fa,0,2),(0x1037e9,0,3),(0x103725,0,4),(0x103786,0,5),(0x10377f,0,6),(0x103823,0,7),(0x10386b,0,8),(0x1036cc,0,9),(0x10380f,0,10),(0x103778,0,11),(0x1036de,0,12),(0x81a09,1,1),(0x10372d,1,2),(0x103890,1,3),(0x1038a4,1,4),(0x10387d,1,5),(0x103848,1,6),(0x1038aa,1,7),(0x10355e,1,8),(0x1037d7,1,9),(0x103702,1,10),(0x10397f,1,11),(0x103a85,1,12),(0x15eaee92,1,53),(0x81b8a,2,2),(0x1037ad,2,3),(0x1039e2,2,4),(0x10379b,2,5),(0x10376c,2,6),(0x1037e9,2,7),(0x1037ba,2,8),(0x103805,2,9),(0x1037b5,2,10),(0x1037a8,2,11),(0x10373a,2,12),(0x81c3d,3,3),(0x1037ed,3,4),(0x103816,3,5),(0x103823,3,6),(0x10383c,3,7),(0x1038ce,3,8),(0x1037d7,3,9),(0x103866,3,10),(0x103849,3,11),(0x10389f,3,12),(0x4a76b88e,3,36),(0x2e70bce,3,43),(0xa775fb35,3,45),(0x77e14097,3,48),(0x38fbe08b,3,49),(0x3c323702,3,51),(0x37de3935,3,54),(0x666ac857,3,55),(0xb6091805,3,57),(0x81b5c,4,4),(0x103823,4,5),(0x1037db,4,6),(0x10387f,4,7),(0x10366f,4,8),(0x103714,4,9),(0x1037a4,4,10),(0x103879,4,11),(0x1037a4,4,12),(0x81baf,5,5),(0x103858,5,6),(0x1037fa,5,7),(0x103a28,5,8),(0x103a77,5,9),(0x1037d3,5,10),(0x1037a8,5,11),(0x103755,5,12),(0x81bff,6,6),(0x1038c3,6,7),(0x103877,6,8),(0x1037be,6,9),(0x1038c6,6,10),(0x1037fb,6,11),(0x1036b8,6,12),(0x81b07,7,7),(0x103973,7,8),(0x103898,7,9),(0x103802,7,10),(0x1037ed,7,11),(0x103b9b,7,12),(0x81a17,8,8),(0x1035d8,8,9),(0x1038d4,8,10),(0x103a7d,8,11),(0x1039bc,8,12),(0x761a4d58,8,49),(0x81a92,9,9),(0x103a41,9,10),(0x10378a,9,11),(0x103723,9,12),(0x41e47e2,9,43),(0x198784d6e,9,46),(0x81bc6,10,10),(0x1038c7,10,11),(0x103925,10,12),(0x81b7d,11,11),(0x103794,11,12),(0x4d4e52,11,43),(0x81944,12,12),(0x123aedcc,12,43),(0x5e42dcbe,12,55),(0x6f8cc22,14,34),(0x1ad5ddc9,14,36),(0x11369fd2,14,52),(0xe6ede58,14,53),(0x571e117,16,57),(0x3a76ec7,17,53),(0xb5751d6,17,55),(0xdc7a25,18,43),(0x857088,18,49),(0x17bc1c9,22,43),(0x7ef983c,22,54),(0xba22a39,22,55),(0x20c2e10,23,55),(0x3b0088f,24,29),(0x72852a9,24,34),(0x18b8a13d,24,49),(0x19b5b6ac,24,52),(0x8fdaa2d,24,55),(0x2c1c55,25,53),(0x4dabffc,26,53),(0x1af3089e,26,55),(0xa6b83f6,27,46),(0x17a8167,29,43),(0x6cc03ef,29,46),(0x18666670,29,49),(0xe6fab4f,31,48),(0x580716f,31,52),(0x15db89d7,31,53),(0x3c4a2041,34,46),(0x6cdbae5,34,57),(0xca152e,35,43),(0x1d7bb1ad,35,55),(0x986aa13a,36,45),(0x30b7f80c,36,54),(0x17c927,40,43),(0x952b20,40,49),(0x125e461,43,48),(0x165e342,43,52),(0xd4cebf,43,54),(0xa492d3,43,55),(0x5a37ba0a,44,49),(0x6eabc5f,45,48),(0x46338f,45,53),(0x183615eb,46,47),(0x1cb27721,46,48),(0x186d7076,46,55),(0x264e314,46,56),(0x324fb56,48,49),(0x301435bb,48,55),(0x1a94c6b9,49,52),(0x5b278af8,49,53),(0x1c80de94,49,54),(0x1f6840b2,50,54),(0x3aee61f3,52,57),(0xde3578c,53,57),(0xb4eb145,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xabab3,![7,3,2,5,2,-6,2,-2,8,-20,-8,11,40]),(0x9c3fa,![8,-37,1,5,-13,18,2,13,-40,-17,0,17,19]),(0x1496b9,![2,6,-7,3,-5,-8,-7,29,-11,8,-5,21,-40]),(39698,![7,27,-2,13,2,-7,-8,12,6,-40,3,13,13]),(0xab4ef,![4,14,3,0,3,10,4,-23,-17,-29,5,16,40]),(0x10d678,![1,-25,-1,0,-10,17,4,5,-40,4,6,8,-10]),(0x3288ee,![8,-21,0,0,1,-8,13,-15,5,40,-19,10,29])]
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
theorem conclusion : AffineWireTree.Solves t3337 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3337

namespace W113Vega13.C08.N3338
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3338
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3338.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xb8e2f6e217586379e08,0x1000120111100,[.raw 2 0x1fdf55f 28 0x19337d3101962d062b012602ac240a1f0a197818320e02c515012f02]⟩,⟨2,0x69d1593bd2faa93bc08,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x55d4cc4417dea6c08,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0xc64825a8313db5fcc0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x73909629e20aabecb60,0x111021000011,[.raw 2 0x357dff5 28 0x12f0219337d3101962d062b012602ac240a1f0a197818320e02c515]⟩,⟨2,0x1810d29497307ad6c00,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12e020131020204]⟩,⟨2,0x1c75a4c77f698a84000,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021934012b012a0a1a0a160a150a100a0e4b11]⟩,⟨2,0x1a9fa601db6c9cdde78,0x1101201010001,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x385d457228ca7451518,0x121101010001,[.raw 2 0x375ddfd 26 0x3235193419323230022b02260a21141d0a1c0a14019615012d02]⟩,⟨2,0x111234f3a4783fd8228,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12e020204013102]⟩,⟨2,0x4ee7cb4cc981bc81ca8,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1934012b012a0a1a0a160a150a100a0e4b11013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3338.length) := [(0x3a398db994565b880d0,1,13),(0x47fecbe0c4049a57520,1,18),(0x9817449ed5178776280,1,19),(0x18977e341be4a11b5810,1,20),(0x78a2c82a85b0221d7c0,1,24),(0x38efcb8fe521cde0990,1,26),(0x21f6ab2f410553106e18,1,46),(0x66a9fa29177eb4dea7f0,1,53),(0xf9b87cc6b19e703bf40,2,16),(0xfc01806edaab8335830,3,14),(0x22fa5a13d7d7255eb2d0,3,17),(0x30d6f8d2491e3df8c060,3,25),(0x307d7e07823cc609de00,3,26),(0x37032273c13ac8da1210,3,31),(0x210bb51f1187f59a238,3,38),(0x1286bafb7ffce5f5b4a8,6,52),(0x10ca492a5016d9ba53e,13,43),(0x560781f8c94a3800fe0,14,22),(0x11d5419f2ebe4446ed0,14,48),(0x580e3299727400accb0,14,51),(0x105e12bfc0f2e6c92e00,14,54),(0x874ea50004da024766,15,43),(0xc5a3aeedacd0b4563f0,15,45),(0xdb841bc63487db04e0,16,24),(0x3da6e2f70be2c9fd130,16,33),(0x111b4fa104595d003868,16,45),(0x4912a676476ba3c1038,16,49),(0x27e6216e1bc26b93788,17,46),(0x6e67788adec9bfd2870,17,53),(0x56f22374c1edd52e548,17,54),(0x74f6320059b7bbb8690,20,24),(0x300b1504aa3ad0d8162,20,43),(0x8072275308100aecb50,24,24),(0x52b7ceab48676a2a280,24,29),(0x875fd314d27da989698,24,49),(0x10a39e38899bc9ce3208,24,51),(0x1805e18669fd47967790,24,52),(0x1029ebdae9248d72d940,24,54),(0x3d0ed51e1cd141da6b0,25,54),(0x2dd7b69a7b9ff9dd660,26,46),(0x13a7724264aa02f56a60,26,54),(0x533b2a4dc346656f7a,29,43),(0x1045246087cfb6598b38,29,45),(0x24df4122c0532141ea0,29,46),(0x1ad57a7735c202cf6b70,29,49),(0x3650770479aa73ade0,31,34),(0x1b864a2bb2a809152b8,31,39),(0xc4102ed90f0f9ea5700,31,50),(0x19f017e9cccc9a4ee50,31,51),(0x7d6cef5b2b701ac5a18,31,52),(0xf770813000f5d19ff60,32,54),(0x15116c30395b24ba74,33,43),(0x32793ba47c924e049a0,33,45),(0x672f15a2aa8b286c0f0,33,49),(0xdecc4e55e9e79426060,33,52),(0xba286ed23c36276f780,35,46),(0x260924bb05dd46ba63b8,39,39),(0x12b5957741dbf9dcb1,40,43),(0xf454262a637c92eb30,40,45),(0x10692fa7a14a5e25a2c,40,49),(0x2b924d98fae3caf447,43,43),(0x14bf6f8258c7f7140e0,43,46),(0xe65e134e38e499ac9b,43,49),(0x38a1c223937410f817e,43,51),(0xc4302da1cd3ed804d,43,52),(0x8d5eba30461a5a8f25,43,53),(0xb4407d9bf01189ae49,43,54),(0xacf2c94ccaca3511910,45,45),(0x33e12aec4ce1294e07f4,45,46),(0x55d237390107db30899c,45,51),(0x12efd9d9d187e4a215b8,45,52),(0x131b88fc8f19a17798c4,45,54),(0x11368db0fb99ce83164,48,48),(0x3495a50bd4aa0306dd60,49,51),(0x1a109c6c943982d13a0c,49,52),(0x558661d262c6bea2434,49,53),(0x761fcf1158f25063ae4,50,50),(0xba1837c8480acf9c654,50,54),(0x10d6c230ba5e24caaaf0,51,51),(0x10b28da6b87753b1f448,51,54),(0x256b50e1e6496881a4b0,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3338 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3338

namespace W113Vega13.C08.N3342
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3342.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x687fb9bdf052de25e0,0x1011021000011,[.raw 2 0x1d7dff5 28 0x12e0232384b37323532334b31032b03260a1e0a1a14180a0f019617]⟩,⟨2,0x32c06f9a2b006efa33e,0x110021000011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x15b5bf2b30077614cd6,0x210011000011,[.raw 2 0x3df5ff5 8 0x138020133020904]⟩,⟨2,0xb4456a4890714121d0,0x100102111100,[.raw 2 0x37df55f 21 0x143514322831012b021e08180a11080e2d11012e02]⟩,⟨2,0xe4c2de2192622301b2,0x100120111100,[.raw 2 0x37df55f 28 0x32384b37323532334b31032b03260a1e0a1a14180a0f019617012e02]⟩,⟨2,0x2a47bcac597438b4eb6,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1934012b012a0a1a0a160a150a100a0e4b11013102]⟩,⟨2,0x59203ce4c2e5e2ff52,0x11210000111,[.raw 2 0x3d77fd5 27 0x143714361435142e012b081d021b08180a142d1301330131012e06]⟩,⟨2,0x19c7942df0e4c24fdb8,0x1001120111100,[.raw 2 0x1f5f55f 24 0x12a0229032614210a1f1e1a66180a140a12029813013802]⟩,⟨2,0x1b6e15536592e5ec19c,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a012919250a13141214117d0f013502]⟩,⟨2,0x5166e6cdfe29f2d174,0x1101121010001,[.raw 2 0x175ddfd 29 0x1938323732362d334b315f2e012b0a242a180c12020e200d6919013502]⟩,⟨2,0x2a604246f34c69954b8,0x121101010001,[.raw 2 0x375ddfd 19 0x19361930022b02261e1d0a140a12640f012d02]⟩,⟨2,0x79e976b14574088ff0,0x10010201110,[.raw 2 0x3df7f57 19 0x13502032b022a012919250a13141214117d0f]⟩,⟨2,0xd6591629db3f5e69e4,0x20010101110,[.raw 2 0x3ff7757 23 0x13502193664331930642e022b02261e1d0a140a126413]⟩,⟨2,0x32fe5cc37519be00d4,0x1020010101110,[.raw 2 0x1ff7757 19 0x12d0219361930022b02261e1d0a140a12640f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3342.length) := [(0xbb9e6ee90f4bb09d86,1,38),(0x2862e435655c87f558,1,41),(0x1409abef51bf6e1300a,1,42),(0x1d5f417e26f293bb934,3,13),(0x9a782d7b67d54b8b634,3,26),(0xe3d8f1fc981705504a,3,38),(0x11b61f4c933afcf0a2,3,40),(0x29aed521e45ca6fbf8e,3,48),(0x1f699c612bad9f306c,13,29),(0x1ec04dc8a205c08cc,13,43),(0x24ab2ef985e44f981b4,13,46),(0x18775fc84cc127355d8,13,50),(0x4bd4063eb93fc0dac8c,13,55),(0x9e301b7359f0c7836c,14,16),(0x1b7286173151dac7398,14,18),(0xe410338d50e55c06d4,14,36),(0xd10b2953d625673fea,14,45),(0x5316be82d09ad5df7d2,14,46),(0x42a1e7cae5f84b16dee,14,50),(0xda61c867daa4d43ae,15,43),(0x1c52324d5c8a71da84,16,33),(0x7508117efa949ca36c,16,43),(0x5430df5a2406fe46f68,16,45),(0x2ad9976574d80583fb0,16,50),(0x6bd58f961a55249dab2,16,51),(0x133662f39731c57046c,16,56),(0x2fa8569b5a321f21fa0,17,18),(0x87b09dedcb0009e608,17,19),(0x309229e2329a8d298,17,43),(0xdf8aff6cb5ba7621b2,17,49),(0x485180f14ea778a650,18,43),(0x36d7939adeba4f7cb1c,20,24),(0xb6cde09c372c05f6152,20,53),(0x6898a910050cf631f8,22,43),(0xa01c120d00e20a1dec0,22,46),(0x1149b0d885498449ef8,22,56),(0x46e928fd3ba39f18c48,24,29),(0x14d946e478c5dbe27ccc,24,36),(0x55e36c5e03007b86e0c,24,52),(0xe7de18a00dd5c13074,25,29),(0x3b0c020417c94414d8,25,55),(0x91ecc8f28e5329265e,26,43),(0x133662f39731c57046c,26,46),(0x263db26e72b533d72aa,27,49),(0x9c288cebf72e244d8,28,43),(0x133662f39731c57046c,28,46),(0xa39d04d4d45f571cb6,28,49),(0x1b3ab0b2fab279b1ba4,29,29),(0x3b4a2a9968cb2d20954,29,33),(0x31b96555958b035c2,29,38),(0x552ad0757170f7af96,29,43),(0x2bb3a573e43e268a638,29,46),(0x25ba2690407ca788c48,29,49),(0x4fc2b074af00ae6790e,29,56),(0x5c4fecc2c49ff36eb1e,31,51),(0x31ec8b7a2b1d5ef4c0c,31,53),(0x2671bef67d5a6a70db6,31,56),(0x35283658594d9160b2,32,52),(0x339e3f230db639d9e14,32,54),(0x6e309d8f257048a1b54,33,36),(0x4dc575a8d547519eb70,33,45),(0x238feeb4c8e6af2da22,33,56),(0x27dd3559392b112fb8,36,38),(0xf80683d9780d42e03,38,43),(0x6ee85fcd264ea8b666,38,49),(0x3b69b9d2a69b953909,40,53),(0xcbe78e8eb731dd9aa0,40,56),(0x248866da552c1e513,41,43),(0x37a41d041ba816ec19,41,46),(0xc71ea3fb4094eda81e,42,53),(0xa9c74040d5d9e401,43,52),(0x125e586c413ff936c9,43,55),(0x26a372ef2f488dc00db,45,50),(0xb13c134edc6f24012b,45,55),(0x171028c476bd883f405,49,52),(0x3d2a6f74bfe2e20569c,50,50),(0x7d23e9f45b0070d6f15,54,56)]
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
theorem conclusion : AffineWireTree.Solves t3342 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3342

namespace W113Vega13.C08.N3343
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3343.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x493d8a7490a411abfce0,0x100102111100,[.raw 2 0x37df55f 21 0x143514322831012b021e08180a11080e2d11012e02]⟩,⟨2,0x398955cff611914fbc720,0x120100111100,[.raw 2 0x37df55f 34 0x193701963564340293336430012b012628211e201e1d0a1c1416140f02de1b012e02]⟩,⟨2,0x24c5b95886651bca65b08,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x492a78dc0fd4cb8329a58,0x120101010011,[.raw 2 0x37dddf5 32 0x1963201963101962d062b012902ac240a21781d3c0d03db1301380130012d06]⟩,⟨2,0x115f54e5250ec729b9d9c,0x1011021000011,[.raw 2 0x1d7dff5 29 0x12e0202933701fa35048d310b2b01260a1e0a1a64186e0f640e04a615]⟩,⟨2,0x3ed156f0828c9264b484,0x1011012000011,[.raw 2 0x1d77ff5 21 0x12e02143514322831012b021e08180a11080e2d11]⟩,⟨2,0x18503b15d00edd5000bfc,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x8882267cf2e106827714,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x35a5588451d5e9a0e68c0,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13802012f02]⟩,⟨2,0x1b223d302ad0fe4ee34fc,0x1001101211000,[.raw 2 0x1f5dd7f 40 0x1380131012e0601fa37048d35643301af3101af30222b132a05ee231e20461d01c810780e06d219]⟩,⟨2,0x1b73cd9e9836a6c7aef64,0x1011010020111,[.raw 2 0x1d77fd5 29 0x5345a2d042b0421241d021a2818021502140210280e040d6919013102]⟩,⟨2,0x1f9342a3ac03e3c62e994,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1934012b012a0a1a0a160a150a100a0e4b11013102]⟩,⟨2,0x2b912598c1a12846ca70,0x1000120111100,[.raw 2 0x1fdf55f 28 0x19337d3101962d062b012602ac240a1f0a197818320e02c515012f02]⟩,⟨2,0x6ebcf38ed5ff687f27f4,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013802]⟩,⟨2,0x174302cec4022d40aba18,0x110010200111,[.raw 2 0x35f7fd5 40 0x1fa37048d35643301af3101af30222b132a05ee231e20461d01c810780e06d21901380131012e06]⟩,⟨2,0x3f354e1c3be3d70c5012c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x759cc124495cef574e68,0x121101010001,[.raw 2 0x375ddfd 25 0x143814360f30012b012801261a1d021c021b020e5a15012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3343.length) := [(0xaaf3a8df93c8cbd9c6178,3,24),(0x824515e03ac0aba020008,3,26),(0x37bcce27d09463529060,3,38),(0x2918fec43817eed2f2b0,3,40),(0x4f00944a924db355e1db8,13,16),(0x5167033e911b527523ed8,13,29),(0xb2a345d411277273ff58,13,43),(0xc9d070055076d3e05f920,13,46),(0x7c05936b11ed8cf1217c0,13,48),(0xaa169f400e63bf34723ac,13,55),(0x48fe8af88d16a7b786ee8,14,18),(0x212ddfb8b08ca7bd8dcc8,14,22),(0x3746b652783512d30cd90,14,29),(0x1084028e956bac7063cc0,16,16),(0x124a6b14639903332f710,16,33),(0x17967aee8f92cac91811e,16,43),(0x8da52afb00bfff84e9f0,16,45),(0xbb38629f7ca176c9775fc,16,51),(0xf356d9246b7a731f48880,16,53),(0x2316935762c6e24a453d8,17,18),(0x8bba9fcb583f81b4c100,17,51),(0x64bedf572f3c4aa3a3f8,18,24),(0x33c7d00b9268a59a4aa8,18,43),(0x5d5bcab2e9b64c6dc688c,19,49),(0xd5e64bcccb362974f040,20,24),(0xfa2740d344b82fa4fe3ec,20,53),(0x4cd135961b0c35cee1090,23,49),(0xbed4943b8f84479edb3a0,24,36),(0x64f66f3c047f40db2e15c,24,49),(0x8b8637f19a501d373ca08,24,52),(0x412cbd77b73ed49201950,24,54),(0x983d4966be258a5d9d98,25,29),(0x489fb51e0d0be9207d5e,25,43),(0xbe019924bf11a5a0318,25,49),(0xca81ac0f527b90665d904,25,56),(0x2d100a42ef9a4abb4924,26,43),(0x23c089dee9a63f99ab698,27,55),(0x9a47a18121c076fa33ec,28,43),(0x4380b0ef5f670f945af68,28,49),(0xda4c5d90b17090faeaf48,29,36),(0x453b4470061dcd0e365e,29,43),(0x1eff934e0ce16c1f7bd94,29,48),(0x155c5c421b1239a7e10e10,29,49),(0xece1bf9bcf1523fc6bde4,29,53),(0xa6c08d24c6df76cd25e,31,43),(0x36d70296bfe6d6f857cac,31,53),(0x8e27d89f0498cef898e8,32,54),(0x483eac492d1576b16e230,33,36),(0x30aa4d8d2e1c91eaabed8,33,51),(0x307c61634bf555143c7c8,33,54),(0x34420bf0eaa9cc89bb7f8,36,38),(0x1cd95f3f8de4b4bb8c6f0,36,52),(0xd285c178d6b27a5bc4ee,38,46),(0x1a92955c4f238c07b37d2,38,49),(0x554d83821099d23c38ca,38,55),(0x31c52645fdefefa59e1,40,43),(0xe1cef73ae145cce572f8,40,53),(0x493b6e4bea182450ac3e,40,55),(0x2b00d3d0938ba85321bc,41,49),(0x562a25178519b6ebfca,41,53),(0x34a556e1656f036e05ca,41,55),(0x14879ca06d9a6a781133c,42,53),(0x3dc2d917c403ea003306,42,55),(0x13c56f53df58e81f590f,43,43),(0xf076483cf83ba8eb96a0,43,47),(0x177f796ac6d5282b6cb23,43,49),(0x11a06a18daf34a7314a8f,43,53),(0x78017a386a55b8e57c06c,44,49),(0x4d7ef04320338e4eb59f2,50,50),(0x7ccb78a6385d12463a624,50,54),(0x171c397df65d408da892ea,51,51),(0x2034042258d927086fcb2,52,53),(0xd4ca6b2dabfeb153f6602,52,54),(0xcb554cb52ff7f9157982,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3343 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3343

namespace W113Vega13.C08.N3346
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3346
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3346.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x56afc00bd2f684f86d204dc,0x210011000011,[.raw 2 0x3df5ff5 8 0x139020133020904]⟩,⟨2,0x9132f1c532b475f06d94828,0x110021000011,[.raw 2 0x35fdff5 26 0x13902012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,0x8c5283aba6839da05e739c2,0x120101010001,[.raw 2 0x37dddfd 31 0x1fa390196387d377d367d330d2b082602de246e1d1e1804d815012d020904]⟩,⟨2,0x2538205dd5344e3a34f921c,0x1120111100,[.raw 2 0x3f5f55f 34 0x4f13504f12c1a2b0126141e0a1d0a1c02841b141a0492180aad1501390133012e06]⟩,⟨2,0x14f2e8e5041c66d5582706c,0x1021100111100,[.raw 2 0x1f5f55f 35 0x643801c83701c83401c833062b01265021281d6e18501664143211500e048d1b013902]⟩,⟨2,0xe42279ebd3af8a40f28ffe,0x1100200111100,[.raw 2 0x17ff55f 31 0x13302193941382335193219313c2e012b0a24041f041d041924186e01461b]⟩,⟨2,0x662e4e1127db4a2b1110c2,0x121101010001,[.raw 2 0x375ddfd 28 0x4bf38212b052a05282626322102fc1d321b321632120cf215012d02]⟩,⟨2,0x103a6e214979166922271ee,0x100101211010,[.raw 2 0x37ddd77 38 0x1310201040293381937193619341933323002ac2d0e2b092a02ac23018c181e16460e03901b]⟩,⟨2,0x211510c892a588f5d57504e,0x10010200111,[.raw 2 0x3df7fd5 15 0x1935012b012a19070133012e012c06]⟩,⟨2,0x73c63cd0202ac1334f780c,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1c61de5882384199a290398,0x1101101210001,[.raw 2 0x175ddfd 21 0x5380533012b012a012802190a130a113711013502]⟩,⟨2,0x283a1ca2c90fe9e49ee984c,0x120011000011,[.raw 2 0x37f5ff5 35 0x13902643801c83701c83401c833062b01265021281d6e18501664143211500e048d1b]⟩,⟨2,0x3c34d189033eb8ce23d658,0x1100100121100,[.raw 2 0x17df75f 31 0x133020539053741352d310f30372e022b08211c1d08191e18140e020d501b]⟩,⟨2,0x16afc936dedeee12e698e5c,0x1200100111110,[.raw 2 0x1fdf557 8 0x133020104013002]⟩,⟨2,0x1477a269efea5d033d806e6,0x11011200001,[.raw 2 0x3d75ffd 42 0xd8b3803db370da435193405ee3109e230272b1d2a02fc1902fc186e17641602b61513ab1b0133020104]⟩,⟨2,0x5f6b3c5bf89b5cadf9c6ca,0x11010020111,[.raw 2 0x3d77fd5 40 0x881352a2b02260a2103a41d141b1e1a0390180a150a140a0f03900e0a0d08b31b01330131012e06]⟩,⟨2,0xaf1332e1733b430fab64ae,0x1100200111110,[.raw 2 0x17ff557 33 0x133020104193941380f3623350a3219313c2e012b0a24041f041d04192418461b]⟩,⟨2,0x109b8708868a03d08580c96,0x101121010001,[.raw 2 0x375ddfd 27 0x193914381931052f012b021f021d161802130a0e1e011e17012d02]⟩,⟨2,0x19cb5a72d12e245cc1ce4de,0x20010101110,[.raw 2 0x3ff7757 32 0x135020196387d3605a33305a32e102b0a280b2601d21d32143211320e06a017]⟩,⟨2,0x48f19d4c139efa4aa6032c,0x1021100110100,[.raw 2 0x1f5f5df 31 0xa372d34193319320a2e0a2d012b02190a18061406110e0e32190139020304]⟩,⟨2,0xf3c800c93be6c41cdb5e,0x21100110100,[.raw 2 0x3f5f5df 29 0x19353c341e32012b0220021a0c180a110c0e3c1301390133012e020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3346.length) := [(0x32a7155f938df0218e60cce,1,38),(0x202ca383270ccddc97f3ec4,1,41),(0x418e580c59cd1ce8320a306,1,42),(0x20b1efeaf485b003baa71da,3,40),(0x1367d04a97ab3adb1cdd120,13,31),(0x33b52de5bb83c5920738078,14,14),(0x4ea9edae02da8117b3c6fd0,14,18),(0x35cbe98a759399e505a3a68,14,22),(0x83be29bfa1f0cdb9b3fe530,14,56),(0x2781d3b69236df52d4b2cd4,16,24),(0x4523b86cf591c4449e56d8,16,33),(0x51e7b13bf2c101cecf4456e,16,51),(0x56c0a8af6408c5507d5421c,17,18),(0x5e23170aa9e307ec1565a0c,17,19),(0x4e62f6cdf86d0a01ebdab6,17,49),(0xd8008f7277c24d488385e2,17,51),(0xf11b63a876a4c90bce36e52,17,55),(0x3cb23a01c0f714e52978b8,18,43),(0x732cde5d812c9d11408e314,20,24),(0x8e5c4ee144a30c6d726ac4,20,25),(0x10ab79a303e55ae378ec1ee,20,46),(0x49bc9c0f413e92ed3c19b66,20,53),(0x9a9ceb3986929b651c86fa,20,55),(0x3f0a819b8393800d83f706,21,55),(0x3fe2652c2df5afb07d4ec64,22,22),(0x2e05546a23fa370098c47ae,22,54),(0x929959eb33ddfe12d8e55c6,22,55),(0x70dd4cd26241f9f003d3e6,23,43),(0x82d3d014439d40a8e3c6a50,23,53),(0x46cfeb42fe40de0ac4ee5a8,24,24),(0x50a87d4ddc54cfa24ffff8,24,43),(0x3230dc9e9e812fc42f29c40,24,46),(0x13dda6fdf9430b3220d00c52,24,52),(0x107dd2bc049997408bfe60a,25,46),(0xb488638339874df33fb03a0,25,56),(0x843f6e5af6437823d1a486,26,43),(0x43a01c469cf7846b73c9f52,26,54),(0xcbfc93e3dce3b342a58d6c,26,55),(0x1a919bd5786c08777e7206,27,43),(0x5b8f77f3e2546ed33d9b2,28,43),(0x4ae246ca4fa02b38c2febba,28,56),(0x2df35ac723ca705125c6440,29,29),(0x283743c9f61b8e86bf8e53c,29,31),(0x16ba8ca480aa31a105ee2a,29,43),(0xc31fce9ddd6529a58df9594,29,49),(0x4dade623ec4d8d62f37b016,29,57),(0x60a4276a5bbc75d355268c,31,45),(0x7b6538da76c66dc2796d0c6,31,53),(0x6718180aac923910f609cce,32,50),(0xbaac8a7e725b6c0d994316,32,55),(0x93caca99b9b5c21d85bd14,33,33),(0x5d6cecc94c4f229f1a3cbc,33,43),(0x4a1db2a96b04fb6ff08df9c,33,50),(0x3f20d64c081354f0d4d9514,33,57),(0x3f4935590a894fcc26ab80a,36,38),(0x319129f1cdc60bc45375a4,36,41),(0x17129dd0ba305b344d8c90,38,43),(0x4b979ed0f1b37a75f8cc4d,38,46),(0x8526e7a34dec0c31ac6594,38,49),(0x48622d943c2c1a12230be9,38,55),(0x3e0e8f755e1081cda581c9a,38,56),(0xaf57eed2217d6278b2fbf,38,57),(0x122a3718c6e634c26d1c26,40,43),(0x192d0f7e38ef809b74cfd0a,40,53),(0xf44b4105dd251e37cb8458,40,57),(0x1ca543206ae9dfc1d97dc3,41,43),(0xd3d5f54b3b3195fcaad810,41,46),(0x23556fbdc27cb55d8d1c3dd,42,53),(0x63b90845ca2956e1ff4dcb,42,55),(0x104ad23abaa6a15918922f3,42,56),(0x33503164fc1ef1f68c179,43,43)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t3346 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3346

namespace W113Vega13.C08.N3347
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3347
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3347.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x306a19647b233b4f1d844,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x9ac50034d3dd7d9f8ae22,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13902012f02]⟩,⟨2,0x5786208797a554d63e7cc,0x120100111100,[.raw 2 0x37df55f 33 0x7d354b3401e1334b30012b01261e210a20141d0a1c0a1b0a160a0f01fa1b012e02]⟩,⟨2,0x9850d73035d47e6044636,0x120101010011,[.raw 2 0x37dddf5 35 0x193719354b323231032b0196240621381d061910101e0d140101f01901390130012d06]⟩,⟨2,0x255761f42440026dba396,0x110211000001,[.raw 2 0x35f5ffd 10 0x1300224040139020104]⟩,⟨2,0x8ffaf34a753d5bf2f8e52,0x110211000011,[.raw 2 0x35f5ff5 8 0x12f022404013902]⟩,⟨2,0x1b3020dac93bd1b29b65c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12e02013302]⟩,⟨2,0x2ed0e2be1de587b79adc0,0x121101010001,[.raw 2 0x375ddfd 28 0x4bf38212b052a05282626322102fc1d321b321632120cf215012d02]⟩,⟨2,0x6189ce932ca59655c2f00,0x1000120111100,[.raw 2 0x1fdf55f 28 0x19337d3101962d062b012602ac240a1f0a197818320e02c515012f02]⟩,⟨2,0xd1fd31141732db68119c,0x1021011000011,[.raw 2 0x1f75ff5 33 0x12e027d354b3401e1334b30012b01261e210a20141d0a1c0a1b0a160a0f01fa1b]⟩,⟨2,0x5a2e1663a0f9576d67c44,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021934012b012a0a1a0a160a150a100a0e4b11]⟩,⟨2,0x1970ba646e934eabb51c2,0x1011012000011,[.raw 2 0x1d77ff5 21 0x12e02143514322831012b021e08180a11080e2d11]⟩,⟨2,0x92a955d74336391976414,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x67b6bac024abd17e8868,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1934012b012a0a1a0a160a150a100a0e4b11013102]⟩,⟨2,0x32c5a1df93b91c74a2c36,0x110010200111,[.raw 2 0x35f7fd5 17 0x1935012b012a320b190901390131012e06]⟩,⟨2,0xa8f2bd0512e10c4e48a6,0x1011010020111,[.raw 2 0x1d77fd5 29 0xa34552d042b0621201d021a02192618041402102a0e040d6919013102]⟩,⟨2,0x7a6800d2506e813af0e8,0x110010200101,[.raw 2 0x35f7fdd 21 0x193519331930012b012a190b01390131012e020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3347.length) := [(0x159d23290fcbf340588028,1,13),(0x389ed8119739c70fe05ca,1,38),(0xcea3cc69afb95041fcc8,1,42),(0xab850ec5d7802164e6860,3,13),(0x25b95b190911d851aad754,3,14),(0xd8f1c605a0946cbcf5bf0,3,18),(0x13ff998e435b876beaf2,3,40),(0x718fca1f76b2bc5c260e8,3,55),(0xc861a94751306bc8a89a0,13,16),(0x2b9550337c387830e274c,13,29),(0xa9caacd707ff7e26f27c,13,43),(0xf53796eac2ecc03a55f1a,13,46),(0xd8a989b314f0b72ed4e7c,14,18),(0x55baf47e6f1ec1f333f74,14,19),(0x43b8a96b2b0584532dd98,14,22),(0x424c548773dea0ae7de18,14,26),(0xf127209d1a54b9e099dc4,14,56),(0x509ce9b321a7ab9e9a7c0,16,16),(0x5d22d3dde068ea9085de0,16,31),(0x2ddeb77c0fbd251acb380,16,43),(0x14251d267882b73ae3c880,16,53),(0x42ca8f4f20b9d521a99e0,17,18),(0x668e4fa65a672871cc0e2,18,51),(0x18aef24d6b8f4673becfe2,18,53),(0x1b0c494a2cd597f7d14420,19,49),(0x367778b7c0e1018ce252f8,20,53),(0x5d896b7d6080a9126006a,21,56),(0x6f8a9f29545cdc4c8092,22,43),(0xdfd410f30ca57385522c,23,49),(0x34980110cf54cf3a97d5e,23,53),(0x5673d10516de5915171d4,24,24),(0x37c35b2ebea01fe292e448,24,36),(0x22f9b6a54f22e77a7b4c5a,24,49),(0x5adea2520055bd99bf9b6,24,52),(0x74e71855c80dcad246446,24,55),(0x10424c0977adf66307df6,25,43),(0x228fe0a7adce07cb41814,25,57),(0xa8ad966633e3fb5d82f0,26,43),(0x6cf54880b68d2c7a3623e,26,55),(0x12a96e74bf40d169b96b42,26,56),(0x5cef135b440bf2ebfe6d0,27,46),(0x14ab881775ceeefeb52fc,27,56),(0xcae8bb668362fad254a4,28,43),(0x18139cf07a36e55dff18b8,28,49),(0x660dc64d7ebd7679d4c70,29,36),(0xc33637fdce92429d9374,29,43),(0x7e5fc3e36292c6d7416fe,29,46),(0x55df335f2020f1f3acc5e,29,48),(0xb49be5de2d834f7f92862,29,49),(0xbb93da02676039dc36b0,30,43),(0xe5df12929f61d89d1d88,31,43),(0xb17ad59db18cbb87f84c8,31,53),(0x3ba394f8a97bea1a2103e,32,56),(0x62cd53721413439a42cac,33,36),(0x30725a0eb38e532d6a24e4,33,49),(0xf0c5b9e758629065bfc6c,33,51),(0x6baa42256a4a545cd489a,36,38),(0x2196fa3b11041feea47386,36,52),(0x77c59ad61cb745000da8,38,46),(0x42ed21f15e3cfa1158e46,38,56),(0x1fde6c83b998f4b7ec1d,40,43),(0x2e56c4a6da2971d91fc4,40,53),(0x293d3a61971a9a392fa21,41,49),(0x201283eda0985d1f0b82,42,50),(0x252f9ffae7c71d0bb5d67,42,53),(0x2f560f3147a1f6fcb963,43,43),(0x4c452f806d18f7be0c742,43,47),(0x788e4cecb47d2aaf62f1,43,53),(0xfa2e42038fd7b122e42ab,47,47),(0x350dffb55a8d706bf6bcae,50,50),(0x2364c8e1e467405414fb05,51,51),(0xf2c145056cb3a51b124d7,54,57),(0x1ba8e78f18ffc21b1e32a6,55,57),(0x5ca771d233f877d129a6a4,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3347 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3347

namespace W113Vega13.C08.N3348
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3348
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3348.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,90658,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,14811,0x101102111000,[.raw 2 0x375f57f 10 0x12c0201380136012e06]⟩,⟨2,0x3305d,0x121101010001,[.raw 2 0x375ddfd 19 0x19361930022b02261e1d0a140a12640f012d02]⟩,⟨2,59895,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,65524,0x1010012000111,[.raw 2 0x1df7fd5 10 0x1380136012e06012c02]⟩,⟨2,0x30951,0x1000120111100,[.raw 2 0x1fdf55f 32 0x3a938193701c83619333230012b062803f42401be180a170a1005bc17012f02]⟩,⟨2,0x25bc7,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1934012b012a0a1a0a160a150a100a0e4b11013102]⟩,⟨2,72743,0x110101000201,[.raw 2 0x35ddffd 8 0x136020138020904]⟩,⟨2,0x20abc,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3348.length) := [(3142,0,0),(6051,0,1),(6202,0,2),(6500,0,3),(5887,0,4),(6289,0,5),(6094,0,6),(6102,0,7),(5876,0,8),(5977,0,9),(5949,0,10),(6679,0,11),(6465,0,12),(3463,1,1),(5928,1,2),(0x4b4fc,1,3),(6167,1,4),(6203,1,5),(6164,1,6),(5987,1,7),(5726,1,8),(6361,1,9),(6182,1,10),(6759,1,11),(5135,1,12),(0xeb064,1,29),(0x4f6be,1,48),(0x255be3,1,51),(3111,2,2),(6244,2,3),(6024,2,4),(6121,2,5),(6095,2,6),(6229,2,7),(6090,2,8),(5990,2,9),(6098,2,10),(6050,2,11),(6471,2,12),(3186,3,3),(5967,3,4),(6082,3,5),(6112,3,6),(6243,3,7),(5782,3,8),(5943,3,9),(5953,3,10),(6470,3,11),(6660,3,12),(0x82b16,3,14),(81023,3,25),(0x466b0,3,29),(64690,3,43),(0xae6da,3,46),(0xbaa51,3,49),(0xf240d,3,53),(0x34953,3,56),(3127,4,4),(6176,4,5),(6041,4,6),(5994,4,7),(6453,4,8),(6182,4,9),(6301,4,10),(5792,4,11),(5688,4,12),(3013,5,5),(6165,5,6),(6137,5,7),(5988,5,8),(6170,5,9),(6039,5,10),(6276,5,11),(6140,5,12),(3046,6,6),(6169,6,7),(6080,6,8),(6031,6,9),(6292,6,10),(6015,6,11),(6011,6,12),(3103,7,7),(6112,7,8),(6060,7,9),(6049,7,10),(6166,7,11),(6473,7,12),(3352,8,8),(6119,8,9),(6290,8,10),(5103,8,11),(6108,8,12),(3025,9,9),(6483,9,10),(5856,9,11),(5480,9,12),(29953,9,43),(0x24183f,9,46),(0x1830cc,9,49),(2961,10,10),(6149,10,11),(6055,10,12),(3679,11,11),(5778,11,12),(26338,11,43),(0x131c58,11,46),(3857,12,12),(0x75228,12,14),(43583,12,43),(21769,13,43),(12512,14,18),(70822,14,19),(13237,14,43),(0x1fcb4,14,51),(0x22451,16,48),(0x5aa90,16,53),(0x5b046,16,54),(0x3431d,16,56),(35893,17,18),(13806,18,43),(0x85a99,18,49),(96134,18,55),(0x625a4,18,56),(85693,19,55),(267,20,43),(0x52d2d,20,46),(15559,20,49),(0x58470,20,53),(27558,22,43),(0x20aab,22,46),(44591,24,24),(0x3ee61,24,29),(0x6a480,24,36),(0xb2667,24,49),(57202,26,29),(0x3a851,27,46),(46131,29,31),(0x162368,29,36),(18240,29,43),(0x1004f7,29,49),(0x48207,29,50),(74653,29,53),(0x361a1,31,48),(6908,31,51),(90908,34,54),(38540,34,55),(76388,34,56),(0x2b9fce,36,36),(0x1c03b1,36,48),(0x45f0ce,36,51),(0x18862b,36,53),(0xe9749,36,54),(0x1573ae,36,55),(0x60fab7,36,56),(16169,43,46),(60471,43,48),(36291,43,52),(0x12726a,46,47),(0xb7f09,46,50),(0x3aabf,46,54),(0x4faeb,47,48),(0x165067,48,49),(0xb4334,48,50),(0x2f53c,49,51),(0x114278,49,54),(0xa1c5d,50,54),(0x19e90,53,54),(0x2445a,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(20585,![1,0,1,1,-1,3,2,-4,-1,1,-1,-2,0]),(1126,![23,6,3,19,-12,4,-3,3,-31,-12,-8,40,14]),(188,![3,0,-3,10,-18,14,-22,7,-13,-40,37,-23,-19]),(663,![4,-29,8,9,-5,-1,-1,6,9,-11,-4,-17,40])]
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
theorem conclusion : AffineWireTree.Solves t3348 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3348

namespace W113Vega13.C08.N3351
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3351
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3351.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xb97d5095173d4b2,0x211011000011,[.raw 2 0x3d75ff5 6 0x12f02013302]⟩,⟨2,0x79ace7956e23fc56,0x112011000011,[.raw 2 0x35f5ff5 6 0x12f02013802]⟩,⟨2,0x170b00f1f39303954,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0xc5ecdddc1f547e92,0x1002100111100,[.raw 2 0x1fdf55f 6 0x13802012f02]⟩,⟨2,0x10ef191cc020b3d38,0x1011012000111,[.raw 2 0x1d77fd5 23 0x19351932372e012b02210c1802150a110c0e3c13013102]⟩,⟨2,0x9cdf612bf63a806,0x110201000111,[.raw 2 0x35fdfd5 12 0x13202013801360130022408]⟩,⟨2,0x776158cf46560a1e,0x120101010011,[.raw 2 0x37dddf5 32 0x1963201963101962d062b012902ac240a21781d3c0d03db1301380130012d06]⟩,⟨2,0x15307c33d8350ddd6,0x1000120111100,[.raw 2 0x1fdf55f 28 0x19337d3101962d062b012602ac240a1f0a197818320e02c515012f02]⟩,⟨2,0x14c29deb12ad20cc8,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1934012b012a0a1a0a160a150a100a0e4b11013102]⟩,⟨2,0x31d23d2e2d70f5ce,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021934012b012a0a1a0a160a150a100a0e4b11]⟩,⟨2,0x9f6bd1fc947318f2,0x121101010001,[.raw 2 0x375ddfd 36 0x1af381934193301963201e130192e072b0528072632240a21018c1d0a1204a61b012d02]⟩,⟨2,0x4f67fa6f3bfda3a,0x1121101010001,[.raw 2 0x175ddfd 38 0x1af38193404bf3301963201e13004bf2e072b0528072632240a21018c1d0a1204a61b013502]⟩,⟨2,0x2b78dbf3852dcc0f6,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xc359f85601725cac,0x1001210111000,[.raw 2 0x1f7757f 12 0x13801360130022408013202]⟩,⟨2,0xbbd569107039ad2a,0x110010200111,[.raw 2 0x35f7fd5 17 0x1935012b012a320b190901380131012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3351.length) := [(0x84e2a83422f40144,1,16),(0x41143a4a07c7e968,3,45),(0x3d486a2ccbb443d4,3,48),(0x32f36668b869e846,13,43),(0x4d3d8f5694c65250,13,50),(0x22c07721107422f42,13,54),(0x19733d57ef19f6cdc,14,16),(0x2afb95d5a1ae96614,14,18),(0x166f22bb0ed428e40,14,19),(0xd9187f61b2029bb4,14,29),(0x58863586bc742ef7e,14,46),(0x98567480ff7187fa,14,54),(0x3ff86bbc2ae6a0714,14,55),(0x7ae98894afca2f78c,15,36),(0x73523d8209fdb9ce,16,43),(0x26db3646d42c012fa,16,51),(0x518cc0eef9cc6915a,16,53),(0x2bf269886bb65ee0c,16,54),(0x4fa247e9710572a6,18,43),(0x9ae1223e2405fc3ea,18,49),(0x7abc7e0b52172b6e,18,53),(0x3f4efc23355fce440,18,54),(0x46bcb3361cfa70234,20,53),(0x2773b2a868a2e1720,20,54),(0x2518250160ae76e2,22,43),(0x8c2a860175d1fdae,23,49),(0x94ea9226f0ac95e7c,24,36),(0x6d12a2f1436e38c6e,24,46),(0x6a22fec7f25045574,24,49),(0x7e294e885d43a374,24,52),(0x2472badd6a0734f6c,24,54),(0x5f80fe0b7f62ae026,24,56),(0x352988b25a9f82be8,25,56),(0x1fc42ff548115e1e,26,43),(0x518422dece6df5ede,26,46),(0x3419e3e10d426f3c6,27,49),(0x1ecd8ff41f1b40d4,28,43),(0xadf51da1d90b3ab3c,29,36),(0x45b7ec4590fbc6c6,29,43),(0x37fc13b292a239222,29,46),(0x22cb827b0e422ff6c,29,47),(0x87bb59ced4010a794,29,49),(0x3d0a7ca8212c6d862,29,50),(0x3cc00038d300f51be,29,53),(0x1c8e850224ebab4fe,29,54),(0x20288071547e88394,30,36),(0x71e79fb29aec62b0,31,48),(0x4ff9f0494543e5310,32,36),(0xfc529d10ba8746e8,33,36),(0x642e99ed6a6cf1dc4,36,36),(0x139e438919be7d4,36,38),(0xbb153cbae5138e394,36,53),(0xff0934948f3e65f,38,46),(0x4e996275e8a531c,40,54),(0x2fdd6a94195b38f,43,43),(0x4b6ed6abf0fd5a6b,43,47),(0x4e2a6c54a7230b6e,43,48),(0x3f2421441dce9843,43,54),(0x341af69968a8d7c1d,44,49),(0x25b131f888eaaaeb4,45,51),(0x112d29b474af6f339,45,55),(0x26ec3fcc13804008f,46,52),(0x6a7b64b2a1e5251e1,46,53),(0xb54d8d43914ad40bc,47,48),(0x7acfa9d83b821dbc,48,48),(0x7387c2ad6e383824,49,49),(0x7d7b72c660a3f7680,50,51),(0x319ab263c53f0c51c,51,51),(0x5051f98b6ebd3ec85,52,53),(0x3d1c2e04a9cf90498,53,55),(0x13b674454e92918a2,54,55),(0x2a8986e734b2a4cf,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3351 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3351

namespace W113Vega13.C08.N3352
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3352.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x7e48a513f75322a7e134,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1934012b012a0a1a0a160a150a100a0e4b11013102]⟩,⟨2,0xd3930c81766ff052eba,0x100102111000,[.raw 2 0x37df57f 23 0x1310219351932372e012b02210c1802150a110c0e3c13]⟩,⟨2,0x3365a8d26bd4121ae49a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302012f02]⟩,⟨2,0x2f08c3a435ada6036370,0x1011012000111,[.raw 2 0x1d77fd5 23 0x19351932372e012b02210c1802150a110c0e3c13013102]⟩,⟨2,0xa3e5ec36bb9acb6f9680,0x210011000011,[.raw 2 0x3df5ff5 8 0x138020133020904]⟩,⟨2,0x869b847249c9d49bd290,0x110021000011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x2f5575884cebdc71fca4,0x1201100111100,[.raw 2 0x1f5f55f 8 0x133020904013802]⟩,⟨2,0x444c7113c59fc5b39b70,0x11010200111,[.raw 2 0x3d77fd5 17 0x1935012b012a3209190901330131012e06]⟩,⟨2,0x1d61d363cef0dbb37e7c,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021934012b012a0a1a0a160a150a100a0e4b11]⟩,⟨2,0x17e1a58368ef76131096,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012e02]⟩,⟨2,0x4ce9909680ab87c4f732,0x1001010111020,[.raw 2 0x1f7757f 6 0x13602013202]⟩,⟨2,0x34304018dfdec2d4420,0x1021010111000,[.raw 2 0x1f7757f 23 0x1936193419331930192e192d012b012632033213013202]⟩,⟨2,0x33eb46f86b237d7c224c,0x1001120111100,[.raw 2 0x1f5f55f 24 0x12a0229032614210a1f1e1a66180a140a12029813013802]⟩,⟨2,0xcb370c3546a4e5d5afba,0x121101010001,[.raw 2 0x375ddfd 27 0x1934193319323230192e012b01260a21141d0a180a126417012d02]⟩,⟨2,0x12425088898e523b661c,0x1121101010001,[.raw 2 0x175ddfd 27 0x19347d33193232307d2e012b01260a21141d0a180a126417013502]⟩,⟨2,0xc2b916801680f73d210,0x1101101210001,[.raw 2 0x175ddfd 19 0x32b022a012919250a13141214117d0f013502]⟩,⟨2,0x7d3f14a45b2df811abf6,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3bbb770e38a84212b8ea,0x10010201110,[.raw 2 0x3df7f57 19 0x13502032b022a012919250a13141214117d0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3352.length) := [(0x4697ed2de244a4ac1b1e,3,38),(0x7ae713d61a8aed84a6a,3,42),(0x15c79d90cb7f570673d8,14,16),(0x30d4c32a9aaa514bff8,14,18),(0x541b13aa9c2790bc9680,14,19),(0x2f5898caa334b97e2e2c,14,20),(0x112357396799ab448dbc,14,22),(0x17fb91a7b27a7597de9a,14,43),(0x5cdb401ce509c3c995ae,14,46),(0x1e0bf001efc708962ef4c,15,36),(0x6246ecd30455ada0bb60,15,50),(0x102d61c4cfb58e9de8ac,16,43),(0xcd769dafe33a04096ed4,16,45),(0x8e18933c79e29710bc46,16,50),(0x77683b910cad4e5f52ee,16,51),(0xf2754c7e55224fe32354,17,18),(0x1f27722b7a23ca65d6cc,17,19),(0x8d547121f2865d349496,18,48),(0x11acc291238b7e5876f10,18,54),(0x22f148f98864c9b64bf0,20,24),(0x39fae31d96b0b5a777f86,20,53),(0x1afe3ba8d3e9b711720a,22,43),(0x21322e162bdbd825c8ef0,22,46),(0x4a47b48b8a9c3a86f7f8,22,54),(0xf69d8e4198160965f984,24,29),(0x424c40ded0646ad683828,24,36),(0x12314a00929ef75f227ca,24,52),(0x11e2319c438f8d85a79ac,24,54),(0x95404889dd8c56a31534,25,29),(0x26683632e84b6a397412,25,52),(0x146bd999f778b272a2fc,26,43),(0x11448d8c6ddb3d6c18cf6,26,46),(0xb3e366a45999fd31dfb0,26,54),(0x1ddb86287f6a7979f3dc,27,29),(0x15c78e1e65313a2d7111a,27,46),(0x7f914ac9e60aa9bd3a48,27,54),(0x42c5ac1734d26be9e6f0,27,56),(0x13187aacba06c64448ee,28,43),(0x98f410a16d33070eb104,29,29),(0xbc43645a8a9bdb67ac8,29,31),(0x8320087fa4fb316a6ad8,29,33),(0x9a9d40f945ccb9dec22,29,43),(0x691f6d4ac9c1d8a1db88,29,46),(0x1acabea5b92eb63d0f76,29,53),(0x165cdf131d7519381d044,29,56),(0xe3819d67e188ac84ec62,31,51),(0x2499de4fda1bcc23ae14c,31,56),(0x6724d04c59387973e14c,32,50),(0x81a2a69c6735a70cecb0,33,36),(0x27c9dfb11f11f413405a,33,50),(0xcb82f5813d1bb8e760e,36,38),(0xe1c119a3901f7a5e1b,38,43),(0x17c9a9db988a7140cf4a,38,46),(0x172a523ac5dca170a663,38,50),(0x1c68eee1aa6025e1698,40,43),(0x176f8ae5f83749aaa495,40,53),(0x273a23ee44cd01d2bf91,40,54),(0x8c7c2f3db81fd83eb04,40,56),(0x8bc04a5d4a8755eaf9,42,45),(0x6a6f2e1c6a80c860874,42,46),(0x1df6b91f3ae4cc4a87,42,49),(0xc4dc3ed771aa6ec5723,42,53),(0x1392fd8d27daed3793be,43,44),(0x11480b6c2078e863b792,43,48),(0x1a8be7f1624faf429655,43,54),(0x1082dabc895499843a9f,43,55),(0x1cfe40c797b13563f950b,44,49),(0x263ae9bd3c75401712320,45,55),(0x1eb35c49d549dedaa5c94,48,48),(0x279badbe019c02e80bb1e,48,49),(0x87c3c48bc822d07d4b8a,48,52),(0x1100016b05af7038dd3c6,49,52),(0xd6d1a8268524f8c4067,52,53),(0x258eec026bb8cabbbab1f,55,56)]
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
theorem conclusion : AffineWireTree.Solves t3352 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3352

namespace W113Vega13.C08.N3353
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3353.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x51ad364276dfca1c7d640,0x1001102110000,[.raw 2 0x1f5f5ff 38 0xa370a24011d011b0118011401120a0f19351e310530052d012b02210c1f021a160e32033c15]⟩,⟨2,0xc2d7dd034610a9eaebc10,0x121101010001,[.raw 2 0x375ddfd 27 0x1934193319323230192e012b01260a21141d0a180a126417012d02]⟩,⟨2,0x3da5f0d726d180e8f177c,0x1001010111200,[.raw 2 0x1f7757f 27 0xf37193628350f3319300a2d022b1a180e11100e1e035a17013202]⟩,⟨2,0x329a2b761bc563ceb0db6,0x1001012110000,[.raw 2 0x1f775ff 25 0xa370535053105300a2402190418020e020d0f130132020304]⟩,⟨2,0x7794d46b35877454adaee,0x110012001111,[.raw 2 0x35f7f55 38 0x19351e310530052d012b02210c1f021a160e32033c150a370a24011d011b0118011401120a0f]⟩,⟨2,0x7804e6f50ff024cea3db2,0x110121000011,[.raw 2 0x35ddff5 29 0x12f0224040f37193628350f3319300a2d022b1a180e11100e1e035a17]⟩,⟨2,0x36fdbd9231f30e1667598,0x1000120111100,[.raw 2 0x1fdf55f 25 0x19370533052d012b0a240c1f02190e180810020f2815012f02]⟩,⟨2,0x8ab2d965836846c3ef48,0x111021000011,[.raw 2 0x357dff5 25 0x12f0219370533052d012b0a240c1f02190e180810020f2815]⟩,⟨2,0x21918f3f3000e1808afc,0x100102111000,[.raw 2 0x37df57f 23 0x131021937052e012b02210a1f021802150a140c0e2313]⟩,⟨2,0x3734ed9ba2dedfa3fefb6,0x110101000211,[.raw 2 0x35ddff5 27 0x132020f37193628350f3319300a2d022b1a180e11100e1e035a17]⟩,⟨2,0x10b7252883ea1ba12ad92,0x1100100121100,[.raw 2 0x17df75f 36 0x1330201fa3702933602ac35193002ac2e162b0c261421641f781d6e1b14190a1804d81b]⟩,⟨2,0x1ecbcb32f53d4f6792f64,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x117eafea2f74e9da62010,0x1000102111100,[.raw 2 0x1fdf55f 21 0x28370f33052d012b0a24101f081404111911012f02]⟩,⟨2,0x9a16608a9f25aff9fc922,0x1001001210001,[.raw 2 0x1f7ddfd 41 0x2c537092b042a281f28160a15321202de0f7d357d2c052b041e021d021c341b041a6810020f028915]⟩,⟨2,0x17e884e6126ec27d82fec,0x10110201110,[.raw 2 0x3dd7f57 28 0x1270201fa3701fa3301fa300b2b012604a6236e136e126e0e06a013]⟩,⟨2,0x4a41d7a1655a846032d8,0x1101020111000,[.raw 2 0x177f57f 39 0x136013301300601fa3701fa3502ac3202932e0b2b1927012603f4246e1f641b0a196e1804a619]⟩,⟨2,0x4389a28034d8e7da1df1e,0x1001010121100,[.raw 2 0x1f7775f 50 0xf37193628350f3319300a2d022b1a180e11100e1e035a170f3705320531052e012b0a240221041f021e0a1d0810020d2319]⟩,⟨2,0x11931d30a2b1610fe106c,0x110110201100,[.raw 2 0x35d7f5f 55 0x4a63502c53405a333643105a330032b082a3224322201dc1f0182182812781007e81b373719361932012b02210a1f02190c160c133c13]⟩,⟨2,0x3a97d96f1f3b1d3e75f1e,0x1000110121100,[.raw 2 0x1fd775f 48 0x19370533052d012b0a240c1f02190e180810020f28151e37053619351e3305301e2f012b0421161d02160a0e28033c19]⟩,⟨2,0x25fde48bf1f98133d726a,0x100101211000,[.raw 2 0x37ddd7f 21 0x131021934012b012a0a1a0a160a150a100a0e4b11]⟩,⟨2,0x238e96c8992102d7d7262,0x1020010101110,[.raw 2 0x1ff7757 27 0x12d021934193319323230192e012b01260a21141d0a180a126417]⟩,⟨2,0xbf958e0ed50a492bfc08,0x10112001111,[.raw 2 0x3dd7f55 29 0x4b37052e032b05270421401f0218021702151e145a1501370133012f06]⟩,⟨2,0xe4ecd23f36a28b9ea078,0x1011012000111,[.raw 2 0x1d77fd5 23 0x1937052e012b02210a1f021802150a140c0e2313013102]⟩,⟨2,0x133ce84c921224638110e,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1934012b012a0a1a0a160a150a100a0e4b11013102]⟩,⟨2,0x10e24e06a3f40f8f5fb80,0x110110200111,[.raw 2 0x35d7fd5 32 0x352b1b2a012909e2220a2002841e0a1c028e1b141a0298100aad150137020304]⟩,⟨2,0x38bf28c628ce5643a722,0x111010200111,[.raw 2 0x3577fd5 27 0x19351e2f012b782202200c1b021a0a110c0e3c1301370224020306]⟩,⟨2,0x16f8eab5390fedc235518,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x373b3fabbb042782f9454,0x111001020011,[.raw 2 0x357dff5 48 0x1e37053619351e3305301e2f012b0421161d02160a0e28033c1919370533052d012b0a240c1f02190e180810020f2815]⟩,⟨2,0x4afac14c7b2df6b5e06a2,0x10010201110,[.raw 2 0x3df7f57 30 0x135023237323332301a2b1b2a182632240a1d0a18028413028e120adf17]⟩,⟨2,0x5a6ccb84980258a73b40,0x110010201110,[.raw 2 0x35f7f57 32 0x1350133012f0673374132052b032a32240a1d06181e171e141a12041101be17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3353.length) := [(0x88c535e3cd16f093155ac,3,38),(0x1be04aad09aa684637cf2,3,40),(0xae7ab7e5e6e5d8c9ff60,13,18),(0x4a3147fbd70742ef92dcc,13,29),(0xef2b0366792c6c72f38,13,43),(0x20cfcc2fccd46da3e56e8,14,14),(0xc917ef390fcb0b3f2a3bc,14,22),(0x98fa740bb211494beeeb0,14,26),(0x17a6a3536c0a04f3d4ecc,14,31),(0x6e12720819dd0fab6bb0,15,43),(0xa5e1368e859beb3e11390,15,51),(0x108c3d613cef6ed979381c,16,16),(0x6082fe5f80db12ef4efd0,16,20),(0x640c11a12430fb378ae08,16,22),(0xbf2189517e4a66ae14c0,17,43),(0x4dedf08a7936fd5780848,17,49),(0x5e61802e8faf336ad2884,17,51),(0x13c0161802a16e7f591d0,18,43),(0x1b432cbbec13e9df8fe70,18,49),(0x5a198225deb73c6a8fb8,18,54),(0x95d6066c95abe3a159bb4,18,55),(0x64e83e726b0f3a3e9fe2,19,43),(0x998f71dff12ce58a15eec,19,51),(0x26acce005d007fa08291f4,19,55),(0x3d23c17846d2fda9ab12,20,43),(0x28a151bb37501f7370a51c,20,53),(0x33734378186e331d229636,20,55),(0x47982b59e9deb2fec0f38,21,48),(0x239540a16b5f093e8f834,22,31),(0x1faa6c7b606fe2a09cc0c,22,43),(0x456b551a544f5dc1a037e,22,46),(0x993ecb9195b40dd809578,22,48),(0xda26ca5f490f2ee977fc4,22,54),(0x11f32a8a59a4be1924ee4e,23,48),(0xb8227cc33ddfe5cca7392,23,55),(0xb2896e7d138d5919695ec,24,24),(0x92527d79e814cd4dc00be,24,52),(0xb4fbdaa3af73f15777592,24,53),(0x6094acce855ea08c4a4da,25,48),(0x2d36529aa983ab015215a,26,48),(0xe5aa915c5c5930dd01850,26,54),(0xa4ac5b85b27e47f049048,29,29),(0x518aa1e7a8cfcc0138918,29,32),(0x5d6f3dd51f78bf6aa16c,29,33),(0x542a8927da985561a6be,29,41),(0x4590d89a500dc7fe6820a,29,49),(0x179977f5f14170754d314,29,55),(0x4dedf08a7936fd5780848,30,48),(0x8363f243e15d8b1550ee0,31,33),(0x3b2098508e190c61944fe,31,53),(0xbca8507d294ea0c0e9870,32,36),(0x1d41d3feb38eac0056c,32,43),(0x4108ab76ce90ba84c8c58,36,42),(0xc5a668a394b8a2f21f6,40,43),(0x568e1e576c390b56beb2,41,50),(0x113a39065908571a2197d,42,54),(0x2530815734000e098f18c,42,55),(0xb1618d9d6f1e0dabe9d,43,43),(0x39418ec3470df72d6e370,43,45),(0x322ba83dbe73eb5100688,43,54),(0x17d03665f5f9299049d40,43,55)]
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
theorem conclusion : AffineWireTree.Solves t3353 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3353

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve3353 : AffineWireTree.Solves t3353 goal := N3353.conclusion
theorem solve3352 : AffineWireTree.Solves t3352 goal := N3352.conclusion
theorem solve3351 : AffineWireTree.Solves t3351 goal := N3351.conclusion
theorem solve3350 : AffineWireTree.Solves t3350 goal := AffineWireTree.combine t3350 l3350 goal solve3351 solve3352
theorem solve3349 : AffineWireTree.Solves t3349 goal := AffineWireTree.combine t3349 l3349 goal solve3350 solve3353
theorem solve3348 : AffineWireTree.Solves t3348 goal := N3348.conclusion
theorem solve3347 : AffineWireTree.Solves t3347 goal := N3347.conclusion
theorem solve3346 : AffineWireTree.Solves t3346 goal := N3346.conclusion
theorem solve3345 : AffineWireTree.Solves t3345 goal := AffineWireTree.combine t3345 l3345 goal solve3346 solve3347
theorem solve3344 : AffineWireTree.Solves t3344 goal := AffineWireTree.combine t3344 l3344 goal solve3345 solve3348
theorem solve3343 : AffineWireTree.Solves t3343 goal := N3343.conclusion
theorem solve3342 : AffineWireTree.Solves t3342 goal := N3342.conclusion
theorem solve3341 : AffineWireTree.Solves t3341 goal := AffineWireTree.combine t3341 l3341 goal solve3342 solve3343
theorem solve3340 : AffineWireTree.Solves t3340 goal := AffineWireTree.combine t3340 l3340 goal solve3341 solve3344
theorem solve3339 : AffineWireTree.Solves t3339 goal := AffineWireTree.combine t3339 l3339 goal solve3340 solve3349
theorem solve3338 : AffineWireTree.Solves t3338 goal := N3338.conclusion
theorem solve3337 : AffineWireTree.Solves t3337 goal := N3337.conclusion
theorem solve3336 : AffineWireTree.Solves t3336 goal := N3336.conclusion
theorem solve3335 : AffineWireTree.Solves t3335 goal := N3335.conclusion
theorem solve3334 : AffineWireTree.Solves t3334 goal := AffineWireTree.combine t3334 l3334 goal solve3335 solve3336
theorem solve3333 : AffineWireTree.Solves t3333 goal := AffineWireTree.combine t3333 l3333 goal solve3334 solve3337
theorem solve3332 : AffineWireTree.Solves t3332 goal := N3332.conclusion
theorem solve3331 : AffineWireTree.Solves t3331 goal := AffineWireTree.combine t3331 l3331 goal solve3332 solve3333
theorem solve3330 : AffineWireTree.Solves t3330 goal := N3330.conclusion
theorem solve3329 : AffineWireTree.Solves t3329 goal := N3329.conclusion
theorem solve3328 : AffineWireTree.Solves t3328 goal := N3328.conclusion
theorem solve3327 : AffineWireTree.Solves t3327 goal := AffineWireTree.combine t3327 l3327 goal solve3328 solve3329
theorem solve3326 : AffineWireTree.Solves t3326 goal := AffineWireTree.combine t3326 l3326 goal solve3327 solve3330
theorem solve3325 : AffineWireTree.Solves t3325 goal := AffineWireTree.combine t3325 l3325 goal solve3326 solve3331
theorem solve3324 : AffineWireTree.Solves t3324 goal := AffineWireTree.combine t3324 l3324 goal solve3325 solve3338
theorem solve3323 : AffineWireTree.Solves t3323 goal := AffineWireTree.combine t3323 l3323 goal solve3324 solve3339
theorem solve3322 : AffineWireTree.Solves t3322 goal := N3322.conclusion
theorem solve3321 : AffineWireTree.Solves t3321 goal := N3321.conclusion
theorem solve3320 : AffineWireTree.Solves t3320 goal := N3320.conclusion
theorem solve3319 : AffineWireTree.Solves t3319 goal := N3319.conclusion
theorem solve3318 : AffineWireTree.Solves t3318 goal := AffineWireTree.combine t3318 l3318 goal solve3319 solve3320
theorem solve3317 : AffineWireTree.Solves t3317 goal := N3317.conclusion
theorem solve3316 : AffineWireTree.Solves t3316 goal := AffineWireTree.combine t3316 l3316 goal solve3317 solve3318
theorem solve3315 : AffineWireTree.Solves t3315 goal := N3315.conclusion
theorem solve3314 : AffineWireTree.Solves t3314 goal := AffineWireTree.combine t3314 l3314 goal solve3315 solve3316
theorem solve3313 : AffineWireTree.Solves t3313 goal := AffineWireTree.combine t3313 l3313 goal solve3314 solve3321
theorem solve3312 : AffineWireTree.Solves t3312 goal := AffineWireTree.combine t3312 l3312 goal solve3313 solve3322
theorem solve3311 : AffineWireTree.Solves t3311 goal := N3311.conclusion
theorem solve3310 : AffineWireTree.Solves t3310 goal := N3310.conclusion
theorem solve3309 : AffineWireTree.Solves t3309 goal := AffineWireTree.combine t3309 l3309 goal solve3310 solve3311
theorem solve3308 : AffineWireTree.Solves t3308 goal := N3308.conclusion
theorem solve3307 : AffineWireTree.Solves t3307 goal := AffineWireTree.combine t3307 l3307 goal solve3308 solve3309
theorem solve3306 : AffineWireTree.Solves t3306 goal := AffineWireTree.combine t3306 l3306 goal solve3307 solve3312
theorem solve3305 : AffineWireTree.Solves t3305 goal := AffineWireTree.combine t3305 l3305 goal solve3306 solve3323
theorem solve3304 : AffineWireTree.Solves t3304 goal := N3304.conclusion
theorem solve3303 : AffineWireTree.Solves t3303 goal := N3303.conclusion
theorem solve3302 : AffineWireTree.Solves t3302 goal := AffineWireTree.combine t3302 l3302 goal solve3303 solve3304
theorem solve3301 : AffineWireTree.Solves t3301 goal := N3301.conclusion
theorem solve3300 : AffineWireTree.Solves t3300 goal := AffineWireTree.combine t3300 l3300 goal solve3301 solve3302
theorem solve3299 : AffineWireTree.Solves t3299 goal := AffineWireTree.combine t3299 l3299 goal solve3300 solve3305
theorem solve3298 : AffineWireTree.Solves t3298 goal := N3298.conclusion
theorem solve3297 : AffineWireTree.Solves t3297 goal := N3297.conclusion
theorem solve3296 : AffineWireTree.Solves t3296 goal := N3296.conclusion
theorem solve3295 : AffineWireTree.Solves t3295 goal := AffineWireTree.combine t3295 l3295 goal solve3296 solve3297
theorem solve3294 : AffineWireTree.Solves t3294 goal := AffineWireTree.combine t3294 l3294 goal solve3295 solve3298
theorem solve3293 : AffineWireTree.Solves t3293 goal := AffineWireTree.combine t3293 l3293 goal solve3294 solve3299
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H4 := by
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
    have v2139 : Valid t2139 x := by
      refine push_valid 38 t1213 ⟨negLinear l1213, true⟩ x v1213 ?_
      change 0 < evalLinear (negLinear l1213) x
      rw [evalLinear_neg, e1213]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e2139 : evalLinear l2139 x = signedMass w 4412 := eval_mask w 4412 l2139 (by decide +kernel)
    have v2383 : Valid t2383 x := by
      refine push_valid 38 t2139 ⟨negLinear l2139, true⟩ x v2139 ?_
      change 0 < evalLinear (negLinear l2139) x
      rw [evalLinear_neg, e2139]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e2383 : evalLinear l2383 x = signedMass w 4414 := eval_mask w 4414 l2383 (by decide +kernel)
    have v2787 : Valid t2787 x := by
      refine push_valid 38 t2383 ⟨negLinear l2383, true⟩ x v2383 ?_
      change 0 < evalLinear (negLinear l2383) x
      rw [evalLinear_neg, e2383]
      exact neg_pos.mpr (hneg 4414 (by decide))
    have e2787 : evalLinear l2787 x = signedMass w 5767 := eval_mask w 5767 l2787 (by decide +kernel)
    have v3293 : Valid t3293 x := by
      refine push_valid 38 t2787 ⟨negLinear l2787, true⟩ x v2787 ?_
      change 0 < evalLinear (negLinear l2787) x
      rw [evalLinear_neg, e2787]
      exact neg_pos.mpr (hneg 5767 (by decide))
    exact solve3293 x (fun j => hw.nonneg _) (weights_mass w hw) v3293
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H4 := W113Vega13.PhysicalCase.solution
