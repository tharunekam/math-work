import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
def t5777 := AffineClosure.positive t5776 l5776
def l5777 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t5778 := AffineClosure.positive t5777 l5777
def l5778 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5779 := AffineClosure.positive t5778 l5778
def l5779 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t5780 := AffineClosure.positive t5779 l5779
def l5780 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5781 := AffineClosure.positive t5780 l5780
def l5781 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5782 := AffineClosure.positive t5781 l5781
def l5782 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t5783 := AffineClosure.positive t5782 l5782
def l5783 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5784 := AffineClosure.positive t5783 l5783
def t5785 := AffineClosure.negative t5783 l5783
def l5785 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,1,1,-1]
def t5786 := AffineClosure.positive t5785 l5785
def t5787 := AffineClosure.negative t5785 l5785
def t5788 := AffineClosure.negative t5782 l5782
def l5788 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t5789 := AffineClosure.positive t5788 l5788
def t5790 := AffineClosure.negative t5788 l5788
def l5790 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5791 := AffineClosure.positive t5790 l5790
def t5792 := AffineClosure.negative t5790 l5790
def l5792 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t5793 := AffineClosure.positive t5792 l5792
def t5794 := AffineClosure.negative t5792 l5792
def l5794 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,-1,1,1,1,-1,1]
def t5795 := AffineClosure.positive t5794 l5794
def t5796 := AffineClosure.negative t5794 l5794
def t5797 := AffineClosure.negative t5781 l5781
def l5797 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t5798 := AffineClosure.positive t5797 l5797
def t5799 := AffineClosure.negative t5797 l5797
def t5800 := AffineClosure.negative t5780 l5780
def l5800 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t5801 := AffineClosure.positive t5800 l5800
def t5802 := AffineClosure.negative t5800 l5800
def l5802 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t5803 := AffineClosure.positive t5802 l5802
def l5803 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t5804 := AffineClosure.positive t5803 l5803
def l5804 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,-1,1,1]
def t5805 := AffineClosure.positive t5804 l5804
def l5805 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t5806 := AffineClosure.positive t5805 l5805
def t5807 := AffineClosure.negative t5805 l5805
def t5808 := AffineClosure.negative t5804 l5804
def t5809 := AffineClosure.negative t5803 l5803
def l5809 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,-1]
def t5810 := AffineClosure.positive t5809 l5809
def t5811 := AffineClosure.negative t5809 l5809
def l5811 : Linear 13 := ![-1,-1,1,1,1,-1,-1,-1,1,-1,1,1,-1]
def t5812 := AffineClosure.positive t5811 l5811
def t5813 := AffineClosure.negative t5811 l5811
def t5814 := AffineClosure.negative t5802 l5802
def l5814 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5815 := AffineClosure.positive t5814 l5814
def t5816 := AffineClosure.negative t5814 l5814
def l5816 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t5817 := AffineClosure.positive t5816 l5816
def t5818 := AffineClosure.negative t5816 l5816
def t5819 := AffineClosure.negative t5779 l5779
def l5819 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t5820 := AffineClosure.positive t5819 l5819
def l5820 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5821 := AffineClosure.positive t5820 l5820
def t5822 := AffineClosure.negative t5820 l5820
def l5822 : Linear 13 := ![-1,-1,1,-1,1,1,1,1,-1,-1,-1,-1,1]
def t5823 := AffineClosure.positive t5822 l5822
def l5823 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t5824 := AffineClosure.positive t5823 l5823
def t5825 := AffineClosure.negative t5823 l5823
def l5825 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5826 := AffineClosure.positive t5825 l5825
def t5827 := AffineClosure.negative t5825 l5825
def l5827 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t5828 := AffineClosure.positive t5827 l5827
def t5829 := AffineClosure.negative t5827 l5827
def t5830 := AffineClosure.negative t5822 l5822
def l5830 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5831 := AffineClosure.positive t5830 l5830
def t5832 := AffineClosure.negative t5830 l5830
def t5833 := AffineClosure.negative t5819 l5819
def t5834 := AffineClosure.negative t5778 l5778
def l5834 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t5835 := AffineClosure.positive t5834 l5834
def t5836 := AffineClosure.negative t5834 l5834
def l5836 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t5837 := AffineClosure.positive t5836 l5836
def t5838 := AffineClosure.negative t5836 l5836
def l5838 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,1,1,-1]
def t5839 := AffineClosure.positive t5838 l5838
def t5840 := AffineClosure.negative t5838 l5838
def l5840 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,1]
def t5841 := AffineClosure.positive t5840 l5840
def t5842 := AffineClosure.negative t5840 l5840
end W113Vega13.C08

namespace W113Vega13.C08.N5784
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5784.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x22a9539272fa36ec824f0,0x1001200111000,[.raw 2 0x1f7f57f 19 0x136021930012b012a141f0a1e0a1b0a0d4b0f]⟩,⟨2,0xf275a325c86b7599ee06,0x1001100211000,[.raw 2 0x1f5fd7f 31 0x13602492b242a012901280dd623142005e41e141a0a160a1302fc0e0ea117]⟩,⟨2,0xaba0f74b85d1cf5512aa,0x1101001010021,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,0x445091b9e7ec0e572b92,0x2101001010011,[.raw 2 0x377ddf5 8 0x13402012e020a04]⟩,⟨2,0xdd630b701cd6d427b76,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x6edf2dbb7c2c8d026710,0x1000010121100,[.raw 2 0x1ff775f 26 0x13202012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x57ae31c77523ae57c2e0,0x1000010121110,[.raw 2 0x1ff7757 12 0x1340132012706012d020a04]⟩,⟨2,0x143581c528372f761802,0x1001010121010,[.raw 2 0x1f77777 26 0x1330232304b2e192d062b01283c20141f281d0a143c0e01af15]⟩,⟨2,0x1f2c2941a824430ea306,0x2000110101100,[.raw 2 0x3fd775f 8 0x12e020134020a04]⟩,⟨2,0x6f8689fb514139a49718,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x82897019ffea010a05e2,0x1010210101100,[.raw 2 0x1df775f 12 0x12e020a040134012d012706]⟩,⟨2,0x13f2e4216f893fbefafc,0x110011200111,[.raw 2 0x35f5fd5 31 0x492b242a012901280dd623142005e41e141a0a160a1302fc0e0ea117013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5784.length) := [(0xa612bfa567e2e94eb8150,3,13),(0x2509e8b82c1e998a8ae60,3,16),(0x10825701c4f8dbf77f98c,3,21),(0x148791b66725bd930b4d4,3,25),(0x74678c8f04fa7cef6c12,3,40),(0x13a3f3e8db0a31f423b492,3,47),(0x293479db27fda7bc4c5f4,3,52),(0x2417cbbcc2e10fb4d21c8,6,22),(0x6e7ee91140cc991f9fa8,6,24),(0xd60e5ac6709643743f74,6,26),(0x533001f867e086353c6,6,38),(0x923bc81462d4fbe08688,12,22),(0x1210ee9668c1271f99080,13,50),(0x4c49dea24475f1cec094,13,54),(0x129f3c277e0df1784760,14,43),(0x1ae08bdebc89fa13c689a,14,50),(0x19bd346cf5d55c43ceda,14,54),(0x1e975c6fccc7793fe42,15,43),(0x7e5d4a96bb1651608ee0,16,35),(0x103eaabf321dbb13ae56,16,43),(0x17f4c752de7d382c9597a,16,50),(0x7661374bf440c39c8d46,17,50),(0x69c711afad5fedcc4a524,19,35),(0x21a840f928cd652cb870,21,22),(0x249cb838fb260bf7a358,21,29),(0xd37bcb304370c28915e0,21,49),(0x9e8a72b7e1aa45a4f518,21,51),(0x24b1bef610c3645bbc0,22,43),(0x28b61788b047e0766130,22,48),(0x23aa35b08e7c7063c192,22,52),(0x165996fe46ea496839340,22,54),(0x250f797585bb9320c1abc,24,48),(0x4761ff239bd28ba472dc,25,31),(0x229a9a1c1c28d311ac1c4,25,45),(0xf1bc1d29215ad600f25c,25,49),(0x3acbfe10b3fc06ea0e2c,25,53),(0x4370ed9132df20679f7b4,26,35),(0x1d1d4af09ae6aae9f1e7e,26,50),(0x39b769506c8ca02e4dcfc,27,35),(0xa1339513aa6550ebf68,28,43),(0xfb8e392adda84c7ed7fc,29,29),(0x75f92c514002ab3a50e0,29,32),(0x264ab6a17a1048161cff0,29,45),(0x3fc6fbfb6ad2b19fb93d4,30,31),(0x47d01f5d860b9bc64190,30,46),(0x9df9fb766005e2b42204,31,32),(0x168494781b36f6c8aa240,31,35),(0x652e8601b3d6b099c42e,31,43),(0x2d4741b2b4f13a2372652,31,46),(0x2a734513c7d1b6c9ae64,31,48),(0x12c6fa13517158cb574c2,31,53),(0x804b8f664ca828a1c14,32,32),(0x977bac22b596ff4bdf6,32,40),(0x207610df916a6b199d0,32,43),(0x20c810f68ccee6bff0978,32,45),(0x5a422298124cc5792bd50,33,35),(0x22f2a627999dc4748845c,33,47),(0x134024e9d88540cc50268,33,52),(0xd92b592ea542eac84e02,35,38),(0x72a423f06fe3dd944d30,35,41),(0x17a516a6403bd347967c,38,50),(0x30bef254958fb4bb0fa7,39,42),(0xe3efc63d64e558bf28,40,43),(0xd31e6d1073fb7c7ee22,40,46),(0x36816c5558aea29d1f48,40,50),(0x2127c284b00e88f28e6b,40,54),(0x1ad966befb77a796af4,42,43),(0x15f5995c31e9fe915fb,43,43),(0xc1f387b201afc213ca0,43,46),(0x18efb47776127afe0ec0,43,47),(0x40c5cdd6f48db8afe033b,44,48),(0xacf560ef9687d5bf0743,45,45),(0x25905d8f826ad9c221030,46,53),(0x1634d6854262920014d83,47,54),(0x17de4f0a59f885de90eab,48,49),(0x25baf8babea90bb8fedbb,48,51),(0x6bd7193873ea35d9831b,52,52),(0x130f298662bd1f701d606,52,53),(0xc58a8758f2a6797ed527,52,54),(0x92fdfb29c1f61149236e,53,53)]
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
theorem conclusion : AffineWireTree.Solves t5784 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5784

namespace W113Vega13.C08.N5786
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5786
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5786.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,32922,0x1201100111000,[.raw 2 0x1f5f57f 12 0x1370134012e020908013602]⟩,⟨2,0x18cae,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020136020904]⟩,⟨2,60164,0x1000100121100,[.raw 2 0x1fdf75f 12 0x12f0201360133012d020a08]⟩,⟨2,39347,0x1000100120100,[.raw 2 0x1fdf7df 14 0x1300201360133012d020a02030a]⟩,⟨2,0x3dd70,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1300201360209020306]⟩,⟨2,98373,0x1200100111000,[.raw 2 0x1fdf57f 12 0x1370134012e060136020904]⟩,⟨2,0x33417,0x2101001010011,[.raw 2 0x377ddf5 8 0x13402012e020a04]⟩,⟨2,17380,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2afa7,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,37,0x110101020101,[.raw 2 0x35ddfdd 26 0x32304b2e192d062b01283c20141f281d0a143c0e01af15013302]⟩,⟨2,10949,0x1001010121010,[.raw 2 0x1f77777 26 0x1330232304b2e192d062b01283c20141f281d0a143c0e01af15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5786.length) := [(2087,0,0),(2784,0,1),(4757,0,2),(4285,0,3),(4180,0,4),(4365,0,5),(4341,0,6),(2780,0,7),(4378,0,8),(3796,0,9),(3654,0,10),(5142,0,11),(4637,0,12),(2593,1,1),(5749,1,2),(4297,1,3),(2488,1,4),(4088,1,5),(4255,1,6),(2762,1,7),(4091,1,8),(3970,1,9),(3560,1,10),(5040,1,11),(5391,1,12),(2756,2,2),(4087,2,3),(2407,2,4),(3792,2,5),(4072,2,6),(3613,2,7),(3787,2,8),(4219,2,9),(3743,2,10),(3841,2,11),(4586,2,12),(1940,3,3),(4106,3,4),(3884,3,5),(3853,3,6),(3855,3,7),(3881,3,8),(3852,3,9),(3859,3,10),(3866,3,11),(3863,3,12),(0x35d94,3,15),(10823,3,17),(0xe8e7a,3,18),(0x29838,3,32),(0x47110,3,37),(22548,3,38),(0x2b643c,3,45),(0x1b2a4f,3,54),(2869,4,4),(3967,4,5),(4081,4,6),(5154,4,7),(3968,4,8),(4878,4,9),(4640,4,10),(3116,4,11),(4317,4,12),(2028,5,5),(3899,5,6),(4284,5,7),(4051,5,8),(3961,5,9),(4150,5,10),(3651,5,11),(3298,5,12),(1916,6,6),(3861,6,7),(3902,6,8),(0x45e695,6,9),(3851,6,10),(0x19bc6f,6,11),(3692,6,12),(47531,6,38),(0x57296,6,44),(76031,6,45),(0x9de86,6,49),(0x5ef1b,6,51),(0x164654,6,52),(0x1d6da9,6,54),(0x48e3a,6,55),(1477,7,7),(4277,7,8),(3214,7,9),(3702,7,10),(5044,7,11),(3679,7,12),(2027,8,8),(3924,8,9),(4153,8,10),(3660,8,11),(3283,8,12),(2684,9,9),(4300,9,10),(2558,9,11),(4929,9,12),(0x439a33,9,46),(2103,10,10),(3544,10,11),(3763,10,12),(0x3c9ad,10,39),(0x25b82,10,43),(0x1a6336,10,51),(0x149a15,10,53),(2366,11,11),(2747,11,12),(2779,12,12),(0x137b27,12,39),(0xb5532,12,51),(0x105699,13,35),(0xab1f7,17,35),(0x472f4,21,53),(0x359da,22,39),(0xe0cab,23,35),(0xb023f,24,35),(57061,25,52),(0x47876,29,32),(0x188e85,29,39),(0x3576a3,29,45),(0x3cd79,29,46),(0x29891f,29,50),(0x7916c,29,53),(0xe3bac,31,35),(0x132032,33,46),(6643,35,43),(0x347bc1,35,45),(0x2ebfb7,35,46),(0x810e4,35,47),(0x1ed2d9,35,48),(0x36315c,35,50),(0x212227,35,52),(0x14c891,35,53),(0x100637,36,39),(4073,38,43),(0x335c89,39,46),(0x61d42,39,55),(463,40,43),(16394,40,47),(1511,43,43),(30124,43,47),(1104,43,48),(5201,43,50),(4214,43,51),(89014,43,52),(2810,43,55),(0x40dc8,45,45),(0x6a2bf6,45,46),(0x8ca8a,45,47),(14228,46,47),(0xd21f4,46,48),(0x7eddf4,46,50),(0x1f04e1,46,51),(0xb66db,47,50),(0x9564b,47,52),(0xa8124,47,54),(69918,47,55),(0x12c35d,50,55),(0xab23c,51,55),(0x92007,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(131,![38,16,36,0,-40,3,2,-21,3,-35,-18,34,-24]),(517,![15,31,25,0,-3,-13,-3,-14,-13,21,-7,-22,40]),(1710,![4,-23,10,0,1,18,0,-18,18,40,24,-39,-10]),(3254,![23,-8,5,0,-27,10,0,0,10,-17,8,15,-40]),(1966,![25,31,-8,0,-16,-11,0,40,-11,12,8,-28,-2])]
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
theorem conclusion : AffineWireTree.Solves t5786 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5786

namespace W113Vega13.C08.N5787
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5787
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5787.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2245f,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020136020904]⟩,⟨2,0x45298,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x239fd,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1300201360209020306]⟩,⟨2,54569,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x3c327,0x2101001010011,[.raw 2 0x377ddf5 8 0x13402012e020a04]⟩,⟨2,35556,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,21587,0x1101001010021,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,3467,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,6024,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,44388,0x1001120111000,[.raw 2 0x1f5f57f 12 0x133012e012d020a08013602]⟩,⟨2,18254,0x110100111020,[.raw 2 0x35df57f 8 0x135020a04013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5787.length) := [(7412,0,0),(14520,0,1),(14056,0,2),(14209,0,3),(14647,0,4),(13780,0,5),(13634,0,6),(14151,0,7),(13779,0,8),(13812,0,9),(13760,0,10),(14439,0,11),(15368,0,12),(7071,1,1),(14682,1,2),(14285,1,3),(13661,1,4),(14456,1,5),(14400,1,6),(13959,1,7),(14457,1,8),(14344,1,9),(14434,1,10),(14477,1,11),(13842,1,12),(7123,2,2),(14275,2,3),(14313,2,4),(14069,2,5),(14090,2,6),(14247,2,7),(14068,2,8),(13639,2,9),(14256,2,10),(14611,2,11),(14666,2,12),(7126,3,3),(14228,3,4),(14246,3,5),(14244,3,6),(14232,3,7),(14237,3,8),(14238,3,9),(14251,3,10),(0x69778,3,11),(14225,3,12),(0x3783c,3,14),(0x57ae4,3,15),(0xd168c,3,17),(28516,3,19),(10607,3,38),(0x1d15d,3,40),(0x4bb77,3,52),(0x2c30f6,3,54),(7217,4,4),(14307,4,5),(14273,4,6),(14090,4,7),(14307,4,8),(14998,4,9),(13737,4,10),(13662,4,11),(14183,4,12),(7156,5,5),(14306,5,6),(14401,5,7),(14314,5,8),(13907,5,9),(14530,5,10),(14407,5,11),(14018,5,12),(7288,6,6),(14503,6,7),(14315,6,8),(0x708085,6,9),(14414,6,10),(14176,6,11),(14086,6,12),(0x36cd9,6,14),(0x9566f,6,22),(0x1853cb,6,45),(0x4dfda,6,49),(7194,7,7),(14418,7,8),(14686,7,9),(14541,7,10),(13964,7,11),(13751,7,12),(7147,8,8),(13932,8,9),(14529,8,10),(14421,8,11),(14043,8,12),(7320,9,9),(14018,9,10),(13688,9,11),(14855,9,12),(0x1cfcdb,9,29),(0x1c81d,9,43),(7565,10,10),(14447,10,11),(13506,10,12),(0x30a5a,10,22),(0x170bb7,10,39),(61189,10,43),(0x48d555,10,50),(0x202d84,10,53),(0x14d080,10,55),(7464,11,11),(13967,11,12),(0x78e79d,11,35),(7348,12,12),(0x3ad3ad,12,50),(0x28f726,12,53),(0x5eb5d,12,54),(0x2b888b,12,55),(0x2d9e4,16,55),(43941,17,35),(75097,22,36),(0x2338b,22,39),(73508,22,51),(0x2757c,23,35),(0x2cfae,24,35),(0x3dd55,24,46),(0x976c0,25,35),(0x28c78,26,46),(0x120e8d,27,46),(0x30e57,28,46),(0x5993a,29,32),(0x400ec,29,45),(0x620a1,29,49),(0xb7063,31,35),(6841,32,40),(0x7d900,32,45),(0xc95ff,32,46),(89354,35,38),(1165,35,44),(0x1e4e81,35,45),(0x272eb5,35,50),(0x12ccd4,35,52),(0xa31e4,35,53),(0x201006,35,55),(0x14a0a4,36,53),(0x236dfe,36,54),(28961,39,46),(1881,40,43),(21833,40,47),(36091,43,44),(47858,43,45),(43282,43,46),(23643,43,47),(14009,43,48),(0x1ec41,44,46),(0x5a545,45,47),(0x7ad5d,46,49),(0xa7008,46,50),(0x25f665,46,51),(0x2a2ed,47,48),(0x17c7c6,47,50),(0x2f80c,48,51),(0xd36cd,52,54),(0x47a2f,52,55),(0x38c81,53,55),(0x7eaef,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(442,![30,17,21,0,-25,-3,-18,-21,-3,-38,-2,40,11]),(660,![39,-34,34,0,-35,18,12,-24,18,40,-4,-11,-39]),(655,![19,-22,-20,0,19,6,-40,2,6,-12,19,-5,-17]),(225,![34,-10,0,0,22,-17,-14,-12,-17,19,-39,-17,40]),(2466,![16,19,11,0,-26,-14,-15,27,-14,17,40,-23,18])]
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
theorem conclusion : AffineWireTree.Solves t5787 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5787

namespace W113Vega13.C08.N5789
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5789
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5789.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x941f2ec251b88906b3e,0x1101001010021,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,0x4e459983ead79fed28e,0x2101001010011,[.raw 2 0x377ddf5 8 0x13402012e020a04]⟩,⟨2,0x52a72a3c11d64cb8396,0x1001000111002,[.raw 2 0x1f7f57f 19 0x136021930012b012a141f0a1e0a1b0a0d4b0f]⟩,⟨2,0x5ababd68f46d12ef74,0x1101001020011,[.raw 2 0x177dff5 11 0x13402012b192701261907]⟩,⟨2,0x51609d4db57ed67cd1a,0x1001000211001,[.raw 2 0x1f7fd7d 19 0x136020530052e0a23041e021d021b020d0a0f]⟩,⟨2,0x16a6caecd8885ece89a,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x121035bd95d8342c562,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x5f92129873effe635b6,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x1195208da3968260a3e,0x1001010121010,[.raw 2 0x1f77777 30 0x133024b354b304b2d062b012a0a213c201e1f1e1d14100a0f1e0e01fa19]⟩,⟨2,0x8a99e42f0e642c7856,0x1000010121110,[.raw 2 0x1ff7757 12 0x1340132012706012d020a04]⟩,⟨2,0x4463af2a9006ab4e1e2,0x1000010121100,[.raw 2 0x1ff775f 26 0x13202012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5789.length) := [(0x1929694ab9d65dddc14,3,40),(0x4595905a746b1df1260c,6,49),(0x673bb8c020f4434ac8,9,21),(0x3602bd3d91a5c0b7435c,9,25),(0x186d163728bba80db24,10,16),(0x565f895d410393a8a38,11,25),(0x3a827ef3a9e964a593e,11,43),(0x2f9cb06ad5bf75ec5a8,13,14),(0xd542429c9625302fc,13,33),(0xcaf3bf9dd52a101189c,13,54),(0x3a424c73fbb387e934,14,25),(0x636669e241fb9cf937c,14,30),(0x75a269bbd80901d53c,14,32),(0xd32b28f67c9b17ffd0,14,33),(0x8a1703c8e1ba0396124,14,39),(0xe6d6146670d868cbfe,14,43),(0xb4fffee850f1e144ffa,14,48),(0xe802418b5c9041155b4,14,50),(0x47188e634272d5bb2ac,14,51),(0x11464eac4033ea54ed8,16,16),(0x1c26f152e80fb285288,16,33),(0x81d48e400d175682790,16,50),(0x3e3df93ebba54505aa0,20,20),(0x1166bdd34dc418dbf924,20,46),(0x3b24c9a2411886579f8,20,48),(0x1da604a630d417fbc554,20,54),(0x9abaa6a6c1b8435fae0,21,54),(0x188402390cf8a640a14,22,32),(0x4445d9c422fc491b0cc,22,48),(0xb1e569a0bb4eb6e61e2,22,53),(0x17d916cbc00cd0a9d42,24,46),(0x4a669c79ffff4c5ecd2,24,48),(0x53435a33cbf9ccde3a8,24,53),(0x281395852b780309e8c,25,44),(0x33724abe4ed3203391e,25,45),(0x1ef939930c23f5cd78a,25,52),(0x44df4d02e2fa3596178,26,32),(0x75260228cb5b07d3024,26,46),(0x12cc91c37de1f7fdd64a,26,52),(0x46f66b316a2db3a0c6a,27,48),(0xb9b3e039cddc392d26a,27,53),(0xabe2ef82a500f6d2ef4,29,29),(0x4020f281c33bbfee668,29,32),(0x4856f85f1d521ad1918,29,48),(0x158d69b631164ce4ca54,29,53),(0x12ebbcbed24db9858984,29,54),(0x1c9fe0cfb78939d79f6,30,44),(0x6c5df3d25b7dc6e297a,30,51),(0x4f33a3425b082af580c,30,52),(0x2f0cd7b7ead6a46e614,31,50),(0x26f6bb73027478ebb3c,32,33),(0x65284c43384b636672,32,43),(0xd8052c8415f4fef08e2,32,44),(0xa03cef57d57889a4dac,32,45),(0x5f253f452c390faa01e,32,54),(0x45bd5d2810fb3a7ce8,33,38),(0x4bec021cab54b29fa,33,40),(0x5fa40ef2d0e442b45da,33,52),(0x1b3196a0a3a57478938,33,53),(0x43bd2d6a2dfb7ea1de8,33,54),(0xf9a962239b25b83af0,35,38),(0x25a7c7184b60abe60600,35,44),(0xbd7b1a772c3c6f37de6,35,51),(0x2fc19718cf7148e04,38,43),(0x112b33712e4d724dcb4,38,48),(0x24c1280c3b7df143674,40,50),(0x78fc4be1eb7e5546d4,40,54),(0x4dd2d8875eb52c762d,41,54),(0x7fcdaeaa8d5c9abe52,43,45),(0x35116b3224efc62c0d8,43,46),(0x10fd386ae947ca86810,43,50),(0x1bd92d982d3a1dd5c66,43,52),(0x458e27ed1a0fdc23c78,43,54),(0x90a521170e799671cd2,45,45),(0x27bb5f226873609d6ca,46,49),(0x11ed3d285c4842174e54,46,51),(0x1776924216d06ac77b27,47,54),(0x1874ea7fdb8025a3fea3,49,53),(0x19a58a05117f02f46a01,50,50)]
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
theorem conclusion : AffineWireTree.Solves t5789 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5789

namespace W113Vega13.C08.N5791
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5791
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5791.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x36e72c4765ff64fee10,0x1001200111000,[.raw 2 0x1f7f57f 24 0x1370203c236122b172a05290526322101e61f321a088111]⟩,⟨2,0x13e697ac49ce88d50df2,0x1001100211000,[.raw 2 0x1f5fd7f 31 0x13702492b252a01280dd623142005e41e141a0a160a1302f20e0a0d0ea117]⟩,⟨2,0xc6762313bcffa1059b6,0x1101001010021,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,0x330d03d368f7e7af7da,0x2101001010011,[.raw 2 0x377ddf5 8 0x13402012e020a04]⟩,⟨2,0x182e7f803bd0831fae2,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0xcd3652ef61b27002696,0x1001200110001,[.raw 2 0x1f7f5fd 13 0x1937012b012a19070136020304]⟩,⟨2,0x19a62963198a7196620,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xd91dfbc284b6058b42,0x1000010121110,[.raw 2 0x1ff7757 10 0x132020104012d020a04]⟩,⟨2,0xde026b07a9d89b7294,0x1001010121010,[.raw 2 0x1f77777 30 0x133024b354b304b2d062b012a0a213c201e1f1e1d14100a0f1e0e01fa19]⟩,⟨2,0x47bab6a983dd799abe0,0x1000010121100,[.raw 2 0x1ff775f 26 0x13202012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x152c04149aba9191538,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013402]⟩,⟨2,0x3b26e0cdfa9840805b4,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x2fcbca4ae4b112562b2,0x1010210101100,[.raw 2 0x1df775f 10 0x12e020a04012d020104]⟩,⟨2,0x2ac5da637353e37b600,0x1010010121110,[.raw 2 0x1df7757 10 0x132020a020106012d02]⟩,⟨2,0x8b90db4df4ff1e601a,0x110011200111,[.raw 2 0x35f5fd5 31 0x492b252a01280dd623142005e41e141a0a160a1302f20e0a0d0ea117013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5791.length) := [(0x1e66e897fe010180bc8,3,16),(0x8bcfb1ddef3f1c4ae08,3,32),(0x1905c4c1ef0c97eed83c,3,33),(0x61bdeed03eea565eaa2,3,41),(0x4b64f9f43e852eefa0c,9,21),(0x469410fed446ac4ae14,11,25),(0x2a89cfae1bfba74b2df0,12,22),(0x52a724c7a7e6c946a8,13,32),(0x88c0115a6e9f4c1e78,13,33),(0xfcf6d17ba9f2346204,13,35),(0x1c83675d0768fb43236,13,50),(0x3d09098a948f0fcaf46,13,52),(0x29d919a2fce645cf2a0,14,32),(0x4d6598aff10882ab41c,14,43),(0x5d8fc03c535a6eb9504,15,50),(0xe1d9cffc40e2275604,16,16),(0xcbd91bf27f082fa388,16,33),(0x1786b054f16ce418f5c,16,35),(0x1077e1d50f65d2de45a,16,43),(0x1fe30c9c31042f60b868,16,50),(0xbc3582a78b6720c7ae,16,52),(0x53add2af01a358d8484,17,52),(0x59045187791bd4aad8,18,43),(0x8a668d0a84c7ffb3428,19,35),(0x3f2e95c8311eb7da4a8,21,29),(0x2f0d60a9e2d9c831eb8,21,51),(0xbc3582a78b6720c7ae,21,55),(0x20cc2f682342c3c2b0c,22,22),(0xb1b946299c646dc2d32,22,48),(0xc00b8f22ab90f0d5a48,22,52),(0x19bb50dce80f197b4cca,22,53),(0x61ca1677f7a147c0f4a,22,55),(0x184f6ad5a36489928a7c,24,35),(0xeac44aa5eeb80483004,24,48),(0x1842e5d798f84b39bd6e,25,45),(0x1ed326a1839d52cd43ee,25,49),(0x5445bd0effd7ac466ccc,26,35),(0x9cbdcc3f1f7973f42f0,26,48),(0x95f503709a311b84860,26,52),(0x6ea9de00938a9d835e2,27,48),(0x14372fc72a5d245e914,27,54),(0x83081b5a7955eccb068,29,29),(0x50053e347c9276bae80,29,32),(0xd8d4c666ac901a340c,29,42),(0xee8d230e07244b52b42,29,53),(0x1720adb8942add1eb204,30,31),(0xa7ccea6b6ec6def17dc,30,54),(0x82a7b9269a39cedd804,31,39),(0x3bbd82e881cdbdc6f9e,31,43),(0x17af2aaeab71686eae18,31,50),(0x6dc79ebfd69339ced74,32,33),(0x126255ea0454845c66,32,38),(0x2e3ae6f7ab1993cada,32,43),(0x268ca4c9d87134d1075a,32,45),(0x7d3d18c230b8a6bdbc6,32,52),(0x4a9fa7234c3d4143a60,32,55),(0x379ab461e786b8fb403c,33,35),(0x45249bbe39f7e1ec74,33,43),(0x177518007a3c577af672,33,50),(0x80534160ee6b89a1f50,33,51),(0x78e6574dd4abcfa912e,35,38),(0x60bfafa0bf933c40c0e,35,41),(0x24157d47ffa01bd3090,35,42),(0x28066122e7ec2f0911d,38,50),(0xff2942cdaf2f3c4cd,40,43),(0x43f175be4f1304bf43,40,47),(0x19f45221e0a28f2a695,40,50),(0x41a95899cf3ab7552a,42,45),(0x34773545ca1ede3234,43,43),(0x3298d35af31896885db,43,45),(0x550c37019677bba272,43,47),(0x1cbbbc51978f3311d79,43,52),(0xc57c85b69baee483ca4,43,55),(0xb428d46075dad318d68,44,48),(0x5ed34375ac1e15fb2dc,48,49),(0x4869e243345e7f5817b5,49,53),(0x1da1b990159e44064fc7,52,52)]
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
theorem conclusion : AffineWireTree.Solves t5791 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5791

namespace W113Vega13.C08.N5793
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5793
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5793.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x11c1ae70dcc39ea4e3f2a44,0x1101001010021,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,0xf57eb36177ccbdd7f00f2e,0x2001001010011,[.raw 2 0x3f7ddf5 10 0x13802012e020b020a06]⟩,⟨2,0x110509e34713c4c43779ab8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020137020904]⟩,⟨2,0x80be229d3f459fb0f65c7e,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1300201370209020306]⟩,⟨2,0x186d5a350ad8bbdcd37bcbe,0x101201010001,[.raw 2 0x377ddfd 32 0x12d0201af384b351932642f0129042801fa270a210a1f0a1514146e10039019]⟩,⟨2,0x227de80178c854743e2482,0x101201011001,[.raw 2 0x377dd7d 16 0x12d02030401380136012e0222020a0a]⟩,⟨2,0x69d5295dc2b0b0ae130842,0x1000010101112,[.raw 2 0x1ff7757 16 0x1380137012e022202030a012d020a04]⟩,⟨2,0x143d5b6a1112f770beb53a4,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x44341a4ce6b827711f3044,0x111201011001,[.raw 2 0x357dd7d 16 0x12d020a02030601380136012e022208]⟩,⟨2,0x2ac95c3042be9a69fb40f2,0x1000010121110,[.raw 2 0x1ff7757 12 0x1370133012f06012d020a04]⟩,⟨2,0x1582a535fc792fabd0ea1c0,0x1001102111000,[.raw 2 0x1f5f57f 12 0x138012e012c020a08013702]⟩,⟨2,0x13e42e89624d2c379abf452,0x1010010101112,[.raw 2 0x1df7757 34 0x1c838323701962e072b0228192701fa231420321f5a16501001c80a02de19012d02]⟩,⟨2,0x6af274a3252e7c9f1f69b0,0x111101011002,[.raw 2 0x355dd7f 16 0x12d020a02030601380137012e022208]⟩,⟨2,0x72a4dcaa4148286e6ddb98,0x1100010121100,[.raw 2 0x17f775f 28 0x132020b047d383235192e012b01287d270a20461d0a1c0a1801af15]⟩,⟨2,0x832b4299a352c16eaf086a,0x1001120111000,[.raw 2 0x1f5f57f 12 0x133012e012d020a08013702]⟩,⟨2,0x66a20637047ddd0c6ba754,0x1000010200111,[.raw 2 0x1ff7fd5 14 0x1380137012e022208012c020a04]⟩,⟨2,0xf57c331d1b817c9594e442,0x1010010200111,[.raw 2 0x1df7fd5 14 0x1380137012e0222020a0a012c02]⟩,⟨2,0x7a5ac0cd2f8f8b6a04bda8,0x1001001010012,[.raw 2 0x1f7ddf7 16 0x138020137012e012d0222020a02030c]⟩,⟨2,0x68d4c9a58bc54632d3957a,0x1000010100112,[.raw 2 0x1ff77d7 16 0x1380137012e022208012d020a020306]⟩,⟨2,0x2c9f57593d727a1bcd3770,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x303b7436e226fbdfdc2238,0x2000110101100,[.raw 2 0x3fd775f 8 0x12e020134020a04]⟩,⟨2,0x15ab6c1d364ddef84f676e8,0x1001001210001,[.raw 2 0x1f7ddfd 16 0x138012e012d0223020a0a0127020b04]⟩,⟨2,0x7803a09f65e6d7cc43455c,0x1001002110001,[.raw 2 0x1f7f5fd 16 0x138012e012d0223020a0a0136020304]⟩,⟨2,0xe3360347f198f014e9964,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013402]⟩,⟨2,0xdc8f8ff89331fea1d2c51c,0x1010012000111,[.raw 2 0x1df7fd5 12 0x1380137012e020a08012c02]⟩,⟨2,0x10295489af4deea7aa56d6,0x1001010121010,[.raw 2 0x1f77777 30 0x133024b354b304b2d062b012a0a213c201e1f1e1d14100a0f1e0e01fa19]⟩,⟨2,0x5190d63103650c45b3ebb2,0x1000010211100,[.raw 2 0x1ff7d5f 15 0x132020f2e1423081d020e0a03050b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5793.length) := [(0x19346f5909a75a1d2957c6c,3,40),(0x616d1f76e1a28cb4320c74,13,14),(0x8b12fb00426f0437230b78,13,22),(0x5054e828055111b9d46170,13,33),(0x19418a31d97f69340bcf02c,14,14),(0x5c9f7509d68912951fcc00,14,16),(0x57aa76bb1ef9623a1e806e,14,43),(0x4ec6cec8c6e7f71384f7086,15,50),(0x4a06aea69b9555ab9cd0c2c,16,16),(0x633a74d329078d87d4e1fa,16,43),(0x429c9ef4c38b48590b52e7c,16,50),(0xbd5070fc1137989e7661a0,17,35),(0x19ee17b173501c4cc56aee2,17,50),(0xab07de5aca8753e79267b4,17,52),(0x2946845c51b526479a20d46,17,56),(0x297de9c5aef78663e58d32,18,43),(0xbde93283005b8f492d5b18,18,50),(0xa9e5cbe63c16a163660e42,18,51),(0x712e656a357e3e0cd2d170,18,52),(0x15b21f8099e974c01ba894,20,21),(0xf83c2bcd3425c5452724a4,21,22),(0x6b5acc9d9c24b7f75817a4,22,22),(0x11daa2c72865fa040e205ee,22,50),(0x23b97e6b4323ca4aa2946e4,23,35),(0xe6b767d67d3ac9384f3c6,23,44),(0xd6b5993b38496feeb02f48,24,32),(0x6414dd607600a504f7e9948,26,50),(0x2f53bdf2f7b02a4cede3ae,26,53),(0x93ff66befef4604a5de2f7c,26,56),(0x2baf5ba73c2b75363947796,27,53),(0x3f0f3afaeee670613b689f0,27,54),(0x4fffb591d4850bb4ae9f10,28,56),(0x323144c9e189625471de08,29,29),(0x1f0b26a8763752bf459af8,29,40),(0x16f538ac2d9a2202cdbb332,31,55),(0x5314b7fc87b3fb1e7fe74,32,40),(0x14b7ed5e1b1aa61bbd486a8,32,45),(0x20010ba7c646076e282d54,33,35),(0x62f08b38d34654427f7818,33,51),(0x91398786b3d2c7518d518,33,56),(0x12796abc6ef655a0fb73190,35,38),(0x14efe2cdf444801c2d3e2a8,35,42),(0x36fe15cdb5d3d9cee8ca84,38,39),(0x81df761bdc4fbb22159a03,38,44),(0x10012f3875c1386f9ead20f,38,46),(0x2c873666f8229fdb1fdd8,38,53),(0x6bffa4f0f0092dcfbf52fa,38,56),(0x58aabfbf274b199889bbf,39,40),(0xd009c38633f5070341474,40,43),(0x70385a3cce361d81ee187,40,44),(0x1ccd82479f6409c1566e90,40,49),(0x3309fbc7301cc9d2816585,40,51),(0xe2ac7acfcec49730c36268,41,45),(0x4eecee8a8c9842f1ae500c,41,46),(0x3bbf6ac591317b4ab24153,41,53),(0x4085ccfc1ce75a9dfdc31c,41,56),(0xe6c4c262de88dd4ec7f47,42,50),(0xa1afa56acc76ba704f0ea5,42,51),(0xa3368f5a37f69fa5f4d8f,42,56),(0xb1a356082fa16d7bb4b7,43,43),(0x1cff0128b925ce0631fe81,43,45),(0x6d1d46b1820d024f2ad29,43,46),(0xa32b122d3264b57e8ace5,43,47),(0x2bda82a2622bc565691084,43,48),(0x4d4565bd3390d65f48e883,43,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5793 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5793

namespace W113Vega13.C08.N5795
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5795
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5795.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xfbc12248f0146aa4,0x1001100111002,[.raw 2 0x1f5f57f 27 0x143914343c2e0f2d052c012b1e23101d0a16021246032d17013702]⟩,⟨2,0xd08c3237a9d389848,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013702]⟩,⟨2,0x3d86b81c4aab0a0300,0x2101001010011,[.raw 2 0x377ddf5 8 0x13402012e020a04]⟩,⟨2,0x5fc02e7ae8381a948,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13402013802]⟩,⟨2,0x2d1a81b830eb90bb0c,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1300201370209020306]⟩,⟨2,0x2553e36be38be94cd8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020137020904]⟩,⟨2,0x17aca675224fd54c00,0x1001100110002,[.raw 2 0x1f5f5ff 25 0x19391434412e192d012b2823101d0a16021332130137020304]⟩,⟨2,0x12e9b60dca5658da0,0x2101001011011,[.raw 2 0x377dd75 12 0x13402030401390137012e06]⟩,⟨2,0x680630b12a802803c,0x1001200110001,[.raw 2 0x1f7f5fd 25 0x19391434412e192d012b2823101d0a16021332130136020304]⟩,⟨2,0x288b74b712a995010,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x350a31a9c7494cff74,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x1a78464d87b7c724e0,0x1001020111010,[.raw 2 0x1f7f577 15 0x13302013801370135012d0224020b]⟩,⟨2,0xde718c9f2360c5738,0x1001010121010,[.raw 2 0x1f77777 30 0x133024b354b304b2d062b012a0a213c201e1f1e1d14100a0f1e0e01fa19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5795.length) := [(0xbd211c89e75f78840,3,15),(0x61c43e700f052e0bd8,3,17),(0x407b9f359a9ca25b08,3,38),(0x741f5db62fa9b1c8,3,42),(0x55c3d6cce41ad1e424,3,43),(0x4c15a8c5a77bf2e188,6,45),(0xdbd1c7ce630d106cec,6,49),(0x9fcba6f8af8ffa4e30,9,25),(0x15dd1062a14b73ab6ec,9,53),(0x10abfe81bee0bccb00,11,43),(0xad18db589f193c1aec,12,51),(0xb759de2b9d4a16e948,13,35),(0x2288a9d4b3f1db3a70,13,51),(0x457e2c5517618c635c,14,47),(0x281a1aa01e815845e8,15,35),(0x140d0d500f40ac22f4,16,52),(0x136d0228920b56b1e88,17,35),(0x1bcb6f9d0b7dabeb8c,17,47),(0xaf7f24b30e047f1278,18,35),(0x497ff979d1a92d7550,20,29),(0xf4e28bbcf02208308,22,22),(0x4657885ce46eb5cb08,22,29),(0x2a901fb9c2feca0954,22,52),(0x6a3ab594843c8e23e4,22,53),(0xd04316395434af0c8,24,29),(0x61a34b3bc52768e750,24,35),(0x37fb7c771660094be0,24,46),(0xd18ad927d35ccb95c,24,57),(0x1629d964b852329500,25,49),(0x72f627ffb9eb68e1c,25,51),(0x5d40c5ee945b8c5388,26,35),(0x126b54048ab01612e18,26,46),(0xe5d064813107fdd688,27,35),(0xcaf518dce22c2665a0,27,46),(0x2a39e138f8be3e9013c,29,45),(0x221e83ec4c57a6855c,29,48),(0x1b386421ec054de2b4,29,53),(0x556f2e2ffbb246e7c4,29,57),(0x28928599515b037f6,32,43),(0x8c2a78d30aa2836cb0,32,45),(0x54a19069348eebb60,35,40),(0x58b93e8f873357aa4,35,41),(0xf462e9236a983b936,35,43),(0x473a47e95199816330c,35,45),(0x144ecee9f77a6526f3c,36,50),(0x8ac771412a94d86d50,36,51),(0x5f9730437f9317520,36,56),(0x3d8954fbd94bbe4d8,38,47),(0x122dd4b5fe8f0119b1e,39,57),(0x3457ba94f0710592,40,43),(0x3b059bc8176d81bb,43,43),(0x36a7d6a5e44b10015,43,45),(0x197692d7d235376093,43,46),(0x565ccd1a24c847bc1,43,47),(0x58eaf41b707d2db27,43,50),(0xd518a02a2ce9f8d8,43,53),(0x31e91ee24c299ca22,43,56),(0xf23cf524e4cbe9be3,43,57),(0x4e48f5c11890218580,44,45),(0x234a2567a1953beb372,44,46),(0x8ae1525a575ee7392e,44,57),(0x126760a0018b75f0ff6,45,45),(0x17440e98d7b8e726f50,45,47),(0x115a892d89cfb184058,45,53),(0x16094190f560470436,45,57),(0x54f6b725299da4fb2,46,49),(0x93652a565668724b96,46,56),(0x51514edf37eff6340,48,52),(0x3220a1482621ae5762,48,53),(0xe848efeb709996e742,48,57),(0xb316b9e7ab81d288ac,49,57),(0x19f93a4c6b17481c02a,50,52),(0x22a57f393cf23a5a34a,50,57),(0x202a2b083114e5f41c,51,53),(0x74020f61fa5cb9948c,51,57),(0x12ffe7a068a0871679e,52,52),(0xa3e8d02e334b2fdcee,52,55)]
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
theorem conclusion : AffineWireTree.Solves t5795 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5795

namespace W113Vega13.C08.N5796
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5796
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5796.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x37f168c0db128f58,0x1101001010021,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,0x1c37b0895a3300eb8,0x2101001010011,[.raw 2 0x377ddf5 8 0x13402012e020a04]⟩,⟨2,0x40903f8d09057d4,0x1000100110200,[.raw 2 0x1fdf5ff 25 0x130020a390538053505330220041d0216020e0a090a030f15]⟩,⟨2,0x12348f10043e40308,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020137020904]⟩,⟨2,0x742bf413de75fd9c,0x1000100120100,[.raw 2 0x1fdf7df 27 0x130024b39323832356433012b01281420321d0a16140d64037d17]⟩,⟨2,0x3d102abe5c30c9c8,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0xef4b69397825bf10,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0xc00ea28e54ea127c,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013702]⟩,⟨2,0x939bde2926cae27c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x24b14c9b14f2c3298,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x270c91c516a8de0,0x1001120111000,[.raw 2 0x1f5f57f 12 0x133012e012d020a08013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5796.length) := [(0x35ca72207625c4238,3,22),(0x9fa1241d69b0518a0,3,26),(0x11659380d9dfe6200,3,38),(0x6f3f388dab50c150,3,40),(0x70fa241b8ad81460,3,42),(0x7c14af6b5ab5902c,3,43),(0x14f09d3fc3b75d518,6,22),(0x2dd38e8dd50745cdc,6,49),(0x5fb43eecc5f52b980,9,25),(0xbcad49f401b40498,11,43),(0x3fee66939a89cade0,13,35),(0xdb178a6b27e32280,14,35),(0xb38ec91c78c82fbc,14,52),(0xeac45e4703f61e38,15,47),(0x2452fb4ce246a4438,17,35),(0x244dbc463584df40c,17,47),(0xf6776a1bebf0a174,17,53),(0x612f0cf939301e2a8,18,35),(0x27cfcb0b05c6e2a24,18,57),(0x96c97f325c45d364,20,29),(0x161e4eeba6c79ca54,20,39),(0x11890e88bbc98b18,21,22),(0x5b33a807023ad03d4,22,29),(0x261ca5352f2b1e2b8,22,36),(0x3d27e4d8c0141f224,22,53),(0xb749daf4dfb26d48,24,29),(0xc6a74ac2c89a4746c,24,35),(0x56fa27ef6922f1984,24,46),(0x22a5ea1763e762736,24,47),(0x2a99c1e2bd9954780,24,53),(0x1c0c9915b5eaf204,25,45),(0x2626da48bd15ba594,26,35),(0x1d7daca13a4012580,26,46),(0x30c6c0e7e6186a65a,26,47),(0x69fb8b68824bf68d4,27,46),(0x8dcac02a46690a1c,28,39),(0xf98e755f35d367d2,28,47),(0x42b782f60ad5896b8,29,32),(0x4edcbdf4ee0f03c10,29,39),(0x5171ca0059551c30e,29,44),(0x145b71cdf235992e52,29,45),(0xe31508daa7eb0248,29,46),(0x31361031efbfdbaee,29,48),(0x4a5d9dbdff474b86c,29,53),(0xb378aca5999c2d8c,30,57),(0x5c08f8cc133806c3c,31,35),(0x1e86b6c6298000f98,31,57),(0x524909adfd44688,32,43),(0x140f8945f31f6e9ec,32,45),(0x2dfad6b7f6d6b285c,32,57),(0x19c22863b2077d674,33,35),(0xafc6b747171c7f00,33,57),(0xb1c8e1eb614c65b6,35,38),(0x1b1a894d5acedf354,35,42),(0xaa448c00938eefb4,35,43),(0x87fb7844fa4373e3c,36,56),(0x6de91c5c5d6bf148,38,46),(0x3cb58c8bc6d08ad8,38,47),(0x2e6da04633f6972,40,43),(0x715ff100f8e6432e,40,50),(0x24538190cd3b2fc,40,57),(0x1ff585b95b97ec12,41,57),(0x3cdb7286f6977d97,42,47),(0x6491020e75f64188,42,57),(0x1d57888112d946f4,43,44),(0x829f223c5693a86,43,45),(0x76dbc8e89019f426,43,46),(0x64709940611cae6b,43,47),(0x1860e2682b9b38f6,43,52),(0x5c1c5eb65c6de7066,44,44),(0x9140b471ec05f23c,44,45),(0x8f0569db3ce7edc62,45,53),(0x1d3f9d9443f24816,47,56),(0x387fde5d39af46be0,49,53),(0x4607406f9c4ae5284,52,52),(0x3078000370d8a0cfe,52,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5796 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5796

namespace W113Vega13.C08.N5798
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5798
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5798.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1448fb94c46ab1e3292fa,0x1002010101110,[.raw 2 0x1ff7757 8 0x13502012d020a04]⟩,⟨2,0xc790bf3b312ff1ad3450,0x1001010101210,[.raw 2 0x1f77777 34 0x1350201963402ac3001962d0d2b012a06280126462178203c1f3c1d01b40e04f119]⟩,⟨2,0x426e25ec0b36720bf916,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0xacad2624c50edb7b4c2,0x1000100110200,[.raw 2 0x1fdf5ff 23 0x13002053505340532052d0a23021f041d040e14030a13]⟩,⟨2,0x35ea65572a94324ebed4,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12f02053505340532052d0a23021f041d040e0a11]⟩,⟨2,0x286c7dd65f93dbfb036c,0x1000100120100,[.raw 2 0x1fdf7df 25 0x13002053405330532052d0a23021f041d020e020d14030a15]⟩,⟨2,0xdca5b9af1f764741816,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12f02053405330532052d0a23021f041d020e020d0a13]⟩,⟨2,0x13e31204307ea9db6a586,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x4fdaf971bcdffee3b4e,0x1000120101100,[.raw 2 0x1fdf75f 23 0x12e02053405330532052d0a23021f041d020e020d0a13]⟩,⟨2,0xcb4331611a5b21064f40,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x12e02012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0x1e24545eacf9baef280a,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2298ef1b8149818244e0,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013402]⟩,⟨2,0x2b5a155013d8e6e7a19a,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x66e2459f42e9357cb8cc,0x110101010201,[.raw 2 0x35dddfd 34 0x1963402ac3001962d0d2b012a06280126462178203c1f3c1d01b40e04f119013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5798.length) := [(0xb0256980812748dc9c9e,3,40),(0x53c749358e8d5058fb78,3,42),(0x5327a56741129e636f18,6,38),(0x3e7ce603f663265404a,6,40),(0x5327a56741129e636f18,6,43),(0xd04afeb7dff52a6d64c,11,19),(0xecde2246d154487dba2,12,43),(0x817a86f45c8678e2d9d4,13,14),(0xca4353c0bf06c5ab467e,13,50),(0x1c216be7a1c6677d1ca74,14,16),(0xccbb282c72ced98b9dd4,14,18),(0xbcf994c9ec8539198514,14,22),(0x1c9e65b3a9b32dc9c4b08,14,25),(0x11b5e72fac346b47ac104,14,33),(0x138707e13cfefbfa4172,15,46),(0x29a89957f9976ee2adc,16,31),(0x2026b5c1c4e8e0b6f9bfc,16,50),(0x82274e3607e577cebc0,17,19),(0x16769daf2f7a60d7858c,17,35),(0x2e2b2ed58cb8dc7b4308,18,18),(0x126ef32967b3629d9f20,18,31),(0x90f9b83905ef98df2dac,18,32),(0x385128038c5360ab378c,18,33),(0x1c2c79274a9567d5a18a,18,43),(0x4a7df94c5332d74647e8,19,45),(0xa0d27e2e98d69427d8cc,19,47),(0x2a0d150e6b633aa9c42e,19,53),(0x1559bccbac8ed1ac188c,20,32),(0x9b7932dc2173025443d0,20,48),(0x1ca57d31a67fe7c55868,22,31),(0x17dbc892f9767ac037934,22,46),(0x7cf9cc07ecc64ca8094,23,32),(0xf9f3980fd98c9950128,24,25),(0x1dae9577635015cbc27b4,24,35),(0x518c106038d21e9ea4a4,24,51),(0x21f8c88f3d917c4bd8a,25,38),(0x2e7829c33ba550c30cc,25,43),(0x68257f5beffa9536b26,25,45),(0xd90aec388cde68ad93fa,26,46),(0x778fbb02d7d738b8d02e,26,48),(0x14fb7767d1e815377c150,26,53),(0x1213a704e219351e60ca0,27,35),(0x602d3d901906462bb6da,28,46),(0x37ff1af44af105d33fb0,28,48),(0x26888ee2db0063af41410,29,29),(0xfacdc085f69938f1ac48,29,32),(0x5a420f2e2c0406d773e,29,42),(0x1c2e137297336f1762c20,29,52),(0x333f6aa9909928eda3b8,30,45),(0xc0c7e69b7e6f8518d548,30,46),(0x14d2bcd2fc113a305e09e,30,47),(0xa28c5c654d817a478080,31,31),(0x12d8403e3ed5dc46d3568,31,32),(0x17ed13dd43da01d46c7c,32,33),(0x20ac23e7c0a614b9d68,32,40),(0x7b8048c1e8c4ae91c8c,32,41),(0xe00c7b59c38d96f6000,32,42),(0x2d1362d2a6cbcb79326f4,33,35),(0x2346578d2ad31011f024,33,47),(0xf6d8c9a3edf08ad5e66a,33,48),(0x4aadc02822ac52252b8fa,33,50),(0xeb6fd04e13f3c1ac24f0,35,38),(0xb927b386b7e36e7beca4,35,40),(0x7bfeae4188a927bb86cc,35,42),(0xae24f057bedee63f083c,35,43),(0x8b0d009a2ebec6c6dc16,36,43),(0x95cfa731c9c3dd25b8b9,38,46),(0x278b1946b2bb10751bfc,38,51),(0xc54eb64c75cc3927fe,40,40),(0x146dbf36caf21372931,40,43),(0xfcd7a1f3aa03486466c,40,50),(0x34d70873942779edae56,41,45),(0x2726e9cb42927bdcd897,41,52),(0x22b15141c1bbecc3221c,42,45),(0x27dd5af53122dfe8cb22,43,50),(0x6a2c97cb5e9a84bb743,43,51)]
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
theorem conclusion : AffineWireTree.Solves t5798 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5798

namespace W113Vega13.C08.N5799
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5799
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5799.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x12f3e79a,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12f02053405330532052d0a23021f041d020e020d0a13]⟩,⟨2,0x8a1d43,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013402]⟩,⟨2,0x26ec734,0x1001210101110,[.raw 2 0x1f77757 10 0x12e0209020106013502]⟩,⟨2,0x2252a0c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x36d4997,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013402]⟩,⟨2,0x73d1cab,0x1001010121100,[.raw 2 0x1f7775f 8 0x131020135020104]⟩,⟨2,0x75dd70f,0x1001010121110,[.raw 2 0x1f77757 8 0x133020204013502]⟩,⟨2,0xaa1e68,0x110201010001,[.raw 2 0x35fddfd 10 0x13502012e0209020106]⟩,⟨2,0x6800912,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x159beb,0x10210101100,[.raw 2 0x3df775f 10 0x13402012d020c020106]⟩,⟨2,0x51f40cd,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x4a4557a,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x7d3ce5,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5799.length) := [(0x118990,0,0),(0x23119a,0,1),(0x2311da,0,2),(0x2312d1,0,3),(0x2312dd,0,4),(0x2312e3,0,5),(0x231288,0,6),(0x2313d0,0,7),(0x2312d2,0,8),(0x231321,0,9),(0x2313ee,0,10),(0x2312a7,0,11),(0x2312dc,0,12),(0xe80611b8,0,35),(0x118d61,1,1),(0x231ac8,1,2),(0x2312e6,1,3),(0x23120e,1,4),(0x2312ce,1,5),(0x2313ce,1,6),(0x230ea2,1,7),(0x2312f0,1,8),(0x231124,1,9),(0x230dd2,1,10),(0x2314cf,1,11),(0x2314b9,1,12),(0x8e388528,1,14),(0xbd932946,1,46),(0xdcb6c700,1,47),(0x118db3,2,2),(0x2312d8,2,3),(0x23128c,2,4),(0x2312e9,2,5),(0x2314ac,2,6),(0x230dcc,2,7),(0x23130d,2,8),(0x2311f8,2,9),(0x230d12,2,10),(0x2313d1,2,11),(0x231473,2,12),(0xa4202d78,2,46),(0x118974,3,3),(0x2312cc,3,4),(0x2312f6,3,5),(0x2312fa,3,6),(0x2312dd,3,7),(0x2312f6,3,8),(0x23130d,3,9),(0x2312f6,3,10),(0x2312f8,3,11),(0x170b84133,3,12),(0x18b8670d,3,13),(0x2c6c427a,3,14),(0x2f48843d,3,16),(0x984e412,3,18),(0x3a927fcf,3,25),(0x1f847ee6,3,31),(0x27c06c30,3,33),(0x343fcb5,3,43),(0xd77879e6,3,50),(0xf34e1388,3,53),(0x1189ee,4,4),(0x2313b5,4,5),(0x231364,4,6),(0x231181,4,7),(0x2313b3,4,8),(0x2312b4,4,9),(0x231199,4,10),(0x2313ad,4,11),(0x2311f4,4,12),(0x1189c5,5,5),(0x23138c,5,6),(0x231195,5,7),(0x231380,5,8),(0x2312ec,5,9),(0x23118a,5,10),(0x231321,5,11),(0x231240,5,12),(0x118a24,6,6),(0x23114a,6,7),(0x231377,6,8),(0x1eb4b3d5f,6,9),(0x23110c,6,10),(0x6024a19d,6,11),(0x231246,6,12),(0x2e51860,6,29),(0x5ebe967,6,44),(0x118c59,7,7),(0x2311ad,7,8),(0x23141a,7,9),(0x23193e,7,10),(0x2310ef,7,11),(0x231369,7,12),(0xad9e049c,7,35),(0x1189b5,8,8),(0x2312ef,8,9),(0x231180,8,10),(0x231313,8,11),(0x231236,8,12),(0x118a08,9,9),(0x231490,9,10),(0x2310cf,9,11),(0x231280,9,12),(0xd045dd9,9,45),(0x118ce9,10,10),(0x2310c9,10,11),(0x231343,10,12),(0x118b13,11,11),(0x2312fe,11,12),(0xf17cc0e,11,35),(0x118a1d,12,12),(0x3206312f,12,14),(0x20eb13fe4,12,35),(0x11b6799ca,12,45),(0xd8a6b079,12,50),(0x158ec4c6,13,35),(0x3362f61,14,22),(0x311f9e5,14,25),(0x1f77167,14,29),(0xdf514e7,14,35),(0xe8a452,14,43),(0x319dbde4,14,46),(0x194332ef,14,51),(0x154dd19,16,31),(0x18cf18c3,17,35),(0x4bc30e6,18,45),(0x4d8ad1b,20,50),(0x31b8419c,22,45),(0x9606bba,22,51),(0x1cd909f,25,45),(0x2f0b679,25,51),(0x2f5e6c0b,26,35),(0x12cc212c,27,51),(0x22c019f,29,45),(0xd1c1331,29,50),(0x28511f56,29,51),(0x1cdf0de8,31,35),(0x1261e73e,31,44),(0x1e33f700,31,46),(0xcf13d4,31,51),(0x27b7386,33,46),(0x4d6b81b,35,38),(0x2b975,35,40),(0x2de137af,35,45),(0x5057f3d3,35,50),(0x618349c,37,45),(0x2deef005,39,46),(0x4ad9bf,42,51),(0x1559753,43,44),(0x5ba23,43,46),(0x6411ce6,44,50),(0x3ccc909e,44,52),(0x6bf17c5d,45,45),(0x17cd8e06,45,51),(0xb37bbcb2,46,49),(0x6210b962,46,50),(0x14353bdf,47,47),(0x6e51a107,51,51),(0x12dcf9f2,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x809f9,![6,-40,-37,0,-4,-3,0,34,-3,18,37,-26,-6]),(0x449f4,![15,-14,35,0,9,-1,0,-31,-1,30,6,-40,10]),(0x191c31,![4,-40,-31,0,39,25,11,-38,25,-5,-30,9,-38]),(0xc5165f,![1,-3,-4,0,0,-1,-3,2,-1,-1,3,2,0]),(0x2aa23,![7,-26,-40,0,1,-6,-25,23,-6,-10,29,20,2]),(0x1cf4b01,![4,-4,3,0,4,-3,-3,-4,-3,1,0,-1,4]),(32056,![15,37,5,0,-25,-31,4,40,-31,28,3,1,33])]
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
theorem conclusion : AffineWireTree.Solves t5799 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5799

namespace W113Vega13.C08.N5801
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5801
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5801.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1ba895213cc238,0x1001200111000,[.raw 2 0x1f7f57f 19 0x134021930012b0129141f0a1e0a1b0a0e4b0f]⟩,⟨2,0x6bdb9bfc7cb80,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x3226606042d19a,0x1001100211000,[.raw 2 0x1f5fd7f 31 0x13402492b242a012901280dd623142005e41e141a0a160a1302fc0e0ea117]⟩,⟨2,0xe3e5f25493cf4,0x1001010111210,[.raw 2 0x1f77577 8 0x131020104013302]⟩,⟨2,0x319bcb99dd96c,0x1001210111010,[.raw 2 0x1f77577 10 0x1340207020106013302]⟩,⟨2,0x21eabab8957ae4,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x134b63762cd38,0x1000210101110,[.raw 2 0x1ff7757 10 0x12e020104012d020a04]⟩,⟨2,0xcca143049399e,0x1000010121100,[.raw 2 0x1ff775f 26 0x13202012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x40b54b586cf6,0x1000010121110,[.raw 2 0x1ff7757 10 0x132020104012d020a04]⟩,⟨2,0xc0107ac7b01c,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x816a96b0d9ec,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x5718487ada1a,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x124f95df24992,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x5a43805539a00,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x12e02012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩,⟨2,0x11e62b8d065bd8,0x1000010111200,[.raw 2 0x1ff757f 10 0x1320201330209020106]⟩,⟨2,0x83393b00e08a,0x1000010211100,[.raw 2 0x1ff7d5f 17 0x1320205340a2e1423021f061d020e050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5801.length) := [(0x17293ac82a843ec,3,13),(0x4b4352e223f820,3,19),(0x12204acaaf2bf60,3,33),(0xc0425b21283d4,3,40),(0x932a86daf6d7a,3,41),(0xe3571a0f04ce4,3,43),(0x1c8c8818e3c80,13,14),(0x1732063f90678,13,22),(0x9247ff74268448,13,35),(0x26b4a9bddedfd6,13,47),(0xec72f42d8ad14,14,14),(0xda41546856f78,14,22),(0x5e3205adfbe94,14,49),(0x336691d268fb84,14,50),(0x117a6af0dfd108,14,52),(0x1077d62cf50228,15,50),(0x26cbc79cf33594,16,50),(0x6322e1ec48291c,17,35),(0xa393b6e4faa14,17,50),(0x26e58ab2ed18ec,18,50),(0x14b82b66e03068,19,35),(0x72ac620447f5ec,20,35),(0x39d93a8b575f5c,22,48),(0x2d5e73bb565274,22,50),(0x1bc28d22f6f454,22,52),(0xe22a4cadf8be0,23,50),(0x98defb4309d9c,24,35),(0x2920f8ff08abdc,25,49),(0x6114e2acf3f034,26,35),(0x16fb7083c89800,27,29),(0xcf1fc0753afd98,27,35),(0x192f7fe6e6222,27,39),(0x1b3796a664282,27,45),(0x2fdbcb3fbd1bd8,29,29),(0x4183907351197c,29,51),(0x237e3496aa9f84,30,31),(0x251f9f6962bd10,30,45),(0x68023f3352664,31,31),(0x8e3b0aca7a16,31,43),(0x9df5f615a91268,31,46),(0x3e574996266ebe,31,51),(0x3d13bf1d6c4df0,32,52),(0x1713d0cc387e5b8,33,35),(0x6bf1236e746d84,33,36),(0x27f834369900a4,33,47),(0x1521c4f793ae98,33,50),(0x2508ee55188050,33,51),(0x147782017eac8,35,38),(0x219c36ce2042e0,35,40),(0x1352f0cfaa8bb0,35,42),(0x84e1c49afdb68,36,43),(0x1c5cd0fff383,38,46),(0x49e89c0b57de4,38,50),(0x5da45fdc01891e,39,39),(0x5b615792a8b8c,40,46),(0x247941e2c89cd,40,51),(0x47e8e02b11adc,42,45),(0x4746590f3a4be,43,45),(0x1372dbd34c6f7,43,46),(0x40b54b586cf6,43,51),(0x878f87eb8605f8,44,48),(0x651b45ba2a406,44,51),(0x4de5ccd7145b45,48,49)]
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
theorem conclusion : AffineWireTree.Solves t5801 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5801

namespace W113Vega13.C08.N5806
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5806
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5806.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x24d5e,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x13002013601350134020908]⟩,⟨2,0x3ef12,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020134020904]⟩,⟨2,0x35d69,0x1101001210011,[.raw 2 0x177ddf5 27 0x1437053628230221081d021a061904130211020e040d2317013802]⟩,⟨2,8553,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,7003,0x101201010011,[.raw 2 0x377ddf5 10 0x12d020104012e020a04]⟩,⟨2,40662,0x1000010121110,[.raw 2 0x1ff7757 10 0x132020104012d020a04]⟩,⟨2,36320,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,34042,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x2b5b0,0x1010210101100,[.raw 2 0x1df775f 10 0x12e020a04012d020104]⟩,⟨2,66629,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020133020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5806.length) := [(4938,0,0),(8361,0,1),(8410,0,2),(9345,0,3),(9393,0,4),(9375,0,5),(9655,0,6),(9508,0,7),(9421,0,8),(9563,0,9),(9272,0,10),(9513,0,11),(9264,0,12),(5838,1,1),(9726,1,2),(9380,1,3),(7999,1,4),(9474,1,5),(9084,1,6),(9028,1,7),(9440,1,8),(9248,1,9),(9669,1,10),(9609,1,11),(9706,1,12),(0x253d7,1,21),(75206,1,22),(0x2e79d8,1,25),(0x28dd7f,1,29),(0xa15ab,1,35),(0x3ec523,1,51),(0xfd430,1,53),(0x6d759c,1,55),(4881,2,2),(9423,2,3),(8297,2,4),(9470,2,5),(9389,2,6),(9406,2,7),(9426,2,8),(9519,2,9),(9396,2,10),(9333,2,11),(9432,2,12),(4568,3,3),(9382,3,4),(9150,3,5),(9118,3,6),(9165,3,7),(9126,3,8),(9118,3,9),(9133,3,10),(0x14a012,3,11),(9147,3,12),(0x193b26,3,44),(0xbf954,3,45),(30948,3,52),(0x1aeb5,3,55),(5440,4,4),(9230,4,5),(8890,4,6),(8835,4,7),(9290,4,8),(9296,4,9),(9645,4,10),(9170,4,11),(9617,4,12),(4589,5,5),(9150,5,6),(9166,5,7),(9160,5,8),(9194,5,9),(9127,5,10),(9096,5,11),(9147,5,12),(4784,6,6),(9573,6,7),(9150,6,8),(9140,6,9),(8875,6,10),(9314,6,11),(8861,6,12),(7319,6,43),(0x10b07a,6,45),(4900,7,7),(9088,7,8),(8893,7,9),(8838,7,10),(9335,7,11),(8914,7,12),(55384,7,53),(4583,8,8),(9210,8,9),(9129,8,10),(9112,8,11),(9095,8,12),(4848,9,9),(9123,9,10),(8836,9,11),(9103,9,12),(0xf41da,9,51),(4634,10,10),(9045,10,11),(9256,10,12),(45356,10,43),(4685,11,11),(9011,11,12),(0x24265f,11,54),(4656,12,12),(39667,12,43),(0x12be83,12,45),(0x13aef5,13,35),(0x25849,13,47),(0x27477,13,53),(0xd7c53,14,35),(0x9ddd2,14,54),(0x73e94,14,55),(80466,17,54),(0x1293e2,19,35),(0xa5f8f,19,53),(0xb2489,19,54),(0x1c317,22,51),(0xa6a2e,24,53),(0x16d02c,25,45),(0xb3729,25,49),(0x59d7a,25,50),(0x27a32,26,35),(0x713c6,26,54),(0x5be7b,29,39),(0x25c203,29,45),(0x42d85,29,47),(0x143947,29,50),(0x3be40,29,53),(0x6a200,29,54),(0xa41c0,29,55),(59078,30,53),(0x1f9c5,31,35),(90264,31,53),(0xa79d5,33,35),(0x5ef07,33,54),(0x2c8d8,33,55),(0x98a15,34,48),(0x53ad0,34,51),(0xc48f6,35,44),(0x1435f6,35,45),(0xbd316,35,52),(0x255f0e,35,55),(1117,40,43),(633,40,48),(59227,40,50),(16249,43,47),(12497,43,50),(47918,43,55),(0xf3f2d,44,47),(0xce3c2,44,56),(0x174999,45,51),(0x174b82,45,53),(0x211e49,45,55),(0x1f246b,46,49),(0xbcf18,46,50),(0x4a6d0,46,52),(0x209207,47,50),(22898,48,49),(0x4df14,49,56),(0x1e098b,50,55),(0xb7770,51,52),(0x19e915,52,55),(0xf4e42,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1760,![6,-5,12,0,-14,8,-2,-15,8,40,2,-18,2]),(2647,![8,24,3,0,-40,4,16,17,4,-2,-6,12,-6]),(1035,![7,-40,-1,0,-6,-1,16,18,-1,2,-11,1,-11])]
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
theorem conclusion : AffineWireTree.Solves t5806 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5806

namespace W113Vega13.C08.N5807
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5807
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5807.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x22965,0x2101001010011,[.raw 2 0x377ddf5 8 0x13802012e020a04]⟩,⟨2,0x2c380,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x138020135020704]⟩,⟨2,0x5dd1b,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x13002013601350134020908]⟩,⟨2,5183,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,11573,0x101201010011,[.raw 2 0x377ddf5 12 0x138012d012706012e020a04]⟩,⟨2,21038,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,36827,0x1000010121110,[.raw 2 0x1ff7757 12 0x1380132012706012d020a04]⟩,⟨2,0x26cca,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,12397,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,370,0x1001011010211,[.raw 2 0x1f75df5 12 0x13601340130020908013502]⟩,⟨2,17652,0x1001011011012,[.raw 2 0x1f75d77 11 0x136021935012b012a1907]⟩,⟨2,28965,0x1001010111200,[.raw 2 0x1f7757f 10 0x1310201380133012706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5807.length) := [(5815,0,0),(14696,0,1),(14853,0,2),(14315,0,3),(14116,0,4),(14523,0,5),(13948,0,6),(15109,0,7),(14103,0,8),(14162,0,9),(14989,0,10),(13330,0,11),(14982,0,12),(6482,1,1),(13727,1,2),(14187,1,3),(14896,1,4),(13594,1,5),(14534,1,6),(13527,1,7),(14078,1,8),(13914,1,9),(14051,1,10),(14626,1,11),(13502,1,12),(0xd6720,1,29),(0x4c53dc,1,51),(6902,2,2),(14020,2,3),(14393,2,4),(13857,2,5),(14185,2,6),(13726,2,7),(14053,2,8),(14019,2,9),(13870,2,10),(14311,2,11),(13781,2,12),(7000,3,3),(14127,3,4),(14047,3,5),(14063,3,6),(14016,3,7),(14059,3,8),(14017,3,9),(14058,3,10),(14063,3,11),(14007,3,12),(0x88685,3,37),(6376,4,4),(14606,4,5),(13896,4,6),(14365,4,7),(14294,4,8),(14662,4,9),(13771,4,10),(14222,4,11),(14462,4,12),(6914,5,5),(14243,5,6),(13806,5,7),(14035,5,8),(13890,5,9),(14047,5,10),(14257,5,11),(13759,5,12),(6929,6,6),(14297,6,7),(14083,6,8),(14086,6,9),(14129,6,10),(13818,6,11),(14290,6,12),(0x61a7d5,6,45),(0x2dc22,6,50),(6796,7,7),(14106,7,8),(14017,7,9),(13784,7,10),(14523,7,11),(13597,7,12),(7020,8,8),(13976,8,9),(14157,8,10),(13999,8,11),(14061,8,12),(6945,9,9),(14167,9,10),(13952,9,11),(13984,9,12),(0x1b94b4,9,51),(62298,9,54),(6872,10,10),(14425,10,11),(13817,10,12),(50233,10,43),(6749,11,11),(14458,11,12),(6815,12,12),(0x1c691c,13,35),(49799,13,54),(63771,14,54),(76132,15,53),(0x47b63,16,54),(0x96ecf,17,35),(0x4245c,19,35),(0x79bae,20,47),(63546,21,53),(99079,22,51),(0x7d9c2,22,54),(71987,23,54),(0xc3540,24,53),(0x1513fb,25,39),(0x24e16,25,45),(0x12bba0,25,49),(0x2687b,26,54),(83208,27,53),(89828,27,54),(19292,28,35),(85273,29,35),(0x13fc54,29,39),(0x16e73f,29,45),(0x11c692,29,46),(0x50842,29,48),(0x6362f,29,49),(0x11fd32,29,50),(0x4da9d,30,35),(0xd4773,30,53),(0x6a945,30,54),(0x6f67e,32,35),(0x1145be,33,35),(0x40f64,34,51),(15844,35,41),(81280,35,42),(0x18fa1b,36,45),(1371,38,43),(18451,38,53),(4374,38,54),(5536,39,40),(0x1c72cd,39,46),(0x120cd7,39,51),(0x1a6689,39,53),(0x3b9d7,39,55),(2805,40,43),(2215,40,47),(44837,40,48),(63953,43,48),(9763,43,49),(34073,43,50),(77739,43,53),(21650,43,56),(0xb8c6d,44,46),(0x5ca7d,44,54),(1190,45,51),(0x27e118,46,49),(0x42c6ac,46,50),(0x350371,46,52),(0x1cb34,47,49),(14610,47,50),(0xad2ac,48,50),(0x14fcaa,48,56),(0x147d42,50,55),(0x81c7b,51,52),(0x3252a,52,52),(0x2c010,54,54),(0x87c9c,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x26e7b,![0,2,-2,0,0,0,0,2,0,-4,-1,2,-1]),(0x1e881,![2,2,0,0,-4,1,0,0,1,1,-1,1,0]),(1907,![22,20,-1,0,-40,10,-4,-3,6,13,-15,10,2]),(2091,![40,-33,-13,0,13,-14,12,-23,1,-2,-13,23,-23])]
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
theorem conclusion : AffineWireTree.Solves t5807 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5807

namespace W113Vega13.C08.N5808
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5808
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5808.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,5654,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12f020137020b04]⟩,⟨2,0x5898b,0x100100121100,[.raw 2 0x37df75f 14 0x1350132012d0201080137020c04]⟩,⟨2,1335,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020134020904]⟩,⟨2,0x2e27a,0x1000100120100,[.raw 2 0x1fdf7df 12 0x13002013701360135020b08]⟩,⟨2,0x23005,0x1000100110200,[.raw 2 0x1fdf5ff 12 0x13002013601350134020908]⟩,⟨2,12198,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,5724,0x1010210101100,[.raw 2 0x1df775f 10 0x12e020a04012d020104]⟩,⟨2,0x256ba,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,18822,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,11621,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,54576,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,1568,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020133020104]⟩,⟨2,39923,0x1001010111012,[.raw 2 0x1f77577 8 0x136022204013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5808.length) := [(14152,0,0),(28308,0,1),(28281,0,2),(28290,0,3),(28271,0,4),(28295,0,5),(28302,0,6),(28331,0,7),(28303,0,8),(28267,0,9),(28314,0,10),(28302,0,11),(28315,0,12),(0x41c4ea,1,1),(28282,1,2),(28345,1,3),(28301,1,4),(28341,1,5),(28291,1,6),(28247,1,7),(28316,1,8),(28299,1,9),(28274,1,10),(28321,1,11),(28284,1,12),(0x43c57,1,14),(0x491c1,1,17),(0x303b4,1,45),(0x2ca626,1,48),(0x299e98,1,51),(14161,2,2),(28337,2,3),(28258,2,4),(28330,2,5),(28281,2,6),(28282,2,7),(28299,2,8),(28284,2,9),(28263,2,10),(28283,2,11),(28334,2,12),(0x214a6e,2,46),(14141,3,3),(28286,3,4),(28294,3,5),(28290,3,6),(28281,3,7),(28301,3,8),(28300,3,9),(28302,3,10),(28290,3,11),(28289,3,12),(63461,3,24),(0x2e55b,3,28),(0x2b511a,3,55),(14163,4,4),(28302,4,5),(28301,4,6),(28330,4,7),(28290,4,8),(28314,4,9),(28279,4,10),(28277,4,11),(28348,4,12),(14145,5,5),(28295,5,6),(28294,5,7),(28295,5,8),(28323,5,9),(28313,5,10),(28285,5,11),(28288,5,12),(14150,6,6),(28289,6,7),(28305,6,8),(28275,6,9),(28302,6,10),(28310,6,11),(28283,6,12),(14141,7,7),(28291,7,8),(28321,7,9),(28291,7,10),(28283,7,11),(28296,7,12),(14158,8,8),(28307,8,9),(28320,8,10),(28305,8,11),(28235,8,12),(14144,9,9),(28311,9,10),(28296,9,11),(28305,9,12),(0x18e5cd,9,25),(14150,10,10),(28298,10,11),(28297,10,12),(1069,10,43),(14156,11,11),(28279,11,12),(14139,12,12),(46305,12,43),(0x19823,12,50),(0x140729,12,55),(74816,13,54),(0x4f61a,15,54),(0x7430d,17,53),(5693,18,54),(85446,19,48),(0x6570d,19,54),(0x19927,20,36),(8196,20,43),(0x32063,20,44),(0x8a208,21,46),(0x6739c,21,53),(0x1be11,22,45),(0x334d2,23,53),(0x3eac9,24,46),(0x824b6,24,53),(0x57cf0,25,45),(0x195a84,25,55),(0x9ba6b,26,46),(0xa4cdf,27,53),(0x4b463,29,39),(22481,29,45),(0x509be,29,49),(0x7109d,29,50),(0x140047,29,53),(0x1c525a,29,55),(0x2884e,30,46),(0xb74be,32,46),(82726,32,53),(0x2de944,35,35),(46070,35,40),(0x8802f,35,45),(0xe4c59,35,46),(0x3528c3,35,47),(0x1086d0,35,48),(0x2bacc1,35,51),(0x1ebb5d,35,54),(21041,36,48),(21934,36,50),(39543,38,53),(6222,39,44),(0x13f8c4,39,46),(58808,40,54),(5569,40,55),(12947,43,46),(14332,43,47),(79900,43,53),(0x45b2a,44,45),(0x57794,44,47),(0x5ea65,44,55),(0x15f085,45,45),(0x235b7d,45,47),(0x279535,45,51),(0x19030e,46,55),(51470,47,47),(0x83729,48,48),(0x84331,48,50),(0x1b68f4,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x24bfc,![1,1,4,0,-2,0,1,-2,0,3,-2,0,0])]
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
theorem conclusion : AffineWireTree.Solves t5808 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5808

namespace W113Vega13.C08.N5810
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5810
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5810.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1e912156b0f12bc36,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1300201340209020306]⟩,⟨2,0x5260b582009c2346,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020134020904]⟩,⟨2,0x18b7756d872f3a2a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013402]⟩,⟨2,0x23b25dc9892f4451a,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x143a6bd7d871509c,0x1000210101110,[.raw 2 0x1ff7757 10 0x12e020104012d020a04]⟩,⟨2,0xaf2e9eaa1ce02796,0x110100200100,[.raw 2 0x35dffdf 29 0x1360201261421141e141a5c190a170a160a141412140d02e80301ff17]⟩,⟨2,0x1837156d33f325e6,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x9f2fa406708cb274,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x12fa59d2c4f321ce,0x101201010011,[.raw 2 0x377ddf5 10 0x12d020104012e020a04]⟩,⟨2,0x1fbf0211ddaab548,0x110101000201,[.raw 2 0x35ddffd 8 0x133020131020104]⟩,⟨2,0x76dd89b263eba2a,0x110011000211,[.raw 2 0x35f5ff5 8 0x13402012f020904]⟩,⟨2,0x1d9f94d50dd77478,0x101101020001,[.raw 2 0x375dffd 10 0x12d020132020a020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5810.length) := [(0x2ac33e69259d97d58,1,14),(0xe103925149c760408,1,29),(0x105dd79d486124b58,1,30),(0x3515f2824249f4efc,1,33),(0xb24a6c9b4fea1948,1,42),(0xc668027ff3f56bcc,3,17),(0x1504b3faecd6db8cc,3,18),(0x2476bdf65075a8fd8,3,31),(0x24d2cc57fdcf7ddb4,3,33),(0x12e928cfc2e235784,3,42),(0x280c1d20707beaaf8,9,20),(0x10f49e488492ea9c16,12,50),(0x183b5c7d21fa3784,14,14),(0x64bb73c13f1ca9a78,14,35),(0x4647ef164c625e58c,14,51),(0x40a6bd8a2e1764cd4,15,35),(0x11d7088857eb608c6,15,54),(0xb227e9d09aa5d6f4,17,35),(0x505d4315b192e2d2,17,47),(0x19ada3834f68434b8,18,35),(0xc3dd301a2f0e0482,18,45),(0xac533fd76860a610,19,55),(0x56b6d2f0626aa42c,20,54),(0x9059ebfe5013e65e,20,55),(0x8a0888083d4e93e0,22,22),(0x3ee9f200db9da8e00,22,45),(0x174264528561e6234,22,55),(0x7ef67cecf077cdcc,23,35),(0x1388c7c866ebf6f8a,23,55),(0x10a25c6597099c968,24,54),(0xcf869275e142d138,25,26),(0xae2273db177042a,25,43),(0x3b39f645ae8f1790,25,46),(0x22838c5798fc395fc,25,50),(0xdb8e018e63c68ba0,25,52),(0x80c6eff73350ffca,25,55),(0x8a628c0048d10d32,26,44),(0x256c3c560186f29bc,27,46),(0x89ddf8e1f7c53b92,27,53),(0x5b68fdc1e2b46cc8,27,55),(0xd689a9ff60ecfd00,28,55),(0x2471e8acbd55a6e8,29,29),(0x35faf8cefa0935bc,29,43),(0x214cf20ac4de21bb6,29,45),(0x55a77ec5fa5a5b176,29,54),(0x905df2fc28eb39552,29,55),(0x4416f7faf1099847a,30,46),(0x7c224a2378057948,30,55),(0x125774b04862ab50c,31,35),(0x7601cd061da78704,31,45),(0x220008a5e90e8aa8,31,52),(0x57c2d5b29f20ed3c,31,53),(0x27f3df6f7c81927bc,33,35),(0x359dc747f958bdf5e,33,53),(0x81488257d6d30eb2,35,42),(0x21c5ab4cbe91d276,36,43),(0x124663756463856fda,36,50),(0x2ae76127207c0c8a,36,52),(0x992ff38b4e6f9dc,38,46),(0xbdaaf7799c99009,38,54),(0x3e388a5fa6d2b61,40,50),(0x3b1086678e7b5a30,41,54),(0x63607e0314bbde2,41,55),(0x1ddd42b7b5fe3eea,42,45),(0x1fed4bd40430c141,42,55),(0x159d4abe3af9bf64,43,44),(0xd4feb7f7451a18a,43,45),(0x39b6ab74bc8dd642,43,46),(0x2dddf499bdd3f4ad,43,53),(0x2f0229229af8ff1f8,44,46),(0xf9ccc927173615b3,44,50),(0x283a74bed24817bd7,44,55),(0x48c2f85ad5bd43b83,45,45),(0x27436966417956e97,45,51),(0x4e23914c01ae2e870,46,49),(0xc48f7943729a17359,46,52),(0x1303d3c4511f2afaa7,47,50),(0x10c74e8006cbc80a,48,48),(0x9754be51e687b80,51,52),(0x174dcdac69701c292,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5810 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5810

namespace W113Vega13.C08.N5812
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5812
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5812.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x19f378c4de76,0x2000100110100,[.raw 2 0x3fdf5df 10 0x1300201370206020306]⟩,⟨2,0x13402d321614,0x200100111100,[.raw 2 0x3fdf55f 14 0x1350132012d0201080137020604]⟩,⟨2,0x38babf3e9a2c,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1300201340209020306]⟩,⟨2,0x19c421f8098e,0x1201100111000,[.raw 2 0x1f5f57f 10 0x137012f012c06013402]⟩,⟨2,0x35b8f2a6a19e,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x1166f80b32e8,0x110100200100,[.raw 2 0x35dffdf 29 0x1360201261421141e141a5c190a170a160a141412140d02e80301ff17]⟩,⟨2,0x3adb56424c88,0x110101021100,[.raw 2 0x35ddf5f 29 0x1380206042d371430142c012b14270a22021d0a1a1619021802105017]⟩,⟨2,0x1849886b22cc,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x815acbb2456,0x111201010001,[.raw 2 0x357ddfd 10 0x12d020a04012e020104]⟩,⟨2,0x2671799270a,0x1101021010001,[.raw 2 0x177ddfd 12 0x1370132012d020608012702]⟩,⟨2,0x280b82089206,0x1001010120011,[.raw 2 0x1f777f5 29 0x2d371430142c012b14270a22021d0a1a16190218021050170138020604]⟩,⟨2,0x18d7a3ebc946,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1370134012f06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5812.length) := [(0x50d6f07208cac,1,1),(0x1067a895630,1,20),(0x10332400e1ae8,1,25),(0x4cecd86d4653a,1,55),(0x46d7c0bc8da4,3,14),(0xcf3496b07e2c,3,15),(0x3f12a2c5c800,3,16),(0xf9b2aa2bdb24,3,17),(0x41b61e7e7b54,3,22),(0x47e3c707330,3,26),(0x85454350d508,3,27),(0x84b41d94446,3,42),(0x29a69e334abc,3,43),(0x153ac326bd04,6,20),(0x10d32d1036a8,6,21),(0x79ac1c3ead18,6,32),(0x4b77bd0cdf2,6,38),(0xa70c53b1fb32,6,39),(0x1f370889e355c,6,56),(0x4365776e1d7c,9,9),(0x1d92b055fb30,9,14),(0x1806ebfb8664,9,17),(0x5b64f9ce8574,9,20),(0x7db737122c14,13,35),(0x22adfcc15e88,14,14),(0x27ade251aeac,14,53),(0x578b2f5c3a34,16,35),(0x829487c0fc08,22,44),(0x66cf81c33eb4,22,46),(0x2966428a5224,25,39),(0xeec1e308fac2,25,44),(0xa011cc5da894,25,45),(0xbdda3a65a694,25,46),(0x104998c378554,25,50),(0xa3d3cd07eaa,25,52),(0xc84eeb77b7e6,26,46),(0x5496ed93ee2c,27,46),(0x6ad20a6a3f64,27,53),(0x149fe8dccf1d8,29,35),(0x18fc0843a01a8,29,39),(0x5c783710726,29,43),(0x22b96b3ee42c,29,44),(0x155002cff9718,29,45),(0x84b1ffaf4c6e,29,52),(0x64dd3fb5dc0,30,35),(0x16024df187f12,30,46),(0x290806e47afa,31,53),(0x52a16c686fea,31,54),(0x6de7710721c,35,40),(0xf2161691f4a,35,55),(0x17a6c4f71476,35,56),(0x48b45fb6c2c,36,43),(0x29e65cc25b598,36,50),(0x3664baaeec1,38,46),(0x7d4ab2d1c34,38,54),(0x72da23bbb2df,39,46),(0xd5019e699e,40,50),(0x3882513031c,41,46),(0x3a989291cb6,43,44),(0x15a13621b723,43,46),(0x311389740c7,43,55),(0x824682a089bc,44,44),(0xd3a19d728739,44,45),(0xee67ac54aa80,44,47),(0x177b6fde9dc61,44,48),(0x1cc2ae9f99593,44,53),(0xe93da49cd1c,45,45),(0x12e4f100f873a,45,55),(0xf2618b311fc5,46,50),(0x7c6ea65c7f3d,46,52),(0x1357f93add3e4,46,55),(0x1e08a6fa67fd,47,55),(0x14d8d2b137a1b,47,56),(0x14213a89c776f,48,48),(0x162a12600ef30,49,53),(0x268997e7d08e8,50,55),(0x416e6320dd26,51,51),(0x6307974aa48c,51,53),(0x1be376886d2b0,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t5812 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5812

namespace W113Vega13.C08.N5813
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5813.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1526523f1495272f6276,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1300201340209020306]⟩,⟨2,0x35feb14fb4f22fd0edbc,0x200100110100,[.raw 2 0x3fdf5df 16 0x1360132012d02010801370206020306]⟩,⟨2,0xa3a0993ff274bf122f2,0x2000100110100,[.raw 2 0x3fdf5df 10 0x1300201370206020306]⟩,⟨2,0x34563ed319e1d8fc4d90,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f020137020604]⟩,⟨2,0x99adda05e14193a3bbe,0x1000200110100,[.raw 2 0x1fff5df 14 0x130020137012d0127020602030a]⟩,⟨2,0x8760d01cda9762a90ca,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020133020104]⟩,⟨2,0x2b1bd76e10c1fee0a0c6,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0xbf1d5ea09a8e8a656c8,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x467d95fd4337530c57e,0x1010210100110,[.raw 2 0x1df77d7 14 0x13701300127020608012d020304]⟩,⟨2,0xfc8019716c376384ada,0x110100010102,[.raw 2 0x35dfddf 36 0x1e13701fa3601af3301963219300c2b022664210a1f461d5a180a0e03db190138020304]⟩,⟨2,0x1145e47ac01a74b5fe0a,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x57a1afb5b8f804ff9a6,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x114ae5828e96fedcfc02,0x1001010211011,[.raw 2 0x1f77d75 27 0x23370f2f142c012b0f27081a10190214021050033c150136020604]⟩,⟨2,0x106b781eb043f9879786,0x1001010111210,[.raw 2 0x1f77577 8 0x131020104013302]⟩,⟨2,0x309de287c5dda2bec2,0x201101011001,[.raw 2 0x3f5dd7d 16 0x12d020304013701360132020602010a]⟩,⟨2,0x38e5b0d0a5438660234,0x1001010111012,[.raw 2 0x1f77577 25 0x23370f2f142c012b0f27081a10190214021050033c15013302]⟩,⟨2,0x44fcda40b7bfe9b802,0x210011001111,[.raw 2 0x3df5f55 12 0x13402030401370130012c06]⟩,⟨2,0x128fb8a5431bcef4286a,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1370134012f06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5813.length) := [(0x811db977564d0fa793d8,3,14),(0x18580900483c97931dc8,3,26),(0xc4fe054c022aa3c1ea8c,3,33),(0x310a08501c0d25b1e07c,3,38),(0x34d8fd18cd9aba160ee,3,40),(0x30d9b48cdf142efff0d8,3,43),(0x64cc9e069d7f0cd2628,14,14),(0x49e35d3529c8639f9420,14,55),(0x14a744e946bcf9e5a7d6,15,47),(0x214f039a5ae4ed7b1a20,17,45),(0x20655fe26c50d68aefde,17,47),(0x20acc06895fbf6f1fa3a,17,53),(0x56426e6eec09b4d048a8,19,35),(0x2b6897bd9faffacf2eb0,19,47),(0x88b09756a4ac082fbcc,20,20),(0x13b68249f7b2e7b79698,20,24),(0x43383bf0152b4b503a06,20,45),(0x17efbf404e33cb0f0498,21,29),(0x20acc06895fbf6f1fa3a,21,45),(0xeffa188560748a9960,24,29),(0x3ae5755fd517a44b6604,24,44),(0x30cc3c76deafa8d11f28,24,46),(0x2b10f907ef0b3475fb8c,24,48),(0x7ef8bd1f68877da528ca,24,54),(0x4838d91d34936982674,25,25),(0x98d719b3b2105f45b02,25,43),(0xb48e1ec9037087c6022,25,54),(0x56253619f17c072ca8ea,26,46),(0x4a645a57f33876c641b8,26,53),(0x10b8cfe64e5d79309964,26,55),(0xc082de7c0455d167fce0,26,56),(0x14aec2a85376e269fac,27,29),(0x273fbe1ee03a368a73d6,27,53),(0x6344e18501c8e15ffcca,27,56),(0x1fea61bce5e2a433ed94,28,29),(0xef56fbcd3c3f47fd692,28,44),(0x20810906fd604c8522c,29,32),(0x905d78e1d24c99c24542,29,39),(0x1151a06081a9c8662188,29,43),(0x133f9922712c840bda062,29,44),(0x3fa8d73d7cef35356008,29,54),(0xa9415dc2f906203fe12c,30,46),(0x89732f7230de01cccac8,30,53),(0x12eea39a46412af16602,30,56),(0xbb414c9a48fcea9c4f0,31,51),(0x221e3c4beb8de9c1bc92,32,44),(0x522ddfea638592517bf4,32,46),(0x44c60637b8f7ea3ad8ea,32,54),(0x661e52ede99554fa496e,32,56),(0x15a58f9f41535d496a52,33,46),(0xab30868b01d8e514d9a,33,53),(0x2c66d4126cd9bf125564,33,55),(0x382e8cb6cbf27a07a2a,35,41),(0x1d53e6ca31509f3922c,36,43),(0xd4605167f2207ee902d,38,53),(0x1414290a74257a33884d,38,56),(0x537dbbe1a1ec58e0a47f,39,39),(0x29f11c6c04452e64de,40,43),(0x1bb5cb31c6d6b5c6ca11,40,50),(0x22174f6c822d0cce37d,41,48),(0x983ee1ba87b395be48,42,45),(0xa779145c51b67e9c735,42,53),(0x37258855472332b64d7,42,56),(0xb29f398031851ef1e,43,43),(0xbd8f46e02c6efe8d424,43,44),(0x1ae3237792922151ba51,43,46),(0x894f2f1ac6ee9029c08,43,47),(0x1b5b1c2a8fa978439676,43,53),(0xd22e9b3c50078548eb2,43,55),(0x17de23a33fb4d20b823,43,56),(0x1d9436dc4e6647de7716,44,44),(0x4432c73e7246d606635d,48,48),(0xcec77cfced513f39065,48,54),(0xae5a2d203275c2d0ce9f,51,51)]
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
theorem conclusion : AffineWireTree.Solves t5813 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5813

namespace W113Vega13.C08.N5815
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5815
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5815.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,40627,0x2101001010011,[.raw 2 0x377ddf5 8 0x13602012e020a04]⟩,⟨2,0x41697,0x1101001010021,[.raw 2 0x177ddfd 6 0x13602012702]⟩,⟨2,0x26c6d,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1300201340209020306]⟩,⟨2,0x2b65f,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020134020904]⟩,⟨2,59228,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,23275,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,95592,0x1010210101100,[.raw 2 0x1df775f 12 0x12e020a040136012d012706]⟩,⟨2,68526,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,18782,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,89455,0x1001010111200,[.raw 2 0x1f7757f 10 0x1310201360133012706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5815.length) := [(5193,0,0),(8376,0,1),(7085,0,2),(8123,0,3),(8913,0,4),(8268,0,5),(8415,0,6),(7958,0,7),(8270,0,8),(8361,0,9),(7959,0,10),(8349,0,11),(8008,0,12),(4380,1,1),(8671,1,2),(8369,1,3),(7879,1,4),(8355,1,5),(8749,1,6),(8946,1,7),(8331,1,8),(8439,1,9),(8301,1,10),(8163,1,11),(8358,1,12),(2287,1,54),(4578,2,2),(8635,2,3),(7600,2,4),(8404,2,5),(8418,2,6),(9201,2,7),(8386,2,8),(8424,2,9),(8882,2,10),(8194,2,11),(8813,2,12),(4190,3,3),(8384,3,4),(8387,3,5),(8409,3,6),(8381,3,7),(8393,3,8),(8351,3,9),(8391,3,10),(8407,3,11),(8360,3,12),(0x9bc77,3,15),(0xadc71,3,23),(8599,3,26),(0x1754a0,3,27),(0x18d31,3,28),(0x7cb8d,3,31),(0x1a9ea1,3,39),(3333,3,43),(0x45dcd,3,45),(0xe4bcb,3,49),(0x13bad3,3,51),(4674,4,4),(8243,4,5),(7558,4,6),(7929,4,7),(8249,4,8),(8180,4,9),(8684,4,10),(8300,4,11),(8587,4,12),(4305,5,5),(8696,5,6),(7920,5,7),(8620,5,8),(8544,5,9),(8125,5,10),(8814,5,11),(8218,5,12),(4553,6,6),(8281,6,7),(8694,6,8),(0x2a9ac0,6,9),(8008,6,10),(8780,6,11),(8155,6,12),(58716,6,49),(0x1f8dca,6,54),(5012,7,7),(7918,7,8),(8109,7,9),(8931,7,10),(7369,7,11),(8618,7,12),(0x3595f0,7,35),(4313,8,8),(8552,8,9),(8109,8,10),(8816,8,11),(8230,8,12),(4288,9,9),(8116,9,10),(8680,9,11),(8221,9,12),(0x1b82a2,9,25),(18299,9,43),(4377,10,10),(7902,10,11),(8567,10,12),(4593,11,11),(8143,11,12),(4235,12,12),(14307,13,35),(0x6209c,15,35),(0x2640c,17,35),(32557,19,35),(8333,20,43),(14850,20,53),(0xdccaa,24,35),(0x2ddb9,25,49),(0x5a9d4,26,35),(10701,27,35),(0x1de07a,29,39),(0x4f026,29,44),(0x1e4f46,29,45),(0x6cb41,29,46),(0x51bfa,29,49),(0x18cb72,29,50),(0x283c9,29,52),(0x32ce4,29,53),(0x1b19e9,30,35),(0x9b803,31,35),(46970,32,44),(0x1911f,32,45),(18755,32,53),(0x435b8,32,54),(0x39554,34,46),(0x1a1adc,34,51),(0x1741e5,34,53),(0x25ae0,35,43),(0x12dae7,35,45),(0x571d7,35,52),(0x2eb24,37,39),(1150,38,43),(31789,39,40),(0x49060e,39,46),(0x218787,39,51),(0x11dccf,39,54),(2379,40,43),(21990,40,45),(14533,40,47),(61674,40,50),(2197,43,46),(39071,43,47),(5413,43,51),(0x22331,43,54),(81951,44,44),(0x9954b,44,47),(0x2b4fac,45,46),(0x30dcc,45,47),(0x22465c,45,51),(0x294bea,46,49),(0x2f91c2,46,50),(0x265657,46,52),(0x3d2f0,47,49),(0x1bcd48,47,50),(0x2e0df,48,54),(0x1366d4,50,54),(0x13319a,51,52),(0x9099e,51,53),(73621,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x42382,![0,2,-1,0,0,0,0,1,0,-4,-1,2,0]),(1621,![10,26,0,0,-40,4,27,21,4,9,-7,-1,-6]),(97457,![1,4,1,0,-1,1,-3,-3,1,0,1,-1,1]),(1344,![10,-7,-18,0,-3,16,16,-40,16,12,-20,31,-10])]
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
theorem conclusion : AffineWireTree.Solves t5815 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5815

namespace W113Vega13.C08.N5817
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5817
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5817.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x39c4a,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1300201340209020306]⟩,⟨2,0x23edc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020134020904]⟩,⟨2,62434,0x10210101100,[.raw 2 0x3df775f 10 0x13602012d020c020106]⟩,⟨2,11570,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,91979,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,83845,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,16378,0x1000010121110,[.raw 2 0x1ff7757 10 0x132020104012d020a04]⟩,⟨2,76674,0x1010210101100,[.raw 2 0x1df775f 10 0x12e020a04012d020104]⟩,⟨2,47043,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,6374,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,67828,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,777,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04013602]⟩,⟨2,5863,0x110101020100,[.raw 2 0x35ddfdf 10 0x1370201350222020306]⟩,⟨2,4773,0x110101021100,[.raw 2 0x35ddf5f 10 0x1370203040135022204]⟩,⟨2,264,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x2247f,0x1001010120011,[.raw 2 0x1f777f5 10 0x1350222040137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5817.length) := [(2158,0,0),(3373,0,1),(3949,0,2),(3870,0,3),(4123,0,4),(2928,0,5),(4299,0,6),(4253,0,7),(2897,0,8),(4903,0,9),(3308,0,10),(3243,0,11),(5063,0,12),(2746,1,1),(3309,1,2),(3835,1,3),(4082,1,4),(3964,1,5),(3356,1,6),(4849,1,7),(4018,1,8),(2838,1,9),(3407,1,10),(3454,1,11),(3817,1,12),(0x912c1,1,29),(256,1,40),(0x41763,1,46),(2409,2,2),(3835,2,3),(3724,2,4),(3252,2,5),(4414,2,6),(2902,2,7),(3297,2,8),(3702,2,9),(4507,2,10),(4410,2,11),(4568,2,12),(1910,3,3),(3836,3,4),(3827,3,5),(3810,3,6),(3860,3,7),(3806,3,8),(3814,3,9),(3844,3,10),(0x37a38,3,11),(3863,3,12),(0x16b34e,3,14),(0x74ce9,3,17),(0x5f439,3,28),(0x34e68,3,31),(22428,3,33),(2604,3,38),(43758,3,40),(0x136773,3,45),(0x3e552,3,52),(2917,4,4),(3322,4,5),(3402,4,6),(3324,4,7),(3311,4,8),(2182,4,9),(2621,4,10),(4048,4,11),(4612,4,12),(2478,5,5),(3777,5,6),(3833,5,7),(4939,5,8),(4157,5,9),(4318,5,10),(3948,5,11),(2447,5,12),(2054,6,6),(2964,6,7),(3766,6,8),(3700,6,9),(3851,6,10),(4592,6,11),(3920,6,12),(3032,7,7),(3810,7,8),(4130,7,9),(3343,7,10),(2474,7,11),(3668,7,12),(2463,8,8),(4134,8,9),(4305,8,10),(3933,8,11),(2440,8,12),(2847,9,9),(3791,9,10),(3600,9,11),(3238,9,12),(0x21f1ec,9,51),(0x37bf9f,9,53),(2799,10,10),(4187,10,11),(2847,10,12),(2400,11,11),(3868,11,12),(0x6e9dbf,11,35),(1231,11,43),(0x4f135,11,46),(0x2ed41,11,53),(2936,12,12),(0x1d105c,12,45),(0x5c3506,12,50),(0x3f24f,13,35),(0xf488f,14,35),(0x1955d,14,51),(58790,22,44),(0x4d88b,22,45),(5098,25,44),(5652,25,45),(0xd359c,29,44),(0xecf75,29,45),(0x99690,29,46),(0x1bdcd,29,47),(0x59a6f,29,48),(0x24bde5,29,50),(0xfbe33,29,52),(0xa2e2a,31,35),(0x2924b,34,53),(0x1aa6af,35,44),(0x109fa4,35,45),(0x13cfc9,35,49),(0x5bb076,35,50),(0x639a5,35,52),(0x36b594,35,53),(0x129a4c,35,55),(0x517d3,39,46),(8676,40,45),(15539,40,50),(29452,43,44),(23318,43,47),(0x1842dc,44,46),(0x1571bb,44,47),(0x13d104,44,54),(0x1f45e,45,47),(0xfacab,45,51),(30887,45,53),(0x1f2057,46,49),(0x5e9f16,46,50),(0x4636e4,46,52),(0x70a9d,47,50),(43284,51,51),(0x3338d,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(204,![9,-29,0,0,-19,-1,0,8,-1,40,16,-17,-6]),(0x1b0b6,![0,3,0,0,-4,1,2,0,1,2,-2,2,1]),(5464,![2,-2,3,0,1,-3,2,-4,-3,0,0,2,4]),(442,![18,-24,34,0,6,-27,24,-38,-27,2,1,21,40]),(8266,![2,1,-1,0,1,-2,-1,4,-2,1,-4,-3,3]),(591,![25,14,-14,0,14,-24,-7,40,-24,8,-37,-28,33]),(1860,![5,18,24,0,-32,-17,-7,25,-17,-26,40,-6,3]),(49833,![2,1,0,0,-3,-1,1,4,-1,-3,-1,2,-1]),(522,![38,-14,6,0,26,-29,-9,-5,-29,5,-32,-1,40]),(1444,![8,-40,-7,0,-1,3,25,-13,3,13,-9,26,-20]),(16339,![0,0,0,0,4,-1,-1,-1,-1,-3,0,0,1]),(1804,![5,5,-2,0,-40,11,9,8,11,30,1,5,-10]),(99,![31,10,9,0,-22,9,-26,-9,9,-40,-5,22,-18]),(481,![1,-7,20,0,0,-2,17,-40,-2,7,17,14,-1])]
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
theorem conclusion : AffineWireTree.Solves t5817 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5817

namespace W113Vega13.C08.N5818
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5818
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5818.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1621443b0e4bd34c,0x1000100121100,[.raw 2 0x1fdf75f 21 0x12f02053705360a3405320531052c061d040d0f11]⟩,⟨2,0x83a399c85206c2c,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x1300201340209020306]⟩,⟨2,0x64f80539031f646,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020134020904]⟩,⟨2,0x104d77a8c8335bc6,0x1000200110100,[.raw 2 0x1fff5df 23 0x1300205370536052e052c021f041d020e020d0a030a13]⟩,⟨2,0xb555b5b53e0cbde,0x1101021010011,[.raw 2 0x177ddf5 8 0x135020b04013602]⟩,⟨2,0x2d5bab466d32fd4,0x111021010011,[.raw 2 0x357ddf5 21 0x53705360a3405320531052c061d040d0f11012e02]⟩,⟨2,0x3cdb60bef819c9e,0x1000010101112,[.raw 2 0x1ff7757 12 0x1370134012f06012d020a04]⟩,⟨2,0x16eb4a8038cafec4,0x1001100111002,[.raw 2 0x1f5f57f 12 0x137012f012d020a08013402]⟩,⟨2,0x348693f58cd095cc,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x1dbaa8975c1e222,0x1001010111200,[.raw 2 0x1f7757f 8 0x131020133020104]⟩,⟨2,0x1ddef92c446a490,0x111201010001,[.raw 2 0x357ddfd 10 0x12d020a04012e020104]⟩,⟨2,0x3e8ed7473a976b8,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x1816075556bb56,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13602012d0223020c020108]⟩,⟨2,0x36ee03248f283f6,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xeb38cbfcf523dba,0x110011001211,[.raw 2 0x35f5f75 10 0x1340203040130020904]⟩,⟨2,0x183d199f7bddb54,0x110011001112,[.raw 2 0x35f5f57 14 0x13402030401370130012d020a08]⟩,⟨2,0xe3fff35c89284d4,0x1001010201011,[.raw 2 0x1f77f75 28 0x137027d344b3101af30032a052902266423019620321d141b03a915]⟩,⟨2,0xe140c7105e780ea,0x1001010101012,[.raw 2 0x1f77777 23 0x137024b340196334b300b2b052a0b2650211e1d03a911]⟩,⟨2,0x7ab02e406586bf4,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13701340130020a08012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5818.length) := [(0x996459e7173a9fc,3,13),(0xf263003ad6a9148,3,16),(0x1498492c48c9887a,3,40),(0x2b46f9a8562750,3,43),(0x149ebfdad3da3498,6,49),(0x42fdf49b2764be94,9,20),(0x3f5f11696bb69764,9,25),(0xf81550a593364e2,12,43),(0x91fd4ae5fc633500,13,35),(0x17fe5e11e163d5aa,13,50),(0x15a78dca6b84b78c,14,14),(0x12c7404cfd9ad44,14,30),(0x4b913ea35a321d24,14,35),(0xd9cbc337d137376,14,48),(0xf9600c9b05aa03a,14,51),(0x5114d7c0e3507d46,16,47),(0x41fbff890c53db8,16,50),(0x7931801d6b548a4,16,52),(0x166e9efdc401af0,17,17),(0xb57ed53363c7df8,17,44),(0x1a16e04ec1da5086,17,47),(0xb3d4e66b25549fc,17,48),(0xb16ca2cf888e4b1c,18,35),(0x14fe3e5b6c61713c,19,35),(0xc122658a2528f5c,19,44),(0xce583141ef99c7c,20,20),(0xe89d89541ee6684c,20,35),(0x178c788dbc88e800,20,55),(0x698ef83fb9f90f8,22,29),(0x41a2da009d6ae58,22,48),(0xf15daf160cb9e62,24,44),(0x323529345daa1956,24,55),(0xdad9b99e44eb18,26,55),(0x4e7320e69938e98,27,46),(0x19a2f8fb15dafca8,27,55),(0x3a9dc082c6390f5c,29,29),(0x6d37e971042a2458,29,35),(0x170865d728aaad8,29,43),(0x29337dec58f3d8a0,29,44),(0x8ca5232a919f84e8,29,45),(0x3d462cc254b20824,29,48),(0x852e96e11d0bbb4,29,51),(0xb7251502150a7478,29,54),(0x6e46a42bc783f58,30,45),(0x1833969d03f94aac,30,46),(0x56af8c4d13fcfc4,30,52),(0x9152e3ee884f29c,30,55),(0x5d80e57bef6dff4,31,35),(0x31c3339a982b5312,31,55),(0x6b4ee53b89a1b30,35,40),(0x1f370a0253a9008c,37,45),(0x2e18b7c662051bae,37,54),(0xc8b4a3d5b19e1ad,40,50),(0x6fb495c37aab9dd,41,55),(0x6e6f6bb7c7bf36,42,45),(0x35d12c6a77953ca,43,46),(0x1d78242b5099e0,43,51),(0x7dd8dd97b146733,43,55),(0x3cc98be7a6f2dd4b,44,44),(0x33d3bfd531a5ee2,44,45),(0x684d265d6f467311,45,54),(0x8dc0f765e6eb5022,46,49),(0xa46f72712d016f47,46,54),(0xf0c03e0fd06e1093,48,49),(0x8311316588323aa3,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t5818 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5818

namespace W113Vega13.C08.N5821
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5821.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x71a5454,0x1101001010021,[.raw 2 0x177ddfd 6 0x13402012702]⟩,⟨2,0x6e320ad,0x2101001010011,[.raw 2 0x377ddf5 8 0x13402012e020a04]⟩,⟨2,0x602aca5,0x1000200110100,[.raw 2 0x1fff5df 10 0x1300201320207020306]⟩,⟨2,0x1525fe28,0x1000200111100,[.raw 2 0x1fff55f 8 0x12f020132020704]⟩,⟨2,0x150a30c,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0xac60a1f,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x65dfd07,0x1002010110100,[.raw 2 0x1ff75df 8 0x133020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5821.length) := [(2545,0,0),(3389,0,1),(4436,0,2),(5894,0,3),(6872,0,4),(6548,0,5),(5965,0,6),(5797,0,7),(6479,0,8),(5870,0,9),(5412,0,10),(6751,0,11),(4087,0,12),(2170,1,1),(4509,1,2),(5825,1,3),(7827,1,4),(6781,1,5),(5352,1,6),(3742,1,7),(6800,1,8),(7997,1,9),(6453,1,10),(4376,1,11),(6544,1,12),(0x4a252ab4,1,46),(0x9c5bdff4,1,50),(2022,2,2),(5767,2,3),(6706,2,4),(6578,2,5),(5998,2,6),(6493,2,7),(6608,2,8),(5674,2,9),(5248,2,10),(6933,2,11),(3517,2,12),(0xb2df6645,2,46),(2816,3,3),(5833,3,4),(5596,3,5),(5673,3,6),(5643,3,7),(5613,3,8),(5645,3,9),(5667,3,10),(5662,3,11),(5641,3,12),(0x32545002,3,17),(0x2393dc2,3,21),(0xe05424f,3,23),(0x2f28d9f6,3,26),(0x6b1cdfd,3,27),(0x1fc8a989,3,30),(0xf4f3921,3,33),(0x6775a276,3,39),(0x390e4b8,3,40),(0x82393f6,3,41),(2181,4,4),(4954,4,5),(5633,4,6),(6063,4,7),(4865,4,8),(5118,4,9),(5562,4,10),(4929,4,11),(8021,4,12),(0xadc5cce5,4,35),(2529,5,5),(5707,5,6),(6027,5,7),(5078,5,8),(5576,5,9),(5882,5,10),(5108,5,11),(6419,5,12),(2562,6,6),(5282,6,7),(5733,6,8),(0x9bad9bf7,6,9),(5866,6,10),(6025,6,11),(5374,6,12),(0x5d8113c,6,22),(0xfd1204e,6,26),(0x6e0fdace,6,34),(0x8fdf06de,6,45),(0x2f07531a,6,50),(0x11ca0398,6,52),(1842,7,7),(6050,7,8),(5651,7,9),(5997,7,10),(6876,7,11),(5142,7,12),(0xbd1296c0,7,35),(2549,8,8),(5603,8,9),(5902,8,10),(5134,8,11),(6428,8,12),(2107,9,9),(4638,9,10),(6059,9,11),(6795,9,12),(2472,10,10),(6741,10,11),(5415,10,12),(0x128974,10,45),(2892,11,11),(4126,11,12),(0x113d1c9,11,43),(3297,12,12),(0x1b9b880a,13,35),(0x73c41e,13,39),(0x229baa,13,43),(0x24ace5d,13,44),(0x9590332,13,45),(0x1fcf2be3,13,47),(0xa5fb40f,13,48),(0x1fdec7b,14,25),(0x6d1939b,14,39),(0x1761747c,14,46),(0x516f05,16,43),(0x83c532e,16,46),(0x2ea50c28,19,35),(0x17dac5,19,43),(0x346e9414,20,35),(0x5c5b44,20,43),(0x168b153,21,35),(0x95d579,24,43),(0x19c212b,25,32),(0xeef3205,25,49),(0x1f2d672e,27,35),(0x142a94,29,43),(0x2926722,31,31),(0x272a278,31,45),(0x1702525c,31,50),(0x755c36c,32,52),(0x4779def2,33,35),(0xd9ff420,33,46),(0x189a8d97,33,50),(0x330876e,34,43),(0x2a13484,35,38),(0x312aa2,35,41),(0x6db68d1,35,42),(0x2e3c2352,36,45),(0x21fa0b7,39,40),(0x690098ea,39,46),(0x12b9018b3,39,50),(0x1ee00b,40,43),(0x1839332,40,47),(0xf0b18e,43,44),(0x590170,43,48),(0x1c16612,43,52),(0xfc5f2679,45,50),(0x990abce9,46,47),(0x9d34b295,46,51),(0x31693bbd,49,50),(0x97875011,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x21288,![12,-38,32,0,-7,-8,1,-38,-8,40,31,-28,32]),(0xc68dc9,![0,1,0,0,0,0,-1,-4,0,0,1,-1,4]),(0x13bf6f,![5,9,4,0,-2,-2,-12,-38,-2,-1,9,-6,40]),(0x40f96,![19,30,28,0,-40,-17,14,24,-17,-27,-8,9,14]),(0x5d1b8,![22,8,40,0,-15,-13,0,-15,-13,4,22,-28,18]),(0x4911a,![32,-19,24,0,-36,-10,10,25,-10,-27,-1,37,-40]),(0x107659,![1,-4,-9,0,0,-7,-12,40,-7,26,14,-22,-15]),(0x87acf,![3,2,18,0,-3,-2,-27,-40,-2,19,7,-13,33]),(96319,![6,5,2,0,0,-10,5,29,-10,33,16,-40,-2]),(0x6d5b0,![36,27,24,0,-40,-16,-6,15,-16,-20,0,10,4]),(0xee760a,![1,1,1,0,0,0,-1,-2,0,3,1,-4,3]),(0x65e14,![10,5,9,0,-4,-3,-9,-23,-3,33,6,-40,28]),(0x11a670,![17,13,13,0,-33,-17,6,40,-17,14,12,-3,-9])]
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
theorem conclusion : AffineWireTree.Solves t5821 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5821

namespace W113Vega13.C08.N5824
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5824
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5824.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x59ffe,0x1000200111100,[.raw 2 0x1fff55f 8 0x12f020132020704]⟩,⟨2,0x28973,0x1000200110100,[.raw 2 0x1fff5df 12 0x13002013601320127020b08]⟩,⟨2,6291,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,13374,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013402]⟩,⟨2,22239,0x1001001210011,[.raw 2 0x1f7ddf5 16 0x13601320130022302010a0134020b04]⟩,⟨2,38660,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013402]⟩,⟨2,13030,0x1002010111100,[.raw 2 0x1ff755f 6 0x13102013202]⟩,⟨2,0x23449,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,37184,0x1002010110100,[.raw 2 0x1ff75df 8 0x133020132020304]⟩,⟨2,57589,0x111201010001,[.raw 2 0x357ddfd 13 0x1932012b01261907012e020104]⟩,⟨2,46387,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,69455,0x1001001210001,[.raw 2 0x1f7ddfd 14 0x136013201300223080127020b04]⟩,⟨2,16438,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5824.length) := [(2831,0,0),(5693,0,1),(5267,0,2),(5808,0,3),(5732,0,4),(5737,0,5),(6709,0,6),(5688,0,7),(5741,0,8),(7287,0,9),(6159,0,10),(5549,0,11),(5556,0,12),(0x181299,1,1),(5677,1,2),(5819,1,3),(5858,1,4),(5887,1,5),(5942,1,6),(5797,1,7),(5894,1,8),(6026,1,9),(5953,1,10),(5817,1,11),(5731,1,12),(0xa654d,1,14),(0x4959b,1,25),(0x188f57,1,44),(0x3edf2,1,46),(0x11467b,1,50),(0xc73c0,1,54),(2649,2,2),(5830,2,3),(5147,2,4),(6126,2,5),(6728,2,6),(5131,2,7),(6166,2,8),(7320,2,9),(6792,2,10),(6092,2,11),(4669,2,12),(2923,3,3),(5815,3,4),(5840,3,5),(5842,3,6),(5861,3,7),(5859,3,8),(5863,3,9),(5861,3,10),(5851,3,11),(5857,3,12),(0x650bc,3,13),(0x2e39f,3,15),(0x623ed,3,26),(0x66014,3,30),(0x59640,3,31),(0x1b8f36,3,39),(21441,3,40),(0x1995f,3,41),(3936,4,4),(6323,4,5),(4825,4,6),(5464,4,7),(6317,4,8),(4895,4,9),(5725,4,10),(4811,4,11),(5418,4,12),(2919,5,5),(5226,5,6),(6334,5,7),(5840,5,8),(4980,5,9),(5488,5,10),(6046,5,11),(5979,5,12),(3070,6,6),(6045,6,7),(5220,6,8),(5898,6,9),(5304,6,10),(6010,6,11),(7143,6,12),(0x34486,6,35),(2830,7,7),(6296,7,8),(5531,7,9),(6425,7,10),(6019,7,11),(5020,7,12),(2921,8,8),(4974,8,9),(5490,8,10),(6048,8,11),(5949,8,12),(2955,9,9),(4824,9,10),(5432,9,11),(8275,9,12),(0x591dcf,9,35),(2560,10,10),(6364,10,11),(6839,10,12),(3673,11,11),(4805,11,12),(0xdc74a,11,44),(0x492ea,11,46),(0x3b8984,11,47),(2535,12,12),(62084,12,43),(0x9f774,13,35),(23669,13,43),(24849,13,44),(79451,13,45),(0x2f3ce,13,46),(65783,13,47),(0x462a9,14,35),(7227,16,43),(0x13ac58,17,35),(76210,19,35),(0xc0afd,27,35),(50234,29,35),(0xea7fe,29,45),(0x3f56f,30,45),(0x1c812,31,45),(0x3fc45,31,50),(0x4ee24,32,46),(0x13c941,33,35),(0xabe9a,33,46),(0xf59d6,33,50),(0x613bc,33,54),(11530,34,43),(0x1282a2,34,47),(0x386ef,34,53),(0x2782e,35,41),(0x1b785,35,43),(0x500a0,35,51),(0x186b1d,35,54),(0xaa4e9,39,44),(0x2e78a6,39,50),(0x2b022,39,54),(429,43,43),(32396,43,44),(13802,43,46),(25465,43,50),(0x397797,45,50),(0x227d5d,45,54),(0x117c40,46,47),(83134,46,48),(0x331ea2,46,51),(0x79053,46,53),(0x185452,47,54),(0x240193,49,50),(0x196ffc,49,54),(0x1ea8f8,50,51),(0x58363,50,53),(0x3b4b8,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(78972,![2,0,2,0,-1,-1,1,-4,-1,2,-1,-1,4]),(69,![17,0,25,0,-13,-10,5,-36,-10,18,-10,-8,40]),(0x3fa60,![2,0,1,0,-4,-1,1,3,-1,1,0,1,-2]),(186,![18,-3,15,0,-40,-7,7,30,-7,12,2,9,-24]),(778,![35,3,1,0,-24,2,5,-40,2,3,8,-23,10]),(259,![21,4,40,0,-1,-14,-24,11,-14,-35,-29,10,40]),(2109,![1,0,-11,0,-5,0,0,38,0,5,9,-4,-40]),(471,![2,0,-2,0,-1,-1,2,-1,-1,4,1,-4,1]),(662,![17,0,-23,0,-9,-6,24,-5,-6,35,5,-40,13]),(1170,![3,0,8,0,-40,-7,22,3,-7,9,7,30,5])]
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
theorem conclusion : AffineWireTree.Solves t5824 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5824

namespace W113Vega13.C08.N5826
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5826
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5826.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x263ed,0x1000200110100,[.raw 2 0x1fff5df 10 0x1300201320207020306]⟩,⟨2,0x6cf92,0x1000200111100,[.raw 2 0x1fff55f 8 0x12f020132020704]⟩,⟨2,47518,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,9751,0x1101021010011,[.raw 2 0x177ddf5 8 0x137020b04013402]⟩,⟨2,46306,0x10120101100,[.raw 2 0x3ddf75f 8 0x134020137020b04]⟩,⟨2,4164,0x1101001210011,[.raw 2 0x177ddf5 14 0x1370132012f0223020b0a013402]⟩,⟨2,22248,0x1101201010011,[.raw 2 0x177ddf5 12 0x1370132012f020b08013402]⟩,⟨2,85777,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x137020134020b04]⟩,⟨2,29475,0x111201010001,[.raw 2 0x357ddfd 13 0x1932012b01261907012e020104]⟩,⟨2,57135,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,17652,0x1001011011021,[.raw 2 0x1f75d7d 8 0x137020304013602]⟩,⟨2,62772,0x110100120100,[.raw 2 0x35df7df 13 0x1936012b012619070137020304]⟩,⟨2,14195,0x110100121100,[.raw 2 0x35df75f 13 0x1936012b012632031909013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5826.length) := [(1110,0,0),(4078,0,1),(3585,0,2),(4872,0,3),(8087,0,4),(4779,0,5),(3464,0,6),(5343,0,7),(4927,0,8),(3829,0,9),(6057,0,10),(5036,0,11),(4296,0,12),(2167,1,1),(4609,1,2),(4832,1,3),(5861,1,4),(4707,1,5),(4102,1,6),(5275,1,7),(4687,1,8),(4583,1,9),(5491,1,10),(4798,1,11),(4564,1,12),(0x3a5e21,1,35),(0x132f2d,1,45),(0x16d667,1,46),(0x118ab3,1,50),(97613,1,52),(1986,2,2),(4822,2,3),(6288,2,4),(5152,2,5),(3981,2,6),(4896,2,7),(5074,2,8),(4428,2,9),(5598,2,10),(4581,2,11),(4465,2,12),(0x8e2399,2,35),(2418,3,3),(4853,3,4),(4888,3,5),(4864,3,6),(4863,3,7),(4807,3,8),(4854,3,9),(4841,3,10),(4852,3,11),(4885,3,12),(0x1afd9f,3,16),(0x53032,3,19),(0x1355f7,3,23),(0x2896b,3,24),(0x1538cd,3,27),(0x7ea04,3,39),(65669,3,41),(0x92237,3,44),(846,4,4),(4568,4,5),(5715,4,6),(4300,4,7),(4718,4,8),(5094,4,9),(3910,4,10),(4495,4,11),(5015,4,12),(2316,5,5),(5291,5,6),(5563,5,7),(4579,5,8),(5012,5,9),(4536,5,10),(5318,5,11),(4803,5,12),(2243,6,6),(4575,6,7),(5287,6,8),(5511,6,9),(5375,6,10),(4744,6,11),(4794,6,12),(348,7,7),(5529,7,8),(5512,7,9),(4976,7,10),(3673,7,11),(7495,7,12),(0x7323f,7,55),(2277,8,8),(4990,8,9),(4502,8,10),(5330,8,11),(4737,8,12),(2625,9,9),(4500,9,10),(5429,9,11),(4599,9,12),(2049,10,10),(5027,10,11),(5089,10,12),(0x11129a,10,45),(2063,11,11),(5158,11,12),(1377,12,12),(48241,12,43),(0x10686b,13,35),(38778,13,43),(59786,13,44),(0x65c3e,13,47),(0x41dcd,13,48),(0x20ca1,13,51),(0x94bea,13,54),(0x2e171,13,55),(0x2fe58,14,45),(0x23027,20,45),(26907,21,35),(79974,25,35),(4070,25,43),(0xcaf8c,26,35),(0x18002e,29,35),(25562,29,43),(13133,29,45),(17107,30,35),(0xebfc4,31,50),(0xcb141,32,35),(0x21850,32,45),(0x59cf3,32,46),(0x49121,34,53),(65858,35,41),(0x490fb,35,44),(0x796f3,35,51),(8000,36,43),(0x679fc,36,49),(0x4edb67,39,50),(1048,40,44),(15426,40,47),(1219,40,54),(1157,43,43),(94164,43,44),(0x2fb13,43,46),(22165,43,50),(0x897ed,44,44),(0x24961,44,46),(0x15f08d,44,55),(4118,45,47),(0x4e3cef,45,50),(0x2ffcf,45,54),(0xa0e38,46,47),(0x45b98c,46,49),(0x2f9fbc,46,53),(0x46c2b9,46,54),(0x25f414,49,50),(0x4b74d,49,55),(0x1d9b50,50,51),(0x1e79ec,50,53),(0x215d31,50,54),(0x2945d,52,55),(0xe69f5,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(78,![12,-30,36,0,-11,-10,18,-40,-10,28,20,-32,29]),(2056,![7,-5,11,0,-3,-5,-4,-38,-5,6,1,1,40]),(228,![38,18,29,0,-40,-13,31,19,-13,-4,-31,15,4]),(692,![31,-17,21,0,-29,-14,-9,40,-14,17,3,8,-30]),(742,![40,15,8,0,-39,10,2,-40,10,11,-4,-23,13]),(2383,![12,-5,0,0,-17,-4,3,40,-4,-1,7,1,-32]),(826,![18,17,17,0,-40,-4,17,-8,-4,-4,-9,17,16]),(513,![33,15,12,0,11,-13,-33,-6,-13,-40,14,-17,2])]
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
theorem conclusion : AffineWireTree.Solves t5826 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5826

namespace W113Vega13.C08.N5828
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5828
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5828.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x795a8,0x1000200111100,[.raw 2 0x1fff55f 8 0x12f020132020704]⟩,⟨2,0x1c6be,0x1000200110100,[.raw 2 0x1fff5df 10 0x1300201320207020306]⟩,⟨2,39064,0x1101001210011,[.raw 2 0x177ddf5 29 0x23381e32012b46230221021d021a0e1902130c110e0e32014619013402]⟩,⟨2,54949,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013402]⟩,⟨2,0x31086,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,87512,0x1002010111100,[.raw 2 0x1ff755f 6 0x13102013202]⟩,⟨2,4159,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5828.length) := [(4125,0,0),(6796,0,1),(8374,0,2),(8248,0,3),(6220,0,4),(7856,0,5),(8854,0,6),(8716,0,7),(7904,0,8),(8182,0,9),(8243,0,10),(9233,0,11),(7516,0,12),(4434,1,1),(7595,1,2),(8042,1,3),(7244,1,4),(8045,1,5),(7838,1,6),(8062,1,7),(8069,1,8),(7876,1,9),(8169,1,10),(8727,1,11),(7614,1,12),(0xf0657,1,13),(0x1043c7,1,35),(0x421ab3,1,46),(0x69c6d7,1,50),(4267,2,2),(7875,2,3),(6742,2,4),(7775,2,5),(7690,2,6),(8932,2,7),(7751,2,8),(7258,2,9),(7577,2,10),(7753,2,11),(7652,2,12),(0x5403ae,2,35),(0x4e0bb3,2,46),(0x15f2d3,2,50),(3877,3,3),(8033,3,4),(7742,3,5),(7740,3,6),(7729,3,7),(7690,3,8),(7711,3,9),(7711,3,10),(7742,3,11),(7727,3,12),(0x12a13d,3,15),(0x2071fc,3,19),(51555,3,20),(0x75a4a,3,23),(0x860d1,3,24),(0x93213,3,26),(91438,3,27),(0x66e67,3,28),(0x10554f,3,30),(0x312e5,3,31),(4975,4,4),(8436,4,5),(7566,4,6),(7370,4,7),(8418,4,8),(8386,4,9),(8323,4,10),(7239,4,11),(8706,4,12),(3936,5,5),(7472,5,6),(7818,5,7),(7864,5,8),(7640,5,9),(7625,5,10),(7310,5,11),(7927,5,12),(4332,6,6),(7296,6,7),(7466,6,8),(8408,6,9),(8059,6,10),(8513,6,11),(7132,6,12),(13524,6,49),(0x72b78,6,51),(4492,7,7),(7832,7,8),(7058,7,9),(6643,7,10),(7141,7,11),(7624,7,12),(30277,7,45),(3924,8,8),(7642,8,9),(7623,8,10),(7302,8,11),(7919,8,12),(4304,9,9),(8145,9,10),(8021,9,11),(7436,9,12),(9914,9,43),(0x2efe2,9,45),(4109,10,10),(7870,10,11),(8025,10,12),(4797,11,11),(6769,11,12),(4266,12,12),(0x279fe,12,35),(0x154a1f,13,35),(0x1d450,13,39),(89047,13,44),(0x29371,13,45),(0x86bc9,13,47),(0x3a611,13,48),(1567,13,51),(27509,13,54),(0x5a928,14,45),(0x43d40,14,46),(0x3294d,16,35),(0xeee25,19,35),(0xbd9ce,20,35),(2508,20,43),(34240,20,53),(70563,25,39),(32828,25,43),(98246,25,44),(0x1ba09,25,47),(0x60e77,25,49),(0x31ec1,25,53),(0x288e8,25,54),(65997,25,55),(0x855c8,27,35),(6904,29,43),(72367,29,52),(0xde930,33,35),(59314,33,46),(68540,35,38),(30552,35,41),(58376,35,42),(1009,38,43),(0x7a480,39,45),(0x451ae7,39,50),(44272,39,56),(431,40,43),(9796,43,44),(42631,43,50),(53809,43,56),(0x43785,44,53),(0x70e2f,44,56),(0x694a70,45,50),(0xa644d,45,52),(0x140e3a,46,48),(0x22f836,46,49),(0x1454f0,46,53),(0x9f394,46,54),(0x3cdd4,48,53),(0x1b883c,48,56),(0x237a94,49,50),(0x25237b,50,53),(0x17311b,50,54),(0x11c600,52,52),(0x586fa,52,56),(0x3b9af,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(165,![8,-23,14,0,-3,-3,15,-40,-3,15,20,-29,34]),(1043,![18,10,31,0,-12,-4,6,-40,-4,5,-4,-14,31]),(102,![39,-22,23,0,-40,-8,24,29,-8,10,-15,8,-24]),(3046,![1,4,8,0,-2,-4,-10,-34,-4,6,8,-8,40]),(953,![34,3,34,0,-40,-8,-10,11,-8,-33,-9,12,5]),(63,![18,11,-11,0,-9,-10,24,-28,-10,16,14,40,-17])]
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
theorem conclusion : AffineWireTree.Solves t5828 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5828

namespace W113Vega13.C08.N5829
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5829
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5829.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x134ad980118f1ad512,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x130020138020b020306]⟩,⟨2,0x5c396a8f1f318a3a6,0x1000200110100,[.raw 2 0x1fff5df 10 0x1300201320207020306]⟩,⟨2,0x3eda70b9509b33d18,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x33af7f00767e6e0c6,0x1000210101110,[.raw 2 0x1ff7757 13 0x12e0201041932012b01261907]⟩,⟨2,0x21cf434e8a9e0a9f0,0x110100201100,[.raw 2 0x35dff5f 23 0x1370201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x17b0bf05c0e98120e,0x1002010110100,[.raw 2 0x1ff75df 8 0x133020132020304]⟩,⟨2,0x1a5ec289030653df4,0x110200101100,[.raw 2 0x35ff75f 23 0x137020538052f0f2e052d041d0219040d0a030a010a13]⟩,⟨2,0x26ef2aa3d55ebe812,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013702]⟩,⟨2,0xc1e8f483deab9f4e,0x1001211010011,[.raw 2 0x1f75df5 23 0x538052f0f2e052d041d0219040d0a030a010a13013702]⟩,⟨2,0x13ec25a2772591c9e,0x111201010001,[.raw 2 0x357ddfd 13 0x1932012b01261907012e020104]⟩,⟨2,0x1f2194499c23e6ac2,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5829.length) := [(0x28d99ec9291479534,1,19),(0x2b2cd18ab1a84217c,1,21),(0x4a3211926b81647d20,1,25),(0x2d3ef1ac64925b80,1,33),(0x4fa0eac894c3b044,1,41),(0x12451acdb5613ad9e,1,42),(0x5c974c08c29c48240,3,17),(0x11609611aa513c96cc,3,18),(0x3e319159ea4e9b15c,3,26),(0x6ca5078dc1dff94b4,3,33),(0x83170bb422e473486,3,42),(0x15d5d67d3f3fd4fca2,13,48),(0x188b938c5ec8b08b6,13,54),(0x3778e39f8a578a54c,14,14),(0x1980810f7b758bab44,14,35),(0x28bcb7397a142c3ee,14,46),(0x4b8fa0f0d01099b68,16,54),(0x803e6f467aa84786e,17,47),(0x1336445cf93f4e8554,18,35),(0x916710804edfbae48,18,56),(0x20600111be5394044,20,35),(0x22fca7100524c4ea0,21,56),(0x2b18bb412af5cac0a,22,56),(0x96fa6689561b5e9a,23,43),(0xb6ddda1180678c876,23,44),(0x2469ac30bc6c1ebf0c,24,35),(0x15f6d5cd908fc29a,24,43),(0x34f186e165f80c0c,25,43),(0x1aaf9a2f1017840ca,25,47),(0x7642b7bd3ad6f3144,25,49),(0x7642b7bd3ad6f3144,25,53),(0x369f6acb05bf45008,25,56),(0xc33d3b9a0b3839fca,26,50),(0xaefae669964b0362a,27,45),(0x1c9907530c2182a8b0,27,46),(0x7c5d546b039b19d1a,27,50),(0x35c31ed5c6f9a0ffb6,29,44),(0x12b70e08caa969c6da,29,48),(0x24a28c4ecc5ec71466,29,52),(0xba161f32b4fcc2cb2,29,54),(0x403f77ef751a37073c,30,46),(0x51f4571e5264f0e20,30,50),(0x23647eaf35bbd284ca,31,50),(0x6232c49ef09746156,31,54),(0x16fed4337a93fd7b6,31,55),(0x2b18bb412af5cac0a,31,56),(0x15f6d5cd908fc29a,32,43),(0x4af9098504ce96faa,32,47),(0x266fac41d85157ff50,33,35),(0x65d4e095c58173abc,33,50),(0x49bf3916a6f2dea66,35,38),(0x1694a511f84ca034c,35,40),(0x6776edbf5d800dffc,35,42),(0x1471716a5baf72e86,38,46),(0x7cd4ac8998c0e098,38,48),(0x1db523bfa5186a22,39,43),(0x1743b4d0ad1137e0,41,43),(0x2d106ebb144d735a,41,54),(0x978b7ecf0ea1b1e1,42,45),(0xa2a0bacd18b56b,42,56),(0x42b4c91585eb687,43,43),(0x315163afb7d86cae,43,44),(0x323fb5a6733ec3c0b,43,46),(0x14d8f7864cd807400,43,47),(0xa5bc25e6e8a3d6e2,43,48),(0x5169ab0ccf42bf61,43,52),(0x413d517d218f3db14,44,50),(0xcc4ecb7fd1f2c1ee6,44,52),(0x192ab9a4ff3c011b1a,45,50),(0x8a39dcd86e1c2bea13,46,49),(0x1664cefe36a55da803,46,51),(0x1268ad7012f8701478,46,56),(0x2d1df66a4c228b2f8,47,47),(0x29e3c7d8ac20d2c33a,48,48),(0xbb6e97cc8c0479729,48,51),(0x56b11c1a1850c4f2a6,50,51),(0x466ee91b53a63aa9db,50,56),(0xabe2aaf6a584d4b2a,52,52),(0xc8b853fef95ad94c7,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5829 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5829

namespace W113Vega13.C08.N5831
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5831
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5831.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1f73c755,0x1000200111100,[.raw 2 0x1fff55f 23 0x12f02053505340532052e052d021e021b0219040d0f13]⟩,⟨2,0x2cfb2cc,0x1000200110100,[.raw 2 0x1fff5df 23 0x130020536053505340532052c041f0217020e020d0f13]⟩,⟨2,0x29e426b,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013402]⟩,⟨2,0xe509c20,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x577ae6d,0x1002010110100,[.raw 2 0x1ff75df 8 0x133020135020604]⟩,⟨2,0x2d3ee20,0x1001010121010,[.raw 2 0x1f77777 26 0x136020196320196300d2b012a07260a213c203c1f3c0e02c513]⟩,⟨2,0x1cd4c8,0x1001010211010,[.raw 2 0x1f77d77 33 0x13602193506b93206d22e242b152a06d22302f2200a1f0a150a1201aa0e079d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5831.length) := [(0x9976e,0,0),(0x132b9f,0,1),(0x132bfd,0,2),(0x132fc9,0,3),(0x1330b3,0,4),(0x132fea,0,5),(0x132f6b,0,6),(0x132f67,0,7),(0x132fcb,0,8),(0x132ea7,0,9),(0x132f8e,0,10),(0x132fb3,0,11),(0x132f47,0,12),(0x997dc,1,1),(0x1330ea,1,2),(0x132f5d,1,3),(0x132ad4,1,4),(0x132e70,1,5),(0x132fac,1,6),(0x1331bc,1,7),(0x132eab,1,8),(0x133100,1,9),(0x132fad,1,10),(0x132fd2,1,11),(0x132e88,1,12),(0x5bd60ef,1,53),(0x99872,2,2),(0x132f4b,2,3),(0x132bba,2,4),(0x132f33,2,5),(0x63e1b6,2,6),(0x132d4a,2,7),(0x132f60,2,8),(0x132f6a,2,9),(0x132f07,2,10),(0x132fd6,2,11),(0x133122,2,12),(0x39a947fa,2,50),(0x9971d,3,3),(0x132f9a,3,4),(0x132e3d,3,5),(0x132e49,3,6),(0x132e55,3,7),(0x132e3e,3,8),(0x132e22,3,9),(0x132e47,3,10),(0x132e44,3,11),(0x132e6b,3,12),(0x52746aba,3,15),(0x3101ec5b,3,19),(0xaa55e81,3,21),(0x2acf0801,3,23),(0x422d93f,3,25),(0x18207049,3,26),(0x13006663,3,27),(0x446e966,3,30),(0x997da,4,4),(0x132f6b,4,5),(0x132f18,4,6),(0x133150,4,7),(0x132f54,4,8),(0x13306c,4,9),(0x132f2f,4,10),(0x132f44,4,11),(0x132dec,4,12),(0x996fe,5,5),(0x132e51,5,6),(0x132ff8,5,7),(0x132deb,5,8),(0x132ef5,5,9),(0x132e53,5,10),(0x132e93,5,11),(0x132d9d,5,12),(0x99751,6,6),(0x132e70,6,7),(0x132e42,6,8),(0x132e8a,6,9),(0x132e7d,6,10),(0x132e4e,6,11),(0x132e60,6,12),(0x317610e4,6,31),(0x345ab876,6,45),(0x2334fe9b,6,49),(0x2988e8f6,6,53),(0x996a3,7,7),(0x132fe1,7,8),(0x1329fc,7,9),(0x132f35,7,10),(0x132c3c,7,11),(0x132c90,7,12),(0x996eb,8,8),(0x132ef6,8,9),(0x132e4e,8,10),(0x132e88,8,11),(0x132d86,8,12),(0x99650,9,9),(0x132e11,9,10),(0x132eb8,9,11),(0x133142,9,12),(0x9971f,10,10),(0x132ead,10,11),(0x132db5,10,12),(0x9969d,11,11),(0x132fa4,11,12),(0x998de,12,12),(0x3de98e3f,13,35),(0x9f7e4aa,13,45),(0x2c62c75c,13,47),(0x2747b1a,13,49),(0x174d46cf,13,52),(0xfb3e903,13,54),(0x5e4cf54,14,31),(0x2a128f,14,43),(0x2052861e,14,46),(0x2b7b002d,15,35),(0x17435172,17,35),(0x1cd04099,19,35),(0x20a41bea,20,35),(0x38a2135d,23,35),(0x1aa5eed7,24,35),(0xf321637,25,49),(0x3cffa008,27,35),(0x423a9b,29,35),(0x1f62c01e,29,45),(0xd1842da,29,54),(0x29fd1df,30,44),(0x1c38443,30,54),(0x3a0c2da2,31,46),(0x3a14b7f9,31,50),(0x9287d03,31,52),(0xeef0ed9,31,54),(93112,32,40),(0x36e46db,32,45),(0x6bab07,32,54),(0x3b60a34f,33,35),(0x5574d4,33,40),(0x22237225,33,46),(0xe41c39f,33,50),(0xa9b3e6c,33,53),(0x71517af,35,42),(0xbdf5a5,35,43),(0x6381d0b,35,53),(0x81a0058f,36,45),(0x38e2bd98,36,54),(0x75de6,38,43),(0x22c54881,39,46),(0xed6e7389,39,50),(0x1544493f,39,53),(0x55b76,40,43),(0x39e1d68,40,47),(0x618e45,43,45),(0x8a3dbc,43,50),(0x744198,43,53),(0xe309e10,44,52),(0x1142267e7,45,50),(0x28359fb7,45,52),(0x3b0786c9,45,54),(0xe4665717,46,47),(0x1b4f0ec1,46,49),(0xf6075cb7,46,51),(0xfd73554,46,52),(0x580a5b35,49,50),(0x962cbdc9,50,51),(0x2bbaff62,50,52),(0x29779a00,52,52),(0x35bd778c,52,54),(0x26cdcf2e,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x20ad7,![10,-14,21,0,-10,-5,0,-22,-5,40,14,-32,19]),(0x104646cc,![0,2,0,0,1,1,0,-4,1,-2,0,-1,2]),(0x2d948,![5,-17,3,0,-14,-10,0,40,-10,24,-2,10,-17]),(23378,![25,35,-18,0,-40,17,0,2,17,5,-4,-19,-17]),(0x21d2a1,![4,3,-18,0,5,4,0,38,4,-19,3,-4,-40]),(0x3b97d3c,![3,1,1,0,-4,-1,0,3,-1,1,-4,2,1]),(0x589ae,![6,-31,9,0,17,3,-40,-4,3,-23,-15,3,3])]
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
theorem conclusion : AffineWireTree.Solves t5831 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5831

namespace W113Vega13.C08.N5832
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5832.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xc1f806d,0x1000200110100,[.raw 2 0x1fff5df 25 0x1300214350a34052e0a2c061f04190218020e060d14061915]⟩,⟨2,0xaf85598,0x1000200111100,[.raw 2 0x1fff55f 23 0x12f02053505340532052e052d021e021b0219040d0f13]⟩,⟨2,0x54dd11a,0x1000100210100,[.raw 2 0x1fdfddf 31 0x13002503537344b2c012801d2231e1f0a1e20190816160e140d3c03019b19]⟩,⟨2,0xbc2a9c,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013402]⟩,⟨2,0xafa6e4a,0x1001010110200,[.raw 2 0x1f775ff 10 0x1330201360203020106]⟩,⟨2,0xf00a53e,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x1becdfd,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013402]⟩,⟨2,0x2bf16c0,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5832.length) := [(0x8b26f,0,0),(0x116549,0,1),(0x116591,0,2),(0x1164b3,0,3),(0x1163f4,0,4),(0x116458,0,5),(0x11629e,0,6),(0x116373,0,7),(0x11645f,0,8),(0x11637d,0,9),(0x116223,0,10),(0x116650,0,11),(0x1167f1,0,12),(0x8b266,1,1),(0x11664f,1,2),(0x1164db,1,3),(0x116337,1,4),(0x116479,1,5),(0x11638b,1,6),(0x1163b8,1,7),(0x116460,1,8),(0x1162cc,1,9),(0x116334,1,10),(0x11659f,1,11),(0x116718,1,12),(0xa77aac1,1,13),(0x2e1bd12c,1,44),(0xf966d679,1,50),(0x4375ab66,1,53),(0x8b1e3,2,2),(0x1164b6,2,3),(0x11650d,2,4),(0x11645a,2,5),(0x11656f,2,6),(0x1164cd,2,7),(0x116416,2,8),(0x116535,2,9),(0x11656c,2,10),(0x11638d,2,11),(0x1163df,2,12),(0x7a692,2,53),(0x8b229,3,3),(0x11648d,3,4),(0x1164a0,3,5),(0x1164a8,3,6),(0x116485,3,7),(0x11646c,3,8),(0x116487,3,9),(0x116497,3,10),(0x1164a6,3,11),(0x1164a0,3,12),(0xe79dee0,3,26),(0x6a9cb3f,3,28),(0x38ca91fd,3,30),(0xe658271,3,37),(0xf1fb53e,3,39),(0x30c73bc,3,41),(0x28e97e3,3,42),(0x8b26a,4,4),(0x11653d,4,5),(0x116484,4,6),(0x1163db,4,7),(0x116532,4,8),(0x116381,4,9),(0x11649d,4,10),(0x11647e,4,11),(0x11648b,4,12),(0x8b269,5,5),(0x1164f7,5,6),(0x1163ee,5,7),(0x116507,5,8),(0x116437,5,9),(0x116561,5,10),(0x1163fd,5,11),(0x1163b9,5,12),(0x8b102,6,6),(0x116519,6,7),(0x116508,6,8),(0x116513,6,9),(0x116281,6,10),(0x116634,6,11),(0x116655,6,12),(0x7ae6384,6,25),(0x2813fcd4,6,26),(0x27b7757a,6,31),(0x2d5eb1db,6,53),(0x8b41f,7,7),(0x11641a,7,8),(0x116800,7,9),(0x1164cb,7,10),(0x116544,7,11),(0x116268,7,12),(0x8b289,8,8),(0x11644d,8,9),(0x11656b,8,10),(0x116407,8,11),(0x1163ed,8,12),(0x8b393,9,9),(0x1164c9,9,10),(0x11656e,9,11),(0x1162a4,9,12),(0x8b19a,10,10),(0x1165cd,10,11),(0x116571,10,12),(0x63b63049,10,45),(0x8b1f4,11,11),(0x1163c4,11,12),(0x8b2d6,12,12),(0x2911ee0,12,43),(0x5847f3ae,13,35),(0x3571d86,13,44),(0x1142086,13,45),(0x2578610f,13,47),(0x1115bf28,13,49),(0x1ce5cf7f,14,46),(0x1d8cbec5,15,35),(0x9d7e83b,16,46),(0x1371a741,17,35),(0x1c2b5eaf,19,35),(0x4419305b,20,35),(0x3b45d7a,20,45),(0x1db41c84,23,35),(0xb116dd,25,33),(0xa32e448,25,45),(0xd414ec5,25,47),(0x1820272e,25,49),(0x17b01077,25,51),(0x6739aa2,25,52),(0xc1df6c,25,54),(0x16a465ec,26,35),(0x1d804305,27,35),(0x157e6f75,30,46),(0xd0c00f2,31,35),(0x2613da3a,31,46),(0x3357ed03,31,50),(0xcec748c,31,53),(0xb063a9,32,44),(0x5465f5c,32,46),(0x526f6166,33,35),(0x2077062e,33,46),(0x1124cdc,35,41),(0x5f76d52,35,42),(0x7877bb,39,40),(0x504cb51,39,46),(0x9f4e3251,39,50),(0x166176f0,39,53),(0x160b787,40,47),(0x96026c,40,49),(0x23d31c,40,52),(0x365bf53,43,44),(0x35e6b5b,43,53),(0x24ff34b4,44,44),(0x88c3ab2,44,47),(0xa359dca,44,48),(0xbfa9e1c,44,49),(0xd08fc93b,45,50),(0x45b4e5,45,52),(0x2a602f0,45,53),(0x94360ba7,46,48),(0xe5966356,46,49),(0x5a7c363,46,53),(0x1155d04c,48,53),(0x1c7d3255,49,50),(0x673bbbdf,49,53),(0x40d391ca,50,51),(0x74bf468,51,53),(0x21d8a4d,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb40751,![0,2,-2,0,1,1,0,3,1,-4,-2,2,-3]),(0x1dfd9a,![9,11,-5,0,13,7,-5,-40,7,-33,0,-9,20]),(0x4eff3,![37,-4,25,0,-40,-13,29,3,-13,-22,8,9,4]),(77489,![25,22,-35,0,21,-3,39,-2,-3,11,40,-35,-37]),(0x22d227,![16,2,-13,0,-6,-2,4,40,-2,-25,-2,3,-32]),(0xc8fd3,![40,19,23,0,-35,-19,6,-5,-19,-20,-17,20,34]),(0xf7165,![10,9,-15,0,40,-16,-15,20,-16,5,-27,-24,24])]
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
theorem conclusion : AffineWireTree.Solves t5832 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5832

namespace W113Vega13.C08.N5833
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5833
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5833.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x54d96,0x1000200111100,[.raw 2 0x1fff55f 8 0x12f020132020704]⟩,⟨2,32293,0x1000200110100,[.raw 2 0x1fff5df 10 0x1300201330209020706]⟩,⟨2,61211,0x1001200110100,[.raw 2 0x1f7f5df 10 0x1300209040133020704]⟩,⟨2,79779,0x111001210011,[.raw 2 0x357ddf5 27 0x12a02b62314200a1e481d0a1c141a0a160a13140d01cd15012e02]⟩,⟨2,30055,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x2117c,0x110201010011,[.raw 2 0x35fddf5 26 0x19633019630062b01290a213c1e3c1d3c0d02c511012e020904]⟩,⟨2,78585,0x1001010121100,[.raw 2 0x1f7775f 24 0x13102019633019630062b01290a213c1e3c1d3c0d02c511]⟩,⟨2,53290,0x1000100210100,[.raw 2 0x1fdfddf 12 0x13002013302230209020708]⟩,⟨2,34169,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x24048,0x1001210101100,[.raw 2 0x1f7775f 26 0x12e020904019633019630062b01290a213c1e3c1d3c0d02c511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5833.length) := [(17001,0,0),(34039,0,1),(33800,0,2),(34016,0,3),(34314,0,4),(34143,0,5),(33817,0,6),(34108,0,7),(34129,0,8),(34009,0,9),(34232,0,10),(33858,0,11),(33567,0,12),(17111,1,1),(34097,1,2),(33959,1,3),(33935,1,4),(33942,1,5),(0xafa24,1,6),(33993,1,7),(33974,1,8),(33978,1,9),(33951,1,10),(34143,1,11),(34102,1,12),(0x33f32,1,25),(59476,1,40),(16917,2,2),(34001,2,3),(34365,2,4),(34117,2,5),(33767,2,6),(33737,2,7),(34166,2,8),(33736,2,9),(34130,2,10),(34042,2,11),(34020,2,12),(0x704e9,2,14),(17022,3,3),(34055,3,4),(34049,3,5),(34014,3,6),(34015,3,7),(34031,3,8),(34046,3,9),(34012,3,10),(34013,3,11),(34060,3,12),(12181,3,38),(16730,4,4),(33773,4,5),(34606,4,6),(34132,4,7),(33738,4,8),(34439,4,9),(33748,4,10),(34259,4,11),(34509,4,12),(16989,5,5),(34177,5,6),(34253,5,7),(33974,5,8),(34191,5,9),(33989,5,10),(33994,5,11),(33971,5,12),(16816,6,6),(33667,6,7),(34186,6,8),(33674,6,9),(34163,6,10),(0x113969,6,11),(33966,6,12),(0x71521,6,34),(17489,7,7),(34273,7,8),(34141,7,9),(34268,7,10),(33614,7,11),(32645,7,12),(16997,8,8),(34217,8,9),(33971,8,10),(34002,8,11),(33973,8,12),(16949,9,9),(34225,9,10),(33775,9,11),(33460,9,12),(17041,10,10),(33860,10,11),(33913,10,12),(17141,11,11),(34437,11,12),(4869,11,38),(51429,11,43),(0x5a89e,11,46),(17697,12,12),(5608,12,43),(0xe20fc,12,49),(0x26e20,13,32),(43987,13,33),(0x1f7804,13,35),(16334,13,43),(0x5d78a,13,45),(74120,13,47),(0x17fefd,13,49),(0x115513,13,51),(7171,14,22),(55994,14,31),(0x455c9,14,39),(0x615dd,14,46),(0x204d5,15,35),(72815,15,46),(40493,15,51),(0x36b60,17,35),(0x6ba6e,18,35),(17927,19,35),(0x81933,20,35),(8106,21,45),(40750,23,35),(0x1c0a9,23,45),(82259,24,45),(0xfa993,24,51),(31555,25,39),(48840,25,44),(97219,25,45),(0x36e40,25,49),(0x833fb,26,35),(44619,27,45),(0xc6e25,28,35),(67404,28,45),(0xcb267,29,45),(0x1b291,29,51),(0x2fadc,30,35),(0x6b94c,30,50),(0xb5146,30,51),(0x25c44,31,46),(0x1d955,31,50),(0x34557,32,45),(0x10a8b6,32,46),(0x1f265,32,51),(0x27dba5,33,35),(0x291c1,33,45),(0x2ce6d,33,46),(0x10f1c8,33,51),(85159,35,42),(12152,38,45),(31115,38,49),(0xc5991,39,44),(0x1eed6,39,45),(5184,40,44),(10280,40,49),(20587,43,44),(36318,43,46),(34905,43,48),(0x1a586,43,51),(0xa9ff9,44,49),(0x10843c,45,49),(0xaa3f1,46,47),(0x455aab,46,49),(0xdc9ab,48,49),(0xc5070,48,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2161,![11,-7,-5,0,-7,5,-4,33,5,12,12,-19,-40]),(553,![18,-3,22,0,-40,-14,31,17,-14,24,-13,7,17]),(0x205ca,![0,1,0,0,0,0,-1,4,0,0,-1,1,-4]),(325,![3,-14,0,0,4,-2,6,-39,-2,-4,14,-8,40]),(22009,![1,-2,2,0,0,-1,1,2,-1,-4,-2,3,1]),(72308,![4,2,0,0,2,-3,-1,1,-3,0,0,-2,1])]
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
theorem conclusion : AffineWireTree.Solves t5833 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5833

namespace W113Vega13.C08.N5835
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5835
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5835.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x587c8,0x1000200111100,[.raw 2 0x1fff55f 10 0x12f0201310209020706]⟩,⟨2,0x2a4e9,0x1000100120100,[.raw 2 0x1fdf7df 8 0x130020132020704]⟩,⟨2,57204,0x1001200111100,[.raw 2 0x1f7f55f 10 0x12f0209040131020704]⟩,⟨2,63423,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x198d8,0x110201010001,[.raw 2 0x35fddfd 15 0x1931012b01261907012e0209020106]⟩,⟨2,0x1a731,0x110201010011,[.raw 2 0x35fddf5 26 0x1963101962f062b01290a213c1e3c1d3c0d02c511012e020904]⟩,⟨2,85027,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013102]⟩,⟨2,29658,0x1001010111102,[.raw 2 0x1f7755f 31 0x3a92e03a92c242b012a14260a1f01c81a01b4160a1201aa0e079d15013102]⟩,⟨2,15957,0x111011021011,[.raw 2 0x3575f75 8 0x132020704013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5835.length) := [(20750,0,0),(41710,0,1),(42112,0,2),(41226,0,3),(41663,0,4),(41233,0,5),(41413,0,6),(41521,0,7),(41212,0,8),(41184,0,9),(41595,0,10),(41641,0,11),(41815,0,12),(21065,1,1),(41776,1,2),(41874,1,3),(41647,1,4),(41643,1,5),(41739,1,6),(40391,1,7),(41686,1,8),(41906,1,9),(41439,1,10),(40923,1,11),(41849,1,12),(19064,1,38),(0xbbb24,1,44),(0x164d63,1,45),(0x4b5511,1,46),(0x9506e,1,47),(20521,2,2),(42233,2,3),(41981,2,4),(41497,2,5),(41507,2,6),(42086,2,7),(41528,2,8),(41256,2,9),(41315,2,10),(41414,2,11),(41580,2,12),(0x87341,2,13),(20910,3,3),(41324,3,4),(41591,3,5),(41682,3,6),(40063,3,7),(41614,3,8),(41381,3,9),(41633,3,10),(41604,3,11),(42575,3,12),(0x65b5d,3,13),(0x1097ed,3,24),(0xba51d,3,32),(0x91828,3,39),(2252,3,43),(0x181324,3,48),(20903,4,4),(41135,4,5),(41306,4,6),(41912,4,7),(41076,4,8),(40868,4,9),(41579,4,10),(41860,4,11),(41794,4,12),(20943,5,5),(41829,5,6),(41644,5,7),(41912,5,8),(42177,5,9),(41701,5,10),(41446,5,11),(41302,5,12),(20780,6,6),(41666,6,7),(41823,6,8),(0x1e423c,6,9),(41606,6,10),(0x1685c5,6,11),(41356,6,12),(0x2518f,6,14),(0x1ac6b,6,34),(19852,7,7),(41673,7,8),(42405,7,9),(41918,7,10),(41610,7,11),(41584,7,12),(0xa3f7a,7,50),(20949,8,8),(42206,8,9),(41700,8,10),(41435,8,11),(41333,8,12),(21354,9,9),(41650,9,10),(41256,9,11),(40261,9,12),(0xd143e,9,14),(0x16bc72,9,30),(0x116893,9,32),(99987,9,43),(20822,10,10),(41749,10,11),(41390,10,12),(20933,11,11),(42120,11,12),(27541,11,32),(21274,12,12),(0x11116a,12,48),(0x64167,13,24),(64892,13,32),(0x2161e,13,35),(20531,13,43),(0x6b58c,13,44),(0x26fed,13,50),(53118,14,14),(15075,14,32),(0xdb693,14,35),(0x1cf98,14,45),(0x17f252,14,46),(72958,14,47),(19833,14,48),(0x10d923,14,49),(0x148a67,15,35),(21128,15,50),(0x39fd4,16,35),(0x5dac2,17,35),(6972,17,48),(0x2805a,19,50),(24868,20,35),(0x34cc8,21,35),(0xb3cfc,23,35),(0x1f866,23,50),(4653,24,40),(0xcc14b,24,45),(0x246153,24,46),(0xc81f9,24,49),(0xa7ecf,25,35),(67887,25,45),(0x2a360,25,48),(0xc894c,26,35),(0x4428e,29,44),(2033,30,40),(0x1f9588,30,49),(0x86bc5,32,45),(0x29d71c,32,46),(0x8a807,32,49),(0x170870,33,35),(0x6bbf4,33,50),(92222,35,38),(0xc261f,35,47),(37593,39,44),(0x29f54,39,45),(1071,40,43),(24318,40,50),(39405,41,50),(20945,43,44),(38382,43,45),(0x19b58,43,46),(0x3f363,43,49),(0x23bfd,44,48),(0x1decd,45,48)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(808,![10,10,-15,3,-1,6,-17,40,6,-6,-8,14,-34]),(75476,![4,-1,2,-1,-1,-2,0,1,-2,-1,0,-1,0]),(29171,![1,0,1,2,1,-1,0,-2,-1,-3,0,1,4]),(2761,![5,0,7,20,11,-13,-1,-15,-13,-34,-2,8,40]),(3564,![0,8,-16,24,-4,-1,6,40,-1,-8,-1,-3,1]),(179,![19,-40,-14,-24,26,-9,-10,21,-9,-12,2,19,-8])]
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
theorem conclusion : AffineWireTree.Solves t5835 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5835

namespace W113Vega13.C08.N5837
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5837
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5837.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xc4ac409,0x1000200111100,[.raw 2 0x1fff55f 10 0x12f0201310209020706]⟩,⟨2,0x126e1ab3,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x69707c2,0x1001210101100,[.raw 2 0x1f7775f 26 0x12e02090401963101962f062b01290a213c1e3c1d3c0d02c511]⟩,⟨2,0x1af070,0x111211000011,[.raw 2 0x3575ff5 10 0x1310209020706012f02]⟩,⟨2,0x5c50c07,0x110201010001,[.raw 2 0x35fddfd 15 0x1931012b01261907012e0209020106]⟩,⟨2,0xb55c9d5,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a02290128022614210a1f1e1a66180a140a11029815013102]⟩,⟨2,0x37fadbc,0x101101211000,[.raw 2 0x375dd7f 27 0x12c0214311430142e012b14272823081602150210080e080d2d17]⟩,⟨2,0x1956f7a,0x1010010200111,[.raw 2 0x1df7fd5 27 0x14311430142e012b14272823081602150210080e080d2d17012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5837.length) := [(0xb8282,0,0),(0x170de7,0,1),(0x170dc7,0,2),(0x170b18,0,3),(0x1707b1,0,4),(0x170e58,0,5),(0x170e61,0,6),(0x1709eb,0,7),(0x170e23,0,8),(0x170ba2,0,9),(0x170c1e,0,10),(0x170e12,0,11),(0x170c4a,0,12),(0x522cbb75,0,35),(0xb84f3,1,1),(0x170c1c,1,2),(0x170c97,1,3),(0x170b5a,1,4),(0x170ae8,1,5),(0x17098e,1,6),(0x170ce0,1,7),(0x170b07,1,8),(0x170a25,1,9),(0x170ce7,1,10),(0x170acf,1,11),(0x170a29,1,12),(0x5ed8c3,1,38),(0x48ef8e3,1,44),(0x113c09b9e,1,45),(0x16254f6ea,1,49),(0xb83e0,2,2),(0x170a40,2,3),(0x170d04,2,4),(0x170b35,2,5),(0x170bfc,2,6),(0x170cf3,2,7),(0x170b40,2,8),(0x170dd3,2,9),(0x1709c3,2,10),(0x170a81,2,11),(0x1709de,2,12),(0x36fac011,2,13),(0xb8568,3,3),(0x170b54,3,4),(0x170bfc,3,5),(0x170c77,3,6),(0x170bac,3,7),(0x170c07,3,8),(0x170c7a,3,9),(0x170ae1,3,10),(0x170bad,3,11),(0x170ae1,3,12),(0xb64fdc4e,3,13),(0x1fa12afe,3,16),(0x34b6fa59,3,32),(0xb3364de1,3,33),(0x418d000d,3,39),(0x3d99194,3,43),(0x2a4a3dee,3,47),(0x1d31caee,3,48),(0x11b22cd6,3,49),(0x19b9f8753,3,50),(0x9d467114,3,51),(0xb83d2,4,4),(0x170de3,4,5),(0x170d53,4,6),(0x170cab,4,7),(0x170d99,4,8),(0x170c81,4,9),(0x170c49,4,10),(0x170da9,4,11),(0x1709b4,4,12),(0x2e8d12d0e,4,35),(0xb8504,5,5),(0x170a15,5,6),(0x170b57,5,7),(0x170a13,5,8),(0x170ae7,5,9),(0x170b7c,5,10),(0x170a49,5,11),(0x170c7a,5,12),(0xb84d1,6,6),(0x170bfc,6,7),(0x170a30,6,8),(0x170a92,6,9),(0x170bf5,6,10),(0x170a75,6,11),(0x170bdd,6,12),(0x146652c3,6,14),(0xb849d,7,7),(0x170b54,7,8),(0x170a6d,7,9),(0x170b17,7,10),(0x170bd9,7,11),(0x170edb,7,12),(0xb850f,8,8),(0x170ae6,8,9),(0x170b99,8,10),(0x170a60,8,11),(0x170c81,8,12),(0xb851c,9,9),(0x170c39,9,10),(0x170bb3,9,11),(0x170d42,9,12),(0xe786af,9,14),(0xddac16,9,29),(0xf3d4dd5,9,32),(0x875eb87f,9,35),(0x4bc8262,9,43),(0x8095dc66,9,45),(0x132748f8f,9,51),(0xb854b,10,10),(0x170b8c,10,11),(0x170aec,10,12),(0x2134de8d6,10,35),(0xb84bd,11,11),(0x170be6,11,12),(0x1a52aad2,11,32),(0x1024bc371,11,35),(0x5ed419a7,11,51),(0xb83f7,12,12),(0x8993ee4,12,32),(0x4fae50b,13,24),(0x310e70d2,13,45),(0x34296680,13,46),(0xb0056fe,13,47),(0xbfa59e0,13,51),(0x3640952,14,14),(0x23a0b46,14,21),(0x2efb7c6,14,27),(0x3991751,14,29),(0x606c86,14,32),(0x251f8b66,14,35),(0x1b78e87e,14,39),(0x10098836,14,48),(0x42274d2a,14,49),(0x9d94afa,14,50),(0x1afc3e9,16,35),(0x1849acd6,17,35),(0x1427a27b,19,35),(0x1b8d2635,22,35),(0xc8237,22,43),(0x346c882,24,45),(0x456c888,24,48),(0x702c1c3,24,49),(0x2e757653,24,50),(0xccd2eca,24,51),(0x8a40a8e,29,29),(0x332f4d5,30,35),(0x445f0d16,32,45),(0x7471731e,32,46),(0x5a67e482,32,49),(0x31274098,33,35),(0x6e5020,34,51),(0x85262370,35,51),(0x1294be,38,43),(0xcdb111,38,51),(0x328ab03d,39,49),(0x34376fa,43,45),(0x47752e,43,46),(0xca30c61,43,49),(0x103a685,43,51),(0x2015eb9a,47,47),(0xfb95088,47,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(8474,![15,-22,-11,-2,-20,6,-5,37,6,13,17,-20,-40]),(0x4965c,![33,-36,39,26,12,-21,-39,4,-21,-40,24,-8,17]),(0x6cac51d,![2,-3,0,-2,3,-1,0,1,-1,3,-4,-2,2]),(0xb2164f0,![0,1,-1,0,-2,1,1,0,1,3,1,-2,-4]),(56627,![9,28,-9,13,-24,3,-14,18,3,-40,12,12,-22]),(0x5f08275,![4,0,-1,-2,2,-1,-1,-2,-1,-1,-1,-1,-1]),(0xe6c8b,![13,-15,-15,-1,-20,7,-3,31,7,8,-9,19,-40]),(0x8b9fe,![1,38,-23,-5,5,5,21,-40,5,38,16,1,-35]),(0x3f04d,![16,32,-4,17,-28,-1,-28,2,-1,-40,39,-19,-14]),(0x75c86,![40,-4,-25,-1,31,-17,-14,5,-17,6,-9,-21,1])]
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
theorem conclusion : AffineWireTree.Solves t5837 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5837

namespace W113Vega13.C08.N5839
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5839
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5839.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6834560f30,0x1000200111100,[.raw 2 0x1fff55f 10 0x12f0201310209020706]⟩,⟨2,0x2a9da20ef0,0x111011020011,[.raw 2 0x3575ff5 8 0x134020104012f02]⟩,⟨2,0x16fb323f1f8,0x110201010001,[.raw 2 0x35fddfd 15 0x1931012b01261907012e0209020106]⟩,⟨2,0x162014a95c0,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12f020134020104]⟩,⟨2,0xbe692db770,0x1001200111100,[.raw 2 0x1f7f55f 10 0x12f0209040131020704]⟩,⟨2,0xf73e3a3e24,0x111021010011,[.raw 2 0x357ddf5 8 0x134020104012e02]⟩,⟨2,0x192c4cf9b8,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x74e403aadc,0x1000210100100,[.raw 2 0x1ff77df 29 0x13202322c01281e210a1f3e1d0a1a0a1614140a12140d01d20301cd17]⟩,⟨2,0x136f3d0b888,0x1001010110102,[.raw 2 0x1f775df 23 0xd2b072a012602ac230a1a78183c0e02c50f0131020304]⟩,⟨2,0x5d3c571af8,0x1001010111102,[.raw 2 0x1f7755f 31 0x3a93403a92e132b012a03260a1f01c81a01b4160a1201aa11079d15013102]⟩,⟨2,0x24871d3160,0x111021010001,[.raw 2 0x357ddfd 8 0x13402012e020104]⟩,⟨2,0xc2d09bb20,0x1001011210011,[.raw 2 0x1f75df5 28 0x12901260a210a1e141a40190a170a150a130a0d01d2150133020304]⟩,⟨2,0xc2d09bb20,0x1010010200111,[.raw 2 0x1df7fd5 27 0x14321431142f012b14272823081602150210080e080d2d17012c02]⟩,⟨2,0xc2d09bb20,0x110100201100,[.raw 2 0x35dff5f 28 0x133020304012901260a210a1e141a40190a170a150a130a0d01d215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5839.length) := [(0x1342eb34cb78,1,44),(0x153075f1e2c0,1,49),(0x3f719a533a4,2,49),(0x4ae7bf7b920,3,13),(0xf384c29e80,3,15),(0x194ce8def50,3,31),(0x6f6eb222b88,3,33),(0x182de97e548,3,38),(0x1834220c56c,3,43),(0x1f6372b5f230,6,9),(0x79c2614f40,6,22),(0x79c2614f40,6,26),(0x209673235a8,9,24),(0x50b7fa9d258,9,25),(0x4650165b250,9,39),(0x13065f34620,11,11),(0xf384c29e80,11,13),(0xac826322f0,13,13),(0x14fb0a18582,13,14),(0x76c78d9e40,13,31),(0x5a41f2b610,13,33),(0x4b211645d8,13,43),(0x662b66a3398,13,44),(0x1508b343e7e,14,14),(0x1bddb55272,14,16),(0x309c207782,14,17),(0x2a809a0aa6,14,18),(0x4c91dc3ef2,14,25),(0xc6543d8e32,14,32),(0x178644fc26,14,35),(0x8dd7cc082,14,43),(0x50065479f3b,14,46),(0x89dc7b3596c,14,47),(0x19ab4dc08a7,14,49),(0x22d24f2ffdc,14,50),(0x836c19022e8,15,35),(0x510671b6e68,17,35),(0x3ece54751a0,21,35),(0x1e709853d00,22,52),(0x3c5d17213f8,24,44),(0x3f7a7a0f8f0,24,45),(0xf6332b3250,24,46),(0xba46b631e4,24,49),(0x284b8f90260,24,50),(0x24871d3160,25,25),(0x356578632c8,25,35),(0x79c2614f40,25,44),(0x7aac24fc8c8,26,35),(0x150c837faa4,26,50),(0x17588bc53c8,29,44),(0x1f0126ef380,30,49),(0x6f19e831238,32,45),(0x3f418281dc8,32,46),(0x341c188a378,32,49),(0x965367c3c20,33,35),(0x27bb791840,33,45),(0x2168e8e4d8c,33,46),(0x1d91ae3fcc0,33,49),(0x17a412d799c,35,38),(0x4f08266f7c,35,42),(0x10d00d2fb3c,35,43),(0x4cab8ee64c,35,48),(0xc430c7d06e4,39,46),(0x239738dad7a,39,50),(0x9bda1628,43,43),(0xa59603604c,43,45),(0x6aedbdcd94,43,46),(0x1b6555e508,43,47),(0x738b6633d0,43,49),(0x4c197cd188,44,44),(0xf17803e74b0,47,47),(0x113c99da750,48,48),(0x129f7d77c020,49,52),(0x13065f34620,50,51),(0x862f888c972,50,52),(0x4c197cd188,52,52)]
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
theorem conclusion : AffineWireTree.Solves t5839 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5839

namespace W113Vega13.C08.N5841
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5841
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5841.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x262de,0x1000200111100,[.raw 2 0x1fff55f 10 0x12f0201310209020706]⟩,⟨2,47424,0x1000200110100,[.raw 2 0x1fff5df 12 0x13002013102090207020308]⟩,⟨2,23910,0x1001200111100,[.raw 2 0x1f7f55f 10 0x12f0209040131020704]⟩,⟨2,63173,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x3d100,0x110201010001,[.raw 2 0x35fddfd 15 0x1931012b0126190701340209020706]⟩,⟨2,7610,0x110201010011,[.raw 2 0x35fddf5 29 0x4b344b31062b01290196240a211e201e1e3c1d3c0d02c515012e020904]⟩,⟨2,0x19d8b,0x1001010110102,[.raw 2 0x1f775df 23 0xd2b072a012602ac230a1a78183c0e02c50f0131020304]⟩,⟨2,1757,0x111211000011,[.raw 2 0x3575ff5 10 0x1310209020706012f02]⟩,⟨2,78990,0x1021011010011,[.raw 2 0x1f75df5 8 0x135020133020304]⟩,⟨2,23350,0x1001011210001,[.raw 2 0x1f75dfd 16 0x135012e012d02230801330203020106]⟩,⟨2,17296,0x1001011210011,[.raw 2 0x1f75df5 28 0x12901260a210a1e141a40190a170a150a130a0d01d2150133020304]⟩,⟨2,0x3025d,0x120100101100,[.raw 2 0x37df75f 8 0x133020304013502]⟩,⟨2,3241,0x110100200100,[.raw 2 0x35dffdf 29 0x1330201261421141e141a5c190a170a160a141412140d02e80301ff17]⟩,⟨2,11591,0x110100201100,[.raw 2 0x35dff5f 28 0x133020304012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,12085,0x1010010200111,[.raw 2 0x1df7fd5 29 0xa3414320a31012b0a2714230420081602150210040e080d2319012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5841.length) := [(4401,0,0),(5927,0,1),(4363,0,2),(7176,0,3),(7687,0,4),(6558,0,5),(7998,0,6),(6915,0,7),(6710,0,8),(7126,0,9),(6424,0,10),(8255,0,11),(5361,0,12),(3760,1,1),(7438,1,2),(0x21272d,1,3),(6214,1,4),(6674,1,5),(7095,1,6),(6440,1,7),(6652,1,8),(7089,1,9),(7687,1,10),(6714,1,11),(7292,1,12),(0x204bb9,1,45),(0x14d735,1,46),(0x25b7a,1,52),(4068,2,2),(6858,2,3),(5051,2,4),(7610,2,5),(6705,2,6),(7372,2,7),(7523,2,8),(7264,2,9),(7112,2,10),(6685,2,11),(7576,2,12),(0x4fc3bf,2,35),(3322,3,3),(7026,3,4),(6681,3,5),(6656,3,6),(6688,3,7),(6647,3,8),(6655,3,9),(6628,3,10),(6607,3,11),(6672,3,12),(0x125da0,3,13),(0xc0c4d,3,15),(77884,3,17),(0x6fa82,3,25),(0x1ef59,3,26),(0xed7c5,3,32),(0x39e02,3,33),(50795,3,38),(4531,4,4),(6437,4,5),(8109,4,6),(5768,4,7),(6556,4,8),(8384,4,9),(8378,4,10),(6461,4,11),(6190,4,12),(3462,5,5),(6171,5,6),(7090,5,7),(6852,5,8),(6207,5,9),(6444,5,10),(6641,5,11),(7363,5,12),(3315,6,6),(5995,6,7),(6143,6,8),(0x66b975,6,9),(7262,6,10),(5987,6,11),(6341,6,12),(0x75a8b,6,52),(3809,7,7),(7041,7,8),(5683,7,9),(5348,7,10),(7495,7,11),(7122,7,12),(3410,8,8),(6164,8,9),(6416,8,10),(6613,8,11),(7336,8,12),(3240,9,9),(7226,9,10),(5853,9,11),(7871,9,12),(0xc632f,9,32),(54630,9,44),(3490,10,10),(5891,10,11),(7876,10,12),(3439,11,11),(5791,11,12),(3091,12,12),(13948,13,13),(95349,13,14),(0x3ff81,13,24),(3414,13,25),(23515,13,43),(0xa55cb,13,45),(0x696c6,13,52),(31792,14,18),(26536,14,21),(0x2fa44,14,31),(96950,14,32),(4933,14,40),(9471,14,41),(1206,14,42),(13799,14,43),(0x1dc3d,14,45),(52818,14,49),(96745,14,50),(0x23036,15,35),(32993,17,35),(32993,21,35),(71523,23,35),(43987,24,25),(636,24,40),(0xe435d,24,45),(0x91436,24,46),(62501,24,49),(0x78baa,24,52),(52082,25,32),(0x1b9a2,25,35),(3087,25,43),(0x5d932,26,35),(0x455bc,30,49),(70505,30,51),(0x91ebe,32,35),(0xca15b,32,45),(0x15bad1,32,46),(0xbbbb8,32,49),(79179,32,52),(72425,35,38),(97709,35,43),(0x21085,35,46),(0x1f566f,35,48),(4098,38,43),(0x82e3a,39,44),(1037,40,43),(98073,43,45),(39931,43,46),(85244,43,49),(5955,43,50),(84243,43,52),(52670,44,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(101,![21,-16,-5,0,-40,8,-18,38,8,-23,-27,24,-29]),(1714,![38,6,-40,0,27,-14,12,-12,-14,2,-3,16,-22]),(1538,![2,8,-8,0,-25,10,-4,25,10,13,4,-8,-40]),(954,![17,-17,5,0,-5,-8,-30,19,-8,-40,16,0,-2]),(4607,![40,1,-21,0,23,-13,14,-14,-13,0,0,-2,-24]),(1145,![7,-17,-4,0,-20,5,-12,15,5,8,18,9,-40]),(666,![40,-26,32,0,7,-17,-36,6,-17,-36,8,-36,9])]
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
theorem conclusion : AffineWireTree.Solves t5841 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5841

namespace W113Vega13.C08.N5842
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5842
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5842.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xc6c3fc7c6db2dce0,0x1000200111100,[.raw 2 0x1fff55f 10 0x12f0201310209020706]⟩,⟨2,0x65b8d9862c75b980,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x5998c99d451ff240,0x1001210101100,[.raw 2 0x1f7775f 29 0x12e0209044b344b31062b01290196240a211e201e1e3c1d3c0d02c515]⟩,⟨2,0x2c8580174e11a200,0x1000200110100,[.raw 2 0x1fff5df 12 0x13002013102090207020308]⟩,⟨2,0x1855027d6d34a8320,0x110201010001,[.raw 2 0x35fddfd 26 0x1931012b0126190705350534021b021902180214020d0a030a11]⟩,⟨2,0x218a8261729018280,0x110201010011,[.raw 2 0x35fddf5 29 0x4b344b31062b01290196240a211e201e1e3c1d3c0d02c515012e020904]⟩,⟨2,0x1157a1accbbffdb0,0x1000210100100,[.raw 2 0x1ff77df 29 0x13202322c01281e210a1f3e1d0a1a0a1614140a12140d01d20301cd17]⟩,⟨2,0xfd81fc372e735690,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a0229032614210a1f1e1a66180a140a12029813013102]⟩,⟨2,0x58b2dfc859d64900,0x1001010110102,[.raw 2 0x1f775df 30 0x19635019633192b072a0d26461a781978183c16780e04f1150131020304]⟩,⟨2,0x278fa3a06fba71f0,0x1211011010011,[.raw 2 0x1d75df5 26 0x129012801260f21051e0f1a051405130a0e3d0d01a515013502]⟩,⟨2,0x1392aa047f0bbdf90,0x200100101100,[.raw 2 0x3fdf75f 26 0x135020129012801260f21051e0f1a051405130a0e3d0d01a515]⟩,⟨2,0x5421dd502b948490,0x110100201100,[.raw 2 0x35dff5f 28 0x133020304012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0xaa8d998e1167f900,0x110101200100,[.raw 2 0x35ddfdf 30 0x1330206040293350b2b01280a1d141a78196e140a106e0d04d80302c515]⟩,⟨2,0xf07434a931976ed0,0x110101201100,[.raw 2 0x35ddf5f 25 0x1330206020306019635062b01290a1a3c193c143c0d01af0f]⟩,⟨2,0x9539929759ef7c50,0x1011010210011,[.raw 2 0x1d77df5 26 0x172b0d2904a6230a200a1a0a1601e614780d04d8110135020604]⟩,⟨2,0x94fe743485b18c0,0x1000211100100,[.raw 2 0x1ff57df 25 0x1320206041935012b0e1d02180216081402100a0d3c031e13]⟩,⟨2,0x733feb1a34b620,0x1010010200111,[.raw 2 0x1df7fd5 29 0xa3414320a31012b0a2714230420081602150210040e080d2319012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5842.length) := [(0xc6f215474bb39f870,1,45),(0xc5a0b9a6c49392c60,3,13),(0x9976af37995384e20,3,15),(0x25c50c752b4ff4600,3,16),(0x56c3fa5aa3bf01680,3,33),(0x632107883ac2d0f0,3,41),(0xae19ed96020e87b20,6,13),(0x28e380b7700f42180,6,17),(0x2d95d6d5fdb3b1780,6,32),(0x6d5d1947925326320,6,33),(0x27b441bcf1e28940,6,38),(0x271934c4bfd144a50,6,48),(0x3a2abc37e102c7fb0,9,49),(0x3110efce99e0f3cd0,13,14),(0x138dc97d92adeb460,13,24),(0x384edde5a4935438,13,43),(0x56b1b25d7dc8f2540,13,45),(0xb13d683a346235ed0,13,52),(0x40ba5c41f6ba6be00,13,53),(0xb6edc718553b1f80,14,14),(0x25f77ea1428a423b0,14,15),(0x1241c26e16adc1f50,14,22),(0x2a9a329e37dde48e0,14,32),(0xcdb8f539d21d3c0,14,40),(0x5b06a8d82668e08,14,43),(0x24bf61fcde5384e08,14,46),(0xc9d5ca09e4e1edc8,14,47),(0x51333bed5b256ae68,14,49),(0x1339cec5744694c00,14,51),(0x14c5b66aa1763c38,14,52),(0x30b455bab157fa70,15,53),(0x162b0db057766168,16,43),(0x68c4a61f707a63a0,17,35),(0x17fc66beb114fd30,17,52),(0x11667b000cf221650,17,53),(0x23ad039210609188,18,43),(0x4b195262a41178e,20,43),(0x8b7a0a3750bf0c60,21,32),(0x1a557edd6ef613e80,21,35),(0x1edf4d34a26a7e310,22,39),(0x3a979239f89ae2,22,43),(0x196e8ad6c80e7f2a0,24,25),(0x4b1d4e0b66ad7afa0,24,35),(0x940aba5316a8405e,24,38),(0x2cb1d3d9618304a90,24,46),(0x1e10d8d40f456db2,24,47),(0x34a1a34b19ef64d8e,24,52),(0x4e426c918b9fb5090,24,53),(0x94c86522769f71c0,25,25),(0x3abca9c52450cbb30,26,53),(0x75fd8be8a2c16f80,29,29),(0x172e475485d057620,29,45),(0x1c5cecf8bbe9b3e58,29,53),(0x22a3456388a8f8328,30,53),(0x53f8760a9c4f6050,32,40),(0x11b516440e6977860,32,46),(0xa9d19bd9a7a4935c0,32,49),(0x48f2d995c4e9b91a0,32,52),(0x72cd1ac7be241edc0,32,53),(0x3f7acded14aa97ac0,33,35),(0x29b500670cec0a52,33,43),(0x239bc7dc048ab5238,33,53),(0x3531de2f80686d8f0,35,48),(0x11952e7665a2ef8,38,38),(0x65b6fd933b44348,38,53),(0x3bf700dcbab478f8,39,45),(0xc1efa224cb14e9ea0,39,49),(0x1ea8e6408a70e6c,40,43),(0x77ac9eff27494d,41,43),(0x687d455425d02cb,43,43),(0x3e5d68502c6b2dc8,43,48),(0x3e2e16a39c8ac6dc,43,52),(0x2e2d06575b697f828,47,52),(0x71c0f5406144cdf24,48,53),(0x8c24f2ee439cbc0d0,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t5842 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5842

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve5842 : AffineWireTree.Solves t5842 goal := N5842.conclusion
theorem solve5841 : AffineWireTree.Solves t5841 goal := N5841.conclusion
theorem solve5840 : AffineWireTree.Solves t5840 goal := AffineWireTree.combine t5840 l5840 goal solve5841 solve5842
theorem solve5839 : AffineWireTree.Solves t5839 goal := N5839.conclusion
theorem solve5838 : AffineWireTree.Solves t5838 goal := AffineWireTree.combine t5838 l5838 goal solve5839 solve5840
theorem solve5837 : AffineWireTree.Solves t5837 goal := N5837.conclusion
theorem solve5836 : AffineWireTree.Solves t5836 goal := AffineWireTree.combine t5836 l5836 goal solve5837 solve5838
theorem solve5835 : AffineWireTree.Solves t5835 goal := N5835.conclusion
theorem solve5834 : AffineWireTree.Solves t5834 goal := AffineWireTree.combine t5834 l5834 goal solve5835 solve5836
theorem solve5833 : AffineWireTree.Solves t5833 goal := N5833.conclusion
theorem solve5832 : AffineWireTree.Solves t5832 goal := N5832.conclusion
theorem solve5831 : AffineWireTree.Solves t5831 goal := N5831.conclusion
theorem solve5830 : AffineWireTree.Solves t5830 goal := AffineWireTree.combine t5830 l5830 goal solve5831 solve5832
theorem solve5829 : AffineWireTree.Solves t5829 goal := N5829.conclusion
theorem solve5828 : AffineWireTree.Solves t5828 goal := N5828.conclusion
theorem solve5827 : AffineWireTree.Solves t5827 goal := AffineWireTree.combine t5827 l5827 goal solve5828 solve5829
theorem solve5826 : AffineWireTree.Solves t5826 goal := N5826.conclusion
theorem solve5825 : AffineWireTree.Solves t5825 goal := AffineWireTree.combine t5825 l5825 goal solve5826 solve5827
theorem solve5824 : AffineWireTree.Solves t5824 goal := N5824.conclusion
theorem solve5823 : AffineWireTree.Solves t5823 goal := AffineWireTree.combine t5823 l5823 goal solve5824 solve5825
theorem solve5822 : AffineWireTree.Solves t5822 goal := AffineWireTree.combine t5822 l5822 goal solve5823 solve5830
theorem solve5821 : AffineWireTree.Solves t5821 goal := N5821.conclusion
theorem solve5820 : AffineWireTree.Solves t5820 goal := AffineWireTree.combine t5820 l5820 goal solve5821 solve5822
theorem solve5819 : AffineWireTree.Solves t5819 goal := AffineWireTree.combine t5819 l5819 goal solve5820 solve5833
theorem solve5818 : AffineWireTree.Solves t5818 goal := N5818.conclusion
theorem solve5817 : AffineWireTree.Solves t5817 goal := N5817.conclusion
theorem solve5816 : AffineWireTree.Solves t5816 goal := AffineWireTree.combine t5816 l5816 goal solve5817 solve5818
theorem solve5815 : AffineWireTree.Solves t5815 goal := N5815.conclusion
theorem solve5814 : AffineWireTree.Solves t5814 goal := AffineWireTree.combine t5814 l5814 goal solve5815 solve5816
theorem solve5813 : AffineWireTree.Solves t5813 goal := N5813.conclusion
theorem solve5812 : AffineWireTree.Solves t5812 goal := N5812.conclusion
theorem solve5811 : AffineWireTree.Solves t5811 goal := AffineWireTree.combine t5811 l5811 goal solve5812 solve5813
theorem solve5810 : AffineWireTree.Solves t5810 goal := N5810.conclusion
theorem solve5809 : AffineWireTree.Solves t5809 goal := AffineWireTree.combine t5809 l5809 goal solve5810 solve5811
theorem solve5808 : AffineWireTree.Solves t5808 goal := N5808.conclusion
theorem solve5807 : AffineWireTree.Solves t5807 goal := N5807.conclusion
theorem solve5806 : AffineWireTree.Solves t5806 goal := N5806.conclusion
theorem solve5805 : AffineWireTree.Solves t5805 goal := AffineWireTree.combine t5805 l5805 goal solve5806 solve5807
theorem solve5804 : AffineWireTree.Solves t5804 goal := AffineWireTree.combine t5804 l5804 goal solve5805 solve5808
theorem solve5803 : AffineWireTree.Solves t5803 goal := AffineWireTree.combine t5803 l5803 goal solve5804 solve5809
theorem solve5802 : AffineWireTree.Solves t5802 goal := AffineWireTree.combine t5802 l5802 goal solve5803 solve5814
theorem solve5801 : AffineWireTree.Solves t5801 goal := N5801.conclusion
theorem solve5800 : AffineWireTree.Solves t5800 goal := AffineWireTree.combine t5800 l5800 goal solve5801 solve5802
theorem solve5799 : AffineWireTree.Solves t5799 goal := N5799.conclusion
theorem solve5798 : AffineWireTree.Solves t5798 goal := N5798.conclusion
theorem solve5797 : AffineWireTree.Solves t5797 goal := AffineWireTree.combine t5797 l5797 goal solve5798 solve5799
theorem solve5796 : AffineWireTree.Solves t5796 goal := N5796.conclusion
theorem solve5795 : AffineWireTree.Solves t5795 goal := N5795.conclusion
theorem solve5794 : AffineWireTree.Solves t5794 goal := AffineWireTree.combine t5794 l5794 goal solve5795 solve5796
theorem solve5793 : AffineWireTree.Solves t5793 goal := N5793.conclusion
theorem solve5792 : AffineWireTree.Solves t5792 goal := AffineWireTree.combine t5792 l5792 goal solve5793 solve5794
theorem solve5791 : AffineWireTree.Solves t5791 goal := N5791.conclusion
theorem solve5790 : AffineWireTree.Solves t5790 goal := AffineWireTree.combine t5790 l5790 goal solve5791 solve5792
theorem solve5789 : AffineWireTree.Solves t5789 goal := N5789.conclusion
theorem solve5788 : AffineWireTree.Solves t5788 goal := AffineWireTree.combine t5788 l5788 goal solve5789 solve5790
theorem solve5787 : AffineWireTree.Solves t5787 goal := N5787.conclusion
theorem solve5786 : AffineWireTree.Solves t5786 goal := N5786.conclusion
theorem solve5785 : AffineWireTree.Solves t5785 goal := AffineWireTree.combine t5785 l5785 goal solve5786 solve5787
theorem solve5784 : AffineWireTree.Solves t5784 goal := N5784.conclusion
theorem solve5783 : AffineWireTree.Solves t5783 goal := AffineWireTree.combine t5783 l5783 goal solve5784 solve5785
theorem solve5782 : AffineWireTree.Solves t5782 goal := AffineWireTree.combine t5782 l5782 goal solve5783 solve5788
theorem solve5781 : AffineWireTree.Solves t5781 goal := AffineWireTree.combine t5781 l5781 goal solve5782 solve5797
theorem solve5780 : AffineWireTree.Solves t5780 goal := AffineWireTree.combine t5780 l5780 goal solve5781 solve5800
theorem solve5779 : AffineWireTree.Solves t5779 goal := AffineWireTree.combine t5779 l5779 goal solve5780 solve5819
theorem solve5778 : AffineWireTree.Solves t5778 goal := AffineWireTree.combine t5778 l5778 goal solve5779 solve5834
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := by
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
    have v5777 : Valid t5777 x := by
      refine push_valid 38 t5776 ⟨l5776, false⟩ x v5776 ?_
      change 0 ≤ evalLinear l5776 x
      rw [e5776]
      exact hpos 4412 (by decide)
    have e5777 : evalLinear l5777 x = signedMass w 4404 := eval_mask w 4404 l5777 (by decide +kernel)
    have v5778 : Valid t5778 x := by
      refine push_valid 38 t5777 ⟨l5777, false⟩ x v5777 ?_
      change 0 ≤ evalLinear l5777 x
      rw [e5777]
      exact hpos 4404 (by decide)
    exact solve5778 x (fun j => hw.nonneg _) (weights_mass w hw) v5778
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
