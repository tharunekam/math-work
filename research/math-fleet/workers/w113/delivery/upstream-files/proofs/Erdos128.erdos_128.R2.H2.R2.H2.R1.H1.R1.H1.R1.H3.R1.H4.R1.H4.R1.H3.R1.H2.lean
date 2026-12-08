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
def t5843 := AffineClosure.negative t5777 l5777
def l5843 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t5844 := AffineClosure.positive t5843 l5843
def l5844 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5845 := AffineClosure.positive t5844 l5844
def l5845 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5846 := AffineClosure.positive t5845 l5845
def l5846 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5847 := AffineClosure.positive t5846 l5846
def l5847 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5848 := AffineClosure.positive t5847 l5847
def l5848 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t5849 := AffineClosure.positive t5848 l5848
def t5850 := AffineClosure.negative t5848 l5848
def l5850 : Linear 13 := ![-1,1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t5851 := AffineClosure.positive t5850 l5850
def l5851 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,1,-1,1]
def t5852 := AffineClosure.positive t5851 l5851
def t5853 := AffineClosure.negative t5851 l5851
def t5854 := AffineClosure.negative t5850 l5850
def t5855 := AffineClosure.negative t5847 l5847
def l5855 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5856 := AffineClosure.positive t5855 l5855
def l5856 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t5857 := AffineClosure.positive t5856 l5856
def l5857 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t5858 := AffineClosure.positive t5857 l5857
def t5859 := AffineClosure.negative t5857 l5857
def t5860 := AffineClosure.negative t5856 l5856
def t5861 := AffineClosure.negative t5855 l5855
def t5862 := AffineClosure.negative t5846 l5846
def l5862 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t5863 := AffineClosure.positive t5862 l5862
def t5864 := AffineClosure.negative t5862 l5862
def l5864 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t5865 := AffineClosure.positive t5864 l5864
def l5865 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5866 := AffineClosure.positive t5865 l5865
def l5866 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t5867 := AffineClosure.positive t5866 l5866
def t5868 := AffineClosure.negative t5866 l5866
def l5868 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5869 := AffineClosure.positive t5868 l5868
def t5870 := AffineClosure.negative t5868 l5868
def t5871 := AffineClosure.negative t5865 l5865
def l5871 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,1,-1,1,1,-1]
def t5872 := AffineClosure.positive t5871 l5871
def t5873 := AffineClosure.negative t5871 l5871
def t5874 := AffineClosure.negative t5864 l5864
def t5875 := AffineClosure.negative t5845 l5845
def t5876 := AffineClosure.negative t5844 l5844
def l5876 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5877 := AffineClosure.positive t5876 l5876
def l5877 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1,1]
def t5878 := AffineClosure.positive t5877 l5877
def l5878 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t5879 := AffineClosure.positive t5878 l5878
def t5880 := AffineClosure.negative t5878 l5878
def t5881 := AffineClosure.negative t5877 l5877
def t5882 := AffineClosure.negative t5876 l5876
def t5883 := AffineClosure.negative t5843 l5843
def l5883 : Linear 13 := ![-1,1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5884 := AffineClosure.positive t5883 l5883
def l5884 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5885 := AffineClosure.positive t5884 l5884
def l5885 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t5886 := AffineClosure.positive t5885 l5885
def l5886 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5887 := AffineClosure.positive t5886 l5886
def l5887 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t5888 := AffineClosure.positive t5887 l5887
def t5889 := AffineClosure.negative t5887 l5887
def l5889 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t5890 := AffineClosure.positive t5889 l5889
def l5890 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5891 := AffineClosure.positive t5890 l5890
def t5892 := AffineClosure.negative t5890 l5890
def t5893 := AffineClosure.negative t5889 l5889
def l5893 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t5894 := AffineClosure.positive t5893 l5893
def t5895 := AffineClosure.negative t5893 l5893
def l5895 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t5896 := AffineClosure.positive t5895 l5895
def t5897 := AffineClosure.negative t5895 l5895
def t5898 := AffineClosure.negative t5886 l5886
def l5898 : Linear 13 := ![-1,1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t5899 := AffineClosure.positive t5898 l5898
def l5899 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5900 := AffineClosure.positive t5899 l5899
def t5901 := AffineClosure.negative t5899 l5899
def l5901 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5902 := AffineClosure.positive t5901 l5901
def l5902 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t5903 := AffineClosure.positive t5902 l5902
def l5903 : Linear 13 := ![-1,1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t5904 := AffineClosure.positive t5903 l5903
def l5904 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5905 := AffineClosure.positive t5904 l5904
def t5906 := AffineClosure.negative t5904 l5904
def l5906 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,1]
def t5907 := AffineClosure.positive t5906 l5906
def l5907 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1,1]
def t5908 := AffineClosure.positive t5907 l5907
def l5908 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t5909 := AffineClosure.positive t5908 l5908
def t5910 := AffineClosure.negative t5908 l5908
def t5911 := AffineClosure.negative t5907 l5907
def t5912 := AffineClosure.negative t5906 l5906
def t5913 := AffineClosure.negative t5903 l5903
def l5913 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t5914 := AffineClosure.positive t5913 l5913
def t5915 := AffineClosure.negative t5913 l5913
def l5915 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,1]
def t5916 := AffineClosure.positive t5915 l5915
def l5916 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t5917 := AffineClosure.positive t5916 l5916
def t5918 := AffineClosure.negative t5916 l5916
def l5918 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t5919 := AffineClosure.positive t5918 l5918
def t5920 := AffineClosure.negative t5918 l5918
def l5920 : Linear 13 := ![-1,-1,-1,1,1,1,1,1,-1,1,-1,-1,1]
def t5921 := AffineClosure.positive t5920 l5920
def l5921 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t5922 := AffineClosure.positive t5921 l5921
def t5923 := AffineClosure.negative t5921 l5921
def l5923 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t5924 := AffineClosure.positive t5923 l5923
def t5925 := AffineClosure.negative t5923 l5923
def t5926 := AffineClosure.negative t5920 l5920
def t5927 := AffineClosure.negative t5915 l5915
def t5928 := AffineClosure.negative t5902 l5902
def l5928 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,1,-1,-1]
def t5929 := AffineClosure.positive t5928 l5928
def t5930 := AffineClosure.negative t5928 l5928
def t5931 := AffineClosure.negative t5901 l5901
def l5931 : Linear 13 := ![-1,1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t5932 := AffineClosure.positive t5931 l5931
def l5932 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,-1,1,1,-1,1]
def t5933 := AffineClosure.positive t5932 l5932
def l5933 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t5934 := AffineClosure.positive t5933 l5933
def t5935 := AffineClosure.negative t5933 l5933
def l5935 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t5936 := AffineClosure.positive t5935 l5935
def t5937 := AffineClosure.negative t5935 l5935
def t5938 := AffineClosure.negative t5932 l5932
def t5939 := AffineClosure.negative t5931 l5931
def t5940 := AffineClosure.negative t5898 l5898
def l5940 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t5941 := AffineClosure.positive t5940 l5940
def l5941 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5942 := AffineClosure.positive t5941 l5941
def t5943 := AffineClosure.negative t5941 l5941
def t5944 := AffineClosure.negative t5940 l5940
def t5945 := AffineClosure.negative t5885 l5885
def t5946 := AffineClosure.negative t5884 l5884
def l5946 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t5947 := AffineClosure.positive t5946 l5946
def l5947 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,-1,-1,1,-1]
def t5948 := AffineClosure.positive t5947 l5947
def t5949 := AffineClosure.negative t5947 l5947
def l5949 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,1]
def t5950 := AffineClosure.positive t5949 l5949
def t5951 := AffineClosure.negative t5949 l5949
def t5952 := AffineClosure.negative t5946 l5946
def t5953 := AffineClosure.negative t5883 l5883
end W113Vega13.C08

namespace W113Vega13.C08.N5849
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5849
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5849.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x4e66cc99cba3aa5db93e70,0x1000200111100,[.raw 2 0x1fff55f 19 0x12f02053405300a2e0a22021e061d020e0a0f]⟩,⟨2,0x33bbdc97b6d9600905f098,0x1101001010021,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x1808f758ffed2279be4d5e,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x157e2086c6f1cb98c7dd9e,0x111201010001,[.raw 2 0x357ddfd 12 0x12d020a040135012e012706]⟩,⟨2,0xbf0fea4006ead85875fb4,0x1000100211100,[.raw 2 0x1fdfd5f 21 0x12f02053405300a2e14230a22021e061d020e0a11]⟩,⟨2,0x3350c6854d38d456b815c0,0x2001001010011,[.raw 2 0x3f7ddf5 23 0x136020a3105300f2e0a220220021b020f040e140a1413]⟩,⟨2,0x31cfbcaf7e8a0089ef0d8,0x1001002010011,[.raw 2 0x1f7fdf5 29 0x136027d3001af2e052b022a0326322532234620321e141b0a0e02ac17]⟩,⟨2,0xa8ec1e45fd43b2e4928a2,0x1001001020011,[.raw 2 0x1f7dff5 13 0x13602012b19270126320b1909]⟩,⟨2,0xdc5742d8182c12b205c32,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x136020127020b04]⟩,⟨2,0x2944f5d8127fe4e3a72f56,0x2100100111000,[.raw 2 0x37df57f 23 0x131020a360534052e05270220021b0216040e0a0a0f13]⟩,⟨2,0x16ae39ea2453364e821d80,0x1001001010012,[.raw 2 0x1f7ddf7 35 0x1360219317d3001fa2e642d062b012803f4223c20321f141b0a16320e01c80a02931b]⟩,⟨2,0x16af1362cc8f580aecbea0,0x1001001210001,[.raw 2 0x1f7ddfd 16 0x136012e012d0223020a0a0127020b04]⟩,⟨2,0x2f5a86bba550bd93c5471c,0x1010010101112,[.raw 2 0x1df7757 39 0x58a36323404a62e1b2b0228192708fe23282001fa1f02a216141502ac1007e80a0a941b012d02]⟩,⟨2,0x2e987423f1e80e6ad50b2c,0x101201010001,[.raw 2 0x377ddfd 30 0x12d025f3619342d2e022b0128462714200a1f0a151e143a10280a01be19]⟩,⟨2,0x341b7185bbef07daffdc0e,0x1001010101012,[.raw 2 0x1f77777 30 0x1360130012e022208192f7d2e072b012a01263c200a1f3c1d3c0e01af13]⟩,⟨2,0xd24d1dffbe61c8e4e01e,0x2011011000111,[.raw 2 0x3d75fd5 23 0xa360534052e05270220021b0216040e0a0a0f13013102]⟩,⟨2,0x14d5850f36c631c52ed822,0x110101010102,[.raw 2 0x35ddddf 30 0x192f7d2e072b012a01263c200a1f3c1d3c0e01af1301360130012e022208]⟩,⟨2,0x2f632820dbde6abd29bcc,0x11211000111,[.raw 2 0x3d75fd5 21 0x5360534052e05270220021d041b02160a11013102]⟩,⟨2,0x5cded47c0b0bab9c35e0e,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩,⟨2,0x7dd43de86c30ba0b2a9e2,0x111011001012,[.raw 2 0x3575f77 11 0x13002192f012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5849.length) := [(0x2064c59dd163620195e57c,14,14),(0x2192485a7c300731e95f8,14,15),(0x2fce52d9ccff9dffaf5570,14,16),(0x583b8ffce720d3255c3c,14,17),(0xbae2abdc9818b3ce51884,14,22),(0x30230ae768a783c9b357c,14,26),(0x16d078da5ffdcea992ae68,14,43),(0x20755cfc017c107e4b42d6,15,46),(0x5ad48782857b3bffff2d4e,15,49),(0x3126864e2da67244a333b8,16,16),(0x109c02c3222398e1a55b7e8,16,49),(0x83785989a13c01f3cf77c,17,17),(0x45b62695f05a0114473912,17,53),(0x26de3daff71db5277d44,18,43),(0x24d711f81b7676c8927346,18,51),(0xb63608ad637aea028cc40,19,35),(0x1b08b7d6d1829f25c23d08,19,52),(0x17a95f794e67bd3ca8bb2,20,43),(0x4a9173273dd57cea8cdc,21,22),(0x5e3cb880eec485e5b744f2,21,51),(0x3a6ae0713ab08d5b17346c,21,54),(0x2fc9f90acfd3c41b3a83bc,22,22),(0x153c13cf77ab28804c5400,22,32),(0x4f4856969f65431180a646,22,54),(0xb89a9ae544d4f7416f135c,23,35),(0x2f1100e8dbf3ce5bfc487e,23,44),(0x285701ceda65ac3d91a23e,24,46),(0x29919f869c4dd88060670,25,25),(0x2414eb807f2ea051e1481e,25,54),(0x5b6904d4b42cddf2a938b0,26,35),(0xe1101d1624c1649a4d4c52,26,52),(0x267d01808df70fa280b784,27,27),(0x29494583f287733469b3a8,27,29),(0x3218fc2b6bba8086332210,27,32),(0x3fe5517263532ac464850,28,43),(0x416b0313b3ed54d8dc097e,28,54),(0xe81d4a1a071c59f02a468,29,29),(0x3098a467fa82998f925a6,29,40),(0xb8d0050e373245722914,29,42),(0x77d0120a6d2116377a81aa,29,45),(0x116b5e60deb934afbcd6e6a,29,52),(0xebe86e2d41fdece23488d2,30,48),(0xac66db611c80d8052f24,31,38),(0x8474bc6f0f4a117f0369c,31,43),(0x6788df27b6f7a3757ff4e,31,44),(0x24ee2fbc2f492745ac4c14,31,51),(0x137941a26f0b4cb9cbbf6,32,38),(0x5d93e5e257516732445ce,32,40),(0x3496e5541d0a5707bc89c,32,42),(0xa91c836b86864d7c353a,33,43),(0x1d748d582d1c5dbda72b42,33,51),(0x53fa0e76bae126d845b6e,35,40),(0x33c01cc0c755e31ebfba4,35,41),(0xcf23938b64a39ddb1e472,35,42),(0x782c09dacbdfcbfb9ffd,38,43),(0x1bd1fae56c44c0b07d05c4,38,46),(0x4feb51056c22be090de4d,38,54),(0x980cabf5967c15db13b74,39,40),(0x184d0835d091e5a480dbaf,39,42),(0x10ab45ca9dd7794197ac8,40,43),(0x14e0bb9855a58224b37c5d,40,48),(0x1dc8b2767384dce4caad96,40,51),(0x51b3c4ccd7d24c67be678,40,54),(0x1a20b55abe057ee5ea4e77,41,45),(0x7f9865f61cbbeb55f202a,41,46),(0x279904116004f5e31117f,41,48),(0x1e261592cc435729e7c44,41,52),(0x15da2a15a997259cd653d,42,45),(0x3405d6e00d956147ca80f,42,51),(0x9e3d6bcd6e37cfb3833fe,43,45),(0x6fb49653493860bf1fbbc,43,46),(0x2d64b823dd156d5a23e95c,43,49)]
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
theorem conclusion : AffineWireTree.Solves t5849 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5849

namespace W113Vega13.C08.N5852
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5852
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5852.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xe25ad03dd5d3a7d6,0x1000200111100,[.raw 2 0x1fff55f 17 0x12f02053605300a2e061d0219020e0a0d]⟩,⟨2,0x43cf4277004f8a9a,0x2101001010011,[.raw 2 0x377ddf5 23 0x135020f38053605340f2e05270220021b0216040e1913]⟩,⟨2,0xe600d1003be6340a,0x1000100211100,[.raw 2 0x1fdfd5f 19 0x12f02053605300a2e1423061d0219020e0a0f]⟩,⟨2,0x22578df53bbb1718,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13502013602]⟩,⟨2,0xc1d916bc80d57796,0x1101001210001,[.raw 2 0x177ddfd 37 0x1e13801e13501e13401e131192f03db2d082b0d2a0cc0235a125011018c0e08e519012702]⟩,⟨2,0x2785db10e3fe967a,0x1101001020011,[.raw 2 0x177dff5 11 0x13502012b192701261907]⟩,⟨2,0x46d6180867554c32,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13202013602]⟩,⟨2,0x145940087ea25970,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩,⟨2,0x2ac5579b7161b1e8,0x1010010101112,[.raw 2 0x1df7757 29 0x19381435052f142e012b142732230c1f02190c1602100a0e3719012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5852.length) := [(0x224afa1fbc88cc8,2,22),(0x9b490fe36537e82,3,38),(0x1707ca08b31a24f0e,6,51),(0x18660b05e3287e118,9,21),(0x2db28afab9f66e1d4,13,35),(0x9333270b7f754db0,14,35),(0x175d44f87b84bc74,14,43),(0xbd2dc4f02dccd594,14,53),(0x2f57943f3228a442,15,48),(0x43228da9addf4fd38,17,35),(0x37ff60f280a4837c,17,45),(0x734e59807bfeac6,17,47),(0x19cf4655a37bbc39c,17,53),(0x2004fd89a8ed01da0,21,45),(0x146bfb2c1bf4e7c9a,21,47),(0x53aa07bd92e7c296,21,53),(0xb41d7d1f9fc952bc,22,22),(0xa00cf34481105750,22,33),(0x216674e9e92f07392,22,47),(0x131b82267a87deaca,22,52),(0x129c8710c828c1764,24,29),(0x186719728e23e0df0,24,46),(0x244837be0f273ead8,25,35),(0xa7540f7b25cf852c,25,44),(0x167958e6246295bbe,25,48),(0x15fc3c329ac6c210,25,55),(0xa0667d46aed3f8f0,26,35),(0x1d15cb4d3270c5376,26,48),(0x5a9c0b5fdb8d30a8c,27,35),(0x77de50c027d7de1a,27,45),(0x694e698ebcf30b12,27,46),(0xe43b6228b4bb41c6,28,47),(0x1088d6492e1ad20f4,29,29),(0x3b231c56638daeb52,29,39),(0xc55b54a4d8c0dc4,29,43),(0x1000966947c599f80,29,44),(0x34af2600f1c2970fe,29,51),(0x4314cfb47c83895d6,29,52),(0x1b3886690b45de2d6,29,55),(0x766d2a1e87969e12,29,56),(0xcd753f2077257c80,30,35),(0xb98827494228ec2,30,43),(0xefc3c0c1790b7e76,30,48),(0x96a1258f9ba6710,31,31),(0x4639c2094c54ed634,31,45),(0x5796e9f4945559c,32,43),(0x1484b5b75ac64c2e4,32,45),(0x177e10b237b7d5902,32,46),(0x7b24a2c5a1d638a6,32,49),(0xe44d1d3b696252d4,32,53),(0xf5cad6f49e884e8a,32,56),(0x22f5647d4f855720,33,35),(0x91707be20339b198,33,46),(0xdd65bef601f7932a,33,48),(0x43e44ed580f91524,35,38),(0x24b6650f209c760,35,42),(0x7679e99727c0ce8c,35,43),(0x3847199a37daa21b2,35,55),(0x56b87f52895ac89,37,43),(0x53baedd8d05a8093,38,48),(0xcfed9bcb9c1fb6e,39,42),(0x7f49beebd70ffeb,40,47),(0x86b84fb62a6ce4,41,43),(0x1afe363546550639,41,48),(0x209c56bdb449e73,42,43),(0x3023b466dd930c14,43,48),(0x94b6670be473d654,43,49),(0x572415a91388ba01,43,52),(0x1bbb60eb4118f173,43,53),(0x1d3521d964449c6d,43,56),(0x4ca95444ddd0d53d,44,44),(0x36fa20c0ee12d071,44,45),(0xbc7188a39ebfb618,44,56),(0x3c94f58278c820717,45,45),(0x95884f86cb3c56463,46,51),(0xa4c13117589e064a0,46,55),(0x3828920a67211df3a,47,52),(0x23bfb40c686cbd93e,49,49),(0x13978eba284de5f33,50,52),(0x5e53e1f3c3a771de3,51,52),(0x333c2e647d84ab01e,51,56),(0x3d212c8ca6e8d8521,53,53),(0x246ba7d44d46f069b,55,56)]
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
theorem conclusion : AffineWireTree.Solves t5852 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5852

namespace W113Vega13.C08.N5853
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5853
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5853.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x289cf,0x1101201010001,[.raw 2 0x177ddfd 21 0x5340531052f052e052d041d0212040e0f11012702]⟩,⟨2,0x225c5,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020138020a04]⟩,⟨2,62057,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x12f021938323619346430322e032a0229192702ac23321d0a1901c817]⟩,⟨2,46937,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f020f3819371436193405312330012b142714230820021e121d140d5a1b]⟩,⟨2,0x20c03,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,84118,0x1000210101110,[.raw 2 0x1ff7757 12 0x135012e012706012d020a04]⟩,⟨2,57410,0x1200100111000,[.raw 2 0x1fdf57f 8 0x131020138020a04]⟩,⟨2,87755,0x1101001010021,[.raw 2 0x177ddfd 6 0x13502012702]⟩,⟨2,0x2da0c,0x2101001010011,[.raw 2 0x377ddf5 8 0x13502012e020a04]⟩,⟨2,33592,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5853.length) := [(2525,0,0),(4593,0,1),(5790,0,2),(4613,0,3),(3151,0,4),(4809,0,5),(4830,0,6),(3917,0,7),(4800,0,8),(5147,0,9),(4152,0,10),(4797,0,11),(4145,0,12),(2101,1,1),(4615,1,2),(4478,1,3),(5234,1,4),(4290,1,5),(4827,1,6),(4520,1,7),(4295,1,8),(2950,1,9),(4177,1,10),(5752,1,11),(4182,1,12),(0x2272c,1,49),(3237,2,2),(4585,2,3),(3588,2,4),(4455,2,5),(4585,2,6),(3372,2,7),(4463,2,8),(4611,2,9),(3745,2,10),(5366,2,11),(4068,2,12),(2272,3,3),(4711,3,4),(4550,3,5),(4534,3,6),(4521,3,7),(4550,3,8),(4520,3,9),(4544,3,10),(4553,3,11),(4499,3,12),(0x109248,3,28),(0x195253,3,52),(2129,4,4),(4582,4,5),(4713,4,6),(5505,4,7),(4580,4,8),(4288,4,9),(5167,4,10),(4632,4,11),(5245,4,12),(2356,5,5),(4504,5,6),(4480,5,7),(4712,5,8),(5326,5,9),(4678,5,10),(3920,5,11),(4385,5,12),(2093,6,6),(4442,6,7),(4488,6,8),(5043,6,9),(4618,6,10),(4069,6,11),(4890,6,12),(0x30f40,6,32),(0x2c4aaa,6,49),(0x2c75f8,6,51),(0x567b35,6,56),(2620,7,7),(4487,7,8),(4252,7,9),(5000,7,10),(4209,7,11),(4910,7,12),(2356,8,8),(5317,8,9),(4668,8,10),(3902,8,11),(4408,8,12),(3155,9,9),(4593,9,10),(3302,9,11),(3288,9,12),(2436,10,10),(4155,10,11),(4522,10,12),(0x4671ff,10,47),(0xc2dae,10,52),(0x10675b,10,56),(2861,11,11),(5395,11,12),(2148,12,12),(0x364eff,12,47),(0x3077d,12,48),(0x46d36,13,48),(34152,14,43),(0x639b6,14,48),(90670,14,53),(0xbb9ff,15,35),(4749,15,43),(0x2c3ef,15,48),(0x5e77d,17,35),(15928,17,43),(20798,18,43),(0x68682,19,35),(24959,19,48),(0x1fbc9,22,39),(1152,22,44),(95172,22,47),(0x3599d,22,50),(0xa0812,22,52),(0x24841,28,52),(0x8f7cb,29,32),(0x7a6f5,29,35),(0x113bce,29,45),(0xa9d68,29,47),(0x5fc0d,29,48),(0x160cc3,29,52),(0x22107,29,56),(36334,31,35),(0xd7ad5,32,35),(5957,32,43),(0x5dfbc,32,45),(0xd4fc9,32,46),(48275,32,47),(0x6694c,32,48),(89189,32,52),(0x55e0f,33,35),(0x1ca3e,33,47),(0x20755,33,48),(48078,35,40),(0x92626,35,45),(0x4cf91,35,50),(0x17f223,35,52),(0x134ebe,35,53),(0x354e93,36,39),(0xe8d79,36,56),(1134,38,43),(90268,38,47),(23275,38,48),(1725,40,48),(1995,43,43),(61269,43,46),(0x191cd,43,49),(12955,43,54),(28475,43,56),(0xdaafd,44,46),(0x16e714,46,49),(0x17c081,46,51),(0xd8fe3,46,52),(0x1712a7,46,53),(92286,46,55),(0x168e08,46,56),(0xfb1db,47,52),(0x2dc20,49,53),(0x7c983,49,56),(0xe77db,52,52),(0xf6785,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1615,![25,-18,25,0,-23,12,4,-20,12,40,-7,-19,-21]),(25973,![2,2,4,0,-2,-1,0,-2,-1,-2,-2,4,0]),(478,![18,18,40,0,-16,-11,-3,-21,-11,-25,-19,36,3]),(1366,![1,4,0,0,0,-1,-3,-1,-1,2,0,-2,4]),(841,![10,40,3,0,-1,-10,-29,-5,-10,24,5,-25,38])]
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
theorem conclusion : AffineWireTree.Solves t5853 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5853

namespace W113Vega13.C08.N5854
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5854
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5854.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x2f2d487b9f6d2980747404,0x1000200111100,[.raw 2 0x1fff55f 17 0x12f02053605300a2e061d0219020e0a0d]⟩,⟨2,0xfad08280ec6470f808334,0x1101001012001,[.raw 2 0x177ddfd 10 0x1370135013306012702]⟩,⟨2,0x31ad96bfba2e1c0498d0f8,0x1000100211100,[.raw 2 0x1fdfd5f 19 0x12f02053605300a2e1423061d0219020e0a0f]⟩,⟨2,0x40fde548c2113482e34706,0x1001010110002,[.raw 2 0x1f775ff 12 0x13402220401370202020106]⟩,⟨2,0x1d13db8ef7429fc60cdfec,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13202013602]⟩,⟨2,0x1415f0d732b2443a464b14,0x111201010001,[.raw 2 0x357ddfd 27 0x19371934192d012b012632220a20141d0a140a0e4b15012e020104]⟩,⟨2,0x50076251db1e34b9a20ce,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x13f1b3541d4aa81acd489e,0x2111001010011,[.raw 2 0x357ddf5 8 0x135020a04012e02]⟩,⟨2,0x272b02cc24dc1d4b556178,0x1101001010012,[.raw 2 0x177ddf7 27 0x1350228372836232e052d032b2827061c061b0818081610155f17]⟩,⟨2,0x1ff344813c10b355944fc,0x101201010011,[.raw 2 0x377ddf5 10 0x12d020104012e020a04]⟩,⟨2,0xc59b37ff29ca2551d03f6,0x1001010112100,[.raw 2 0x1f775df 8 0x133020137020104]⟩,⟨2,0x612b0461e4aed02a0bd1c,0x101201010001,[.raw 2 0x377ddfd 21 0x12d02053705320a2f0a27021502140410020d1411]⟩,⟨2,0xc3236cb14c83fffd8c032,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013502]⟩,⟨2,0x3177c4ac0b585fcdd71f4,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x12df162bc47e77a58d4b70,0x110101001112,[.raw 2 0x35ddf57 12 0x13702020201060134022204]⟩,⟨2,0x4d9b05a62c1f4ab792432,0x1001010211100,[.raw 2 0x1f77d5f 19 0x1330205370f2e0a241e23081d020e0a010a0f]⟩,⟨2,0x3a6d6e33f0b880741452c,0x10110101102,[.raw 2 0x3dd775f 27 0x28372836232e052d032b2827061c061b0818081610155f17013502]⟩,⟨2,0x10a1df6115148ba9ef64d2,0x1010010101112,[.raw 2 0x1df7757 30 0x41374632412f032b372778230220041e201602151e10180e018c19012d02]⟩,⟨2,0x148f1b2a0b7289dc31576e,0x110101002001,[.raw 2 0x35ddffd 8 0x137020133020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5854.length) := [(0xbe3cc39806e6586752e0a,1,38),(0x31a2f27600dbb7fd0d7450,13,53),(0x354a4bf700c76bc8a55262,13,55),(0x898037e89ac5cb605f4e0,14,14),(0x8ff1dad992b83540f6d8c,14,21),(0xa4e86fda299dd282f0df4,14,22),(0x779e4bc93dfa63ce42a9c,14,43),(0x1614cabf366b84cbd31e30,15,55),(0x27f1cb0563aecc506d3440,16,16),(0x2d86ce3d5b1820152f5cfc,16,49),(0x1bb8151bf83181d737bde2,17,53),(0x538c1587b31c7dfdd7a0ce,18,51),(0x16ad4f9dffed66306e2e88,20,20),(0x5bad18df23d1de04e4f88,20,32),(0x628e0e6eb97d1bf50a5f4,20,33),(0x3e0722dccee5a42bdd3e2,20,43),(0x17767c568e3028f84b0eca,20,52),(0x134d637100893d3028736,21,48),(0x71c3979b24f15ff37fa9dc,21,51),(0x444f758d3ded018dbd7dd8,21,53),(0x11f3aaf24587b34b78d1d8,22,22),(0x3112e57104d1850aaa16e4,22,33),(0x33689a8e59a349b28b1d2,22,38),(0x64616300dd5b5f47239ca,22,47),(0x3786de03073f8ca4c1a540,22,52),(0x4012171f1f23fdaf6dcb94,23,29),(0x9d58f288b2d2e92e707e2,23,48),(0xa12bbf5203b2e3eff793c,23,51),(0x1f427f7b1bf29204f88c60,25,44),(0x67535c56e087a56d0896d2,25,45),(0x4e11548a583b6807576584,26,35),(0x23cb6c72735f4421dd3262,26,55),(0x237271cfe6d41167783efc,27,27),(0x23b3c15eb3537b0fc2b40,27,29),(0x194546087599b5bcbc3f94,27,30),(0x23ad5a273dc3a6ef954252,27,45),(0x8141fc0933e247badb7d8e,27,55),(0x2fcc7e53d94818c846f192,28,52),(0x38bf645b1f159fd85b967c,29,29),(0x1396374204679c95777ef8,29,32),(0x3b782abd95956e3005d8,29,38),(0x28bcee000db2b14c6f87ea,29,52),(0xf7ad07b3fd7f485b60654,30,45),(0x32b734d0a386d794e90c84,30,48),(0x42a2e6d80240443addfe40,30,54),(0x7c9b4de07ff1f502e92028,31,35),(0x34663f69ed65db7a6d7a8a,31,55),(0x47b3314646c923126d0b52,32,53),(0x6a1649dd650ca07695f9b8,33,53),(0xc6c73fb08540a991ec9ecc,33,55),(0x9cfd17c561cf2491113ec,34,43),(0xaf0b1c880343071d1f3fa,35,38),(0x111d473392fd177789bf80,35,40),(0x32efe7e45c207287da202c,35,41),(0x9c57ae231dda9aad32284,35,42),(0xdd720d088cf9a9e677ee4,35,43),(0x1e758819f0dd5785cdfa6,37,43),(0xd98ef598b2e7db5ade536,38,39),(0x8add2d209ef304dbddc7,38,44),(0xb8e086344dcebbcc7645f,38,45),(0xda31219e9281a7b42aa9e,38,47),(0x159530bf480ebbceac4ff6,38,55),(0xbcaa938afd21ab5b21529,39,42),(0x1ee238b4cda861e6a71f,40,48),(0xbf51ecb781a30b3fb675e,40,51),(0x46bfe64b7a20405b3c997,41,45),(0x854e7591f86a8622f4a9c,41,52),(0x5df59ff2f3ba3a583aeef,41,55),(0x15126a88b25ad0b97c2fc,42,48),(0x48111fcb367ffc8f0e7d2,43,45),(0x3a1fe696dd780c398fe7c,43,46),(0x12b92592e85429d45b6850,43,49),(0x13d7eede0ee63d30f84628,43,55)]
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
theorem conclusion : AffineWireTree.Solves t5854 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5854

namespace W113Vega13.C08.N5858
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5858
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5858.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x53e7eb050934cb66d28c0,0x111021010011,[.raw 2 0x357ddf5 25 0x28360a330530022b0a23141e141d041b0e0e080d4115012e02]⟩,⟨2,0x7d9a2b537f094e555f7900,0x111201010001,[.raw 2 0x357ddfd 10 0x12d020a04012e020104]⟩,⟨2,0xbc5b1842855cc83787a326,0x1000200111100,[.raw 2 0x1fff55f 26 0x12f021937193532347d30642e022a03293c1d281b0a1001fa15]⟩,⟨2,0xf312c8808661969eeb453a,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12f020a370f3505342330052d012a01296423041d081b02194617]⟩,⟨2,0x8974df3ca3d2e99be67baa,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12f0228360a330530022b0a23141e141d041b0e0e080d4115]⟩,⟨2,0x1b006a4122efd13afef501c,0x100101011002,[.raw 2 0x37ddd7f 27 0x138020b2b012a04a6220a1d0a1a0a1678156e140a0f6e0e04d815]⟩,⟨2,0x3b4a45423271547a9ade5c,0x1101201010011,[.raw 2 0x177ddf5 25 0xa3805370a3205310a2f052d041d04140413080e1915013502]⟩,⟨2,0x7cf7761f45dee4c6339e2c,0x1101001210001,[.raw 2 0x177ddfd 23 0x5340a31052f0a2d1e23021d02150212040e1413012702]⟩,⟨2,0xa4981936cd71db32e81640,0x100201011001,[.raw 2 0x37fdd7d 21 0x13802053705360535052f052e041d0215040e0511]⟩,⟨2,0xe66623654b59f009c418e,0x1000210101110,[.raw 2 0x1ff7757 10 0x12e020104012d020a04]⟩,⟨2,0x8cc0069b58ad9567ecf224,0x1101020010011,[.raw 2 0x177fdf5 27 0x1937143605340f2e052d012b061d02140210120e19150135020604]⟩,⟨2,0x1ac95898b910800c8caf2a,0x1101021010011,[.raw 2 0x177ddf5 17 0x538053702190218040e020d0a0d013502]⟩,⟨2,0x181e87e02645d7d4bed398,0x100100121110,[.raw 2 0x37df757 10 0x1370202040134020a04]⟩,⟨2,0x3dc3822a0ec6f842fc2d5e,0x10210101100,[.raw 2 0x3df775f 25 0x135020a3805370a3205310a2f052d041d04140413080e1915]⟩,⟨2,0x298009abb3750622f4bb9a,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0xad3f3bd7af731dde416c6,0x110100121100,[.raw 2 0x35df75f 21 0x538053705360a350a2f0a23041d060e0511013202]⟩,⟨2,0xb539ce4843787d2b0ec436,0x1001010121000,[.raw 2 0x1f7777f 25 0x13602192f012b02210220081e0a1d021b021902100a0e1e15]⟩,⟨2,0x266aea9fae496d53248eba,0x200100111010,[.raw 2 0x3fdf577 19 0x13702053505340531052d02200216060e0a0f]⟩,⟨2,0x7f281e9557e06d74208684,0x1211011000101,[.raw 2 0x1d75fdd 19 0x53505340531052d02200216060e0a0f013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5858.length) := [(0x316a7d6755f445df4a46e8,2,42),(0x81ee219de2d7e4e7ff6660,12,43),(0xcdcf7166ca14c799883c8,13,14),(0xe8f7adcd5cdd4c82cc348,13,48),(0x38997316c91c3d2bbd7951a,13,54),(0x11a6b490942cbebb38095f4,14,14),(0x453737d16cf01a7b0a28f0,14,15),(0x18a330f451ab5a07487a8b4,14,16),(0xcc41f6d8655c8d1dbe4548,14,18),(0x1750c3fda0d76f1f9b22ee0,14,21),(0xb6e89d44b7de4d45d56754,14,22),(0x156853174864e12dbb23c8,14,26),(0x227f342df47aee7a9cd3ae,14,40),(0x390efcdb85be79f376849a,14,43),(0x26d541f35c753034fdfd164,15,35),(0xe0a99220b0766c6a2c917a,16,54),(0x117624028547bd92d58520a,16,55),(0x379e269d3c040ad8d5dda8,17,17),(0x400ab4685610504a195c4,17,25),(0x8f8378f8c743f511377468,18,45),(0x1bbfcc8389c3051797b9952,18,55),(0x2fee750f1f6117437c8b00c,19,35),(0x25fef00615fcbf9669dc5a4,20,52),(0x26b5c66b1a33a18ca7015f0,20,54),(0x1c8e600ed0ccb0a8c1ffb3c,21,29),(0x9c11bb702f40cd2823f750,21,32),(0xb17a98fc063b41a0c548bc,21,47),(0x1a85de0e066e811da4868aa,21,52),(0x1861ab960015c8353d7a6c8,22,32),(0x18853bfd723b90ff97454e,22,43),(0xdd393a495219478cb6b816,22,52),(0x1c002003b720c80ef6912f0,23,45),(0xa584f8223a06933fa6c4dc,25,45),(0x228a5967fe6e5b00c9ce194,26,35),(0x18c7777d4d292a8c7c70e30,27,29),(0x26ac0ce589cc074466643e4,27,56),(0x23d0f34081da7a5e1b6360a,28,52),(0xdabfbb00f7b4f7f837ed3c,28,56),(0x105b5a9aa690e561ec93f8c,29,29),(0xead4bf440f14f0898f765c,29,31),(0x17c6be6d0fc4c21e837758c,29,32),(0x1abd2ef90a0549df488a08,29,43),(0xcbd9999a29c12d31efbc30,29,44),(0x59483adc4f04ce7f191414,30,30),(0x752a7dd4d4b0cf8029be2,30,42),(0x1c0d3e1d3c8c0c7f12b8886,31,48),(0xaafefc0a4ce06053e2f2c0,31,55),(0x84b1d5979aa12b496c58d2,31,56),(0x14ca7d883f8adba7624418,32,40),(0x1857d1b06c11ac75bd5230,32,42),(0x44b7bd8a941a96271b9f08,33,35),(0x7a7e9fee4e4279509b8af16,33,49),(0x36742ffc1236c3560fff80,35,41),(0xbf72f3dcb24d3cb2e2d50a,35,42),(0xb589118677a7e61519ef82,35,43),(0x2ca9c6ddfbe0c063bedec8,38,46),(0x155a3d7ad052c2f54178f2,38,52),(0x8def23acccf19ed444e99d,38,56),(0xa38325781a19c0fb6c863,40,52),(0x78e9a26d6789aa2ba293e,40,53),(0x52c62543a3fbf933e1ca1e,40,54),(0x4ed01cedcd96ce211edbb0,40,55),(0x7cb2480c6b24471f194a,40,56),(0x7b4982c5d82fca5a48947,41,53),(0x1ee139edb8b0dc4c9baba4,41,54),(0x5d0cc3b871b8c8e5cec1a1,42,52),(0xa472f9767ad43dbfd26fd,42,55),(0x5853c99b79994e0c358247,43,48),(0x804daefed40dc0a2c8e153,43,49),(0x612d3038b6960cadffcba9,43,52),(0x871f06fff8139c8253d8a6,43,56),(0xd5c3d184f515576f1e828e,48,55),(0x72fed563f976e43b77d4dca,53,53)]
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
theorem conclusion : AffineWireTree.Solves t5858 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5858

namespace W113Vega13.C08.N5859
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5859
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5859.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x18be8a1840c5bd12,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f0205380537283605330a30022b0420101e101d061b02190e0e080d411b]⟩,⟨2,0x150645d94d22256c,0x1000200111100,[.raw 2 0x1fff55f 26 0x12f021937193532347d30642e022a03293c1d281b0a1001fa15]⟩,⟨2,0x17247fa9cadcaa78,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12f020a370f3505342330052d012a01296423041d081b02194617]⟩,⟨2,0xaf62fc86708e0f2,0x100101211001,[.raw 2 0x37ddd7d 31 0x5370f310f300a2f282e0f2d012b46230220081f0e1d041228062d1b013802]⟩,⟨2,0x1329fde0701a5122,0x102101011001,[.raw 2 0x37ddd7d 10 0x130012f012d06013802]⟩,⟨2,0x93541bb8292e3b2,0x1101201010011,[.raw 2 0x177ddf5 19 0x5370532052f052e041d0212040e0a0f013502]⟩,⟨2,0x1ac9864aab3f43ae,0x1012010100110,[.raw 2 0x1df77d7 10 0x138020130012f012d06]⟩,⟨2,0x6667bda4fafbb8c,0x1101020010011,[.raw 2 0x177fdf5 27 0x1937143605340f2e052d012b061d02140210120e19150135020604]⟩,⟨2,0xc9f4e68a7b6cec0,0x100100211010,[.raw 2 0x37dfd77 23 0x137020f350a3405310a2f052d0a23041c0815080e1913]⟩,⟨2,0x176a1c229d3ff9a,0x1011011200101,[.raw 2 0x1d75fdd 23 0xf350a3405310a2f052d0a23041c0815080e1913013702]⟩,⟨2,0x1622a4be3fc8e8dc,0x1001010121000,[.raw 2 0x1f7777f 34 0x1360219381937193202c52f0d2b012a0229282114206e1e6e1d141b01820e03901b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5859.length) := [(0x78c52baf76d75368,2,21),(0x466dd79f11c74ac0,2,29),(0xca3bbc72c4b91b4,3,43),(0x28171e25a07bf32c,6,27),(0x466e0b2cf3cbd2cc,6,32),(0x70b011e18612eae,6,43),(0x5e880f19a30b5e5c,6,51),(0x396fb7eaeba96ffa,13,48),(0xef5ff8f03d2c9cc,14,35),(0x1deda6620884582,14,43),(0x18d14334418a7b66,14,46),(0xfed7f7327b42fa78,14,47),(0x589aed3458eec560,14,48),(0x45f5ac1cb176d38c,14,49),(0x2e1ab802cb282598,15,48),(0xc4237a57de87d12c,17,35),(0xc1022304f7dd25a6,17,46),(0x61391c312ff9f6f2,17,48),(0x262aad36a97b88,18,35),(0x12a0ac7ee8868,18,43),(0x445c462a3b4ebda2,18,45),(0x11c8745645a2e6c8,18,52),(0x4e62e99dace9622e,18,55),(0x599c1522d9b0908,19,48),(0x24db2ffe74f15c00,20,52),(0xc099f6646554040,21,32),(0x126b5d8b8f4284c,21,55),(0xc60880f97d4024c,22,33),(0x3607dbfadf1b2ff8,22,35),(0x323050cdf8ac2fa,22,47),(0xad3431312f88914,22,55),(0x38fb2fe0666cb36c,24,35),(0x2271a9cd0910a2e8,24,52),(0x669b2e3cd776608,25,52),(0x13bdc05501f56e4,27,29),(0x39830f9170f61de6,28,52),(0xb0ba4c432a59900,29,29),(0x44fe2f8dba2f064c,29,32),(0x99805fc79778db00,29,45),(0xd15b4563c42f55f4,29,51),(0xa5d729f69c55066,29,53),(0x9d866c8b430fa366,29,55),(0x1896a2bfae753324,29,56),(0x33f8b355a21cb1fa,30,46),(0x708c08f237fd79e0,30,48),(0x4a8652b86a92f6d0,31,35),(0x8313da93193dce6c,31,45),(0x17f4b800aa2498f6,31,46),(0x28ec34da44dbc280,31,48),(0x4d82c42798f2f946,31,49),(0x1d44a32b448ff808,32,36),(0x341613045e7b34e0,32,46),(0x4ac6e8b6c77de1a0,32,47),(0x705caca1a8365d62,32,49),(0x3cbc29e2c32832f0,33,49),(0xf93d5a48e471c64,35,38),(0x138d557142e8de52,35,42),(0x2087187084547fe0,35,43),(0x3794b1e46cec9b58,36,45),(0x2831012f6b98d18c,39,53),(0x754561976f7fc8d,40,52),(0xcc623e3c09539,40,55),(0x1216985bb873d3c,41,52),(0x38ecbcf2cc8802b,42,45),(0x33e331eaba5adaa,42,52),(0x66011e235693db,43,45),(0xa75943e3eec361a,43,46),(0x9ec5bd704904ead,43,48),(0xe89e4134f4dabeb,43,49),(0x431b6a4aa1e88fa,43,52),(0xa71994498528b3d7,45,46),(0x14eace336e5ed0ecb,46,51),(0x155283ee2fc16ac46,46,55),(0x85f7b35186ff97f5,47,47),(0x15826550f74e6381,48,49),(0xa9062b348acc45b3,48,55),(0x145579bae30fa7b58,49,51),(0x129f33c0df19351e9,49,55),(0x37076e69857fb084,52,55),(0x1246b49405941c427,53,53),(0x8905554907eefbd1,54,54)]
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
theorem conclusion : AffineWireTree.Solves t5859 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5859

namespace W113Vega13.C08.N5860
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5860
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5860.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,41185,0x1101001210011,[.raw 2 0x177ddf5 25 0x532053105300a2f052d1e23021d0413040e0a011415013502]⟩,⟨2,0x261f2,0x2100100111000,[.raw 2 0x37df57f 8 0x131020137020104]⟩,⟨2,42592,0x1000200111100,[.raw 2 0x1fff55f 21 0x12f0205350530052e052d041d02190210020e0a11]⟩,⟨2,0x4c6fb,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x12f0205350530052e052d1423041d02190210020e0a13]⟩,⟨2,0x22cb2,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1360219320c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,29887,0x1001010121000,[.raw 2 0x1f7777f 25 0x13602192f012b02210220081e0a1d021b021902100a0e1e15]⟩,⟨2,0x1ba2a,0x1101201010001,[.raw 2 0x177ddfd 21 0x5340531052f052e052d041d0212040e0f11012702]⟩,⟨2,0x18a07,0x1010210101100,[.raw 2 0x1df775f 10 0x12e020a04012d020104]⟩,⟨2,47749,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,12778,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5860.length) := [(6629,0,0),(12226,0,1),(12286,0,2),(12071,0,3),(12578,0,4),(11305,0,5),(11811,0,6),(11774,0,7),(11345,0,8),(11967,0,9),(11594,0,10),(12225,0,11),(13159,0,12),(5249,1,1),(11643,1,2),(12102,1,3),(12258,1,4),(11844,1,5),(12147,1,6),(12431,1,7),(11841,1,8),(12555,1,9),(12046,1,10),(12065,1,11),(12126,1,12),(0x1e906,1,22),(0x1f88fd,1,29),(0x1ed2df,1,49),(0x296bf3,1,52),(0x47aab,1,55),(5913,2,2),(12112,2,3),(12204,2,4),(11739,2,5),(0x41be5,2,6),(12295,2,7),(11710,2,8),(11882,2,9),(12042,2,10),(12433,2,11),(12466,2,12),(0x3cb36d,2,46),(0xad14c,2,48),(6049,3,3),(12060,3,4),(12112,3,5),(12102,3,6),(12089,3,7),(12113,3,8),(12139,3,9),(12104,3,10),(0x4a77cb,3,11),(12080,3,12),(0x10a50e,3,14),(0x4adf9,3,15),(0x3cf0d8,3,50),(0x160555,3,51),(6487,4,4),(11503,4,5),(12245,4,6),(12058,4,7),(11559,4,8),(11801,4,9),(12580,4,10),(11191,4,11),(12317,4,12),(0x1dd6e8,4,48),(6306,5,5),(11907,5,6),(12387,5,7),(12583,5,8),(12030,5,9),(12187,5,10),(12734,5,11),(11594,5,12),(5804,6,6),(12525,6,7),(11905,6,8),(11246,6,9),(12503,6,10),(12470,6,11),(12218,6,12),(20019,6,43),(0x47078,6,45),(0xc279e,6,53),(6002,7,7),(12417,7,8),(12308,7,9),(12396,7,10),(11567,7,11),(11601,7,12),(6296,8,8),(12017,8,9),(12143,8,10),(12766,8,11),(11614,8,12),(5564,9,9),(11919,9,10),(13290,9,11),(12569,9,12),(0x2377ba,9,52),(6543,10,10),(10991,10,11),(11463,10,12),(6344,11,11),(11956,11,12),(6409,12,12),(0x37392b,12,35),(0x212678,12,54),(0x251ed,13,47),(0x33fa0,14,52),(0x65291,15,35),(0x2844c,15,48),(0x6ad1a,16,47),(46445,17,47),(0x5ff4e,19,35),(157,22,50),(0x1afd8,22,54),(0x6ad2e,23,35),(0x7d3e3,25,54),(0xda3d5,26,35),(0x6ab06,26,46),(41842,26,48),(0x12a423,27,35),(0x1bfae,27,48),(0x62e48,29,31),(0xa27a9,29,33),(0xcf7a0,29,39),(32542,29,43),(0x1d0096,29,45),(0x174335,29,51),(0x8746e,30,46),(0x2431e,30,48),(0xd1d86,31,46),(0x2f1f3,31,48),(0x603aa,32,47),(0x627aa,32,48),(0x25a80b,33,35),(0x1648f9,33,46),(0x30154,33,47),(0xa02ee,33,48),(0x8a48c,33,49),(0x9808f,35,44),(0x1ab56f,35,45),(0xbc619,35,49),(0x239457,35,50),(0x15bba3,36,54),(0xa9ccd,39,46),(0x85aed,39,49),(43006,43,44),(88030,43,46),(16207,43,48),(35844,43,49),(47240,43,55),(0x4b371,44,46),(11843,45,45),(0x2098db,45,46),(0x2913af,45,49),(0x1020de,45,55),(48187,46,50),(0xcbac8,46,51),(0x2f4b2,49,51),(0x214300,49,54),(0x2002bb,53,54),(0x3cdef,54,54),(0x72e52,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(710,![17,-1,5,0,-23,4,-9,-14,4,17,-40,38,19]),(1514,![8,-1,17,0,-3,10,30,-16,10,40,-9,-30,-12]),(2432,![40,3,10,0,27,-31,-1,-9,-31,-3,-5,-19,32]),(864,![0,40,12,0,-2,5,0,-9,5,-11,1,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t5860 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5860

namespace W113Vega13.C08.N5861
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5861
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5861.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1ff01,0x1101001210011,[.raw 2 0x177ddf5 25 0x532053105300a2f052d1e23021d0413040e0a011415013502]⟩,⟨2,0x20e3e,0x1101201010001,[.raw 2 0x177ddfd 21 0x5340531052f052e052d041d0212040e0f11012702]⟩,⟨2,0x8c8b8,0x1000200111100,[.raw 2 0x1fff55f 21 0x12f02053505310530052e041d021b0219020e0a11]⟩,⟨2,887,0x111201010001,[.raw 2 0x357ddfd 23 0x53505340531052d0220041d0216020e0a11012e020104]⟩,⟨2,4831,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,25731,0x1010210101100,[.raw 2 0x1df775f 10 0x135020c04012d020104]⟩,⟨2,69010,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,3869,0x1100201010001,[.raw 2 0x17fddfd 12 0x13601340131060127020904]⟩,⟨2,54465,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5861.length) := [(1874,0,0),(3230,0,1),(3761,0,2),(2252,0,3),(2203,0,4),(1996,0,5),(2607,0,6),(1865,0,7),(2020,0,8),(3437,0,9),(2097,0,10),(2909,0,11),(4096,0,12),(1632,1,1),(3370,1,2),(2636,1,3),(2166,1,4),(2582,1,5),(2443,1,6),(2447,1,7),(2540,1,8),(3163,1,9),(2486,1,10),(2209,1,11),(3086,1,12),(0x125155,1,21),(19950,1,22),(0x9f04b,1,25),(0xc62d6,1,29),(0x57b049,1,46),(0x4be6b6,1,49),(0x49cab,1,52),(0x39e31c,1,54),(2153,2,2),(2005,2,3),(1371,2,4),(2430,2,5),(2995,2,6),(2095,2,7),(2425,2,8),(3368,2,9),(1921,2,10),(2619,2,11),(3564,2,12),(0x431c5c,2,48),(1497,3,3),(3502,3,4),(2537,3,5),(2954,3,6),(2252,3,7),(2538,3,8),(3277,3,9),(2340,3,10),(3062,3,11),(3271,3,12),(0x6e225,3,49),(0x366804,3,52),(1955,4,4),(2424,4,5),(1800,4,6),(2929,4,7),(2489,4,8),(2146,4,9),(3320,4,10),(2708,4,11),(2610,4,12),(0x4f819a,4,48),(1646,5,5),(3122,5,6),(3117,5,7),(3288,5,8),(2534,5,9),(2772,5,10),(2332,5,11),(1554,5,12),(1417,6,6),(3163,6,7),(3123,6,8),(1792,6,9),(2530,6,10),(2708,6,11),(1970,6,12),(0x222b7,6,43),(1498,7,7),(3077,7,8),(2658,7,9),(2935,7,10),(2497,7,11),(1667,7,12),(1648,8,8),(2504,8,9),(2789,8,10),(2333,8,11),(1514,8,12),(1341,9,9),(2638,9,10),(2032,9,11),(3173,9,12),(0x1e8095,9,47),(0x32794f,9,52),(1669,10,10),(2320,10,11),(1916,10,12),(0x2c9e73,10,47),(1813,11,11),(3390,11,12),(0xfec70,11,35),(2638,12,12),(0x51eb5,13,35),(97089,13,48),(0xf21b8,14,35),(0x257559,14,47),(0x8210c,14,52),(0x84f78,17,35),(0x367c9,17,48),(0x1175e4,18,35),(0x1cb6b,19,48),(2689,20,43),(0xb897e,20,47),(24429,21,43),(56184,21,45),(0x2ba3b,22,45),(19089,22,47),(0x5a1f4,24,48),(67118,25,35),(0x4c8a8,26,35),(77357,26,48),(0x84d20,27,48),(0x1c69a,28,48),(54556,29,29),(0x7f85f,29,32),(11452,29,33),(36918,29,43),(0x28fb0,29,44),(0x1ccb5b,29,45),(0x37b8e,29,48),(0x53308,29,50),(0x328a5a,29,51),(0x181edf,32,46),(0x5ab68,32,49),(0x128637,33,35),(0x2251a,33,48),(0x1b13b,35,38),(0x289a00,35,45),(0x11c48e,35,50),(0x6240c0,35,51),(33799,43,46),(0x31391,43,49),(49769,43,52),(0x66dae,44,46),(0x60ac8,44,49),(0xda2ed,44,54),(0x453934,45,46),(0xb4d41,45,52),(0x2197ba,45,54),(0x6c2537,46,51),(0x36fbf4,47,47),(0x1eaa22,47,49),(0x265d65,47,52),(0xc3b13,49,50),(0xcc628,49,51),(0x28645,50,52),(0x1ad9e0,51,52),(0x26bd2,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(55543,![4,0,3,-4,-3,-1,-1,2,-1,-4,1,-1,-1]),(1696,![28,0,27,0,-18,-16,4,-16,-16,-3,-22,26,40]),(16739,![3,0,1,2,4,-2,-1,-2,-2,0,3,-4,0]),(568,![14,-5,14,34,-28,7,-28,21,7,-40,4,-9,-9]),(2185,![15,6,23,-40,-19,-2,1,3,-2,1,13,-15,-17]),(880,![24,21,12,4,10,-20,-23,-20,-20,30,-1,-12,40]),(31245,![2,-4,1,1,0,0,-1,-1,0,1,1,-1,-2]),(403,![10,20,35,-1,-40,16,12,1,16,12,-18,-19,-10]),(78558,![0,1,-1,2,2,1,3,-4,1,2,-1,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t5861 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5861

namespace W113Vega13.C08.N5863
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5863
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5863.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,99929,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x40cb1,0x1000200111100,[.raw 2 0x1fff55f 17 0x12f0205300f2e0a23061d021b020d0a0d]⟩,⟨2,78996,0x1000100211100,[.raw 2 0x1fdfd5f 17 0x12f0205300f2e1e23061d021b020d0a0d]⟩,⟨2,34442,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x1ae26,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,70262,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x315ce,0x1001010121100,[.raw 2 0x1f7775f 8 0x133020135020a04]⟩,⟨2,0x1b21a,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,5001,0x110100121100,[.raw 2 0x35df75f 11 0x1934012b01261907013202]⟩,⟨2,22539,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5863.length) := [(2808,0,0),(6229,0,1),(5940,0,2),(5887,0,3),(6285,0,4),(6017,0,5),(6076,0,6),(6292,0,7),(6142,0,8),(6126,0,9),(6163,0,10),(6183,0,11),(5976,0,12),(3015,1,1),(6053,1,2),(6118,1,3),(6128,1,4),(6003,1,5),(6163,1,6),(6077,1,7),(6028,1,8),(6191,1,9),(6056,1,10),(6134,1,11),(6073,1,12),(2936,2,2),(6089,2,3),(6254,2,4),(6037,2,5),(0xe3f93,2,6),(6317,2,7),(6037,2,8),(6168,2,9),(6110,2,10),(6156,2,11),(6145,2,12),(3048,3,3),(5873,3,4),(6336,3,5),(6122,3,6),(6162,3,7),(6270,3,8),(6057,3,9),(6187,3,10),(6187,3,11),(5938,3,12),(97177,3,40),(43142,3,43),(0x6a091,3,50),(2928,4,4),(6347,4,5),(6121,4,6),(5732,4,7),(6471,4,8),(5877,4,9),(6096,4,10),(6176,4,11),(5536,4,12),(2920,5,5),(6077,5,6),(6334,5,7),(5774,5,8),(6291,5,9),(6093,5,10),(6013,5,11),(6673,5,12),(3033,6,6),(6115,6,7),(6035,6,8),(6126,6,9),(6093,6,10),(6063,6,11),(6157,6,12),(0xb3af8,6,45),(0x30e502,6,47),(0xf6f19,6,51),(0xbe191,6,52),(0x16ab3e,6,53),(2974,7,7),(6231,7,8),(6024,7,9),(6110,7,10),(6096,7,11),(5966,7,12),(2864,8,8),(6236,8,9),(6023,8,10),(5955,8,11),(6634,8,12),(3035,9,9),(6145,9,10),(6109,9,11),(5884,9,12),(0x4ef34,9,45),(3042,10,10),(6062,10,11),(6222,10,12),(0x287a7,10,53),(3017,11,11),(6324,11,12),(0xf0024,11,48),(2637,12,12),(0x92566,12,50),(0x19e3dc,13,35),(85025,13,46),(0x8646c,13,48),(50397,14,14),(0x4e5a2,14,35),(57348,14,45),(0xa892d,14,46),(0x12dbe3,14,47),(0x18f57,14,48),(0x5ae83,15,35),(94215,16,46),(0xb3d90,17,35),(81801,17,48),(97,18,43),(0x7007e,19,35),(0x5e53b,20,53),(0x19b26,21,45),(0x855e0,21,51),(2128,22,43),(0x53e0d,22,50),(0x46a22,23,35),(0x37122,25,48),(74149,26,35),(48986,26,48),(0xaaf43,27,35),(0x99bbd,27,48),(0x36a29,28,35),(0x5a2a1,29,32),(961,29,43),(0xf2653,29,45),(0x48e82,29,47),(16838,29,50),(0x2c8c1,29,51),(2669,29,53),(0xce0a3,30,46),(0x47aba,30,48),(0x80a36,32,35),(0x11fbca,32,46),(0x86774,32,48),(0x9951c,33,35),(15548,35,43),(27380,38,48),(0x2cc38,39,49),(55482,40,47),(1395,40,50),(2784,40,51),(6381,40,53),(25244,43,44),(16054,43,45),(48216,43,46),(32354,43,48),(46174,43,49),(0x58fbd,45,50),(0x4aa71,46,49),(0x3b9ae5,46,51),(0x385f9,46,52),(0x63e88,46,53),(0x164659,47,49),(0x196e3,49,50),(0x146a68,49,51),(0xa0b58,49,53),(0x206c9,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(792,![40,4,22,7,-20,3,3,-27,3,-8,-3,-6,3]),(40323,![0,1,0,1,0,-2,-1,0,-2,-4,0,3,4]),(681,![18,-40,-4,15,18,-14,1,3,-14,19,-12,-3,15]),(56391,![4,-1,3,1,-2,-1,1,-3,-1,-4,-1,4,2]),(1464,![2,-3,1,-10,-21,23,3,-11,23,-8,3,9,-40]),(0x279e0,![2,-4,0,-3,-1,0,1,2,0,3,-3,0,0])]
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
theorem conclusion : AffineWireTree.Solves t5863 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5863

namespace W113Vega13.C08.N5867
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5867
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5867.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x74cd69a27bfa267cc1fae,0x200100111000,[.raw 2 0x3fdf57f 27 0x13802012a0229012802261e210a1e1e1a0a140a12018e0e02ca15]⟩,⟨2,0x398ca0c9eff5186d67eb2,0x100200111000,[.raw 2 0x37ff57f 30 0x13802193532324b2f642e012b01261e1f461d0a171e151414280e019619]⟩,⟨2,0x17ed1283de3c27b5d036c,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020135020104]⟩,⟨2,0x2f93f8ddb1bf4e85e392,0x102101010011,[.raw 2 0x37dddf5 8 0x12d020104013502]⟩,⟨2,0xf248b4be660c5d2f2b7c,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x256ec84f2b2eb31eaaba0,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x1894e0e8e751c82b7b0cc,0x100101210011,[.raw 2 0x37dddf5 25 0x32383234192d012b012a32240a211e190a0e32064b15013502]⟩,⟨2,0x2c9ce3afaf311c5ebf42a,0x1000120110100,[.raw 2 0x1fdf5df 8 0x136022404013002]⟩,⟨2,0x7b070cd1991e77496030,0x1000120101100,[.raw 2 0x1fdf75f 31 0x12e0204f13604f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15]⟩,⟨2,0x21fe44d002106aafe6b98,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xf2fb2d95fc864c372252,0x111020010011,[.raw 2 0x357fdf5 27 0x2838053714350f32012b1427081d021b100e020d1915012e020604]⟩,⟨2,0x2083a92a4e5ad9f24d37c,0x111021010011,[.raw 2 0x357ddf5 31 0x4f13604f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15012e02]⟩,⟨2,0x2e07c8261fc04507dbce,0x111000210011,[.raw 2 0x357fdf5 40 0xbf53806873606a0341f2b102911fc2307981d0a1c0a1a04e21602b60e01a00d129519012e020604]⟩,⟨2,0x6d91e3aadd291f629ad6,0x111001210011,[.raw 2 0x357ddf5 29 0x1934012a039a2314200a1e5c1d141c1e1a0a150a131e0d029817012e02]⟩,⟨2,0x9157f6b2046ee65f1e0,0x111201010001,[.raw 2 0x357ddfd 23 0x1935192e192d012b01280a201e1d0a0e4b11012e020104]⟩,⟨2,0x692c0669a2d329388430,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x4119f55aa223d3cc9acfc,0x100201111000,[.raw 2 0x37fd57f 34 0x138020604192f03c22e152b012a0a1f01c81d0a180a1701d2140a1001d20e048d17]⟩,⟨2,0x2ba6c00e874b8e2c0b4fe,0x1011010200111,[.raw 2 0x1d77fd5 21 0x1936012b012a0a1d14160a150a104b0f0138020604]⟩,⟨2,0x11f12248a78e0a672606a,0x1211010000111,[.raw 2 0x1d77fd5 23 0x1938012b021d0218021608140210160e1e110138020604]⟩,⟨2,0x62104f8b4b937f454c9a,0x110101020101,[.raw 2 0x35ddfdd 24 0x192f7d2e072b012a01263c200a1f3c1d3c0e01af13013702]⟩,⟨2,0x462c74b885f2ed937e9c,0x110101200111,[.raw 2 0x35ddfd5 17 0x1934012b012a3206190901380135013206]⟩,⟨2,0xb40919c7eae78d2a3768,0x110121000111,[.raw 2 0x35ddfd5 31 0x19320c2b022a04a6240a210a1f781e781b0a0f6e0e04f11501380135013206]⟩,⟨2,0x3dd43f9ba59a4b1bb674,0x1001020110100,[.raw 2 0x1f7f5df 8 0x136020130022404]⟩,⟨2,0x456455d369c95edb385d2,0x1001020111000,[.raw 2 0x1f7f57f 31 0x138013501320619320c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0xa0e37a76841a7f3276b4,0x1001011020111,[.raw 2 0x1f75fd5 10 0x1320202040138020a04]⟩,⟨2,0x31bd838aa78ae25879986,0x1001010211000,[.raw 2 0x1f77d7f 17 0x13801350132061934012b012a32061909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5867.length) := [(0x48d5682e272d80f9200b6,3,41),(0x4fc433b4570c16d1656c,6,40),(0xa3b63d9c6d59055ecaf90,13,14),(0x7bd82acf1a9486a54596,13,48),(0x593b3f9ef702b5a5d5198,14,14),(0x251d54645b4e0303c50f8,14,18),(0x2b79c66635913f4990c74,14,31),(0x5d6b3306bff9cfdf5f954,14,33),(0x7bd82acf1a9486a54596,15,48),(0x247d30c991163d5793670,16,22),(0xede122899de3e9e62bd4,16,33),(0x2ff8f79469925770e478c,17,29),(0x45b4719101c5151d3bb3c,17,45),(0x5cac6480dab5324f0dc28,17,50),(0x39484d9f31cad7ef6542,18,43),(0x32a87cfbb9a5fa7980698,18,50),(0x2d76b041d35a1b767c808,19,47),(0x1933733657e4fbba3e0ec,20,21),(0x119104ac42d62bda0306c,20,22),(0x24205eb78388d227dfc40,21,21),(0xc9597a6e8f4cbcf2a79da,21,39),(0x25c5aaf04f64c20923aa,21,43),(0x3e3ce64d832904f145f64,22,31),(0x5d1e7c0c83f966de9968,22,39),(0xa778d8cf095cffec67ea,22,43),(0xa4d0b980a0375e435e8c,23,32),(0xb6eb871b960cbfce708fc,23,35),(0x8ab6ed310c644728e9c10,25,29),(0x3dcef8bee8dcdf78e5e0,25,43),(0xf1591ce7b2bc8180aea04,26,47),(0x829836249f498aafc20e0,26,50),(0x43cf02b596eb6b4246ec4,26,55),(0x586865f439123c7dd8598,27,29),(0x3e984a39720c1c6934a,28,43),(0x13765f3e45b5fe4e66048,28,50),(0x217feb7cd52d52ed290d0,29,29),(0x7163a490fbfb4d26f2754,29,32),(0x297d35cc7a04e2c709ea,29,38),(0x15c6c208a60d9bb0898b0,29,42),(0xa614ae9ccd2dea7240f0,29,43),(0x2d28a6ffa23b932e42d24,29,54),(0x451b4ff366ab7a8f4e254,30,46),(0x31cd0fec15fcca639ba60,31,31),(0x18548d809830a615bf258,32,32),(0x3982930045929b4d7cca,32,43),(0x3bbd61b8b4d56566c4acc,33,33),(0x148f04501908652a9a0602,33,49),(0x11b8d23a83eb01a9aedd,38,45),(0x1d09b3a15cd090c3eb7ba,38,46),(0x2500d4384966e119f27ec,38,47),(0x397f72b3bf287d91e0df,38,50),(0x116dbd7d1fcab1df87ed,38,56),(0xd8fb79e212dd824fa72,40,43),(0x1fcb56caa74bbda9c53d,40,48),(0x8df22103cbdfaafa6121,41,47),(0xe0e10a26e120b026acb4,41,53),(0xf9a70e69602d2469e1f3,41,56),(0x2b536b52d84954ba1e2e5,42,46),(0xeb5d77e5982ebbbed411,42,47),(0x1c4a56f2dfae30751fcb4,42,50),(0xff4a99923c6ad195a2ce,42,56),(0x4708f197d5feea8df9df,43,47),(0xf9ead409bfd0407b5a4b,43,49),(0x6d8bc4bf492710100a06,43,53),(0x60e0c0306499f6f3df91,43,55),(0x3e28f4e5707beed06693,45,45)]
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
theorem conclusion : AffineWireTree.Solves t5867 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5867

namespace W113Vega13.C08.N5869
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5869
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5869.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4378db5ca7525a,0x2100100111000,[.raw 2 0x37df57f 6 0x13102013802]⟩,⟨2,0x4abbbb52544816,0x102100111000,[.raw 2 0x37df57f 10 0x1390134012d06013802]⟩,⟨2,0x4b37d1f3f8ac98,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x12f0219391930322e012b012a64230a1e1e1d0a0e3213]⟩,⟨2,0x1aaaf9c7fc0e38,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f0204f13604f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15]⟩,⟨2,0x3e3b72f3001a34,0x1101201010001,[.raw 2 0x177ddfd 10 0x1380131012d06012702]⟩,⟨2,0xa913423e6d9c8,0x100100111002,[.raw 2 0x37df57f 30 0x1e1347d317d3001c82e01af2d0c2b02280196230a1d141902ac15013802]⟩,⟨2,0x13d7d890ad9058,0x102101010001,[.raw 2 0x37dddfd 13 0x12d0201380137013501340209]⟩,⟨2,0x63456a833b12e,0x1010210101100,[.raw 2 0x1df775f 12 0x12e020a0401340132012d06]⟩,⟨2,0x2206ecbfcddcb0,0x1010210101110,[.raw 2 0x1df7757 10 0x1380131012706012d02]⟩,⟨2,0x22bee5fce9341c,0x1012010101110,[.raw 2 0x1df7757 13 0x1380137013501340209012d02]⟩,⟨2,0x10742cf6fc22ae,0x1012011000111,[.raw 2 0x1df5fd5 10 0x1380201390134012d06]⟩,⟨2,0x12af02131c6cc8,0x100101210001,[.raw 2 0x37dddfd 17 0x12d022402230601380137013501340209]⟩,⟨2,0x74fc5952dfab3a,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1390219320c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0x25b37d577a22d2,0x1001010121000,[.raw 2 0x1f7777f 29 0x139021936193201962f072b022a1e210a203c1e461d0a103c0e01e117]⟩,⟨2,0x1a3c2bcb4e6cba,0x110121000111,[.raw 2 0x35ddfd5 27 0x19320c2b022a04a6240a210a1f781e781b0a0f6e0e04f115013902]⟩,⟨2,0x102a61a5379b3a,0x1002010111000,[.raw 2 0x1ff757f 10 0x1390201380134012d06]⟩,⟨2,0x94ecd39a8fdea,0x1001010211000,[.raw 2 0x1f77d7f 13 0x139021934012b012a32061909]⟩,⟨2,0xf5b9c4ce15e2c,0x1010011200111,[.raw 2 0x1df5fd5 14 0x138022402230601390134012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5869.length) := [(0x68ae6b4008e29a,3,43),(0x20ecc5fb4868c4c,6,25),(0x10de5a26468dbac,6,32),(0x3a48a791c0987c,6,33),(0xe0058da2e8610e,6,39),(0x1afd5d0a0a7c5e,6,43),(0x274ed819541ba10,13,47),(0x16c30d7ce702814,13,48),(0xe61e24312d16a8,14,49),(0x5d244e48fd2d44,16,52),(0x5822db9e1aca4e,16,57),(0x60284a5d5ca014,17,35),(0x4b89f74e9e88b8,18,45),(0x756f73ceeeffbc,20,47),(0x132b8e2201de2e8,21,35),(0x3077f509182ae,21,43),(0x65d45cf033b30,21,45),(0xd32681b7982000,21,47),(0x254ee35e1d4cb8,22,45),(0x3df0f9a381dc3a,22,47),(0x14b328df9fc133a,22,50),(0x16b12ac36016538,23,35),(0x11663507dac9160,24,35),(0x7efc16d43221f0,24,46),(0x2f29dab1499e56,24,57),(0x3ca0f1180f04bc,29,30),(0x1137387b8d65170,29,32),(0x17ab6da126fdc44,29,35),(0x26b8b9642e9185e,29,39),(0xdbe7949882136,29,43),(0x273025b6642d7c0,29,45),(0x176298bf20de70a,29,50),(0x128baf84d5ec7aa,29,54),(0x1c532e682106834,30,46),(0x615265c9f5ae0,30,47),(0xa569e1db6e6eba,30,48),(0x9da835ef0cd3e6,30,52),(0xc871bd4ad44ee,30,57),(0x1f1b022dbafef0,31,46),(0x1031a358231c31c,31,48),(0x14d2fffe9775166,31,49),(0x1af59b7a981bcf6,32,46),(0x1ee4224f4a95ef2,32,47),(0x22e2d3b5c178ece,32,48),(0xce570d8375f006,32,52),(0x14f41a8853d08dc,33,35),(0x81a325f8d7254c,33,47),(0xeb2ffb9427be28,33,49),(0x24a87c13e6c0fc,35,38),(0x40fcbd19a0bcc6,35,43),(0x7ff5b31106f5c,38,47),(0x16503c8cc7a80b,38,57),(0x2d26c91d1dc858,39,46),(0x1d1a81a09a58572,39,57),(0x187bc83b29d19d,41,48),(0x9ff4a7b268b48,41,57),(0x7d677f9817578,42,45),(0x4678edae7eede2,43,46),(0xd85c591cffeda,43,48),(0x32c0b4d80b5533,43,49),(0x144651883152b1,43,53),(0x3c6e8cb13c8299f,44,46),(0x26cf111594c8531,45,45),(0x10931628bcd8c3b,45,46),(0x721b94064a8bbb0,45,49),(0x32777809cb4c4ae,46,46),(0x1fe06ff6c7fc147,46,52),(0x14c5a4889b3055a,47,55),(0x234c9c222a979a2,49,49),(0x201667fd17f8973,49,52),(0x412a6407c1ba656,49,55),(0xb936da40977e8e,49,57),(0x100a42581fe0749,55,57)]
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
theorem conclusion : AffineWireTree.Solves t5869 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5869

namespace W113Vega13.C08.N5870
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5870
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5870.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,42172,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12f0201390136013006]⟩,⟨2,0x4a59c,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f0204f13604f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15]⟩,⟨2,8683,0x2100100111000,[.raw 2 0x37df57f 6 0x13102013802]⟩,⟨2,0x29ab7,0x1200100111000,[.raw 2 0x1fdf57f 10 0x1310201390136013006]⟩,⟨2,64806,0x1101201010001,[.raw 2 0x177ddfd 10 0x1380131012d06012702]⟩,⟨2,29552,0x1010210101110,[.raw 2 0x1df7757 10 0x1380131012706012d02]⟩,⟨2,0x241ea,0x1012010101110,[.raw 2 0x1df7757 13 0x1380137013501340209012d02]⟩,⟨2,6543,0x1100201010011,[.raw 2 0x17fddf5 14 0x13901320131060135012d012706]⟩,⟨2,32429,0x110101000112,[.raw 2 0x35ddfd7 38 0x1390202c53701e13602ac3501c83103a93003a92e01c82d222b092850190182165a12099719]⟩,⟨2,0x2f08a,0x1001010111002,[.raw 2 0x1f7757f 38 0x2c53701e13602ac3501c83103a93003a92e01c82d222b092850190182165a12099719013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5870.length) := [(5120,0,0),(9686,0,1),(10095,0,2),(9866,0,3),(9683,0,4),(9776,0,5),(9705,0,6),(9726,0,7),(9712,0,8),(10334,0,9),(9682,0,10),(9362,0,11),(9794,0,12),(5064,1,1),(9649,1,2),(9732,1,3),(9745,1,4),(10132,1,5),(9803,1,6),(9706,1,7),(10164,1,8),(9616,1,9),(9616,1,10),(9900,1,11),(9334,1,12),(5102,2,2),(9747,2,3),(9681,2,4),(9810,2,5),(9804,2,6),(9560,2,7),(9933,2,8),(10553,2,9),(9624,2,10),(9348,2,11),(9662,2,12),(4890,3,3),(9884,3,4),(9737,3,5),(9809,3,6),(9803,3,7),(9734,3,8),(9788,3,9),(9811,3,10),(9793,3,11),(9859,3,12),(0x12b8c0,3,13),(0x32b0c,3,43),(82226,3,47),(0xbbf05,3,53),(0x378cc8,3,55),(4977,4,4),(9573,4,5),(9717,4,6),(10040,4,7),(9486,4,8),(9327,4,9),(10123,4,10),(9837,4,11),(10168,4,12),(5115,5,5),(9870,5,6),(9573,5,7),(10199,5,8),(10094,5,9),(9496,5,10),(9788,5,11),(9271,5,12),(4932,6,6),(9766,6,7),(9911,6,8),(9921,6,9),(9798,6,10),(9816,6,11),(9704,6,12),(0x507ad,6,32),(0xd2b22,6,35),(74143,6,43),(80657,6,52),(0x3ad87,6,54),(0xeb1c0,6,55),(4990,7,7),(9583,7,8),(9298,7,9),(10041,7,10),(9951,7,11),(10060,7,12),(5108,8,8),(10106,8,9),(9541,8,10),(9787,8,11),(9219,8,12),(5801,9,9),(9328,9,10),(9040,9,11),(9356,9,12),(5128,10,10),(9774,10,11),(10113,10,12),(0x8c9f4,10,48),(0x264840,10,55),(5303,11,11),(9985,11,12),(5252,12,12),(0x258715,14,47),(0x4bd51,15,48),(0x3297f,17,48),(0x41caf,19,46),(0x206db,20,46),(0x2dfd3,20,55),(0x2a8d2,21,55),(3203,22,43),(0x147a30,24,46),(0x25c9e,25,35),(0xbc2e2,25,45),(0x5bfdb,25,48),(0x20e76,25,55),(48162,26,46),(0x114233,29,32),(83669,29,43),(0x145fca,29,45),(0x10076a,29,54),(0x19a4e5,29,55),(0x174b3f,32,35),(0x204470,32,46),(0x1ecda3,32,47),(0x891bb,32,48),(0x3d383,32,52),(0x3ec3d,32,53),(0x41c6e,33,48),(9895,35,38),(53464,35,40),(0x211b5,35,43),(0x33533,35,44),(0x8eff2,35,46),(0x5d97d8,35,49),(0x514ce5,35,50),(0x4e8f20,35,51),(0x262659,35,53),(23540,36,55),(59340,38,48),(0x45e76,39,46),(0x48aba,39,52),(33074,40,48),(0x340c0,43,46),(87135,43,47),(48048,43,49),(36821,43,53),(26254,43,57),(0x2a4d6c,44,46),(15348,44,52),(0xa176f,44,57),(0x39f9c,45,45),(0x1b2307,45,49),(0xc442f,45,53),(0x18a9d,46,47),(90063,46,52),(0x18887a,46,55),(0x1cd595,47,47),(0x174c6b,47,49),(0x13e30b,47,50),(0x145eb8,47,53),(0x1e628b,47,55),(0x66769,49,50),(6503,49,51),(0x120631,49,55),(0x3461b,50,50),(0x287c3,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(924,![11,3,17,-1,-14,13,3,-13,13,40,-14,-18,-18]),(517,![3,-13,-3,0,-9,-4,-3,-9,-4,14,-33,40,19]),(388,![40,15,-4,0,1,-4,-14,1,-4,-19,-22,-11,0]),(72,![22,-38,21,5,12,-33,-4,7,-33,27,18,-30,40])]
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
theorem conclusion : AffineWireTree.Solves t5870 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5870

namespace W113Vega13.C08.N5872
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5872
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5872.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x31fd5ced117a11445578,0x1000100211100,[.raw 2 0x1fdfd5f 31 0x12f020f3805370a362830052e0f2d012a0f270a255023021e041d06193c1b]⟩,⟨2,0xe14a57b6b271c1ecd504,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13701360131020108013002]⟩,⟨2,0x948817ba0b80d23dc17c,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f0204f13604f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15]⟩,⟨2,0x2ac794dc11700712c20ee,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12f02013701360130020108]⟩,⟨2,0x5953d8390b3750116038,0x111021010011,[.raw 2 0x357ddf5 31 0x4f13604f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15012e02]⟩,⟨2,0x14cc3985aa8e72f777dba,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x111e7ad80793d4132149e,0x2100100111000,[.raw 2 0x37df57f 12 0x13102013701350132020108]⟩,⟨2,0x1a26fa5cb3559a5b18042,0x1001010121100,[.raw 2 0x1f7775f 8 0x133020138020604]⟩,⟨2,0x1c3ffb76abb712994de0e,0x1001010120100,[.raw 2 0x1f777df 12 0x1360201380130012f020608]⟩,⟨2,0x241984d3a008eb54908c,0x1021010101100,[.raw 2 0x1f7775f 8 0x135020138020604]⟩,⟨2,0x12474fb8cebb8c18ff9de,0x1101201010001,[.raw 2 0x177ddfd 25 0xa3705350f320f31052f0f2d021d02140212040e1915012702]⟩,⟨2,0x73e3921284fcec694dc,0x111020010011,[.raw 2 0x357fdf5 12 0x1380136013006012e020604]⟩,⟨2,0xb33c7546eb46e1a4d43a,0x1010210101100,[.raw 2 0x1df775f 10 0x12e020a04012d020104]⟩,⟨2,0x6d747b51f2042ab3fafe,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0xf91324fa053fd7fd0f8c,0x110101001112,[.raw 2 0x35ddf57 22 0x1370130012f020108013801350132012e012d02230c]⟩,⟨2,0x7630e7dcc4cae295ac8,0x1001011020011,[.raw 2 0x1f75ff5 11 0x132021934012b01261907]⟩,⟨2,0x13b41ddca89e390fbb084,0x1010010200111,[.raw 2 0x1df7fd5 18 0x138013701350132012e022302010e012c02]⟩,⟨2,0x4cd64eecdcee90d117de,0x110100120100,[.raw 2 0x35df7df 31 0xf380f371936053505340a3105270a230420021e041d1e1701320130012f06]⟩,⟨2,0x6a9004ca9e49841adaac,0x110100121100,[.raw 2 0x35df75f 11 0x1934012b01261907013202]⟩,⟨2,0xe2ba3db900caaae67166,0x1001010210001,[.raw 2 0x1f77dfd 18 0x13801350132012e012d02230c0134020604]⟩,⟨2,0x8440f95f1ecbf5fad7e8,0x100101210001,[.raw 2 0x37dddfd 32 0x1e13701e13101c82d192c062b012a642701c823321e5a1902de150135020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5872.length) := [(0x252a06abe1f5a06326700,3,14),(0x69470008e9c4ffc3dd04c,3,33),(0xe94163af07d7966db754,6,17),(0x4c6ecdbd069149c5b3a3c,13,35),(0x41e4f1a4d4a4dfa2bb78e,13,47),(0x1f3e55bd9ec650a7cf7d8,13,48),(0x100b5abc9bd520462eea,13,49),(0x27ce786b67dad63ceba30,14,14),(0xa9f82c5e1135676dd3c,14,43),(0x45d9fcfa8f01097b52a36,14,49),(0x1a6848988b5ad9de039f6,14,53),(0x1a7f83706ef99d1534348,16,47),(0x572e31c9371cc51556640,17,35),(0x2aeb92f715e127c383eaa,17,49),(0x3cb0c37b3e74287c096e,17,50),(0x4cfb3f7c4d78ae807dc14,18,50),(0x14107b18b8a857adacc88,19,35),(0xe0970957a34abac6fd46,19,47),(0x198965ca0f949e9baba26,19,50),(0x14391e5e1da27fa1316,20,43),(0x34c3cddb52e1b2368a976,21,47),(0x2c79810fff6a23b1559e,22,43),(0x44abcda99e9e99eb7f1e6,22,50),(0x100979d716ae549d3f568,22,55),(0xba11062e30524bbd4430,23,35),(0x9159437233e567b6df890,24,35),(0x595d752ea82525c9b8e4,24,46),(0x3a94d9e94c2fb7b00fbe,25,43),(0x177877ba96980ab186900,25,45),(0x110c4c2723e770e6f789e,25,50),(0x217e90aeeeb20da440326,25,54),(0x11b80dac65b5521ba577e,26,49),(0x1c952003899a405db8ba,26,55),(0x5aa63e35afa2519a10f10,27,46),(0x12d870a58bc7c22882ec6,27,55),(0x3ad651bca9ad80a3a9d54,29,29),(0x177be4ae5c44622671f08,29,32),(0x2e934055f7421dc8207de,29,39),(0x2d81621be14389d8dcd0,29,43),(0x406f088f69aa7b790fd8e,29,44),(0x4a3964af07143d3cfcb1c,30,46),(0x22073a8d32c2d1904f7b6,31,48),(0x2a5daf401617180b644ca,31,52),(0x167ec53763e08273760cc,31,55),(0xa60c489268a9c4bea348,32,44),(0x14153029fa4a813b5e720,32,47),(0xdbe452da2d05f6430e1dc,33,35),(0x2f2d1757c73f71c27096c,33,47),(0x607be1ddf440d6d8454b8,33,49),(0x2ff04e0fc709fc987579a,33,55),(0xbca32a8e393e146785a0,35,41),(0x16dc791ce77ad0e6c44c6,35,42),(0x63fe923a911dba576073,38,44),(0x17b235f12b9ea9f09ff15,38,46),(0x1c54ca0787787ddab7df,38,49),(0x1e1db132abf1b58fcda8,38,53),(0x47b121427e228dc28776,40,48),(0x486c053c29aa7754a227,41,48),(0xca9f7f9fef86e8508df2,43,46),(0x4cb5928cabf9e0c0af0b,43,48),(0x1e19d590af04cd91c71c7,43,49),(0xaabe8be02b9474e5fc86,43,50),(0x11c4ab3d5521dd447c388,43,53),(0xfee899455826ed6b3e37,43,55),(0x314989bc36ebb1b511842,44,44),(0x1ce6b65bfa062d92a3e9b,44,45),(0xa3396a0ac28ed01c9398d,44,46),(0xc9172a5696689f7661e8d,45,45),(0xd8f2eaebacdcf8918bf8b,46,52),(0x113d233cd2ed4f1c7eb6e1,46,54),(0xb106ddcc6c739a38d98ea,49,49)]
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
theorem conclusion : AffineWireTree.Solves t5872 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5872

namespace W113Vega13.C08.N5873
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5873
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5873.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xc55dff9f2811950699e52,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x1e71986ed7dc93975d374,0x1000210101110,[.raw 2 0x1ff7757 24 0x12e0201044b3719354b2d032b032805265a1d141602ac11]⟩,⟨2,0x495a91357270edc8ec24e,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12f02013701360130020108]⟩,⟨2,0x176823f3c4a91d1f53e3a,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13701360131020108013002]⟩,⟨2,0x4f33e8a6b242d8ec1f0c8,0x1001010111002,[.raw 2 0x1f7757f 34 0x193819367d3501c83101c8304b2e4b2d0c2b0228461932183c1603a9190137020104]⟩,⟨2,0x48176bab6b07f4d4555c0,0x111021010011,[.raw 2 0x357ddf5 31 0x4f13604f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15012e02]⟩,⟨2,0xb2b10f4268946ee6f70a,0x1001010111210,[.raw 2 0x1f77577 8 0x133020104013702]⟩,⟨2,0x10b82ec33d29a7e0b17f2,0x2100100111000,[.raw 2 0x37df57f 12 0x13102013701350132020108]⟩,⟨2,0x30e4d48987ad56bf4920,0x111201010001,[.raw 2 0x357ddfd 24 0x4b3719354b2d032b032805265a1d141602ac11012e020104]⟩,⟨2,0x7fc3b2334b5e1610ab92,0x1100200111000,[.raw 2 0x17ff57f 27 0x13102193819371932012b1927021f0c1d0a1b021802150a143717]⟩,⟨2,0x309178e07e59b609193a4,0x1101201010001,[.raw 2 0x177ddfd 25 0xa3705350f320f31052f0f2d021d02140212040e1915012702]⟩,⟨2,0x58a3f9d3bba954010ed6,0x10110201110,[.raw 2 0x3dd7f57 29 0x127021938053705363231142d012b3c230c1d0219081504120c0e3c19]⟩,⟨2,0x54e45152c8cd9114c515c,0x1001010110200,[.raw 2 0x1f775ff 12 0x1360201370130012f020108]⟩,⟨2,0x15a52b6ad81f5a23bdf9a,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x1db0b619c0c4516555a08,0x110100201110,[.raw 2 0x35dff57 22 0x134027d3819371936092b042a062804266e19039011]⟩,⟨2,0x3a6804494e71ba40f8e58,0x110100121100,[.raw 2 0x35df75f 11 0x1934012b01261907013202]⟩,⟨2,0x3a0d4e4e09a85e4fde3e4,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020135020104]⟩,⟨2,0x4ae18e316be64b459dca,0x1001011010201,[.raw 2 0x1f75dfd 10 0x1370133013206013402]⟩,⟨2,0xb6a772f617ffdd7b6b2a,0x110101000201,[.raw 2 0x35ddffd 8 0x137020133020104]⟩,⟨2,0x22212b6e168ed46cb8700,0x110101001102,[.raw 2 0x35ddf5f 12 0x1370130012f060132022204]⟩,⟨2,0x487d220355bc608c3d2e,0x100101210001,[.raw 2 0x37dddfd 32 0x1e13701e13101c82d192c062b012a642701c823321e5a1902de150135020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5873.length) := [(0x24667a9fce5214cd453d8,13,35),(0x5d5a92f9c24513611e292,13,48),(0x1cc1f6904fe79b84dbae18,13,49),(0xa436dade45e91f43bc658,13,56),(0x686aa3e0f2c3d6a1a6b40,14,14),(0x41a743786fe709b53a178,14,33),(0x13224243949a83f55d8a,14,43),(0x30e0f278907d53fc03ef0,14,55),(0x8f132ec94aa464b29d30,15,43),(0x12bed518b6c92e67260cf8,15,49),(0xf017ce47177291aec8b8,17,43),(0x10375c00b57cae40f29f1c,17,47),(0x2b5d43731b358a8d99cda,17,52),(0x5f7e07353b3182c1d7968,17,56),(0x20a4a83867ad401dba92e,18,49),(0x11cf0f0c705692f15ad5d8,19,35),(0x43ad51af233424c86aeec,20,53),(0x1425a31c668e65dbb714,22,33),(0x14288046261477ac5bfb6,22,43),(0x2a209b52db66af4f85e70,22,50),(0x2c7a5ccb0535108e7be24,23,52),(0x18469f45e25fdc6c6d7bc,24,35),(0x9137863349d4574d34e,24,43),(0x66faa2daef85f180d6774,24,52),(0x9d258b9c83f91a99f9cd8,25,45),(0xc7e0e2b26fea280272444,25,54),(0x6e497248b5fafd16aa780,26,35),(0x79a0c6ab4989df3f2a32c,26,49),(0x1de441194ab2c9b2ce2ed2,26,56),(0x5b9f3cadf060770449050,27,52),(0xc465f0a9c5c2fddcaa244,29,29),(0xfd629929a1e2cf3da134c,29,32),(0x8142609f51f0bf13fd74,29,43),(0x130b533e429e1cdd34e3b2,29,44),(0x10e2389af604ba5e5c9e94,29,54),(0x181ced27b05787c1e05e30,30,46),(0x1057b3765966328d624e84,30,48),(0x86dadd32dff9f6e68452,30,49),(0x2309917fc4a3f103e25aa,31,48),(0xb4644b8095e417e92c4f6,31,49),(0x14c14562544ec15c422b9a,31,55),(0x3e52d99cbd13681c5ba98,33,33),(0x308b70e2868e11eac95188,33,35),(0x3c7194a0bf0b76fd4e7ba,33,48),(0x882ac83df523b22811cfe,33,49),(0x41db4e53ba05e321c97ec,33,52),(0x22c009395e628a9894ce2,33,56),(0x107ae3bfd5e8523f6ea5e,35,41),(0x19962d7dbd84455aa78f,38,43),(0xec98648f2d7bf648ba52,38,46),(0x37809dcab09d2bd299c2,38,49),(0x477fed6b2f026ebbdf1bc,38,52),(0x183ea9bae95f094d69b40,38,53),(0x136b32ac485ca92aa00cf,38,55),(0x41601fa9bfc81d965d26d,38,56),(0x2468521ba097a700aa14,40,43),(0x1bf9dc9748e928bbe0a7,40,48),(0x2d5c5be473efa9800413,40,49),(0x3696e674b2dc6a1c73ad0,40,56),(0x19d9b95e26bfb96d89f9,41,49),(0x788c6a03d72e30bb4187,41,52),(0x2d7b0105bc28a31f0154e,41,56),(0x6d22c28182eaeebecbc,42,43),(0x1010334bd6666ad999f0,42,45),(0x119e9681bf867dae90549,42,52),(0x21199a6d6834dbda2559,43,45),(0xc8cbccf243b21d3f6251,43,49),(0xa31c9eda37a3a91f0f91,43,52),(0x2523d0ddebaef734d0bc,43,55),(0x329b988551fa5462e0a5e4,45,45),(0x1309a0ea037e5f57408ff,55,55)]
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
theorem conclusion : AffineWireTree.Solves t5873 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5873

namespace W113Vega13.C08.N5874
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5874
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5874.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x37adbbde152f94368,0x1000200111100,[.raw 2 0x1fff55f 17 0x12f0205300f2e0a23061d021b020d0a0d]⟩,⟨2,0x65b9b3456db1491f6,0x1000100211100,[.raw 2 0x1fdfd5f 17 0x12f0205300f2e1e23061d021b020d0a0d]⟩,⟨2,0x14b24fa97c54487d4,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x149dcd1fca2aaeebe,0x111201010001,[.raw 2 0x357ddfd 32 0x4b366435192e642d072b022a052619250a20501d0a0e02931701340132012e06]⟩,⟨2,0x10c9447e58b26d270,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x129f53b4dbeef4e96,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x19c7fbaa9a48ab09e,0x110100101120,[.raw 2 0x35df75f 6 0x13402013202]⟩,⟨2,0x5f7c84284a72803a,0x110100201110,[.raw 2 0x35dff57 21 0x134021935192e192d012b01280a201e190a0e4b11]⟩,⟨2,0x64006f11ae1a8248,0x1001010110102,[.raw 2 0x1f775df 11 0x1933012b012a1907013602]⟩,⟨2,0x2dc92d3155a2a795c,0x1001010112100,[.raw 2 0x1f775df 6 0x13302013602]⟩,⟨2,0x9e0f4e7eeb346faa,0x1001011020011,[.raw 2 0x1f75ff5 11 0x132021934012b01261907]⟩,⟨2,0x10e41519a488829ba,0x1001011210001,[.raw 2 0x1f75dfd 21 0x1935192e192d012b01280a201e190a0e4b11013402]⟩,⟨2,0x2f22496e26ca4fb6,0x1001010211100,[.raw 2 0x1f77d5f 17 0x1330205360f2e0a241e23081d020e0a0d]⟩,⟨2,0x1768d806bdf839372,0x100101210001,[.raw 2 0x37dddfd 14 0x12d022402230601350134013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5874.length) := [(0x4ac5df81adc30b72,13,43),(0x28d627036f9cafe1c,13,48),(0x45cc92dd28674461c,14,14),(0x1f1753ad092c4fad0,14,32),(0x66ad4726b6ab9766,14,43),(0x16d5120e0084e7aaa,14,46),(0x9a3f340dbc3b10352,14,47),(0x9eb87b82d3f355d08,14,54),(0x1078718177386b8ac,15,46),(0x876d7663fe723008,16,48),(0x521cc66f62ccaeaa0,17,35),(0x9855d809ff822a1a,17,45),(0x37799248e438c2b3e,17,50),(0x3fa06e56cbf625fbe,17,53),(0x6906d5acfc7718ae,19,50),(0x158d6b625ecb61a72,21,45),(0xb6fb9df2aae2e1b24,23,35),(0x49eb585dadf27a126,23,45),(0x1cebb4555e6435bcc,24,45),(0x485be3cb95a45ac84,24,53),(0x14d7c24f5387d34f4,25,33),(0x58e740a3d23c2610,25,43),(0x3f8ff8a6e1096ab40,25,44),(0x6e680c209b2a442,25,47),(0x9e2676edc1f40f7be,25,51),(0x56866b3d86caa11e,25,52),(0x3663d0b3a431f807c,26,35),(0x980f7f45a16c04ae0,26,45),(0x46b77eee50db78f2c,26,53),(0xa2ea83dbc3913fb5a,26,54),(0x123c55ffc9bdd16c78,27,45),(0xc2b938afeddc40c2a,27,46),(0x683a8a7131018b9b8,27,48),(0x28f22fa6a81bdd694,29,29),(0x5412143a97bb4c768,29,32),(0xbb0e406c45730932e,29,39),(0x19134fa494b60f4c,29,43),(0x92b86152b51f2fcd2,29,44),(0x98f82ebfcb10a53ec,30,46),(0x55283ef3907aee272,30,48),(0x51295ae25e300afdc,30,52),(0x5961743cb3dc2df04,31,46),(0x25ea108130830ef60,31,52),(0xbf53ed7dc467553c0,32,45),(0x16da32a653a2e918f2,32,46),(0x303cc1e0b2259b6c2,32,49),(0x5dc75e2a4ddf7448e,32,53),(0x4215fc2ae62bb8296,32,54),(0x2cc87fcd5601831ca8,33,35),(0x4183b8ee5d2ce3f26,33,45),(0x6ce52c552b8621086,33,49),(0x303d1e029777e14aa,33,53),(0x11bf5c7753c1a3a07a,33,54),(0x18674028094cfcda0,35,38),(0x3da026ad55a94e52,35,40),(0xa26b73ad98e92688,35,41),(0x2dc6ea52e3df57a0a,35,42),(0x8364eb4cf239731c,35,43),(0x1f2622d4aaa60aef,37,43),(0x58a30cb22217f345,38,45),(0x24b2290664156018d,38,54),(0x85173d45d9ee62b6e,39,39),(0xde6ddfb025f99be,40,51),(0xc32a408573262a1f,41,48),(0x56cde271402a24e9,42,51),(0x3b4f80bb2ec2f93f,42,52),(0x13ef7273a06a447,43,43),(0x130e95e8bfc603c70,43,45),(0xd100a136a4898575,43,46),(0xd181e62dc104b478,43,49),(0x112f4140a28bb4bf5,43,53),(0x238754f375fdea5b8,43,54),(0x2dd3c968ab5449380,44,50),(0x12b414fc19fe37df35,49,49),(0x1b886d2a36c7f4d9ac,49,51),(0x1f4dd607ea69ee56ee,51,53),(0x9bcfb4e748fc4c0f7,51,54),(0x316b35da27c4670a5,53,53)]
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
theorem conclusion : AffineWireTree.Solves t5874 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5874

namespace W113Vega13.C08.N5875
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5875
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5875.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x194db89cbefffbe080,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x39f28619f86ee7cd80,0x1000200111100,[.raw 2 0x1fff55f 25 0x12f0219330f30052d052705250a22061b02190818040d2315]⟩,⟨2,0xb1560a2caa40fb80,0x1001200111100,[.raw 2 0x1f7f55f 10 0x12f0209040133020704]⟩,⟨2,0x61f907dfc8fb1c500,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x3617e0bf303aab3800,0x110201010001,[.raw 2 0x35fddfd 15 0x1933012b01261907012e0209020106]⟩,⟨2,0xe2dc4f36f58da780,0x1001010111102,[.raw 2 0x1f7755f 34 0x29330048d2e01fa2d2b2b062a202601fa2302c01a01d2166e11320e0aad17013302]⟩,⟨2,0x28f9038757cf356c80,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a02290128022614210a1f1e1a66180a140a11029815013302]⟩,⟨2,0x72f194dd481579dc2,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x12f020f3319300f2d0f270f255a231e220a1b0619040d4115]⟩,⟨2,0xef726a6a578ff3e80,0x111011002011,[.raw 2 0x3575ff5 6 0x13002012f02]⟩,⟨2,0x10db0252752319b080,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0xb94917eea0510a00,0x1000210101110,[.raw 2 0x1ff7757 10 0x12e020104012d020a04]⟩,⟨2,0x17604355b1b81c280,0x1001210101110,[.raw 2 0x1f77757 15 0x12e02090201061933012b01261907]⟩,⟨2,0x78829e7cf777cf500,0x111011200011,[.raw 2 0x3575ff5 25 0xf3319300f2d0f270f255a231e220a1b0619040d4115012f02]⟩,⟨2,0x232a7f59d2511af00,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x5842300b648c5193e,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩,⟨2,0x1386fb23a5e0338800,0x111011001012,[.raw 2 0x3575f77 11 0x13002192f012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5875.length) := [(0x13f24f5eedeab1d90ec,3,13),(0x174fefae8fdcf7a640,3,38),(0x31baa0f7b16004c400,3,43),(0x20174f902ee9d5500,6,14),(0x32c468a10ab8d34000,9,30),(0x198d96b02014ed9a00,11,25),(0x3231717f23846c600,13,22),(0x7a65fc87e280e8e00,13,46),(0x308c7421e83a64ee0a,13,47),(0x48894a96c8fc9fa100,13,49),(0x1f41fe3255817b5d00,14,14),(0x1767c4e0b437d60280,14,17),(0x1f555be5c5f21c0480,14,18),(0x1c6ea29bd7eeb55b00,14,21),(0xbe09504f55e71ed80,14,31),(0x4670b950bbca0400,14,32),(0x8853ea10288fa20100,14,35),(0x84f97fee7e51389c0,14,43),(0x4ed511e8dc0ffe9340,14,46),(0x4e9f2a191d4d58db80,14,47),(0xab742d6e774bd9a840,14,51),(0x48fd442b74ad2b3400,15,46),(0x45de71320e06e60600,17,32),(0x628adadb94c218ce00,17,50),(0xb813b93fb619393200,19,35),(0x4a028cdd0fbee00e00,22,32),(0x109652de740dbd7a00,22,48),(0x55c40f8384b7a20100,22,50),(0x3f52240a857b4d7400,24,25),(0x166960e4f81eccf700,24,44),(0x16e8245d2fcf7a4e80,24,45),(0x84959ff112758fc900,24,46),(0x99f5a891dcadc7c00,24,51),(0x3152487e62e3746900,25,29),(0xb19ebd22c8fde00,26,38),(0x26a4427f98c261dcb6,26,48),(0xc52d1c36459eb3a00,26,50),(0x38ccf798e98ce78e00,27,39),(0x8cde6c06a31901a00,29,30),(0x60d9f4d6628be26500,29,39),(0x1f27005ac26667d80,29,44),(0x15772eef0e270545800,29,45),(0x486c13bd2f39ebdc80,29,50),(0x15a3ad08e47ccf0880,30,44),(0x237f3b8b31f058f80,30,45),(0x6a6c56ccfeaabefe80,30,48),(0x821bd1045b4bfb800,31,35),(0x23231b0d8b5b928d80,32,45),(0xe925053449f8363c80,32,46),(0xc4c0ce19054c2080,32,49),(0x50c7396d54c08d80,32,50),(0x11948b3a8346c9a2680,32,51),(0x169f63f5506b7e24100,33,35),(0x293bf4db635b57dfb6,33,48),(0x6e69b30a4d6b787500,33,49),(0x9a61103c7400b4ed00,33,51),(0x4d2e2bfe35268e700,35,38),(0xfc0a87a68c8c56600,35,40),(0x1e1bbb85da84069300,35,41),(0x54a385cc99b048f00,35,42),(0x1e17493623f2247780,35,43),(0xdaa9404619d0ec00,38,43),(0x6886973497049f3c0,38,46),(0x15694aabbaef41e0,38,47),(0x477c8ddfbcacbf500,39,45),(0x11e437d10a8f2e073c0,39,51),(0x2cb025d1bc53f2c0,40,43),(0x427a9827900b80f3f,40,48),(0xd036b11519fb17c0,43,43),(0x800b430c3d985e780,43,45),(0x11031128b4a87b2b40,43,46),(0x48b6dee748a9a63c1,43,48),(0x20e9ccfc62a8094780,43,51),(0x1718a8d8fb819628f40,47,49),(0x1ff0fc5c281a290080,49,49)]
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
theorem conclusion : AffineWireTree.Solves t5875 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5875

namespace W113Vega13.C08.N5879
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5879
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5879.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xc64120c2cccbaead7a0,0x200100111000,[.raw 2 0x3fdf57f 27 0x13502012a0229012802261e210a1e1e1a0a140a12018e0e02ca15]⟩,⟨2,0x1d38d862ba48968cfd0,0x100100211000,[.raw 2 0x37dfd7f 29 0x13502012a0229012802261e210a1e1e1a0184150a140a120a0e02ca17]⟩,⟨2,0x8c4fadce73d6568e870,0x100101211000,[.raw 2 0x37ddd7f 29 0x1350206040b2b012a04a6220a1d0a1a0a1678156e140a0f6e0e04d815]⟩,⟨2,0x368872145cc89abcdb8,0x1000100211100,[.raw 2 0x1fdfd5f 15 0x12f020f320530021b0619020d0a0b]⟩,⟨2,0x453c8692af0fd1e3d20,0x100200111000,[.raw 2 0x37ff57f 29 0x135020a2f372e022b041f1a1d0218021704151614180e020d64064119]⟩,⟨2,0x2b8b1de0bf18287e324,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x997c697ce8cac0cdc88,0x1000120110100,[.raw 2 0x1fdf5df 17 0xa3405320a2e061d0219020e050d013002]⟩,⟨2,0x1e45751a4f2d6047d18,0x1200100110100,[.raw 2 0x1fdf5df 21 0x53505340532052f052e041d0219040e0511013002]⟩,⟨2,0x74fe37b62f80d7153e0,0x1000010121100,[.raw 2 0x1ff775f 26 0x13402012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x8c81d2db5de9a922a8,0x1000010121110,[.raw 2 0x1ff7757 10 0x134020104012d020a04]⟩,⟨2,0xa1267f0ff2ccc0b9948,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x1a3a9a83d033f5c8e08,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x166115ce497a7366bb0,0x1011211000111,[.raw 2 0x1d75fd5 29 0xa2f372e022b041f1a1d0218021704151614180e020d64064119013502]⟩,⟨2,0x25d52270d1b45b5cef8,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩,⟨2,0x420e8850c2f67c22d8,0x1011010200111,[.raw 2 0x1d77fd5 29 0xb2b012a04a6220a1d0a1a0a1678156e140a0f6e0e04d8150135020604]⟩,⟨2,0x1a8b8c5065860da2564,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x27ec3c707f86ebe7b00,0x1000211101100,[.raw 2 0x1ff575f 23 0x12e0206041935012b0e1d02180216081402100a0e1e11]⟩,⟨2,0x44ea16c252c33fef508,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x1caee9a771fd7c3e100,0x1011010020111,[.raw 2 0x1d77fd5 29 0x5f34042b0221281d021a021802152814020f280e020d69170135020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5879.length) := [(0x7aee3fe0387703b7c0,1,40),(0x88ff6a0862276a8c570,3,15),(0x19fafbabd39ca52eff0,3,38),(0x116ac718187dd659b10,6,32),(0x4a6c68cf9a2c9d84be0,6,38),(0x2d944a45e3ed24ee768,6,42),(0x12067704cbc1cec310,13,14),(0x30162a4997b3d170928,13,52),(0xbdc34511a0d7eee5e90,14,14),(0x6227dc449f1177a80c,14,43),(0x2e702776b33cd58f35c0,14,48),(0x36477612765ef96b38,15,43),(0x14e8912589dc7335a60,15,48),(0x7478f433edf1ce78f0,16,43),(0x23f832cdc1b23d278120,16,52),(0x2b4a264956ab2a1fdab8,17,47),(0x73e23841320f55931c8,17,48),(0xc15171db269b87718a,18,43),(0x1653421f5f233dc56400,18,48),(0xd0e969891baa83faa40,20,22),(0x6c8e7919ab90e24220,20,29),(0x12c8448c44fa4068b16,20,43),(0xadef9b843485f6d570,21,25),(0xbc0c3067d19fd511c54,21,29),(0x130ed4e4547ffbf495e8,21,39),(0xd48e9fba6a32d39b18,21,43),(0x133c10ea3cae53c6a10,22,24),(0x4af5f4e514b48afb298,22,29),(0x2f715c9bbf412d6a0380,23,35),(0x21e9c5718ec1f96fb8,23,43),(0x27e24ab6a95ecc58d60,23,53),(0x5fe16a6fc862c8c4590,24,25),(0x3f86d4efdb6eb9035f0,25,25),(0x4ae0c56c4fefccb5950,25,27),(0x30f484270dd1057350,25,38),(0x5f13cec5e86e2ef29a4,26,29),(0x1082966aa36853ca0948,26,46),(0x2a1cce8198233adc0528,26,47),(0x120cfd7293306d4992a0,26,48),(0xe0b7bf615b43fc6c20,27,29),(0x302026f1d9eec85fbc80,27,46),(0x144f3796ba223b9bb10,27,53),(0x3682b6b1d25a06bfe74,28,29),(0x88a50d4ba872d4b7e0,28,39),(0x8796fba33e21d3f4830,28,53),(0x10fc225ec32d80aeecb0,29,29),(0x73475b5aaf65577e9dc,29,32),(0x972af38385e5c35bd20,29,39),(0xcc1f90954a814eca86,29,42),(0x30af3ac5eed290ffb536,29,44),(0x10b7461c7b3a5157c642,29,50),(0x1c2e77317cbd8903dfc0,30,53),(0x200b21b77d8c42e5600,31,48),(0x11c8d6b4625b03af0480,32,46),(0x30fe1fbe573aaa7d0c0,33,33),(0x3a653660b1e049ab6,33,43),(0x7d0398258fbaf454e20,33,49),(0xd88c64180f28a66418,35,40),(0x5a41cec9d380fec4f68,38,46),(0xca24ecaf394e8aa454,38,47),(0x26d91ca7b72f96e89efa,39,39),(0xd3ff43b5c784f65888,39,42),(0xe0ca776cbd0106b10,40,43),(0x1ae316c70609edd0bb4,40,52),(0x8e1a23feedc0c11f78,40,53),(0x42e37d2ec313b2d5e48,41,47),(0x158040a770313a343,42,43),(0x622994d918b240dfcf0,42,47),(0x15d90e567e0403a2c0,43,43),(0x2c14208cb8f4e504675,43,47),(0x16fa872a7195f2b8fe4,44,45),(0x94904193d946e7ef4dc,45,45),(0x2dddeb43db8fa1a5b44,49,52)]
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
theorem conclusion : AffineWireTree.Solves t5879 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5879

namespace W113Vega13.C08.N5880
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5880.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x58ce7db320,0x100100111200,[.raw 2 0x37df57f 12 0x1340132012d020108013502]⟩,⟨2,0xc141872b2,0x1000200111100,[.raw 2 0x1fff55f 19 0x12f02053205300a2e041d021b0219020d0a0f]⟩,⟨2,0x22f60a3a90,0x1000100211100,[.raw 2 0x1fdfd5f 15 0x12f020f320530021b0619020d0a0b]⟩,⟨2,0x3b2f7a840,0x1000010121110,[.raw 2 0x1ff7757 10 0x134020104012d020a04]⟩,⟨2,0x6770dad40,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x101f8a8980,0x1010210101100,[.raw 2 0x1df775f 10 0x12e020a04012d020104]⟩,⟨2,0xb985393c0,0x1010210101110,[.raw 2 0x1df7757 10 0x1350131012706012d02]⟩,⟨2,0x691c9b840,0x111201010001,[.raw 2 0x357ddfd 10 0x12d020a04012e020104]⟩,⟨2,0x1bde6297de,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩,⟨2,0x691c9b840,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5880.length) := [(0x9b224c1b80,1,14),(0x41b1e13280,1,33),(0x14cbc17840,1,49),(0x1f9a2bb178,3,18),(0x7b3937dbec,3,26),(0x19e7e65b80,3,32),(0x1cac2bfc00,6,21),(0x104ad254d80,6,50),(0x691326d3b6,13,48),(0x46f4102ee0,14,46),(0x1286fb7dc0,14,48),(0x1a3a85166a,15,48),(0xb0825d696,16,48),(0x2edaa97be0,17,46),(0x50096964f6,17,48),(0x114be3fce,18,48),(0x75d8529128,19,47),(0x17fa3bb200,20,25),(0x9f8087580,21,25),(0x926f37e7c0,21,45),(0x1df3f4d380,21,46),(0x345fc19ec0,21,47),(0x1326c864e4,22,47),(0xe5615fe00,22,53),(0x7e9846c00,23,25),(0x13fd729af0,24,29),(0x61a8ce1da0,24,50),(0x1a4e12d3c0,25,25),(0xab5e21d40,25,32),(0x7e96d644c0,25,39),(0x2f740d7c0,25,43),(0x2fc8c86840,25,44),(0x2d21cbdab0,26,29),(0xad7e9a7d20,26,46),(0xcf2c223de,26,47),(0x9191e8b160,27,46),(0x54ef3c81ee,28,47),(0x4e06a416f0,29,29),(0x51728161e0,29,30),(0x2bf6bab180,29,34),(0x5a74a5a90,29,43),(0xca496a8cb8,29,44),(0x7bd42c7220,29,45),(0xfa3faa41e8,29,49),(0xc0429aba98,29,50),(0xa04be4ea80,29,52),(0x3f078b83aa,30,47),(0x25a993ebc0,32,35),(0xc6b97c0300,32,46),(0x11baa7c54e,32,47),(0xc5b4d1a40,32,50),(0x30a8a8c036,33,48),(0x3bc6ee079e0,35,53),(0x5b197b830,38,46),(0xd8bca313e0,39,39),(0x6d18005c0,39,40),(0x498b2e660,39,43),(0x5c63084e80,39,50),(0xe1b6e766a0,39,52),(0x3d6e1800,40,43),(0x1416f0c60,40,44),(0x84d8be12e,40,48),(0x241d2e0,41,43),(0xe448d27b,41,47),(0xd81712811,42,47),(0xf1d4e40,43,43),(0x604308cc0,43,44),(0x633bdbb20,43,45),(0x1756c6f80,43,49),(0x80915d180,43,50),(0xcb7c9bd00,43,52),(0x718231b480,44,44),(0x4d294a7fb0,44,50),(0x16440864a20,44,52),(0xfff3ae800,46,51),(0x4c00c05f930,49,52),(0x638bf101f0,50,53),(0x4fe9504bd0,52,52)]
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
theorem conclusion : AffineWireTree.Solves t5880 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5880

namespace W113Vega13.C08.N5881
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5881
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5881.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xf6e382d3d93597a,0x1000200111100,[.raw 2 0x1fff55f 8 0x12f020134020704]⟩,⟨2,0xfbc1c7d673bea530,0x1000100211100,[.raw 2 0x1fdfd5f 15 0x12f020f320530021b0619020d0a0b]⟩,⟨2,0x501ecd33dc614972,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x2f252c6ed7ff1c5e,0x1002010111100,[.raw 2 0x1ff755f 6 0x13302013402]⟩,⟨2,0x9917b64c1080f5c,0x111201010001,[.raw 2 0x357ddfd 13 0x1934012b01261907012e020104]⟩,⟨2,0x205e109e86e37b60,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0xbe8d6ad63197e0,0x110100201100,[.raw 2 0x35dff5f 26 0x13202012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x246321a92e27c858,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013202]⟩,⟨2,0x21f5c839e50b1fae,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5881.length) := [(0x10135e13e08103c40,1,14),(0x8b66958c3844b528,1,25),(0x177ccb82f90caa284,1,52),(0xc256ac138124bf13e,2,52),(0x7729f5740662cecc,3,17),(0x19d36377d7aa5448,6,22),(0x4201f4c8a990bcd0,6,26),(0x2fd97584a08a9960,6,33),(0x8c238b26fe58e2,10,44),(0x25c19836db69ab72,13,47),(0x1d6145f1ce238b810,13,48),(0x19b3c00946ee9e04,14,14),(0x205980d715877d000,14,35),(0x162d154fa370742,14,43),(0x1086aac9d9c175b6,14,45),(0x124b8cc579d80fbca,14,47),(0x1599f71a075df936,14,48),(0xcd7db7e7c2c701f2,16,35),(0x3e168a37a686b0c,16,43),(0x2b7efbaa2a328a32,17,48),(0x3a660adae22428,18,43),(0x6b967864783a4b0,20,43),(0x17eaae3574e3001c,20,44),(0x4659214c62da0178,21,35),(0x772c27f6a650b17c,21,45),(0x1540ff2b3f42ba93a,23,35),(0x4757467bd4a9738,23,43),(0x121630b7553c9cedb,24,48),(0x1ce7e3c3dd07dbe8,25,25),(0x8ae2f228d137528,25,26),(0x3c5c8610ffc233f8,25,29),(0x151cae27ad2c1938,25,33),(0x2925153d36bb1904,25,39),(0x3c397450ef3b59dc,25,44),(0x14d0bda2f94d1fe00,25,47),(0xa68fefa3eb1b1ccc,25,48),(0x102ff8308cf7cac,25,52),(0x3377701d03f761624,26,35),(0xccdb68f06ed24d83,26,48),(0x169bc9301294d3a20,27,46),(0x7e423fc5a4e94f84,27,52),(0x2501ad490677088,29,32),(0x23d668a93393930d0,29,39),(0x1abf3f8e0bf14b60,29,43),(0x279d14fd8a7791478,29,44),(0x2ebb93bf4d5051966,30,46),(0x2ca6cdcbca8d36dc,30,48),(0xbdb17a806247684c,30,52),(0xaa8ab35f3b239bd6,31,35),(0x4cf820bba820804,31,43),(0x3d24b55b2a68c788,31,52),(0x8cbfa2593567e58,32,32),(0x660f409c880ec718,32,47),(0x7eb9974a3160da1,32,48),(0x6661a8f408bb18c8,32,49),(0x264c9e5642cb78b16,33,35),(0x115dfc69825cc4d34,33,46),(0xf099c54e627f4ee0,33,47),(0x1acc25b696923adbd,33,48),(0x18baaa8ec8a1df22,33,52),(0x505485899501e8aa,35,38),(0x29dd33091952a955,35,41),(0x70ed72d817c2ef6,35,42),(0x7d10c3e1a7dce8,38,44),(0x11661c7e81ce9409,38,48),(0x3ccc389a0f9e756,39,40),(0x10f3eec997820041b,39,44),(0x16a6875ad2e22ebf9,39,46),(0x5d7d8c10a01ce586,39,49),(0xa020d88f6245cea6,39,50),(0x18df89e3b1787ca6c,39,52),(0x27fbb6056a40ee,40,43),(0x160149dc9cefb53,40,44),(0x137f0d6c07e610,43,43),(0x2d23ed60d7bf7c20,43,46),(0x21b733664753318,43,47),(0xc6c5946d37d3944,43,49),(0x1b73fe4ebded13dbc,45,45),(0x9da1699d50ec0c1e7,46,51),(0x3d501bafc89c489e6,47,51),(0x11b7bbcf210ec1452,49,49),(0xa3e13686a4075454,49,51),(0x29f075b0f956063bb,51,52)]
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
theorem conclusion : AffineWireTree.Solves t5881 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5881

namespace W113Vega13.C08.N5882
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5882
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5882.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3dd5566f4e3d55676f6,0x1000200111100,[.raw 2 0x1fff55f 25 0x12f0219330f30052d052705250a22061b02190818040d2315]⟩,⟨2,0xb79c927f8a70ff9482,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x251f6a9a8a969aa98b2,0x110201010001,[.raw 2 0x35fddfd 15 0x1933012b01261907012e0209020106]⟩,⟨2,0x266a862d8cc2788d84,0x110201010011,[.raw 2 0x35fddf5 26 0x1963301962f062b01290a213c1e3c1d3c0d02c511012e020904]⟩,⟨2,0xa2ccdb008769d0d5e,0x1001200111100,[.raw 2 0x1f7f55f 10 0x12f0209040133020704]⟩,⟨2,0x6e043f2e67a674f4e4,0x111011002011,[.raw 2 0x3575ff5 6 0x13002012f02]⟩,⟨2,0x712f9df0330a625d88,0x1001010111102,[.raw 2 0x1f7755f 34 0x29330048d2e01fa2d2b2b062a202601fa2302c01a01d2166e11320e0aad17013302]⟩,⟨2,0x16220182cf73576d1e0,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a02290128022614210a1f1e1a66180a140a11029815013302]⟩,⟨2,0x10eae80eec988f326c,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013202]⟩,⟨2,0x4075eb9ea308c1a7e6,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xc7d3a1ecadc5741a2e,0x110100201100,[.raw 2 0x35dff5f 23 0x1320201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xbf005f68957d51968c,0x111011001012,[.raw 2 0x3575f77 11 0x13002192f012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5882.length) := [(0x203f99236a7ce9478f0,1,25),(0x19abb593d7715d383baa,1,44),(0x41146740353e23d01d6,1,49),(0x1a78370c9b5604ffd162,1,51),(0xac2d51227c9e7659004,2,25),(0x7c1d103ab64a8d6906,3,38),(0x15c5da1a1dc542707de,12,43),(0xa4f11489ef623d2c4c,13,26),(0x75744a0541b8ad0c388,13,35),(0x1603121cdf7304a9396,13,44),(0x147df29d17d1c90c4dfe,13,47),(0x4e4e2e854c5afe85390,13,48),(0x33207d19372c4974982,13,49),(0x1953c542f808884284e,13,50),(0x2e73bbd86e1d42743fc,14,14),(0x17a373c09d98ec11154,14,18),(0x83ca45b5f8045a1f4,14,21),(0x203085cee004c4390,14,31),(0x17ee45a880a72e36f70,14,32),(0x17ad1d6e71169fb230,14,43),(0xbd23af47d5ed277bee,14,46),(0x9d3d88d1cd9dd5e0486,14,47),(0x8ca48119a16dcefc716,14,51),(0x105e61d3b8ec423d0a0,15,35),(0x388e07062cbd32d82bc,15,48),(0x50505501ebbe51e1d0,17,32),(0x4ee97d9c14102f2e6bc,17,35),(0x1b478aa5baf27048052,17,48),(0xe594430fe472cc0780,18,32),(0x248e4a468c38daa5ba8,18,35),(0x452ad1a86fe5340eba0,19,35),(0x5aff3b7cc2a9596220,20,30),(0x1b9860784e771573e08,21,35),(0x1f3e6ca38c8fd3cacf8,22,32),(0x54fec5336b40aa89934,22,35),(0x15defe6de8046a5d36,23,48),(0x1eb656dd866a9f6de90,24,25),(0x39fd1aeca454c6783e,24,38),(0x67ab2c439ebf211f336,24,45),(0x780c577c600bbf4ce4,24,48),(0x456894886e9854a76e0,24,51),(0x1b17d13f734bc069934,25,25),(0x25320d6d8666acaa170,25,29),(0x6731ea0aee5c841830,25,32),(0x52e01b8e24c108c11ae,25,48),(0x72b7fa617c1d75a989a,26,46),(0x1e879d0d881fd30161e,27,39),(0x82bb8d0a19fecccbc4,29,29),(0xd6c29980700e1e85c0,29,30),(0x5dd4e1a2ee4d823c1d4,29,45),(0xdfb515f3d9cca27df4,30,49),(0x45e82e8c39a36d5d1c8,30,50),(0x1291ae7be174b9ba88c,30,51),(0x6fd5d01595177582846,32,45),(0xb6889172a2c6fd15298,32,46),(0x60c8269f4d17fbbb18a,32,47),(0xd0414a6710c6d9005e,32,49),(0x10102dec5fadb6895046,32,51),(0xa638dd89fc5e84dae3c,33,35),(0x2814d32e123be65be6,33,46),(0x88acae3b139c9421756,33,48),(0x8be2f49f048ceaab12,33,49),(0x17e2e62e224d2cc671e,35,38),(0x15ffcbd6e8de4594312,35,43),(0x59f588da8792c48255,38,46),(0x6b93e7655293470af4,38,48),(0x259d0efa28d2c9145,40,43),(0x2b61dd3d35676ec82a,41,48),(0x43225031bcffd3a5a,43,43),(0x8ecb770fde75cae53d,43,45),(0x4216f629036a2734b4,43,46),(0xb1409fc86454e316c0,43,48),(0x2951138223cbe6a920,43,49),(0x57ee92e4944acd3f3d,43,50),(0x1678664b02cef5e7c05,43,51),(0x2b1d51a19334f68ef464,47,47),(0x3a3b298da50f079753f,47,48),(0xe2740613d2d04ec6e14,47,49)]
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
theorem conclusion : AffineWireTree.Solves t5882 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5882

namespace W113Vega13.C08.N5888
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5888
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5888.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3d5f2707779d5e73512,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020131020b04]⟩,⟨2,0xb2ccb8c99349eed7bf4,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x682474f642f1e0b985e,0x1000100211100,[.raw 2 0x1fdfd5f 17 0x12f0205300f2e1e23061d021b020d0a0d]⟩,⟨2,0x59d44b62f4b2d428872,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0xe1d4ae95aa7f6cb61c,0x111001012011,[.raw 2 0x357ddf5 8 0x136020a04012e02]⟩,⟨2,0x741a095f4d844c1f314,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x4d32ff6975fd0c56f1e,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04013102]⟩,⟨2,0x3de8d4134f34d2d634e,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x31436bd240a1e853390,0x1001010120100,[.raw 2 0x1f777df 10 0x1340201360224020a06]⟩,⟨2,0xc125937a3e489a3ba4,0x101001011012,[.raw 2 0x377dd77 13 0x13602192e012b012a320a1909]⟩,⟨2,0x191eb05878d14e029a8,0x1011010120100,[.raw 2 0x1d777df 10 0x134020a040136022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5888.length) := [(0x2786804d9b209d79d720,6,22),(0xd3de0191cc3210a3bc,6,38),(0x50bd3c2a0b6ed90a592,10,40),(0x27c69421a600f09abb0,11,43),(0x2560756a5e1b2356c6b8,12,14),(0x265bdc76aa1eb272f74,13,13),(0xcecc7bf42b630977a8,13,14),(0x2b317f2f08a91b51180,14,14),(0x1cf2bc828e26049ced0,14,32),(0x132941050ce59d9c76a8,14,35),(0x1866dd0bc98d4f34bc,14,40),(0x888c5a4ae365db40ae,14,43),(0x166d13a655489b1abf0,16,30),(0x6b09cfb94337a16f1fc,16,31),(0x18ef1b735379dc24050,16,32),(0x4faf6681af84b2dfa,17,43),(0x3584667099af852867c,17,47),(0xfb500ceec6dda0b6490,17,54),(0xaf98a5f359f7bb72a4,18,43),(0x976ad9980de767de17c,18,47),(0xd57b73785b1ffd97e2c,19,35),(0xb64d0d77e42b09e190,20,25),(0x41d3a7f9ed5cbcb31c4,20,29),(0xa66fad44c57080d7762,20,49),(0x2eb4d5344a88dd019f8,21,22),(0x845bea784c87f6278e,21,47),(0x8b4504d5ddd81d891d8,21,54),(0xaf64ecc9571a6d8b6,22,43),(0xbc8eedb8b937952c8c6,23,54),(0x191d8e5d82760a738028,24,35),(0x361005f8cbe826f793a,25,47),(0x719bc03a5f8908e54e,25,52),(0x42dbadc1cd365b78176,26,46),(0xb8c809ff7bfba93c176,26,54),(0x161b396369cbce72124,27,29),(0x14ce8134b5b298fe4a4,28,29),(0xb886310325778edf3c4,28,45),(0x766675c025e62a1cea0,28,49),(0xc72fbd1eb9faef36534,29,29),(0xcb6fd360f93c3255384,29,32),(0x1cb3deb4ca105890420,29,34),(0x455a5fc99759e398d76,29,39),(0x3fed7ed27f513a09c2,29,42),(0xfca023114ba876fd246,29,44),(0x1d2fd748450f4f86bc2a,29,45),(0x23f570ccfb130b0c812,29,49),(0x1399d1112861d1eff552,30,46),(0x7b5e5a2a7926c8ef8dc,31,32),(0x689ce457e471312888e,31,48),(0x66594824d7554ea9f2,32,38),(0x41a240c5bc5807848c,32,40),(0x1144803ef9a5cc13c600,32,45),(0x48fef6312c07d4a57004,33,35),(0x94a36e2aee8608fa2,33,48),(0x1dc044b6e53daa58ec,33,54),(0x102547d1bead45b172e,34,43),(0x78e4eba6f704bf52ee4,35,38),(0xffcd9d8582c9deb9c,35,40),(0x8541a8cf43112c67ace,35,41),(0x3687eaaa4b7aef1d8e0,35,42),(0xbf5245c3c906fda6327,38,46),(0x32f67c4a3fcf8b94c7,38,47),(0x148e30181e9aa75ff69,38,51),(0x347236ebb43fb04a7d,38,54),(0xbceb4d46ee0f57c7f,40,43),(0x16025e6d133683ec8fa,40,52),(0x317addad33ecc8754fa,40,54),(0x465aac0ffc86ccc28bf,41,46),(0x29446346fec01d7e4a,41,54),(0xdeb1d6fddce1cb3b07,42,45),(0x424eda61d38309f792c,42,46),(0x31f2d770210b993f16a,42,49),(0x230b5e77edb8508bbb2,42,54),(0x21ac7612c7f6bacb87,43,45),(0x57d2a76a6f8bc3c553f,43,46),(0xb639f1d806758ce8f9,43,47),(0x1350da244df3a2d40,43,54),(0x4c0a490219b065ca609,45,45),(0x2ee27a6a1397685ff8e4,45,49),(0x13745286a959e5ab989,53,53)]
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
theorem conclusion : AffineWireTree.Solves t5888 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5888

namespace W113Vega13.C08.N5891
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5891
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5891.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1ca6e,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f0204f13404f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15]⟩,⟨2,17554,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1ddf4,0x1000100211100,[.raw 2 0x1fdfd5f 31 0x12f023238193719367d30322d022b062a0129192702ac231e1e1e1d01e119]⟩,⟨2,50267,0x1000120110100,[.raw 2 0x1fdf5df 8 0x134022404013002]⟩,⟨2,0x28936,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04013102]⟩,⟨2,74486,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1380219330c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,33826,0x1001010121000,[.raw 2 0x1f7777f 23 0x1380205360534142f012b06210a1e0a1d02130a0e2313]⟩,⟨2,0x23ef0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,7830,0x1000210101110,[.raw 2 0x1ff7757 10 0x12e020104012d020a04]⟩,⟨2,3594,0x11011000211,[.raw 2 0x3d75ff5 8 0x13102012f020b04]⟩,⟨2,0x1957e,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,6310,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,92341,0x1010210100110,[.raw 2 0x1df77d7 12 0x1360201040130012f012d06]⟩,⟨2,37415,0x1001010020011,[.raw 2 0x1f77ff5 24 0x13702012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,19477,0x1001010211000,[.raw 2 0x1f77d7f 17 0x13802052f0a2e1423021f061d020e050d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5891.length) := [(1708,0,0),(2921,0,1),(2902,0,2),(2491,0,3),(1879,0,4),(2638,0,5),(2798,0,6),(2091,0,7),(2633,0,8),(3643,0,9),(1479,0,10),(1450,0,11),(2427,0,12),(470,1,1),(1999,1,2),(2402,1,3),(2738,1,4),(1968,1,5),(2460,1,6),(2736,1,7),(1991,1,8),(1664,1,9),(2342,1,10),(4087,1,11),(3068,1,12),(1204,2,2),(2467,2,3),(2455,2,4),(2548,2,5),(2553,2,6),(2369,2,7),(2535,2,8),(2633,2,9),(2017,2,10),(2586,2,11),(2397,2,12),(1233,3,3),(2519,3,4),(2481,3,5),(2473,3,6),(2440,3,7),(2446,3,8),(2446,3,9),(2452,3,10),(2465,3,11),(2448,3,12),(0x1565e2,3,13),(0x6870b,3,14),(0x1a6dee,3,32),(88139,3,43),(0xe12de,3,45),(1271,4,4),(2455,4,5),(2222,4,6),(2654,4,7),(2446,4,8),(2092,4,9),(3018,4,10),(2605,4,11),(2590,4,12),(1219,5,5),(2680,5,6),(2406,5,7),(2468,5,8),(2464,5,9),(2240,5,10),(2690,5,11),(2463,5,12),(1302,6,6),(2272,6,7),(2671,6,8),(2915,6,9),(2112,6,10),(15249,6,11),(2118,6,12),(0x49fb1,6,14),(0xc6565,6,16),(43424,6,22),(0x34d65c,6,35),(1321,7,7),(2377,7,8),(2092,7,9),(2946,7,10),(2557,7,11),(2520,7,12),(1233,8,8),(2469,8,9),(2281,8,10),(2667,8,11),(2434,8,12),(1576,9,9),(1252,9,10),(2517,9,11),(2570,9,12),(1821,10,10),(3383,10,11),(2474,10,12),(0xfc4e2,10,45),(670,11,11),(2079,11,12),(41340,11,43),(1326,12,12),(50419,12,43),(0x189450,12,47),(0x48a274,12,49),(0x58c066,12,55),(0x3293d,13,47),(0x1e37e,15,47),(3765,16,43),(0xc3813,18,47),(0x25439,19,35),(0x55410,23,35),(0x35b12,23,48),(0x1b1e6,23,56),(0x2f138,25,56),(0x1467b6,27,35),(0x32312,27,46),(0x3c757,27,48),(9033,28,35),(0x23e85,28,45),(68771,28,56),(0x63b50,29,31),(0xfd448,29,32),(0xa0aa0,29,35),(0x23a9b1,29,45),(0x1841ab,29,49),(0x22eff,29,52),(0x1e8c88,29,55),(0x249d7,29,56),(0xc776f,30,46),(69684,30,48),(0x25e43,31,48),(80297,32,45),(0x1796b7,32,46),(0x370f1,32,47),(59869,32,56),(0xac80f,33,35),(0x8addc,33,46),(0x1d96f,35,38),(21095,35,41),(0x1d193,35,43),(0x106f1b,35,45),(0x282e29,35,51),(0x47b42,36,56),(594,38,47),(7242,38,48),(0x1a3a5f,39,46),(2236,40,45),(8464,40,56),(11738,43,44),(23477,43,46),(12255,43,56),(0x6d683,44,54),(0x38c13b,45,46),(0x54a5a,45,56),(0x2d0297,46,49),(0xd7d30,46,52),(0x393fb7,46,55),(42005,48,49),(0x2c133,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2054,![25,-40,19,0,-13,-4,29,-13,-4,22,-19,-4,2]),(23563,![4,-2,-2,0,1,-1,-2,1,-1,-3,-1,2,0]),(58,![18,33,4,0,-2,-13,-9,-2,-13,16,-23,-17,40]),(1312,![19,-40,-2,0,-1,-8,10,-1,-8,-8,-17,32,13]),(127,![7,-40,-17,0,4,6,-9,4,6,-15,2,29,-20]),(910,![39,-24,12,0,-15,3,20,-15,3,30,-40,-10,-2])]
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
theorem conclusion : AffineWireTree.Solves t5891 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5891

namespace W113Vega13.C08.N5892
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5892
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5892.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xc1ee5a6,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f0204f13404f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15]⟩,⟨2,0x6a03fc7,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x7fa9931,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04013102]⟩,⟨2,0x4d2c461,0x1000120110100,[.raw 2 0x1fdf5df 8 0x134022404013002]⟩,⟨2,0x43f1409,0x1010210100110,[.raw 2 0x1df77d7 14 0x13801360135060130012f012d06]⟩,⟨2,0xfe24d3,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x7a41ab7,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xb6a06d,0x1000010101112,[.raw 2 0x1ff7757 18 0x13801370130012f012e02230c012d020a04]⟩,⟨2,0x128ec6a,0x1000110201100,[.raw 2 0x1fd7f5f 27 0x12e02012a02b62314200a1e481d0a1c141a0a160a13140d01cd15]⟩,⟨2,0x5881e0a,0x1010010200111,[.raw 2 0x1df7fd5 16 0x138013701360130012f02230c012c02]⟩,⟨2,0x2a1b708,0x1001010110002,[.raw 2 0x1f775ff 25 0x32371936192e192d012b0128642332094b1101380130012f06]⟩,⟨2,0x26d7ba9,0x1001010111002,[.raw 2 0x1f7757f 21 0x19371930192f192e012b0128322332093211013802]⟩,⟨2,0x2a2b28f,0x1001010020011,[.raw 2 0x1f77ff5 24 0x13702012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0x13634d,0x1001010021011,[.raw 2 0x1f77f75 29 0x1370130012f060f380a360f340a2d0a231020041d04190410020d2815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5892.length) := [(0xbc5fd,0,0),(0x1790cb,0,1),(0x17854e,0,2),(0x178b5a,0,3),(0x179029,0,4),(0x17881d,0,5),(0x1782ba,0,6),(0x17912b,0,7),(0x1787af,0,8),(0x178886,0,9),(0x1787a6,0,10),(0x178920,0,11),(0x179016,0,12),(0xbc220,1,1),(0x1788ed,1,2),(0x178af5,1,3),(0x178adc,1,4),(0x1789f2,1,5),(0x178b61,1,6),(0x178a76,1,7),(0x1789cc,1,8),(0x178ca3,1,9),(0x1785a7,1,10),(0x178d27,1,11),(0x178cff,1,12),(0x73bc73a,1,49),(0xbc586,2,2),(0x178ab4,2,3),(0x178a5a,2,4),(0x178d7a,2,5),(0x178d89,2,6),(0x1789da,2,7),(0x178daf,2,8),(0x178650,2,9),(0x178f17,2,10),(0x17916b,2,11),(0x178677,2,12),(0xbc569,3,3),(0x178b3c,3,4),(0x178ac0,3,5),(0x178ad7,3,6),(0x178ac0,3,7),(0x178ac1,3,8),(0x178ae4,3,9),(0x178ab9,3,10),(0x178abd,3,11),(0x178ac5,3,12),(0xf78320,3,17),(0x6373e10,3,38),(0x6119fe7,3,43),(0xbc586,4,4),(0x178926,4,5),(0x178889,4,6),(0x178bcb,4,7),(0x1788f5,4,8),(0x178e61,4,9),(0x17865f,4,10),(0x1786e7,4,11),(0x178f08,4,12),(0x120f523f4,4,35),(0xbc644,5,5),(0x178e7c,5,6),(0x17887a,5,7),(0x178ca0,5,8),(0x178aa8,5,9),(0x178e18,5,10),(0x178c19,5,11),(0x1787cd,5,12),(0xbc76e,6,6),(0x1788e0,6,7),(0x178e97,6,8),(0x1786ca,6,9),(0x17927c,6,10),(0x2a6c4bb0,6,11),(0x1784e9,6,12),(0x2fddea2,6,16),(0x77e08572,6,34),(0x1b0030f7,6,48),(0xdbc1cb2,6,53),(0xbc5ae,7,7),(0x17888a,7,8),(0x178e9d,7,9),(0x1785fe,7,10),(0x1786c2,7,11),(0x178e69,7,12),(0xbc666,8,8),(0x178aaa,8,9),(0x178e23,8,10),(0x178c3e,8,11),(0x1787c1,8,12),(0xbc23d,9,9),(0x178d22,9,10),(0x178ed4,9,11),(0x178a90,9,12),(0xbc649,10,10),(0x178ea8,10,11),(0x1786cf,10,12),(0xbc2bd,11,11),(0x178857,11,12),(0x2a493c2e,11,47),(0xbc77b,12,12),(0xd0e6463e,12,35),(0x3915ae3,12,43),(0xa3330501,12,47),(0x105d937ca,12,49),(0x149c6b629,12,55),(0x1b4cc84e,13,47),(0xfb187f8,13,48),(0x14edbb01,14,35),(0x75e4be4,15,47),(0x3275e0,16,43),(0x29691800,17,47),(0x5930d69,18,47),(0x338c833,19,48),(0x9822d70,20,35),(0x5c7075,20,43),(0x1139578,20,49),(0xbd3f09b,21,35),(0x5b975b0,21,48),(0x2bba709,22,56),(0x21ec9f9,23,48),(0x12de80cd,24,35),(0xf9d3d8f,24,46),(0x3d821d09,29,32),(0x1b15984,29,43),(0x27c003fa,29,45),(0x21abcc75,29,46),(0x37e129ca,29,49),(0x1eaf0763,29,52),(0x74ec4881,29,55),(0x20c96c4f,30,46),(0x41f2f9a8,32,46),(0x8ab4b8a,32,47),(0xaae450,32,53),(0xf74c88f,33,46),(0xa9d0323,33,48),(0x76bf6f2,35,38),(0x11a9092,35,40),(0x9f0b88,35,41),(0x992e166,35,43),(0xa46136c2,35,51),(0x6bc0ce8,35,52),(0xd318670,37,48),(0x2ddc8ee6,39,46),(0x385e7a1,39,56),(0xf3ae56,40,45),(0x35d066,40,55),(0x4f1d448,43,46),(0x215a8eb,43,47),(0x5378122,44,45),(0x115d2c,44,55),(0x8dc1621,45,45),(0x4901362d,46,49),(0x4b010678,46,51),(0x9917f1d5,46,52),(0x3dbd74a0,46,55),(0x8a62360,49,53),(0xb297c85,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb88f1,![3,0,21,0,-18,4,22,-18,4,40,-15,-20,1]),(0x68afdc1,![1,-4,-1,0,1,-1,1,1,-1,0,-1,1,1]),(0x9aeff,![40,3,12,0,-4,-10,-16,-4,-10,-11,-1,-17,7]),(0x13773f,![6,-40,3,0,-6,-6,30,-6,-6,30,-25,8,17]),(0x40f9447,![0,1,4,0,0,-3,1,0,-3,-3,2,1,4]),(0x71e27,![37,8,-34,0,27,-22,-40,27,-22,2,-37,-13,34]),(0x6e3170,![0,2,3,0,-1,0,1,-1,0,1,2,-4,0]),(0x31fc3,![4,19,30,0,-13,-2,7,-13,-2,11,21,-40,-4]),(0xb6c7b,![40,-34,8,0,-14,-2,7,-14,-2,10,-15,-1,3])]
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
theorem conclusion : AffineWireTree.Solves t5892 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5892

namespace W113Vega13.C08.N5894
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5894
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5894.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1e7cb,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04013102]⟩,⟨2,0x5c292,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f0204f13404f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15]⟩,⟨2,0x1d2da,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,9190,0x1010210100100,[.raw 2 0x1df77df 12 0x136020130012f012d020108]⟩,⟨2,5317,0x1010210100110,[.raw 2 0x1df77d7 12 0x1360201040130012f012d06]⟩,⟨2,0x1d7b8,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,5317,0x101201011011,[.raw 2 0x377dd75 12 0x130012f012d020108013602]⟩,⟨2,83305,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,12577,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1380219330c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0x22957,0x1001010121000,[.raw 2 0x1f7777f 23 0x1380205360534142f012b06210a1e0a1d02130a0e2313]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5894.length) := [(6248,0,0),(11357,0,1),(13488,0,2),(12694,0,3),(10468,0,4),(12236,0,5),(13410,0,6),(12225,0,7),(12226,0,8),(13466,0,9),(11643,0,10),(12563,0,11),(13365,0,12),(6833,1,1),(11487,1,2),(12165,1,3),(13136,1,4),(12546,1,5),(11352,1,6),(12646,1,7),(12509,1,8),(11463,1,9),(13162,1,10),(12207,1,11),(11678,1,12),(0x26f37,1,22),(54799,1,49),(0x11ccf0,1,55),(6293,2,2),(12190,2,3),(12277,2,4),(12249,2,5),(12722,2,6),(11778,2,7),(12277,2,8),(12996,2,9),(11511,2,10),(11753,2,11),(12041,2,12),(0x254260,2,35),(0xa3997,2,48),(6088,3,3),(12693,3,4),(12182,3,5),(12182,3,6),(12208,3,7),(12192,3,8),(12174,3,9),(12181,3,10),(12179,3,11),(12209,3,12),(0x9d93c,3,33),(5541,4,4),(12926,4,5),(12274,4,6),(12866,4,7),(12933,4,8),(12386,4,9),(13049,4,10),(12787,4,11),(12338,4,12),(5933,5,5),(12077,5,6),(12417,5,7),(11858,5,8),(11690,5,9),(12564,5,10),(12431,5,11),(12663,5,12),(6465,6,6),(11841,6,7),(12069,6,8),(13010,6,9),(11523,6,10),(11863,6,11),(12349,6,12),(6157,7,7),(12450,7,8),(11877,7,9),(12522,7,10),(12300,7,11),(11791,7,12),(5925,8,8),(11686,8,9),(12566,8,10),(12403,8,11),(12699,8,12),(6443,9,9),(11575,9,10),(11895,9,11),(12929,9,12),(0x300dc,9,55),(6458,10,10),(12308,10,11),(11636,10,12),(6220,11,11),(11850,11,12),(0x1b3a67,11,47),(0x16cb7b,11,51),(5702,12,12),(63543,12,43),(0xadcde,12,47),(0x33b493,12,49),(0x86c16,13,47),(0x134f9d,13,48),(0x17461a,14,47),(0x5aece,14,48),(0x27d3a,15,47),(0x26c9d,15,48),(5680,16,43),(9162,16,56),(0x8a3a7,17,47),(3718,18,43),(0x4b4c3,18,56),(0x23a87,19,35),(28611,19,56),(0x19f3a,20,35),(41376,22,44),(0x6b54d,22,45),(0x345c8,22,53),(0xbc899,23,35),(0x64362,23,56),(17715,24,35),(46576,24,56),(72537,26,35),(0x117c70,27,35),(0x507cb,29,31),(0x117549,29,33),(0x19b5a,29,39),(3291,29,43),(0x29c73b,29,45),(0x181516,29,49),(0xa9959,29,52),(0x59bb8,29,53),(0x124bf7,29,56),(79287,30,48),(0xa8c24,31,46),(0xb71c9,31,47),(0xd63d7,31,48),(0x827e1,32,46),(0x156d13,32,47),(0x102a90,32,48),(0x211195,33,35),(0x1b7249,33,46),(0x29da6,34,51),(0x1a5d2c,34,55),(57007,35,38),(0xbb6b8,35,39),(0x1c7f0c,35,45),(0x25f2d8,35,51),(0x27ec47,39,46),(7446,41,56),(103,43,43),(0x19073,43,47),(32567,43,48),(29157,43,53),(14637,43,56),(0x518763,45,46),(0x1cc2e0,45,55),(0x38f58b,46,49),(0x217563,46,50),(0xa9cd2,46,53),(0x1aa20f,46,56),(0x7340c,47,47),(0x7df14,48,49),(0xa9d95,48,52),(0xe1213,49,55),(0x1f74a,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(468,![31,-37,30,0,-18,-8,40,-18,-8,40,-30,-19,10]),(233,![3,-5,-18,0,-7,26,-4,-7,26,15,-7,-8,-40]),(3079,![40,-31,12,0,-8,-10,7,-8,-10,9,-23,4,15]),(1737,![7,40,27,0,-2,-15,-4,-2,-15,15,3,-35,28])]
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
theorem conclusion : AffineWireTree.Solves t5894 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5894

namespace W113Vega13.C08.N5896
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5896.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x4f99b,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f020139020b04]⟩,⟨2,0x29d31,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12f0201380134013006]⟩,⟨2,0x1d442,0x2011011000011,[.raw 2 0x3d75ff5 8 0x13902012f020b04]⟩,⟨2,82356,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,3185,0x111211000011,[.raw 2 0x3575ff5 21 0x5360a30052e052d041d021b021902100f11012f02]⟩,⟨2,86676,0x1001001210001,[.raw 2 0x1f7ddfd 14 0x139012f012d0223080127020b04]⟩,⟨2,47101,0x101201011001,[.raw 2 0x377dd7d 12 0x130012f012d060136020104]⟩,⟨2,20159,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,12544,0x1010210101110,[.raw 2 0x1df7757 28 0x7d397d2f052b0421321e02190217021536143610020f028917012d02]⟩,⟨2,92898,0x1010010101112,[.raw 2 0x1df7757 34 0x3f439048d2e152b012807e82301dc210a20141901e61601dc100a0e08b317012d02]⟩,⟨2,29608,0x101101010002,[.raw 2 0x375ddff 34 0x12d0203f439048d2e152b012807e82301dc210a20141901e61601dc100a0e08b317]⟩,⟨2,8243,0x1001010111200,[.raw 2 0x1f7757f 10 0x1340130012f06013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5896.length) := [(11332,0,0),(22082,0,1),(22084,0,2),(22280,0,3),(22286,0,4),(22226,0,5),(22131,0,6),(22123,0,7),(22268,0,8),(22343,0,9),(22063,0,10),(22584,0,11),(22492,0,12),(11439,1,1),(22780,1,2),(22295,1,3),(21464,1,4),(22540,1,5),(21791,1,6),(22175,1,7),(22574,1,8),(22527,1,9),(21783,1,10),(22790,1,11),(22098,1,12),(11578,2,2),(22265,2,3),(21357,2,4),(22354,2,5),(22258,2,6),(21782,2,7),(22357,2,8),(23187,2,9),(21908,2,10),(22141,2,11),(22439,2,12),(11087,3,3),(22305,3,4),(22166,3,5),(22140,3,6),(22162,3,7),(22141,3,8),(22143,3,9),(22137,3,10),(22134,3,11),(22159,3,12),(0x54eb6,3,14),(0x8ce9b,3,23),(0x45bd85,3,35),(80994,3,38),(11423,4,4),(22025,4,5),(22478,4,6),(22484,4,7),(22019,4,8),(21627,4,9),(22633,4,10),(22312,4,11),(22505,4,12),(11271,5,5),(21740,5,6),(22278,5,7),(22534,5,8),(22216,5,9),(21882,5,10),(22426,5,11),(21628,5,12),(11470,6,6),(21915,6,7),(21722,6,8),(22493,6,9),(22636,6,10),(21219,6,11),(22611,6,12),(0x4b6fbd,6,35),(11275,7,7),(22286,7,8),(21526,7,9),(22239,7,10),(22472,7,11),(21827,7,12),(11246,8,8),(22209,8,9),(21869,8,10),(22409,8,11),(21635,8,12),(11801,9,9),(21934,9,10),(21503,9,11),(22375,9,12),(0xff34f,9,56),(11318,10,10),(21609,10,11),(22320,10,12),(11642,11,11),(21913,11,12),(20222,11,43),(11550,12,12),(95032,12,43),(0x15119e,14,35),(0x30103,14,45),(0x54398,14,48),(0x37384,14,57),(64556,15,53),(17029,16,53),(0x693b8,17,35),(52973,17,48),(10572,18,49),(0x598b8,19,45),(0x66f61,21,35),(0x2e76c,22,45),(90728,22,53),(68733,23,47),(0x6c503,24,47),(0x987ff,25,47),(0x865cb,26,47),(0x5a2f8,26,48),(0xf5e15,29,32),(40267,29,43),(0xc8528,29,46),(0x1132d1,29,49),(0x84d1b,29,52),(0x1499a6,29,53),(2518,30,47),(0xd9b31,31,34),(0x6f09c,31,47),(77696,32,34),(0x167eb8,32,46),(0x9f678,32,48),(0x2bcaf,33,46),(0x44a08,33,57),(11061,34,43),(0x959c6,34,46),(0x9fab5,34,53),(0x16fac4,35,35),(65942,35,38),(0x1b1ea,35,43),(0x25d171,35,52),(0x13fabb,35,57),(0x1d93f,39,44),(0x8681f,39,46),(0x28f74,39,53),(35197,39,55),(2548,40,43),(32945,40,53),(22480,41,53),(12036,43,44),(6950,43,48),(348,43,53),(25517,43,55),(0x185ccf,45,45),(0x9a5d6,45,46),(0x1faed,45,51),(0x33860,45,56),(0x1afde9,45,57),(0x15236b,46,47),(0x1df14a,46,48),(0x1e008b,46,49),(0x361d86,46,52),(0x660dd,48,48),(0x62a7a,48,49),(0xec5e4,48,51),(0x695bc,48,52),(0x18e788,49,57),(0x6f7fa,53,53),(0x6e735,53,54),(0x713ee,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(665,![8,19,32,0,-25,9,-5,-18,9,40,-18,-3,-2]),(518,![5,19,-6,0,-5,19,-36,15,19,-22,-20,40,-25]),(835,![24,10,9,0,10,-18,-6,-10,-18,-8,-11,25,40])]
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
theorem conclusion : AffineWireTree.Solves t5896 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5896

namespace W113Vega13.C08.N5897
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5897
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5897.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x5040a554e3b555b7210,0x100100121100,[.raw 2 0x37df75f 8 0x139020133020a04]⟩,⟨2,0x4b4a45935e551f70160,0x100100111200,[.raw 2 0x37df57f 8 0x139020131020c04]⟩,⟨2,0x2db79f8fd95edbc4628,0x1000200111100,[.raw 2 0x1fff55f 21 0x12f0205360a30052e052d041d021b021902100f11]⟩,⟨2,0x5f9eb013dcea7a88aa2,0x1000100111200,[.raw 2 0x1fdf57f 30 0x12f025f3932345f316430022b64230220141e141d2a1b021a500e02de19]⟩,⟨2,0x5a02be2caa4064bbcba,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x447bb359f9d0f5172f4,0x1000120101100,[.raw 2 0x1fdf75f 31 0x12e0204f13404f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15]⟩,⟨2,0x202f3faf49a58ea126a,0x1010210100100,[.raw 2 0x1df77df 12 0x136020130012f012d020108]⟩,⟨2,0x6a8f9977580006d94ba,0x1010210100110,[.raw 2 0x1df77d7 12 0x1360201040130012f012d06]⟩,⟨2,0xf7d411f2c0aaffbff4,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x4e492955b0ad82c184,0x111021010011,[.raw 2 0x357ddf5 31 0x4f13404f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15012e02]⟩,⟨2,0x30f4817d493713ba04,0x1011011020011,[.raw 2 0x1d75ff5 8 0x133020a04013902]⟩,⟨2,0x142e51db49b314c4f6a,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x1c0efff2f4679cb3572,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x18baea229d371ba2d12,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x1330201390136013006]⟩,⟨2,0x2139126ba80523d118a,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩,⟨2,0x2b9537f4448d2b47cf4,0x1001010111200,[.raw 2 0x1f7757f 10 0x1340130012f06013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5897.length) := [(0x141149c24685e68326b8,3,17),(0x708e83b62d481253580,14,14),(0x4037035694ff625ab1b8,14,35),(0xb718cc5db4a44c8f2d8,14,48),(0x7371f215a6a0f1e2948,14,56),(0xa5801165edf18eec2ec,15,47),(0x43422498aa87a2696,16,43),(0x7ba692ad12138a2e15a,16,57),(0xa2f0e1b73d81c5f8820,17,35),(0x37fa1abef3ce0eef7f0,17,47),(0x10ad2ef36cbfa781fa,18,43),(0x1ac42ce5a84288d50340,18,47),(0xf5905e2b497d8993110,18,49),(0x561715958bfd2673fec,19,47),(0x57f5a0d49e9a6350f00,20,49),(0xf718ba6552ab29399c,20,53),(0x10235702550143a2c58,20,57),(0xe54cef3b93bb1889afc,21,35),(0x20da7127a46da650103a,21,46),(0xc3405238a29a4e7f49e,21,53),(0x1e90472c7dc40845671e,22,45),(0xb328183e2dce0ab6bd8,22,48),(0xecf45cb90fa39df7c4a,22,49),(0x810679d00ca9b1054c2,22,57),(0x35da5d659824ea2ead90,23,35),(0x295b579c03a4672cc68,24,35),(0x279ee8f97755fbf2960,24,47),(0x1da28062ef3fe4a97c,25,53),(0x2f7b45c814501bfbd0,26,35),(0x4af5b1271b64e2a526e,26,46),(0x131647d2d05add1eff36,26,47),(0x1e713d81dc5401b5d9a4,27,35),(0x202d0f3eae03ae21b51a,27,46),(0x3cfc7bbb0b96da2fef8,28,57),(0x77df3e1cd40d08036dc,29,32),(0x8766a9c294a60b3e81e,29,39),(0x4ef88b6e4c7456d9e2,29,43),(0x1cbbcc03e050ccd98f32,29,44),(0x45b6a0811d3cc6bda2f2,29,49),(0x20ab1460b50fe859c20,29,57),(0x172872c1b7713199dc52,30,46),(0xac73db96829a211525e,32,53),(0xb08d21eb79762f91fb8,32,55),(0x129a5e6c1cfe83bf0638,33,35),(0x80e8c9b50acea320c96,33,46),(0xc849d7dd663044c8d50,33,48),(0x676e1f467002dc37ea8,33,53),(0x78a8e38904b9f7b55a,35,38),(0x41e85d7d37d41069f6,35,43),(0x15b1c8cf9b264ba87eb2,35,49),(0x32e1575c0098861a91e0,35,51),(0x18297a3c626c20370d2,36,43),(0x2bceef64d527d809e62,38,46),(0xb924112e72d4e8025c,38,48),(0x6e49b899ba095306fe7,39,39),(0xb822e08d897b659f0c,39,53),(0xfa53ed6b8343c1cc2,40,43),(0xccc2d15b645db132a1,40,48),(0x9857d5ea2e67ad8af,40,53),(0x24bb5e1411e9d777d4,40,57),(0x16fa2441d6a1f586e49,41,53),(0x1b2d3b9caca551d5b83,42,47),(0x1a86bbe4b5995f0300,43,46),(0x9a564448a6eca7907a,43,47),(0xbabcfaf4bb9a8423e0,43,53),(0x22609c98b19fbe48db0,43,55),(0x281f41d30c90fc602f,43,57),(0x6a58edeed3b399abcff,44,49),(0x1a20e761ca8f21e306e4,44,55),(0x64eff8310404e69124af,45,45),(0x22f57726d3dbce4e8174,45,55),(0x44ec1022de94ecc0d39d,46,49),(0xee67c5174610fa0a88c,47,57),(0x261e54836a4d1f32fa44,49,55),(0xd8678cf74d288a87144,55,57),(0x2f2817ca932dae0e4527,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5897 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5897

namespace W113Vega13.C08.N5900
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5900
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5900.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1103f6e207a5cd70e,0x2101001010011,[.raw 2 0x377ddf5 8 0x13702012e020a04]⟩,⟨2,0x191950817847b5806,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x1a8c5d753884ca0e0,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12f0201360135013106]⟩,⟨2,0x8c5218c77a75f574,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x7afacb58b32741f4,0x1000120110100,[.raw 2 0x1fdf5df 8 0x134022404013002]⟩,⟨2,0xb7f93c854a4ef83c,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x8496dec77421e8e2,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x2adbce92bfaa8d1e,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩,⟨2,0x414edbfd052a3230,0x1001010110210,[.raw 2 0x1f775f7 12 0x13402010401350130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5900.length) := [(0x1bf8ff3c47b22408c,1,29),(0xa3752438f8c61a24,3,38),(0x44d6d3101778ee3c,3,41),(0xca0ab577cc9dd270,3,43),(0xc72690db6c02e8396,6,45),(0x1835c15f13ac3fdda,6,50),(0xa3a287232424ea4,6,52),(0x80eb678955019ab60,9,25),(0x3431b469b220cb7cc,13,35),(0x2e4b1c0df45049b14,16,35),(0x1d8851a6b55be78c,16,46),(0x24399bd5cefe9adc0,17,35),(0xe4453f3d5a0d039e,18,49),(0x4abd20d94eef2ee4c,19,35),(0x485732cf9b445a150,20,47),(0x429d56556ed7ee882,20,48),(0x23adc8d6c244ce078,20,49),(0x11dff5fa81ac12d1c,21,47),(0x10fc302c930e91176,21,48),(0x82c6a79b6b410a1c,22,29),(0x35e84aa3519cf79be,22,47),(0x3fe1fab151ce3f96,22,48),(0x3e2454ded4c562d74,22,49),(0x1112c8748fe9d48ee,23,48),(0x5fbed80733f4c8502,24,47),(0x206bd29a136f9abc,25,34),(0xfbafc6149b48b4f4,25,45),(0x76609b7307a96950,25,50),(0x3913cc8d16194fe9a,25,52),(0x1c2ce61b49f8b3b50,26,29),(0x5b31182cc7676b5bc,26,35),(0x209e9bf49abf02f72,26,46),(0x2f5e8d2369b769d2a,26,48),(0xa857b4f4f2df1758,27,35),(0x4205826a6839db2d8,27,46),(0x9623a2cf5a64dd8c,27,48),(0x1e169133b039bc93e,27,53),(0xa452d7aa05304ea8,28,47),(0x6d165760bae509b9c,29,39),(0x7693c651a71904bea,29,45),(0x13c66640f13cc5126,29,47),(0x336a95b144e84fbfc,29,49),(0x56792dc786a4b9632,30,46),(0x230d078cdb3f0ce34,30,48),(0x41f7296499264e63e,30,53),(0x30d2a24d776f4a464,30,55),(0xb672b5711961b8b08,31,35),(0x1595c1cf1871bf34a,31,48),(0x4c929cde0c1c7ee0,32,32),(0x2340841ebb59b0de,32,43),(0x24171240fde1cda38,32,44),(0x3aa2f7ff6d057bb0,32,55),(0x4e302b30c265f094,33,35),(0x2bc8d3a16a0f4d732,33,46),(0x65501dfc48762635c,33,55),(0x4d1442d2774cfd36,35,41),(0xe29c1a05d4b3650,35,42),(0xb08e393f9a5d3061a,36,39),(0xb843f0414e89fa7e8,36,54),(0x213305209ccfd84,38,43),(0x2afb5e031ad3db9f,38,47),(0x2363f13bb4f5e1bf,39,40),(0x45df2226038f6a383,39,46),(0xaed1c18a3264d8767,39,53),(0x6b3311a0319d7af,40,43),(0x7c099c292d15d6a,40,47),(0x1608056c407f4453,40,52),(0x114766e6103d030a,41,47),(0x5a43c82e7e996f93,42,47),(0x921bfef31b96e6,43,43),(0x9fc7bb2071220c5e,43,46),(0x9fe65d5c179d866b,43,47),(0xa4d1b1e99019cd0d,43,53),(0x3b5359d4e4b5f8a0,43,54),(0xa5675b12c3244431,43,55),(0x4c533b1c7ad86fb6d,44,44),(0x413104447815dab6d,44,49),(0x8128f2cc8da412435,45,53),(0x9bbd1145c70d78364,46,50),(0x2886c740984b816b,49,49),(0x25ed1a2c89ba16fc9,49,53),(0x9db8da7103636aff,49,55),(0x273ee6d0cce4beb08,50,53)]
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
theorem conclusion : AffineWireTree.Solves t5900 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5900

namespace W113Vega13.C08.N5905
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5905
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5905.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x15776390ef8cab6455fac,0x1101201010011,[.raw 2 0x177ddf5 25 0x193b0a3a282e0a2d0221101d02180813060e060d3715013702]⟩,⟨2,0x2763096d56858303e5e30,0x1101021010011,[.raw 2 0x177ddf5 8 0x133020b04013702]⟩,⟨2,0x34324042f63b9cc6a6788,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x81006acb5749f026ff54,0x1000100121100,[.raw 2 0x1fdf75f 33 0x12f02323602c534323102c530102b012601961e018c1d0a1c0a1b01a00d068717]⟩,⟨2,0x6b0a22f422082bf3c4574,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020131020b04]⟩,⟨2,0x12d866c4a546518ec2c40,0x111201010001,[.raw 2 0x357ddfd 32 0x3239323819377d35192f322d022b02280526781d0a1c1e1602de19012e020104]⟩,⟨2,0x2e7bc15fd2585db7d26f8,0x111021010011,[.raw 2 0x357ddf5 33 0x323602c534323102c530102b012601961e018c1d0a1c0a1b01a00d068717012e02]⟩,⟨2,0x5cf520a0081527ada9740,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x28b550447118ee3778fc4,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04013102]⟩,⟨2,0x31a3a17ab321f08089eb8,0x1001010111002,[.raw 2 0x1f7757f 36 0x193b4b394b38193001962e192c062b0128019623281d1e161414320301c81b0135020104]⟩,⟨2,0x2742291007f8f39767f74,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x133020137020b04]⟩,⟨2,0x60250bdab8e78c1c519a0,0x1001010110002,[.raw 2 0x1f775ff 12 0x138022204013b0135012706]⟩,⟨2,0x5683c80cde93c2620a71c,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x445e58968e21ba8dee820,0x1000120101100,[.raw 2 0x1fdf75f 33 0x12e02323602c534323102c530102b012601961e018c1d0a1c0a1b01a00d068717]⟩,⟨2,0x1f1a0c5840e048cc5baf8,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x7337683396bd3a7f5dbc,0x110101001112,[.raw 2 0x35ddf57 12 0x13b01350127060138022204]⟩,⟨2,0x14b5f656ec2b13aabad28,0x110101000211,[.raw 2 0x35ddff5 10 0x1350201040134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5905.length) := [(0x7fd3d7615d27841196950,9,25),(0xf02722934680e9603fa0,13,35),(0x4b4a0ad956283d75f9bdc,13,48),(0xa3f4e13b16e9789ec66c,13,53),(0x19665eb7dd124d994cd47c,13,59),(0xe663325fecc3ca3e833c,14,53),(0xa910d2c0f1cbc11620584,14,59),(0x7e10e4dc20ce90d9f9fc,15,46),(0x2903dc26f46abf5f43b40,16,16),(0x918edb02c62078bdc10,16,30),(0x1811a2ffaef06372b5888,16,48),(0xa91bfc89a6ec7756c50d8,17,29),(0x12fcba3bcf1470e16dc898,17,59),(0x825c6a00097158771f28c,18,49),(0x6d12dac9fa806effb1d4,20,43),(0x200199764002892323f530,20,49),(0x58873a8d63a5a23cd7278,21,49),(0xc44acd5027dcc1f507d44,21,59),(0x2d2aabf8b1d525e21dd4,22,47),(0xf5696454447e7b27a2a30,22,56),(0x9f22bcb9ed66fb46bbe30,22,59),(0x59ce6d28d35e6dc3d2278,24,29),(0xe9651a1f9be2b468b4fb8,24,35),(0x5078962ae81992b6032f8,24,44),(0x231a19a9b72d1cddb00b10,24,47),(0x534f970a83f57b547bb8c,25,45),(0xb682d6409c1ad0eb80f5c,25,52),(0x33866e638415a6997070a0,26,35),(0xa21ed78f35bd9ab57c0b8,26,46),(0x11c95ba1de4640bb6b16bc,26,59),(0x53ca8fc21c597fc987008,27,35),(0x590d8b8d61d5c5ab90380,27,46),(0xf3bf3f118d333cbceae30,28,45),(0xa2d39362a99533283cbc,29,43),(0xefe51bb6da595f25f59c8,29,45),(0x39bcbabc50d09a34ab498,29,49),(0xc3d13d54b7555eaee2a2c,30,53),(0xac1baa75c2d59fa841a00,31,35),(0xc2e0f9669513b33730df8,31,48),(0xc8f7d7728bec0bfb29150,31,53),(0x12e7d8e26607f1d0c27b54,32,59),(0x3268e60ffee17130e5d68,33,35),(0xb1900fbeb43d2a1037d20,33,53),(0x677845bdba74089c04540,33,59),(0x6a4e825b0b5cd2c4306d4,35,38),(0x72ea1d0a68c4fa1992cdc,35,41),(0x1dfb7b3929eb571993c1c,35,43),(0xbd1cdad373d0035bce79,37,43),(0x44c3f09d9e427f514cafc,38,46),(0x2a4c453eec274290606e,38,48),(0x25b6aadbf8147a0f00b6,38,53),(0x7f1722d449445cdd0b4a,38,55),(0x1225173b56b36abb7f292,38,59),(0x8faeaa0e3407594c3e2,40,43),(0x105aa317b3d834eb63656,40,47),(0x145e4e29a39a1b210ed44,40,55),(0x535cdf3e07946b29bbaa,41,48),(0x11e7b290f1708d1af300c,41,59),(0x8ecf14f9945432e38992,42,49),(0x7843d5cd1711b2f22cd3,43,44),(0x2207b7714767780cfe4b3,43,47),(0x3b906eb33ec075f9211c2,43,53),(0x49c751fde401c6aca9ce,43,56),(0x1ca13451c1c855675a228,43,57),(0x33ec2a491c0af6f6a99a5,43,59),(0x1e36713fad900acd9d8a6c,44,44),(0x1190f0f69129a047e593b4,44,49),(0xe24a7dab9552ce91eed88,44,56),(0x2f49852d594d232ba6e300,45,49),(0x3ca185360ee4739dae2d4,45,56),(0x2b4dfdafa5cc80f7c8cfd8,46,54),(0x891e91f4102e2b1934854,47,57),(0xd10cef372eea339128ae,49,56),(0x498fc541062a1fdfb89912,52,53),(0x80afe3c00aa5b446540c2,52,56)]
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
theorem conclusion : AffineWireTree.Solves t5905 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5905

namespace W113Vega13.C08.N5909
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5909
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5909.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x17db85e11e257a5461320,0x111021010011,[.raw 2 0x357ddf5 31 0x2c539323602f731102b012601961e018c1d0a1c0a1b01a00d068715012e02]⟩,⟨2,0x2cd664561dc48475da40,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x5c81d0294fc8852b80b6,0x1101201010011,[.raw 2 0x177ddf5 12 0x13a0130012d020c08013702]⟩,⟨2,0x27e7f056720f666c7d50,0x1101001210011,[.raw 2 0x177ddf5 14 0x13a0130012d0223020c0a013702]⟩,⟨2,0x9b776387504094f9e9d0,0x111201010001,[.raw 2 0x357ddfd 34 0x3239323819377d35192f322d022b02280526781d0a1c1e1602de19013a0130012e06]⟩,⟨2,0x1ef4772dcd054ea907490,0x1000200111100,[.raw 2 0x1fff55f 29 0x12f02193d323b1936193302ac3002932e022a082901821d5a1b04a615]⟩,⟨2,0x15324496665cbcd2174fc,0x1000100211100,[.raw 2 0x1fdfd5f 35 0x12f0201fa3b19397d3604f130642c0a2b1a2a042907e8233c1e6e1d0a1c3c1908811b]⟩,⟨2,0x8ccfddf3dffa2119588c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12f0201360135013106]⟩,⟨2,0x1c60026e1eaaa974cb948,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f0202c539323602f731102b012601961e018c1d0a1c0a1b01a00d068715]⟩,⟨2,0x9cfc483d8de9faa544de,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xdd9d47f683c6f1d629a,0x101201010011,[.raw 2 0x377ddf5 12 0x13a0130012d060137020c04]⟩,⟨2,0x1fde853a001129bab5fc4,0x100102111000,[.raw 2 0x37df57f 8 0x13e020131020c04]⟩,⟨2,0x365377cdc0c256b26774,0x1000120110100,[.raw 2 0x1fdf5df 37 0x1e13d01e13b01af3a01fa34019633642e062b01290a1f3c1e3c181410280f058a1b013002]⟩,⟨2,0x1ac6f5c67ff06108c4654,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x8539b186b00d4886cd54,0x1000210101110,[.raw 2 0x1ff7757 34 0x13a0130012e063239323819377d35192f322d022b02280526781d0a1c1e1602de19]⟩,⟨2,0x1ac392a25e2b03536e242,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xa15f98babd5102894a8,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩,⟨2,0x64a2acd9467f23813ed8,0x20110100100,[.raw 2 0x3fd77df 8 0x13b02013c020304]⟩,⟨2,0xf617625eeb8cca63ed60,0x100101211000,[.raw 2 0x37ddd7f 19 0x13e021934012b012a0a1d14160a150a104b0f]⟩,⟨2,0x2752ffaf39ff0e911c50,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x190d2e31611edfe8083cc,0x1100201010001,[.raw 2 0x17fddfd 8 0x13d020127020904]⟩,⟨2,0x95e6dd4f3c1ca60da1a8,0x1100101011002,[.raw 2 0x17ddd7f 10 0x13d0203040131022204]⟩,⟨2,0x4a1a1c7988b912f0708c,0x110101000201,[.raw 2 0x35ddffd 6 0x13502013202]⟩,⟨2,0x2dfa912f9728e7b88a40,0x110101000211,[.raw 2 0x35ddff5 12 0x13a01350130060134020304]⟩,⟨2,0x1e1e6e3287a30a8317a94,0x1001010110002,[.raw 2 0x1f775ff 14 0x138022204013a01350130020308]⟩,⟨2,0x740b66201c6c89eaa624,0x1001010110200,[.raw 2 0x1f775ff 12 0x13402013a01350130020308]⟩,⟨2,0xc548ea99021936dd8054,0x1001010110210,[.raw 2 0x1f775f7 15 0x13a01360134013102090135020304]⟩,⟨2,0x1abb891eb0fe0c357b610,0x100201111000,[.raw 2 0x37fd57f 19 0x13e02053d0f2e012b061d021b0c14080e190f]⟩,⟨2,0x104a1ae1efaf3460f4a1c,0x1011210000111,[.raw 2 0x1d77fd5 19 0x53d0f2e012b061d021b0c14080e190f013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5909.length) := [(0x1afca818dc78dd46860,1,38),(0xd3cf5ef3dfb30c48287c,3,38),(0x7b86846124dd4e4f0848,3,42),(0x20ecc0b35aa4d82b109a8,14,14),(0xad64b81f89ba6f9f07994,14,61),(0x284181b4da3247d2ac12c,15,48),(0x2e2f90e8f62640ea46a90,15,62),(0x1bae838109675933099b8,16,16),(0x101a33e1f0e0e98778078,16,33),(0x330429243086272a4c70,16,43),(0x25678f23726d903e00ddc,16,60),(0x4bd2a15fa785855510564,17,47),(0x7252dba85b7d5ce2389c,18,43),(0xd04393db1f28d98f4040,20,25),(0x1585cea775bb74f4bb70,20,29),(0xa9c326304880b680822,20,43),(0xafad7e0c6c0a71c98798,20,49),(0x1bd9f237a1adf0f0d9c10,20,52),(0x161f8edd05a4203c05990,22,24),(0x4c75f01574a8ca9f8d28,22,43),(0x3bf10fecd5e07ca9a7ae8,22,51),(0x4206b86e86dad30ef9fe4,22,52),(0x3666a55ee3e3a56ea2bd0,22,54),(0x1bfc84d1a3ae850ccbd48,22,56),(0xbdc1e6837e7f22f352c8,23,35),(0x30e6126e048d40a9200e0,23,57),(0x40db7c01d27d631f38240,24,45),(0x2941548822a8ebd7c1428,25,29),(0x8c3f9629be579b7229414,25,52),(0x144e365492f51e5677f6c,25,57),(0x847a73433acc23b61ae0,27,46),(0x706564b57116ac715d7c4,27,48),(0x5106feca21b04ee659f38,27,62),(0x9da18326be617a4e45c0,28,29),(0x3372250399c8da2e6048,29,29),(0x2e36b0821b848c3facee,29,43),(0xc2b72ac621019d45a0968,29,44),(0x984bc9f28e47c43c416b4,29,49),(0x1006f9154801cc45a5c50,29,59),(0x5370a803af9b45ef009ac,30,62),(0x2a865e074167264a2545c,31,48),(0x6c3c774c1666fc3d6a68,31,53),(0x196adf2732afbdc28b960,35,40),(0x2e1c31d345e0e5cc50fa,38,46),(0x6288849096cee6a3ba0a,38,47),(0x42355e35643895e02774,38,62),(0x2fd6b56112e285096fa,40,43),(0x8c6778d38fa721a480f6,41,62),(0xb5a1efca7fd43de74926,42,47),(0x14c088a9596b538a506dc,42,49),(0x32baec7d881927bd799e,43,47),(0x472490f0d19082fdf012,43,48),(0x8db376410b21446c2e60,43,53),(0xd109807404d1ce4eb50f,43,60),(0xe37d103dadce43edd005,43,61),(0x9c91e086566c34e8d564,43,62),(0x1dcacaa3cfcd2f02d238c,44,44),(0xcd9eead00f743a0761584,44,45),(0xbfb1bd9bd5d9cd274d20,45,45),(0x8e33eaadef3f7d355cd6e,45,49),(0x720de6b836bcaf3ac048,49,59),(0xdbab354dc92e2e54f571a,59,59),(0x5b570835f055647e4b30c,60,60)]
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
theorem conclusion : AffineWireTree.Solves t5909 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5909

namespace W113Vega13.C08.N5910
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5910
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5910.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,61017,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f0202c539323602f731102b012601961e018c1d0a1c0a1b01a00d068715]⟩,⟨2,6295,0x1000100211100,[.raw 2 0x1fdfd5f 35 0x12f0201fa3b19397d3604f130642c0a2b1a2a042907e8233c1e6e1d0a1c3c1908811b]⟩,⟨2,0x27787,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12f0201360135013106]⟩,⟨2,0x18d77,0x1000100110120,[.raw 2 0x1fdf5df 6 0x13a02013002]⟩,⟨2,27407,0x1101201010011,[.raw 2 0x177ddf5 12 0x13a0130012d020c08013702]⟩,⟨2,13035,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,33078,0x1101001210011,[.raw 2 0x177ddf5 14 0x13a0130012d0223020c0a013702]⟩,⟨2,74733,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013e02]⟩,⟨2,27202,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,67257,0x1101021010011,[.raw 2 0x177ddf5 30 0x323d64365f332d2d022b021f121e021b02190211260e020d01c819013702]⟩,⟨2,64352,0x10210100110,[.raw 2 0x3df77d7 14 0x13b013a013006012d020c020306]⟩,⟨2,32401,0x10210101100,[.raw 2 0x3df775f 12 0x13702013a0130012d020c08]⟩,⟨2,98395,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,15704,0x101201010011,[.raw 2 0x377ddf5 12 0x13a0130012d060137020c04]⟩,⟨2,6517,0x1010210101100,[.raw 2 0x1df775f 12 0x137020c04013a0130012d06]⟩,⟨2,80523,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13e02012c02]⟩,⟨2,8204,0x1010010200111,[.raw 2 0x1df7fd5 10 0x13e0224022306012c02]⟩,⟨2,93742,0x1001010110002,[.raw 2 0x1f775ff 14 0x138022204013a01350130020308]⟩,⟨2,26715,0x1001010111002,[.raw 2 0x1f7757f 35 0x7d39643801c82e192c062b0128019623461d0a193c1601c803029317013a0135013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5910.length) := [(2769,0,0),(5829,0,1),(5890,0,2),(5983,0,3),(5437,0,4),(6327,0,5),(5549,0,6),(6202,0,7),(6391,0,8),(5167,0,9),(6219,0,10),(6195,0,11),(5481,0,12),(2889,1,1),(5963,1,2),(5946,1,3),(6020,1,4),(5970,1,5),(5868,1,6),(5925,1,7),(5944,1,8),(5838,1,9),(5886,1,10),(5852,1,11),(5906,1,12),(0x113044,1,44),(0xc9f6a,1,58),(2682,2,2),(5885,2,3),(6283,2,4),(5981,2,5),(5397,2,6),(6252,2,7),(5955,2,8),(5223,2,9),(6515,2,10),(5909,2,11),(5407,2,12),(2989,3,3),(5964,3,4),(5938,3,5),(5898,3,6),(5921,3,7),(5898,3,8),(5918,3,9),(5890,3,10),(5936,3,11),(5918,3,12),(24772,3,41),(29766,3,43),(0x19b80d,3,45),(0x26d3d0,3,57),(0x1e97d6,3,61),(2233,4,4),(6701,4,5),(5924,4,6),(6181,4,7),(6773,4,8),(5670,4,9),(5624,4,10),(6574,4,11),(5554,4,12),(0x177a65,4,35),(2690,5,5),(6216,5,6),(5555,5,7),(5352,5,8),(6622,5,9),(5732,5,10),(5448,5,11),(6486,5,12),(2671,6,6),(6369,6,7),(6246,6,8),(5238,6,9),(6466,6,10),(5982,6,11),(5280,6,12),(18634,6,43),(61177,6,44),(0x1d0cf1,6,45),(0x6ed8b,6,58),(2790,7,7),(5485,7,8),(6629,7,9),(5567,7,10),(5671,7,11),(6511,7,12),(2680,8,8),(6586,8,9),(5736,8,10),(5478,8,11),(6456,8,12),(2848,9,9),(6298,9,10),(5892,9,11),(4988,9,12),(0x186499,9,47),(2694,10,10),(6116,10,11),(6464,10,12),(2855,11,11),(6224,11,12),(2527,12,12),(0x1c805,15,47),(0x25652,18,35),(0x28226,18,47),(0x34b10,19,48),(24477,20,43),(0x66bcb,20,49),(0x1d06b,22,49),(40269,25,48),(0x83bce,26,35),(0x53dfa,28,47),(63988,29,43),(0xdf3da,29,44),(0xa0c4b,29,45),(9200,29,49),(0x17c1d9,29,52),(13372,31,48),(0x2dae9,32,46),(35053,35,40),(93461,35,43),(0x346bb8,35,45),(0xbc29b,35,51),(0x477a8e,35,52),(0x1a77d6,35,54),(0x13e631,35,56),(0x642b0,35,60),(0xe0a48,35,61),(0x2afa4,37,47),(20682,38,47),(0x23c34,43,46),(48854,43,47),(5511,43,53),(831,43,56),(36723,43,61),(0x2c1806,44,46),(95308,45,47),(6215,45,56),(0x1bb4f,45,60),(0x127f04,45,61),(0x7fdad,46,49),(0xcd0f3,46,50),(0x2eb3d3,46,52),(0x13fe6d,46,58),(0xee6b1,46,59),(0xd4acf,47,57),(0x24902,50,61),(0x4b0e8,51,53),(55634,52,56),(0xa13c1,52,61),(0x18b17,53,56),(0x2f5a0,55,56),(0x9acaa,56,57),(0x8a02a,56,62),(62617,57,61),(0x932da,58,58),(0xed688,58,60),(98710,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2159,![15,0,-3,0,40,-25,6,-14,-25,15,4,-20,18]),(565,![18,0,39,0,-16,-14,38,-26,-14,38,-37,4,40]),(1656,![18,0,14,0,-3,-11,2,-9,-11,-40,10,18,9])]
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
end W113Vega13.C08.N5910

namespace W113Vega13.C08.N5911
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5911
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5911.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x455e2,0x1000100211100,[.raw 2 0x1fdfd5f 36 0x12f02193d02933b19397d3605ee3001962c0d2b1f2a072909b023461e781d3c1909c91b]⟩,⟨2,0x3ab44,0x1000100111200,[.raw 2 0x1fdf57f 19 0x12f02143d0f2d052c012b081e021b120e2d0f]⟩,⟨2,14456,0x1020100110100,[.raw 2 0x1fdf5df 10 0x13c013b012f06013002]⟩,⟨2,0x18ccc,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,47391,0x1101001210011,[.raw 2 0x177ddf5 14 0x13c012e012d022302010a013702]⟩,⟨2,8913,0x10210100100,[.raw 2 0x3df77df 14 0x13b02013c012e012d020302010a]⟩,⟨2,74800,0x10210101100,[.raw 2 0x3df775f 12 0x13702013c012e012d020108]⟩,⟨2,0x23b41,0x10210101110,[.raw 2 0x3df7757 10 0x12702013c012e012d06]⟩,⟨2,9951,0x1101201010001,[.raw 2 0x177ddfd 10 0x13c012e012d06012702]⟩,⟨2,22270,0x1101021010011,[.raw 2 0x177ddf5 10 0x1360135013306013702]⟩,⟨2,9578,0x1012010101110,[.raw 2 0x1df7757 10 0x13d013c012e06012d02]⟩,⟨2,40239,0x1001010111002,[.raw 2 0x1f7757f 33 0x7d39643801c82e192c062b0128019623461d0a193c1601c8030293170135020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5911.length) := [(12470,0,0),(24770,0,1),(25036,0,2),(24515,0,3),(24294,0,4),(24697,0,5),(24938,0,6),(24108,0,7),(24770,0,8),(25053,0,9),(24290,0,10),(24871,0,11),(24541,0,12),(12195,1,1),(24766,1,2),(24619,1,3),(24866,1,4),(24140,1,5),(24468,1,6),(24872,1,7),(24145,1,8),(24773,1,9),(24790,1,10),(24207,1,11),(25107,1,12),(12968,2,2),(24681,2,3),(23671,2,4),(24694,2,5),(25220,2,6),(23841,2,7),(24659,2,8),(25663,2,9),(23950,2,10),(24827,2,11),(24995,2,12),(0x715107,2,35),(0xa6db6,2,46),(0x3ad01e,2,48),(12351,3,3),(24552,3,4),(24705,3,5),(24631,3,6),(24701,3,7),(24635,3,8),(24607,3,9),(24637,3,10),(24618,3,11),(24675,3,12),(0xc3f86,3,17),(0x7ae8b,3,33),(0x2c19e,3,38),(0x99103,3,57),(12498,4,4),(25033,4,5),(24410,4,6),(24803,4,7),(25087,4,8),(23827,4,9),(24950,4,10),(24989,4,11),(23812,4,12),(11962,5,5),(24409,5,6),(25152,5,7),(23879,5,8),(24900,5,9),(24892,5,10),(23934,5,11),(25542,5,12),(12415,6,6),(24394,6,7),(24402,6,8),(25257,6,9),(24290,6,10),(24413,6,11),(25083,6,12),(12453,7,7),(25112,7,8),(23745,7,9),(24916,7,10),(24947,7,11),(23842,7,12),(11941,8,8),(24885,8,9),(24893,8,10),(23927,8,11),(25523,8,12),(12796,9,9),(23715,9,10),(24888,9,11),(24702,9,12),(12489,10,10),(24807,10,11),(24025,10,12),(6933,10,56),(11993,11,11),(25454,11,12),(11899,12,12),(69284,12,43),(0x2211a0,12,45),(0x148055,12,61),(0xd23db,13,47),(0x212b5,13,48),(0x265f6,14,47),(0x4cbc4,14,48),(0x6cae1,14,53),(0x6e905,15,35),(0x3fc1b,16,48),(0x49288,17,47),(0x3fab3,19,35),(0x3a6f6,20,61),(94720,22,56),(66353,22,61),(0xc2d81,23,35),(0xa8ebf,24,35),(0x10feda,24,46),(0x388d2,25,48),(0x73d21,26,48),(0x50a5d,27,35),(0x74a18,27,46),(4698,29,30),(0x4631d,29,31),(0x34262,29,32),(0xf26c1,29,33),(28215,29,43),(0x33c0fe,29,45),(0xeab61,29,56),(0xfab41,29,57),(0x3c4f5,29,58),(0x2532d6,29,61),(0x782a8,30,35),(0x1156c9,30,46),(0x703ac,30,48),(0x42952,32,46),(0xffdd7,33,35),(0x1c5b7a,33,46),(70346,33,48),(60687,35,43),(0x5a993c,35,45),(0x75979,35,51),(0x20f745,35,54),(0x21f33,36,45),(0x1780bd,36,61),(87,40,45),(25767,40,47),(8055,40,56),(3088,43,44),(0x26b73,43,46),(0x286de,43,47),(0x20388,43,48),(3844,43,53),(1705,43,57),(0x5991e3,45,46),(0x8e095,45,53),(0x7cec1,45,59),(0x2280a,46,52),(0xae840,46,57),(0x343262,46,61),(0x218f6,53,54),(0x6dfa5,53,58),(4227,53,61),(0x5453f,55,56),(58065,56,56),(0x43cf0,56,57),(0xdddbe,58,58),(0x77ca5,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1231,![17,1,40,0,-25,-2,19,-25,-2,37,-24,2,15]),(293,![14,6,32,0,-16,-11,-17,-16,-11,-40,35,24,11]),(69,![9,-20,4,0,19,-34,-9,19,-34,14,12,-30,40])]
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
theorem conclusion : AffineWireTree.Solves t5911 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5911

namespace W113Vega13.C08.N5912
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5912
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5912.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x414293eb96ba244019a,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x87b9383750fabd73c0,0x1000210101110,[.raw 2 0x1ff7757 32 0x12e0201043239323819377d35192f322d022b02280526781d0a1c1e1602de19]⟩,⟨2,0x1e5721ee9ebf1d67d7a,0x1010210100110,[.raw 2 0x1df77d7 12 0x13b020c020106012d020304]⟩,⟨2,0x2746fef2fc20a83a9d0,0x1100100110200,[.raw 2 0x17df5ff 12 0x13a01390135060131020304]⟩,⟨2,0x3f4a5f38161f3d94cea,0x210101100,[.raw 2 0x3ff775f 21 0x13c02192f012a0a21161d0a140a12140d3c0c5011]⟩,⟨2,0x2c2d330056eaa386034,0x1000100211100,[.raw 2 0x1fdfd5f 36 0x12f02323c01c83b7d394b3604bf30082b1a2a022907e823501e01961d1e1c501908811b]⟩,⟨2,0x932096b1e32f6be4b98,0x110201100,[.raw 2 0x3fd7f5f 19 0x13c0205230120011d01160113010d050c050f]⟩,⟨2,0x5309378f58becbb73d2,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩,⟨2,0x1342a843c1a18c8de1c,0x210101110,[.raw 2 0x3ff7757 29 0x13c020104193919383235642f04280126461d0a161e0e01960c01af15]⟩,⟨2,0x46bffcd9c50f8f1c8c,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x147f7f5667fd1dc4c08,0x1111021010011,[.raw 2 0x157ddf5 22 0x12902260a210a1f0a1a0a160a13420d01a511013c02]⟩,⟨2,0x197679c2734e47e9d4,0x211011001011,[.raw 2 0x3d75f75 10 0x13002013a0139013506]⟩,⟨2,0x1f1753d7af82979120,0x101201011011,[.raw 2 0x377dd75 12 0x12d0203020106013b020c04]⟩,⟨2,0x38975a0fbd0e77cf7a,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,0x89ad0956efb39d8a4e,0x1101201011001,[.raw 2 0x177dd7d 12 0x12d020c020306013b020104]⟩,⟨2,0x8a06601960def8f44,0x1101201011011,[.raw 2 0x177dd75 12 0x12d020c0203020108013b02]⟩,⟨2,0x73725102a35568edaa,0x111011001021,[.raw 2 0x3575f7d 6 0x13002013a02]⟩,⟨2,0x6721aedd3244888166,0x1001021011011,[.raw 2 0x1f7dd75 12 0x133020304013b0136013506]⟩,⟨2,0x1057c65249d6812004e,0x1001010110200,[.raw 2 0x1f775ff 10 0x1340201350203020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5912.length) := [(0x41fec5b10d696c68b74,3,42),(0xab583d4fbd43ebb890,12,43),(0x157a5977ff1a4595f8c0,13,35),(0x36e12557d826f779f78,14,14),(0x320e7e9ac80eda7c408,14,16),(0x18544f77f4852cc5f88,14,18),(0x29e07e918d74138c8e8,14,21),(0x4ee76254ac299679a0,14,22),(0x2a34287bd019d758080,14,25),(0x6f9225b1f67a74b6ea,14,40),(0x196685abd34594a4ed8,14,42),(0x241bbbd766bf2e1867c,16,33),(0x1bcef5fc1b6eee7d474,16,54),(0x3457ecf85cd5f41db38,17,18),(0x1d6554c7ff7f2e5e18,17,22),(0x1d6554c7ff7f2e5e18,17,32),(0x6dc4eb1e0a0747daa4,17,53),(0x1242991e8b085c10368,18,22),(0x988f1a8b8c559fd010,18,32),(0x4c35b4cf555c1ccb72,18,43),(0x73105dc81d27f25b53c,18,49),(0x48abaa273975d715968,19,35),(0x8cd6a0b950a7d7baf6c,19,47),(0x2bde6da5d6ded1c304c,19,49),(0x1899e8235cb0519b3cc,19,52),(0x526c986858115a8d3aa,20,47),(0x49e5be63a32a2b102b2,20,49),(0x161ec53a2bb8bb1f31e,20,51),(0x1a0d842b7798e86c098,21,29),(0xa338d30a05becf81a4,22,33),(0x1a4430820127f71b630,22,51),(0xaa1eca3ceb7b5209ae0,23,35),(0x25742f50f89c8506b88,23,47),(0xfcd7f08d063971a5f10,24,35),(0x1cfd9ff1fec470f7be0,24,60),(0xb828c204e1c38a4ace,25,52),(0xd5a3f30996147c18b94,26,35),(0xd2f70608269baa124e0,26,47),(0x7f7e4648ed6fb40dcac,27,35),(0x792033d940c6753f750,27,60),(0x8d9e0bc13eac7ae1ddc,28,29),(0x1ae3c40ae1e107e48b98,28,47),(0x491aeabb4e586a60bb8,29,29),(0x23cbff89a54cc0028de,29,42),(0x106b4b66e5aca60cffec,29,45),(0x60f195b7c231c652da0,29,53),(0x290a6e50a1dcc7256498,31,35),(0x57e8169442a4f15b68,31,48),(0x8096172e114f7d813be,32,47),(0xab1a61fa6d5d257bf4,33,33),(0x20252df74aaa3724748,33,47),(0x4c10109cdcb94c05d34,33,53),(0x28a7d9b43db646010b6,35,38),(0x1beb947f86a3a3e42b0,35,40),(0x4a046ba70cc854c426a,35,41),(0x5d3271bb36c00c799f0,35,42),(0x13c03d2001e56984d7a,35,43),(0x4478b8b20f7996b18d,38,46),(0x13cc1bd80d4a82b0a5c,38,47),(0x33cb738f0427051061,38,60),(0x19de7e5f06d5a56ab7,40,57),(0x9a2fa9f6cf64b28a69,40,60),(0x6114a8ee1445bcf74,41,47),(0x757860edd5658fd7b34,42,47),(0x683c042d8e0821ed20,42,49),(0x446998ba8cbf805b1f2,42,60),(0x131548321a9eed829f3,43,46),(0xa3df165cf5c8fbe03e,43,47),(0x3fc36e324dc009552c,43,53),(0x5d978b71ce2f02d2eb,43,57),(0xb0ce9a68ab0366be59,57,57),(0x1a607b2c835b3781b595,58,58),(0xf51291545b4c68d3358,59,60)]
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
theorem conclusion : AffineWireTree.Solves t5912 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5912

namespace W113Vega13.C08.N5914
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5914
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5914.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x90abe1c39994cb68,0x1000100121100,[.raw 2 0x1fdf75f 33 0x12f02323602c534323102c530102b012601961e018c1d0a1c0a1b01a00d068717]⟩,⟨2,0xc8f2b3e37b1daa68,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020131020b04]⟩,⟨2,0x180a3876de67d8a2,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04013102]⟩,⟨2,0x19b998535f2a626a,0x1101021010001,[.raw 2 0x177ddfd 8 0x138020b04012702]⟩,⟨2,0x14659b8b6c676792,0x1101021010011,[.raw 2 0x177ddf5 8 0x133020b04013702]⟩,⟨2,0xc24bfbbd231818fa,0x1001010120100,[.raw 2 0x1f777df 10 0x13402013b0224020106]⟩,⟨2,0x12fb996c33afd23a,0x1000210101110,[.raw 2 0x1ff7757 28 0x12e0201047d3b01af353234032b032a0728032601aa1d321804a613]⟩,⟨2,0x149480e242d650c4,0x111201010001,[.raw 2 0x357ddfd 28 0x7d3b01af353234032b032a0728032601aa1d321804a613012e020104]⟩,⟨2,0x514fa4b8d8492eda,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x5cb38389a287eac8,0x10210101100,[.raw 2 0x3df775f 10 0x13702012d020c020106]⟩,⟨2,0x9568811b1785949e,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x2dab0e9eafeb37c,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x1789f688319b2116,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x8ddee291eaf71b6,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,0x40179894f42a81ae,0x110101021001,[.raw 2 0x35ddf7d 10 0x13b0224040134020104]⟩,⟨2,0xcef85597af9c32,0x110101021011,[.raw 2 0x35ddf75 10 0x13b0224020106013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5914.length) := [(0xb2daa55e24b2570a,1,42),(0x323a8d6eaa1e57b62,9,51),(0x84f779c54e5b9816,12,59),(0x1ba5310f02c65a4d2,13,59),(0x90f926222a187680,14,14),(0x56a2105435956ab58,14,35),(0x36df967e4a4d92b9a,14,47),(0x10b1038844922530e,14,53),(0x9ef9ac4513dd3126,14,56),(0x229fca62ff35557c,16,58),(0x390f9c022052fac4,16,59),(0x2f9962447ed97511c,17,35),(0x91a351c7b9b6cbc,17,45),(0x7869b55e832b822e,17,47),(0x1fedcd05b1e3544fa,18,47),(0x260bc6b8edb6ca346,18,59),(0x398f5e5c70a5b0c4,19,35),(0xbf649d73541c55d2,19,47),(0x132642121d0b1d8,20,43),(0x126a55b49477fa7fc,20,48),(0x125d7deb53e649846,20,49),(0x10d67533740ab8a2,20,51),(0x9fc4a5fb59fc7114,21,45),(0xe4b881995b7150ac,22,46),(0x1eddf6258c4d7b9c,22,53),(0xc0880741a5c1c8a2,22,56),(0x2a20de0f1164f59e4,24,35),(0x2cb1ab6ff05849cf4,25,35),(0x2c1ba141eda7ffd6,25,44),(0x8743485df51fbe8e,25,52),(0x36581d5f12aa6bae,25,54),(0x1b53971bc63c47a8,25,57),(0x4456970e8c4eff238,27,46),(0x5027ca62be0ee274,27,58),(0x975a7ed54ce5a6b8,29,32),(0x5ae6d8b6cf9e640c,29,33),(0x10375011f425cbc4,29,43),(0x790eaeb323ac0ece,29,44),(0x151ce25f284650924,29,45),(0x12c4b7a8aadb0be9c,29,49),(0x86c3937f0948e7e6,29,59),(0x9f1860940c332a8,30,44),(0x1fd7afb052f513b9c,30,46),(0x30dca4658ffba5e4,30,48),(0x55934fef58d1e5ae,30,54),(0x6a2745658dae57f30,31,35),(0x30b0194af3043dfe,31,58),(0x31e4ed6413de6804c,32,46),(0x46e92f8730d87edc,33,47),(0x3876271f89f6ab40,35,38),(0x80e1e1febe640d62,35,42),(0xa3274ff2c00ba4f0,35,43),(0x122a2026358213f08,35,54),(0x36b17c70a23ae39a,38,46),(0x78566f98fba12052,39,44),(0x6ea50a5305ca89f,40,59),(0x239ee66f2581ff3,41,58),(0x134987abd2c9987,41,59),(0x48403308f0db3edb,42,45),(0x211d70a1e84123ff,42,48),(0x179b1b0fc24078ca,43,44),(0x5b650621043a54c4,43,46),(0x21c0ca4848b56507,43,47),(0x17665efe4e7df7d9,43,57),(0x23549d572d663cd16,44,44),(0x1898d58cf50da2ad8,44,52),(0x18e3dc1a86090ae2e,45,45),(0x2c10f74d4ea5cfab5,45,49),(0xb75dfd72fe95b783,46,49),(0x95684684c9605fe72,46,52),(0x28f6a0f42496de417,47,47),(0xd2a86c188d2f687b,53,53),(0x112550ffc1db3e732,53,59),(0x5072c31baf9f0abe,54,54),(0x11317a950af814712,55,58),(0x7bba80176ea1b599,56,56)]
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
theorem conclusion : AffineWireTree.Solves t5914 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5914

namespace W113Vega13.C08.N5917
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5917
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5917.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x79c643c3767c3a8938,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x2f00c0d91e464a0526a,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f02013c013b013a06]⟩,⟨2,0x31ca3f16b0975fa2,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12f020a3b233a1930012a0129782332220a1e0e1d0a1b0a196e17]⟩,⟨2,0x64722738ebf87195e4,0x1000100121100,[.raw 2 0x1fdf75f 35 0x12f0202c53a03a93602c53403a931202b022602ac1e02981d141c141b02c00d0c8e17]⟩,⟨2,0x110c68e865713835f96,0x111021010001,[.raw 2 0x357ddfd 40 0x1fa3d09973a01fa374b3507e8341b2b0729018c2001821e01e61d281b02f20d0eba19013b020304]⟩,⟨2,0x14bbff19b4bd3bd0460,0x110201010001,[.raw 2 0x35fddfd 14 0x13d013c013706013b0209020306]⟩,⟨2,0x3248722cb86ea2f328,0x1100100110002,[.raw 2 0x17df5ff 14 0x13d013c012e0222080131020304]⟩,⟨2,0x8412b6f0e726197420,0x1100100111002,[.raw 2 0x17df57f 14 0x13d013c012e022202030a013102]⟩,⟨2,0x9e40381a067959d986,0x100101011002,[.raw 2 0x37ddd7f 21 0x13d0203041934012b012a0a1d14160a150a104b0f]⟩,⟨2,0x955f3df6088c64652c,0x100101020001,[.raw 2 0x37ddffd 10 0x13d02013c0137013206]⟩,⟨2,0xacc072d7cd5bf4eb72,0x100101021001,[.raw 2 0x37ddf7d 12 0x13d020304013c0134012706]⟩,⟨2,0x8dbbbf6a45be9caaca,0x1001010121110,[.raw 2 0x1f77757 10 0x13202013d013c013706]⟩,⟨2,0xa0c6d997ab09a86a,0x10210101110,[.raw 2 0x3df7757 10 0x12702013c012e012d06]⟩,⟨2,0x11b77f624c43e1ee34,0x10110201110,[.raw 2 0x3dd7f57 12 0x12702013c012e012d022308]⟩,⟨2,0x56c5f1beb0132da7b0,0x1000210100110,[.raw 2 0x1ff77d7 21 0x13b02323a192f012b01260a21141d0a140a124b11]⟩,⟨2,0x40bd7dd8282cbc4c72,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x296b27ed0aed5a3b96,0x1000210101110,[.raw 2 0x1ff7757 28 0x13b020304193a4b351934192f322d022b032804265a1d1416029315]⟩,⟨2,0x991761634c11d60954,0x1011010100112,[.raw 2 0x1d777d7 21 0x1934012b012a0a1d14160a150a104b0f013d020304]⟩,⟨2,0x23c349b30b8770f6ea,0x1111001020011,[.raw 2 0x157dff5 10 0x13c02013d0137013206]⟩,⟨2,0x49a5f2ca0cf21458bc,0x1010210100110,[.raw 2 0x1df77d7 12 0x13c013b013706012d020304]⟩,⟨2,0x3851a453fbbce63174,0x111011001002,[.raw 2 0x3575f7f 30 0x13a0203a93b02de2f112b022a642346211e20461d64166413320e04d817]⟩,⟨2,0x83485f1b83ac64573a,0x1001021010001,[.raw 2 0x1f7ddfd 10 0x1380201360135012706]⟩,⟨2,0x15f0cd66c9c73c6622,0x1001010111002,[.raw 2 0x1f7757f 27 0xf3a0f390a2f0a2e012b021d061904160414021223150135020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5917.length) := [(0x18943fe418d207e9cd0,3,38),(0xff81a761fdc8948384,3,43),(0xbdb5248883808b4ffe,12,43),(0xe423b4670c2832db1c,13,14),(0x117e8c0969e571347d4,13,35),(0x1a7f1bd869a445f0c9a,13,48),(0x190bc7244940ba17430,14,14),(0x2b017a23af1af2aeb4,14,22),(0xb307800c382ac1244a8,14,35),(0xd363d7fc2a89f1d7a8,15,35),(0x1514d041d702f7409a4,16,16),(0x1418db32f561350d4,16,30),(0x110e50f60224c419bc,16,32),(0x134538a19644e23f6e,16,43),(0x519d0ddc1e8f9ecb8c,16,57),(0x11a82e536df17af48,17,43),(0x15094631398b4859c20,18,32),(0x22f3b912cff8302cd28,18,50),(0xbad6aec00618ac63f8,18,54),(0x323e23ff657304a12,19,47),(0x7548bfd2b36493f180,19,50),(0x634d387e2873e9b3c,20,32),(0x3bdff1ec281c38ecb3c,20,52),(0x219ca520c3ed101204e,20,55),(0x27c0b83e0c79643dd42,20,61),(0x987cbe3108a97e564,22,30),(0x4325dca40ad8d7aa08,22,32),(0x814898cbf052782f58,23,29),(0x4654d5e320245ffe18,23,57),(0x36ac67685b71c255c0c,24,44),(0x44055116f4f648cbeb4,24,59),(0xa671534b5167360abe,25,50),(0x4eef1d29c0330df2546,25,52),(0xc61ee6b90483eb316c,25,54),(0x2f84e34ef0cef9a8e2c,25,60),(0x42c998ea02ea5bfe10,26,35),(0xdc6f0068e156f80ccc,26,54),(0x1ec8ed67c985a527df4,28,61),(0x634d387e2873e9b3c,29,29),(0x43b016b39b24120bc2c,29,44),(0x56772f1c744fa1937a,29,56),(0x310d944999b949abdd4,29,61),(0x2c98193c6e0ee5eb128,31,35),(0x14f2c652520b98f9022,31,57),(0x2acbaed4c85b695cd8,32,42),(0x3f6faaa23fe3bdd6f6,33,58),(0x681d97434f4adf5aea,35,38),(0x1597f587c5f880f7a46,35,40),(0x11a090baac19fc14bec,35,42),(0x11efff2d69916f54bae,35,43),(0x15edb15ed006971a0f,38,44),(0x53fed9f77095388198,38,46),(0x20a1ded4edfe48c0cc,38,47),(0x382af4ed0390d57c18,38,58),(0xd95ec5f555a93713f1,38,61),(0x32911f3464002415f5,40,47),(0x12296abdaa862602c,40,57),(0x89111cacbbe11deb1,40,58),(0xd0fd5ee53c0ae779,41,47),(0x508509df6c727a14b,41,49),(0x1d02262c3f510f18ff,41,58),(0x23bc9aabd79202e142,41,61),(0xa4bf4776aca4d92e06,42,47),(0x7d3c0ec9305e71b7f7,42,49),(0x68deaca3e1007b803f,42,61),(0x3fa46d4d58fdc758aa,43,47),(0x70d6fa5161ca05e5b8,43,58),(0x44c7bd7da80bdb6ab,43,60),(0x115eb90342cabd66c7c,43,61)]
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
theorem conclusion : AffineWireTree.Solves t5917 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5917

namespace W113Vega13.C08.N5919
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5919
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5919.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x8579cc4c3f3e54,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12f020a3b233a1930012a0129782332220a1e0e1d0a1b0a196e17]⟩,⟨2,0x13eb6c477973b04,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f02013c013b013a06]⟩,⟨2,0x8fb3d45a72d8c0,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12f0201360135013106]⟩,⟨2,0x3d7099724521d6,0x1100100111200,[.raw 2 0x17df57f 10 0x1360135012f06013102]⟩,⟨2,0x18bac655edf6ec0,0x1001010120100,[.raw 2 0x1f777df 8 0x13402013e022404]⟩,⟨2,0x399e05a76d0198,0x10210101100,[.raw 2 0x3df775f 12 0x13702013e013b012d020c08]⟩,⟨2,0x116439ee0ec8ae6,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x46de32a170fc74,0x1000210101110,[.raw 2 0x1ff7757 30 0x13e013b012e06193a4b351934192f322d022b032804265a1d1416029315]⟩,⟨2,0x35aa0ba1acc4f0,0x1121001010011,[.raw 2 0x177ddf5 6 0x13c02013702]⟩,⟨2,0x2ea93c0111d244,0x111201010001,[.raw 2 0x357ddfd 30 0x193a4b351934192f322d022b032804265a1d1416029315013e013b012e06]⟩,⟨2,0x1d504912593df4,0x111021010011,[.raw 2 0x357ddf5 35 0x2c53a03a93602c53403a931202b022602ac1e02981d141c141b02c00d0c8e17012e02]⟩,⟨2,0x4235465fdd2cfa,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x19cc65db9b1f2a,0x111201011001,[.raw 2 0x357dd7d 21 0x323a192f012b01280a21141d0a140a114b11013b02]⟩,⟨2,0x27d4f71ad8240a,0x1101201010011,[.raw 2 0x177ddf5 12 0x13e013b012d020c08013702]⟩,⟨2,0x48ef9eb51324ca,0x102101010001,[.raw 2 0x37dddfd 6 0x12d02013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5919.length) := [(0xb78bee714412c,1,42),(0x93127201ae5584,14,14),(0x5a82c77dbe68d90,14,35),(0x98ec3f75c35a98,14,47),(0x211b4f3d44306c6,14,53),(0x3a613c716ba0d2,15,47),(0x800785735b105a,17,47),(0xed29dd6ed5c1e6,17,56),(0xa9d91ae893d524,18,35),(0x3a9f691e142be56,18,47),(0x252c825fd706af8,18,62),(0x806a5e3def881a,19,49),(0x154d024f1d39ca8,20,48),(0x1ed177cf92d3b84,20,49),(0x122f7dd7c526dac,20,59),(0x22f72c4e3fe9fe2,21,45),(0x536b077e0a4044,21,59),(0x28859215938438,22,53),(0x1c750b4695b63dc,22,56),(0x3b054d31b207fa,24,44),(0x636be98a8248e2,24,59),(0x3d8fd305a95865c,25,35),(0x7672d1253bb57a,25,45),(0x4735a5a47e7356,25,52),(0x165baf9416495e,25,56),(0x169b4569c780340,25,57),(0x5dd32b7bbb4fc34,26,35),(0x3d37dacc803f286,26,46),(0x13d8ac342b2f1aa,26,58),(0xd0b28f366f880,26,59),(0x5b60df294ac8e9c,27,46),(0x4113a0fa2d736fa,27,58),(0x473ee6a655d6f20,27,59),(0x130789a61a103ba,28,58),(0xeb0f7cf0e71048,29,32),(0xdb7a26f55e7d60,29,33),(0x43bdeae4688e0e,29,43),(0x4473f31af477aa0,29,44),(0x14d694e1ff2d4ae,29,49),(0x9aa6cb6554a926,29,62),(0x418e7bb0f7f548,30,48),(0x6686ffeddad880,30,58),(0x176c9068dbc08fc,30,59),(0xc3b95ce81a8a6d8,31,35),(0x7dff187b9e6181e,32,46),(0x7f83414c67f184,32,54),(0x3c0af5ee4b13ee,33,47),(0xf4f0898cb8e8f2,35,38),(0x6681c44b99488,35,40),(0xf30b52b7be8e62,35,42),(0x87a3208514d50c,35,43),(0x1680da0498d89,38,44),(0x3970101ce582be,38,46),(0x441a9b63f340f1,38,58),(0x36ae342fef3f23,40,47),(0x8837e8216c093,40,62),(0x58959a96e84678,42,45),(0x757ba5278f6078,42,47),(0x4f223ebb114c65,42,62),(0x279402c98bf992,43,44),(0x92fc77b7e941f,43,45),(0x79d47150701a88,43,46),(0x25a768cd7df006,43,47),(0x2291026d7e2859,43,57),(0x266e534bf8e55f,43,58),(0x3ba4af1077c8ce1,44,44),(0x12885eb4020366a,44,52),(0x2a5256d555fc370,44,55),(0x2bd65cb16402b42,45,45),(0x2e9bd9e85b1bcdc,45,53),(0x22cb4db2d2e144,45,56),(0x4e04155f82e688b,51,61),(0x4d4f7ab2664a9ae,52,59),(0x2264f095c92ffc7,53,62),(0x1ac47911fffaa5f,56,56),(0x1a4161074f4a656,57,57),(0x5b334c3dbcd1c16,60,62)]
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
theorem conclusion : AffineWireTree.Solves t5919 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5919

namespace W113Vega13.C08.N5922
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5922
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5922.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0xea52a9635b1834cb9e20,0x111201010001,[.raw 2 0x357ddfd 33 0x193a4b351934192f322d022b032804265a1d14160293150140013d013b012e0209]⟩,⟨2,0xb46dfb1151db310e6f6fa,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x1ec57304e83770d6ae1f2,0x111021010001,[.raw 2 0x357ddfd 40 0x1e13e06b93a04a634182b022902266e206e1e01c81d141b01dc0d08fe170140013d013b012e0209]⟩,⟨2,0x19862c6ae7fb2e881b16b2,0x111021010011,[.raw 2 0x357ddf5 33 0x323602c534323102c530102b012601961e018c1d0a1c0a1b01a00d068717012e02]⟩,⟨2,0x62badbce227dc98610142,0x1121001010011,[.raw 2 0x177ddf5 6 0x13c02013702]⟩,⟨2,0x8570322f3e5474250ace4,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1ee97871673b11ee97226c,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12f020a3b233a1930012a0129782332220a1e0e1d0a1b0a196e17]⟩,⟨2,0x36fbf2b14648367b0bfc06,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f02013c013b013a06]⟩,⟨2,0x7cb738c57825152bc2826,0x110201011011,[.raw 2 0x35fdd75 14 0x140013c013706013e013d012d06]⟩,⟨2,0x24aa50ea620564abfef6d6,0x1001010120100,[.raw 2 0x1f777df 10 0x134020140013c013706]⟩,⟨2,0x2162a8b423fde5b218f694,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x40225e038b259487671da,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xc28caee7f8a9941924aa,0x1011010100102,[.raw 2 0x1d777df 39 0x89a3e048d3c03a93a01af3707843508b3344b2f072b162805bc2302981d05ee16108219014002]⟩,⟨2,0x10f3ee38704b5cf400c416,0x1012010101110,[.raw 2 0x1df7757 6 0x13d02012d02]⟩,⟨2,0x10c35efab91933c411ed60,0x1011010201110,[.raw 2 0x1d77f57 19 0x13d021940193e1935192c012b01293223320f]⟩,⟨2,0x1191e2d16d758837e1bbfe,0x1100100111002,[.raw 2 0x17df57f 16 0x140013e013c013a012f02220c013102]⟩,⟨2,0xf4d27394cf3a2cf4d39e,0x1010210101110,[.raw 2 0x1df7757 8 0x13d022404012d02]⟩,⟨2,0x200f3955f0e6b29474e772,0x100101011012,[.raw 2 0x37ddd77 39 0x14002089a3e048d3c03a93a01af3707843508b3344b2f072b162805bc2302981d05ee16108219]⟩,⟨2,0x232d8e4a0d7999479e020,0x100101010201,[.raw 2 0x37dddfd 10 0x1400135013406013d02]⟩,⟨2,0x83a7cfbce6ae3c262390a,0x111011000211,[.raw 2 0x3575ff5 8 0x131020b04012f02]⟩,⟨2,0x119ce0975c9a7b91aa098,0x111011200011,[.raw 2 0x3575ff5 27 0xa3b233a1930012a0129782332220a1e0e1d0a1b0a196e17012f02]⟩,⟨2,0xa5e4069cc7f9698a5dd56,0x1001010110002,[.raw 2 0x1f775ff 42 0x7d3f05bc3e193a03c23901e1384b2d172b032803c22301f01d281901dc160a1207e81b0140013d013506]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5922.length) := [(0x93e2e29423f5ad5852f67c,13,35),(0x3bd5a9452d56292810a234,14,14),(0x15dcc7c8408eef8db8bd10,14,25),(0x390de7876c31c40dd72650,14,35),(0x196fb24004fe051463dfa2,14,60),(0x392168460f8322a5136574,15,64),(0xad00fcfd0574c7be9a818,16,16),(0x1bc828d6bfae93f9c6e4d4,16,32),(0xae2ae719bc53f15d5f6ac,16,33),(0x1198d19ec6e56f37f8e43c,16,57),(0x194d4e1ce3d81d5bcdcac,17,17),(0x9835f75ba7f7923d06478,17,25),(0xe256904c366fec99b2826,17,63),(0x5d83cbd25b675308bf33ce,17,64),(0x7d6e33425a1f1c59e8e04,18,50),(0x5bda64472a845980b345b0,18,52),(0x471ca1f8eff5bbf9461bd2,18,64),(0x6c5b2b3e41e686088cbdc,20,32),(0x12197d394700c35ff34fd4,22,63),(0x1dff916502284d51b534d4,23,35),(0x154322c3dc39f9127bce5a,23,44),(0x204dfb53800e5f226331da,23,57),(0x3957dca56b0b91dd3455c8,24,44),(0xbb78db38ff8bf40ffa3304,24,62),(0x2640a98a812dda70c44fa0,25,29),(0x62b1f0120058638671a148,25,52),(0xc52fdd2cfb14f4b5dd69e,25,57),(0x4ea568db10c38815d5c4d4,26,35),(0x4b4fa5bd23fe2535e6521a,26,58),(0x49b77d4f2d20205a7471d4,27,58),(0xe7b2739fff5ccad4509ca0,27,62),(0x55c0451921ea8cfb36238,28,29),(0x760c7a6e98584502f83844,28,64),(0x12217c80e0f9f0de7d7ea8,29,29),(0x83c91b2fcda3b28263fd4,29,30),(0x1c2fb8247e02a8e730354c,29,32),(0x61da1bcc0e151246f07112,29,44),(0xa60c34973ee20171c04240,29,45),(0x522290cddb21e1db961abc,29,49),(0x1614f69416b336dcba8c8,29,53),(0x7c14ca2c0ebfa6c61155e,30,45),(0x20b9fdb3b2eeec31a7eae,30,53),(0x67b90b909f6aed92e8f64c,31,35),(0x8c72581058f88a8596b72,31,57),(0xeeca03c99038cbefc067e,31,58),(0x1f1b170560a6d5f523c73c,32,53),(0x38bfcc0d178b84ac9c9db6,32,62),(0x38ce9d9483bc8c7d283ce,33,53),(0x34b094b5bae3f27ae79268,33,58),(0x299c3f4be858fcc1977712,35,38),(0x9e5a901619590eb51f480,35,40),(0x412f82d4c010e7ea96015a,35,42),(0x1da9477ff8cfbf26573d54,35,43),(0xe2d7287b94a12bca10c67,38,47),(0x15f03e8ad785124a7b040f,38,58),(0x66eee1e4d734fdda98add,38,62),(0xa204771ecdf077d4fb474,40,47),(0x1962216e7d8945876e125,41,45),(0xadd3742a88062869c20b5,41,58),(0x136c77260b2a5f0dfa0a26,42,47),(0x943482af9b62c11f12f87,42,49),(0x2fb76618dd82871b3ac33,42,52),(0xf39122149eddae4886a88,42,64),(0xf013810c37e7a216d7e4b,43,47),(0x2d61749eba227dc46dc39,43,57),(0xfa6d3d0cea33c82784860,43,58),(0x96209bffad7f7285ef417,43,60),(0xeafeace13a8a7123df2ff,43,62),(0xa29b5452546fd144b528b,43,64),(0x10867a29799d85ed89bf92,52,62)]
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
theorem conclusion : AffineWireTree.Solves t5922 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5922

namespace W113Vega13.C08.N5924
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5924
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5924.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3a788c6,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f02013e013c013006]⟩,⟨2,0x6af4fca,0x1000200111100,[.raw 2 0x1fff55f 21 0x12f02233e3c30192d02290a1f0e1d0a1b0a146e11]⟩,⟨2,0x10719838,0x1000100211100,[.raw 2 0x1fdfd5f 31 0x12f0219400f3e4b3a19364130022b052a01b4236422281e2e1d1e1901f019]⟩,⟨2,0x1e225a3,0x1000100121100,[.raw 2 0x1fdf75f 35 0x12f0202c53a03a93602c53403a931202b022602ac1e02981d141c141b02c00d0c8e17]⟩,⟨2,0x2247acb,0x1000100111210,[.raw 2 0x1fdf577 17 0x12f020104013a0136023501340131020b]⟩,⟨2,0xd1e29,0x1121001010011,[.raw 2 0x177ddf5 6 0x13c02013702]⟩,⟨2,0x3ae7d9d,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩,⟨2,0x7a1301,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x3e0d707,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x3f21afd,0x10210101100,[.raw 2 0x3df775f 15 0x137020141013c013b012d0209020b]⟩,⟨2,0x6e36259,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x233502f,0x1101201010011,[.raw 2 0x177ddf5 15 0x141013c013b012d0209020b013702]⟩,⟨2,0x3f6ef2c,0x1010210100100,[.raw 2 0x1df77df 12 0x13e020a04012d0203020106]⟩,⟨2,0x3b5764c,0x1001010110002,[.raw 2 0x1f775ff 29 0xf40053f283e0a3a1e39022b0c1d0a190a160412461501350203020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5924.length) := [(0x957ff,0,0),(0x12b010,0,1),(0x12b113,0,2),(0x12afce,0,3),(0x12ad4b,0,4),(0x12b0e0,0,5),(0x12aeb9,0,6),(0x12b055,0,7),(0x12b0e7,0,8),(0x12b2df,0,9),(0x12aed3,0,10),(0x12b03a,0,11),(0x12af6d,0,12),(0x95828,1,1),(0x12aff7,1,2),(0x12afcc,1,3),(0x12afcf,1,4),(0x12afd0,1,5),(0x12aff9,1,6),(0x12affd,1,7),(0x12b005,1,8),(0x12afff,1,9),(0x12aff7,1,10),(0x12aff6,1,11),(0x12b007,1,12),(0x958f0,2,2),(0x12b005,2,3),(0x12acd0,2,4),(0x12b067,2,5),(0x12aee6,2,6),(0x12b034,2,7),(0x12b060,2,8),(0x12b158,2,9),(0x12add6,2,10),(0x12b0d3,2,11),(0x12b112,2,12),(0x95808,3,3),(0x12b005,3,4),(0x12b00c,3,5),(0x12afff,3,6),(0x12b005,3,7),(0x12b017,3,8),(0x12afeb,3,9),(0x12aff5,3,10),(0x12b000,3,11),(0x12b005,3,12),(0xc4e9943,3,50),(0x153a8de9,3,63),(0x95a36,4,4),(0x12b026,4,5),(0x12b3a0,4,6),(0x12aed6,4,7),(0x12afed,4,8),(0x12aef2,4,9),(0x12b118,4,10),(0x12b131,4,11),(0x12af20,4,12),(0x957ba,5,5),(0x12aec2,5,6),(0x12b073,5,7),(0x12af6b,5,8),(0x12aeba,5,9),(0x12b109,5,10),(0x12af2b,5,11),(0x12b046,5,12),(0x95923,6,6),(0x12ae46,6,7),(0x12aec1,6,8),(0x12b4ac,6,9),(0x12af58,6,10),(0x12aefd,6,11),(0x12b1fe,6,12),(0x958c2,7,7),(0x12b082,7,8),(0x12ad46,7,9),(0x12b18e,7,10),(0x12aef1,7,11),(0x12ae54,7,12),(0x12ede547a,7,35),(0x957b1,8,8),(0x12aeb5,8,9),(0x12b108,8,10),(0x12af2a,8,11),(0x12b02d,8,12),(0x9576b,9,9),(0x12aa3c,9,10),(0x12b595,9,11),(0x12b5c2,9,12),(0x95983,10,10),(0x12affd,10,11),(0x12ac7e,10,12),(0x9569f,11,11),(0x12b0ab,11,12),(0x2d1369cc,11,35),(0x958fa,12,12),(0x70323de,12,43),(0x5dfdcff1,12,45),(0x46ac3e43,13,35),(0x1263215,14,51),(0x5e143ae,14,65),(0x7ce901b,15,47),(0xbdd464d1,17,35),(0x5739925,20,45),(0x231922d,22,45),(0x1e9d472,24,58),(0x23ef3d,25,43),(0x8aee911,25,54),(0xd345018,26,35),(0x354c6a2,27,35),(0x22276435,27,58),(0x56469dd,28,58),(0x21d5088e,29,32),(0x55ee9e4,29,43),(0x466b5f50,29,44),(0x3f583fba,29,45),(0x1905199,29,48),(0x21cf6768,29,49),(0x7e610df4,29,50),(0x2e1af1e4,29,52),(0x403f710,29,58),(0x68925f24,32,46),(0x2d7e2ade,32,48),(0x7fad924,33,48),(0xcf93d3,35,38),(0x57d4d3,35,42),(0xfdf6434,35,43),(0x7d4d611f,35,50),(0x41f5e44b,35,52),(0x255ac89,38,47),(0x297186,38,58),(0x62dfcdf,43,46),(0x267271b,43,58),(0x23bcee4,43,62),(0x2d26e0a,43,63),(0x265896f,43,65),(0x56245f63,44,46),(0x41a8332f,44,49),(0x83897bda,45,46),(0x1e1a7223,45,53),(0x3c2a8dc,45,58),(0x3b727c6d,45,62),(0x67fe491e,45,65),(0x1285f21fb,46,50),(0x846b198d,46,52),(0x144a04a1,47,54),(0x131d134e,47,62),(0x4127bb6,47,65),(0x94fb09,48,49),(0x1c490601,49,59),(0x51c2ea2f,49,62),(0x4ec76619,50,58),(0x2ab47fc7,50,65),(0x5acee851,51,61),(0x1189c29,52,58),(0xb2c0700,56,57),(0x41bb29a3,56,58),(0x13647ed2,57,58),(0xbb3d55,57,63),(0x5154819,57,65),(0x8ad9aa5,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3f21ff1,![2,0,4,0,-2,0,3,-3,0,3,-2,-1,1]),(70294,![38,0,30,0,-22,-13,-3,-22,-13,20,-34,23,40]),(0x145f0d,![40,0,30,0,3,-26,-5,-18,-26,29,-8,-21,35]),(0x11c44e,![18,0,21,0,-40,7,-19,14,7,-17,-7,0,-6]),(0x9a417,![6,0,11,0,3,-12,22,-15,-12,40,-28,1,35]),(0x36905,![23,0,10,0,-17,-4,8,-3,-4,-40,-16,30,18]),(0x13005b4,![0,0,1,0,-3,2,0,1,2,-2,0,0,-4]),(0x113750,![3,0,-9,0,34,-25,-3,-10,-25,24,3,-3,40])]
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
theorem conclusion : AffineWireTree.Solves t5924 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5924

namespace W113Vega13.C08.N5925
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5925
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5925.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x37b97,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x12f021941053e3730012b012a01293c230a1e021d0a135015]⟩,⟨2,63494,0x1000100121100,[.raw 2 0x1fdf75f 33 0x12f02644101c83601c8316430192d4b2c132b0426781e501d1e1b01be0d068719]⟩,⟨2,23548,0x1020100110100,[.raw 2 0x1fdf5df 12 0x141013c012f022408013002]⟩,⟨2,77614,0x1000120110110,[.raw 2 0x1fdf5d7 29 0x3f43b01963301af32072b012901260a213c203c1d3c0f03f415013a02]⟩,⟨2,53884,0x1101001210011,[.raw 2 0x177ddf5 14 0x13c013b012d022302030a013702]⟩,⟨2,54816,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩,⟨2,2344,0x1000100110112,[.raw 2 0x1fdf5d7 28 0x4b414b3c02ac3b193501c82f0b2b012a50213c165a1303a915013a02]⟩,⟨2,29882,0x1101001211011,[.raw 2 0x177dd75 16 0x12d0223020c020302010a0141022404]⟩,⟨2,3549,0x1100100111200,[.raw 2 0x17df57f 10 0x1360135012f06013102]⟩,⟨2,37406,0x1100100111210,[.raw 2 0x17df577 23 0x1360135012f0201080141013a013801350231012f030d]⟩,⟨2,0x19389,0x10210100100,[.raw 2 0x3df77df 14 0x141022404013c013b012d040308]⟩,⟨2,0x230c4,0x10210100110,[.raw 2 0x3df77d7 14 0x1410224020106012d020c020306]⟩,⟨2,78915,0x10210101100,[.raw 2 0x3df775f 10 0x13702012d020c020106]⟩,⟨2,144,0x1010210100100,[.raw 2 0x1df77df 12 0x13e020a04012d0203020106]⟩,⟨2,99297,0x1001010111002,[.raw 2 0x1f7757f 27 0xf3a0f390a2f0a2e012b021d061904160414021223150135020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5925.length) := [(18103,0,0),(36123,0,1),(35983,0,2),(36175,0,3),(36367,0,4),(36291,0,5),(36216,0,6),(36114,0,7),(36249,0,8),(35910,0,9),(36250,0,10),(36415,0,11),(35902,0,12),(18106,1,1),(36237,1,2),(36246,1,3),(36152,1,4),(36215,1,5),(36203,1,6),(36192,1,7),(36249,1,8),(36203,1,9),(36204,1,10),(36205,1,11),(36242,1,12),(0x16a4f7,1,16),(17899,2,2),(36225,2,3),(36410,2,4),(36211,2,5),(35973,2,6),(36531,2,7),(36213,2,8),(35859,2,9),(36489,2,10),(36150,2,11),(36139,2,12),(0xaae17,2,58),(18097,3,3),(36122,3,4),(36191,3,5),(36185,3,6),(36212,3,7),(36219,3,8),(36215,3,9),(36227,3,10),(36202,3,11),(36190,3,12),(0x360f9,3,28),(17971,4,4),(36519,4,5),(36475,4,6),(35667,4,7),(36487,4,8),(36189,4,9),(35979,4,10),(36676,4,11),(35713,4,12),(0x7902ae,4,35),(17878,5,5),(36054,5,6),(36590,5,7),(35788,5,8),(36463,5,9),(36170,5,10),(35627,5,11),(36941,5,12),(18032,6,6),(36410,6,7),(36066,6,8),(36086,6,9),(36310,6,10),(36047,6,11),(36280,6,12),(17912,7,7),(36580,7,8),(36272,7,9),(36116,7,10),(36621,7,11),(35728,7,12),(0x1b9d07,7,35),(17888,8,8),(36489,8,9),(36202,8,10),(35639,8,11),(36941,8,12),(17872,9,9),(36466,9,10),(36465,9,11),(35706,9,12),(18047,10,10),(36181,10,11),(36330,10,12),(17783,11,11),(36977,11,12),(17563,12,12),(57167,12,43),(0xd4c7e,12,45),(0xa4b4e,14,35),(0x37dec,14,53),(0x7e030,15,47),(0x498a8,15,58),(0x1b351,16,51),(0x43136,16,65),(0x87904,19,47),(3762,20,43),(93696,20,47),(0x4ca9e,20,51),(0x23cb0,20,65),(0x19da0,22,45),(15928,22,51),(9151,22,53),(69174,24,46),(0x3899c,25,35),(0x9ca38,26,35),(0x35049,26,58),(0x5baa8,27,62),(0x3d818,28,47),(0x2172c,29,31),(0xf7422,29,33),(187,29,43),(0x2a804e,29,45),(0x7df97,29,47),(0x16413c,29,51),(0x133723,29,57),(0x203266,29,65),(0x80b38,30,46),(0x6d605,30,58),(0x6c9be,30,59),(0x2310e,30,62),(0x75853,32,35),(0xaefee,32,46),(0x2ef8d,32,48),(0x46b7d,33,46),(38714,34,51),(0x8886d2,35,45),(0x66187,35,50),(0xba4a7,35,51),(0x142293,35,54),(0x10180f,35,56),(0x2244ed,36,45),(0x5a978,36,65),(41537,38,47),(0x96c6b,39,65),(23598,40,65),(0x287c2,43,46),(20965,43,59),(5447,43,63),(0x4e5d5e,45,46),(13053,45,53),(0x1d4be2,46,50),(0x20107e,46,65),(87062,49,62),(0xe9139,50,62),(0xc44f1,52,58),(0x2051b,53,54),(0x2e5f6,53,57),(0x1abc2,56,58),(0x29127,57,58),(0x8bac6,58,58),(0x75deb,59,65),(0x5deed,62,65),(36809,63,63),(0x28012,63,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1470,![18,0,40,0,-25,-1,20,-25,-1,37,-24,1,14]),(78285,![1,0,2,0,-1,-1,-1,-1,-1,-2,2,1,1]),(349,![8,0,-2,0,21,-27,-7,21,-27,14,-1,-31,40])]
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
theorem conclusion : AffineWireTree.Solves t5925 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5925

namespace W113Vega13.C08.N5926
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5926
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5926.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x3d3e1,0x1000100211100,[.raw 2 0x1fdfd5f 33 0x12f02323f01af3a32347d30072a032903902301fa22461e461d0a1b461903f419]⟩,⟨2,56598,0x1000120110110,[.raw 2 0x1fdf5d7 29 0x3f43b01963301af32072b012901260a213c203c1d3c0f03f415013a02]⟩,⟨2,71234,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩,⟨2,8570,0x1121001010011,[.raw 2 0x177ddf5 6 0x13c02013702]⟩,⟨2,0x2a10f,0x10210101100,[.raw 2 0x3df775f 12 0x13702013f0133012c020c08]⟩,⟨2,63793,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,12648,0x111021010011,[.raw 2 0x357ddf5 33 0x323602c534323102c530102b012601961e018c1d0a1c0a1b01a00d068717012e02]⟩,⟨2,69937,0x102101111000,[.raw 2 0x37dd57f 10 0x12c02013f013d013806]⟩,⟨2,63154,0x1101021010011,[.raw 2 0x177ddf5 10 0x1360135013306013702]⟩,⟨2,41463,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,13480,0x1101201010011,[.raw 2 0x177ddf5 12 0x13f0133012c020c08013702]⟩,⟨2,0x1d6eb,0x1001010110002,[.raw 2 0x1f775ff 41 0x2f73e193a01fa3901af38192f322c0c2b022801fa2301821d1e19781604a619013f0130012f020608]⟩,⟨2,11889,0x1010010200101,[.raw 2 0x1df7fdd 16 0x13f0138012e0223020a0a012c020104]⟩,⟨2,43526,0x1010010200111,[.raw 2 0x1df7fd5 14 0x13f013d0138022402230a012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5926.length) := [(5639,0,0),(11249,0,1),(11569,0,2),(11293,0,3),(10955,0,4),(11365,0,5),(11316,0,6),(11044,0,7),(11303,0,8),(11639,0,9),(11009,0,10),(11105,0,11),(11254,0,12),(5602,1,1),(11206,1,2),(11268,1,3),(11240,1,4),(11215,1,5),(11269,1,6),(11235,1,7),(11253,1,8),(11270,1,9),(11260,1,10),(11272,1,11),(11219,1,12),(5806,2,2),(11214,2,3),(10936,2,4),(11288,2,5),(11403,2,6),(10839,2,7),(11326,2,8),(11918,2,9),(10944,2,10),(11026,2,11),(11293,2,12),(5614,3,3),(11236,3,4),(11215,3,5),(11259,3,6),(11231,3,7),(11215,3,8),(11270,3,9),(11264,3,10),(11236,3,11),(11247,3,12),(44043,3,43),(0x1d0c48,3,57),(5808,4,4),(11221,4,5),(11043,4,6),(11613,4,7),(11147,4,8),(10546,4,9),(11508,4,10),(11388,4,11),(11229,4,12),(5638,5,5),(11267,5,6),(11129,5,7),(11284,5,8),(11391,5,9),(11173,5,10),(11197,5,11),(11260,5,12),(5673,6,6),(11082,6,7),(11273,6,8),(11545,6,9),(11171,6,10),(11187,6,11),(11264,6,12),(23562,6,43),(0x431f3f,6,44),(0x1a7a0,6,45),(0x50fdc,6,57),(0x2d73af,6,63),(5783,7,7),(11161,7,8),(10615,7,9),(11503,7,10),(11435,7,11),(11220,7,12),(0x10371f,7,35),(5660,8,8),(11405,8,9),(11181,8,10),(11207,8,11),(11258,8,12),(6204,9,9),(10750,9,10),(10932,9,11),(11275,9,12),(5749,10,10),(11420,10,11),(11245,10,12),(5688,11,11),(11219,11,12),(0x51bf5,11,47),(5610,12,12),(80025,12,43),(0x4f1f1,12,45),(0xc1f56,12,49),(21614,12,52),(0x1091f0,14,35),(0x6424a,14,51),(58537,14,63),(0x552b9,15,47),(0x472ea,15,58),(0x88a22,17,35),(0x98a61,19,47),(0x2575e,20,63),(47754,21,63),(85042,22,51),(0x43109,23,35),(72889,23,58),(0x7ae01,24,35),(0x37341,24,58),(0x45749,25,49),(0x3e8fc,26,47),(13302,27,58),(33940,28,48),(88346,29,43),(0x13c8ac,29,44),(0x60184,29,49),(0x98e10,29,50),(0x18671b,29,52),(0x2fd2b,29,63),(14662,30,48),(0x2ee27,30,59),(25815,31,58),(0x2324a,32,48),(0x2af82,32,58),(56163,32,59),(21588,33,48),(5233,35,38),(17093,35,42),(0x34433,35,43),(0xc6fae,35,51),(0x39ada4,35,52),(0x22623a,35,54),(0xfcbfc,35,56),(0x5aa9b,39,48),(4303,40,58),(0x2fc00,43,46),(29764,43,58),(0x27f6b7,44,46),(0x5b06e,44,62),(0x6a227,45,60),(0x24b1bd,46,49),(0x139ec3,46,50),(0x379607,46,52),(0x805c1,47,56),(0x88901,47,62),(0xa932c,48,49),(0x85957,49,58),(0x87304,49,62),(15903,49,63),(0x1431c0,51,60),(27999,51,61),(0x82301,53,63),(0x153536,55,59),(90734,56,61),(0x4654b,60,63),(0x209f0,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(554,![15,0,22,0,-22,5,10,-22,5,40,-18,-11,2]),(75529,![0,0,2,0,-2,0,1,-2,0,2,-3,4,3]),(1099,![6,0,-40,0,-10,25,-15,12,25,-24,-36,36,-20])]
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
theorem conclusion : AffineWireTree.Solves t5926 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5926

namespace W113Vega13.C08.N5927
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5927
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5927.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xba43cea7a6340c532,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x3b2fed04ae18faaca,0x1000210101110,[.raw 2 0x1ff7757 28 0x12e020104193a4b351934192f322d022b032804265a1d1416029315]⟩,⟨2,0x34006a546e73c6d82,0x1100100111200,[.raw 2 0x17df57f 10 0x1360135012f06013102]⟩,⟨2,0x1c919d2015c49ac54,0x210101100,[.raw 2 0x3ff775f 21 0x13c02192f012a0a21161d0a140a12140d3c0c5011]⟩,⟨2,0x3a8b49732e01bde98,0x210101110,[.raw 2 0x3ff7757 29 0x13c020104193919383235642f04280126461d0a161e0e01960c01af15]⟩,⟨2,0x23b1b89e8e8e2e792,0x10210101100,[.raw 2 0x3df775f 10 0x13702012d020c020106]⟩,⟨2,0x1eeeba18da569435a,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x18ec4c7313ff087a8,0x1000210100110,[.raw 2 0x1ff77d7 21 0x13b02323a192f012b01280a21141d0a140a114b11]⟩,⟨2,0x15851d5178af4419c6,0x110201100,[.raw 2 0x3fd7f5f 19 0x13c0205230120011d01160113010d050c050f]⟩,⟨2,0xf57cdbf489a0b6446,0x1000100211100,[.raw 2 0x1fdfd5f 33 0x12f024b3c323a19367d30012b052a062903f423141e321d1e1b0a190a1602f71b]⟩,⟨2,0x88a8e158a1af81d1a,0x110101210,[.raw 2 0x3fd7777 21 0x13c020104193a4b2f012b01263223141d1e0e320f]⟩,⟨2,0x635a2499ce5b3d20,0x111021010011,[.raw 2 0x357ddf5 31 0x2c539323602f731102b012601961e018c1d0a1c0a1b01a00d068715012e02]⟩,⟨2,0x73d0fb39c4b0a9a66,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩,⟨2,0x4c18e00ea2db6ad8,0x111021011001,[.raw 2 0x357dd7d 11 0x1930012b01261907013b02]⟩,⟨2,0xccd677f446968014,0x101201010011,[.raw 2 0x377ddf5 10 0x12d020104012e020a04]⟩,⟨2,0x1024a68af56c6e38,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,0x8b1c5b2d7e5b9214,0x1111001010201,[.raw 2 0x157ddfd 21 0x193a4b2f012b01263223141d1e0e320f013c020104]⟩,⟨2,0x2190642b16b9f1b34,0x1111001010211,[.raw 2 0x157ddf5 32 0x143a2d3201e12f012b01b4231c210a20521d141614116e0e260d01ff19013c02]⟩,⟨2,0xdd56488df07f21fc,0x101201011001,[.raw 2 0x377dd7d 10 0x12d020304013b020a04]⟩,⟨2,0x1077abeb8ce407446,0x111011001002,[.raw 2 0x3575f7f 30 0x13a0203a93b02de2f112b022a642346211e20461d64166413320e04d817]⟩,⟨2,0x28ab50de74e2140c,0x11011000211,[.raw 2 0x3d75ff5 10 0x1310201360135012f06]⟩,⟨2,0x10bb1294e5459a402,0x1001010110200,[.raw 2 0x1f775ff 10 0x1340201350203020106]⟩,⟨2,0x1e67b1ff3890d7998,0x1001010110210,[.raw 2 0x1f775f7 10 0x1340201040135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5927.length) := [(0x8d00ba31008bb2140,3,38),(0x87789addba299d37e,3,43),(0x1f24c69b5b1121cbc,12,43),(0x51680676aab16e44c,14,14),(0x156d4ab5fdbc67feec,14,16),(0xaadc5a824bb67f360,14,18),(0x12be44a1da9d501bc8,14,21),(0xdab9deeb0d3051ec8,14,25),(0x18cf1383a7c136274c,14,35),(0x29782e9202a8c8a8a,14,42),(0x8313b418c4a9234de,14,48),(0x58fff84b7bb307a2c,16,33),(0x1c1732e1de01a1f50,16,54),(0x9168e7808c30eb30c,17,18),(0x2cea815f8ff412034,17,22),(0x1e676302af6807ce8,17,32),(0x2640235e9c8ecc82c,17,33),(0x5dbddfc259f8ee58c,18,22),(0x3d5b6abb6ef073ae0,18,33),(0x5190ba8f91b3383c,18,43),(0x114e42b20fa23473d4,18,49),(0xf2e4779da7d0daba,18,50),(0x1137bae7c6f2e7ee2,19,47),(0x7b6adc99fbe5fd7ee,19,52),(0x44fb847ea803ee38,20,20),(0x1eb8ade231a334a26,20,47),(0xf93b8e809a38def0a,20,49),(0x5d1cad967542f4b76,20,60),(0x94798ecd5a7df8f10,21,29),(0xe831e5ce08c0a34c,22,26),(0x3fd3806209df006fc,22,33),(0x1ba89ca05fea684ca,22,51),(0x1c859d1a0f5fd76564,23,35),(0xc268b9dad73df121e,23,47),(0xf61a99c597afbb14,25,57),(0x2aed2c046ff407d738,26,35),(0x80097a80d9995b9da,26,47),(0x443bcf328f15d0d650,27,35),(0x21f066b9c473fca87c,27,58),(0x47c30126f0744b95a,27,60),(0x121714200122aece68,28,29),(0x4f43c9d7c6170c2346,28,47),(0x124c9ec3f755d6bb9c,29,29),(0x52556687985eac0d6,29,42),(0x2d02cbcd7e3edd1366,29,45),(0x2f392f74a2a7ff31a,29,49),(0x1582aadabd58b5468a,29,53),(0x452fca9be562294d2,29,60),(0x4ec7e550c2ef5cc5c0,31,35),(0x371af335690b687ce,31,58),(0x132af560b725bff2b4,32,46),(0x5e9a38eb0cc9d348a,33,48),(0x15c2f7f3db23f039ae,33,53),(0x77b51defc5a67bbd8,35,38),(0x988bf1addced70b12,35,40),(0xf42b55813ec503282,35,41),(0x6a1687cc3d1fe875c,35,42),(0x3aa049dc8b2d3df26,35,43),(0x2a41ac16428cebad1,38,47),(0xb6eed0a5e8f58a19,40,47),(0x4e3b9a6971ecf7fab,40,58),(0x2182b05c87fb38b0d,41,47),(0x14cfb7b137cac48e3c,42,47),(0x49464ae61e2e8c0f0,42,58),(0xad6902e0107d30f31,42,60),(0x234a026c06d42371c,43,46),(0x1bc5256f367a3e7b0,43,47),(0x2c40fa9a3310a6e1,43,57),(0x4b6100d18371c25c,43,58)]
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
theorem conclusion : AffineWireTree.Solves t5927 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5927

namespace W113Vega13.C08.N5929
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5929
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5929.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x4d1a058a66408,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04013102]⟩,⟨2,0x226a7e09967562,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x12f0205370530052e052d1423041d02190210020e0a13]⟩,⟨2,0x185f528b827080,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x59f803d242b94,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xb7262a02e0e98,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x56d79432e5188,0x1101021010011,[.raw 2 0x177ddf5 8 0x133020b04013702]⟩,⟨2,0x5ede2bc5c881a,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩,⟨2,0x3b5d5c9f7f00,0x1001010110002,[.raw 2 0x1f775ff 14 0x13802220401350130012f020108]⟩,⟨2,0xe19fbf898280,0x1001010111002,[.raw 2 0x1f7757f 14 0x1380130012f0222080135020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5929.length) := [(0x30c244be18ed4,1,16),(0x454132fe992b74,3,17),(0x133f1a89acf9fe,3,43),(0x25482bd0ca968,12,43),(0x8c69a20f5f544,12,58),(0x4322c53ea8048,14,14),(0xa46b1a7dc49a8,14,22),(0x29ec8b355dea18,14,35),(0x607090ae3a4692,14,47),(0x3fb11f17d43740,14,48),(0x18c1d5f104d8f4,14,53),(0x3e8a56a322c,14,57),(0x11ef2826b87ae6,16,45),(0x2c072169819f3a,16,57),(0xabfc6b49484a6,16,58),(0x130ac9d50c12e8,17,35),(0x1b0b6319d280dc,17,45),(0x23e9b7a5f893a4,17,57),(0x17ee020a7674e4,18,45),(0x27bfffd4178f5c,18,47),(0x1f3822acb98dec,18,58),(0xae43437d70f3c,19,45),(0xa9c937e0c5f36,19,47),(0x5f3d1911f55c0,19,57),(0xc5d6ce36294c2,19,58),(0x2c8cb4c3837d1e,20,58),(0xc9ea66b43436c,22,56),(0x33041c9caabc3a,24,46),(0x29d7ac5c890d14,25,35),(0x1502bef5ddde4a,25,48),(0x7c8186b7d08568,26,35),(0x24d7879f5c3b18,26,46),(0x12a54e3c1d03c0,26,48),(0x3999f6ea0446ce,27,46),(0x17e4c9f0efa0b8,28,48),(0xe1f8d300bddb8,29,30),(0x64c5ed6631028,29,31),(0x269c4271a0ce10,29,32),(0xf8777e882b120,29,33),(0x8bf404ee4b334,29,43),(0x634f9e90ece474,29,45),(0x197c2e70976c54,29,54),(0x329b648557fcf8,29,56),(0xbf95521fd044d8,29,58),(0x5b8ae8c7f140,30,45),(0x53def544e93aba,30,46),(0x1b00717ca92a78,30,54),(0x371fb8e72696ec,31,35),(0x34363b65761488,31,48),(0x8f638f07e52d4,32,45),(0x3e84cf179330b0,32,46),(0x193d4cd68686d8,33,34),(0x4c813cf44e0be8,33,35),(0x8c020d19d273a,33,46),(0x59c928676b2bc,33,54),(0x11edbb2e37b542,35,38),(0x128492c4b9dfe,35,40),(0x331849862d6c4,35,41),(0x83ae4d9395b8c,35,42),(0xc6e1e0f3ef7fa,35,43),(0x2bfe9bea41bf3,38,46),(0x3408820892632,38,47),(0x9161fe9e13534,38,48),(0x3efeca0f818,40,43),(0x71b214921395f,40,47),(0x895ee76c272e,40,56),(0x720dc795b0b1c,42,45),(0x10c33a3e711a,42,47),(0x56e2fa68356a,43,44),(0x15207270712f1a,43,46),(0x252c469afcd8c,43,48),(0x5ef0069862a0,43,54),(0x87c2a742d375a,44,44),(0x1fed570bfa5860,45,53),(0x6107cacc82b9a5,45,57),(0x26f6de152e77b7,46,49),(0x1300027ca34cd3,46,52),(0xe7bc8ba58a0fea,46,58),(0x257e60d9b6fa7,54,57),(0x16153b92898624,56,56),(0x5a547e02d5f794,57,57),(0x564731ca0b6f28,57,58)]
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
theorem conclusion : AffineWireTree.Solves t5929 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5929

namespace W113Vega13.C08.N5930
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5930
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5930.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,88994,0x1000200111100,[.raw 2 0x1fff55f 21 0x12f0205370530052e052d041d02190210020e0a11]⟩,⟨2,40703,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x12f0205370530052e052d1423041d02190210020e0a13]⟩,⟨2,34721,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020131020b04]⟩,⟨2,0x5c4f4,0x1000100121100,[.raw 2 0x1fdf75f 33 0x12f02323602c534323102c530102b012601961e018c1d0a1c0a1b01a00d068717]⟩,⟨2,49142,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13a0134012706013002]⟩,⟨2,14474,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013702]⟩,⟨2,49149,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,25348,0x111201010001,[.raw 2 0x357ddfd 10 0x12d020a04012e020104]⟩,⟨2,0x212f6,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,1022,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,27553,0x10210101100,[.raw 2 0x3df775f 10 0x13702012d020c020106]⟩,⟨2,0x19d2d,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,49095,0x1001010111002,[.raw 2 0x1f7757f 14 0x1380130012f0222080135020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5930.length) := [(2684,0,0),(3927,0,1),(4593,0,2),(4729,0,3),(5003,0,4),(4173,0,5),(4856,0,6),(4950,0,7),(4226,0,8),(4897,0,9),(4515,0,10),(4592,0,11),(5528,0,12),(3010,1,1),(5227,1,2),(4759,1,3),(4204,1,4),(5541,1,5),(4751,1,6),(4222,1,7),(5493,1,8),(5016,1,9),(4898,1,10),(4931,1,11),(3760,1,12),(2840,2,2),(4782,2,3),(4105,2,4),(4920,2,5),(4911,2,6),(4193,2,7),(4900,2,8),(5583,2,9),(4486,2,10),(4901,2,11),(5002,2,12),(2358,3,3),(4711,3,4),(4769,3,5),(4739,3,6),(4776,3,7),(4764,3,8),(4768,3,9),(4756,3,10),(4741,3,11),(4805,3,12),(0x3c7b4,3,13),(83253,3,33),(0x3f6aee,3,47),(0x1384ce,3,50),(0x389c30,3,52),(2613,4,4),(4448,4,5),(4687,4,6),(5144,4,7),(4546,4,8),(4240,4,9),(4898,4,10),(4645,4,11),(4802,4,12),(2630,5,5),(4716,5,6),(4546,5,7),(5263,5,8),(4742,5,9),(4920,5,10),(4865,5,11),(4045,5,12),(2350,6,6),(4628,6,7),(4681,6,8),(4669,6,9),(4719,6,10),(4958,6,11),(4838,6,12),(2634,7,7),(4478,7,8),(4244,7,9),(4859,7,10),(4576,7,11),(4889,7,12),(2624,8,8),(4724,8,9),(4901,8,10),(4828,8,11),(4006,8,12),(2436,9,9),(4636,9,10),(5487,9,11),(5080,9,12),(0x395525,9,45),(50987,9,56),(2429,10,10),(4567,10,11),(4381,10,12),(0x1915ed,10,47),(2126,11,11),(4712,11,12),(0xbbf3b,11,57),(3010,12,12),(0x1098ba,14,35),(0x20695f,14,47),(0x12f3d7,15,35),(88896,15,47),(0x96044,15,48),(0x13f3ea,17,35),(0x59c01,18,48),(0x9b14e,20,45),(37461,20,54),(0xb1bd1,20,57),(0x40fa7,21,48),(0x3ea40,22,45),(0x2b044,22,48),(0x332f1,22,56),(0x1ef22,23,48),(0xc964c,25,35),(0x151937,26,35),(131,29,30),(0xeb365,29,32),(0x1b229,29,33),(0x1d3b9,29,43),(0xe312e,29,49),(0x4acc3,29,50),(0xc9a3f,29,52),(0x20bbbc,29,54),(63730,30,35),(0x1ea04,31,48),(0x244e8e,32,46),(0x43908,32,47),(0x3f536,32,58),(0xe2b2b,33,35),(0xcc3c7,33,46),(0xe97e6,33,48),(0x4da94,33,58),(39265,34,44),(0xd8bd5,34,57),(0x1c1d3,35,38),(0x2db11,35,43),(0xfa7df,35,54),(0x1f3aa,35,56),(0x2db35a,39,46),(14591,41,48),(50209,43,44),(0x2c41a,43,46),(80031,43,47),(18134,43,58),(0xe4b5e,44,44),(0x472bb,44,55),(0x8487f,44,57),(80715,45,45),(0x224c72,45,46),(0x29053,45,53),(0x18f6d,45,56),(0x1866ca,45,57),(0x1c598f,45,58),(0xd7e35,46,49),(0x3d6b51,46,52),(0x385b83,46,54),(0x340605,47,47),(0x51ac7,47,54),(0xa041c,52,58),(0x9fa98,53,57),(0x3ed56,54,55),(0x64eae,54,56),(70165,56,56),(0x7427f,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(743,![11,4,40,0,-23,-7,7,-23,-7,34,-15,13,28]),(966,![8,1,10,0,-5,-2,-13,-5,-2,-34,7,40,3]),(1254,![27,-40,-13,0,16,-25,0,16,-25,-6,-6,-6,33])]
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
theorem conclusion : AffineWireTree.Solves t5930 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5930

namespace W113Vega13.C08.N5934
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5934
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5934.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x12bf1c726579bbeba6b27b8,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x724ae20081456f1c41cfe4,0x1000120101100,[.raw 2 0x1fdf75f 33 0x12e02323602c534323102c530102b012601961e018c1d0a1c0a1b01a00d068717]⟩,⟨2,0x56354f3965978b5acfabcc,0x1000110201100,[.raw 2 0x1fd7f5f 33 0x12e0232380196361930062b049c2332200a1e019e1d1e1c50151413140e03ef19]⟩,⟨2,0x11460a6a56cc9c786e5b26a,0x1001010111002,[.raw 2 0x1f7757f 35 0x323b4b3a193632307d2e192c062b01283223141d0a190a1432037d1b01380135013306]⟩,⟨2,0x8b4e5722f9f039ee035898,0x1000200111100,[.raw 2 0x1fff55f 34 0x12f02323a193501963001af2e322d012b01290a1e5a1d1e1b1e191e100a0d01fa1b]⟩,⟨2,0x28d80f05960639647c0ea6,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12f02323a323819354b30322d012b012932230a1e1e190a106417]⟩,⟨2,0xa1390bdc8584e8c5fc8ce6,0x1000100121100,[.raw 2 0x1fdf75f 33 0x12f02323602c534323102c530102b012601961e018c1d0a1c0a1b01a00d068717]⟩,⟨2,0x831232b46d1a4d7ca6b626,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f0214381434143114300f2d052c012b081e021b120e4115]⟩,⟨2,0x837941550c27baad2c257e,0x1101021010011,[.raw 2 0x177ddf5 8 0x133020b04013702]⟩,⟨2,0x60458ccf75ee3ef9cc71aa,0x1000210101110,[.raw 2 0x1ff7757 34 0x1380133012e06193b323a7d351930642d062b04280726781d0a1c0a16141403c219]⟩,⟨2,0x3fa706d0268a0b98d284b8,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xa1adcbbc6fdc2fb7fef638,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x133020137020b04]⟩,⟨2,0x9a2e66b27dd296aa02028,0x1001011020011,[.raw 2 0x1f75ff5 11 0x133021938012b01261907]⟩,⟨2,0x2e3d5f125a5b8719a5a8f0,0x110100121100,[.raw 2 0x35df75f 11 0x1938012b01261907013302]⟩,⟨2,0xa7850b4143d79ab32f5a6e,0x111021010011,[.raw 2 0x357ddf5 33 0x323602c534323102c530102b012601961e018c1d0a1c0a1b01a00d068717012e02]⟩,⟨2,0x1f4da06df9d6bd06c805a2,0x111201010001,[.raw 2 0x357ddfd 34 0x193b323a7d351930642d062b04280726781d0a1c0a16141403c21901380133012e06]⟩,⟨2,0xc81ccf9c60de5b7797ce22,0x1101001011012,[.raw 2 0x177dd77 11 0x13b021937012b012a1907]⟩,⟨2,0x1a7eed94d3f3da5db91cb6,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x4c57b3e0285edc67512f7c,0x1012010101110,[.raw 2 0x1df7757 10 0x13b013a012706012d02]⟩,⟨2,0x33e682dd239aa09a5bb0b2,0x1012010100110,[.raw 2 0x1df77d7 12 0x13a0138013306012d020304]⟩,⟨2,0xf1d5a6a9b67831902793ee,0x110101000211,[.raw 2 0x35ddff5 12 0x13801350133060134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5934.length) := [(0x5cd6428b7eac2309886a70,12,43),(0x363f4abc9fb64b57185e500,13,35),(0x43849cb8e17dae0b33b392a,13,59),(0x5e8152766148d835e2a80,14,59),(0x111b9e8671e3d858322d870,15,46),(0xcfb560f4df7b567677f56c,15,59),(0x1bb560641d355a4c292a8c,16,48),(0xe4966be81cd7e293303c54,17,47),(0x3559377f20fdcd5b1b17d2,18,49),(0x143cf99092b92449af7759e,18,52),(0x1340f2d857cb470504e0302,20,47),(0x1cdbc42cd2323cb7905c748,20,49),(0x3a1bd7228f92ff764a7823a,20,58),(0x1b912a7f2bc255da74ed74,21,52),(0x1a76d1bbf0196f6b8840ed0,21,59),(0xdb93fac349c71504a25fdc,23,44),(0x386d99b840f6e323a673ec,24,29),(0xee3284d21e019d2f6835e4,24,55),(0x113851b7a636ffdd2c6a700,25,44),(0x2e12a105025e9dd1cacaafe,25,45),(0x32864faae2f4cee97facf18,25,49),(0x63d2a18020b8cd53e5598ac,26,35),(0x46625163a9e75a1133ef24e,26,46),(0x34b10e1fd25fe376ed6902c,26,59),(0x2b6c73c930446687908437e,27,46),(0x2eadf06c5db044443f007e4,27,53),(0x33a0e0719ce5195abfcecf8,28,47),(0x1e838e682fb7220a142b23c,29,32),(0x1a5aba0a43717fb92d8547c,29,44),(0x767a89f30bc87b79cda1f22,29,45),(0x60435a2bb0961133fd67b12,29,49),(0x84c16be59632031f5152e8,29,52),(0x63e1e3196386159ead3588,29,55),(0x46c7c45c2f8bed3a5b13a2,29,58),(0x4f024ee5c469c0c626d85c,30,45),(0x3478da156a689466a182e0e,30,48),(0x2c41c982d0214931bc37568,30,53),(0x36f28688178c48239a74a40,31,35),(0x1cf7027e907ac579989d28e,31,56),(0xf5af562b5b752dd7284dc,32,43),(0x2cdd65f637e71f121e8d30e,32,59),(0x27cd63523df925ef772c150,33,35),(0x1c4ec57e34bba2dc9de9dde,33,53),(0x26843ddf61f41421c23c530,33,58),(0x2ca9d6fa32c93730b60ae12,33,59),(0x12ff01c05074272f488b2c0,35,38),(0xbec467521cc841897d728c,35,41),(0xc618d94934862626ad1378,35,42),(0x522dd24099c7d8d705b428,35,43),(0x59cf3e54bb0a958b1fb7f1,38,46),(0x1bd5b972ff0ebcb59a5210,38,47),(0xa8093502f35e571155fab,38,53),(0x19627f0e29aa7b99625481,38,55),(0x30c85820377120d24393c8,38,58),(0x61655691dcfb91dde1152,40,43),(0x6272066181e178174143c5,40,48),(0x3192afdcd6fe1cd790c35,40,49),(0x976ee41f18976d5cdee37,40,56),(0x5904b55b72eee6578b58,40,59),(0x2b51b5225128af34764504,41,46),(0x30951ca07d549ca5a07394,41,56),(0x1f4180d51649469b74e396,42,45),(0x49a6b98089d3bac662ec92,42,49),(0xd081dcd85111bda5933e2,42,56),(0xb2cbf5779d95d24735d7c,42,57),(0x4c2fd5c2c4a3d8aa211892,43,53),(0x1f5463a4d9cefc600e9406,43,56),(0x520b57384627547ef3a6b1,43,58),(0x2e1ef55634e7a4b549a2a4,43,59),(0x3bfb4e8995d41bb10756fb6,44,44),(0x29757a75e7a7b3be96fcfa9,52,53)]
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
theorem conclusion : AffineWireTree.Solves t5934 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5934

namespace W113Vega13.C08.N5936
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5936
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5936.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5e8a13516155b0,0x100100111200,[.raw 2 0x37df57f 8 0x13c020131020c04]⟩,⟨2,0x16f95ffc3d64228,0x100100121100,[.raw 2 0x37df75f 8 0x13c020133020a04]⟩,⟨2,0x701a4ecc3e6230,0x1000200111100,[.raw 2 0x1fff55f 27 0x12f02193b19330196307d2e192d012a04293c1d281b0a10029315]⟩,⟨2,0xa1dfaa1ca799d4,0x1000100211100,[.raw 2 0x1fdfd5f 38 0x12f0203a93b01e13608b33001c82c112b2b2a09290dd6235a1e01aa1d0a1c0a1b5a190dd61b]⟩,⟨2,0x90c9ac96e9043a,0x1000120110100,[.raw 2 0x1fdf5df 33 0x1963b02c53901af3403db2e01962d0d2b012907260a1f3c1e780d058a17013002]⟩,⟨2,0x88ae7bf3fb682,0x1002100110100,[.raw 2 0x1fdf5df 15 0x13a0139012f012d0209020b013002]⟩,⟨2,0xefdee479569d0c,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x4e0c9a52464658,0x10210100100,[.raw 2 0x3df77df 14 0x13b0201380133012d020c02030a]⟩,⟨2,0x1e3d6a84dfe010,0x10210101100,[.raw 2 0x3df775f 12 0x1370201380133012d020c08]⟩,⟨2,0x2de32f2cf69004,0x1000210101110,[.raw 2 0x1ff7757 28 0x1380133012e06193a4b354b2d032b032805265a1d1416320302ac13]⟩,⟨2,0x385f78da64c27e,0x1012010101110,[.raw 2 0x1df7757 12 0x13a01380133020308012d02]⟩,⟨2,0x17bd7c1028c578,0x10210100110,[.raw 2 0x3df77d7 14 0x13b0138013306012d020c020306]⟩,⟨2,0xb469bccfe980f2,0x1012010100110,[.raw 2 0x1df77d7 12 0x13a0138013306012d020304]⟩,⟨2,0x512f0352247410,0x111201010001,[.raw 2 0x357ddfd 28 0x193a4b354b2d032b032805265a1d1416320302ac1301380133012e06]⟩,⟨2,0x174dda9f5d4e98,0x1001011010021,[.raw 2 0x1f75dfd 6 0x13302013802]⟩,⟨2,0x5018ab4be91e20,0x1001010110012,[.raw 2 0x1f775f7 10 0x1330222040135020304]⟩,⟨2,0x7bdb4bf298b58,0x1001011021011,[.raw 2 0x1f75f75 25 0x1330203040f3c0a3b053a053805350a2f0a23041d060d1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5936.length) := [(0x3a12e46903bc0,3,38),(0x47021d4aba97e4,3,42),(0x618063f8b69620,14,14),(0x52e8b8bb07ce4d0,14,35),(0x137fa6a7bf3b718,14,45),(0x45076891593f30,14,53),(0x19b1dbf1646d4c8,14,56),(0xb2bd8d3cf25b90,15,47),(0x9e3c6748e67870,16,60),(0x1e85c3ddf41b280,17,45),(0x388fb0e2f0b79d4,17,46),(0x27a4a28b0cf94ec,17,56),(0x186ef4ab004bf88,18,35),(0xdea3a4209ed0da,18,47),(0x199153e07179a7c,18,49),(0x151e1e4d2fdea80,18,60),(0x4895bc7c3bf788,19,45),(0x2680ab7597344ae,19,47),(0x1611633c2077380,19,49),(0x9f5ee05445ed30,20,44),(0xd46dc524c58d80,21,46),(0x9cf3854bd0e1f0,21,49),(0x12d0bdc53b98f48,22,45),(0x1d88b9f746ddcdc,22,49),(0x5cd8f80b08b5ea0,23,35),(0x252db62edf0d720,24,35),(0xe491ed0b8bf424,24,46),(0x2d770baf82ca08,24,56),(0x4cb87d945dd7f0,25,25),(0x8eec2137503210,25,29),(0x1d1f32684de5be0,25,44),(0x15770d509ae72a0,25,46),(0x13b81670d6da2a4,25,49),(0x31c806ba4f810d8,26,46),(0x164afadc74d640,26,47),(0x12bc46148f4f034,26,56),(0x235e689ffdd2d84,27,46),(0x171d4d31fc37104,27,48),(0x9c8be9a3a4d728,28,47),(0x54ed1301c65ed8,29,29),(0x526644e5d97050,29,43),(0x5ddeae9504fa2d8,29,44),(0x7d124ac579b4dc,29,49),(0xb72666a81bf5f2,29,55),(0x2a2266f7f51a3f6,29,59),(0x38ac3e5befe2860,30,46),(0xf40cbecf0b18c,31,46),(0x670da704952b10,31,48),(0x18d6792cc84d0dc,33,56),(0x82b51ea1ba117c,35,38),(0xd707030947844,35,40),(0xc670e4026cee54,35,43),(0x7166a8a33da9a4,38,46),(0x25202fe8964296,38,48),(0x108eb2dd14b88,40,43),(0x6f08fe1ce11087,40,47),(0x6249bab5241bc2,40,48),(0x3b7e0b4d134bc6,40,51),(0x303c5c85e437fe,42,46),(0x3b192bb9a3f2f,42,48),(0xf2de6aae9b3b02,43,46),(0x1a36591554c5b2,43,48),(0xfefe33ba097b8,43,54),(0x1c65e7007da8d4a,44,49),(0x18e6d30d2aed0f8,44,55),(0x55a1d7f422cfc52,45,45),(0x10aad8cb357c4f4,45,53),(0x363ff79f079a4de,49,53),(0x8083c61f4a6fe26,49,56),(0x23affb63e0deef0,53,60),(0x1b2263d6cda1933,55,55),(0x4dc02ed424f1d85,59,59)]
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
theorem conclusion : AffineWireTree.Solves t5936 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5936

namespace W113Vega13.C08.N5937
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5937
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5937.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x48dd92b1cc814ab78128,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f02013c0136013506]⟩,⟨2,0x1428c642ecc601887d0a,0x1000100121100,[.raw 2 0x1fdf75f 33 0x12f02323602c534323102c530102b012601961e018c1d0a1c0a1b01a00d068717]⟩,⟨2,0xd26f76551f99fa7eace,0x102100111100,[.raw 2 0x37df55f 12 0x1380134012d020308013c02]⟩,⟨2,0x292dc4f325db22764b8e,0x1000100211100,[.raw 2 0x1fdfd5f 38 0x12f0203a93b01e13608b33001c82c112b2b2a09290dd6235a1e01aa1d0a1c0a1b5a190dd61b]⟩,⟨2,0x2bcd63d75a8a991093d6,0x120100111100,[.raw 2 0x37df55f 11 0x1938012b01261907013c02]⟩,⟨2,0x908b9bfbdc38526c172,0x1020100110100,[.raw 2 0x1fdf5df 23 0x53c0a3b053a053805351e2f0a23041d060d1413013002]⟩,⟨2,0x2334736928881bb82680,0x1001010110002,[.raw 2 0x1f775ff 46 0x6b93c09b03a06eb36193008fe2e08e52d532b012a0c2803f42308fe2201fa190a1214da1b013801350133020308]⟩,⟨2,0x2fc112d1b7fb6a3f70a8,0x1001010210001,[.raw 2 0x1f77dfd 42 0x6b93c09b03a06eb36193008fe2e08e52d532b012a0c2803f42308fe2201fa190a1214da1b0138020604]⟩,⟨2,0x780b18a7ce469a54e28,0x102100110100,[.raw 2 0x37df5df 12 0x1380134012d06013c020304]⟩,⟨2,0x9094c055042150c41a2,0x1002100110100,[.raw 2 0x1fdf5df 15 0x13a0139012f012d0209020b013002]⟩,⟨2,0x2a8565a34562c319d614,0x1021011000011,[.raw 2 0x1f75ff5 11 0x13c021938012b01261907]⟩,⟨2,0x38bb6b639b20c0ad980c,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x2ff7ab8732d3a342154,0x1101021010011,[.raw 2 0x177ddf5 10 0x1360135013306013702]⟩,⟨2,0x6fb0424b92c499bc144,0x10210100100,[.raw 2 0x3df77df 14 0x13b0201380133012d020c02030a]⟩,⟨2,0x3fb2ebadf8f3d46e6c0,0x111201010001,[.raw 2 0x357ddfd 28 0x193a4b354b2d032b032805265a1d1416320302ac1301380133012e06]⟩,⟨2,0xaa3f7c40ccbd658bba0,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x13f128204c6df6c1450,0x111001210011,[.raw 2 0x357ddf5 33 0x32380196361930062b049c2332200a1e019e1d1e1c50151413140e03ef19012e02]⟩,⟨2,0xc77e4619e4e81eb2750,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x1330201370136013506]⟩,⟨2,0x6fc1e5b0197f82b2394,0x10210100110,[.raw 2 0x3df77d7 14 0x13b0138013306012d020c020306]⟩,⟨2,0xcaa7972d4078be8d4d8,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xf2f3ffaee1ce180db20,0x1012010100110,[.raw 2 0x1df77d7 19 0x13c023a0139013801360131030d012d020304]⟩,⟨2,0x4b4c5bed47c8a0f799b4,0x1010010200111,[.raw 2 0x1df7fd5 25 0x3c3c143b14392838282e052b502312151a10100e7d15012c02]⟩,⟨2,0x1a388addc65fc9c61290,0x110101000112,[.raw 2 0x35ddfd7 43 0x138013501330603a93c03903a03a93601e13004f12e03902c332b0128322314185a165a1203900308cc1b]⟩,⟨2,0x10c4538b99e5b82e1404,0x110101001112,[.raw 2 0x35ddf57 46 0x1380135013302030806b93c09b03a06eb36193008fe2e08e52d532b012a0c2803f42308fe2201fa190a1214da1b]⟩,⟨2,0x4f137179dd10aac5932,0x110101000211,[.raw 2 0x35ddff5 12 0x13801350133060134020304]⟩,⟨2,0xc701bac5732fe29bfe,0x110101001211,[.raw 2 0x35ddf75 12 0x13801350133020308013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5937.length) := [(0x634eba4289f67c66232,3,40),(0x2b21dceae173e661b66,3,41),(0x17085471ea87046aed4c,3,42),(0x928aff3526087bbe22a,13,48),(0x5a8a31414cb865b12e54,14,14),(0x198e78ab91e910946248,14,22),(0xe566659a7d9d14c004,14,43),(0x11c74171b3215b94eace,14,48),(0x4689b7cf29a1b2474030,14,54),(0x874865a6a8ffa1babdca,14,60),(0x1315c7d8f4d64182d61c,16,43),(0x358830347e82db593158,16,54),(0x6f59fbdef59d339f5988,17,45),(0x616ebbd54aad2250250,18,43),(0x1cb5a64877735913ffba,18,47),(0x856452b529767b03ae50,18,51),(0xa921fc00b8caea0b64a0,18,52),(0x20cc05b52f177a54d734,19,57),(0x18c6a90241c51892c9b8,20,49),(0x35544159aedb5281b04,22,43),(0x77aefe671d9681cbea0,22,49),(0x4d064a729fe448e30300,24,35),(0x2d11bebb3a2b2a488d64,24,44),(0x326bd0c406541b165a28,24,45),(0x46c2639721944e0e1156,24,56),(0x6b871da3b56ca3a970d0,25,52),(0x1dfbfe30c549c27dce30,25,58),(0xc25d461d0ddae092600c,26,46),(0x116fa7080ffb993891ffc,26,56),(0xd6d481749c80bcd9dd54,26,60),(0x49ea420fc3d238d4b814,27,46),(0x2ba1b4c809576ef4bf5a,27,56),(0x943b241e3264a76963b0,28,51),(0x22adf65eb0a7b7927464,29,29),(0x4f4cc2ff0fc357d91fd8,29,32),(0x1598ca5dc87598b4154,29,43),(0xbefd3e2431912b20977c,29,49),(0x55e9fead9e0e252b1d40,29,59),(0x3ecd6963531783bceb9a,31,46),(0x77116af9db269d7ea6d0,31,56),(0x68b6748f0999817fc7a8,32,44),(0xa37a49bbce0f2438bd8,32,47),(0x3fb3c8f6e8b02a5345d2,33,46),(0xec1fe76247408440ab3e,33,56),(0x1329006e87da689f1120,34,43),(0x1a4bb1185dd880019358,35,38),(0x1d4eec26cb99466a1678,35,41),(0x526a7f7f662e9cba788,38,45),(0x3622f70b57e81f43b448,38,46),(0x44e8ec0219138d8accf,38,48),(0x298b17f7fb5c7e4fb308,38,56),(0xcecc01c24c9c08b2e6,40,43),(0x13f3b8aa8522aa5caf41,40,48),(0x1f15b0e56225cf2b6de,41,47),(0x2c9ac676c4387bf900,42,43),(0x190dafd34580fde4b020,42,46),(0x1bbc1d0cf0c9ab71b34b,42,56),(0x115ec7addb36f52f28f,43,43),(0x51853cccfbbb142bcb3,43,48),(0x12eb82e24d0c2cb90b2,43,56),(0x105d54f86741cd11f70c,43,60),(0x9607c84aaccd28df70b1,44,44),(0x15962af1ed2551c3955b1,45,45),(0xd0b727b0bf90cbe6bf37,49,60),(0x477ec645d8d4dbfaf8d8,54,54),(0x1240d013a9ca47af2e9d6,59,59)]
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
theorem conclusion : AffineWireTree.Solves t5937 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5937

namespace W113Vega13.C08.N5938
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5938
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5938.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x665980d864da748,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x12cf5c5b72837930,0x111021010011,[.raw 2 0x357ddf5 33 0x323602c534323102c530102b012601961e018c1d0a1c0a1b01a00d068717012e02]⟩,⟨2,0xff54f60268a8200,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x12f0205370530052e052d1423041d02190210020e0a13]⟩,⟨2,0x36bfc733d4b57470,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f0214381434143114300f2d052c012b081e021b120e4115]⟩,⟨2,0x291fc02d3d5d4574,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0xe65f332f7964a74,0x10210101100,[.raw 2 0x3df775f 10 0x13702012d020c020106]⟩,⟨2,0x171f30b9aac68cac,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x67d5ece3b1bc578,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04013102]⟩,⟨2,0x26e36dbef07353c8,0x1001010120100,[.raw 2 0x1f777df 8 0x13402013a020a04]⟩,⟨2,0xaba0117f66efd4,0x1101021010011,[.raw 2 0x177ddf5 21 0xa3a05360534052e052d0219040e040d1411013702]⟩,⟨2,0xc48e4aba32d4fc8,0x111201010001,[.raw 2 0x357ddfd 10 0x12d020a04012e020104]⟩,⟨2,0x4563cd42880e0e4,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x6bf433ae5897cc4,0x111011200011,[.raw 2 0x3575ff5 23 0x5370530052e052d1423041d02190210020e0a13012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5938.length) := [(0x2e83a5a2b1d5a5b0,3,14),(0x1c3349d427fbb424,3,40),(0x11599ee0054719a88,12,58),(0x306b8fba2b358ea8,13,47),(0x28477f95206487b0,14,14),(0x104c0c996726fe710,14,35),(0x1dedaef6e4f29dfc,14,51),(0x147fc5893610813c,14,53),(0xcb00d02a00e2844,14,58),(0x2bb0f013eaf4d4d4,15,46),(0xf872f62b6e1c358,16,48),(0x207b008319ad06a0,17,47),(0xe33df02ed4ee790,17,51),(0xbc4154aaf2c9ac8,17,58),(0x7839efa40a7ce994,18,47),(0x668dba9fd5159400,18,48),(0x2a39b15dc938b210,18,49),(0x3f9e91c04b78294c,18,52),(0x29c15d762747ec7c,18,58),(0xf52acdac6b1719d8,19,35),(0x438e2769c43c3cd8,19,47),(0x6ef25b4e2c7c40c,19,49),(0x986722c244d0095c,20,49),(0x6eab219871bc94a,20,56),(0x27719c22ae968b00,20,58),(0x2743e6daa4fc3778,21,48),(0x1561039970f8f5c4,21,49),(0x47ddb8845eb041c,21,53),(0xc984b15cf5d4dbc,21,58),(0x266c821b8d9d9dc,22,53),(0x26c3decb3ecaa684,22,58),(0x2d8114c0c2911f90,23,35),(0x11579f8f38e6ffe40,24,35),(0x6479d94ffbb5fa88,24,46),(0xaac3fbc517472b0,25,45),(0x1561039970f8f5c4,25,56),(0x28cc5e6355504360,26,35),(0x122d9b0342b139d60,27,46),(0x3b80fb327a3706b8,28,45),(0x20d35b0315aebb0,29,32),(0x5f1c4a48548a548c,29,44),(0xe7e82dfa4b315dc8,29,45),(0x459c12a0ad801fb4,29,49),(0xe900c4c712e43a8,29,52),(0x8546bde356d4829e,29,56),(0x19206a453923b5c8,30,48),(0xe33df02ed4ee790,30,56),(0xfec3d2703e01f8f8,31,35),(0x2188dd665eafeadc,32,46),(0x89be5e1428bba0c,32,48),(0x1d6691a24877e598,32,58),(0x2f0862b500c9a5c8,33,35),(0xd041ec4e1623c68,33,48),(0x1eae2880d2484e9c,35,38),(0x345e4a3bd6d0d64,35,41),(0x1a57b8ead9b8b39c,35,42),(0x135f809ba5a4d2bc,35,43),(0x4c3d08c411a23b4,38,46),(0x2ede5ea320a68a,40,43),(0x7cc5553d71a7b2,40,47),(0x777877eb0a0b51,40,56),(0x106e5a2dea4ef11,41,56),(0x1cfbbf21ddc8f4,42,47),(0x81787b018b11f60,42,48),(0x2948e163041b98,42,56),(0xb920ccf00cbfec,43,44),(0x2cbe9980a491b0a,43,45),(0x1c5b7485f8c59d8,43,46),(0xd679a65f224b30,43,47),(0x12143403713ebe0c,44,44),(0x996daa532837f0f0,45,45),(0x17d7a038b39ac63b6,45,49),(0x197b1cf06c4739a1c,46,52),(0x17be5b7cc7a8def8,46,55),(0x3f71676e0c087761,46,56),(0x64c353d38fc9ce38,53,53),(0x83a0ca4d13c1eb44,53,56),(0x1b42e7bdda9e103c,53,58),(0x7f70fa297bdfc1f1,56,58)]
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
theorem conclusion : AffineWireTree.Solves t5938 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5938

namespace W113Vega13.C08.N5939
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5939
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5939.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,25519,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f0214381434143114300f2d052c012b081e021b120e4115]⟩,⟨2,0x195e5,0x1000100121100,[.raw 2 0x1fdf75f 33 0x12f02323602c534323102c530102b012601961e018c1d0a1c0a1b01a00d068717]⟩,⟨2,0x62ae5,0x1000100211100,[.raw 2 0x1fdfd5f 19 0x12f020a390a3805350534021d061902100a0f]⟩,⟨2,1270,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04013102]⟩,⟨2,61748,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x2c1ad,0x10210101100,[.raw 2 0x3df775f 12 0x1370201380133012d020c08]⟩,⟨2,53811,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,62053,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,17262,0x111021010011,[.raw 2 0x357ddf5 33 0x323602c534323102c530102b012601961e018c1d0a1c0a1b01a00d068717012e02]⟩,⟨2,9705,0x1101021010011,[.raw 2 0x177ddf5 8 0x133020b04013702]⟩,⟨2,79873,0x1001010111002,[.raw 2 0x1f7757f 16 0x1390133012f02220801380135013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5939.length) := [(1969,0,0),(2709,0,1),(4169,0,2),(2775,0,3),(1924,0,4),(2417,0,5),(3109,0,6),(1891,0,7),(2387,0,8),(3004,0,9),(2420,0,10),(2835,0,11),(3250,0,12),(1370,1,1),(2730,1,2),(2762,1,3),(2723,1,4),(2784,1,5),(2744,1,6),(2742,1,7),(2764,1,8),(2763,1,9),(2733,1,10),(2736,1,11),(2763,1,12),(2726,2,2),(2750,2,3),(1312,2,4),(2415,2,5),(3653,2,6),(998,2,7),(2410,2,8),(4121,2,9),(1881,2,10),(2895,2,11),(3527,2,12),(0x519f2b,2,35),(1354,3,3),(2794,3,4),(2700,3,5),(2739,3,6),(2714,3,7),(2759,3,8),(2731,3,9),(2727,3,10),(2721,3,11),(2717,3,12),(85822,3,41),(0x52c31,3,45),(0xe3dfe,3,54),(1709,4,4),(2896,4,5),(2191,4,6),(3853,4,7),(2901,4,8),(1918,4,9),(3275,4,10),(2647,4,11),(2364,4,12),(1424,5,5),(2709,5,6),(2956,5,7),(2879,5,8),(2739,5,9),(2815,5,10),(2683,5,11),(2567,5,12),(1556,6,6),(2256,6,7),(2702,6,8),(3377,6,9),(2404,6,10),(2728,6,11),(2921,6,12),(29632,6,43),(0x41993,6,45),(0x27fc1,6,54),(1754,7,7),(2994,7,8),(1995,7,9),(3199,7,10),(2784,7,11),(2193,7,12),(1429,8,8),(2741,8,9),(2790,8,10),(2688,8,11),(2549,8,12),(2029,9,9),(2142,9,10),(2721,9,11),(3024,9,12),(1522,10,10),(2742,10,11),(2560,10,12),(1350,11,11),(2827,11,12),(5790,11,57),(1555,12,12),(0x1a3ac,12,43),(0x157bd8,12,45),(0xf7ccf,12,49),(0x18c57,12,50),(0x6ae2f,12,51),(0x46859,13,57),(0x2e7d9,15,47),(0x40f60,17,47),(0x3aec5,17,57),(68033,18,47),(0x5d6e8,19,35),(0x2a418,19,47),(0x2a3b7,19,56),(29897,20,51),(0xb3b46,21,51),(9343,22,32),(0x2a2fd,22,51),(0x290e5,23,57),(0x11ae93,24,56),(0x46d56,25,33),(8718,25,43),(0x40b23,25,44),(0xd23fd,25,45),(0x62aa7,25,50),(0x939a0,25,52),(0x8649c,25,54),(0x43fca,25,56),(0x62b5b,25,57),(0x44000,26,47),(0xd7b40,26,57),(0x60a24,27,56),(0x6d551,27,57),(0x246fa,28,51),(0x21788,29,33),(36273,29,43),(0xa7f5c,29,44),(0xd1ab8,29,45),(0x187719,29,49),(0x3e5ce,29,50),(0xb87af,29,52),(0x6fbb4,29,54),(5846,31,48),(0xc9f59,31,56),(0x9d2e8,32,48),(0x6e1d5,33,46),(0x2703d,33,57),(7975,35,40),(0x1acd7,35,42),(0x8fa61,35,54),(0x1c0c8,37,47),(62697,38,57),(23665,41,56),(0x280ac,43,46),(3682,43,56),(50751,43,57),(0x3fd43d,44,46),(0xa3be8,44,53),(45538,45,46),(0x1181e9,45,53),(0x51080,45,56),(0x4e93f4,46,49),(28625,46,50),(0x2b304c,46,52),(0xfe638,47,54),(0x52367,51,56),(0x94a83,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(466,![8,0,40,0,-23,1,20,-24,1,39,-18,0,5]),(640,![2,0,-20,0,36,3,11,-40,3,12,-1,21,-17]),(704,![38,0,40,0,-22,-10,7,-24,-10,-2,-8,1,15]),(4731,![8,0,-10,0,35,-4,7,-40,-4,6,8,13,-14]),(54865,![2,0,-2,0,0,0,-2,0,0,-2,-3,4,2]),(1468,![8,0,40,0,-20,-15,3,-20,-15,18,1,14,35])]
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
theorem conclusion : AffineWireTree.Solves t5939 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5939

namespace W113Vega13.C08.N5942
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5942
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5942.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x46fca37cb941f9ff1f9f70c8,0x1101001010012,[.raw 2 0x177ddf7 34 0x1380219367d3532344b3001af2e082b032801af2732220a1e1e1c0a1b281602ac1b]⟩,⟨2,0xd685b3f8713fb76205da498,0x111021010011,[.raw 2 0x357ddf5 31 0x4f13404f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15012e02]⟩,⟨2,0x3379490f1c4d54e3ea01db0a,0x111201010001,[.raw 2 0x357ddfd 12 0x12d020a040138012e012706]⟩,⟨2,0x4b8ad1d028795d6d00dc818,0x1000100211100,[.raw 2 0x1fdfd5f 19 0x12f02053705300a2e1e23061d021b02100a0f]⟩,⟨2,0xa5443498d5d5d8d945054d8,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f0204f13404f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15]⟩,⟨2,0x37871bc1112f83ff79a2544e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020131020b04]⟩,⟨2,0x47f44fd7d3452c521af7188,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2e7aeca50fb7f2a4adaefa64,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x137020127020b04]⟩,⟨2,0x20c72c2255dae9cdaa64da84,0x101201010001,[.raw 2 0x377ddfd 21 0x12d02053605300a2f0527021902140410020d0f11]⟩,⟨2,0x1b107370a44e42d967437922,0x1001010111002,[.raw 2 0x1f7757f 16 0x1370130012f02220801380135012706]⟩,⟨2,0x11ce859ea873feca9d8bd6d4,0x1001010110002,[.raw 2 0x1f775ff 16 0x137022204013801350130012f01270a]⟩,⟨2,0x604453e8852561574e822f2,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x251dc42eb17a5a434fd208e,0x1000210101110,[.raw 2 0x1ff7757 12 0x138012e012706012d020a04]⟩,⟨2,0x771fa34b6035c174e27308,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xbab0d5f05df36ab858151ae,0x1010210101110,[.raw 2 0x1df7757 21 0x53605300a2f0527021902140410020d0f11012d02]⟩,⟨2,0x679bb8c76cfce4b8cf0d44e,0x10110101102,[.raw 2 0x3dd775f 34 0x19367d3532344b3001af2e082b032801af2732220a1e1e1c0a1b281602ac1b013802]⟩,⟨2,0xb26c35b1a813b2de40cc5f4,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013802]⟩,⟨2,0x111d6cd7275b4173b8750d48,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩,⟨2,0x10c2604ad23f9656a61ae8b6,0x110101001112,[.raw 2 0x35ddf57 16 0x13801350130012f01270a0137022204]⟩,⟨2,0x2881152348e438abf2ecfece,0x1010010101112,[.raw 2 0x1df7757 27 0x537193614331930192f012b3223022102190c1616103717012d02]⟩,⟨2,0xad08651d94d79bf0ba488aa,0x111011001012,[.raw 2 0x3575f77 11 0x13002192f012b012a1907]⟩,⟨2,0x7007dfa00e844585b13355c,0x111021001011,[.raw 2 0x357df75 8 0x130020134022404]⟩,⟨2,0x116df073132bb20a8bf9158c,0x110101000211,[.raw 2 0x35ddff5 14 0x138013501270601340130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5942.length) := [(0x2ae3870b6a65803229dcadc4,3,38),(0x2efc87fbbc93271d26cec8ae,13,56),(0x7e07ab607817e3642529480,14,56),(0x90afe5745ff294b9b4720fc,15,46),(0x5cf5d94a1f6fe5495b5df4c8,16,16),(0x31c6a1fd1ab5763ce8dee1c8,16,30),(0x7fa15876e0c6bd5a97b3a1e,16,43),(0x30f0792bcf10fd0205390940,18,32),(0x25669c19b6540670ef87b2b8,18,50),(0x1339edfe05076d3526e8a464,20,24),(0x691980077dbc6e6020f9410,20,25),(0x881f7d2ec8028b1f4e277362,20,54),(0x264da9e6b48f2015ddf8ddbe,21,48),(0x562586281f347f4a05b1a4f8,21,56),(0x24ff0b38b1671a011840624,22,22),(0x4745d8cdda176fbb9b121b0,22,32),(0x5fc9dd5c812e8cd8f5c026,22,43),(0x6ba6d76c374ca7f3dec500e,22,47),(0x9721f85b2a36513c4ffcf284,22,50),(0x5752e30eb2bfed5305746842,22,55),(0x261a9593b3ca6765a8b983b0,23,35),(0x73574a4cf57e61f63cb78800,23,52),(0x434554ccd1db094ea2cf6736,24,44),(0x99b8d61687336a67531128d4,25,44),(0x270abe1e273efd4a7244b8fc,25,52),(0xb90ed42bff46126f41c0f14,26,35),(0x748f66f7fd2c311a61c25180,26,54),(0x16cbd59473dbfde2580c52a4,27,44),(0xac48713a2d6b06cc6de5fbae,27,54),(0x25cffa4080e188c82470eec0,28,54),(0x4117370525bf7e470fba3fa8,29,44),(0xbff38a2f6b04d2c56b89de70,29,45),(0x8aa41a6f29c14616f659b0e0,29,54),(0xac980e9b89221265168a3d9c,29,55),(0x1512f778df7cd72f89078d3c,30,45),(0x280edcf86e5e3cd09a4ba8b8,30,53),(0xbd18022178e60bccffa4ad50,31,35),(0x5091c7eb6f6cd28665195494,31,48),(0x69edfe36ce3da4c1c4a9bf46,31,53),(0x193654c5763fa9a36266d400,33,48),(0xc4b9a3893b81a824b0a0506,34,43),(0x1610f2c57c1f3884f8352304,35,38),(0xa663566da902c8e6447e564,35,40),(0x245c57dbc4893b04c2e31bca,35,42),(0x22a3abc010a7436c50c20206,35,43),(0x720989369026cde6efebb77,38,39),(0x8cad5dfa4c6d985df0baaf,38,43),(0x730c39e14fa7396d2a21f18,38,44),(0xd67b1b2592d6fbecc553683,38,46),(0x16ed42487e7f955dcbda7c67,38,47),(0xe9c41148f3a4e0adf737d21,38,54),(0x4cc5b27bd7343e8a9d69b1,39,40),(0x16120eb6c84dd566253e8bc,40,43),(0x1b4b0bd60c74bdad7f489528,40,48),(0x1e10a6833859c518da66a0b,40,49),(0x94eaca01bbd790239ab9aa,41,44),(0x740e2df6bae8c18f0ba71b0,41,45),(0x845b34fcb6eeac3d8f843ca,41,46),(0x54c8075e6a98368ffeda04e,41,52),(0x2ab94bfbd2578712f348dbd,41,54),(0x1655aa00c592dba5e32d92d,42,44),(0x11b896ac4cf9ec8ebf98655,42,46),(0x6923b5cb1f57ee5d94e6b3a,42,52),(0x11abfd09279a64946ab2852,42,54),(0xa895ce032cc4b7418e9f186,43,46),(0x2a3469c2224525ad472e23b1,43,47),(0xd9b2bf95077258ed4e24b40,43,48),(0x155bb96244d522284ca768e4,43,53),(0x1f110a4905804ce33bbf0021,43,56)]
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
theorem conclusion : AffineWireTree.Solves t5942 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5942

namespace W113Vega13.C08.N5943
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5943
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5943.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x8d6f3c9,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020131020b04]⟩,⟨2,0x507ce1e,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f0204f13404f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15]⟩,⟨2,0x65c1ac2,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x12f0205380530052e052d1423041d02190210020e0a13]⟩,⟨2,0x38248cb,0x111201010001,[.raw 2 0x357ddfd 10 0x12d020a04012e020104]⟩,⟨2,0x1378ad2,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013802]⟩,⟨2,0x7ae25b3,0x1000120110100,[.raw 2 0x1fdf5df 8 0x134022404013002]⟩,⟨2,0x5e83dbf,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x8c18445,0x10210101100,[.raw 2 0x3df775f 10 0x13802012d020c020106]⟩,⟨2,0x2e894d9,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x27478e,0x1010210101110,[.raw 2 0x1df7757 21 0x53605300a2f0527021902140410020d0f11012d02]⟩,⟨2,0xa7f68c,0x111011200011,[.raw 2 0x3575ff5 23 0x5380530052e052d1423041d02190210020e0a13012f02]⟩,⟨2,0xc25c0b,0x1010010101112,[.raw 2 0x1df7757 27 0x537193614331930192f012b3223022102190c1616103717012d02]⟩,⟨2,0x8c929c,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩,⟨2,0x7477069,0x1001010110002,[.raw 2 0x1f775ff 14 0x13702220401350130012f020108]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5943.length) := [(0x49fa6,0,0),(0x9440a,0,1),(0x93e1a,0,2),(0x943db,0,3),(0x946da,0,4),(0x946a9,0,5),(0x94301,0,6),(0x94822,0,7),(0x94715,0,8),(0x9416a,0,9),(0x948ce,0,10),(0x93fe0,0,11),(0x93c91,0,12),(0x40fa7e28,1,1),(0x949a0,1,2),(0x94461,1,3),(0x94226,1,4),(0x94428,1,5),(0x947d5,1,6),(0x94140,1,7),(0x94418,1,8),(0x15a140d6,1,9),(0x94260,1,10),(0x940ac,1,11),(0x9463b,1,12),(0x14d6510e,1,20),(0x1f69af06,1,34),(0xaa996775,1,44),(0x8d0174b,1,53),(0x294f201b,1,54),(0x4a003,2,2),(0x94497,2,3),(0x94714,2,4),(0x9466f,2,5),(0x94445,2,6),(0x9479f,2,7),(0x9463a,2,8),(0x9435d,2,9),(0x94836,2,10),(0x93ccc,2,11),(0x93ed2,2,12),(0xa7281521,2,35),(0x30f97441,2,54),(0x4a24a,3,3),(0x943e9,3,4),(0x9449d,3,5),(0x94458,3,6),(0x94485,3,7),(0x9445c,3,8),(0x94450,3,9),(0x94465,3,10),(0x9445c,3,11),(0x9448b,3,12),(0x340f7e6e,3,15),(0x1b044a7b,3,18),(0x23c400d,3,23),(0xb4deaf,3,43),(0x1cd9841b,3,46),(0x9ec85a56,3,55),(0x4a1f3,4,4),(0x9423f,4,5),(0x9462d,4,6),(0x940be,4,7),(0x942a9,4,8),(0x9466c,4,9),(0x9423c,4,10),(0x94b12,4,11),(0x949cd,4,12),(0x4a245,5,5),(0x9447a,5,6),(0x943c8,5,7),(0x9444b,5,8),(0x94545,5,9),(0x942a2,5,10),(0x94340,5,11),(0x94479,5,12),(0x4a2b4,6,6),(0x94353,6,7),(0x9446c,6,8),(0x94501,6,9),(0x9441d,6,10),(0x941e5,6,11),(0x943e0,6,12),(0x4a1b7,7,7),(0x943a4,7,8),(0x9430f,7,9),(0x9428e,7,10),(0x9494e,7,11),(0x94739,7,12),(0x4a21b,8,8),(0x94534,8,9),(0x9429c,8,10),(0x94330,8,11),(0x94451,8,12),(0x4a02c,9,9),(0x94604,9,10),(0x94734,9,11),(0x943ac,9,12),(0x7f495a15,9,45),(0x463e4077,9,54),(0x49fe8,10,10),(0x9491c,10,11),(0x949f3,10,12),(0x49d49,11,11),(0x940c5,11,12),(0x26470e78,11,54),(0x4a189,12,12),(0x473fa41,12,43),(0x120f3ad1b,12,45),(0x252b568f,12,47),(0x7f815eb0,12,52),(0x54121ee5,13,35),(0x1364701e,13,47),(0x3c93e30f,14,35),(0x2ca332d9,14,48),(0x1216451,14,54),(0x18956344,15,35),(0x12496b72,16,47),(0x329dcdb3,17,35),(0x66575a0,18,47),(0xac62c73,19,35),(0xe037f9e,20,48),(0xc5e6450,22,45),(0xf37a9a,22,48),(0x2321473,23,35),(0x331358b0,24,35),(0x359636cd,26,35),(0xa430691,26,47),(0x7388f96,27,48),(0x23d39e93,29,33),(0x1534fe8,29,43),(0x24bcdc6,29,45),(0x84ba781c,29,52),(0x1b75e835,29,55),(0xfc4b737,31,47),(0xc5fa842,31,48),(0xf2ee42b,32,46),(0x5428b585,33,46),(0x30f4a56c,34,44),(0xc486115,34,45),(0x350d4eb8,34,51),(0x514f452,35,43),(0x221a5b2c,35,52),(0x71b279e7,35,55),(0x20a87c4f,39,44),(0x383348,40,48),(0x2458c12,43,44),(0x1fe9648,43,46),(0x2fe7f877,44,44),(0x9e89d88,44,54),(0x1ec0fe11,45,45),(0x2acd5df1,45,54),(0x372d1763,46,48),(0x3edf0092,46,49),(0x1b25144e5,46,52),(0x1db50d80,46,54),(0x8564b41,48,54),(0x1eb8e77,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xe95ca,![16,15,15,0,-14,5,-2,-14,5,-27,-11,40,6]),(0x6f053,![8,2,40,0,-24,-4,21,-30,-4,9,1,16,19]),(0xacc04,![17,-1,21,0,-4,-12,12,-17,-12,40,-20,-12,25]),(5668,![9,30,34,0,-40,20,21,-18,20,2,-25,-1,-17]),(0xcc7b4,![5,-24,-19,0,-20,21,-20,26,21,-35,0,12,-40]),(0x206df5,![18,-1,5,0,28,-30,-6,-10,-30,16,4,-7,40]),(60482,![31,0,37,0,-37,4,11,-17,4,6,-40,35,19]),(0xecda3,![13,-40,-29,0,30,5,21,-21,5,28,-26,13,-25])]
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
theorem conclusion : AffineWireTree.Solves t5943 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5943

namespace W113Vega13.C08.N5944
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5944
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5944.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x21bae,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f0204f13404f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15]⟩,⟨2,0x24a73,0x1000100111200,[.raw 2 0x1fdf57f 25 0x12f0214371434143114300f2d052c012b081e021b120e4115]⟩,⟨2,0x25338,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x12f02053605340a30052e052d1423041d021904100a13]⟩,⟨2,77638,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x33e74,0x1000120110100,[.raw 2 0x1fdf5df 8 0x134022404013002]⟩,⟨2,0x213d4,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,2599,0x111201010001,[.raw 2 0x357ddfd 10 0x12d020a04012e020104]⟩,⟨2,47551,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,67308,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,3535,0x111011000211,[.raw 2 0x3575ff5 25 0x14371434143114300f2d052c012b081e021b120e4115012f02]⟩,⟨2,1963,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩,⟨2,9996,0x1001010110012,[.raw 2 0x1f775f7 12 0x13302220401350130012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5944.length) := [(1859,0,0),(2538,0,1),(2293,0,2),(3078,0,3),(3546,0,4),(3035,0,5),(1997,0,6),(3695,0,7),(3037,0,8),(1943,0,9),(3163,0,10),(3239,0,11),(2309,0,12),(0x4279a,0,54),(1710,1,1),(3863,1,2),(3066,1,3),(2490,1,4),(3003,1,5),(3903,1,6),(2457,1,7),(3011,1,8),(4031,1,9),(2911,1,10),(3023,1,11),(3785,1,12),(0x28d13d,1,55),(1282,2,2),(3015,2,3),(3283,2,4),(3381,2,5),(3900,2,6),(3237,2,7),(3380,2,8),(3191,2,9),(3250,2,10),(1890,2,11),(2621,2,12),(0x2f9573,2,46),(1536,3,3),(3069,3,4),(3024,3,5),(3061,3,6),(3024,3,7),(3015,3,8),(3064,3,9),(3051,3,10),(3063,3,11),(2996,3,12),(0x5401b,3,14),(0xac064,3,18),(0x36b89b,3,52),(1471,4,4),(2853,4,5),(2385,4,6),(3037,4,7),(2833,4,8),(2847,4,9),(2967,4,10),(3799,4,11),(3289,4,12),(1489,5,5),(3147,5,6),(2778,5,7),(2969,5,8),(3364,5,9),(2969,5,10),(3304,5,11),(3387,5,12),(2223,6,6),(2434,6,7),(3161,6,8),(4300,6,9),(2978,6,10),(2496,6,11),(3810,6,12),(57271,6,48),(1453,7,7),(2826,7,8),(2889,7,9),(2920,7,10),(3782,7,11),(3186,7,12),(1477,8,8),(3369,8,9),(2969,8,10),(3308,8,11),(3419,8,12),(1871,9,9),(3094,9,10),(1952,9,11),(3201,9,12),(1501,10,10),(3274,10,11),(3178,10,12),(1242,11,11),(1956,11,12),(1362,12,12),(0x2c5c8,12,43),(0x1c17a3,12,45),(0x169a28,12,52),(0x60f91,13,47),(0x1c981d,14,35),(0x22cdd,14,54),(0x13b0a6,15,35),(25746,15,47),(0x14b24d,17,35),(0x191b5,18,44),(0x31639,18,54),(86616,19,44),(0x2c9a1,19,48),(0x1a6b2,19,54),(22234,21,35),(12719,22,47),(275,22,51),(0x2d47a,22,54),(0x39051,25,35),(19620,25,43),(0x5c4b6,25,45),(0x2c82c,25,55),(0xb4834,26,35),(80034,26,54),(0x4a9a0,27,48),(0x7da43,28,48),(0x482f2,29,30),(0x3d7cc,29,32),(0x3882b,29,33),(76058,29,43),(0x86927,29,45),(0x368b4,29,49),(0x3aef21,29,52),(0x1637b8,29,55),(0xb3760,30,35),(0x11a51d,30,46),(0x36e4a,31,46),(12709,31,54),(0x2d77b,32,46),(0x24d31,32,48),(0x7b2f9,33,46),(0x1e2d13,34,44),(0x1b2e2d,34,51),(0x1fcea,35,43),(0x3e5e87,35,52),(0x1bd063,36,44),(0x73d5b,36,55),(60915,38,47),(2787,38,48),(54245,39,55),(38960,40,47),(1599,41,48),(23078,43,44),(0x2c6cb,43,46),(65246,43,47),(1050,43,54),(60058,43,55),(0x1145f2,44,45),(0xa8eec,44,46),(0xb9688,44,55),(0xfa83b,45,46),(0x1c0a7e,45,54),(0x1adb8a,46,49),(0x8110cf,46,52),(0x3ef909,46,55),(0xe5b5b,47,47),(0x1d4f9,54,54),(0x12a9b4,54,55),(0x8f214,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(54532,![1,1,3,0,-2,0,0,-2,0,4,-2,0,1]),(1413,![16,-19,34,0,-20,-14,-9,-20,-14,19,-9,40,31]),(1056,![31,-26,-18,0,14,-5,-40,14,-5,-32,1,22,-17])]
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
theorem conclusion : AffineWireTree.Solves t5944 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5944

namespace W113Vega13.C08.N5945
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5945
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5945.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4f4d1ca85677357c3e4a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020131020b04]⟩,⟨2,0x1507ed6b996b50094d48,0x1000200111100,[.raw 2 0x1fff55f 17 0x12f0205300f2e0a23061d021b020d0a0d]⟩,⟨2,0xf3b38e4c38c89a0297c,0x1000100211100,[.raw 2 0x1fdfd5f 17 0x12f0205300f2e1e23061d021b020d0a0d]⟩,⟨2,0x17ba250bffdadf84474a,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x125ab39d4fa90dbac264,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04013102]⟩,⟨2,0x1cd18f81782a49c0aa04,0x111201010001,[.raw 2 0x357ddfd 10 0x12d020a04012e020104]⟩,⟨2,0x2c7b863ab01c2ff0050,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x73f70df076643721bee,0x111211000011,[.raw 2 0x3575ff5 17 0x5300f2e0a23061d021b020d0a0d012f02]⟩,⟨2,0x2de263a91cb839696bd2,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x71438757e6e0db5376e,0x1000210101110,[.raw 2 0x1ff7757 10 0x12e020104012d020a04]⟩,⟨2,0x33faae43f5d7552e37c,0x1010010101112,[.raw 2 0x1df7757 30 0x41343731462f412e032b7823061e201602151810020e1c0d018c19012d02]⟩,⟨2,0x1fa42e6ba4d7cace712a,0x1001010110102,[.raw 2 0x1f775df 21 0xd2b072a012602ac230a1a78183c0e02c50f013402]⟩,⟨2,0x117309d68227d23eab44,0x111011000211,[.raw 2 0x3575ff5 8 0x131020b04012f02]⟩,⟨2,0x4f6026a41295c688700,0x111011001012,[.raw 2 0x3575f77 11 0x13002192f012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5945.length) := [(0x3c2e133da4fdcd5be548,3,13),(0x518b1930c4e7f2bf584,11,13),(0x1134cb2f4d7c2e82ad88,12,43),(0xf98bb124ee6c79a45968,13,35),(0x12740cede09b6c8deb644,13,47),(0x21a1c93867a2d05ac1f8,14,14),(0x10ecd4e6eb076c48fdb0,14,32),(0x1767c8770f63a047e36c,14,35),(0x7fe1af09e5058796d00c,14,48),(0x9b05b9cb73b71c71652,14,52),(0x1d12f610d50aac4d0194,15,46),(0x120e8fd83e7421d59bc8,16,30),(0x13eaa49ee07cb26117ae0,17,35),(0xcb733223366b830b4a0,17,44),(0x7bd8e41a838e0621fbc2,17,47),(0x2c172a96f6aa82247340,18,48),(0x2980a4495e0e708ea944,18,50),(0xf25b5217dd9de49bf10,20,30),(0x98d470d7cf08124f3a40,20,35),(0x1530871b8f4b28623ca,20,43),(0x1e948a82b03d4502bf96,20,44),(0x9740dd8968194cc06572,20,49),(0x4858c626b6259b101b48,21,35),(0x48938ab405174f3a8fbe,22,49),(0x97bd6fdbc22168a2f1d8,23,35),(0x70f133a23bd631547ec,23,48),(0x9235c37419f1d686fb50,24,44),(0x273ba2ce3f2229801020,24,46),(0x144598eeadd63d33ba9c,25,34),(0x5cdf4337441c1653e878,25,48),(0x402e2e6f2c37e7692646,25,50),(0xad0afee568882577a62,26,44),(0x729a2a9ecbea292cb2b6,27,45),(0x6d5a0799ec8195891702,27,46),(0x587c587d8cdc9f905822,27,52),(0xa31ccea35f7ff9e5078,28,45),(0x1324a0aae02661803dc0,29,29),(0x1ab48ac660c82c2bf17c,29,39),(0x3cf8f5952fe349eb0e4,29,43),(0x14beb1ac2dde615c34706,29,44),(0xe4210fd92ab43f07424,29,45),(0x18f86be700421c824764,29,49),(0x241c5d47e0756284f902,29,52),(0xa137a03995556cb19a04,30,34),(0x30fd7917c86b7b868fe4,30,46),(0x19424dd4213b25f037d8,32,37),(0x2a1f874d7e9ef347d32e,32,45),(0x8379d71a36fb27bcdfa2,32,46),(0x36f7531f3138d0e8672a,32,52),(0x15109c75c149854884d7c,33,35),(0x891eab91701905cd6284,33,52),(0x1f16a0e0d89ec55eaee0,34,43),(0x51dd55483f3d67b432e,34,49),(0x23d109915ed7ee0b7fc0,35,38),(0x27aa7eca7accddf0d1de,35,42),(0x119567d21c42b3775fea,35,43),(0x1ca62ea909fbba2b494,37,43),(0x187731b0b8818910232e,38,46),(0x98e8eeccde574bc8438,38,47),(0x56789cbfbbae0e1874c,38,51),(0x12997279b9211b2fb0c9,38,52),(0x4600599b91642c8dc4aa,39,39),(0x7ce8baf8f5e59d6c58,40,43),(0x9a8d3d6cb0e7419e664,40,48),(0x2a0d31bfd2b9566cfe2,42,45),(0xa58150311d2afef76e5,42,49),(0x868a0d094078464b35e,43,44),(0x27b35566888bfaf9d80,43,45),(0x7aed16f7c0134a69fa7,43,46),(0xe5ba879e4bbaa626c00,43,47),(0x6ced16cf0ce75d6204d,43,52),(0x264cfed98858b0a325915,45,49),(0xe215a46d991f65374498,46,50),(0x4bdea7ba41b31dc84625,47,50),(0x5af20849a6ef0ab44242,48,48),(0x41a9e6bc03e9cdde80d4,48,52),(0x1be5e9d49b45b7be4ada,49,49),(0xb805c8604610239b8d8a,50,52)]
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
theorem conclusion : AffineWireTree.Solves t5945 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5945

namespace W113Vega13.C08.N5948
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5948
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5948.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x46aca3262372940d8675b0,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x53fabe415335d70cbfef90,0x1000120101100,[.raw 2 0x1fdf75f 31 0x12e0204f13404f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15]⟩,⟨2,0x68d36e7d8bc55a4fc382dc,0x200100110100,[.raw 2 0x3fdf5df 12 0x13501340133060130020c04]⟩,⟨2,0x1a38a07ea9b104aabefbec,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13501340133020c08013002]⟩,⟨2,0x6336056f938118234bfec,0x1000100211100,[.raw 2 0x1fdfd5f 27 0x12f02193519347d3319317d30012a0429019623141b281901c815]⟩,⟨2,0x3c0536980318fa8bb7d4f8,0x100100110200,[.raw 2 0x37df5ff 14 0x13501340133060131020c020306]⟩,⟨2,0x2605c8fddc0fecb07b1bfc,0x100100111200,[.raw 2 0x37df57f 14 0x135013401330203080131020c04]⟩,⟨2,0x20a4f167495ad60b2db920,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x8fca10deba7cd7364269c,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x41bb726a898bafb881f194,0x110201010011,[.raw 2 0x35fddf5 10 0x135020a04012e020904]⟩,⟨2,0xbe0f91502ff1e6280c398,0x111021010011,[.raw 2 0x357ddf5 31 0x4f13404f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15012e02]⟩,⟨2,0x1fe68ae745942a05659524,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x35c222d29d94d1df2a26e8,0x1000120110100,[.raw 2 0x1fdf5df 8 0x134022404013002]⟩,⟨2,0x93897b918f518b87dca794,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0xf68ce6c3801a198ea0238,0x110200101100,[.raw 2 0x35ff75f 25 0x1330205350531052f142e081d04190218020e040d14030f15]⟩,⟨2,0x1a197391ccd8c0e6035464,0x1011010120100,[.raw 2 0x1d777df 10 0x134020a040135020304]⟩,⟨2,0x81b2140e4643e404f1f2c,0x100101021011,[.raw 2 0x37ddf75 10 0x1350203040134020a04]⟩,⟨2,0x148aa2a8f22f8152a24de4,0x110101021011,[.raw 2 0x35ddf75 10 0x135020a020306013402]⟩,⟨2,0xbdd9a1639a394996ed1c0,0x1211011001011,[.raw 2 0x1d75f75 12 0x130020c0401350134013306]⟩,⟨2,0x24b37fce00d375e6dc3c68,0x111011200011,[.raw 2 0x3575ff5 27 0x193519347d3319317d30012a0429019623141b281901c815012f02]⟩,⟨2,0x72325841125db7983bcc4,0x1011011001211,[.raw 2 0x1d75f75 14 0x131020c02030601350134013306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5948.length) := [(0x1b23ebcc940f1011ba20a0,3,18),(0x1210bf791b91d32c99f9f0,3,42),(0x11552302a8ed6d04bf78480,12,14),(0x3930d4503c2e146e37f728,13,13),(0x65386812faa07b45919d98,14,14),(0x1f9f85969ff6a9e1801c4d0,14,48),(0x20b5aa1d8fcc06f8af304,15,43),(0x37c4e47a2b2f04bf26d3a0,17,17),(0x7fc421ad4311dc82cf1e0,17,18),(0x31c54968183cd4299150,18,43),(0xd22bcc70230f2cbc515bac,18,47),(0x17fb2a629042015a6790a8,18,49),(0x4b86c6939fbf5c14d74dc,19,43),(0x70c999cea8c65fba62c9c,19,47),(0xb15aa37da13352a4e85c08,20,35),(0x9368ac1db05f06213a9650,20,46),(0x1183bc6b4b473786f3e25bc,20,49),(0x374f08b6d9aee9d39ec8f8,20,51),(0x33b68d30fe984bcdf016f0,20,53),(0xf32704bdb5facba0fc6a8,21,46),(0x1fb0d76a4a562329d314b4,21,51),(0xeab40dc63e114f58054b40,21,53),(0x1ae69febd582cc28a52498,22,48),(0x3a4811dc4244603bb96148,23,35),(0x8546f3d2098e6de90339ec,23,49),(0x55ddf3e6c24d085ac24a68,24,25),(0x825ac6ad0737595316687c,24,44),(0x1db4df1813d53f2f09058,24,45),(0x653d84a130c26c62f930f0,25,25),(0x19bfba16a1b9025361846,25,43),(0x10ad282af3f44bcd0ff1e70,25,44),(0xb2c26ee94846aba393df2c,25,47),(0x1a2af3d716936a95042d628,25,49),(0x8882059eaf84e2de69c25c,25,53),(0x13f260875da1c1c1901196c,26,46),(0x35d64405050aa4bd706e3c,26,47),(0x7406b66f27b2d366f91280,26,53),(0x15d3897f79a3c6a3b4aa040,27,51),(0xc01d0736d8be532737f078,28,49),(0x15e5f805b2cadc4fd9b78b4,29,44),(0x89106bba0bd0849d6e8b5c,29,45),(0x1f6334d3402a3b19c7ee50,29,49),(0xd7f8810c2bab753e450b8,29,51),(0x196ffa2dd4a36cc3923214,30,46),(0xb095d460110dcd1931b8b8,30,47),(0x8b5de6be703075569304e,32,43),(0x46aab11916b8ad2c5e8f08,33,35),(0x12b62b52295bda87593eedc,33,48),(0x189598908bc44ad40e0f948,33,51),(0xa7bd43a0264b1f34e92970,33,53),(0x2dae9339e9c6b8628bbec8,35,42),(0x4d8eec790efb6a69dec87e,38,46),(0x284ec76ed82ab19dcf5f40,38,51),(0x414cfdebb8af81e54d81,40,43),(0x114d230370dfa288d8d308,40,47),(0x1c8059ee3e99a51f8932ae,40,48),(0x1131df23eb62efffd4df18,40,52),(0x1eec22ca4c30bd5ae5aede,41,46),(0x32567687139022986e46d4,41,51),(0x202194d5370a23af2eb354,41,53),(0x4d65e1ae31a446dcdf9350,42,47),(0x45853c008a1b16b7e6dd34,42,49),(0x15d3ea34ee42e4e4dcf98a,42,53),(0x8edfa60aede747945685,43,43),(0xafee3dd35290df5332da0,43,44),(0x98730993a68ce6e1a42a0,43,46),(0x9756f10e6bf3b2b336c32,43,47),(0x7c9d6e17167eb8483ee97,43,51),(0xd8c4c281b0c588be125df,43,52),(0x79ec7595da8823e053da4e,44,44),(0x76bc857dd8df364828cd06,44,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t5948 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5948

namespace W113Vega13.C08.N5950
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5950
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5950.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x9f6ed9fcb34a4461c2,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f0204f13404f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15]⟩,⟨2,0x124a3fbbbdc9e466e432,0x1000100111200,[.raw 2 0x1fdf57f 32 0x12f0228342d330a322d312d302d2d022b0a23141e021d041b280e460101961b]⟩,⟨2,0x6f66d62133fe7500bf2,0x1000200111100,[.raw 2 0x1fff55f 19 0x12f02053305300a2e041d021b0219020d0a0f]⟩,⟨2,0xe05b972c0cf6a1c7a52,0x1000100211100,[.raw 2 0x1fdfd5f 15 0x12f020f330530021b0619020d0a0b]⟩,⟨2,0x90147fc245b63238620,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x51b94be15d960b77d76,0x1000210101110,[.raw 2 0x1ff7757 32 0x12e0201044b3619354b33192e642d072b022a052619250a20501d0a0e029319]⟩,⟨2,0x2a2084f268c153fddc4,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x5f83b65905868fdd0a,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x1e2a064966c70a87f6c,0x1000120110100,[.raw 2 0x1fdf5df 8 0x134022404013002]⟩,⟨2,0xdd614fe5c690cdec24,0x111021010011,[.raw 2 0x357ddf5 31 0x4f13404f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15012e02]⟩,⟨2,0x14111593a85980ce0ea,0x111201010001,[.raw 2 0x357ddfd 32 0x4b3619354b33192e642d072b022a052619250a20501d0a0e029319012e020104]⟩,⟨2,0x4223ba39f00bac80c26,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x59ac46b0178687bb108,0x1001011210001,[.raw 2 0x1f75dfd 23 0x1935192e192d012b01280a201e190a0e4b110133020104]⟩,⟨2,0xc0d309b9e6a768de28,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5950.length) := [(0x38bedc9574d141822404,1,26),(0x65e4224da9b444256b54,1,27),(0x108317316dfc452a5978,1,33),(0x673d4c7b7f2a8fee926,1,38),(0x43f49945537126391b4,3,42),(0xfeae546c7e6c6cef7e8,13,47),(0x7b4d1a6b015ff586264,14,14),(0x39dd94ed74a8b98c6944,14,35),(0x2872b85e70eb789b5448,14,45),(0xcf2235b8949e74cc970,14,48),(0x284137e28ef8a7b0d468,14,54),(0x87113260ab5b6c445f4,15,35),(0xc9e9dc7bc4b31e00e04,16,48),(0x14e63175a4e97b9258c8,17,45),(0x77c358b47affaad13d6,17,47),(0xea3114554a9c746488,18,43),(0x34df188535e02d51ba2c,18,47),(0x198b944ff0bf68119b5c,18,48),(0x14503a33ea8a625b6450,19,49),(0x11c0edef2f8b6b59d64,19,52),(0xc2cc9825fe8e4bd8d58,20,35),(0xa56893c721c4fb4f6,20,43),(0x30757454e26ebf21de8,22,48),(0x4ac08b834eecb687bc,22,49),(0x414d0d4277f9f94a8a,23,43),(0x1963a76496fb01f21ba8,23,48),(0x4ac08b834eecb687bc,24,44),(0x1d593d4e97e0b577b61a,24,51),(0x524913134c4c849810,25,43),(0x1229693035c061864ef4,25,46),(0x2d60415d8e1146e32da,25,49),(0xd7221436bcb1f4b5282,25,52),(0x3187dc287f0583eb2a24,26,35),(0x28879733bb49068e39ee,26,46),(0x19f7cd68b6e5292e37ec,27,45),(0x241938c206e3c408a49e,27,46),(0x3cd0266d3802356c921e,27,51),(0xa9052b118884962a2e,28,43),(0x58467f5bc64e82d1108,29,32),(0x2cbc8a8c986258b42974,29,39),(0x1bdc19712ac5b2836d8,29,43),(0x31ccfdd923b505198ff8,29,44),(0x468ec6c64c171baeb484,29,49),(0xe221767e2386ed056,29,52),(0x2d9eabe3b0a16a84dac4,30,46),(0x23608f1de7d21f30840,31,48),(0x7591303fe504867da,32,43),(0x1c40a7990a1292ec206,32,51),(0x3af4b544d28e830e3e8c,32,54),(0x5ad105ef9c7614aa9748,33,35),(0x1ed5d3262a280b4b30c,33,45),(0xe2311919b746cfda192,33,51),(0xc3b85cdf5d226e67380,35,38),(0xd1c9029a0d4be52ca9e,35,42),(0x261318e9798aa9853e8,38,45),(0x9162323813d77e9f769,38,46),(0x25e18723f83aa468969,38,47),(0x354540f4f4187a5fbb3,38,51),(0xda5da5801a3e0e00fe,39,44),(0x1cee75c452b0946265,40,43),(0x142dbe826145599ea2a,40,48),(0xfdb57343ef4ce6b72,41,43),(0x362ce0ef5af6378b93c,41,44),(0x10cb1dd9aa40be98905,42,48),(0x28dea2c458f367855f8,43,44),(0x54f9155fb9c8ed4a087,43,46),(0x120830490a2e8fd7cc0,43,47),(0xeb4c0ca096d309ccad,43,54),(0x41a71d774492eb6dbff1,44,44),(0xabfe3cde4a1315a1cb05,45,49),(0xc422d064cee078ceaad3,46,49),(0x297f03e286088dfb004a,48,54),(0x2d42820daeb60c9c7cda,49,49),(0x3cdd5004ec87bd72dfee,49,51),(0x5ca6975b1e8856722cc8,49,54),(0x5ae3a28bc476b33e50bb,50,54),(0x3674decfb2c51b67957f,52,54)]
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
theorem conclusion : AffineWireTree.Solves t5950 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5950

namespace W113Vega13.C08.N5951
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5951.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x216f2,0x100100111200,[.raw 2 0x37df57f 12 0x1360130012f060131020c04]⟩,⟨2,0x39029,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f0204f13404f1301a2b0126028e1e02841d0a1c0a1b141a02980d0aad15]⟩,⟨2,30595,0x1000100111200,[.raw 2 0x1fdf57f 31 0x12f02783619345f3101aa30012b14200a1e0a1d1e1b141a0a154e0e02ed19]⟩,⟨2,61971,0x1000200111100,[.raw 2 0x1fff55f 26 0x12f021936193101963001af2e012a0429461d1e1b0a0d01fa13]⟩,⟨2,0x19652,0x100100110200,[.raw 2 0x37df5ff 12 0x1360201310130012f020c08]⟩,⟨2,0x191a3,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,42830,0x1010210101100,[.raw 2 0x1df775f 10 0x135022404012d020104]⟩,⟨2,923,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,42836,0x1012010101110,[.raw 2 0x1df7757 8 0x135020104012d02]⟩,⟨2,59859,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,52351,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,70295,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,11075,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013302]⟩,⟨2,49969,0x1000100110102,[.raw 2 0x1fdf5df 11 0x192f012b012a1907013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5951.length) := [(14109,0,0),(26274,0,1),(26919,0,2),(26292,0,3),(26939,0,4),(26270,0,5),(26443,0,6),(25680,0,7),(26241,0,8),(26662,0,9),(25927,0,10),(26359,0,11),(26612,0,12),(13337,1,1),(26671,1,2),(26630,1,3),(26289,1,4),(26642,1,5),(26623,1,6),(26682,1,7),(26655,1,8),(26614,1,9),(26669,1,10),(26635,1,11),(26664,1,12),(0x11bd12,1,32),(0x19d763,1,39),(11846,1,44),(17261,1,49),(0x9bbfc,1,54),(13618,2,2),(26683,2,3),(25744,2,4),(26585,2,5),(26732,2,6),(26125,2,7),(26586,2,8),(26923,2,9),(26338,2,10),(26686,2,11),(26927,2,12),(13325,3,3),(26283,3,4),(26654,3,5),(26635,3,6),(26662,3,7),(26657,3,8),(26630,3,9),(26651,3,10),(26635,3,11),(26646,3,12),(0xa94cc,3,15),(0x71ade,3,32),(1962,3,43),(0x1b0ea7,3,52),(14014,4,4),(26325,4,5),(26260,4,6),(26793,4,7),(26294,4,8),(26085,4,9),(26600,4,10),(26246,4,11),(26043,4,12),(13306,5,5),(26644,5,6),(26711,5,7),(26622,5,8),(26624,5,9),(26685,5,10),(26687,5,11),(26603,5,12),(13318,6,6),(26533,6,7),(26649,6,8),(26671,6,9),(26582,6,10),(26646,6,11),(26671,6,12),(0x1b3d07,6,35),(0x1d0f68,6,45),(0x19233b,6,49),(90808,6,53),(13597,7,7),(26694,7,8),(26346,7,9),(26963,7,10),(26601,7,11),(26396,7,12),(0x28c9a5,7,46),(13314,8,8),(26631,8,9),(26684,8,10),(26654,8,11),(26602,8,12),(13385,9,9),(26475,9,10),(26659,9,11),(26772,9,12),(13412,10,10),(26600,10,11),(26495,10,12),(13317,11,11),(26667,11,12),(13398,12,12),(0xddb3f,12,44),(0x11847e,12,49),(0x169a87,13,35),(17240,13,43),(51532,13,44),(0x29298,15,47),(11578,16,43),(0x30a5e,16,44),(0x18b85,17,47),(87422,18,47),(0x37941,19,47),(0x5f306,20,48),(83682,20,49),(0x58bdf,21,46),(0xcbd2e,21,47),(0x51fd5,21,48),(73025,21,49),(20451,22,48),(0x96530,24,35),(0x489a8,24,46),(0xaa81c,25,35),(0x1ef0e,25,39),(18169,25,43),(0x6fdd4,25,44),(0x315b0,25,46),(0x14c7d4,25,49),(51950,25,51),(0x1c629,25,54),(0x86ada,26,46),(0x3910d,26,47),(0x358c9,28,47),(0x534c8,28,48),(76951,29,35),(0xa0297,29,39),(31975,29,43),(0xd76cc,29,44),(0xd9fdd,29,49),(0x3cecc,29,52),(0xbfbb9,29,54),(5654,30,48),(23930,31,46),(0x6b78f,31,48),(0xef581,32,46),(0xdbb31,32,51),(33516,33,48),(0x12822c,35,46),(0xf8ca9,35,47),(68372,36,43),(0x139d98,36,44),(0x525e5,36,54),(0xd67be,39,46),(30781,39,51),(1617,43,43),(91277,43,44),(12721,43,46),(50198,43,51),(0xdd581,44,44),(0xe2fce,45,53),(0x13c486,46,49),(0x1ca505,46,54),(0x30d5b2,49,51),(0x1144f6,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1261,![40,0,36,0,-34,-3,6,-34,-3,18,-20,3,17])]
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
theorem conclusion : AffineWireTree.Solves t5951 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5951

namespace W113Vega13.C08.N5952
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5952.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x50c9915c982dc70fe51d8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020131020b04]⟩,⟨2,0x117b9a32ffedc46ffdfa4,0x1000200111100,[.raw 2 0x1fff55f 19 0x12f02053305300a2e041d021b0219020d0a0f]⟩,⟨2,0x1ca8b6ecdb8ba94a1b62,0x1000100211100,[.raw 2 0x1fdfd5f 15 0x12f020f330530021b0619020d0a0b]⟩,⟨2,0x25d535c4e5fdc7fb6c38a,0x1000210101100,[.raw 2 0x1ff775f 26 0x12e02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0xe4fa3d1ab83fa630fa04,0x111011000211,[.raw 2 0x3575ff5 8 0x131020b04012f02]⟩,⟨2,0x42a96a5c01a47ebbb698,0x111211000011,[.raw 2 0x3575ff5 19 0x53305300a2e041d021b0219020d0a0f012f02]⟩,⟨2,0x203557815a287791d16e6,0x110100201100,[.raw 2 0x35dff5f 26 0x13302012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x229c270e862af96c081a,0x111011200011,[.raw 2 0x3575ff5 15 0xf330530021b0619020d0a0b012f02]⟩,⟨2,0xa77f5ceccc8b90af1b18,0x111201010001,[.raw 2 0x357ddfd 10 0x12d020a04012e020104]⟩,⟨2,0xb8a8b844aefd3d380d9a,0x111201010011,[.raw 2 0x357ddf5 26 0x12901261421401d0a1c0a1b0a1a0a140a130a0d01d215012e02]⟩,⟨2,0x13a6d0cb8182feb5766d8,0x1001010110102,[.raw 2 0x1f775df 21 0xd2b072a012602ac230a1a78183c0e02c50f013402]⟩,⟨2,0x1783adc17db87fe3d3e3e,0x110101001012,[.raw 2 0x35ddf77 21 0x134020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x6e8b4965f4fe83f3ee48,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013302]⟩,⟨2,0x59eda72617b9407e9be2,0x1001211010011,[.raw 2 0x1f75df5 23 0x53405320531052f0f2e052d041d0219040d0a13013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5952.length) := [(0x3f2f01b9588de6fe8feb8,12,32),(0x12335a70f445f28423cfa,12,43),(0xa7f68bf22a6c3deb8d2c,13,13),(0x54716017bee0ef4f8e,13,38),(0xe04597850ae6780ce6722,13,47),(0xff5ddf4449e480e9789a,13,51),(0x3232a22731f32225ebab0,13,52),(0x374c5a1fabe314b5cc438,14,14),(0xb3a0144a393c12f181a20,14,35),(0x3874a1df8fe53319aee76,14,46),(0x4a032e20364e47975354e,14,48),(0x697a714c66ba42d386b4,14,52),(0x51036b69cce60d6b04f4c,15,51),(0xdda9a50a6b556bda8988,17,25),(0x22564760c097a96eec4ec,17,35),(0x47d3066e51cb41f942db4,17,47),(0x3f2e64d16a1824f416744,18,50),(0x18c52f7ba9bfb7a391e4,19,32),(0x24a090292b69c03f2be5e,19,44),(0x3decf6b5285f4b18ecba,19,50),(0x275dc18a3eb9ad81bdf04,20,30),(0x733a7f2af0a58fc3dc3c,20,32),(0x155cc2e546753d0702c0,20,43),(0x103009620644b666428de,20,44),(0x6e4c3e535723ff463a78e,20,49),(0x2ff184161299ed98aabc,22,31),(0x5c47a06b3a30bcc8fd94,22,33),(0xa02ccff621a11b7366,22,43),(0x164e85261436276062052,22,48),(0x22f9b0663216d6ca3fda,22,49),(0x2ea82ee1afe892471b4fa,22,50),(0x3db211142fc7255b76700,23,35),(0x1125cd0d4b29b43dc9320,23,44),(0x5ec914f1aa842bd4dc3e,23,48),(0x10f0caf91a264ab0950dc,25,25),(0x736cbf46f1f9dab1eed0,25,30),(0x6b9b71c83868a05c19dc,25,43),(0x4838d59e111416f0d8074,25,49),(0x480d93d10a0ee85848efe,25,50),(0x2bee1df98b0b4bf6a21c0,26,46),(0x6c123b04f6c7d74cc745c,27,45),(0x389edea2d5c877ffcc20e,27,46),(0x246bedcd6e5cfbd15c178,27,49),(0x196f57b6c4fa9726f7454,27,51),(0x60ddcb7b365c7a18eb924,27,52),(0x135fade1318153cb0671a,28,45),(0x4444b16be5d2d180710e,29,43),(0xa377ef7e8a374382b855e,29,44),(0x387b355cd655d36ec8ec,29,45),(0x47d8bfc6166703cc7c85a,29,49),(0x2c9bdff4aad32f328d596,29,51),(0x33c8878f2bfe7f72747be,29,52),(0x1f48c09e1291775c89ec,30,34),(0x295f77b24f8ec9acf80d2,30,45),(0x75962a4b8f96bd2a7aa3c,30,46),(0xe31e841f9631f8108784,32,45),(0x86619da52982e36ab638,32,46),(0x11736a1117c72a224cdb48,33,35),(0x2fd7b7043a6ae0c96452,33,45),(0x27547f28865ffe250e4b6,33,51),(0x8863fae3c33d15ddc3712,33,52),(0x119cf57a51f5af19b5634,35,38),(0x2356c3cb0ac131e520792,35,42),(0xd7d7f5cde9e5978122c2,38,46),(0x10093e5f610edd576442d,38,47),(0x2d3c09a7e3e4eaccffb0,38,51),(0x79edef6f7ad80e56e078,38,52),(0x4a39e3af44f5f97c439,40,43),(0xdd00eda8156b9589929f,40,48),(0x808d0c9a39cef4eeae6,41,46),(0xf6579fc4d19baf5f3c3,42,46),(0x5be558b1ccbcc484c8e6,42,49),(0xb247f3dfc85d8264ccb2,43,46),(0xc3848584bf3affb2fed9,43,47),(0xa2a45971e83411ad3947,43,51),(0x131b3902f3948fb2f2b,43,52),(0x14c4ef0522e8a285d73844,45,49),(0x6d5993d1f66273e767373,50,52)]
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
theorem conclusion : AffineWireTree.Solves t5952 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5952

namespace W113Vega13.C08.N5953
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t5953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t5953.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xbb1196295a9d63d88a,0x1000200111100,[.raw 2 0x1fff55f 19 0x12f0205320530021d021b0219021802100a0f]⟩,⟨2,0x3b4d68ec84331a094c,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020131020b04]⟩,⟨2,0x1174122397d4f61e014,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x12f020f3223300f255a233c22061e061d0e1b0c19020d5515]⟩,⟨2,0x14a0715507e6b64496,0x1001210101110,[.raw 2 0x1f77757 30 0x12e020902010602c5320d2b0129072602ac240a213c203c1d3c0d058a13]⟩,⟨2,0xe31889b658f420fd08,0x111201010011,[.raw 2 0x357ddf5 23 0x1290a21201d051c051b051a05140511050d6913012e02]⟩,⟨2,0x72e7c18765d99d1ef2,0x110201010001,[.raw 2 0x35fddfd 30 0x2c5320d2b0129072602ac240a213c203c1d3c0d058a13012e0209020106]⟩,⟨2,0x543294f9dedd1fb4dc,0x111011000211,[.raw 2 0x3575ff5 8 0x131020b04012f02]⟩,⟨2,0x10adedeca14136d578,0x110101001002,[.raw 2 0x35ddf7f 29 0x1320130012f06012b3222021d021a0c190a1802100a0e3c0228013715]⟩,⟨2,0x5087765820f8074b0c,0x1000210101100,[.raw 2 0x1ff775f 23 0x12e0201290a21201d051c051b051a05140511050d6913]⟩,⟨2,0x72826d2a1cfd87405a,0x1000210101110,[.raw 2 0x1ff7757 24 0x12e0201047d324b2d072b0c26781d141b3216141203a911]⟩,⟨2,0x4b657ca1fa61d55b08,0x1001010111102,[.raw 2 0x1f7755f 36 0x29330048d2e01fa2d2b2b062a202601fa2302c01a01d2166e11320e0aad170132020104]⟩,⟨2,0x62c6b6a459f87027dc,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x7998f0ffdcabf7702a,0x1001010110102,[.raw 2 0x1f775df 27 0xd2b072a012602ac230a1a78183c0e02c50f01320130012f020108]⟩,⟨2,0x69840c3545afb1534a,0x1100100111200,[.raw 2 0x17df57f 8 0x12f020b04013102]⟩,⟨2,0x12830a3dc28ff15b42,0x111011200001,[.raw 2 0x3575ffd 29 0x143205310a30052d052532230a22021b0618020d0a071917012f020104]⟩,⟨2,0x283243fa450c4fb0c0,0x111011001012,[.raw 2 0x3575f77 11 0x13002192f012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t5953.length) := [(0x19722f4a9931f19975c,1,32),(0x5c7da736e417a2d704,1,38),(0x9add591de10de0230,1,42),(0x47988e0c3c2cb90863c,3,33),(0x102ab951748d7428cec,3,38),(0x18c3b92f5c3a266ed8,3,43),(0x48d83fc82176ef66ac,9,30),(0x1a8eb233db6f905340c,11,31),(0x187c4d71b85949d972,12,43),(0xc4a507317953d01a0,13,13),(0x74e2919c676169264,13,43),(0x56b7ed7a389b7491794,13,47),(0xd4402844fe85e440f2,13,48),(0x113fa14758e5c99f24,14,14),(0x6a433504cd2080b7fc,14,17),(0x7b62fe5fb92c353e88,14,25),(0xad2a7e9ebd95d404fc,14,31),(0x4e5e4ccaf56923b7084,14,35),(0x2832f27dee0b20e6246,14,46),(0x3566e24140ee44890c,14,48),(0x13bcc64b0929a0a2904,14,50),(0x4a0f6aa6f348470a80,15,50),(0x665c477179e2a30fc0,17,17),(0xb30783ed5b9bf9c89c,17,35),(0x80aaa01b2ba96d6b16,17,47),(0x18a8f9ceb7129475ca,18,43),(0x6b7b764a51a37a4198,19,32),(0x4a3d04b5ac079d55748,19,35),(0x168d418903686c2f42c,20,49),(0x4ddbb20789ecf77098,22,32),(0x83db6467c7cf8a70,22,43),(0x1f222db9a04220499fa,22,49),(0x3b9311742b167b3e1c8,23,35),(0xb962c621dc04ea9c5c,24,25),(0x4f839a7c1b2a9b4ae,24,43),(0x48b5190a37a26805d8a,24,44),(0x57368928e7ad877fef2,24,46),(0x242de34ab7b1b286b1e,24,50),(0x4e7600a869e15cdbb4,25,35),(0x1a4fce8e15a519e884c,25,48),(0x3fb0aac2a647bd2c534,26,35),(0x833e61e88a15783f1a,27,45),(0x726943e619d34e8c8c,27,50),(0x425c22431cfac94968,29,29),(0x6b49fd199a496a8560,29,30),(0x5530804217ea0c776c2,29,44),(0x1e4665a9a6016b66ab8,29,45),(0x1cf76ef54a60c4a86e6,29,49),(0xa019ce509201412cbc,29,50),(0x2763d56d701e3e80cd8,30,34),(0x5be50ada640136355e,30,45),(0x138cbbd7dd78f550850,31,48),(0x6dbde3cb2b00b088458,32,46),(0x220be50b48a3a55744,32,48),(0x4cc3073b70d1a8e154a,32,50),(0x43d31076bd345d31834,33,35),(0x141edd958b79127f938,33,48),(0x8d19625340919b2c14,34,43),(0x15d165a6e341c9fd0e8,35,38),(0x28e70cc2b33e35dc7c,35,42),(0x97afeed528617b8,35,43),(0x2bed5603a847273d4d,38,46),(0xd8538e1e606ddcd01,38,47),(0x281268585b19a696cb,38,50),(0x252f32c812ad8fecfce,39,39),(0xfd3835c29b4dd1fa,40,43),(0x457e70e775c6589a6e,40,48),(0x12eb54fe3eb57e2da0,42,48),(0x32774cfc2e1d1114b5,42,49),(0x2e7369dac607f3bdae,43,44),(0x1a3ca8683bac40a345,43,47),(0x52ad7a4f91136dedc2,43,50),(0x10d66847d2595d9ea05,44,49),(0x75602ddec6d1018f95a,45,49),(0xb9268aa16034b19a40,49,50)]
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
theorem conclusion : AffineWireTree.Solves t5953 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N5953

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve5953 : AffineWireTree.Solves t5953 goal := N5953.conclusion
theorem solve5952 : AffineWireTree.Solves t5952 goal := N5952.conclusion
theorem solve5951 : AffineWireTree.Solves t5951 goal := N5951.conclusion
theorem solve5950 : AffineWireTree.Solves t5950 goal := N5950.conclusion
theorem solve5949 : AffineWireTree.Solves t5949 goal := AffineWireTree.combine t5949 l5949 goal solve5950 solve5951
theorem solve5948 : AffineWireTree.Solves t5948 goal := N5948.conclusion
theorem solve5947 : AffineWireTree.Solves t5947 goal := AffineWireTree.combine t5947 l5947 goal solve5948 solve5949
theorem solve5946 : AffineWireTree.Solves t5946 goal := AffineWireTree.combine t5946 l5946 goal solve5947 solve5952
theorem solve5945 : AffineWireTree.Solves t5945 goal := N5945.conclusion
theorem solve5944 : AffineWireTree.Solves t5944 goal := N5944.conclusion
theorem solve5943 : AffineWireTree.Solves t5943 goal := N5943.conclusion
theorem solve5942 : AffineWireTree.Solves t5942 goal := N5942.conclusion
theorem solve5941 : AffineWireTree.Solves t5941 goal := AffineWireTree.combine t5941 l5941 goal solve5942 solve5943
theorem solve5940 : AffineWireTree.Solves t5940 goal := AffineWireTree.combine t5940 l5940 goal solve5941 solve5944
theorem solve5939 : AffineWireTree.Solves t5939 goal := N5939.conclusion
theorem solve5938 : AffineWireTree.Solves t5938 goal := N5938.conclusion
theorem solve5937 : AffineWireTree.Solves t5937 goal := N5937.conclusion
theorem solve5936 : AffineWireTree.Solves t5936 goal := N5936.conclusion
theorem solve5935 : AffineWireTree.Solves t5935 goal := AffineWireTree.combine t5935 l5935 goal solve5936 solve5937
theorem solve5934 : AffineWireTree.Solves t5934 goal := N5934.conclusion
theorem solve5933 : AffineWireTree.Solves t5933 goal := AffineWireTree.combine t5933 l5933 goal solve5934 solve5935
theorem solve5932 : AffineWireTree.Solves t5932 goal := AffineWireTree.combine t5932 l5932 goal solve5933 solve5938
theorem solve5931 : AffineWireTree.Solves t5931 goal := AffineWireTree.combine t5931 l5931 goal solve5932 solve5939
theorem solve5930 : AffineWireTree.Solves t5930 goal := N5930.conclusion
theorem solve5929 : AffineWireTree.Solves t5929 goal := N5929.conclusion
theorem solve5928 : AffineWireTree.Solves t5928 goal := AffineWireTree.combine t5928 l5928 goal solve5929 solve5930
theorem solve5927 : AffineWireTree.Solves t5927 goal := N5927.conclusion
theorem solve5926 : AffineWireTree.Solves t5926 goal := N5926.conclusion
theorem solve5925 : AffineWireTree.Solves t5925 goal := N5925.conclusion
theorem solve5924 : AffineWireTree.Solves t5924 goal := N5924.conclusion
theorem solve5923 : AffineWireTree.Solves t5923 goal := AffineWireTree.combine t5923 l5923 goal solve5924 solve5925
theorem solve5922 : AffineWireTree.Solves t5922 goal := N5922.conclusion
theorem solve5921 : AffineWireTree.Solves t5921 goal := AffineWireTree.combine t5921 l5921 goal solve5922 solve5923
theorem solve5920 : AffineWireTree.Solves t5920 goal := AffineWireTree.combine t5920 l5920 goal solve5921 solve5926
theorem solve5919 : AffineWireTree.Solves t5919 goal := N5919.conclusion
theorem solve5918 : AffineWireTree.Solves t5918 goal := AffineWireTree.combine t5918 l5918 goal solve5919 solve5920
theorem solve5917 : AffineWireTree.Solves t5917 goal := N5917.conclusion
theorem solve5916 : AffineWireTree.Solves t5916 goal := AffineWireTree.combine t5916 l5916 goal solve5917 solve5918
theorem solve5915 : AffineWireTree.Solves t5915 goal := AffineWireTree.combine t5915 l5915 goal solve5916 solve5927
theorem solve5914 : AffineWireTree.Solves t5914 goal := N5914.conclusion
theorem solve5913 : AffineWireTree.Solves t5913 goal := AffineWireTree.combine t5913 l5913 goal solve5914 solve5915
theorem solve5912 : AffineWireTree.Solves t5912 goal := N5912.conclusion
theorem solve5911 : AffineWireTree.Solves t5911 goal := N5911.conclusion
theorem solve5910 : AffineWireTree.Solves t5910 goal := N5910.conclusion
theorem solve5909 : AffineWireTree.Solves t5909 goal := N5909.conclusion
theorem solve5908 : AffineWireTree.Solves t5908 goal := AffineWireTree.combine t5908 l5908 goal solve5909 solve5910
theorem solve5907 : AffineWireTree.Solves t5907 goal := AffineWireTree.combine t5907 l5907 goal solve5908 solve5911
theorem solve5906 : AffineWireTree.Solves t5906 goal := AffineWireTree.combine t5906 l5906 goal solve5907 solve5912
theorem solve5905 : AffineWireTree.Solves t5905 goal := N5905.conclusion
theorem solve5904 : AffineWireTree.Solves t5904 goal := AffineWireTree.combine t5904 l5904 goal solve5905 solve5906
theorem solve5903 : AffineWireTree.Solves t5903 goal := AffineWireTree.combine t5903 l5903 goal solve5904 solve5913
theorem solve5902 : AffineWireTree.Solves t5902 goal := AffineWireTree.combine t5902 l5902 goal solve5903 solve5928
theorem solve5901 : AffineWireTree.Solves t5901 goal := AffineWireTree.combine t5901 l5901 goal solve5902 solve5931
theorem solve5900 : AffineWireTree.Solves t5900 goal := N5900.conclusion
theorem solve5899 : AffineWireTree.Solves t5899 goal := AffineWireTree.combine t5899 l5899 goal solve5900 solve5901
theorem solve5898 : AffineWireTree.Solves t5898 goal := AffineWireTree.combine t5898 l5898 goal solve5899 solve5940
theorem solve5897 : AffineWireTree.Solves t5897 goal := N5897.conclusion
theorem solve5896 : AffineWireTree.Solves t5896 goal := N5896.conclusion
theorem solve5895 : AffineWireTree.Solves t5895 goal := AffineWireTree.combine t5895 l5895 goal solve5896 solve5897
theorem solve5894 : AffineWireTree.Solves t5894 goal := N5894.conclusion
theorem solve5893 : AffineWireTree.Solves t5893 goal := AffineWireTree.combine t5893 l5893 goal solve5894 solve5895
theorem solve5892 : AffineWireTree.Solves t5892 goal := N5892.conclusion
theorem solve5891 : AffineWireTree.Solves t5891 goal := N5891.conclusion
theorem solve5890 : AffineWireTree.Solves t5890 goal := AffineWireTree.combine t5890 l5890 goal solve5891 solve5892
theorem solve5889 : AffineWireTree.Solves t5889 goal := AffineWireTree.combine t5889 l5889 goal solve5890 solve5893
theorem solve5888 : AffineWireTree.Solves t5888 goal := N5888.conclusion
theorem solve5887 : AffineWireTree.Solves t5887 goal := AffineWireTree.combine t5887 l5887 goal solve5888 solve5889
theorem solve5886 : AffineWireTree.Solves t5886 goal := AffineWireTree.combine t5886 l5886 goal solve5887 solve5898
theorem solve5885 : AffineWireTree.Solves t5885 goal := AffineWireTree.combine t5885 l5885 goal solve5886 solve5945
theorem solve5884 : AffineWireTree.Solves t5884 goal := AffineWireTree.combine t5884 l5884 goal solve5885 solve5946
theorem solve5883 : AffineWireTree.Solves t5883 goal := AffineWireTree.combine t5883 l5883 goal solve5884 solve5953
theorem solve5882 : AffineWireTree.Solves t5882 goal := N5882.conclusion
theorem solve5881 : AffineWireTree.Solves t5881 goal := N5881.conclusion
theorem solve5880 : AffineWireTree.Solves t5880 goal := N5880.conclusion
theorem solve5879 : AffineWireTree.Solves t5879 goal := N5879.conclusion
theorem solve5878 : AffineWireTree.Solves t5878 goal := AffineWireTree.combine t5878 l5878 goal solve5879 solve5880
theorem solve5877 : AffineWireTree.Solves t5877 goal := AffineWireTree.combine t5877 l5877 goal solve5878 solve5881
theorem solve5876 : AffineWireTree.Solves t5876 goal := AffineWireTree.combine t5876 l5876 goal solve5877 solve5882
theorem solve5875 : AffineWireTree.Solves t5875 goal := N5875.conclusion
theorem solve5874 : AffineWireTree.Solves t5874 goal := N5874.conclusion
theorem solve5873 : AffineWireTree.Solves t5873 goal := N5873.conclusion
theorem solve5872 : AffineWireTree.Solves t5872 goal := N5872.conclusion
theorem solve5871 : AffineWireTree.Solves t5871 goal := AffineWireTree.combine t5871 l5871 goal solve5872 solve5873
theorem solve5870 : AffineWireTree.Solves t5870 goal := N5870.conclusion
theorem solve5869 : AffineWireTree.Solves t5869 goal := N5869.conclusion
theorem solve5868 : AffineWireTree.Solves t5868 goal := AffineWireTree.combine t5868 l5868 goal solve5869 solve5870
theorem solve5867 : AffineWireTree.Solves t5867 goal := N5867.conclusion
theorem solve5866 : AffineWireTree.Solves t5866 goal := AffineWireTree.combine t5866 l5866 goal solve5867 solve5868
theorem solve5865 : AffineWireTree.Solves t5865 goal := AffineWireTree.combine t5865 l5865 goal solve5866 solve5871
theorem solve5864 : AffineWireTree.Solves t5864 goal := AffineWireTree.combine t5864 l5864 goal solve5865 solve5874
theorem solve5863 : AffineWireTree.Solves t5863 goal := N5863.conclusion
theorem solve5862 : AffineWireTree.Solves t5862 goal := AffineWireTree.combine t5862 l5862 goal solve5863 solve5864
theorem solve5861 : AffineWireTree.Solves t5861 goal := N5861.conclusion
theorem solve5860 : AffineWireTree.Solves t5860 goal := N5860.conclusion
theorem solve5859 : AffineWireTree.Solves t5859 goal := N5859.conclusion
theorem solve5858 : AffineWireTree.Solves t5858 goal := N5858.conclusion
theorem solve5857 : AffineWireTree.Solves t5857 goal := AffineWireTree.combine t5857 l5857 goal solve5858 solve5859
theorem solve5856 : AffineWireTree.Solves t5856 goal := AffineWireTree.combine t5856 l5856 goal solve5857 solve5860
theorem solve5855 : AffineWireTree.Solves t5855 goal := AffineWireTree.combine t5855 l5855 goal solve5856 solve5861
theorem solve5854 : AffineWireTree.Solves t5854 goal := N5854.conclusion
theorem solve5853 : AffineWireTree.Solves t5853 goal := N5853.conclusion
theorem solve5852 : AffineWireTree.Solves t5852 goal := N5852.conclusion
theorem solve5851 : AffineWireTree.Solves t5851 goal := AffineWireTree.combine t5851 l5851 goal solve5852 solve5853
theorem solve5850 : AffineWireTree.Solves t5850 goal := AffineWireTree.combine t5850 l5850 goal solve5851 solve5854
theorem solve5849 : AffineWireTree.Solves t5849 goal := N5849.conclusion
theorem solve5848 : AffineWireTree.Solves t5848 goal := AffineWireTree.combine t5848 l5848 goal solve5849 solve5850
theorem solve5847 : AffineWireTree.Solves t5847 goal := AffineWireTree.combine t5847 l5847 goal solve5848 solve5855
theorem solve5846 : AffineWireTree.Solves t5846 goal := AffineWireTree.combine t5846 l5846 goal solve5847 solve5862
theorem solve5845 : AffineWireTree.Solves t5845 goal := AffineWireTree.combine t5845 l5845 goal solve5846 solve5875
theorem solve5844 : AffineWireTree.Solves t5844 goal := AffineWireTree.combine t5844 l5844 goal solve5845 solve5876
theorem solve5843 : AffineWireTree.Solves t5843 goal := AffineWireTree.combine t5843 l5843 goal solve5844 solve5883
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
    have v5843 : Valid t5843 x := by
      refine push_valid 38 t5777 ⟨negLinear l5777, true⟩ x v5777 ?_
      change 0 < evalLinear (negLinear l5777) x
      rw [evalLinear_neg, e5777]
      exact neg_pos.mpr (hneg 4404 (by decide))
    exact solve5843 x (fun j => hw.nonneg _) (weights_mass w hw) v5843
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
