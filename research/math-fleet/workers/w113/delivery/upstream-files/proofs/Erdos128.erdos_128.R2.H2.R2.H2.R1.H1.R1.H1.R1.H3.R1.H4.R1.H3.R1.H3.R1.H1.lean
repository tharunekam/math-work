import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
def t2140 := AffineClosure.positive t2139 l2139
def l2140 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2141 := AffineClosure.positive t2140 l2140
def l2141 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t2142 := AffineClosure.positive t2141 l2141
def l2142 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2143 := AffineClosure.positive t2142 l2142
def l2143 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2144 := AffineClosure.positive t2143 l2143
def l2144 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2145 := AffineClosure.positive t2144 l2144
def t2146 := AffineClosure.negative t2144 l2144
def l2146 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2147 := AffineClosure.positive t2146 l2146
def l2147 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t2148 := AffineClosure.positive t2147 l2147
def t2149 := AffineClosure.negative t2147 l2147
def t2150 := AffineClosure.negative t2146 l2146
def t2151 := AffineClosure.negative t2143 l2143
def t2152 := AffineClosure.negative t2142 l2142
def l2152 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2153 := AffineClosure.positive t2152 l2152
def t2154 := AffineClosure.negative t2152 l2152
def l2154 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2155 := AffineClosure.positive t2154 l2154
def l2155 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t2156 := AffineClosure.positive t2155 l2155
def l2156 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t2157 := AffineClosure.positive t2156 l2156
def t2158 := AffineClosure.negative t2156 l2156
def t2159 := AffineClosure.negative t2155 l2155
def t2160 := AffineClosure.negative t2154 l2154
def t2161 := AffineClosure.negative t2141 l2141
def l2161 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2162 := AffineClosure.positive t2161 l2161
def l2162 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2163 := AffineClosure.positive t2162 l2162
def t2164 := AffineClosure.negative t2162 l2162
def l2164 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2165 := AffineClosure.positive t2164 l2164
def l2165 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t2166 := AffineClosure.positive t2165 l2165
def l2166 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2167 := AffineClosure.positive t2166 l2166
def l2167 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t2168 := AffineClosure.positive t2167 l2167
def t2169 := AffineClosure.negative t2167 l2167
def l2169 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2170 := AffineClosure.positive t2169 l2169
def t2171 := AffineClosure.negative t2169 l2169
def t2172 := AffineClosure.negative t2166 l2166
def t2173 := AffineClosure.negative t2165 l2165
def l2173 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2174 := AffineClosure.positive t2173 l2173
def t2175 := AffineClosure.negative t2173 l2173
def t2176 := AffineClosure.negative t2164 l2164
def t2177 := AffineClosure.negative t2161 l2161
def l2177 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t2178 := AffineClosure.positive t2177 l2177
def l2178 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t2179 := AffineClosure.positive t2178 l2178
def t2180 := AffineClosure.negative t2178 l2178
def l2180 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,1,-1,1,-1,-1]
def t2181 := AffineClosure.positive t2180 l2180
def l2181 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2182 := AffineClosure.positive t2181 l2181
def l2182 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t2183 := AffineClosure.positive t2182 l2182
def l2183 : Linear 13 := ![1,-1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2184 := AffineClosure.positive t2183 l2183
def t2185 := AffineClosure.negative t2183 l2183
def t2186 := AffineClosure.negative t2182 l2182
def l2186 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2187 := AffineClosure.positive t2186 l2186
def l2187 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t2188 := AffineClosure.positive t2187 l2187
def l2188 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t2189 := AffineClosure.positive t2188 l2188
def t2190 := AffineClosure.negative t2188 l2188
def l2190 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2191 := AffineClosure.positive t2190 l2190
def l2191 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t2192 := AffineClosure.positive t2191 l2191
def t2193 := AffineClosure.negative t2191 l2191
def t2194 := AffineClosure.negative t2190 l2190
def l2194 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t2195 := AffineClosure.positive t2194 l2194
def t2196 := AffineClosure.negative t2194 l2194
def t2197 := AffineClosure.negative t2187 l2187
def t2198 := AffineClosure.negative t2186 l2186
def l2198 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,-1,1,-1,1,1]
def t2199 := AffineClosure.positive t2198 l2198
def t2200 := AffineClosure.negative t2198 l2198
def t2201 := AffineClosure.negative t2181 l2181
def t2202 := AffineClosure.negative t2180 l2180
def l2202 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t2203 := AffineClosure.positive t2202 l2202
def t2204 := AffineClosure.negative t2202 l2202
def l2204 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2205 := AffineClosure.positive t2204 l2204
def l2205 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t2206 := AffineClosure.positive t2205 l2205
def l2206 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t2207 := AffineClosure.positive t2206 l2206
def l2207 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2208 := AffineClosure.positive t2207 l2207
def l2208 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2209 := AffineClosure.positive t2208 l2208
def t2210 := AffineClosure.negative t2208 l2208
def l2210 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t2211 := AffineClosure.positive t2210 l2210
def t2212 := AffineClosure.negative t2210 l2210
def l2212 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2213 := AffineClosure.positive t2212 l2212
def t2214 := AffineClosure.negative t2212 l2212
def t2215 := AffineClosure.negative t2207 l2207
def t2216 := AffineClosure.negative t2206 l2206
def l2216 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2217 := AffineClosure.positive t2216 l2216
def l2217 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t2218 := AffineClosure.positive t2217 l2217
def t2219 := AffineClosure.negative t2217 l2217
def l2219 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2220 := AffineClosure.positive t2219 l2219
def t2221 := AffineClosure.negative t2219 l2219
def t2222 := AffineClosure.negative t2216 l2216
def t2223 := AffineClosure.negative t2205 l2205
def t2224 := AffineClosure.negative t2204 l2204
def l2224 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t2225 := AffineClosure.positive t2224 l2224
def l2225 : Linear 13 := ![-1,1,1,1,-1,1,-1,-1,1,-1,1,-1,-1]
def t2226 := AffineClosure.positive t2225 l2225
def t2227 := AffineClosure.negative t2225 l2225
def t2228 := AffineClosure.negative t2224 l2224
def t2229 := AffineClosure.negative t2177 l2177
def l2229 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2230 := AffineClosure.positive t2229 l2229
def t2231 := AffineClosure.negative t2229 l2229
end W113Vega13.C08

namespace W113Vega13.C08.N2145
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2145
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2145.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x254fe093452e03d08416a8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13102012702]⟩,⟨2,0xc30ef83046007df6b178c,0x100102111100,[.raw 2 0x37df55f 10 0x133012f012c06012e02]⟩,⟨2,0x124974e97ad9e8a29da17c,0x2000100111100,[.raw 2 0x3fdf55f 13 0x12f0201340131012e01250209]⟩,⟨2,0x6cc76890f1729457aeb6e,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020133020904]⟩,⟨2,0x14c327a7b7a0d506418fe,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013302]⟩,⟨2,0x7c6f2df4ec3bfe2f04b82,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0x1c1fccfa786af44a1bdd0,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,0xc617c2facfc59077dbf4,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x7cb9c74ec2eb7d2faae18,0x1010012000111,[.raw 2 0x1df7fd5 10 0x133012f012e06012c02]⟩,⟨2,0x84da2738abcab8aad2580,0x1010010001112,[.raw 2 0x1df7f57 11 0x13002192c012b012a1907]⟩,⟨2,0x43299e60fab15c27697d0,0x110011000211,[.raw 2 0x35f5ff5 8 0x13302012f020904]⟩,⟨2,0x6aed04142d4f5fa4e3e4,0x110012000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x221aaa974f37fa2b7166c,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013102]⟩,⟨2,0x4216f39f98fe2c5a7916c,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x6e88a6c7eb5d975d628a6,0x110010002111,[.raw 2 0x35f7fd5 10 0x13402012f012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2145.length) := [(0x353c7aa0cc430da8edec0,13,13),(0x35bb56abf08ef92e4cb4,13,43),(0x33c6fa278073ad8245994,13,45),(0x24c7a086f5ff3c4b26a7f6,13,46),(0x4c2bd02248062ebc502a0,13,49),(0x37a3a654977d97f271578,14,25),(0x55e44cdeede444b315a92,15,52),(0x74ee7616ca8456885b798,16,35),(0x24e981b0bbb2710be3cc6,16,43),(0x13319472d4918459ae774,16,45),(0x302feb9236dd0bd43823e6,16,47),(0x2fb839bf8f69a776e1a102,16,49),(0x2c320499c33561d62fe7de,16,52),(0x928d745f65914425c0270,17,34),(0x2e1bbdc02e3e075ed47bc,17,44),(0x4109725fa6d893c9d0e50,18,24),(0x753bdb949a46f94ba10f8,18,25),(0x188411e1471d26baecef94,18,39),(0xc73c60542aa13e1e20a4,19,49),(0x90d786e8f422241c6c438,20,20),(0x1a8924ea283757a23b69cc,21,52),(0x9d84428ce9585214a480,22,24),(0x1ca238a08e0c2bc3fc500,22,25),(0x6d6acc6766e39d359a53c,22,39),(0xad982a90bf7551c247082,22,46),(0x3eaaaef52ccd3081e56d0,23,29),(0xffacbcc0c6b0c9979fbfc,23,39),(0x23f23d35f2bf10b8bf5f50,23,44),(0x4c6dd9cdc62854b54074,24,40),(0xd71830a8b1e73e252f92,24,43),(0x304744942db50c91e57d8,24,45),(0x42ad14b8bc0a53523a6e42,24,46),(0x4ea15de039190b4fb08aee,24,47),(0x1d8b60abc4a1c1dd12ec14,24,48),(0x14e665235bef2831d3888,25,26),(0x374e94f6876ae6db12168,25,29),(0x1c3f5a34e221f0487900,25,31),(0xe61f8939bca605d563e,25,43),(0x24647de9d2e8a0688700,25,46),(0x69d19216e397ea7ac4224,25,49),(0x8e964eca8075bf8a226e0,26,45),(0x60fcc2c4c5aade3935a8a,26,47),(0x6aab7b39c14175130febe,27,46),(0x12f29ec7438f6d9dfe738,29,32),(0x4e20400114b9818d25878,29,33),(0xa68f690c73c8cfaeda4e2,29,47),(0xd5a1f708fac3e3ae1fc7a,30,52),(0x10c26baeee604ec4d4ed20,31,35),(0x170d62fe13e6ad1f0a479e,31,39),(0x69145da6665e7c0a2eb5e,31,52),(0x225bb5c4623c1cd388ead8,32,44),(0x198ac1d377456d117be25a,32,52),(0x65cec78f02a8b4aa71d78,33,34),(0x115b52c2de48aba02b13ea,33,44),(0x1ff0726045c634dfdcf732,33,52),(0xfdda0900f6099b11399c,35,40),(0x2499430506ad98943424c,35,41),(0xad29df3d49585a116a08,35,42),(0x42c101b96b285347f91e0,36,42),(0x3ba6aa58b492db2729200,36,43),(0x31f4c58366e0e6603451e,38,44),(0x1b43e6e9a97050cdc9858,38,46),(0x5ee94b953df0b8f72fb9,38,52),(0x4cf84f3e963d62ab2a03a,39,40),(0x9d2bb038bf6411599174f,39,42),(0x928882aefd047c7f2a1f,40,43),(0x2724ebaf4dc72cb7b21d0,40,52),(0x159395d9cb6b55ee41bf,41,43),(0x191bf0e4ad49f3ad0581e,41,44),(0xd50034bb88abfda7d87d,41,49),(0x2982216137b4ec2a5312,42,44),(0x152a6c8ed42d71b329f07,42,51),(0x108222176efa3b0fbeee,43,44),(0x1f70e7bdcc82d72b9c91e,43,46),(0xd30ae84a2a1847f9434f1,43,49),(0x274a0572b758d4c5d7c0bf,46,46),(0x426870be31b8e8e146be3a,48,52)]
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
theorem conclusion : AffineWireTree.Solves t2145 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2145

namespace W113Vega13.C08.N2148
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2148.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x142b5fa,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013302]⟩,⟨2,0x12b446ae,0x1101001010021,[.raw 2 0x177ddfd 6 0x13102012702]⟩,⟨2,0xc659435,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x5a9e633,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020133020904]⟩,⟨2,0x5019aa9,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1340130012c06013302]⟩,⟨2,0x1e66e88,0x1101001020011,[.raw 2 0x177dff5 11 0x13102012b192701261907]⟩,⟨2,0x43f3f80,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1320201340130012c06]⟩,⟨2,0x2fe16cd,0x1010210000111,[.raw 2 0x1df7fd5 27 0x2336283505322830282e012b0f2714240e1d0a1b04144617012c02]⟩,⟨2,0x7225cc,0x101201111000,[.raw 2 0x377d57f 27 0x12c022336283505322830282e012b0f2714240e1d0a1b04144617]⟩,⟨2,0x6fccda7,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2148.length) := [(0xa53ff,0,0),(0x14a5f4,0,1),(0x14a3b8,0,2),(0x14abda,0,3),(0x14b247,0,4),(0x14a9d9,0,5),(0x14a8f3,0,6),(0x14adee,0,7),(0x14aa9f,0,8),(0x14a92e,0,9),(0x14af85,0,10),(0x14af51,0,11),(0x14b11e,0,12),(0xa56b0,1,1),(0x14aafe,1,2),(0x14ac20,1,3),(0x14a9a5,1,4),(0x14ab0b,1,5),(0x14aaf5,1,6),(0x14ac2a,1,7),(0x14ac8f,1,8),(0x14aafc,1,9),(0x14ad35,1,10),(0x14ab97,1,11),(0x14adb6,1,12),(0xa54b2,2,2),(0x14ac1e,2,3),(0x14abf2,2,4),(0x14aa32,2,5),(0x14aa73,2,6),(0x14adc4,2,7),(0x14a937,2,8),(0x14aa55,2,9),(0x14afb6,2,10),(0x14afb8,2,11),(0x14b000,2,12),(0xa552e,3,3),(0x14abda,3,4),(0x14aacc,3,5),(0x14aa3f,3,6),(0x14aa90,3,7),(0x14ac43,3,8),(0x14aa6b,3,9),(0x14aa18,3,10),(0x14a9d2,3,11),(0x14aa86,3,12),(0xa5426,4,4),(0x14ae14,4,5),(0x14ae2d,4,6),(0x14a976,4,7),(0x14ad84,4,8),(0x14ae33,4,9),(0x14a75a,4,10),(0x14a830,4,11),(0x14a6b6,4,12),(0xa54db,5,5),(0x14a9c8,5,6),(0x14abbb,5,7),(0x14a9ae,5,8),(0x14a9dd,5,9),(0x14acad,5,10),(0x14ac27,5,11),(0x14acaf,5,12),(0xa5460,6,6),(0x14abb1,6,7),(0x14ab27,6,8),(0x14a900,6,9),(0x14ac0c,6,10),(0x14ac40,6,11),(0x14ad65,6,12),(0x10d37f5,6,43),(0xa54fc,7,7),(0x14ab02,7,8),(0x14ab95,7,9),(0x14a90e,7,10),(0x14aa08,7,11),(0x14a8d6,7,12),(0xa549d,8,8),(0x14aa9c,8,9),(0x14ad60,8,10),(0x14aa98,8,11),(0x14ac1c,8,12),(0x2e9580c5,8,44),(0xa54af,9,9),(0x14ac25,9,10),(0x14ac25,9,11),(0x14ad3f,9,12),(0x8043e2a,9,32),(0x15f5d5dfc,9,35),(0x1933ccaf,9,36),(0x103d9b2d,9,45),(0x1a241150b,9,46),(0xd4cdb042,9,47),(0x1ebd227a,9,48),(0xe3c3195,9,49),(0xa5363,10,10),(0x14a7e8,10,11),(0x14a6cc,10,12),(0xa5529,11,11),(0x14a716,11,12),(0x1593e76e,11,44),(0xa52b1,12,12),(0x4303f10,12,43),(0x86d482f,13,35),(0x1e29448,13,43),(0xb23b7fa,13,44),(0xa1a124,14,43),(0x127aaf6d,14,44),(0xdf78a8c,15,44),(0x82f71f,16,43),(0xa05995,17,43),(0x1c2f6090,17,44),(0x343b373a,18,39),(0x1ec2a5d,18,43),(0xcbc53ea,18,44),(0x9964d23,19,44),(0x120c4b7e,23,44),(0x1075f13,24,29),(0x5932f87,24,34),(0xcc684a,24,35),(0xa7e1100,24,46),(0x27f034ff,24,48),(0x22331353,24,52),(0xb1a2f1,26,29),(0x8cb1efb,28,39),(0x1c004675,29,35),(0x581f4eb,29,39),(0x3c246fa,29,45),(0xa7cd48b,29,48),(0x20a1437e,29,51),(0x16b9430a,31,51),(0x5f145f6,32,46),(0x2b441fa,33,44),(0x692cb3b6,34,45),(0x4d708ed7,34,47),(0x257bb0d8,34,48),(0x456348a9,34,51),(0x195f42c1,34,53),(0x38577d9a,35,46),(0x2eaaec7e,35,49),(0xe3713e,36,43),(0x7ac6c,37,43),(0x53952,38,44),(0x9c31ee,38,46),(0x420de65,39,54),(0x35bce9,40,43),(0x2e601f,40,45),(0x999dd,40,48),(0x10d38cd,40,49),(0xb24276,43,46),(0x330db49,43,49),(0x12603b3,43,54),(0x79e5c2f5,45,46),(0x254a8456,45,48),(0x2f0dba3,45,49),(0x5ad7c1c8,45,54),(0xbd14d30,46,46),(0x356515dc,46,49),(0x33ad0019,46,51),(0x15e7d4dd,47,48),(0x2f96869a,47,49),(0x1cf35572,48,48),(0x1818c30b,48,49),(0x1d1e9d56,48,52),(0x244c45c0,49,49),(0x287296d,51,51),(0x45771883,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(576,![39,13,33,-2,-40,17,18,-17,12,17,-33,-24,-38]),(0xb20ed,![10,-29,19,-10,-8,4,8,12,-38,7,0,40,-9]),(0x6ffc642,![2,0,2,-1,-2,0,2,1,1,2,-1,-2,-4]),(15791,![19,-5,25,-12,-19,3,16,14,14,20,-12,-21,-40]),(0x73bbf,![13,-1,-8,16,-5,-2,24,2,-40,16,19,8,-8])]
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
theorem conclusion : AffineWireTree.Solves t2148 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2148

namespace W113Vega13.C08.N2149
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2149.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2010a,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1340130012c06013302]⟩,⟨2,19994,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013302]⟩,⟨2,63826,0x111011020011,[.raw 2 0x3575ff5 10 0x136020b020706012f02]⟩,⟨2,14932,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1340201330130012c06]⟩,⟨2,0x432f8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13102012702]⟩,⟨2,0x223a7,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020133020904]⟩,⟨2,40617,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,27924,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12f020136020b020706]⟩,⟨2,64910,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1320201340130012c06]⟩,⟨2,26513,0x110012001111,[.raw 2 0x35f7f55 10 0x1330130012c06013402]⟩,⟨2,20572,0x1000110121100,[.raw 2 0x1fd775f 10 0x12f0207040136020b04]⟩,⟨2,16506,0x1010010001112,[.raw 2 0x1df7f57 11 0x13002192c012b012a1907]⟩,⟨2,25146,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,6550,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13202012c02]⟩,⟨2,0x1ba2d,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,12583,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2149.length) := [(4223,0,0),(8557,0,1),(8240,0,2),(7866,0,3),(7991,0,4),(8000,0,5),(7536,0,6),(7981,0,7),(7584,0,8),(7730,0,9),(7624,0,10),(7823,0,11),(7918,0,12),(3615,1,1),(8175,1,2),(7933,1,3),(9046,1,4),(8279,1,5),(7221,1,6),(7724,1,7),(8149,1,8),(7295,1,9),(7557,1,10),(7892,1,11),(7777,1,12),(35266,1,40),(7032,1,46),(3954,2,2),(7424,2,3),(8524,2,4),(7133,2,5),(8675,2,6),(7280,2,7),(8282,2,8),(8023,2,9),(8215,2,10),(8123,2,11),(7535,2,12),(4107,3,3),(7722,3,4),(7933,3,5),(8639,3,6),(8376,3,7),(7768,3,8),(8755,3,9),(8289,3,10),(7937,3,11),(8377,3,12),(52038,3,40),(0x9ed02,3,53),(3802,4,4),(7615,4,5),(7954,4,6),(7663,4,7),(7806,4,8),(7976,4,9),(7933,4,10),(7841,4,11),(7772,4,12),(3725,5,5),(9254,5,6),(8307,5,7),(7672,5,8),(9017,5,9),(8443,5,10),(8081,5,11),(8260,5,12),(3335,6,6),(8394,6,7),(8468,6,8),(7138,6,9),(7776,6,10),(8083,6,11),(8067,6,12),(38507,6,34),(4376,7,7),(7705,7,8),(8543,7,9),(8228,7,10),(8110,7,11),(8475,7,12),(0x117916,7,46),(4179,8,8),(7988,8,9),(8112,8,10),(8328,8,11),(8014,8,12),(4019,9,9),(7981,9,10),(7641,9,11),(8334,9,12),(0xa16bf,9,25),(0x48131d,9,35),(3908,10,10),(8087,10,11),(8423,10,12),(4274,11,11),(7891,11,12),(0xcb592,11,53),(4057,12,12),(0x63ea3,15,44),(38395,16,44),(14281,17,43),(89943,18,39),(0x6ed0b,18,44),(0x5aa8f,18,45),(0x8ab6d,18,54),(0x54954,19,44),(39451,22,24),(0x229b4,23,44),(13663,24,24),(0x79a6f,24,35),(10775,24,43),(0x60644,24,44),(47245,24,46),(0x10e917,24,48),(0xbe1f5,24,52),(0x21ffc,24,54),(37913,25,29),(38041,27,39),(0x278b2,27,51),(0x5f8c9,29,35),(0x32029,29,39),(7622,29,43),(0x56e8c,29,51),(36557,29,54),(13447,30,44),(0x2315b,31,31),(13080,31,43),(0x6d0a4,31,44),(7239,31,54),(97538,32,34),(0x16334e,34,35),(0x495dbd,34,36),(0xe34c6,34,45),(0x160570,34,46),(0x1a5ebe,34,48),(0xa4c55,34,52),(16224,35,40),(42437,36,43),(21548,36,44),(681,38,43),(0x2ecbb,39,46),(4483,40,43),(10048,40,48),(11995,40,49),(10580,40,51),(27940,43,44),(7272,43,47),(0x1d69f,43,49),(58479,43,50),(18027,43,53),(0x99efc,44,53),(0x1052c0,45,48),(0x10b086,45,49),(0x1b709,46,48),(0xd5c8c,46,54),(0xaeaf9,47,49),(0x1a437,48,49),(0x81472,49,49),(0x22e52,49,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(36268,![3,0,2,-2,-3,2,2,2,2,2,-4,-3,-4]),(906,![13,-2,-15,-10,-8,6,8,22,-1,-23,-4,40,-3]),(111,![8,7,-18,13,-6,2,-9,4,18,-6,40,-9,-38]),(123,![15,-16,-40,26,-4,24,-4,40,-31,32,3,-19,23]),(1493,![7,18,-19,-15,-3,-32,40,-7,-8,24,10,2,-1])]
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
theorem conclusion : AffineWireTree.Solves t2149 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2149

namespace W113Vega13.C08.N2150
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2150.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x62f9e0534d40e61af798,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020133020904]⟩,⟨2,0xda6888e81cd8674cecce,0x2000100111100,[.raw 2 0x3fdf55f 15 0x12f02013501320131012e0125030b]⟩,⟨2,0x11b9513c25a06529e5482,0x1101001010021,[.raw 2 0x177ddfd 6 0x13102012702]⟩,⟨2,0x22f6fcf5f31fa9a5427c,0x1101001020011,[.raw 2 0x177dff5 11 0x13102012b192701261907]⟩,⟨2,0x1f9414cc2a2d8d633156,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x214fc7785d0f3628eada,0x110011000211,[.raw 2 0x35f5ff5 8 0x13302012f020904]⟩,⟨2,0x938aad71dcb28b27a6c,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,0x236678a677df30c7bbec,0x2110010000111,[.raw 2 0x35f7fd5 8 0x132020134020304]⟩,⟨2,0x489d8fc9de12ecd3d548,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13202012c02]⟩,⟨2,0x3b732bab190addf59c14,0x110012000111,[.raw 2 0x35f7fd5 8 0x133020134020304]⟩,⟨2,0x39d8d4ef719c962e0e66,0x1010010001112,[.raw 2 0x1df7f57 11 0x13002192c012b012a1907]⟩,⟨2,0x691b3edffda6e18c4b4,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x8e7a855d3e114a3ce12,0x110012001111,[.raw 2 0x35f7f55 8 0x133020304013402]⟩,⟨2,0x151d93e0ec3df7fd0c6e,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2150.length) := [(0x1399aa286cc67ee39d48,1,40),(0x1ca094be60122d323ac,13,43),(0x950e39fcc61e7220126,13,53),(0x1a49e8b68ea77e9a4a4,16,26),(0x242ef45302972a628a64,16,34),(0x1b91187a207febaf3ee2,16,43),(0x772f7e61ff5cd9df131e,16,45),(0xaf126bff703e8cb41e10,16,47),(0x29c0b61abfb31bf47128,16,48),(0x78b62632fa95f8f312de,16,50),(0x3a0d1209e09c376384880,18,39),(0xfa70e1eb659239ab6a34,18,44),(0x814d299327b2c568676e,18,49),(0x3c8069bc9f14a03ff9d0,20,20),(0x13ae165da2a2bf68d820,20,39),(0x1e5a4785d21479fc6dea,20,45),(0x3db009bb273c4026f178,20,48),(0x1030973963033b19d6e4,21,29),(0xa6d99e46081b772d08a2,21,53),(0x1f4eac2931544a2d917e,22,45),(0x1648a9c7ff27588f0e068,22,46),(0x3cb92072326825ba7b22,23,44),(0x100ee15224ed6431038,24,29),(0x6b60a97a1293c1e8a894,24,34),(0x1a9ce855f2ff0cb543e,24,40),(0xa983a5d1d3785c650a2,24,43),(0x55125b7ee0a7b4d67f44,24,45),(0x269a0ea4f0b5e6eaa76d4,24,46),(0x288cf5dbe2eb578e8be6c,24,47),(0x4b4b27458cb5bdf1c7ac,24,52),(0x374fa20c562b6f44694,25,42),(0x20fa175f115f8036f312,25,46),(0x2712d7d175e96c339182,25,49),(0x9de1fa27969e1403f1fc,26,34),(0x96a42372a20bb71f7cb0,26,46),(0x3226e5733c550da2529c,26,48),(0xb6184d9511d4ce362674,27,36),(0xbaea412c8a540bfcfa2e,27,39),(0x2bc6835256c93d0bb7f4,29,31),(0x100ee15224ed6431038,29,32),(0x2b3af4b797d616844fa4,29,39),(0xa6b8447741eabecc096,29,43),(0x2fb62c377e20655a2e52,29,47),(0x1a4d5f26da6a0466d57d6,29,52),(0x76c2214c2092c402db68,30,34),(0x541bc9c96809221b88a2,30,50),(0xc2fd584a847eb03a6328,30,53),(0x1857fd302157196c09aec,31,34),(0xb8b181504ded0c827340,31,39),(0x6acd4752f6f14196996a,31,51),(0x2d7f8a52c6de6b6b068,31,53),(0x80a0fa6eee0049a3c6b4,32,44),(0x97056989b887e98e05d0,33,34),(0x8ebd21c3aa7a6fafeae,33,44),(0xf43d71d52fa82df53916,33,53),(0x778c39c4cb9b46e2630,34,38),(0x18d03267746aabbfe3ea,35,40),(0x337c2d02fbf9593191fa,35,41),(0x1235a15bb4fbae389d72,35,42),(0x1c027234b552deacca82,36,43),(0x48ab54acb297c93622,38,43),(0x2ca5c71e0b7c140d1044,38,53),(0x1eedc5aa75cab0f2e7da,39,42),(0x5b6a4503fd28dca1bb3,40,43),(0xc9409c650f6c440a7e6,40,49),(0x4923e2ed1c0ab46f0a,42,44),(0x481871498b33fedf740,42,51),(0xfe416c342d8f5757333,43,46),(0x13496c49ed725ad5f2a6,43,48),(0x72ce924f602977d507ea,43,49),(0x2c19be90e25b3dad812,43,53),(0x2a45ccd766d08ce503af3,45,49),(0x141f551cc8720c37fa668,45,50),(0x1f8de2917ccc0f086ac2b,46,53),(0xde39866dff97a691ceb9,48,53),(0x382d601cdf00e967e66c3,49,49),(0xd0d98cbf9433ddc7131,50,50),(0x107c75efa1653217538c1,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2150 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2150

namespace W113Vega13.C08.N2151
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2151
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2151.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x79d4be0140131d8ede,0x1001200111000,[.raw 2 0x1f7f57f 29 0x133021932072b012a012602de240a210a1f461e501b0a193c0e039017]⟩,⟨2,0x466c309a6934f02740,0x2001100111000,[.raw 2 0x3f5f57f 8 0x133020132020604]⟩,⟨2,0x8b243621095312bf3e,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020132012e012c06]⟩,⟨2,0x7ef1a8144fd8a02ca6,0x1101001010021,[.raw 2 0x177ddfd 6 0x13102012702]⟩,⟨2,0x1cb9534a4fe3b64526,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13202012c02]⟩,⟨2,0xc44afc007a09a3ce8,0x1010010001112,[.raw 2 0x1df7f57 11 0x13002192c012b012a1907]⟩,⟨2,0x200bf0101e060bc426,0x110211000111,[.raw 2 0x35f5fd5 29 0x1932072b012a012602de240a210a1f461e501b0a193c0e039017013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2151.length) := [(0x295382a79e445f7a4c,1,16),(0x1004f1ef67c76c3870c,9,25),(0x54a70106dc8ab047c0,9,32),(0x1b26cfce241a04874c,9,38),(0xe3b0e0c4ded28ee36,9,42),(0x480d8433beff9cc7b60,9,46),(0x328fd75032569c9948,11,30),(0x183979954528974ff0,13,13),(0xd04384681a59afdb50,13,35),(0x54dc28081e140d2d0,13,43),(0xa7a2a72ea42323a2a2,13,45),(0x71bcf3ec39791e8dc4,13,49),(0x17e8a86ed5e22a78100,14,35),(0x4a16a4d5985ff8f2a,16,43),(0x6f0dabf1d8e359390,16,44),(0x444c89168295f14de6,16,45),(0x1423f7ef56f7332152,16,48),(0x17271382bf9dfdcbd2,16,49),(0x4fd38129a8c2e2cfa,17,43),(0x2328f678b58a75b160,18,48),(0x7bb5217cdf1c1d248,18,49),(0x1365b51d8adceff936,19,39),(0x599a9bbab9ce1874c8,19,44),(0x13be437336ab3a213a,20,51),(0x4558cf2be2b535ddc,21,29),(0xa6b78adc6c97219624,21,35),(0x456245be20e8e66a40,21,51),(0x72e3dc88e07ffd8b14,22,45),(0xce382eb487cb34a0c,22,49),(0x49e8c3186bec60e85a,23,44),(0x4f93665eac08664a84,24,34),(0x6b4cb3819ae4eca6,24,40),(0x7f9ce75460e0f75f0,24,43),(0x9bf4235cfd70c5e10c,24,46),(0x178e2222a8f49b8c82,24,50),(0xd5e6ffb742c7f18104,24,51),(0x7e353d47d40123ce0,25,29),(0x128111399058ccc86c,25,35),(0x13810fe212de27a796,25,45),(0x70c045fa556f2a509a,25,48),(0x17e1823926d72915b4,25,51),(0x163873b20dcc71f83a8,26,35),(0x966ae09435977e4b34,26,36),(0x621f23ae77bc98e3d8,26,49),(0x20833fafb58b5cc6c2,26,51),(0x1bbc3f53a9063be948,27,35),(0x7e353d47d40123ce0,29,32),(0xae305bbdfacac6bc8c,29,35),(0x79d6234378b96a390,29,43),(0x69def0ef78aba6b56a,29,46),(0x1116fec2ceaf724d77c,30,31),(0xb41f147a97a873d5a,30,39),(0x15063b5d6610ad4b00,30,50),(0x2b8ac522c6ad4153d6,31,43),(0x9b3f2e89bf91e75c5a,31,44),(0x13e75f9ae09b257e37e,31,45),(0xd0c10997774b4fa1a0,32,34),(0x199c530fbe36c37aa82,32,44),(0x3c8faff52ce57a47d8,32,46),(0x7370f8011b901d9168,32,48),(0x3fa7c17eb4b3ff6222,32,49),(0x30fe8ca5f0399b6320,33,35),(0x11079f8c72ff3a5762,33,48),(0x17fce4a81ae83e6580,33,49),(0xec0be044a7d37ac428,33,51),(0x24616496224d6427ade,34,47),(0x11ca35e466d7f52268,35,41),(0x2d428e5695f91930,38,43),(0x30060bd231d4bdf87f,39,42),(0x16047f8ccd5ca289745,39,47),(0x1fafc96434b0a857f,40,43),(0x2ff4c07cfed6e5c455,40,45),(0x372569e604da8f35f,40,49),(0x18d5328369a9ea150,41,43),(0x2cff86efeaf9b36325,41,44),(0xcb9b611773fa67f7,42,43),(0x835c07a10c011a631,42,44),(0x1be28a387509ac00b4,43,49),(0x8caa7b24683977deb3,44,47),(0x5484dfd76f6cc0146e,45,48),(0x1be77e5781dd21d3e33,45,49),(0xd3730cbd096dc9057c,47,48),(0x175da7e5e7adca12a9a,47,51),(0xc1ef9289e73906ff88,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2151 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2151

namespace W113Vega13.C08.N2153
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2153.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xbc8da80317093d6290,0x1001200111000,[.raw 2 0x1f7f57f 27 0x133020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x9e569c6e42f1074930,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0xa12e0a06e3603d86e0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13102012702]⟩,⟨2,0xb80339c975c3b83b0,0x1101001020011,[.raw 2 0x177dff5 11 0x13102012b192701261907]⟩,⟨2,0x2b9b2f17ee31becd0,0x1110010001112,[.raw 2 0x15f7f57 13 0x130020b041932012b012a1907]⟩,⟨2,0x3ec3d457c4a7b285a0,0x1110010002111,[.raw 2 0x15f7fd5 8 0x130020b04013202]⟩,⟨2,0x7cad916a3b8bb3ff0,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13302492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0xbd15c3963aab49cb0,0x110211000111,[.raw 2 0x35f5fd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013302]⟩,⟨2,0x164b4380cc0e580bb0,0x1101110002,[.raw 2 0x3f5d5ff 13 0x1932012b012a19070130020b04]⟩,⟨2,0x2c6ebcda46d0934b0,0x1101211000,[.raw 2 0x3f5dd7f 31 0x13202492b262a0dd62314200a1e141a0a160a1205da1002e80e140d0ea117]⟩,⟨2,0x61f90a0c16df23d40,0x1101210001,[.raw 2 0x3f5ddfd 13 0x1932012b012a1907012d020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2153.length) := [(0x2fee33cd46f0117960,7,32),(0x768ba445fe025e8520,9,25),(0x2897a0fd067bda9ff0,9,38),(0x1b2c510e56b4153900,9,40),(0x27d72dc039d8834b50,9,42),(0x2103148ddb41df31110,9,46),(0x14181a77af21b7736e0,11,30),(0xa18fad38072672aa80,11,32),(0xc9633ebdc130b1ba0,11,41),(0x9652d84497a66ed40,11,43),(0x9960a5c416336b1e0,13,13),(0x8a216c5b0e0bdcfa0,13,29),(0x15585aceb1bb02bc420,13,35),(0x9d0ac4e1384c95eb6,13,43),(0xb27f6c02dd14b6ab10,13,45),(0x2d8c52d4dda9e343c0,13,48),(0xa46cee79eea0b39800,13,49),(0x7472000a6ff022a0,14,29),(0x2fd43a190193e3c38,14,43),(0x5ef850b4d21cd20410,14,50),(0x3b24f6ec1d5e074b8,15,43),(0x7abba13d583164160,16,39),(0x2d339ae7108e45548,16,43),(0x70ea93b6103f5d940,17,43),(0x898167ff7c98f7c2e,18,43),(0x9cf8fa4b6184642a0,19,39),(0x44d097479d5453990,21,50),(0xf6e8b3e8298ad73180,22,35),(0x114f727ad7a22307c20,22,45),(0x2119925ca5b0e4a050,22,49),(0x283364b38371a40020,23,50),(0x8a216c5b0e0bdcfa0,24,25),(0x488c7bc65fc2a84b00,24,36),(0x24cd71f5178d8b3f0,24,40),(0xb54021d6884928e0,24,42),(0x140c04c7c34d4f3d580,24,46),(0xb3e364481fcc9be080,24,51),(0xf3f396908278e240,25,26),(0x27f610bcc5b6418c20,25,44),(0x2b54c15c21641293f0,25,45),(0x966f2e3b5656a30540,26,35),(0x23a0643f8249df6f00,26,36),(0x7eb890414dea12acf0,26,47),(0xc0b5989916fc66cc20,26,49),(0x81de9dc48d5cda3b60,26,51),(0x1cd6622c82447a73100,27,35),(0xce69ec02a4455f9e0,27,43),(0x7977523824f0a50b50,28,49),(0x62490c42a30052e2a0,29,35),(0x91214ed541a4c280,29,43),(0xcdfc6b74fe0e277740,29,46),(0x1763fe767f03f2ff900,30,31),(0x1978d06756352cc4f0,31,39),(0x2a0690ab01376926d0,31,43),(0x8e864afafc4101b150,31,45),(0x2c4a4198b1e7650e20,31,47),(0x877adc61e0e4ab97c0,32,34),(0xd51c26ca877d162b90,32,44),(0x101f254a6684c66400,32,49),(0x1da30396b20d9dc190,33,44),(0xf733f5fbcab20bb590,33,51),(0x8355461c1c85ae880,34,42),(0x34a1ec51688d4195010,34,47),(0x10cfa2108929191000,35,41),(0x23e08e4afe5ffe0c50,38,50),(0x366811ac91f103c8b8,39,42),(0x167b1d4f52e2f49cb80,39,47),(0x1ee515e1bf3779999,40,43),(0x3c66b1548d18162f80,40,45),(0x60721508a4d691f8,40,48),(0xa9879416d483af260,40,50),(0x2113a6c748073f638,41,43),(0x2cd2da02afcb833720,41,44),(0xb548313e896ba0c50,42,50),(0xb0d98d3a9cd842b45,43,49),(0x4ded2ca22612e0d2c8,44,47),(0x4ded2ca22612e0d2c8,45,48),(0x297103ad071f16ed1c0,45,49),(0x1aececa823afc61a938,47,51),(0x85a0fa73ccdaaf41a0,48,51),(0xa609db347feb89a230,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2153 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2153

namespace W113Vega13.C08.N2157
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2157.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xb25bff0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020133020904]⟩,⟨2,0x2d53da3,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x2b20e81,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013302]⟩,⟨2,0x5f725c0,0x1101100111200,[.raw 2 0x175f57f 10 0x12f020b020906013602]⟩,⟨2,0x78e3ed1,0x1001102111000,[.raw 2 0x1f5f57f 17 0x13501320130012f012c0125020d013302]⟩,⟨2,0x14c3100b,0x1101001010021,[.raw 2 0x177ddfd 6 0x13102012702]⟩,⟨2,0xada734,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x135020127020b04]⟩,⟨2,0x1be297b,0x1001001020011,[.raw 2 0x1f7dff5 13 0x13502012b19270126320b1909]⟩,⟨2,0x3bbe4e4,0x1110012000111,[.raw 2 0x15f7fd5 15 0x23301310130012f0125020b013202]⟩,⟨2,0x233c33f,0x110110101120,[.raw 2 0x35d775f 8 0x127020b04013502]⟩,⟨2,0x49d080,0x110110121100,[.raw 2 0x35d775f 13 0x12b19270126320b1909013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2157.length) := [(0x117bf8,0,0),(0x22f595,0,1),(0x22f5d0,0,2),(0x22f833,0,3),(0x22fb45,0,4),(0x22f8a9,0,5),(0x22f62f,0,6),(0x22f886,0,7),(0x22f97d,0,8),(0x22f856,0,9),(0x22f7f5,0,10),(0x22f610,0,11),(0x22fb0a,0,12),(0x117cab,1,1),(0x22f899,1,2),(0x22f9e6,1,3),(0x22f4f4,1,4),(0x22f8a9,1,5),(0x22f9eb,1,6),(0x22f837,1,7),(0x22f7b2,1,8),(0x22f8ef,1,9),(0x22f90a,1,10),(0x22f9f7,1,11),(0x22f829,1,12),(0x117c0a,2,2),(0x22f8d9,2,3),(0x22f751,2,4),(0x22f6e8,2,5),(0x22f83b,2,6),(0x22f818,2,7),(0x22f802,2,8),(0x22f87c,2,9),(0x22f949,2,10),(0x22f93f,2,11),(0x22fa60,2,12),(0x117bb1,3,3),(0x22f6ba,3,4),(0x22f929,3,5),(0x22f772,3,6),(0x22f81f,3,7),(0x22f783,3,8),(0x22f7bf,3,9),(0x22f7ce,3,10),(0x22f734,3,11),(0x22f77f,3,12),(0x13e20c2a,3,37),(0x1b6f470,3,38),(0x117cf6,4,4),(0x22f823,4,5),(0x22f81b,4,6),(0x22f891,4,7),(0x22fa46,4,8),(0x22f7fb,4,9),(0x22f6c6,4,10),(0x22f772,4,11),(0x22f64d,4,12),(0x117bb6,5,5),(0x22f991,5,6),(0x22f73d,5,7),(0x22f603,5,8),(0x22f869,5,9),(0x22f8e2,5,10),(0x22f9e2,5,11),(0x22f80d,5,12),(0x117b19,6,6),(0x22f80a,6,7),(0x22f7ec,6,8),(0x22f7c9,6,9),(0x22f816,6,10),(0x22f5f6,6,11),(0x22f98a,6,12),(0x117bec,7,7),(0x22f778,7,8),(0x22f7d0,7,9),(0x22f82d,7,10),(0x22f83a,7,11),(0x22f81a,7,12),(0x164bb163,7,47),(0x117bd0,8,8),(0x22f77d,8,9),(0x22f7d0,8,10),(0x22f816,8,11),(0x22f7e0,8,12),(0x117bfc,9,9),(0x22f7c9,9,10),(0x22f7b2,9,11),(0x22f7be,9,12),(0x435af5da,9,18),(0x70de25a2,9,37),(0x144f9e6,9,40),(0x6c7659ef,9,47),(0xf6fbdc9f,9,53),(0x117be4,10,10),(0x22f7b6,10,11),(0x22f6c7,10,12),(0x117ad1,11,11),(0x22f910,11,12),(0x58f4651,11,32),(0x1307355b0,11,36),(0x1d756e5d,11,49),(0x3cf63408,11,51),(0x2f6fec6c,11,53),(0x11798f,12,12),(0x5de0c28,12,43),(0xccce417d,12,50),(0xb90df20,14,34),(0x863d72,14,52),(0x1a9bcd3d,16,34),(0x16d3032,16,43),(0x254c6d17,16,48),(0x925af12,16,50),(0x33a16a73,18,39),(0x4157e70,18,43),(0x24eaa14d,18,44),(0x50acba2a,18,45),(0xc20b4f1,18,51),(0x61a73da,20,50),(0x7730bc,24,32),(0x274f5dde,24,34),(0x330d567e,24,35),(0x2c60d3,24,38),(0x6ee722,24,40),(0x28829ff,24,45),(0x8ac2461,24,47),(0x118ea883,24,48),(0x8144217,24,50),(0xeb88729,24,53),(0x207c2b8c,29,34),(0x1de84afb,29,35),(0x6019ae,29,43),(0x4ea54e1,29,47),(0xdf0b181,29,48),(0xb549e5f,29,50),(0xadfaab,32,34),(0x15e96e43,32,44),(0x55faaa7,34,38),(0x315101be,34,47),(0x2c394336,34,48),(0x4390bb7,34,53),(0x8095a290,35,52),(0x70f0330,35,53),(0x97e74b,36,43),(0x3c52aa82,36,44),(0x1324fe3,37,43),(0x638a0e8,37,50),(0x2e76da,38,48),(0x1ffa96,40,43),(0x31dcf87,40,44),(0x53db00,40,51),(0x10dc944,40,54),(0x7f1532,41,48),(0xea3891,41,50),(0x3cfc14,43,47),(0x242b428,43,49),(0x41b67b7,43,53),(0x1bdb1e28,44,49),(0x3baf86a0,44,53),(0x1db5d278,45,46),(0x193714ab,45,48),(0x52f4d3e9,46,52),(0x221a2de4,47,48),(0x1759f2c7,47,52),(0x16d228c2,47,53),(0x25ff4d5e,48,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x76cd0,![11,8,19,-7,-32,18,11,7,9,-3,-9,0,-40]),(0x1700e606,![0,0,2,0,-2,0,0,1,3,0,1,0,-4]),(0x15a579,![24,-25,5,-11,38,-40,-2,-2,11,-9,-7,1,-6]),(0xa96027f,![1,2,0,0,-4,1,2,1,1,-2,1,0,-4]),(0x7987a,![5,23,-2,0,-35,15,22,7,11,-15,5,0,-40]),(0x7eda0,![37,-26,-4,8,20,-40,31,-7,-8,-1,1,36,-27])]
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
theorem conclusion : AffineWireTree.Solves t2157 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2157

namespace W113Vega13.C08.N2158
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2158.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x150f38f5e9c46003410,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020133020904]⟩,⟨2,0x93c5fcafd5b441c8b0,0x1100100111200,[.raw 2 0x17df57f 12 0x12f020b0401340133013206]⟩,⟨2,0x2c409e1f1781c982000,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x32aec4e29c54fb7ba50,0x1101001010021,[.raw 2 0x177ddfd 6 0x13102012702]⟩,⟨2,0x8ab37fa4dcb2b16290,0x1001102111000,[.raw 2 0x1f5f57f 15 0x23201310130012f0125020b013302]⟩,⟨2,0x60645c7d92a208b550,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x135020127020b04]⟩,⟨2,0x61c042898f16261ae0,0x2101100111000,[.raw 2 0x375f57f 10 0x136020133012f012e06]⟩,⟨2,0x20baf95bd46dbd48e10,0x1101100112000,[.raw 2 0x175f5ff 10 0x1360201330132013006]⟩,⟨2,0xec73bcc5f802e11e40,0x1001001020011,[.raw 2 0x1f7dff5 13 0x13502012b19270126320b1909]⟩,⟨2,0xca1beeefb3e9b70a90,0x1101210001,[.raw 2 0x3f5ddfd 13 0x1932012b012a1907012d020b04]⟩,⟨2,0x16d8deb7b9cafc6e6c0,0x1110010002111,[.raw 2 0x15f7fd5 8 0x130020b04013202]⟩,⟨2,0x455d7cc64aa9648500,0x1110010001112,[.raw 2 0x15f7f57 13 0x130020b041932012b012a1907]⟩,⟨2,0x16ebd3d7241efe7820,0x110110121100,[.raw 2 0x35d775f 13 0x12b19270126320b1909013502]⟩,⟨2,0x25f3d5b17dc7bfcc60,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013102]⟩,⟨2,0x5610b5bdbc18c147c0,0x1201111000,[.raw 2 0x3f7d57f 10 0x1320201340224020b06]⟩,⟨2,0x1398ec1acabcd44b0,0x2101111000,[.raw 2 0x3fdd57f 8 0x132020134020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2158.length) := [(0x166e76c3ee5471768e0,3,32),(0x95eb8739d1ff832840,7,32),(0x1b40332e5282d5a09d0,9,40),(0x1dfbe7d85d331a3b40,13,13),(0x3551e81fa961751fa40,13,35),(0x40e15ddceb1a7620070,13,49),(0x185e9c104dcf694c730,13,53),(0x7c516650a8563cad380,14,35),(0xc839fbe17030131d40,15,48),(0x29f73bf0d23e9833990,16,39),(0x35fd55be4f9231dc8c,16,43),(0x4e77e176b470764ab0,17,43),(0x78c324bb4e19cf281b0,18,39),(0x695a35d96240dfa640,18,44),(0x3f8b22f81ad77e70c,19,43),(0x3a0b94d29ece7b28f60,19,50),(0xa4fb573f7c58761400,20,35),(0x3367e57dcab451be630,20,45),(0x2dec4570228a5a45b60,21,50),(0x301a031922ad106b4e0,21,52),(0x1536629ce87298c3ee0,22,45),(0x18014af4ded8b2287e0,22,48),(0x41c81fa40c1928fc060,22,53),(0x29fa24ec35d930498d0,23,50),(0x1dfbe7d85d331a3b40,24,24),(0x30e05289c91b43b1c0,24,40),(0x10288ec017812cef00,24,42),(0x3bfd85e24d4318da8,24,43),(0x6a67fb6f4e3a92c9b0,25,45),(0x5ce65198c8c6a8c700,25,53),(0x18482a405b32b3c1140,26,34),(0x24faeeb87502182ae80,26,35),(0x2008ab4f09a67230210,26,45),(0x42ffc883ad1aa193380,26,47),(0x1fb67e9038ae2f34ee0,26,48),(0x4b3f78178c3e2b528e0,26,53),(0x37d3b89154c4320b540,27,35),(0x7f97b0e304170f4cb0,28,50),(0x3802cb337b3506c040,29,30),(0x475cb18c101bba3800,29,31),(0x405754a817584939880,29,35),(0x217804f899e92c1748,29,43),(0x6681dff03834a3fcd0,29,44),(0x34a1b64efae82beb840,30,31),(0x15f6199fd25d8a7c40,31,32),(0x155462cd82325d56b20,31,39),(0x69bb03c798267d5042,31,43),(0x33f98283a0a4e2c6650,31,51),(0x13af735979107a43b0,32,48),(0x2828d0d8e2cc91c4000,32,54),(0x1b57a18f4d9e6e25fa0,33,44),(0x881ebbb45a884ea260,34,42),(0x851c95c0444c5bcede,36,43),(0x3187616f5b6b8aa840,38,46),(0x12371ad8c3a43ab5368,38,50),(0x131a100b8b51591b48,38,52),(0x17f6884cad430b1b60,38,54),(0xa1328f3c399ee71ea0,39,42),(0x54091bab5360db81958,39,47),(0x19369c96356085cf0e,40,43),(0x7b895839fbda0fc1d0,40,44),(0x15e7ac45ce07fb0b520,40,45),(0xc4f419b6b037aa60b0,40,51),(0x7493890f0fc081399,41,43),(0x27bb7c0d1c7369e938,41,45),(0x21609f7707ef750eb0,41,48),(0x65fc4e6b88d31dca18,41,50),(0xc2237607ef276fac0,41,53),(0x1e374e0de18423cde8,41,54),(0x1e581302cfb469176,42,43),(0xdaa18c8e360a1d8dc8,42,50),(0xad98193e1a7ae5f7e0,42,51),(0x5e7920cb4d99d5be48,42,52),(0x33c88cb4c31880e17f,43,47),(0x8329f582e6e3fa1302,43,49),(0x526e0694dfb342b3de,43,53)]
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
theorem conclusion : AffineWireTree.Solves t2158 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2158

namespace W113Vega13.C08.N2159
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2159.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x81f78d4,0x1100100111200,[.raw 2 0x17df57f 12 0x12f020b0401340133013206]⟩,⟨2,0xaa620c2,0x1001100111200,[.raw 2 0x1f5f57f 10 0x134012f012c06013302]⟩,⟨2,0x550ca87,0x1001102111000,[.raw 2 0x1f5f57f 17 0x2320131022f012e01250203030d013302]⟩,⟨2,0x2db7851,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x1d1e89d,0x2100100111100,[.raw 2 0x37df55f 8 0x12f020b04012e02]⟩,⟨2,0xc21c62d,0x1101001010021,[.raw 2 0x177ddfd 6 0x13102012702]⟩,⟨2,0xaa9f74e,0x1101001020011,[.raw 2 0x177dff5 11 0x13102012b192701261907]⟩,⟨2,0xc55d18,0x1110010001112,[.raw 2 0x15f7f57 13 0x130020b041932012b012a1907]⟩,⟨2,0x2dab429,0x1110012000111,[.raw 2 0x15f7fd5 15 0x23301310130012f0125020b013202]⟩,⟨2,0x2f244fc,0x2010110101100,[.raw 2 0x3dd775f 10 0x135012f012e06013102]⟩,⟨2,0x118dcbc,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402012c02]⟩,⟨2,0x4a2ffe,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,0x15e482,0x1010010001112,[.raw 2 0x1df7f57 11 0x13002192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2159.length) := [(0x423af,0,0),(0x847da,0,1),(0x8488a,0,2),(0x84594,0,3),(0x844b5,0,4),(0x845ac,0,5),(0x8480c,0,6),(0x847e4,0,7),(0x846ea,0,8),(0x8476b,0,9),(0x846ca,0,10),(0x845f8,0,11),(0x8444a,0,12),(0x42723,1,1),(0x84494,1,2),(0x845b0,1,3),(0x84363,1,4),(0x84b92,1,5),(0x845f2,1,6),(0x8435c,1,7),(0x84688,1,8),(0x84693,1,9),(0x8472c,1,10),(0x84568,1,11),(0x844c8,1,12),(0x4239b,2,2),(0x84666,2,3),(0x84824,2,4),(0x844b9,2,5),(0x8479c,2,6),(0x847c2,2,7),(0x8469e,2,8),(0x84638,2,9),(0x84604,2,10),(0x84752,2,11),(0x845d8,2,12),(0x4243b,3,3),(0x84822,3,4),(0x8471f,3,5),(0x84616,3,6),(0x846b6,3,7),(0x84718,3,8),(0x84516,3,9),(0x8454a,3,10),(0x8482c,3,11),(0x84888,3,12),(0x237543da,3,47),(0x42505,4,4),(0x84492,4,5),(0x8450d,4,6),(0x84804,4,7),(0x8465f,4,8),(0x84524,4,9),(0x845ab,4,10),(0x847cd,4,11),(0x84a14,4,12),(0x42581,5,5),(0x84556,5,6),(0x84407,5,7),(0x84698,5,8),(0x84687,5,9),(0x84736,5,10),(0x84634,5,11),(0x84729,5,12),(0x424d2,6,6),(0x8481a,6,7),(0x8477c,6,8),(0x847df,6,9),(0x846c2,6,10),(0x846dc,6,11),(0x843a4,6,12),(0x42446,7,7),(0x84720,7,8),(0x846aa,7,9),(0x845f6,7,10),(0x8476a,7,11),(0x84630,7,12),(0x2dc89d3,7,47),(0x42370,8,8),(0x846a2,8,9),(0x84648,8,10),(0x84742,8,11),(0x84692,8,12),(0x4249b,9,9),(0x848f7,9,10),(0x8456b,9,11),(0x8451a,9,12),(0x27b1af6f,9,35),(0x42466,10,10),(0x8454a,10,11),(0x84630,10,12),(0x42410,11,11),(0x847ce,11,12),(0x425e8,12,12),(0x15aa199,12,43),(0xb788563e,12,50),(0x256fa1ed,13,48),(0x235b2c3,14,52),(0x5217c8a,16,34),(0xbdb881,16,43),(0x3f20b673,18,39),(0x37fcbfb,18,43),(0x1529e650,18,44),(0x3af8687c,18,45),(0x23bf8a76,18,50),(0x16ff59f2,18,51),(0x10a0e7e6,18,52),(0x115a3e4f,18,53),(0x47342e3,24,29),(0x3b4347dc,24,34),(0x2b4516e6,24,35),(0xa29c95,24,38),(0x54a489,24,40),(0x22381d,24,43),(0xa8d5d03,24,47),(0x5ab094f,24,48),(0x8b6cb05,24,50),(0x42959aa,25,48),(0xf23755,25,50),(0xc99525c,29,34),(0x9b71e81,29,35),(0x126d62d,29,43),(0x5ca5ab2,29,49),(0x2231d0c0,29,50),(0x82af90f,29,51),(0x3e80683,29,52),(0x2652d3c,31,31),(0x5bb7426,32,49),(0x3204332b,32,53),(0x760ab84,34,38),(0x21bda8f4,34,47),(0x2fc907da,34,48),(0x29d0866b,34,52),(0x52152cc8,35,46),(0x1913ac8c,35,49),(0x1a7dfb56,35,52),(0xd3aa36f1,36,53),(0x2a8191f,37,43),(0x372a219,37,48),(0x3c4bb696,37,50),(0x108cf923,37,52),(0x36324ec,38,50),(0x2043fa,40,43),(0x5aa5736,40,49),(0x161b53d,40,50),(0x1a05b0e,41,49),(0x968ae4,42,49),(0x932a81,42,52),(0xa6aa21,43,44),(0x2455e6d,43,47),(0xd03320,43,49),(0x654dffd,44,46),(0x292c3e17,45,46),(0xfd848aa,45,48),(0x7f1fec91,46,50),(0xf561fe7,46,51),(0xabfca0c4,46,52),(0x924b94cc,46,53),(0x582732cd,47,48),(0x82b09af6,47,49),(0x8da5113c,47,50),(0x95a5a632,47,52),(0x73ed59a3,49,49),(0x49591b7c,49,50),(0x7783ddc,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1057d7,![12,-40,17,0,12,-35,20,25,4,0,-9,9,-11]),(0x59afd,![15,3,-3,-30,-26,-6,16,-2,-6,40,35,-27,-32]),(0x450906a,![2,4,0,-1,-3,1,2,0,1,0,-1,0,-4]),(0x108a5a,![19,38,2,-6,-33,14,23,-3,7,-1,-10,-1,-40])]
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
theorem conclusion : AffineWireTree.Solves t2159 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2159

namespace W113Vega13.C08.N2160
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2160.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x345bf,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020133020904]⟩,⟨2,0x19b28,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013302]⟩,⟨2,0x1e03c,0x1001102111000,[.raw 2 0x1f5f57f 17 0x2320131022f012e01250203030d013302]⟩,⟨2,62584,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,2310,0x2100100111100,[.raw 2 0x37df55f 8 0x12f020b04012e02]⟩,⟨2,0x56603,0x1101001010021,[.raw 2 0x177ddfd 6 0x13102012702]⟩,⟨2,21415,0x1101001020011,[.raw 2 0x177dff5 11 0x13102012b192701261907]⟩,⟨2,31037,0x1110012000111,[.raw 2 0x15f7fd5 23 0x323432331930322f192e012b01290a10280e6413013202]⟩,⟨2,14876,0x1011012000111,[.raw 2 0x1d77fd5 23 0x53305320530052f052e021d02180215040e0f13013402]⟩,⟨2,25431,0x1011010002111,[.raw 2 0x1d77fd5 8 0x130020904013402]⟩,⟨2,15975,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013102]⟩,⟨2,29918,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2160.length) := [(2162,0,0),(3968,0,1),(4345,0,2),(4240,0,3),(3793,0,4),(4422,0,5),(4295,0,6),(4386,0,7),(4251,0,8),(4194,0,9),(3944,0,10),(4022,0,11),(3617,0,12),(2065,1,1),(4317,1,2),(4252,1,3),(3923,1,4),(4235,1,5),(4072,1,6),(4304,1,7),(4255,1,8),(4100,1,9),(4148,1,10),(4008,1,11),(4077,1,12),(2288,2,2),(4087,2,3),(3285,2,4),(4412,2,5),(4462,2,6),(4421,2,7),(4312,2,8),(4222,2,9),(3987,2,10),(4207,2,11),(3212,2,12),(2009,3,3),(4112,3,4),(4017,3,5),(4209,3,6),(4050,3,7),(3983,3,8),(4189,3,9),(4120,3,10),(4289,3,11),(4107,3,12),(66874,3,14),(2689,4,4),(3640,4,5),(3677,4,6),(3546,4,7),(3755,4,8),(4263,4,9),(4351,4,10),(4162,4,11),(5627,4,12),(2144,5,5),(4375,5,6),(4311,5,7),(4126,5,8),(4084,5,9),(3975,5,10),(4175,5,11),(3540,5,12),(2133,6,6),(4449,6,7),(4314,6,8),(3941,6,9),(4034,6,10),(3993,6,11),(3546,6,12),(2140,7,7),(4233,7,8),(4171,7,9),(3990,7,10),(4240,7,11),(3347,7,12),(30211,7,47),(2191,8,8),(4168,8,9),(4193,8,10),(4252,8,11),(3554,8,12),(1912,9,9),(4082,9,10),(3836,9,11),(4130,9,12),(0x5bcca,9,18),(71520,9,42),(0x88cde4,9,46),(0x5ad5b0,9,47),(0x1029d6,9,49),(0xd3645,9,50),(0x4ee2f,9,52),(2156,10,10),(4136,10,11),(4307,10,12),(1982,11,11),(4195,11,12),(0xb820f,11,14),(0x1c7e9,11,42),(0x1abdee,11,50),(0x382f8e,11,52),(3010,12,12),(0x437c7c,12,50),(0xf65bc,14,34),(0x6dcbe,14,48),(0x86d5c,16,34),(20480,16,43),(0x9e7b3,16,48),(0xd56e8,18,39),(73675,18,43),(0xe0fb5,18,44),(0x10cc97,18,45),(0x4d30a,18,51),(0x55741,20,34),(5366,20,43),(0x36ba6,20,50),(0x349f2,20,52),(23917,24,29),(0x100b77,24,34),(0xc44f1,24,35),(10514,24,38),(5967,24,40),(538,24,43),(0x3baf7,24,47),(0x7bc26,24,48),(0x82a42,24,49),(0x3bd63,24,50),(78901,24,52),(0xe47ba,29,34),(0x8e3dc,29,35),(2326,29,45),(0x1b193,29,47),(0x68750,29,48),(0x4217b,29,49),(0x43f95,29,50),(0x6d5c4,29,52),(46215,30,48),(0x37218,31,52),(46583,34,38),(0x6688c,34,45),(0x8d68d,34,47),(0x4726b,34,49),(0x82f12,35,46),(46607,37,50),(16335,38,50),(16533,38,52),(2503,40,43),(25794,40,45),(10571,40,49),(7032,40,50),(4350,40,51),(3722,40,52),(25148,42,48),(36241,43,46),(38736,43,47),(69774,43,49),(0x10b19d,45,48),(0x2c089,46,48),(0x59d81,46,51),(0x3768a,47,48),(0x4d7ca,47,49),(0x1fb27,48,49),(0x3327e,48,52),(0x4160e,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(262,![17,2,20,0,-34,17,16,16,3,1,-13,1,-40]),(5983,![1,6,15,-2,-26,1,7,12,25,-2,12,-2,-40]),(0x3b7ab,![2,-2,0,-1,3,-4,0,0,1,1,1,1,-1]),(594,![9,13,-16,-19,-11,-1,29,-14,-14,40,1,40,-8])]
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
theorem conclusion : AffineWireTree.Solves t2160 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2160

namespace W113Vega13.C08.N2163
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2163.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x26bbbe9cfab08a50,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x4682877c09cd520,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12e02012f020b04]⟩,⟨2,0x6ba0a632e52240,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,0x1bd60ab56ed5b7c0,0x1001200111000,[.raw 2 0x1f7f57f 27 0x133020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x429a4ebefc2850,0x111011002011,[.raw 2 0x3575ff5 10 0x132012e012c06012f02]⟩,⟨2,0x3a8bf0411436c52,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,0xd6b0a7fe89ef80,0x1010010001112,[.raw 2 0x1df7f57 11 0x13002192c012b012a1907]⟩,⟨2,0xa0d3921990bb8e,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x7ac4170016ef800,0x110010002111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2163.length) := [(0x40df157ac6497340,1,16),(0xd5c6a23605b1eac0,1,34),(0x22c6de1b51541d0,1,42),(0x744810ce9337b20,6,36),(0x65eb3f3e5c4c3490,11,45),(0x66bb5d9457b1ce0,13,13),(0x764893dd9b1c40,13,25),(0x48b753513c90c820,13,35),(0x27d0d1b811034696,13,44),(0x24f79f096e5cf520,13,45),(0x30b64051b5e924f0,13,46),(0x267d5894ca9a5cd0,13,50),(0x39b9a966b0763640,13,51),(0x22fbdf6c9a3ee040,14,35),(0x1919279dac066460,15,35),(0x1286e8b7603bae90,15,50),(0x1b5b539fcb7d49e0,16,35),(0x1ebb88e9b96520,16,43),(0x5d84e22bc547530,16,50),(0x4d43b21b446638a0,17,35),(0x412f1111d455c000,17,51),(0x2d3e0960fb2dc780,18,35),(0x11134bf91d4480f0,18,50),(0x1ffb65c1240b6560,20,35),(0x31b655a4063f0560,22,35),(0x42e4a45a294d2c0,24,25),(0x2079ab3ded231c0,24,29),(0x1d3e7154743d30c0,24,35),(0x75ac744001873660,24,36),(0x46ac155482b981e0,24,51),(0x5b6bd251c58e160,25,27),(0x7efd09b30086fe0,25,29),(0x63cd02f794a91e0,25,30),(0xc8c06f43ee8ed20,25,31),(0x52d4f8ce592140,25,38),(0x2186c7c452e480,25,41),(0xb6b080e1939e70,25,43),(0x2566c83597ffa20,25,50),(0x1db6523616a8a2b0,27,49),(0x5c921096c45cee0,29,29),(0x170215bbd8f640,29,43),(0x117a9c2208554810,29,49),(0x1265f4963ee3daa0,30,31),(0xe383dfd42118e10,30,39),(0x12efcf14ee7d390,30,43),(0x2c875ee20ea558e0,30,47),(0x7bc960b9e638900,30,49),(0xc94daa92122fe70,31,50),(0x585b289bf3522ae0,32,36),(0x22d48be54ad6a0d0,32,44),(0x132cfcb3b604e330,32,46),(0x327fe8ccff3c160,32,50),(0x48e3ab52c0d0d780,33,36),(0x126a8eb7f13103da,33,44),(0x160aed02a23ca980,33,50),(0x8582c9a5e75b3d80,34,39),(0x5ce420640d06770,35,43),(0x1236bbc6f1bfecf0,36,43),(0x5720e5946179520e,36,44),(0xafa2b2a7fd8dc3e0,36,45),(0x6841f759e1434450,36,47),(0x1ec791245a415b9,38,44),(0x122737ce8ee3b20,38,51),(0x14f7757245bf7eb0,39,49),(0x16813ade958c640,40,45),(0x2224ed95127040,40,50),(0x5072320e3dc9a8,41,43),(0x684737b8e3502ca,41,44),(0x28efd5fef361c48,42,47),(0x1f5c12c13dbd218,43,44),(0x9a579fe8b82c488,43,46),(0x7ba27d4ec5f85c0,43,50),(0x756e9761d2eb2d0,43,51),(0x4081a0df40e214e0,44,45),(0x51bbf74a4923b930,44,46),(0x10cd278dd6f47748,44,47),(0x2ffb9f6c3839a3f9,44,48),(0x10aeeb17f711d0000,45,46),(0x7d0b06fa894252a8,46,47),(0xb5b2a667a3124cc8,47,50),(0xcbe57d9afb400680,47,51),(0x1438febe60c29e20,49,49)]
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
theorem conclusion : AffineWireTree.Solves t2163 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2163

namespace W113Vega13.C08.N2168
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2168.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xe0e447660083cb6,0x1100100111200,[.raw 2 0x17df57f 14 0x134012f012c0601360135012c06]⟩,⟨2,0x618686129f5e5aa5e,0x10110201100,[.raw 2 0x3dd7f5f 19 0x13102053705341423021d021904130211140f]⟩,⟨2,0x13e9d84a2d10712d4,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013302]⟩,⟨2,0x542bc1fc9f9be514,0x1101100111200,[.raw 2 0x175f57f 12 0x1360134012f022c08013502]⟩,⟨2,0x5ea6723bdaaf99fd8,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12f02053505330a3205310a2c0a23061d02190418080d1915]⟩,⟨2,0x6f230c4257047c20e,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12f0205350532052c0a23021d021b0218040e0f11]⟩,⟨2,0x2153522a9a07d8904,0x111011020011,[.raw 2 0x3575ff5 25 0x53505330a3205310a2c0a23061d02190418080d1915012f02]⟩,⟨2,0x32052cbf051475c9c,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13402012f012e012c06]⟩,⟨2,0x19379715b92e60b78,0x110012000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x2ecbe14809e5cbef4,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x448c47f6e607ab5ca,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13402012c02]⟩,⟨2,0x4a31d6f603ad050b0,0x1101001012011,[.raw 2 0x177ddf5 6 0x13702013102]⟩,⟨2,0x3055c242da49b73a0,0x1101001210011,[.raw 2 0x177ddf5 19 0x53705341423021d021904130211140f013102]⟩,⟨2,0xb80e33cee44e91d6,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2168.length) := [(0x124a780a1e2d99e13c,1,17),(0x5c4badf4396767418,1,18),(0x3bcae4748ab685110,1,31),(0x697ff84519b50058c,1,42),(0x34d7313b642bad8588,1,55),(0x96217f5f1b0c1e06,13,43),(0x4297b146618526382,13,45),(0x41f423b7f1048c3e6,13,46),(0x95f04c98276ebb2be,13,49),(0x25a6362890e351fd8,14,53),(0xca1972c5c5be4984,16,29),(0x1355f09d42c6fe998,16,43),(0x826d270c91193d6ee,16,45),(0x1633de6c66d8dea71e,16,50),(0xa5518e3220273ed4c,16,53),(0x1a83d2c245a41f32,17,55),(0x14894449432f466c,18,25),(0x132b78aa652aa39e4,19,19),(0xc2aae6d25d36da10,19,25),(0x17c54820e856fd9d4e,19,55),(0x23a45d22c27cdb1d8,20,44),(0x99939dc6476b3734,20,46),(0x28be3d0964749db42,22,46),(0xd539e893cb11ef020,23,44),(0x20c87860ea0127cb0,24,29),(0x9c5504d31e3e8cd4,24,34),(0xf60cda91ae71aa958,24,35),(0x35174d534d3ecabd4,24,39),(0x7335c0c226aac68c,24,43),(0xe808d299f4e9a34bc,24,45),(0x1c840f2d7b45a0e2d4,24,46),(0x1f00f7518e099d2d12,24,47),(0xd20f74efd27b837d6,24,49),(0x1382f4c60caf75c9b8,25,34),(0x3858ad7a08656966,25,42),(0x8e048b21144eb0846,25,44),(0x1499454c0be10ac45a,25,46),(0x370fbfdf91c4111c0,25,52),(0x1087173a4e607bc824,26,55),(0x20c87860ea0127cb0,29,29),(0x1fc78288a9dc76cd34,29,36),(0x4ab0aad3eee85f43c,29,39),(0x2cb7de186c27eb0,29,40),(0x16f351d615b93ba05a,29,44),(0x11d67ddcf2f4101aec,29,46),(0xa55fa94e089b298d8,29,48),(0x18e75f6e6c82b14330,29,49),(0x8a94b8309950d6f00,29,50),(0x156b047858eec32fa,31,53),(0x5cf60e210c0c8d0d2,32,44),(0x2da7b1c3ff9e02812,32,50),(0x34d302af56a4a8386,34,52),(0x873e2d0e32351b2200,35,36),(0x676023248c0bc25dc,35,46),(0x7eb2accd87f927a10,35,55),(0x296d0c8a4353b8bdc,36,43),(0x12989b424cf99b6de6,36,45),(0xbe950df4f51c6fa,38,44),(0x823aa24069393d8f,38,45),(0x1119d7e489176156,40,43),(0xfa5a51fd44e5f0e,40,44),(0xe4de331f482fc390,40,45),(0x174d68f5f1b955ae1,40,50),(0xdbe34c37afaa0c06,41,50),(0x51e7d6ce48f5f46,42,42),(0x1547366817012db4,43,43),(0x1061687963bab8b2f,43,44),(0x236b72a195f727a03,43,46),(0x1831158d0e956e3e00,45,48),(0x1964005a6e14aec072,45,49),(0x78a5ff89f4362a549,45,50),(0x262dce9d2fd400aa1e,46,46),(0x9b2edcd6ee8c9d762,46,49),(0x30ee4ee039b9d9b92b,46,50),(0x1cbc530ae329acb50,47,50),(0xa894dcfd2b33245b0,49,49),(0x27f10f7db2466fb433,53,55),(0x15f98c5c3a0b82a4b9,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2168 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2168

namespace W113Vega13.C08.N2170
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2170.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x591be,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12f0205370a3528320f2c01260a23101d0c1904180a0d3715]⟩,⟨2,16661,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,77304,0x111011020011,[.raw 2 0x3575ff5 25 0x5370a3528320f2c01260a23101d0c1904180a0d3715012f02]⟩,⟨2,0x23ef4,0x110012000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,6802,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13402012f012e012c06]⟩,⟨2,28373,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12e02012f020b04]⟩,⟨2,0x1e70e,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,19341,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13402012c02]⟩,⟨2,0x3467f,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2170.length) := [(1415,0,0),(1965,0,1),(2141,0,2),(2082,0,3),(1731,0,4),(2866,0,5),(1243,0,6),(2081,0,7),(203,0,8),(2117,0,9),(303,0,10),(2622,0,11),(2981,0,12),(1554,1,1),(414,1,2),(2105,1,3),(4298,1,4),(1217,1,5),(1242,1,6),(2200,1,7),(2918,1,8),(1104,1,9),(2950,1,10),(177,1,11),(374,1,12),(0x6b0a4,1,36),(1670,2,2),(1805,2,3),(258,2,4),(1449,2,5),(2872,2,6),(1150,2,7),(1591,2,8),(2377,2,9),(1518,2,10),(2847,2,11),(2826,2,12),(1313,3,3),(2339,3,4),(1800,3,5),(2003,3,6),(1525,3,7),(1388,3,8),(1912,3,9),(1625,3,10),(1886,3,11),(2565,3,12),(2331,4,4),(1739,4,5),(678,4,6),(2342,4,7),(2302,4,8),(926,4,9),(2572,4,10),(79,4,11),(586,4,12),(1420,5,5),(1291,5,6),(2523,5,7),(1114,5,8),(2320,5,9),(825,5,10),(2508,5,11),(2317,5,12),(1445,6,6),(1326,6,7),(2424,6,8),(2198,6,9),(2394,6,10),(2213,6,11),(2242,6,12),(1267,7,7),(1796,7,8),(1816,7,9),(1822,7,10),(1933,7,11),(1486,7,12),(0x739a8,7,29),(0x1f732e,7,34),(1862,8,8),(1316,8,9),(3973,8,10),(1010,8,11),(434,8,12),(0xfa3cd,8,44),(1191,9,9),(1261,9,10),(2798,9,11),(2734,9,12),(0xd1a88,9,36),(2027,10,10),(587,10,11),(268,10,12),(1627,11,11),(3195,11,12),(51302,11,43),(1895,12,12),(0x13fc72,12,45),(74436,13,29),(96411,13,45),(0x9f663,13,46),(0x3fc08,14,45),(0x2bb6d,15,44),(0xa5416,15,50),(16071,15,56),(22171,16,43),(0x3b360,16,45),(0x6ddea,16,50),(0x8fec6,16,53),(8558,16,56),(0x5cb9c,17,56),(305,19,50),(56520,19,56),(0x61201,20,45),(0x2e205,20,50),(0x32e5d,24,45),(0x278fe,24,55),(0x34ffc,24,56),(0x5deb9,25,36),(0x9c04b,25,46),(0x2eb85,25,50),(96532,27,55),(0x4e75e,27,56),(41603,28,50),(0x1c4a2,28,56),(3335,29,38),(99439,29,44),(0xb74da,29,46),(0xd9a15,29,50),(0x3b632,29,55),(0x467cf,29,56),(85358,31,44),(84559,31,55),(46947,32,44),(25453,34,38),(0x80ae3,34,53),(81345,34,56),(0x26c4a3,35,36),(24263,35,38),(39277,36,43),(0xb6e4e,37,56),(0x5873a,39,50),(824,40,43),(61184,40,44),(40311,40,46),(36803,40,50),(61656,43,46),(42935,43,55),(0x1d47e0,44,46),(0x566bc,44,48),(0x5936c,44,49),(0x52e15,44,53),(0xd3746,44,55),(0x2b6f0,45,45),(0xc84f7,45,46),(0x52ebe,45,48),(0x4988d,46,46),(24344,46,49),(0x254b91,46,50),(14052,46,53),(0x173bd6,46,55),(0x276d0,47,50),(0x1f5c19,48,53),(0x9ae37,49,53),(0x48363,50,55),(0xa1aec,52,56),(0x9bd43,54,56),(0x4d477,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(255,![21,-35,12,-19,-40,31,-6,14,-26,18,-35,38,19]),(429,![4,-3,-1,2,1,-2,-2,2,2,1,-2,-3,-1]),(790,![40,-35,-6,25,5,-20,-18,16,18,12,-18,-32,-8]),(731,![3,-30,39,13,-40,-10,25,-23,-16,14,-16,23,37]),(1320,![40,0,-19,23,29,17,-23,5,-40,4,-40,2,25])]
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
theorem conclusion : AffineWireTree.Solves t2170 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2170

namespace W113Vega13.C08.N2171
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2171.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3e21f963715c0,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013302]⟩,⟨2,0x49a2ab7aabc0,0x110012000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x5e4773c3ae440,0x20110101100,[.raw 2 0x3fd775f 10 0x131020138020c020106]⟩,⟨2,0x636d6d49564c0,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13402012f012e012c06]⟩,⟨2,0x6f0958b7cf80,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,0x16e8a3c149280,0x111011020011,[.raw 2 0x3575ff5 19 0x5380532021e021d02190218020d0a0f012f02]⟩,⟨2,0xe3b8622ea500,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12f0205350532052c0a23021d021b0218040e0f11]⟩,⟨2,0xce934f9024c0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x46ecd85be9300,0x1000100121100,[.raw 2 0x1fdf75f 19 0x12f0205380532021e021d02190218020d0a0f]⟩,⟨2,0xc8286eab19c0,0x1020110101100,[.raw 2 0x1fd775f 15 0x1310130012f012502090138020104]⟩,⟨2,0xe2e0b33e71c0,0x1010010001112,[.raw 2 0x1df7f57 11 0x13002192c012b012a1907]⟩,⟨2,0x26fac1bd9ecc0,0x110010001112,[.raw 2 0x35f7f57 15 0x13202192f192e192c012b012a190b]⟩,⟨2,0x156a06c452000,0x120101010001,[.raw 2 0x37dddfd 12 0x1380224040136012d012c06]⟩,⟨2,0xd118308758c0,0x1121001010011,[.raw 2 0x177ddf5 10 0x138020c020106013102]⟩,⟨2,0xcdfaacaebf40,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12e02012f020b04]⟩,⟨2,0x30e0e7d825480,0x1000110121100,[.raw 2 0x1fd775f 10 0x12f0207040138020104]⟩,⟨2,0x2cec1df118f80,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x5abbc3d95b00,0x121101010001,[.raw 2 0x375ddfd 25 0x1e380a3705340a2f052e0525061f0c1d061806122d15012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2171.length) := [(0x8955244324680,1,14),(0x211ab9d0754c00,1,29),(0x17c48588ffc280,1,30),(0x2032cba25e680,1,38),(0x8a817bb3880,1,56),(0x379e54ccae8c0,3,24),(0x46a13e9a2accc0,11,47),(0x13c0a8f87c80,13,43),(0x5fc223fa654b0,13,50),(0xde940ec6033c0,13,56),(0x521b723adcbd0,15,50),(0x3edaa89258b00,16,29),(0x1299ea32f6ec80,16,35),(0xbe5c7d96940,16,43),(0x498301cda61ee,16,44),(0x132e0f5b4b48c0,16,47),(0x15b8e64f39e780,16,50),(0x9e47b1f714980,16,53),(0x9cf981b8dc340,18,45),(0x4156119b5db80,19,35),(0x62fe4dd2a33be,20,44),(0x174ce42178000,20,53),(0xc296aec3ad5e,21,44),(0xd27a9df27c5a0,22,50),(0x1ca90d65955e60,23,44),(0x59896b5f75d00,24,25),(0x9cefca13e2580,24,35),(0x1a6142770ac000,24,45),(0x4e346bbb19a60,24,46),(0x155eb84a984920,24,47),(0x78de06de54380,24,48),(0x108f18202ce480,24,53),(0x8386450d4c00,25,25),(0x1a8b1ed9bae300,25,34),(0x1528e2f63788b0,25,46),(0xd845cb61e5470,25,47),(0x2a235b0e17b90,25,48),(0x84d46e2c0840,26,44),(0x1fff3cf668ae00,29,36),(0x95d9b6fc21de,31,44),(0x58a737d08f2c0,31,45),(0xe159cea02bfc0,31,53),(0x1ca009a5a97200,34,34),(0x1143f61206c180,34,36),(0x19dcca6e335200,34,55),(0x7f0a45ef0dca00,35,36),(0x1bf2cb1eedbf00,36,36),(0x3a3a56034f880,36,43),(0x11aedbe08cd080,36,45),(0x121a715a6389c0,36,46),(0x16df83fd1873c0,36,48),(0x900cb982ba300,36,49),(0x26fe644855625d,39,44),(0x4854fbcaab960,39,55),(0x5d4ff4e9ba08,40,50),(0xf0c9675053b8,41,50),(0x13b1c1a52c8ad,42,44),(0xd72fc58a720,43,43),(0x3eb954b338233,43,44),(0x3f9e0235b1de0,43,46),(0x17c4743fd3ac8,43,50),(0xa02aa82308ed0,44,47),(0xab6336402c19d,44,48),(0xa75a3150ffe00,44,53),(0x520ba67944c320,45,46),(0x20451ba7480968,45,50),(0xf3e8a8ecd0800,46,46),(0x63aedf3f6afa0,46,55),(0x23bee798302f20,47,47),(0x1ec4037429f9a0,47,50),(0xbe9f945cbd200,49,55),(0x1a68031b01e1b8,50,56),(0xd923265eedea0,53,55),(0xa0c02ad587080,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2171 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2171

namespace W113Vega13.C08.N2172
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2172
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2172.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x7b263a6f4c2204637a,0x111011020011,[.raw 2 0x3575ff5 25 0x53505330a3205310a2c0a23061d02190418080d1915012f02]⟩,⟨2,0x5d64c59e805152bc8,0x110011000211,[.raw 2 0x35f5ff5 8 0x13302012f020904]⟩,⟨2,0x179924f52cf8c0e03c,0x110010002111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0x1cc93ce230e3b6ae68,0x110012000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x2ef21e03b9fdcbae7c,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13402012f012e012c06]⟩,⟨2,0x98b628e25376552214,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,0xbfa396aa730163be6,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13402012c02]⟩,⟨2,0xf60fec65040540bc6,0x1011010200111,[.raw 2 0x1d77fd5 29 0x1934072b012a012602de220a1d0a1a0a16501546143c0e039017013602]⟩,⟨2,0x11bdfec30cef8b4876,0x1010010001112,[.raw 2 0x1df7f57 11 0x13002192c012b012a1907]⟩,⟨2,0x158fd63cf2b60932ae,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013302]⟩,⟨2,0x23ae3689ec4bafb5da,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12f0205350532052c0a23021d021b0218040e0f11]⟩,⟨2,0xa28003b13c7712fc2e,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f020134012e012c06]⟩,⟨2,0x3d753112489bc68c,0x110010001112,[.raw 2 0x35f7f57 15 0x13202192f192e192c012b012a190b]⟩,⟨2,0x3ac356417763524ed0,0x1100100111200,[.raw 2 0x17df57f 12 0x134012f012c060135020904]⟩,⟨2,0xb5a82fd662488a944,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013302]⟩,⟨2,0x7d3834baa25168446,0x100101211000,[.raw 2 0x37ddd7f 29 0x136021934072b012a012602de220a1d0a1a0a16501546143c0e039017]⟩,⟨2,0x45a57e6e3264cccb1c,0x100102111100,[.raw 2 0x37df55f 8 0x136020204012e02]⟩,⟨2,0x131c99ad670d78b78a,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x55bfeb73da128a2a62,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2172.length) := [(0x575176a8328415b8c2,1,41),(0x709808df1f94db8e3c,13,20),(0x1c03ed0c5152b2aeaa,13,45),(0x434749e8dddd9e99c2,13,48),(0x90326918c531861114,13,50),(0x62cfaefcadfd6dac48,14,52),(0x7a709f462a52433be8,15,50),(0x56f8497cfd4739f30,16,25),(0x585b0cee32c6c09b6,16,43),(0x3be31f1543f06f2b7e,16,45),(0xd99a9da737305f8e1e,16,53),(0x55269435b2e8ee0d3c,18,54),(0x23ee965fa724ed9ad1e,19,47),(0x14edbc7ae3e1f839ba,19,53),(0x4e615613bdb6b8de6c,20,24),(0x845a32a5d91eeea6e8,20,25),(0x290241447f7db98784,20,29),(0x8d4dc0c120fd4010e8,20,30),(0xf9375ce25e8d0c06a0,20,39),(0x3f6ce7085abc420a7e,20,44),(0x5202100f44fa047ae2,20,49),(0xa86a9c73d5af90150c,20,50),(0x2f9b94d1e0df3896d0,20,54),(0x1b77aab0822ab8bd08,21,29),(0x661362fdf839e582e0,21,34),(0x57a3eb22aace708f8c,21,50),(0x5d75212311422651c8,22,46),(0x854d52bd7116b56fd4,22,50),(0x1948c79db5810968cc,24,24),(0x25497c5bc07cb9cb38,24,32),(0x4e92d390511d860ae,24,38),(0x209c5b350c1feabe08,24,43),(0x138b350e24a2bd07646,24,47),(0x589300fa929862b26a,24,49),(0xa7f9bebf48937ba6a,25,40),(0x7bd1148830e7cfe98,25,41),(0x1e228fc90dd519b1996,25,46),(0x8582926bf091f5e582,26,46),(0xa4ab89e1f11bdfa37c,27,46),(0x242d587333c76c2880,28,46),(0x70439de4863b64a30,29,30),(0xf76f5f2772f085a9c,29,31),(0xc00b4be0afbb0626c,29,32),(0xccedeea1e26257f54,29,38),(0x5838ea12bd31e6ffe,29,40),(0x14ddcc1eb293377078,29,41),(0x10f56e587d25a78eaa,29,43),(0x4ef7e606ff27ea7ebe,29,49),(0x16a5914990f9c3b87ec,29,53),(0x1f7d797e0cdcbba24c,30,34),(0x2a0fdb47c14f7396c4,31,34),(0x1c5c30328c2aec9aaa0,33,50),(0x1bfd34b2df3fbe39548,33,54),(0x3ce9a07d16e9441fe4,34,38),(0xd12f127c6be44e5ea,34,41),(0xa9f960d4ccec23cf0c,34,43),(0x32187e5860ef3a4050,36,43),(0x3f76ae97b1adfe1036,38,46),(0x6637bfddd76e6c3d34,38,54),(0x52a1e9e684714e90c,40,54),(0x296def6b159954637,41,46),(0x500710dbebff912119,41,50),(0x143b7e87a5b843c232,41,54),(0x452a0fb4ef8dfcd4,42,42),(0x18f412c9713fb51a91,42,53),(0x2332da1f5cb1c467d5,42,54),(0xa939e7d0138919b256,43,46),(0x3064f04074a18b9f3f,43,50),(0x1419c3d3afad2b6502,43,52),(0x9a028a49c41005ccde,43,54),(0x1a3347a34a1af9fa898,48,50),(0x29027911b33801b02e1,49,49)]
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
theorem conclusion : AffineWireTree.Solves t2172 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2172

namespace W113Vega13.C08.N2174
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2174.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x6daeb96839a49d1edc,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f0201350133012e06]⟩,⟨2,0x60895194509197aafc,0x1000100121100,[.raw 2 0x1fdf75f 23 0x12f020536053305320531052c0a23041d0218040d0f13]⟩,⟨2,0x151f8b1442e8ca013a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020133020904]⟩,⟨2,0x20bd80a7e692a047c0,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013302]⟩,⟨2,0xb3008da6fb2f8f8b4,0x120100111100,[.raw 2 0x37df55f 23 0x535053405320531052f0a230420041d02180f13012e02]⟩,⟨2,0x3e67de1c0916842fa,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,0x703d7802353692d68,0x1010012000111,[.raw 2 0x1df7fd5 10 0x133012f012e06012c02]⟩,⟨2,0x5bff140805969f21ae,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13402012c02]⟩,⟨2,0x152628c39201a8e5e8,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13402012f012e012c06]⟩,⟨2,0xc200680cd8285f748,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x2f5871d3fbed037008,0x110012000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x4bdacae800033db526,0x10120101100,[.raw 2 0x3ddf75f 10 0x1310201360135013306]⟩,⟨2,0xb476754908b4e6ad6,0x1101021010011,[.raw 2 0x177ddf5 10 0x1360135013306013102]⟩,⟨2,0x17a7fec79890aa3972,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x5183f6b464fcbae910,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xc2f2388cfd58b2108,0x110100121100,[.raw 2 0x35df75f 23 0x535053405320531052f0a230420041d02180f13013602]⟩,⟨2,0x2c7ee61be6cb0f7210,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x1360201350133013106]⟩,⟨2,0x7274614b6350e346c,0x1001011020011,[.raw 2 0x1f75ff5 23 0x136020535053405320531052f0a230420041d02180f13]⟩,⟨2,0x2ddaa3f22159245da6,0x110010001112,[.raw 2 0x35f7f57 15 0x13202192f192e192c012b012a190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2174.length) := [(0x132bbe9e1c81131cbdc,1,16),(0x2054ef42314e238180,1,17),(0x87f9f5c427bd41dce8,1,30),(0xbc33a98a516d277134,1,31),(0x7b3ae09ce764437374,1,32),(0x4e8a0a595ff6f8e5fc,1,33),(0xf1e7e93e66eea321c,1,38),(0x25db986bb962476852,1,42),(0x282badb57accc5d4512,9,45),(0x327a056e132575de8,13,43),(0xd9a5073a18d3386f1a,13,46),(0xe3f02275bfbba9afaa,13,50),(0x868c33b56de78ff5e2,14,50),(0x1274e8b17c6bd8d3cde,16,47),(0x6fb21a31ee6df6d6fe,16,50),(0x42dfbec08b8fba12c6,17,44),(0x2d1d2dbb6ecdc7e394,18,25),(0x14d88a803e2850a13c,18,35),(0x109063437adb61cbbfc,18,44),(0x15df38f66a6f3b76aa,18,50),(0x2b8e79ae0c5be0c24,19,35),(0x8a461cc57e8e96a2f2,20,44),(0x91327093aaa819b23c,21,50),(0x11cc8f9e37251e6730,22,46),(0x35ba8b08862a0bc3d4,22,50),(0x419e7fbbf7458f36a,22,54),(0xaa7abdb46f6923bdf4,23,44),(0x9b4ad7ccc382e5c13c,24,45),(0xabffe240559c6164a6,24,46),(0xcefbd413a9eaf4b02c,24,47),(0x4a35ac333f07d4fb0c,25,25),(0x427c23aa12d30b1e0,25,42),(0x5aa5a3e4df886bef2c,25,46),(0x1e4433bc7d361d1590,26,45),(0x414808ae745a205440,27,36),(0x39ccb9cc043cf8f800,29,29),(0x724105da237cb7b76c,29,36),(0x5e42af9ef9e94f7e0,29,43),(0x1b8ff29e24bc4eb8cac,29,44),(0x1db84c6803376f9c408,29,45),(0x9c8c278caee776d05e,29,49),(0xe955eeea89f704345a,29,54),(0x4a4fe5222ee7d0c00c,30,47),(0x32ec19028452db9208,31,36),(0x1400260bb3e15b7022,32,53),(0xd96ab6b684861586d4,33,44),(0x4bdc7c4e417ba6a4be,33,50),(0x575e6758e481258e2,33,53),(0x3fbfe6ad1bc2c4f3224,35,53),(0x266a1559100d67f05e,35,54),(0xe6486d235fd92808e,36,42),(0x70fe8b06cbed076646,36,43),(0xa09d0d52ee42bb28c,38,46),(0x49bf49a8dc27581a746,39,49),(0x3b5bf331571bb1f309,39,53),(0x9a7980113c541c9d,40,43),(0x18c902ceab5c840ee4,40,50),(0x9d5639e37bd8b007,43,43),(0x29ee59098220a0568c,43,44),(0x3794dff3de5dc997ea,43,46),(0x824c125255eee8dba,43,49),(0x15bc1a002fd8754637,43,50),(0x33bfdb8fad530ed16b,43,53),(0x213a97454b54286671,43,54),(0x216fa35ae6b47f00baf,44,46),(0x302376290cb8652f1ee,45,48),(0x2c910622387b75db92f,45,53),(0x5eb4e19f3fa1a8b4d4d,45,54),(0xd5e283e143ca5678be,46,46),(0x7f36fc428091fe7e58,46,49),(0x139862edeb58e216ee,48,50),(0x1a2b123e0f0b149be1,48,53),(0x78ef7aeda33b4d4dce,49,49)]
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
theorem conclusion : AffineWireTree.Solves t2174 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2174

namespace W113Vega13.C08.N2175
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2175.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2fd9ac1a2a15f0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020133020904]⟩,⟨2,0x33c62c864865870,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f0201350133012e06]⟩,⟨2,0x769c42b744d650,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013302]⟩,⟨2,0xd808034b0b89f0,0x2110010000111,[.raw 2 0x35f7fd5 10 0x13402012f012e012c06]⟩,⟨2,0xdf3deb019930e0,0x110012000111,[.raw 2 0x35f7fd5 10 0x13302012f012e012c06]⟩,⟨2,0x2dd3b3d5014bb0,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,0xd569f7a0954ac0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x74d2b0b8344350,0x110100201100,[.raw 2 0x35dff5f 26 0x13602012901260a210a1e141a40190a170a150a130a0d01d215]⟩,⟨2,0x8c8751b33f5fc0,0x120100101100,[.raw 2 0x37df75f 23 0x13602322e192d012b01260a210a1d0a190a180a0d4b13]⟩,⟨2,0x7a7e2548d29d7e,0x110010002111,[.raw 2 0x35f7fd5 10 0x13202012f012e012c06]⟩,⟨2,0x23791288bbbe62,0x110010001112,[.raw 2 0x35f7f57 15 0x13202192f192e192c012b012a190b]⟩,⟨2,0x23ff4bcbfe0030,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x487e119d7561e0,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013602]⟩,⟨2,0x7c5aa57f5c6380,0x1021011010011,[.raw 2 0x1f75df5 23 0x322e192d012b01260a210a1d0a190a180a0d4b13013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2175.length) := [(0x1b655c986ccad28,1,14),(0x2edf41c87b8b950,1,24),(0xb0fe861f35e850,1,25),(0x4e772f0f89081f0,1,27),(0x8d5f9783de6a4c8,1,30),(0x83daa620bf35040,1,31),(0x2011bc3f3d5d38,1,38),(0x319e85d23af9db4,1,51),(0x373f7f97822cb4,7,43),(0x482228491599660,9,36),(0x2bb20869c4a5460,9,53),(0x53b13f11901820,13,29),(0x54e3bcd30148c,13,43),(0x16ec4e4f92432f0,13,46),(0x29dd7970a0037a0,13,50),(0x164817a658f400,13,54),(0x1afac0776586120,14,54),(0x294c6bd409efe3e,17,50),(0x10733d9a2c3bb50,17,53),(0x3dcb49ceeda35c0,18,44),(0xd21dfba511c60,20,44),(0x498b58158e7d02,21,50),(0x15e3397f866db40,22,25),(0x201585d28b2581e,22,50),(0x1c846ebf5195e0,23,44),(0x3addad4b223600,24,36),(0x8861570df54e40,24,39),(0xc13dca89f05d40,25,25),(0x17d8c6cda9fa4,25,43),(0x33cc4fd2a428980,25,46),(0x390fc88c96e83d0,25,47),(0x2400002a50c6f40,26,46),(0x167f8f5f7ec01e0,27,36),(0xd16b51a1871bf0,27,54),(0x286796e6782960,29,32),(0x194360c396d0180,29,35),(0x23f4a517bf33380,29,36),(0x263a3eae1323b8,29,43),(0x4f0e41ea3e6d8e0,29,44),(0x58e070dc65ca670,29,45),(0x526950abf039690,29,53),(0x156fc6dff392d50,31,44),(0x850558694d8f40,32,46),(0x2625a63a32a9e80,33,46),(0xca55e2409072410,35,53),(0x2c033a9cfcbcf40,36,39),(0x1bfb33c5cf888bc,36,43),(0x18c6b950fbd84020,36,47),(0x822b18b85cfac0,36,49),(0x91c2fbe1ae5ec0,38,46),(0xf5fe2e77a46d3,38,50),(0x1e46c297175ea1c,39,47),(0x9fab1844a84a998,39,49),(0x6d6b35abeb92b8,40,44),(0x4ec8f0bf746a4a,40,50),(0x2a931a379f77a,41,43),(0x28b7903c9689d8,42,44),(0x17382d5bf65ed2,42,50),(0x76dab53f699e,43,43),(0x6d66d7b146ff7a,43,44),(0xea824794c6b594,43,46),(0xc15e7e0099f1c6,43,50),(0x2db43e57acc84,43,51),(0x7f0c858a107962,43,53),(0xf70b29d5bed4718,44,47),(0x5409638a1e05028,44,49),(0x36200a82008d2d8,45,46),(0xa47ca0529551140,45,48),(0x13f771e4e9475860,45,53),(0x9e485f96dff055c,47,49),(0x118d5117648a2878,47,53),(0x39e9d0d8a0bc3f0,48,53),(0x53a4ed4c025f4e0,49,49),(0x1d395008caee880,50,52),(0x72d64f72605535,50,53),(0xcf67d121f979620,51,54),(0x5600a9153cd2a68,52,54),(0xc8d76741bfee8,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2175 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2175

namespace W113Vega13.C08.N2176
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2176.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x24cbf,0x1000100111200,[.raw 2 0x1fdf57f 21 0x12f020534053305320a23021d021b0218040e0f11]⟩,⟨2,0x30b9b,0x1000100121100,[.raw 2 0x1fdf75f 25 0x12f0205340a330a320531052c0a23061d02190418080d1915]⟩,⟨2,58548,0x1001102111000,[.raw 2 0x1f5f57f 8 0x134020c04013302]⟩,⟨2,61997,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,0x1a34c,0x1110010001112,[.raw 2 0x15f7f57 13 0x132020c041934012b012a1907]⟩,⟨2,0x2e7a8,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,9435,0x1102111000,[.raw 2 0x3f5f57f 8 0x134020133020c04]⟩,⟨2,84871,0x1101211000,[.raw 2 0x3f5dd7f 33 0x13402492b242a012901280dd62314200a1e141a0a160a1305da1002fc0e0ea119]⟩,⟨2,0x2156a,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,581,0x1110010201110,[.raw 2 0x15f7f57 13 0x12d020b041934012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2176.length) := [(2869,0,0),(6599,0,1),(5966,0,2),(6687,0,3),(6709,0,4),(6169,0,5),(5548,0,6),(6616,0,7),(5948,0,8),(6099,0,9),(6394,0,10),(6039,0,11),(6667,0,12),(2919,1,1),(6783,1,2),(6085,1,3),(5409,1,4),(6405,1,5),(6377,1,6),(6013,1,7),(6239,1,8),(6226,1,9),(5940,1,10),(6289,1,11),(6004,1,12),(0x92321,1,16),(0x142424,1,45),(0x9b471,1,49),(2703,2,2),(6332,2,3),(7340,2,4),(5507,2,5),(5987,2,6),(6269,2,7),(6099,2,8),(5938,2,9),(6674,2,10),(6349,2,11),(6250,2,12),(2891,3,3),(6367,3,4),(6221,3,5),(5774,3,6),(6337,3,7),(6391,3,8),(6417,3,9),(5576,3,10),(6289,3,11),(5850,3,12),(2419,4,4),(7011,4,5),(6231,4,6),(6188,4,7),(6172,4,8),(6542,4,9),(5124,4,10),(6313,4,11),(6341,4,12),(2706,5,5),(6651,5,6),(5944,5,7),(6523,5,8),(5712,5,9),(6557,5,10),(6462,5,11),(6304,5,12),(2822,6,6),(6643,6,7),(6148,6,8),(6652,6,9),(6767,6,10),(5680,6,11),(5805,6,12),(2935,7,7),(6317,7,8),(5958,7,9),(5832,7,10),(6419,7,11),(6381,7,12),(0x56cfef,7,34),(0x1dca1a,7,46),(2772,8,8),(6488,8,9),(6279,8,10),(5902,8,11),(6498,8,12),(2890,9,9),(6325,9,10),(6376,9,11),(6461,9,12),(0x44df3,9,36),(3186,10,10),(6051,10,11),(5575,10,12),(0x205c0b,10,50),(0x83aac,10,52),(2885,11,11),(6308,11,12),(0x44b2de,11,35),(2951,12,12),(0x16b161,12,50),(0x53c3b,13,46),(0x247ef,13,50),(0x6ce48,13,52),(0x2ccdd,14,16),(0x1cf6e,15,50),(0x19258,15,52),(63270,16,24),(69395,16,29),(16488,16,43),(0x45c01,16,45),(0x66c43,16,47),(0xcaab4,16,51),(54462,18,25),(0x224fe,18,35),(83762,22,52),(0x3abe0,23,50),(0x20390,24,25),(0x12be0e,24,36),(0x1a6e3,24,45),(0x64fdb,24,47),(0x4029a,24,48),(0x4ace9,25,29),(32713,25,34),(5712,25,40),(4815,25,43),(0x8a2a0,25,46),(0x11692c,25,47),(0x25124,27,52),(82744,29,30),(0x455ab,29,35),(0x1255dd,29,36),(0x1f39f,29,45),(0x5008b,29,50),(0x6d42e,30,46),(0x2d66e,33,50),(0x12488f,34,36),(0x2150f,34,49),(0x9ed4d,34,51),(0x8ecd8,34,52),(0x31c36c,35,36),(0x4d8b5,35,44),(0x88a96,35,46),(64099,36,43),(0x33a4e8,36,44),(0x21f930,36,49),(0x18350b,36,50),(0xa40c5,37,52),(33166,38,50),(74131,38,52),(11197,40,50),(6872,43,44),(40605,43,46),(16995,43,50),(12069,43,52),(0x1d6b1,45,47),(0x335a7,45,48),(0x55fa0,46,49),(0x161762,46,51),(0xb9fd9,47,47),(0xf9a66,47,50),(0xf080f,49,50),(0xbc280,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1acb4,![0,1,4,-1,-2,-1,2,0,1,1,-3,-1,-1]),(594,![10,-7,2,40,0,-12,31,-17,-20,-16,-17,14,40]),(129,![1,-1,0,1,1,-2,-1,2,1,-2,0,-4,1]),(0x2de88,![1,0,-1,-2,1,-4,3,-2,4,-3,1,2,-2]),(95,![10,2,-8,-18,8,-35,29,-22,40,-29,14,17,-18]),(545,![19,-21,30,-9,-40,18,9,-7,5,8,-23,2,-9]),(382,![15,-6,5,31,17,2,-16,8,-18,4,-40,8,31]),(27674,![2,1,-1,-1,0,1,-2,3,0,1,-1,-4,-1]),(654,![38,0,-31,-24,17,-10,13,-2,-6,17,-14,40,-24])]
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
theorem conclusion : AffineWireTree.Solves t2176 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2176

namespace W113Vega13.C08.N2179
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2179.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x6b292,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,16615,0x111211000011,[.raw 2 0x3575ff5 10 0x1340209020706012f02]⟩,⟨2,4497,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,66039,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12e02012f020b04]⟩,⟨2,50778,0x110211000011,[.raw 2 0x35f5ff5 10 0x134020704012f020904]⟩,⟨2,41653,0x1000210111100,[.raw 2 0x1ff755f 10 0x12f0207040134020904]⟩,⟨2,67239,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,35353,0x110101000012,[.raw 2 0x35ddff7 29 0x13402122b032604a623461f1e1a01dc18461646126e0e01c80304f115]⟩,⟨2,0x20b22,0x110201000011,[.raw 2 0x35fdff5 26 0x13402012a01290128032614210a1f1e1a66180a140a13029815]⟩,⟨2,53587,0x101101112000,[.raw 2 0x375d5ff 6 0x12c02013002]⟩,⟨2,91387,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x132020130020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2179.length) := [(1633,0,0),(2481,0,1),(2658,0,2),(3363,0,3),(3243,0,4),(3284,0,5),(3235,0,6),(3162,0,7),(3301,0,8),(3212,0,9),(3270,0,10),(3333,0,11),(3156,0,12),(1760,1,1),(3352,1,2),(0x411921,1,3),(2503,1,4),(3191,1,5),(3207,1,6),(3286,1,7),(3169,1,8),(3320,1,9),(3207,1,10),(3160,1,11),(3242,1,12),(0x26cde,1,25),(32108,1,40),(0x4a7de,1,46),(0x7b879,1,48),(0x44ced,1,49),(0x45dd6f,1,52),(1725,2,2),(3168,2,3),(2355,2,4),(3184,2,5),(3442,2,6),(3251,2,7),(3093,2,8),(3479,2,9),(3212,2,10),(3035,2,11),(3252,2,12),(0xfd5b3,2,44),(0xb0107,2,49),(0x3b38d7,2,52),(1578,3,3),(3288,3,4),(2856,3,5),(3157,3,6),(3117,3,7),(2808,3,8),(3162,3,9),(3147,3,10),(0xc7952,3,11),(3000,3,12),(0x71037,3,29),(0x7a1c4,3,32),(0x49acd,3,35),(24953,3,43),(1764,4,4),(3333,4,5),(3009,4,6),(3302,4,7),(3413,4,8),(3021,4,9),(3347,4,10),(3280,4,11),(3199,4,12),(1567,5,5),(3010,5,6),(2916,5,7),(3111,5,8),(2928,5,9),(2918,5,10),(2827,5,11),(3026,5,12),(1572,6,6),(3005,6,7),(2977,6,8),(3070,6,9),(2981,6,10),(3212,6,11),(3084,6,12),(0x6960b,6,46),(1529,7,7),(2929,7,8),(3001,7,9),(3076,7,10),(3285,7,11),(3037,7,12),(1571,8,8),(2931,8,9),(2932,8,10),(2735,8,11),(2988,8,12),(1506,9,9),(3027,9,10),(3314,9,11),(3056,9,12),(0x591c6f,9,35),(1525,10,10),(3287,10,11),(3082,10,12),(1525,11,11),(2963,11,12),(0x33c1b6,11,35),(78179,11,43),(0xaa253,11,45),(0xa744e,11,48),(0x11c4c2,11,49),(1497,12,12),(8230,13,43),(0x803ce,13,45),(93884,13,46),(0xf4bcb,14,35),(42449,14,44),(0x3997c,14,45),(0x1a6dd,14,46),(0x61627,15,44),(16142,15,45),(87320,16,35),(1854,16,43),(0x4b89b,16,45),(40524,17,35),(0x3e931,18,45),(0x2b1c7,19,44),(83424,19,45),(35537,24,30),(0x50958,24,32),(0x6b32f,24,47),(97475,25,29),(29241,25,32),(18620,25,43),(0x8c8ba,25,44),(0x54388,25,45),(2766,27,44),(0x592eb,29,35),(0x31ce1,29,44),(0xdcd01,30,34),(0x71453,30,46),(81249,31,49),(809,32,40),(0xa3a17,32,44),(0x34e63,32,45),(0x4b742,32,46),(0x144b10,32,52),(75749,33,48),(93122,34,43),(20344,35,38),(0x159348,35,45),(0x234c2c,35,48),(0x587d5,35,52),(15271,38,44),(0x244e1,39,48),(0xee69a,39,49),(3281,40,43),(71654,43,45),(28986,43,46),(0x18dd2,43,52),(0x3e68a,44,50),(0x1b220,45,47),(0x392fd,47,47),(0x10d1c5,47,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(843,![6,-9,37,-5,-40,11,27,-24,4,12,-17,-16,0]),(67535,![0,1,2,0,0,0,-2,-2,1,-3,-2,4,1]),(765,![4,9,22,5,1,-1,-18,-18,9,-29,-18,40,9]),(65526,![1,0,1,3,-1,-3,2,2,-3,2,2,4,0]),(433,![8,-5,10,34,-15,-26,20,15,-30,23,20,40,-2]),(9430,![2,-1,-1,1,-1,0,-1,-1,1,-2,3,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t2179 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2179

namespace W113Vega13.C08.N2184
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2184.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1d6d0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x297c5,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020136020904]⟩,⟨2,30461,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,95635,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1370132013106013602]⟩,⟨2,0x2e92e,0x1101001210011,[.raw 2 0x177ddf5 21 0x537052f1423021d02190413020e0a0b1411013102]⟩,⟨2,93886,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2064b,0x10110201100,[.raw 2 0x3dd7f5f 21 0x131020537052f1423021d02190413020e0a0b1411]⟩,⟨2,66682,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,6941,0x1010010001112,[.raw 2 0x1df7f57 11 0x13002192c012b012a1907]⟩,⟨2,47490,0x110012000111,[.raw 2 0x35f7fd5 10 0x1360201370132013106]⟩,⟨2,23225,0x110101000211,[.raw 2 0x35ddff5 6 0x13302013402]⟩,⟨2,21779,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2184.length) := [(5531,0,0),(12855,0,1),(12594,0,2),(12648,0,3),(10481,0,4),(11422,0,5),(13044,0,6),(11909,0,7),(12949,0,8),(12295,0,9),(12220,0,10),(12755,0,11),(11659,0,12),(5668,1,1),(11747,1,2),(10392,1,3),(12588,1,4),(12814,1,5),(11705,1,6),(11836,1,7),(11482,1,8),(12298,1,9),(11282,1,10),(11494,1,11),(11479,1,12),(0x75743,1,18),(0x361a8,1,46),(0x16dca3,1,50),(6045,2,2),(10869,2,3),(12081,2,4),(12563,2,5),(11838,2,6),(12045,2,7),(11403,2,8),(12243,2,9),(11323,2,10),(12053,2,11),(11732,2,12),(6041,3,3),(14389,3,4),(12336,3,5),(10178,3,6),(11974,3,7),(10987,3,8),(11039,3,9),(12149,3,10),(10569,3,11),(12375,3,12),(0x4cafa,3,47),(5640,4,4),(10677,4,5),(12292,4,6),(11952,4,7),(13073,4,8),(11414,4,9),(13167,4,10),(12200,4,11),(12426,4,12),(5815,5,5),(12745,5,6),(12073,5,7),(12369,5,8),(12364,5,9),(12000,5,10),(12710,5,11),(12088,5,12),(5949,6,6),(11870,6,7),(11334,6,8),(12363,6,9),(11155,6,10),(11722,6,11),(11606,6,12),(6024,7,7),(11834,7,8),(12072,7,9),(11906,7,10),(11968,7,11),(11995,7,12),(5600,8,8),(11837,8,9),(11633,8,10),(11218,8,11),(12026,8,12),(6040,9,9),(11447,9,10),(12710,9,11),(11654,9,12),(0x41e29,9,44),(0x17cba2,9,46),(6106,10,10),(11253,10,11),(12128,10,12),(5779,11,11),(11864,11,12),(0x30208,11,43),(0x6fa87,11,44),(0x1acd5,11,53),(0x112083,11,55),(5945,12,12),(0x40fea,13,49),(90930,14,44),(59655,16,47),(13445,16,48),(85627,18,29),(0x18b3b,18,53),(0x80f8d,24,35),(14198,24,43),(0x538c3,24,45),(0x65b66,24,47),(47242,24,48),(0x69467,24,49),(0x1c7a2,25,29),(0x7a2fa,25,35),(488,25,43),(0xa93ec,25,55),(0x46304,29,31),(87937,29,34),(0x9669b,29,35),(1060,29,42),(45816,29,47),(0x2b6d9,29,49),(39375,32,34),(2615,34,38),(61006,34,43),(0xa903b,34,44),(0x270630,34,45),(0x178a55,34,47),(0x9eef5,34,50),(0x357a0,34,52),(54439,34,53),(0x1a6ce1,34,55),(0x138b74,35,36),(0x88e8b,35,44),(0x210cd6,35,46),(0x5247e,35,55),(0x27a738,35,56),(43919,36,43),(54397,36,52),(0x4141d,36,53),(0x6dafb,36,55),(48688,38,44),(815,40,43),(22156,40,44),(444,40,53),(48701,42,55),(116,43,43),(22999,43,46),(0x1a970,43,50),(44059,43,55),(66968,43,56),(0x174fe8,44,47),(0x6f657,44,50),(0x107368,44,55),(0x31326,45,47),(0x18af0,46,47),(0x15899b,46,52),(0x10d89c,47,55),(0x7d51e,53,56),(0x140005,54,55),(17767,54,56),(0x13ca05,55,55),(0x4768e,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b525,![1,1,2,-4,-3,2,2,1,-1,2,-3,3,-1]),(326,![14,12,20,-40,-28,19,19,5,-8,19,-27,27,-13]),(1680,![9,9,3,-12,-3,8,3,9,-4,-26,-11,40,-11]),(542,![12,27,-4,-40,-20,1,32,-17,18,16,-7,-16,-17]),(270,![36,-24,-15,-40,40,21,-24,-3,-29,-2,-18,-22,-4]),(1127,![31,40,5,2,-3,-36,-3,0,-30,-6,2,-4,38])]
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
theorem conclusion : AffineWireTree.Solves t2184 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2184

namespace W113Vega13.C08.N2185
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2185.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x466c05,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013602]⟩,⟨2,0xcba68c0,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020136020904]⟩,⟨2,0xb11de78,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1370132013106013602]⟩,⟨2,0x9c55fe2,0x1101001210011,[.raw 2 0x177ddf5 27 0x19382837012b01a0230620061a3613100e060d320b01c815013102]⟩,⟨2,0x158a20d,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x5191ca5,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,0x67ba686,0x10110201100,[.raw 2 0x3dd7f5f 27 0x1310219382837012b01a0230620061a3613100e060d320b01c815]⟩,⟨2,0x257208c,0x110110201100,[.raw 2 0x35d7f5f 25 0x131020b042d380f33012b021f061908160215021308124113]⟩,⟨2,0xa9d6e0,0x1010010001112,[.raw 2 0x1df7f57 11 0x13002192c012b012a1907]⟩,⟨2,0x197e412,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,0x350a46b,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x174c3ac,0x2110010001111,[.raw 2 0x35f7f55 8 0x130020b04013202]⟩,⟨2,0x2d41d6e,0x110101000211,[.raw 2 0x35ddff5 6 0x13302013402]⟩,⟨2,0xa2f0a6,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2185.length) := [(0x6d54b,0,0),(0xdad4e,0,1),(0xdabd9,0,2),(0xda64a,0,3),(0xda55a,0,4),(0xda817,0,5),(0xda727,0,6),(0xda7e6,0,7),(0xda71c,0,8),(0xda71b,0,9),(0xda73e,0,10),(0xda6d8,0,11),(0xda782,0,12),(0x6d3b7,1,1),(0xda71e,1,2),(0xda72d,1,3),(0xdab48,1,4),(0xda7c2,1,5),(0xda758,1,6),(0xda7d9,1,7),(0xda746,1,8),(0xda6e1,1,9),(0xda757,1,10),(0xda72e,1,11),(0xda7ac,1,12),(0x367f0537,1,18),(0x2b3ce619,1,50),(0x6d3b8,2,2),(0xda7b8,2,3),(0xdaaa2,2,4),(0xda815,2,5),(0xda848,2,6),(0xda7e6,2,7),(0xda824,2,8),(0xda730,2,9),(0xda6d6,2,10),(0xda810,2,11),(0xda76a,2,12),(0x6d4dc,3,3),(0xda885,3,4),(0xda891,3,5),(0xda989,3,6),(0xda8b4,3,7),(0xda986,3,8),(0xda851,3,9),(0xda8dc,3,10),(0xda9b0,3,11),(0xda8f2,3,12),(0x12480c39,3,16),(0x2444332b,3,47),(0x674db2a7,3,48),(0x1291b8a0,3,56),(0x6d3f6,4,4),(0xda6f3,4,5),(0xda73c,4,6),(0xda7e0,4,7),(0xda7bd,4,8),(0xda770,4,9),(0xdaa37,4,10),(0xda837,4,11),(0xda8c4,4,12),(0x6d504,5,5),(0xda904,5,6),(0xda8df,5,7),(0xda8ea,5,8),(0xdaafd,5,9),(0xda7d5,5,10),(0xda855,5,11),(0xda87f,5,12),(0x6d57a,6,6),(0xda8cb,6,7),(0xdaa33,6,8),(0xda805,6,9),(0xda746,6,10),(0xdaa56,6,11),(0xda819,6,12),(0x6d45e,7,7),(0xda8d8,7,8),(0xda912,7,9),(0xda88d,7,10),(0xda8bb,7,11),(0xda8b2,7,12),(0x277e5d7,7,47),(0x6d4d8,8,8),(0xda849,8,9),(0xda7bd,8,10),(0xda9e3,8,11),(0xda860,8,12),(0x6d76a,9,9),(0xda8d8,9,10),(0xda72a,9,11),(0xda8f8,9,12),(0x9bc34775,9,46),(0x6d577,10,10),(0xda82e,10,11),(0xda9d1,10,12),(0x6d52c,11,11),(0xda887,11,12),(0x2e9a0454,11,31),(0x13fe053c0,11,34),(0x32cf184,11,43),(0x83c709a7,11,55),(0x6d4a2,12,12),(0x7a1a9a6,12,34),(0x4599f61,12,43),(0xa27585b0,12,55),(0x350b6c3,16,34),(0x3cf748,16,43),(0x831ce60,16,48),(0x16c5935f,16,49),(0x99b899b,16,56),(0x1315a6f,18,43),(0x19251520,18,55),(0xfb36acd,18,56),(0x18db499,24,29),(0x41db363,24,32),(0x3f6cbb0f,24,35),(0xbdbf9e,24,43),(0x10b9c402,24,47),(0x2357e58c,24,48),(0x112abcfe,24,49),(0xd749d16,24,52),(0x23480ad1,24,56),(0x5cc126,25,29),(0x11984911,25,55),(0x3760f4c,26,29),(0x137e9af8,29,31),(0x1f5545f9,29,35),(0xb8836e,29,43),(0xd503ea7,29,44),(0x10df3a58,29,47),(0x1c46af58,29,49),(0xd0e97f5,29,54),(0x140f15be,29,56),(0x1b36745,34,40),(0x5b2ea86f,34,47),(0x22237cfe,34,48),(0x74fc1408,34,56),(0xa5ac634,35,36),(0x4d8178ae,35,46),(0x4f8f6217,35,55),(0x410a12b,36,43),(0x2aebcff3,36,52),(0x43d4f1a5,36,55),(0x2da7b7c6,36,56),(0x23c3542,38,44),(0xf7e7831,39,47),(0x168589,40,43),(0x2377442,40,44),(0x4cb77d3,40,49),(0x7ae242,40,52),(0x18df8a9,43,46),(0x5ea45e,43,48),(0x54a44c16,44,47),(0x14cd85fc,44,50),(0x1167b39d,46,56),(0x2803260c,47,49),(0x102d68c4,48,48),(0x2bdfb57c,48,49),(0x395626d2,48,56),(0x1c28c7fb,54,55),(0x5736824,55,55),(0xcddfdb5,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(38399,![32,11,14,-11,-32,18,16,1,8,3,-40,-1,-16]),(0x537f881,![2,3,1,-4,-4,2,4,1,-1,1,-3,1,-3]),(0x1bab6d4,![1,-2,2,-2,0,0,-2,1,0,0,-1,4,1]),(0xe8448,![7,-1,-6,-10,-1,13,-17,1,-12,40,6,-20,3]),(0xabd8b,![40,21,1,-15,2,-11,-24,0,-20,-32,13,-15,7])]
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
theorem conclusion : AffineWireTree.Solves t2185 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2185

namespace W113Vega13.C08.N2189
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2189
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2189.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2f7d1a74b39c20141986cbc,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x1c770748a0ae61989e3483a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020136020904]⟩,⟨2,0x9adc63e49041d9e1ccf842,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013602]⟩,⟨2,0x940654154e1bd5fc78a5a6,0x100102111100,[.raw 2 0x37df55f 10 0x136012f012c06012e02]⟩,⟨2,0x114171f2113b3714a79024,0x100102111000,[.raw 2 0x37df57f 23 0x13a0214350f32052e012b0616021502140211100e2d13]⟩,⟨2,0x24244c2711b74eb6305ff28,0x100101211000,[.raw 2 0x37ddd7f 25 0x13a021934192d022b022a32220a1d0a160a150a140a0e6415]⟩,⟨2,0xe0aaef9d43cc4685efd784,0x1001010121100,[.raw 2 0x1f7775f 25 0x134020f3a05350f330532052e052d012b081d0610040d2315]⟩,⟨2,0x1e0a161eb3362eb20763ca8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x230bddb5120003e8b7d455e,0x110101020011,[.raw 2 0x35ddff5 25 0xf3a05350f330532052e052d012b081d0610040d2315013402]⟩,⟨2,0x7fe51db5f5106ccfa14602,0x2010010001111,[.raw 2 0x3df7f55 8 0x130020132020b04]⟩,⟨2,0x65af96135921ac6bf063f0,0x2110010001111,[.raw 2 0x35f7f55 8 0x130020b04013202]⟩,⟨2,0x671ca3fbbd333d3152f418,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,0x13d17de2c66bcb8acb1c84c,0x1011012000111,[.raw 2 0x1d77fd5 23 0x14350f32052e012b0616021502140211100e2d13013a02]⟩,⟨2,0x3315acc75a996a3f2f27d6,0x1010210000111,[.raw 2 0x1df7fd5 39 0x1fa3902933802933702c53002932f02932e0c2b022a642401e61d14180a10780e04f11b012c02]⟩,⟨2,0x5e916a78e7c33a4b4abec,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xbe84d46db3f08eb5e13606,0x110012000111,[.raw 2 0x35f7fd5 10 0x13602012f012e012c06]⟩,⟨2,0xec174320cb0aeabd451b14,0x110101000211,[.raw 2 0x35ddff5 6 0x13302013402]⟩,⟨2,0x12a54b9f04f7983b0458d6,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩,⟨2,0x1a023d296cfca4804941398,0x1100210101100,[.raw 2 0x17f775f 32 0x1390204f13504f1321a2b0126142104921d0a190a1701fa160a1514140aad17]⟩,⟨2,0x44948122df7470c1aa764,0x11201010011,[.raw 2 0x3d7ddf5 32 0x4f13504f1321a2b0126142104921d0a190a1701fa160a1514140aad17013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2189.length) := [(0x43a2661b9f551b9d1b822,1,41),(0x21197887c2657dd56ea390c,11,31),(0xee6df22ca7c3c4056e914,13,43),(0x1d31ce491de728bf1d840c4,13,46),(0x5121cfd4738d5c44b0f5ea6,13,48),(0x23b6898cbe7539fff5c5640,14,14),(0x4e30b41710f8cb1135e320,14,31),(0xced70ad40b2ff414adb7cc,14,46),(0xa6e71289acf3dea5ea7ffa,14,57),(0x695c875ce41a6381eeb45d8,15,48),(0x3776cde2f22a0fbc46e2aa8,15,58),(0x7cdfd23b852d62e35fea98,16,26),(0x4199b692cc84cd62a1282c,16,43),(0x70df87b3689477cb6ab06e,16,53),(0x11ee911718f906d62114fba,17,55),(0x1efe79b88e79adb5e3238e,18,43),(0x452452ff40bd305e0b41d0e,19,45),(0x49828a13cc712ae6f65424a,19,58),(0x15d33646e4a8b5d12c8351c,20,29),(0x56003990fc1d16a931dcef8,20,35),(0x1ada1c6077468b0d562ad0,20,43),(0xf3f4af6ef2f32bb91160d9a,20,45),(0xabd120dfe7034a991292a0,20,55),(0x23c31a16685ba673d9a716a,21,55),(0xb6d60ea88f84f475955c0,22,22),(0x412646daaa601007a6cd630,23,35),(0x289a57218258b5242149fa0,24,24),(0x16438796b8e1ebb11cc288c,24,50),(0x43a0ad3d486bec6a3f028a,24,55),(0x6d344cbd1009da65013164,25,25),(0x8cc4387104c305db4f2c90,25,29),(0x155811f19997066831d96f2,25,50),(0x10036c5126a096fac4d7a80,26,46),(0x91625799afec2e26bef598,27,55),(0x297b0f0e9e542931e7a9960,28,29),(0x2334d3cc3eba11d4769d9f2,28,48),(0x68303adc5ba9f79f02b4c,28,55),(0x4868f67e54974b230ec4fc,29,30),(0x483748c531795c57ab8c450,29,32),(0x7e3c2b5c647754daf5aae4,29,39),(0x2ed91e5ca1f76cf424142c,29,41),(0x1a827ae215964ac145e7d3c,29,45),(0x2a63d5cc12acaf8440033be,29,53),(0x49a017a67015756e6a03afe,30,48),(0xe58b15f92cd258a0a6fc2,32,55),(0x314c627dfb7495fba185394,32,56),(0x1977ea75088084b747c31e8,33,34),(0xa9c16da16291039ab3872de,33,58),(0x168bc2be0fbfcca2aca7978,34,43),(0xcf6e6ccf0613dbee41b74e,35,40),(0x2195dcc2fa4f598c0b2567,38,46),(0x29aa845b75533a584447bf,38,48),(0x31398c2342d66e9b596df6,38,56),(0xc28304888c20b06b2ab5f2,38,57),(0xe33ef33dd96e36095b4714,38,58),(0x5776f06f153d4bb46a84a,40,43),(0xa56c84cf865c3cbd209af7,40,44),(0x462c03bd449c7c1877201a,40,52),(0x4046b03112c7cc24b8ef0b,40,53),(0x44a7269dd28a5f6bd011dc,41,44),(0x28c4e64aec9be330bfd2d,41,58),(0x2f391330461b7303b8efce,42,53),(0x2784b28593b39127e4d98a,42,58),(0x2cb72476d4167eb065c6f,43,43),(0x95e919e473949e73d23853,43,45),(0x1063e872e0ccf45f78d5e7d,43,46),(0x1dca183a09814ecd31c875,43,48),(0x9a3e1eee1cf973afbbe95a4,49,55),(0x1cf2cc8dde244c06b13d70f,50,50),(0x6de9c3e00f1aad6ad312186,52,57),(0x6cc0158e051b4be157cb726,53,55),(0x1be34cf0926833ee85daad2,53,57)]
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
theorem conclusion : AffineWireTree.Solves t2189 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2189

namespace W113Vega13.C08.N2192
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2192.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,5504,0x1000100120100,[.raw 2 0x1fdf7df 8 0x13b02013c020704]⟩,⟨2,0x31c10,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,78417,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020136020904]⟩,⟨2,16324,0x111011021011,[.raw 2 0x3575f75 8 0x13c020704013b02]⟩,⟨2,86116,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013602]⟩,⟨2,6622,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,23369,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x132020130020b04]⟩,⟨2,0x28a34,0x20110101100,[.raw 2 0x3fd775f 12 0x13102013c013b012e020b08]⟩,⟨2,30002,0x1121001010011,[.raw 2 0x177ddf5 12 0x13c013b012e020b08013102]⟩,⟨2,0x231f5,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,11578,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,31314,0x1010010001112,[.raw 2 0x1df7f57 11 0x13002192c012b012a1907]⟩,⟨2,13681,0x121001011011,[.raw 2 0x377dd75 13 0x13c02013b0137013001250209]⟩,⟨2,5118,0x1020110100100,[.raw 2 0x1fd77df 13 0x13b0137013001250209013c02]⟩,⟨2,0x1a7ff,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,69307,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2192.length) := [(3761,0,0),(7321,0,1),(7387,0,2),(6966,0,3),(6408,0,4),(6969,0,5),(7003,0,6),(6595,0,7),(7149,0,8),(6768,0,9),(7124,0,10),(6526,0,11),(6093,0,12),(3287,1,1),(6828,1,2),(6735,1,3),(7879,1,4),(6906,1,5),(6728,1,6),(6986,1,7),(6810,1,8),(6921,1,9),(6543,1,10),(6725,1,11),(7400,1,12),(0x4798e6,1,46),(0x1fa6eb,1,57),(3392,2,2),(6857,2,3),(7203,2,4),(7068,2,5),(6986,2,6),(6946,2,7),(7002,2,8),(7001,2,9),(6995,2,10),(6929,2,11),(6852,2,12),(3247,3,3),(7300,3,4),(7417,3,5),(6923,3,6),(7125,3,7),(6893,3,8),(7228,3,9),(6504,3,10),(6752,3,11),(7321,3,12),(0x19df5,3,53),(4051,4,4),(6307,4,5),(6707,4,6),(7199,4,7),(6137,4,8),(6728,4,9),(6802,4,10),(7852,4,11),(7773,4,12),(0x18a43e,4,44),(3455,5,5),(7268,5,6),(6958,5,7),(7504,5,8),(7029,5,9),(7519,5,10),(7061,5,11),(6714,5,12),(3524,6,6),(7018,6,7),(7242,6,8),(7087,6,9),(6947,6,10),(6729,6,11),(6932,6,12),(3603,7,7),(6918,7,8),(7085,7,9),(6977,7,10),(7315,7,11),(7548,7,12),(0x95dd8,7,35),(3737,8,8),(7193,8,9),(7231,8,10),(6651,8,11),(6382,8,12),(3526,9,9),(7212,9,10),(7154,9,11),(7077,9,12),(3329,10,10),(6358,10,11),(6977,10,12),(3506,11,11),(8021,11,12),(0x1cef41,11,56),(0x298a1,11,57),(4093,12,12),(14460,13,43),(31571,13,44),(0x95af7,13,48),(0xc0801,15,44),(28186,16,43),(0x35641,20,56),(0x48708,23,44),(0x16e61a,24,35),(1781,24,43),(57846,24,44),(0x25557,25,48),(0x160e14,29,35),(34687,29,43),(40861,29,51),(0x9a3fe,29,53),(14658,29,54),(21486,29,55),(0x36eb8,29,56),(0x2955a,29,59),(0x1d7d9,32,56),(0xcfe70,34,35),(0x1ec31,34,43),(0xef025,34,45),(0xfd9a2,34,53),(0x114f56,35,46),(0x1a8d5e,35,48),(0x124379,35,55),(0x103024,35,57),(9191,36,44),(0x6ad1d,36,53),(93010,36,54),(0x3ab90,36,55),(0x1e43b,39,56),(316,40,43),(1714,43,43),(0x19a3f,43,44),(21500,43,46),(0x251a6,43,48),(73279,43,50),(42384,43,57),(0x2902cd,44,45),(0x31601,44,47),(0xf1fd3,44,50),(0x35f79,44,60),(0x1cf9bf,45,48),(58650,45,49),(0x5fb6d,45,57),(0x89fa5,45,58),(0x17177d,46,52),(0x1f2d9,46,59),(0x27d911,47,56),(0x6dcec,48,53),(0x5f5c6,48,55),(0x70da7,48,57),(0x46135,48,59),(0x6f872,49,53),(0x7a2c7,49,55),(87969,52,56),(0x36a8d,53,56),(0x938bb,55,56),(0x5fed8,56,58),(0x29e22,56,59),(0x5415a,56,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(65968,![4,0,0,0,-4,1,4,2,0,-4,-2,3,-3]),(38419,![0,3,0,0,0,1,-4,-3,3,-3,4,3,-3]),(540,![22,-10,4,-5,-40,14,8,-13,24,1,11,-26,-39]),(1140,![7,-26,12,26,14,-40,-5,-15,25,-13,4,-16,10]),(338,![16,-27,-1,-38,28,19,-16,-5,-4,3,-40,-40,9])]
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
theorem conclusion : AffineWireTree.Solves t2192 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2192

namespace W113Vega13.C08.N2193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,60819,0x1000100110200,[.raw 2 0x1fdf5ff 10 0x13b0201360209020306]⟩,⟨2,0x41f4a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020136020904]⟩,⟨2,0x19c9a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,23867,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013602]⟩,⟨2,74734,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x132020130020b04]⟩,⟨2,0x27393,0x1000210101100,[.raw 2 0x1ff775f 28 0x13c020304012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x1f2ab,0x1010010020111,[.raw 2 0x1df7fd5 30 0x5a3b5a3a1e363c3519343c2d072b0c21021a1610020f300d01d219012c02]⟩,⟨2,17885,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,66645,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩,⟨2,91951,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2193.length) := [(7271,0,0),(14233,0,1),(14221,0,2),(14823,0,3),(14709,0,4),(14862,0,5),(14790,0,6),(14808,0,7),(14834,0,8),(14702,0,9),(14734,0,10),(14853,0,11),(14840,0,12),(7425,1,1),(14834,1,2),(14724,1,3),(14246,1,4),(14725,1,5),(14739,1,6),(14713,1,7),(14729,1,8),(0x1f68b,1,9),(14701,1,10),(14756,1,11),(0x2282a1,1,12),(0x68eee,1,18),(36622,1,37),(96072,1,47),(0x108983,1,50),(7335,2,2),(14720,2,3),(14354,2,4),(14678,2,5),(14783,2,6),(14885,2,7),(14678,2,8),(14443,2,9),(14667,2,10),(14978,2,11),(14791,2,12),(7278,3,3),(14796,3,4),(14534,3,5),(14585,3,6),(14575,3,7),(14546,3,8),(14553,3,9),(14581,3,10),(14586,3,11),(14531,3,12),(0x204c5,3,43),(0x4a4038,3,52),(0x86a240,3,53),(0x2f9560,3,54),(0x452ea,3,55),(7349,4,4),(14842,4,5),(14721,4,6),(14631,4,7),(14800,4,8),(14955,4,9),(14769,4,10),(14612,4,11),(14723,4,12),(7246,5,5),(14568,5,6),(14635,5,7),(14498,5,8),(14449,5,9),(14576,5,10),(14621,5,11),(14568,5,12),(7271,6,6),(14532,6,7),(14562,6,8),(14616,6,9),(14608,6,10),(14497,6,11),(14542,6,12),(7202,7,7),(14615,7,8),(14880,7,9),(14590,7,10),(14327,7,11),(14514,7,12),(0x22ba41,7,48),(0x1f77e,7,60),(7261,8,8),(14497,8,9),(14578,8,10),(14609,8,11),(14584,8,12),(7049,9,9),(14532,9,10),(14969,9,11),(14682,9,12),(7275,10,10),(14643,10,11),(14606,10,12),(7100,11,11),(14453,11,12),(0xf4462,11,47),(0x9709d,11,56),(7266,12,12),(88428,12,43),(0x24a3a,13,35),(0x9fed1,13,48),(0x4dac1,13,60),(13992,14,35),(18276,14,56),(0x8afa9,15,44),(44189,15,60),(31905,16,43),(16994,16,53),(0x2298f,16,56),(0x60514,17,35),(16751,22,44),(0x7f511,23,44),(0x10d29e,24,60),(0x3ccbe,26,44),(0x1b3a8c,27,35),(0xa5716,27,48),(0x2cc22,27,60),(0x801c9,29,35),(0x10140b,29,39),(0x86b6d,29,52),(0x178c7b,29,53),(0xb6901,29,54),(0x25798,29,55),(73461,30,60),(33001,31,35),(0x92823,31,48),(0x5f3a7,31,60),(0x1b27a,32,60),(0x5dd2e,33,44),(0x115ece,34,34),(0x1c8e3,34,43),(0x1f6f9e,34,45),(0x5d890,35,37),(0x45f405,35,46),(0x2cb3c4,35,53),(0x3f643c,35,57),(0x50669,36,59),(1917,38,60),(84120,39,46),(148,40,43),(34102,41,44),(5316,43,43),(29675,43,44),(0x1cedc,43,45),(17659,43,47),(0x1b607,43,50),(0xb5158,44,47),(0x28bc40,45,45),(0x200e14,45,47),(0x1e64c0,45,52),(0x47f79,45,57),(0x32505,45,59),(0x21a86,46,47),(0x1161ca,46,52),(0x543c4,46,53),(99939,46,59),(0x56f2a,48,54),(0x50950,51,53),(0xb4e2a,52,60),(11992,53,57),(0x3a9730,53,60),(0x1b22a0,54,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(413,![8,1,23,0,-13,7,-6,-25,6,40,4,-34,-11]),(69528,![3,0,0,0,-4,2,-1,0,2,-1,1,3,-4])]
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
theorem conclusion : AffineWireTree.Solves t2193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2193

namespace W113Vega13.C08.N2195
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2195.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x111d9ff,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020136020904]⟩,⟨2,0x16d32e43,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x1a338c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13b0132012f06013602]⟩,⟨2,0x48c1476,0x111011020011,[.raw 2 0x3575ff5 25 0x193c323b193719361934012b0126141d0a19140d6415012f02]⟩,⟨2,0xa007f25,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x11c66732,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,0x7eaa3b,0x1010010001112,[.raw 2 0x1df7f57 11 0x13002192c012b012a1907]⟩,⟨2,0x7476ba,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2557270,0x1100210101100,[.raw 2 0x17f775f 32 0x1390204f13504f1321a2b0126142104921d0a190a1701fa160a1514140aad17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2195.length) := [(0x871ac,0,0),(0x10eab2,0,1),(0x10eafd,0,2),(0x10e69c,0,3),(0x10e0bf,0,4),(0x10e86a,0,5),(0x10e998,0,6),(0x10ea7b,0,7),(0x10eb51,0,8),(0x10e6d0,0,9),(0x10e82c,0,10),(0x10eea7,0,11),(0x10ea64,0,12),(0x873ae,1,1),(0x10e979,1,2),(0x10e664,1,3),(0x10e87f,1,4),(0x10e75a,1,5),(0x10e856,1,6),(0x10e663,1,7),(0x10e6e1,1,8),(0x10e58a,1,9),(0x10e7b6,1,10),(0x10e9db,1,11),(0x10e842,1,12),(0x8746e,2,2),(0x10e67b,2,3),(0x10e9d2,2,4),(0x10e706,2,5),(0x10e63f,2,6),(0x10e700,2,7),(0x10e647,2,8),(0x10e65b,2,9),(0x10e885,2,10),(0x10e7d4,2,11),(0x10e7c3,2,12),(0x87559,3,3),(0x10eb0f,3,4),(0x10e97b,3,5),(0x10e9f0,3,6),(0x10e7af,3,7),(0x10e696,3,8),(0x10e8f6,3,9),(0x10e8b0,3,10),(0x10e539,3,11),(0x10e734,3,12),(0x3647f87,3,43),(0x6c6cf2ca,3,55),(0x870c4,4,4),(0x10eadb,4,5),(0x10ec23,4,6),(0x10e958,4,7),(0x10ea30,4,8),(0x10e929,4,9),(0x10e95d,4,10),(0x10eafa,4,11),(0x10e983,4,12),(0x87456,5,5),(0x10e813,5,6),(0x10e712,5,7),(0x10e5e1,5,8),(0x10e8de,5,9),(0x10e95a,5,10),(0x10e4b5,5,11),(0x10e791,5,12),(0x8727e,6,6),(0x10e779,6,7),(0x10e618,6,8),(0x10eadc,6,9),(0x10e9cc,6,10),(0x10e1d3,6,11),(0x10e71c,6,12),(0x87490,7,7),(0x10e917,7,8),(0x10e875,7,9),(0x10e62d,7,10),(0x10e770,7,11),(0x10e7f9,7,12),(0x875bb,8,8),(0x10e87b,8,9),(0x10e505,8,10),(0x10ea08,8,11),(0x10e654,8,12),(0x87456,9,9),(0x10e722,9,10),(0x10e801,9,11),(0x10e850,9,12),(0x8749b,10,10),(0x10e661,10,11),(0x10e834,10,12),(0x87438,11,11),(0x10e57f,11,12),(0x87447,12,12),(0x2b898e82,13,59),(0x112a6736,14,56),(0x9734e46,16,35),(0x15fc400,16,43),(0x1692463,16,60),(0x1fa93821,17,56),(0x11ba34f0,18,56),(0x1a01641c,20,55),(0x1204d6e0,20,59),(0x971d01b,22,59),(0x1451e0dc,25,45),(0x458ecb3b,29,35),(0x391a70,29,43),(0xbcd4bb0,29,53),(0x9f611f5,29,55),(0x432d2def,29,56),(0xa9ac364,29,60),(0x2b186b92,32,59),(0x6dba735d,34,35),(0xd9f782d,34,43),(0x1ff9492a,34,52),(0x91bde6af,34,53),(0x193582a,34,60),(0x1898c4cb2,35,46),(0x15208130,35,55),(0x137d61c2e,35,57),(0x87a3569,36,43),(0x42a11dd9,36,52),(0x7e6c423b,36,53),(0xd963313,36,57),(0x7eef679,36,60),(0x136e9b7,38,56),(0x191e8de,38,59),(0x230d0c,43,43),(0x4f8aa44,43,46),(0x50eb737,43,50),(0x425210,43,56),(0x2a34d45,43,57),(0x4f3538f,43,59),(0x51e07ac8,44,44),(0x32423466,44,47),(0x38071053,44,52),(0x2cbf64d0,44,55),(0x70d32488,44,57),(0x201a4578,45,52),(0x2d86e10b,45,54),(0x14d25173,45,55),(0xc9f11c3,45,58),(0x8fad4662,45,60),(0x230a6a7f,46,52),(0x26c4d779,46,53),(0x3653203f,46,56),(0x45308199,46,59),(0x55bb2667,46,60),(0xaf195b73,48,56),(0x4d092433,48,59),(0xf636a1c,48,60),(0xc7dd7be,49,53),(0x22971038,49,55),(0x1d5c66c5,50,52),(0x33a6c443,50,53),(0x277c626c,50,56),(0x14a450a7,51,55),(0x78a8b6d,53,55),(0x19679eba,53,59),(0x8d447ef,55,56),(0x1c0e68b,55,59),(0x1c575f4c,55,60),(0x92e20601,56,57),(0x40acf640,56,58),(0x1b35666,57,57),(0x3e95bffc,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26462,![12,-15,-14,26,18,-7,-26,7,4,26,4,-40,-7]),(0x2e72c,![12,40,1,-30,3,-1,-24,-7,1,10,1,-6,-9]),(0x3d6d6,![23,-22,27,5,-40,11,31,-21,-5,-10,-17,7,2]),(0x44f70,![24,-40,-9,30,7,-20,-13,30,15,0,-20,-15,3]),(0x91d5b,![22,15,2,-35,-8,-19,-20,7,32,-7,-23,40,-8]),(0x1ff215,![13,7,-5,-34,-21,-5,0,22,-15,17,-3,-28,40]),(0x245af58,![0,3,-4,-3,3,1,-1,3,1,-1,-1,0,-1]),(0x2b3e5,![15,30,32,-34,-20,-2,4,-16,-23,-40,5,31,9])]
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
theorem conclusion : AffineWireTree.Solves t2195 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2195

namespace W113Vega13.C08.N2196
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2196.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x17f6a0423a82e67064,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0xbdacf20385cef9ae84,0x1000100121100,[.raw 2 0x1fdf75f 29 0x12f02193b143719361e34142c012b021e0e1d02190210120d1e014b19]⟩,⟨2,0xe7b2b3604fa39e82d8,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020136020904]⟩,⟨2,0x177bcdf707ed8f4100,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,0x3c3c2bad77d173c04,0x111011020011,[.raw 2 0x3575ff5 29 0x193b143719361e34142c012b021e0e1d02190210120d1e014b19012f02]⟩,⟨2,0x69d1862dc81d3c367c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x13b0132012f06013602]⟩,⟨2,0x2561f3585b0198b474,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12e02012f020b04]⟩,⟨2,0x40a3df20a1eca15b4,0x2110010001111,[.raw 2 0x35f7f55 8 0x130020b04013202]⟩,⟨2,0x110fb5b67091f520e5c,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,0x3e3feafb84af945690,0x2010010001111,[.raw 2 0x3df7f55 8 0x130020132020b04]⟩,⟨2,0x28e2e735d11cf4a1f8,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13a02012c02]⟩,⟨2,0xc34c128ff22049aab0,0x1000210101110,[.raw 2 0x1ff7757 31 0x138027d3c193b193a7d391937062b01262820781d0a1c141101960902ac19]⟩,⟨2,0x1f30b15b71e3573be8,0x111201010001,[.raw 2 0x357ddfd 31 0x7d3c193b193a7d391937062b01262820781d0a1c141101960902ac19013802]⟩,⟨2,0x48bd64a74c79b72d70,0x121101010001,[.raw 2 0x375ddfd 31 0x7d3c193b193a7d391937062b01262820781d0a1c141101960902ac19012d02]⟩,⟨2,0xe3c606084874b8be4,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2196.length) := [(0x1abf4493f92c3767de0,1,13),(0x41e5cb6c2be5aa76f50,1,45),(0x24767870f778b87d44,13,43),(0xb37e4617c4422fd528,13,45),(0x2fe80b86c796b79fe10,13,56),(0x1be6f565dae7a416200,15,56),(0xd337aa0727616af730,16,35),(0x43842db58048b135d2,16,43),(0x1b5d00622bbe693b780,16,45),(0x106ebe20be4c49e610c,16,57),(0x23194ddd5f2253926e4,16,59),(0x2b5147e10e237e35188,17,45),(0x34689e0fe38f40ea30,18,35),(0x148a98caedacb254908,20,35),(0x5d50e7147bfdc8c6c,20,43),(0x6658a13d57a59f87ac,20,56),(0x880ed77568d9659278,24,44),(0x19eb72fe5aec4dc20c8,25,56),(0x20c68a59b75708f690,26,45),(0x20a85a2217bba8ae694,26,56),(0x53afb17837de3c5f80,26,60),(0x366986a7b5845661838,29,35),(0x2062719ace85396290,29,43),(0x24c4be2837386337a8,29,52),(0x173f85290d68375d0c8,29,53),(0x3b07014a1110c3cbeb8,29,55),(0x3ddc5ebfe5083e7b4f8,29,59),(0xf294cd7e93cc4b5d3c,30,56),(0x1aeb153711db179fc8,32,59),(0x712683763d3b40de54,34,43),(0x4ce3a2c026c79191fb0,34,53),(0x9602cd50b735b9d090,34,55),(0x8ec540cad6605bda24,35,40),(0x1e8d48d7485614c32c,35,41),(0x2bf7dd796357cc6ef8,35,42),(0x995a07253d0814ab15c,35,48),(0x17292457f4c22cf6ab4,35,58),(0x5c7ea68dc6c8722a09c,35,60),(0x6321f956f5daf79c8f4,36,53),(0x52544d11987e3b45c34,36,59),(0x9df0a0789fd0386cd4,38,44),(0x4e39be8571f06ba7a,38,56),(0x1039ca40ce3149c91,40,43),(0x23137f17963ba8cde,40,44),(0x1dd32f0f0ade5deb30,40,59),(0x23daf37e3bb01bee8,41,56),(0x62359222424f0ac7a,41,59),(0x48b7c109268cc2d11,43,43),(0xbac987f656858e60b9,43,44),(0x222befe6a265f7acca,43,45),(0x4ec873d9c5e141c93e,43,47),(0x33e6fcc8b78e43632e,43,48),(0xeff170cbc852a90c2,43,50),(0x64d6313ed6355235cb,43,60),(0x23c96deb6cad20aa0a2,44,44),(0x25cfc8a9d2b2e301d8a,44,47),(0x10be28af921e95b4d9c,44,49),(0x410fd1914cbcd76178,44,57),(0x4369908980b7d0a00b2,45,52),(0x2d34114f040f14a8bb8,45,54),(0x4bea20fdb73d877820,45,56),(0x124134a12b3bfb82ad8,45,57),(0x1a1521d4abfadb8f0d2,47,53),(0x3e995f5fdbdfb28fa16,48,53),(0xcb6b815d57ad214b0,48,55),(0x61cdcb41f4815b8cb50,49,49),(0x14954ef26cb4be17b4,49,55),(0x150278afc6310494684,49,60),(0x29674932e1bfd495cb8,51,55),(0x6f404553db3d69c93e,51,60),(0x45b14a31121a9739608,52,60),(0x11d8d12ab7803c42dd8,53,60),(0xc9aa2994d5ec55250e,54,59),(0xc036a607d508d85914,54,60),(0x177f2e5d16da0c64cac,55,56),(0xbe0ab659f2620f4e56,57,57),(0x6a17980db7ec54b7cbc,59,60)]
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
theorem conclusion : AffineWireTree.Solves t2196 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2196

namespace W113Vega13.C08.N2197
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2197.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x24965,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,14132,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12f020139020b020706]⟩,⟨2,0x1dd93,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020136020904]⟩,⟨2,46399,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1320130012c06013602]⟩,⟨2,14758,0x1100100121100,[.raw 2 0x17df75f 10 0x12f020b040139020704]⟩,⟨2,22824,0x101102111000,[.raw 2 0x375f57f 10 0x12c0201360132013006]⟩,⟨2,14365,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,26522,0x1001010121100,[.raw 2 0x1f7775f 10 0x1340201390224020b06]⟩,⟨2,72312,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x132020130020b04]⟩,⟨2,43133,0x2101101110000,[.raw 2 0x375d5ff 8 0x132020b04013002]⟩,⟨2,15765,0x20110101100,[.raw 2 0x3fd775f 10 0x131020139020c020b06]⟩,⟨2,44218,0x2010010001111,[.raw 2 0x3df7f55 8 0x130020132020b04]⟩,⟨2,38531,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,84014,0x1010012000111,[.raw 2 0x1df7fd5 10 0x1360132013006012c02]⟩,⟨2,15983,0x110101020011,[.raw 2 0x35ddff5 10 0x1390224020b06013402]⟩,⟨2,717,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,12987,0x121101110000,[.raw 2 0x375d5ff 17 0x2390137012f012c0125040b020d013002]⟩,⟨2,14499,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,83185,0x1121001010011,[.raw 2 0x177ddf5 10 0x139020c020b06013102]⟩,⟨2,0x25ace,0x1020110101100,[.raw 2 0x1fd775f 15 0x1310130012f012502090139020b04]⟩,⟨2,1561,0x111011020011,[.raw 2 0x3575ff5 10 0x139020b020706012f02]⟩,⟨2,7655,0x110101000211,[.raw 2 0x35ddff5 6 0x13302013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2197.length) := [(3283,0,0),(10032,0,1),(9874,0,2),(9051,0,3),(6597,0,4),(8610,0,5),(9315,0,6),(9150,0,7),(9311,0,8),(8873,0,9),(8935,0,10),(9356,0,11),(8868,0,12),(3328,1,1),(8758,1,2),(8458,1,3),(10027,1,4),(9254,1,5),(7897,1,6),(7804,1,7),(7471,1,8),(9115,1,9),(7671,1,10),(7092,1,11),(9096,1,12),(3270,2,2),(8384,2,3),(10669,2,4),(9077,2,5),(7209,2,6),(8776,2,7),(8706,2,8),(7453,2,9),(9333,2,10),(8742,2,11),(7788,2,12),(4256,3,3),(8974,3,4),(8529,3,5),(8660,3,6),(8600,3,7),(8570,3,8),(8654,3,9),(8677,3,10),(8638,3,11),(8564,3,12),(0x6ef73,3,16),(48983,3,43),(3023,4,4),(7949,4,5),(10120,4,6),(8985,4,7),(9254,4,8),(9278,4,9),(8530,4,10),(9379,4,11),(9049,4,12),(3713,5,5),(10035,5,6),(8767,5,7),(9124,5,8),(8811,5,9),(8593,5,10),(9523,5,11),(8457,5,12),(0x12260c,5,56),(3397,6,6),(8667,6,7),(8160,6,8),(8046,6,9),(9076,6,10),(7871,6,11),(8579,6,12),(4144,7,7),(8238,7,8),(8971,7,9),(8243,7,10),(8148,7,11),(8886,7,12),(3984,8,8),(9020,8,9),(8186,8,10),(7710,8,11),(9028,8,12),(0x8d75e,8,44),(3976,9,9),(9332,9,10),(9105,9,11),(8203,9,12),(0x1539b4,9,35),(4008,10,10),(8085,10,11),(9129,10,12),(0x202473,11,11),(9194,11,12),(0x1fff2f,11,35),(31967,11,43),(0x161d87,11,45),(0x59830,11,48),(4110,12,12),(81730,12,43),(0x37c60,13,48),(0x3aff5,15,44),(20707,16,43),(0x1a1ae,18,45),(0x5ac2c,18,57),(0x4a116,19,56),(0x255b1,20,56),(95862,23,44),(70719,23,56),(0x1657be,24,35),(1810,24,43),(0x671ca,24,47),(24980,24,52),(0x1e1e0,24,56),(0x410b5,28,56),(0x7aebb,29,35),(25424,29,43),(0x6d8fb,29,44),(0x3469f,29,49),(0x35c04,29,53),(42447,29,54),(0x26c8b,29,55),(0x82399,29,57),(53732,30,44),(8101,31,49),(0x2b168,31,55),(0x415ae,32,44),(0x4e456,32,56),(0x335d4,33,44),(15864,34,43),(0x11e521,34,45),(65149,35,40),(0xb4983,35,46),(0xb7b85,35,55),(0x842d1,36,49),(3121,40,43),(42779,40,44),(10515,41,56),(1277,43,43),(7918,43,47),(26552,43,56),(0x1da48,44,53),(0x162726,45,48),(0x1a8701,46,52),(0x5006d,46,54),(0x505d7,46,57),(0x4196b,47,47),(0x1c9a6,47,56),(0x5ff91,48,54),(0xbec1e,49,49),(0x6c1d8,49,57),(0x3ec38,50,56),(0x765dc,51,55),(86187,55,55),(0x2ad41,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(50875,![3,1,0,0,-4,3,0,-2,1,0,1,-1,-3]),(81,![2,-26,40,0,-17,-9,24,-15,-15,28,-27,-18,18]),(87,![16,-33,-12,0,29,34,-40,-9,-23,-1,-5,-34,9])]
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
theorem conclusion : AffineWireTree.Solves t2197 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2197

namespace W113Vega13.C08.N2199
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2199
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2199.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x471b3a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013602]⟩,⟨2,0xab635ec,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1320130012c06013602]⟩,⟨2,0x9c6cd0,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xb98c680,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020136020904]⟩,⟨2,0x1235489,0x1000100121100,[.raw 2 0x1fdf75f 10 0x12f0201380207020106]⟩,⟨2,0x5b42760,0x110101020001,[.raw 2 0x35ddffd 10 0x1380224040134020104]⟩,⟨2,0xe4d8b7,0x110101000211,[.raw 2 0x35ddff5 6 0x13302013402]⟩,⟨2,0x7459b3b,0x20110101100,[.raw 2 0x3fd775f 10 0x131020138020c020106]⟩,⟨2,0x3631c11,0x1121001010011,[.raw 2 0x177ddf5 10 0x138020c020106013102]⟩,⟨2,0x21132e1,0x2110010001111,[.raw 2 0x35f7f55 8 0x130020b04013202]⟩,⟨2,0x30708fe,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,0x16ae2f0,0x1010010001112,[.raw 2 0x1df7f57 11 0x13002192c012b012a1907]⟩,⟨2,0x11d95e1,0x1010012000111,[.raw 2 0x1df7fd5 10 0x1360132013006012c02]⟩,⟨2,0x18258f9,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x430aab5,0x1020110101100,[.raw 2 0x1fd775f 15 0x1310130012f012502090138020104]⟩,⟨2,0x3c75f84,0x110101020011,[.raw 2 0x35ddff5 10 0x1380224020106013402]⟩,⟨2,0xe821bd,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2199.length) := [(0x97b48,0,0),(0x12eb2d,0,1),(0x12e77d,0,2),(0x12ed3f,0,3),(0x12f3d3,0,4),(0x12e8f7,0,5),(0x12ece0,0,6),(0x12eab6,0,7),(0x12e8f1,0,8),(0x12efc4,0,9),(0x12ed33,0,10),(0x12ea36,0,11),(0x12ed1f,0,12),(0x977b9,1,1),(0x12eeb4,1,2),(0x12ed34,1,3),(0x12eac6,1,4),(0x12eeda,1,5),(0x12edb1,1,6),(0x12edaf,1,7),(0x12ed28,1,8),(0x12ed87,1,9),(0x12ed5a,1,10),(0x610010b7,1,11),(0x12ee16,1,12),(0x1474142a,1,18),(0x35047f9,1,46),(0xd225980,1,50),(0x378ac69,1,51),(0xdabf360,1,55),(0x1c996ff9,1,56),(0x97980,2,2),(0x12ed1e,2,3),(0x12eae6,2,4),(0x12ec81,2,5),(0x12ed53,2,6),(0x12ed47,2,7),(0x12f1e1,2,8),(0x12e947,2,9),(0x12edba,2,10),(0x12f12b,2,11),(0x12ec38,2,12),(0x976ae,3,3),(0x12ecaa,3,4),(0x12ed2f,3,5),(0x12ed7d,3,6),(0x12ecf1,3,7),(0x12ed65,3,8),(0x12ed3d,3,9),(0x12edf0,3,10),(0x12edb9,3,11),(0x12ecde,3,12),(0x5288752,3,43),(0x1ca80970,3,45),(0xe50695a7,3,50),(0x26030022,3,57),(0x9789b,4,4),(0x12e8e3,4,5),(0x12ec13,4,6),(0x12ea6f,4,7),(0x12ee45,4,8),(0x12ea6b,4,9),(0x12f01e,4,10),(0x12ed43,4,11),(0x12e7ca,4,12),(0x97ac3,5,5),(0x12ecef,5,6),(0x12f1bc,5,7),(0x12ea5f,5,8),(0x12f10a,5,9),(0x12ea44,5,10),(0x12eb44,5,11),(0x12f153,5,12),(0x9770c,6,6),(0x12ece0,6,7),(0x12ec93,6,8),(0x12ee0c,6,9),(0x12ee05,6,10),(0x12eec6,6,11),(0x12edb7,6,12),(0x9771c,7,7),(0x12ee18,7,8),(0x12edb0,7,9),(0x12ed0f,7,10),(0x12ea64,7,11),(0x12ee2b,7,12),(0x97848,8,8),(0x12e9d2,8,9),(0x12ec22,8,10),(0x12f000,8,11),(0x12ed91,8,12),(0x97860,9,9),(0x12ee9f,9,10),(0x12ec60,9,11),(0x12ed53,9,12),(0x97595,10,10),(0x12ec27,10,11),(0x12f052,10,12),(0x9763d,11,11),(0x12ef13,11,12),(0xb56e150b,11,48),(0x97520,12,12),(0x147193a,13,44),(0x2bf8573,13,48),(0x98626a3,15,44),(0x16e00bb,16,35),(0xeed970,16,43),(0x2871b0e2,16,44),(0x5f9b41f,16,47),(0x13f0d239,16,48),(0x10a27d5,16,53),(0x142a83a,18,43),(0xbcf0d47,18,44),(0x2b7fef5d,18,45),(0x5c97fdd,20,35),(0xb9dd4f,20,53),(0x56e4fe5,23,44),(0x6b5a7477,24,35),(0x100a7b79,24,47),(0x295371a,25,34),(0x1b733c5,25,48),(0x10e654c8,29,35),(0x943f374,29,53),(0x98e6696,29,54),(0x76c68d1,31,45),(0x16e76ff6,31,53),(0x51da38,31,55),(0xc2d92bb,33,44),(0x61545f98,34,35),(0x3c1729cc,34,36),(0x37aabae1,34,53),(0x1102ad25f,35,36),(0x20642c1a,35,46),(0x3602ad01,36,39),(0x220380c,36,43),(0x72fde84,36,44),(0x135642d6,36,47),(0x859086f,36,49),(0x272e39bd,36,52),(0xe7b6fd6,36,55),(0x3aeb1ca7,36,56),(0x2261a60,40,44),(0x29a2f4b,43,46),(0x351c68,43,48),(0x6e90ec,43,57),(0x333e00ad,44,47),(0x79dc4700,45,48),(0x1fe2ba17,47,57),(0x56e5f98,48,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68505,![9,-10,-29,0,7,25,-5,17,-21,23,-14,-40,17]),(0x26ad5,![22,-11,-10,0,11,-14,-5,4,-32,14,0,40,9]),(0xf1c3d,![5,2,7,-7,-32,8,-2,-24,24,-24,39,22,-40]),(0x35dd873,![1,0,-1,1,4,-1,-3,-3,2,-3,0,-1,1]),(0x2e683,![10,-1,-8,7,40,-12,-29,-35,21,-31,2,-14,12]),(0x6b0b9,![40,3,-34,8,7,-33,20,-17,-26,24,25,8,-7]),(0xa247a,![9,0,4,0,-13,10,-7,12,7,-15,12,14,-40]),(0x92154,![30,-10,-16,0,-2,-40,28,-2,-23,18,16,31,-6]),(0x4e61878,![1,-2,-1,0,-3,1,1,1,0,0,3,-1,-4]),(0x21d094d,![0,2,-1,0,-3,4,1,1,-4,4,-1,2,2]),(0x73473,![1,19,-11,0,-32,40,9,11,-40,38,-8,18,22]),(0xbc127,![40,-23,-17,0,20,-25,0,-6,-28,14,4,19,1]),(0x11bbab,![12,1,-2,0,-18,-7,3,7,4,-14,27,40,-37]),(0xe997b,![14,-6,-3,0,-10,1,17,18,-40,30,-13,23,13]),(0xc732f,![40,-4,-18,0,34,-15,-12,-15,-9,-3,-3,-2,-8])]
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
theorem conclusion : AffineWireTree.Solves t2199 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2199

namespace W113Vega13.C08.N2200
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2200.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xca8d159,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020136020904]⟩,⟨2,0x20a1275,0x1001100111200,[.raw 2 0x1f5f57f 8 0x12f020904013602]⟩,⟨2,0x8b8a3e5,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1320130012c06013602]⟩,⟨2,0x2dac597,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1320201360130012c06]⟩,⟨2,0x2021145,0x110011000211,[.raw 2 0x35f5ff5 8 0x13602012f020904]⟩,⟨2,0x6ef6b0d,0x20110101100,[.raw 2 0x3fd775f 10 0x131020138020c020106]⟩,⟨2,0x5c0705f,0x110101020011,[.raw 2 0x35ddff5 10 0x1380224020106013402]⟩,⟨2,0x249fd06,0x110101020001,[.raw 2 0x35ddffd 10 0x1380224040134020104]⟩,⟨2,0x942bc1,0x1000110121100,[.raw 2 0x1fd775f 10 0x1340224040138020104]⟩,⟨2,0x7210d,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,0x3eff004,0x2110010001111,[.raw 2 0x35f7f55 8 0x130020b04013202]⟩,⟨2,0x16e0a36,0x1010012000111,[.raw 2 0x1df7fd5 10 0x1360132013006012c02]⟩,⟨2,0x2ee345e,0x1121001010011,[.raw 2 0x177ddf5 10 0x138020c020106013102]⟩,⟨2,0x496933,0x110012000111,[.raw 2 0x35f7fd5 10 0x1360201320130012c06]⟩,⟨2,0x727ae68,0x1020110101100,[.raw 2 0x1fd775f 15 0x1310130012f012502090138020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2200.length) := [(0x64513,0,0),(0xc8489,0,1),(0xc87a3,0,2),(0xc87af,0,3),(0xc8650,0,4),(0xc88d2,0,5),(0xc8718,0,6),(0xc8906,0,7),(0xc877f,0,8),(0xc86d6,0,9),(0xc8668,0,10),(0xc85f4,0,11),(0xc85f9,0,12),(0x6457b,1,1),(0xc84b1,1,2),(0xc87b3,1,3),(0xc8775,1,4),(0xc8a4f,1,5),(0xc8a0b,1,6),(0xc8c91,1,7),(0xc872d,1,8),(0xc88c7,1,9),(0xc83d6,1,10),(0xc8412,1,11),(0xc8c88,1,12),(0x98acfbc,1,46),(0x224289ce,1,55),(0x1a1f82dc,1,56),(0x64383,2,2),(0xc8767,2,3),(0xc894f,2,4),(0xc858d,2,5),(0xc85b5,2,6),(0xc872a,2,7),(0xc8887,2,8),(0xc8661,2,9),(0xc8903,2,10),(0xc86a6,2,11),(0xc869e,2,12),(0x643a7,3,3),(0xc877d,3,4),(0xc874a,3,5),(0xc8765,3,6),(0xc874a,3,7),(0xc8771,3,8),(0xc874f,3,9),(0xc8766,3,10),(0xc8788,3,11),(0xc8724,3,12),(0xe41e69c,3,25),(0x331871,3,38),(0x3e97b69,3,40),(0xcf1d5cc,3,45),(0x9c59c8e1,3,47),(0x50ef0d49,3,48),(0x12faf33b,3,53),(0x6456a,4,4),(0xc8232,4,5),(0xc85ac,4,6),(0xc812a,4,7),(0xc87f1,4,8),(0xc867a,4,9),(0xc8a52,4,10),(0xc8a3f,4,11),(0xc882b,4,12),(0x64753,5,5),(0xc8a55,5,6),(0xc8cfa,5,7),(0xc85b0,5,8),(0xc8938,5,9),(0xc843a,5,10),(0xc86b8,5,11),(0xc863e,5,12),(0x64491,6,6),(0xc8a52,6,7),(0xc8696,6,8),(0xc884e,6,9),(0xc8664,6,10),(0xc871e,6,11),(0xc87a3,6,12),(0x644fb,7,7),(0xc849a,7,8),(0xc898c,7,9),(0xc86a3,7,10),(0xc8a21,7,11),(0xc847f,7,12),(0x643ec,8,8),(0xc86b1,8,9),(0xc8920,8,10),(0xc893d,8,11),(0xc8673,8,12),(0x64443,9,9),(0xc86f4,9,10),(0xc870a,9,11),(0xc876f,9,12),(0x64367,10,10),(0xc853d,10,11),(0xc898f,10,12),(0xed1f0bb0,11,11),(0xc8abd,11,12),(0x5fc64a1,11,14),(0xf6fec19,11,45),(0x3871cd0c,11,46),(0x6dd73ce4,11,48),(0x202a663d,11,49),(0xfb0c217,11,52),(0xf40c68a,11,53),(0xe59e2f3,11,54),(0x64402,12,12),(0x3ff9510a,12,44),(0x55831d0,13,44),(0x3d24577a,13,48),(0x70cb6ca,15,44),(0x83fc6d9,16,35),(0xe373d2,16,43),(0x217fb125,16,44),(0x3f6768d,16,47),(0x1da77361,16,57),(0x39754f,18,25),(0x1f81ea2d,18,35),(0xa95512,18,43),(0x25719013,18,45),(0x1ec6aae,19,44),(0x16159e51,23,44),(0x343b92c,24,25),(0x6f9d4bbe,24,35),(0x214c1038,24,47),(0x1412497,29,43),(0x291bed7c,29,44),(0x1d6a64f,29,56),(0x34fb0c8,29,57),(0x9b916f7,31,31),(0xd178bb0,31,55),(0x1ef77a44,31,57),(0x18b67a8c,33,44),(0x5a53f887,34,35),(0xe755ac8,34,45),(0x529a0733,34,47),(0x37191a2,34,53),(0x3d9fee90,35,36),(0x4698e372,35,46),(0x9ec5246,36,43),(0x7039713f,36,44),(0xc42b931f,36,45),(0x129e9724,36,47),(0x1b561b5b,36,49),(0x1e27df69,36,52),(0x41a936e7,36,56),(0xe44db4c,36,57),(0x85e66b,38,48),(0xbb9552,41,44),(0xf8a77e,43,46),(0xc7e6fa,43,57),(0x25f2053b,45,48),(0xb5740ca,46,54),(0x39a32a7a,46,57),(0xf9029d,48,54),(0x927e8c4,53,57),(0xbd7ada8,55,57),(0xc097294,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5670fe,![3,-1,0,0,-3,4,1,3,0,0,-2,-1,-2]),(0x3870f,![31,-10,-3,0,-33,40,7,25,-4,-2,-18,-6,-24]),(83872,![6,-32,-25,0,12,-11,-25,13,8,-11,40,-6,-34]),(0xe5f10,![8,27,7,0,-20,0,1,-26,-12,2,25,40,-29]),(0x113556,![8,-20,-3,0,-26,14,-3,28,-8,15,19,0,-40]),(0x708a0,![11,-40,11,0,21,-32,-25,-25,13,-16,22,1,-17])]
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
theorem conclusion : AffineWireTree.Solves t2200 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2200

namespace W113Vega13.C08.N2201
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2201.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x6cd8dff689d20,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x59acffe0ee1ec,0x1001200111000,[.raw 2 0x1f7f57f 27 0x1360219350b2b012a03c2240a1f641e641b0a130a0f640e048d15]⟩,⟨2,0x73d4e97292c8,0x1001210111000,[.raw 2 0x1f7757f 8 0x136020704013302]⟩,⟨2,0xaac6c7a6fcc8,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩,⟨2,0xe53ce7e1cff8,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,0x10d2af10a047c,0x1001100211000,[.raw 2 0x1f5fd7f 31 0x13602492b242a012901280dd623142005e41e141a0a160a1302fc0e0ea117]⟩,⟨2,0x173ec6d1b6a60,0x1001200110001,[.raw 2 0x1f7f5fd 13 0x1936012b012a19070135020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2201.length) := [(0x2a7d4807ce5e90,1,36),(0x4fffbd5647cdf0,3,36),(0x5b7ce24029bd0,7,11),(0x18a796e6f27c8,7,44),(0x20d7ce9b375ac0,11,13),(0x655ccfc190760,11,16),(0xe9d880eb4cc0,11,25),(0x556ab29fbaace0,11,48),(0x316450710ada0,11,52),(0x11f879454bfbe0,11,53),(0x12d054b84c0f0,13,13),(0x21ab961f2f6ed0,13,35),(0xf44bf93ade2,13,43),(0x8eb93cf444150,13,44),(0x22ed3c20c9d08,13,46),(0x6466f230ed240,13,48),(0x15f36cc1106544,13,54),(0x1b3175c78e510,14,25),(0x14e36ce4beb650,14,35),(0x611c81ddbce58,14,54),(0x21eea86482588,15,44),(0x7cdaa7a8ce110,16,35),(0xad658caa3ddc,16,43),(0xff0c7027c4e98,16,53),(0xd374e56376430,17,35),(0x11ba3a29576cd0,17,54),(0x161d0126214da0,18,35),(0x20d7f42880ba,18,43),(0x15ec4c160f320,19,35),(0xdcc2bad791c30,20,35),(0x3f2ce0922100,23,35),(0x5c1eb4b9a9310,24,34),(0x61701b2ae27e0,24,35),(0x355e1e642efe8,24,49),(0x1dad3bf018870,25,29),(0x24bafdbb54ea,25,43),(0x2cc86aff1e190,25,44),(0x3a76203ad330,25,48),(0x39058067dc318,25,52),(0x47a3087690fd8,26,54),(0x5a33577275d8,27,50),(0x1558d8f4df990,29,29),(0x24bafdbb54ea,29,43),(0x4689b3d4901e8,29,49),(0x2dad10f1d5764,29,54),(0x76140106bddd0,30,30),(0x100fd28dd7b84,30,43),(0x2b7af43a22180,30,44),(0x5d8a455f30f2,31,43),(0x168ccddaf881d0,31,47),(0x97dbaf0591190,33,35),(0x52cd6544a3470,33,36),(0x50c62dadd6b590,34,34),(0x11fdad51247738,34,47),(0x2489d424c3fe0,34,49),(0x1ce9f0a422b820,34,50),(0x2fdb51647ba6e0,35,48),(0x6f97aed1a226,36,43),(0x12eb9738169568,36,44),(0xcd8c25830a188,36,47),(0x16def10a705cd8,36,52),(0x5b09e46588140,36,53),(0x37e03fb9b188,38,44),(0x3ac4c92bbb1,40,43),(0x54c69df82628,41,44),(0x3491a6d21650,42,47),(0x1355b855d5e6,43,43),(0x22164b607567d,43,46),(0x113c54b7b7440,43,53),(0x17e20001bce8a,43,54),(0x800c0d21fb760,44,49),(0x7b5d093b0ff10,44,53),(0x1b6849a8b7ecb8,45,46),(0x1c9b000189d998,45,54),(0x7268d170513ac,46,47),(0x3ad343a1cd648,46,48),(0xdfe9a25bf8288,46,52),(0x2452a9757f47d0,46,53),(0x25c2e4c0417d86,47,54),(0x218fb60b8691c,50,54),(0x4743b4c3a2d7a,52,54),(0xf2c744aa583dc,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2201 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2201

namespace W113Vega13.C08.N2203
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2203.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x33bdc,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x53f0c,0x1121001010011,[.raw 2 0x177ddf5 23 0x536053505320530052d0220041d020e020d0f13013102]⟩,⟨2,64763,0x1101001210001,[.raw 2 0x177ddfd 8 0x135020604012702]⟩,⟨2,87026,0x101101112000,[.raw 2 0x375d5ff 6 0x12c02013002]⟩,⟨2,9486,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x20298,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩,⟨2,20938,0x2110010001111,[.raw 2 0x35f7f55 8 0x130020b04013202]⟩,⟨2,40665,0x1010010001112,[.raw 2 0x1df7f57 11 0x13002192c012b012a1907]⟩,⟨2,20527,0x1101000210001,[.raw 2 0x177fdfd 8 0x135020127020604]⟩,⟨2,15815,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135020604]⟩,⟨2,53293,0x110101000211,[.raw 2 0x35ddff5 6 0x13302013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2203.length) := [(10710,0,0),(20402,0,1),(19352,0,2),(17059,0,3),(16923,0,4),(18031,0,5),(18361,0,6),(17856,0,7),(18052,0,8),(17979,0,9),(17617,0,10),(17365,0,11),(18458,0,12),(9118,1,1),(18310,1,2),(0x1ed64b,1,3),(19129,1,4),(17965,1,5),(17767,1,6),(19010,1,7),(17370,1,8),(17619,1,9),(18769,1,10),(18247,1,11),(18680,1,12),(82,1,17),(0x27b0b5,1,46),(0x2cc65f,1,47),(0x1d24eb,1,48),(0xd9d91,1,49),(0x3608ae,1,53),(9485,2,2),(18938,2,3),(18394,2,4),(18498,2,5),(18360,2,6),(18482,2,7),(18575,2,8),(18593,2,9),(18131,2,10),(17829,2,11),(18668,2,12),(10827,3,3),(18563,3,4),(19423,3,5),(17903,3,6),(18259,3,7),(19341,3,8),(17516,3,9),(18283,3,10),(18277,3,11),(19133,3,12),(7205,3,43),(9749,4,4),(18079,4,5),(18074,4,6),(18407,4,7),(18237,4,8),(18774,4,9),(18619,4,10),(18583,4,11),(17913,4,12),(9777,5,5),(18901,5,6),(18257,5,7),(19345,5,8),(18381,5,9),(17893,5,10),(19119,5,11),(18328,5,12),(9840,6,6),(18348,6,7),(19287,6,8),(19142,6,9),(18264,6,10),(19346,6,11),(17770,6,12),(0xa8db3,6,29),(0x31d295,6,44),(9308,7,7),(18508,7,8),(18427,7,9),(19359,7,10),(18045,7,11),(19598,7,12),(9654,8,8),(19134,8,9),(17790,8,10),(19434,8,11),(17517,8,12),(10180,9,9),(18284,9,10),(18094,9,11),(18341,9,12),(0xaa520,9,25),(0x17c35f,9,46),(0x209e6f,9,50),(10044,10,10),(18828,10,11),(19309,10,12),(9799,11,11),(18445,11,12),(0xa3fa6,11,35),(0x6d630,11,54),(9748,12,12),(0x286af,13,53),(0x97940,13,54),(37833,14,25),(5792,14,43),(0x355e9,14,46),(0x71ffe,14,54),(83622,17,54),(8374,18,43),(9054,20,50),(14077,21,46),(3560,23,29),(84916,24,35),(0x1a4d7,24,47),(0xa37dd,24,50),(0x5589f,24,54),(4915,25,44),(29901,25,51),(0xb2bce,27,35),(108,29,40),(0x4be81,29,46),(0x7567d,29,50),(1488,29,52),(0x33ea0,29,53),(0xa0f9b,29,54),(0x3ab64,30,44),(88994,31,31),(0x2f741,31,35),(0x237dc,31,51),(0x2911b,32,53),(21585,33,53),(0x98a9b,35,44),(0x1ecfef,35,46),(35368,37,43),(1205,38,43),(2820,40,43),(25034,43,44),(9064,43,46),(14163,43,51),(49703,43,53),(41615,43,54),(0x122490,44,45),(0xf5492,45,46),(0x41409,45,49),(0xd3b7f,45,53),(0x6a503,46,47),(0x2a685,46,50),(0x10f5ec,46,52),(0x108c6a,47,48),(0x11d3da,47,53),(0x51b8b,47,54),(65268,48,50),(0x1bfd2,50,53),(0xb0a57,50,54),(0xdf2ef,52,53),(0xf628a,52,54),(0x9bbe0,53,54),(32827,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(148,![40,11,22,-3,-38,20,14,-28,31,4,-39,-25,3]),(2250,![1,17,13,40,-8,-6,-10,5,-4,-21,8,-8,5]),(20956,![1,2,1,-2,-1,1,1,-4,4,0,-2,-3,2]),(271,![10,23,9,-15,-13,13,10,-40,38,-5,-21,-33,21]),(1114,![13,10,-14,-5,-20,15,14,-5,2,-40,5,35,-5]),(7778,![4,-4,-2,1,3,-4,-1,-1,3,-4,1,-2,0]),(144,![9,-10,-1,-40,2,-15,31,-5,9,24,1,10,-30]),(983,![40,27,6,-40,-27,-28,-13,22,-37,-2,28,-21,31])]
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
theorem conclusion : AffineWireTree.Solves t2203 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2203

namespace W113Vega13.C08.N2209
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2209
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2209.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,19055,0x1101001210011,[.raw 2 0x177ddf5 10 0x1350206020106013102]⟩,⟨2,0x1ce7d,0x1001010110002,[.raw 2 0x1f775ff 12 0x13b01350131060133020304]⟩,⟨2,57054,0x1001010111002,[.raw 2 0x1f7757f 12 0x13b01350131020308013302]⟩,⟨2,0x337b9,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,10928,0x10110200100,[.raw 2 0x3dd7fdf 12 0x13602013502060203020108]⟩,⟨2,0x1d90d,0x10110201100,[.raw 2 0x3dd7f5f 10 0x1310201350206020106]⟩,⟨2,26544,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x132020130020b04]⟩,⟨2,30614,0x1001010110200,[.raw 2 0x1f775ff 8 0x13a020133020304]⟩,⟨2,77948,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩,⟨2,76353,0x1101021010011,[.raw 2 0x177ddf5 8 0x13b020b04013102]⟩,⟨2,0x19764,0x2110010001111,[.raw 2 0x35f7f55 8 0x130020b04013202]⟩,⟨2,2227,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,18906,0x1010012000111,[.raw 2 0x1df7fd5 10 0x13b0138012d06012c02]⟩,⟨2,0x1eb0c,0x121101010001,[.raw 2 0x375ddfd 27 0x323819351931192e192c012b01261e1d0a180a0d32036417012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2209.length) := [(4247,0,0),(8766,0,1),(8443,0,2),(8528,0,3),(8582,0,4),(8445,0,5),(8464,0,6),(8583,0,7),(8531,0,8),(8135,0,9),(8253,0,10),(8473,0,11),(8593,0,12),(4084,1,1),(8925,1,2),(8522,1,3),(8702,1,4),(7629,1,5),(8448,1,6),(7697,1,7),(8235,1,8),(8855,1,9),(8967,1,10),(8433,1,11),(8149,1,12),(0xc9ab5,1,45),(0xdefb5,1,50),(3935,2,2),(8456,2,3),(8460,2,4),(9141,2,5),(8465,2,6),(9198,2,7),(8654,2,8),(7939,2,9),(7762,2,10),(8368,2,11),(8783,2,12),(4205,3,3),(8513,3,4),(8425,3,5),(8450,3,6),(8445,3,7),(8442,3,8),(8502,3,9),(8439,3,10),(8405,3,11),(8444,3,12),(0x14cb1b,3,13),(88205,3,38),(35117,3,40),(0xaf884,3,50),(4390,4,4),(8092,4,5),(8592,4,6),(8275,4,7),(8600,4,8),(8219,4,9),(8457,4,10),(8611,4,11),(8453,4,12),(0x183633,4,44),(4015,5,5),(8307,5,6),(7690,5,7),(8131,5,8),(9389,5,9),(9438,5,10),(8542,5,11),(8037,5,12),(4287,6,6),(8361,6,7),(8513,6,8),(8537,6,9),(8481,6,10),(8499,6,11),(8427,6,12),(3690,7,7),(8124,7,8),(9408,7,9),(9478,7,10),(8564,7,11),(7884,7,12),(0x1ed151,7,46),(4211,8,8),(8713,8,9),(8694,8,10),(8470,8,11),(8303,8,12),(3979,9,9),(7840,9,10),(8468,9,11),(8914,9,12),(0xb7edb,9,46),(3765,10,10),(8300,10,11),(8956,10,12),(4183,11,11),(8510,11,12),(21736,11,43),(0x14489a,11,51),(0x291551,11,53),(0xcc41d,11,56),(0x7d064,11,57),(4069,12,12),(26249,13,31),(0x18a2d,13,44),(97113,13,53),(0x885be,16,35),(2505,16,43),(0x32ad8,16,48),(95437,16,57),(0x1db4e,19,44),(0x3bc57,20,55),(87211,23,44),(0xac03e,24,35),(7327,24,43),(0x6b165,24,44),(66997,24,47),(0x47bc5,24,49),(0x51c3d,24,55),(72160,24,56),(0x503c6,24,57),(0x5cedc,25,44),(0x41ef4,26,44),(3620,27,46),(6509,29,38),(0x2dd98,29,47),(0x323ab,29,56),(0x5ef3a,30,53),(0xcc203,31,45),(31778,31,55),(80952,31,59),(49224,32,53),(0x1b3f02,35,46),(0x37b63,35,53),(0x2f62a,36,47),(0x100f61,36,55),(0x8abda,36,57),(5241,38,48),(0x6101b,39,46),(16105,40,48),(37707,43,44),(61436,43,46),(95020,43,53),(0x178ef2,45,53),(0x1fd12,46,52),(0x7441e,46,57),(0x1d723b,46,58),(0x10898a,46,59),(0x70c58,48,48),(0x5e505,48,49),(76075,48,54),(0x1a11a,49,54),(0x1569ea,51,59),(0x1c243,53,55),(0x80baf,53,57),(0xad323,53,58),(0x150811,53,59),(1308,56,59),(0xa647b,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(42263,![0,1,4,0,-1,-1,4,0,-2,0,-4,3,2]),(32,![8,-22,26,0,2,-36,-1,-40,-10,27,34,4,-19]),(19559,![1,-2,1,0,1,-1,1,-2,3,-1,-2,-4,2]),(435,![34,22,-27,0,18,-29,9,-16,19,-40,7,37,-6]),(39409,![0,3,1,0,-1,1,3,2,-2,-2,-4,4,1]),(86407,![0,0,1,0,-1,-1,0,-1,-2,1,3,4,-3]),(1114,![21,16,-3,0,35,-40,9,-23,6,-13,-4,3,-7])]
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
theorem conclusion : AffineWireTree.Solves t2209 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2209

namespace W113Vega13.C08.N2211
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2211
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2211.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3a37a5028d778a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x24aecf79fc9688,0x1001010110002,[.raw 2 0x1f775ff 10 0x13c0207040133020304]⟩,⟨2,0xcf559c7111eb8,0x1001010111002,[.raw 2 0x1f7757f 10 0x13c0207020306013302]⟩,⟨2,0x6b7c8cc7179e0,0x1001000111002,[.raw 2 0x1f7f57f 21 0x13c0203041937012b012a141f0a1e0a1b0a0d4b0f]⟩,⟨2,0x167c4f6488bac8,0x1001010110200,[.raw 2 0x1f775ff 8 0x13a020133020304]⟩,⟨2,0x12074b43884e10,0x1021011010011,[.raw 2 0x1f75df5 23 0x322e192d012b01260a210a1d0a190a180a0d4b13013b02]⟩,⟨2,0x42b880c9ff7ac,0x110110201110,[.raw 2 0x35d7f57 10 0x127020b04013c020604]⟩,⟨2,0x8e7a09dc13cc8,0x110111201110,[.raw 2 0x35d5f57 22 0x12902260a210a1f421e0a1a0a160a1301a511013c02]⟩,⟨2,0x205a5e6b8b404e,0x120100111100,[.raw 2 0x37df55f 23 0x373b1939022b012602200a1e0c1d021a0c0f5513012e02]⟩,⟨2,0x2320437dcb3a4,0x1001000210001,[.raw 2 0x1f7fdfd 22 0x13c02012902260a210a1f421e0a1a0a160a1301a511]⟩,⟨2,0xadf063286b2d4,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13c0206040127020b04]⟩,⟨2,0x98dd08846ef68,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x13c0206020106013b020704]⟩,⟨2,0x8cc91b1bc615c,0x2110010001111,[.raw 2 0x35f7f55 8 0x130020b04013202]⟩,⟨2,0x17736a0fd9440,0x1010010020111,[.raw 2 0x1df7fd5 29 0x53a0f3919370f361930052d012b05270221061f021b120d3219012c02]⟩,⟨2,0x4585d40042f28,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12e02373b1939022b012602200a1e0c1d021a0c0f5513]⟩,⟨2,0x8ea5a490c6bf4,0x110111000201,[.raw 2 0x35d5ffd 8 0x138020704013902]⟩,⟨2,0x15ebf8932ab1c0,0x121101010001,[.raw 2 0x375ddfd 25 0x193b1938192e192c022b012801261e1d0a180a0e6415012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2211.length) := [(0xbe914c4b9fd26,3,38),(0x1349924a6e9718,3,43),(0xc9b9cf5fd0ea00,7,59),(0x3324f6d17e804,12,31),(0x42390220705820,13,29),(0x465a7b477ba4b8,13,44),(0x95c1b50dcc93f8,13,48),(0x41c8264eb97570,13,53),(0xabd8a0efeb4e6,13,60),(0x19a6d922f15ef8,14,14),(0x162435a04ae488,14,31),(0x12c4d209d7a1ce,14,46),(0x5bbbc68f7a8ce,14,48),(0x21cb91d65bb936,14,53),(0x1069192fe02cf0,16,16),(0x5d1063ed07e1c,16,43),(0xa31bdeaf6cd7dc,16,45),(0x23798e009120b4,16,53),(0x6f2771aff05b88,16,58),(0xc595cc59dae0,17,31),(0x75140eeccc7ac,17,53),(0x365d0dc8b24f58,18,48),(0x1583af782cd204,18,55),(0x1da07d7d50fad8,18,57),(0x2c666ea3ca5090,19,47),(0x14490bb0175fc0,19,57),(0x12ebaeec696a0,20,25),(0x1ae3d7058e1fa4,21,46),(0x144c1df8692810,24,24),(0x131d6309a29170,24,25),(0x6d67d71f40e38,24,31),(0x254703b01ce5a,24,42),(0x1cf84013067512,24,47),(0x7f4df4e9ecb8e,24,49),(0x3ab32a3ba5afb6,24,57),(0x3a2f65d859edc0,24,59),(0x3ea35971902d22,24,60),(0x3f948e600237a4,25,46),(0x6eca267990fe6a,25,60),(0x7c7672d0940cb0,26,44),(0x258a15820999e8,26,46),(0x2af76c78393cc4,27,46),(0x239c47ae06f788,28,44),(0x2b875fef39ec00,29,36),(0x4e3e2bfcc9c228,29,47),(0x5659f7c1f13d30,29,55),(0x66b30556f8a316,30,60),(0x195d660b902ee,31,50),(0x4ce91311638328,31,55),(0x342a6c3dfb91f6,32,44),(0x9a97f4a52ca70,32,46),(0x2c5b35f38a3170,33,36),(0x7ff326e0e9a5a,33,60),(0xa1773da53dec8,36,38),(0x7ef94582a67cc,36,43),(0x1191bee452de7cc,36,47),(0x2018cdb7c1f378,36,57),(0x111c27075781fe,38,44),(0xca532f77fb4c7,38,60),(0xcbe9fcc0005b9,40,48),(0x1844fd088ff0d8,41,44),(0x10d28fa868e44,42,48),(0xaca73c4120784,43,44),(0x7c4a21172e032,43,46),(0x379e09a445de3,43,53),(0x53385dc909d00,43,59),(0x1aa1ac67349ec6,43,60),(0x4fd8f23b1369aa,46,52),(0x21eebe064e1c02,46,57),(0x8ccf52fcb0b854,46,58),(0x192e879617d10c,53,57),(0x44b6116f3c4134,54,54),(0x2b7392b8be0ef3,55,60),(0x109a3031c3939c,57,60),(0x137ea6344804330,58,60)]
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
theorem conclusion : AffineWireTree.Solves t2211 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2211

namespace W113Vega13.C08.N2213
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2213.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3ecca5073cbfbe390b29c,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13d021937012b0129141f0a1e0a1b0a0e4b0f]⟩,⟨2,0x94de421ac9779f23979a4,0x1001100211000,[.raw 2 0x1f5fd7f 21 0x13d021935082b032a0196235a1e0a15280e01c80f]⟩,⟨2,0xfbab643fa7d3e9503ac68,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f02013c0135012e06]⟩,⟨2,0x8ff787c7f96d75548c110,0x120100111100,[.raw 2 0x37df55f 23 0x373b1939022b012602200a1e0c1d021a0c0f5513012e02]⟩,⟨2,0x675e1f50246666af1018c,0x110100201100,[.raw 2 0x35dff5f 23 0x13b0201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0xc23ab12d554e60c00618,0x10110201100,[.raw 2 0x3dd7f5f 10 0x1310201350206020106]⟩,⟨2,0x10f8e46e738db5a4b25a4,0x120111001110,[.raw 2 0x37d5f57 41 0x13c0201c83d048d3b01c83901c83604f13501e132079d2e02c52d262b0d26502001821d5a16089a1b]⟩,⟨2,0x1a20911937aa853ed6990,0x1001200110001,[.raw 2 0x1f7f5fd 11 0x193d012b012a1907013c02]⟩,⟨2,0x918f8afd6ba1fc87e866c,0x1201000110001,[.raw 2 0x1f7f5fd 6 0x13502013c02]⟩,⟨2,0x13d6d753efcd1958c6658,0x121101110000,[.raw 2 0x375d5ff 39 0x8b33b323908cc36193508813208fe2c302901842620e8231e200dcc1d0a1c1e152b951b013002]⟩,⟨2,0x64fd3e1ca15deebd44828,0x1101000110002,[.raw 2 0x177f5ff 28 0x135024b394b324b31502e032b052704215e1f02180217021501a517]⟩,⟨2,0x14720d16c9818b29f09c0,0x1101000210011,[.raw 2 0x177fdf5 10 0x1350201040131020604]⟩,⟨2,0x1020f469148cedd8e6244,0x1101001210011,[.raw 2 0x177ddf5 10 0x1350206020106013102]⟩,⟨2,0x4fcaf345871a81edf2c74,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013b02]⟩,⟨2,0x17f19a0b2f45c6ed75350,0x10110200100,[.raw 2 0x3dd7fdf 12 0x13602013502060203020108]⟩,⟨2,0x10ab5183d8bbbf42cce30,0x1001010110200,[.raw 2 0x1f775ff 8 0x13a020133020304]⟩,⟨2,0x25174e065dbb6a0ef86d4,0x120100101100,[.raw 2 0x37df75f 35 0x13b0201fa3c7d397d3205bc2e7d2d212b12265021321d01821901821401b40d08fe19]⟩,⟨2,0x3ff7a14cf2f67b450ab84,0x1021011010011,[.raw 2 0x1f75df5 35 0x1fa3c7d397d3205bc2e7d2d212b12265021321d01821901821401b40d08fe19013b02]⟩,⟨2,0x2b1b236d218815df51b4c,0x1001010110210,[.raw 2 0x1f775f7 10 0x13a0201040138020304]⟩,⟨2,0x33bd01f5146a1dd82d314,0x1010010001211,[.raw 2 0x1df7f75 10 0x13002013a0133012c06]⟩,⟨2,0x1c18ff4d77685b0cc66b0,0x121101010001,[.raw 2 0x375ddfd 27 0x193d193b1938192e192c032b012802261e1d0a1b0a0e7d17012d02]⟩,⟨2,0x567baf951a4112cb145dc,0x110011020111,[.raw 2 0x35f5fd5 28 0x503c2d3a193914370a2b1e230a203a1e081d2e0e1c0d01b417013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2213.length) := [(0x467d559f57c143d8e9a78,13,13),(0x44b4823ac43c4eda50390,13,14),(0xd328df92b766ca7b8c,13,43),(0x28dfcb5ece6a70c2a9c60,13,48),(0x440a20a9f23a5a932e864,13,52),(0xee601fb769815c48fc0c0,14,14),(0x1a1111c01da07ec3c41d8,14,22),(0xac2e3f599920ef964f5c,14,43),(0xde5c4ea5706edda0db74,15,43),(0x165bb2e0225ac48cf99ac,15,48),(0xf6e98e85f5fef60b8de28,15,59),(0x56ee3282c0ad0092b5c98,16,16),(0x3d3222b38d290dfe2aa50,16,24),(0x2666154c9571d15322e10,16,31),(0xe6349b203ac23ed0d722,16,43),(0x9795027e124991fc707f0,17,25),(0xc111a81abd8925497576,17,43),(0x14c9165f50553f131ab1ac,17,61),(0x18206734badf463526db0,18,43),(0x5678825fe3f9c6e077e44,18,55),(0x18e15e831b7e0c2da32150,18,57),(0x428ea5391d52f744f1710,19,56),(0x69e5645366500562ca7cc,19,57),(0xa7b8a1939eca5b0423ec,20,43),(0x185a311df80b22898cf1c,20,58),(0x139c8cd4988c335ad6308,21,25),(0xea3046a9592f1eff39aec,21,46),(0x570195b3d5a80e674b1b4,21,57),(0xf22c2f5b708c3e5c612c4,21,61),(0x235852a3995bc11bf8d70,22,25),(0xa2c36020ef696fc140350,22,57),(0x1434b687dd244f3a47c11c,22,58),(0x6c3ac4550ab944cf3e5d8,23,25),(0x4a43c5c3b6256e5f035c8,23,55),(0x341f774024264742dcbe8,23,57),(0x9b7a3b165c19e251f1f84,23,61),(0x34b7be11568af062ac4f0,24,25),(0xb23d937ccb1372dc3dda,24,43),(0x6534adc68c2f56a881448,25,27),(0x3b4d841e921ae7abb2a00,25,29),(0x66aa9be2b2a78b5b65d8,25,42),(0x832e923dbd1f24d9f79c,27,46),(0x144d547b171f247215badc,27,54),(0x569c050baf3c28f617e90,29,32),(0xe47224c682b6bcf2223a,29,43),(0xeef49523a166834c54a0,30,33),(0xb0da9e4636fedc2864e4c,30,55),(0xd9487a23af4de41d6f1a8,31,31),(0x9824ab291a8b41f84ca10,31,33),(0xa438a335775585aaaeddc,32,44),(0x2e34143ffa02593488960,32,59),(0xdf7a490d62642f6401e4,35,42),(0x3a16e84f8f03768d09ec4,38,44),(0x51c0ecf88c2bbadea2744,38,59),(0x1f0c2ddb9fd7d2044c36a,38,61),(0x15a21e85d2749a057fab2e,39,55),(0x1560570ef49e759d4f8a,40,43),(0x12ea28640fc597c1dcf2a,40,46),(0x3946e52ee84d223e3be3c,40,48),(0x2bd6e5e3045ddd1aa043,41,43),(0x471d5a8274472d8348dac,41,44),(0xc0d76c00ce5937ab7084,41,52),(0x11ae36fada30e5c84213a,41,57),(0x40bade5df5e6a18dfa80,42,56),(0x19107affc4daf01fe0c60,42,57),(0x236a69a35938ed69ef8f2,42,59),(0x290c4834dbc48d0c8d022,42,61),(0x4cf99b503dc81090c57f,43,53),(0x23e2d4041ee2659818c58,43,61),(0x142bec20e324c8d53aa078,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2213 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2213

namespace W113Vega13.C08.N2214
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2214
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2214.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x400bc,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f02013d020904]⟩,⟨2,23181,0x1001100111200,[.raw 2 0x1f5f57f 21 0x53b0a390538052f052e021d061802121411013d02]⟩,⟨2,67179,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f02013c0135012e06]⟩,⟨2,0x2749f,0x10110201100,[.raw 2 0x3dd7f5f 10 0x1310201350206020106]⟩,⟨2,5935,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135020604]⟩,⟨2,98283,0x1001102111000,[.raw 2 0x1f5f57f 8 0x132020304013d02]⟩,⟨2,14546,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩,⟨2,0x233e9,0x2110010001111,[.raw 2 0x35f7f55 10 0x13c0135013006013202]⟩,⟨2,90116,0x1101001210001,[.raw 2 0x177ddfd 8 0x135020604012702]⟩,⟨2,30288,0x110101000211,[.raw 2 0x35ddff5 6 0x13302013402]⟩,⟨2,31215,0x1021011010011,[.raw 2 0x1f75df5 35 0x1fa3c7d397d3205bc2e7d2d212b12265021321d01821901821401b40d08fe19013b02]⟩,⟨2,8755,0x110012000111,[.raw 2 0x35f7fd5 8 0x13d020132020304]⟩,⟨2,62883,0x121101010001,[.raw 2 0x375ddfd 25 0x193b1938192e192c022b012801261e1d0a180a0e6415012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2214.length) := [(8810,0,0),(18142,0,1),(17908,0,2),(18319,0,3),(18293,0,4),(18068,0,5),(17819,0,6),(18495,0,7),(18246,0,8),(17830,0,9),(18667,0,10),(18395,0,11),(18452,0,12),(9269,1,1),(17700,1,2),(18069,1,3),(18395,1,4),(18248,1,5),(18523,1,6),(18161,1,7),(18088,1,8),(17440,1,9),(17845,1,10),(0xe24ff,1,11),(18670,1,12),(0x1b7ba1,1,50),(0x1dff08,1,53),(35017,1,55),(0x88ccc,1,56),(0x4bfa3,1,57),(0x173801,1,61),(8970,2,2),(18147,2,3),(18753,2,4),(17780,2,5),(17631,2,6),(18235,2,7),(18197,2,8),(18549,2,9),(18693,2,10),(17787,2,11),(18070,2,12),(9021,3,3),(18316,3,4),(18053,3,5),(18116,3,6),(18054,3,7),(18080,3,8),(18256,3,9),(18066,3,10),(17952,3,11),(18073,3,12),(0x3eaf2,3,43),(0x360e08,3,45),(0x1fb499,3,50),(0x11573c,3,57),(8893,4,4),(18471,4,5),(18424,4,6),(18096,4,7),(18175,4,8),(18103,4,9),(17116,4,10),(17594,4,11),(18461,4,12),(0x165e4c,4,44),(9011,5,5),(18203,5,6),(18195,5,7),(18135,5,8),(17711,5,9),(18235,5,10),(18385,5,11),(18374,5,12),(9224,6,6),(18242,6,7),(18199,6,8),(17475,6,9),(18066,6,10),(18556,6,11),(18793,6,12),(8999,7,7),(17989,7,8),(18197,7,9),(17898,7,10),(18046,7,11),(18001,7,12),(0x11f188,7,59),(9054,8,8),(18271,8,9),(18027,8,10),(18035,8,11),(18084,8,12),(9694,9,9),(18891,9,10),(17457,9,11),(17494,9,12),(0x20400f,9,44),(0x5c34e,9,46),(9273,10,10),(18386,10,11),(16887,10,12),(9682,11,11),(17833,11,12),(9473,12,12),(0x1b822d,12,44),(0x24f1b,13,36),(10827,13,43),(0x1bce92,13,48),(1980,13,53),(0x1ff02,13,59),(0xbb874,15,44),(13190,16,43),(0x4a88a,16,57),(15919,16,59),(0x1c3ba,18,44),(0x1bd9c,19,44),(0x3bf7c,23,44),(44524,24,43),(80606,24,44),(0x111d15,24,45),(0x2c068,24,54),(0x1f61a,24,55),(0x3979d,24,57),(4057,24,59),(0x447ef,25,46),(0x58871,25,60),(0x55357,26,46),(17086,29,43),(0x40c88,29,44),(30019,29,45),(0x1fa7a,29,49),(0x455c6,29,54),(0x1ae87,29,59),(19201,31,31),(0x3f1d1,31,60),(66354,32,48),(0xf86ae,35,36),(0xaadce,35,48),(0x229d4d,35,53),(0x3aa43,36,43),(0x3383be,36,45),(0xc72e5,36,57),(2393,38,44),(281,40,44),(12913,43,44),(16760,43,46),(37785,43,50),(41815,43,53),(18972,45,48),(0x290e3,46,46),(0xebd23,46,49),(0xdc4e9,46,52),(0x2d3dd,46,57),(0x5aac8,46,61),(0x69313,48,54),(0x324b68,48,59),(0x104cc6,49,59),(0x23cf6,53,53),(0x3ee7d,53,55),(0x46f7e,53,57),(0xbbef3,53,61),(0x4d54d,54,54),(0x154765,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(350,![33,9,32,-2,-40,19,22,-16,-7,12,-40,-7,-21]),(79,![2,24,-16,-2,10,10,23,0,-1,-40,-28,14,32]),(0x2619e,![2,-4,0,0,0,-1,0,0,-2,1,-1,2,2]),(1511,![7,4,-9,-5,-20,3,3,-1,-3,-14,23,40,-21])]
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
theorem conclusion : AffineWireTree.Solves t2214 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2214

namespace W113Vega13.C08.N2215
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2215
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2215.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x12465f52489ec91e09744c92,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x1fb78b7b51de4b4c77e5e80,0x1000200110100,[.raw 2 0x1fff5df 10 0x13702013a0209020706]⟩,⟨2,0x5429ef021b70a034c07b05a,0x120100111100,[.raw 2 0x37df55f 17 0x193a19391936012b0126320b190d012e02]⟩,⟨2,0x10c7672b590f88f123cf532,0x20110101100,[.raw 2 0x3fd775f 23 0x13102053a05390535052f052e0220021d020e040d0f13]⟩,⟨2,0x33e2a846e9a6f3ca2b2e2fe,0x111211001011,[.raw 2 0x3575f75 10 0x13a0209020706013702]⟩,⟨2,0x609bc650d17b81af9b2f27c,0x1121001010011,[.raw 2 0x177ddf5 23 0x53a05390535052f052e0220021d020e040d0f13013102]⟩,⟨2,0x3131ade47a8f321dcaa9f10,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩,⟨2,0x833970f603fcea24451dc2,0x1001010110102,[.raw 2 0x1f775df 11 0x1934012b012a1907013a02]⟩,⟨2,0x1eb3aa9d73b8295b702af7c,0x1001001210011,[.raw 2 0x1f7ddf5 34 0x553a5a3919380a3728352d32052e012b0820041d38190e15060e01b91b0131020b04]⟩,⟨2,0x1e6653200d9816e185264ce,0x1101001210011,[.raw 2 0x177ddf5 21 0x53a05390535022004190213020e0a0b0f11013102]⟩,⟨2,0x16b785052b26cae24aa0f2c,0x1101010210001,[.raw 2 0x1777dfd 14 0x135020704013a01390136020608]⟩,⟨2,0x31b8f7046e6ba5ee0b1ab1a,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,0xb7343d3243a3495f868e64,0x2010010001111,[.raw 2 0x3df7f55 8 0x130020132020b04]⟩,⟨2,0x1941a80a70e31d753f96298,0x2110010001111,[.raw 2 0x35f7f55 8 0x130020b04013202]⟩,⟨2,0x67b8a0e8507aa523129cd44,0x110101020011,[.raw 2 0x35ddff5 24 0x1963a019637062b01290a213c1e3c1d3c0d02c511013402]⟩,⟨2,0x40aded1af7fe8f7cbfdf30,0x100100111102,[.raw 2 0x37df55f 27 0x143905380f362d35142f142c012b0527181f021e02182d17012e02]⟩,⟨2,0x22cdd3d696fcd88e10d655e,0x1121011010001,[.raw 2 0x1775dfd 17 0x192e012b0126320b1909013a0139013606]⟩,⟨2,0x7074a33d2e30d24b4e5e9c6,0x1101000110002,[.raw 2 0x177f5ff 28 0x135024b394b324b31502e032b052704215e1f02180217021501a517]⟩,⟨2,0x4066a6bd945c8c9005d132e,0x1010010020111,[.raw 2 0x1df7fd5 27 0x23392d37233628300f2d022b02210e1f041b0218220d5a17012c02]⟩,⟨2,0x27cce8b509611daa66e794,0x110101001012,[.raw 2 0x35ddf77 11 0x13a021934012b012a1907]⟩,⟨2,0x257d191211e67d6b34a8ca8,0x110101000201,[.raw 2 0x35ddffd 8 0x138020134020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2215.length) := [(0x5ffcf20be50a0126fbee140,13,13),(0x1dcf33f0347361e613fc2ac,13,43),(0x7606ecc13655625a43f86b8,13,45),(0x27397ec1eb8045bf379d488,13,52),(0x44f8ef849efd828b84236d2,13,53),(0x96659d0d0444e4858df4584,14,14),(0x6451b1ad892a0a470053818,14,25),(0x2b98722f447a017b022822e,14,48),(0x3a7071f96d04c9e8c9f13c0,15,53),(0xfe643c4d3e12c583e0c3c0,16,16),(0x193356196629863266772b4,16,43),(0x1d2b2b39603103a368e9deb2,16,45),(0x45dc140a9a90d32a07fc2e,16,53),(0x4d79ac7265d31ced3636f1a,18,55),(0x111019afc7dbf675795dd180,18,57),(0x6657c4a9f1a8e1484d72a4,19,57),(0x69fa016a6f41f59a99006f4,20,46),(0x19ccb70c8d41bc352abe71e,20,48),(0xffa5abfa3f3aed48ff7f34,20,55),(0x27ccc502570037eaaf840fa,21,46),(0x15f62082850bc0d6d75a3c8,22,25),(0xe6c3cb8bb67f763bc4bf2bc,22,46),(0x32cf2c8a4fb0f352bc39a56,23,54),(0x61445a482071e0ddc9e0730,24,24),(0x4dace98a1def3e2df118d8,24,38),(0xd9a6ba90465a0e51ed4afe,24,43),(0xb6bc5772899a0aa6d6f3d34,24,47),(0x8c34fbb103e79454d19fe98,24,50),(0x69503f13b88f9fd1016bff8,25,28),(0xf711c12d8d13cdc9262c44,25,29),(0x6d01ddc42bd61eda7b1370e,25,46),(0x8c0ea118029d865233fc80,25,56),(0x998cb1df8f466a004b9d66e,25,57),(0x823b9010f17084f7756e8fe,26,46),(0xbb77ed94b0b3bc951dc1f3c,27,46),(0xb86e480ccf3bd13e2f1eed6,27,49),(0xa75f968e8c7f4beacb6b078,27,58),(0xf26d6d92220fb2e4015e0ea,29,45),(0x7928a0258a0445df2e12df6,29,50),(0xf2554052c65a38d2f74bd8,30,30),(0x1ac43735a65796f1eab1489e,30,53),(0x5f084a90bb83f6325e08c6,30,54),(0x4e317a15632bfcd980b975e,30,58),(0xd89dfab7c9152a2ae4fbf4,31,31),(0xa95f5f9fdd702ac6774e07a,31,49),(0x7579979f63d0c14bf547510,32,53),(0xec20d8948b3bb73f881db80,32,54),(0x5a3e8f9e314cccdd2e25a0e,32,58),(0x1efd60128fb97babecafe164,33,58),(0xe809dc04064492090d558a,35,42),(0x29c88b4b11c534444312813,38,44),(0x470e9f51cf0b3f524d1ca96,38,58),(0x1abefd5196c3a5918e90eb,40,43),(0x2b9050695aa92c4846d93e4,40,52),(0x61a4e481b69eee17885144,40,57),(0x1c829c27113a9891f27c648,41,44),(0x2a9bb434dadc83b54daf9c1,41,58),(0x8030abd8d8b5a261d46db4,42,55),(0x17b1ffb66c611bb6b553dd5,42,57),(0x2291347024b87d92678d78c,43,44),(0x650478467c38bcf471a000,43,45),(0x1fc3e34baa9e20dc2d63981,43,46),(0xe45d2931ad81a836f3be20,43,50),(0x4fdcb9ef6673e567572d240,43,53),(0x5972a6611d252935212fc2,43,54),(0x4142a7b9ba5be9a816d5b9a,43,58),(0x1c5bbeca260329a170dfcf7c,49,54),(0x16309496398f015644168449,50,50),(0x633b5fc9aaf33606cdf445,53,55),(0x9882deb34f736a6bf50e966,54,54),(0x180fb30640940ed25118f0c3,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2215 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2215

namespace W113Vega13.C08.N2218
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2218.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x3d46ce942fbac94,0x1000200110100,[.raw 2 0x1fff5df 12 0x13702013902090203020108]⟩,⟨2,0x19b14281065a0886,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0xe7dfc997e67324,0x2100100111100,[.raw 2 0x37df55f 8 0x12f020b04012e02]⟩,⟨2,0x2357a655e9705cc,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x132020130020b04]⟩,⟨2,0x8c8141a3e61b2c8,0x1001010110200,[.raw 2 0x1f775ff 8 0x13a020133020304]⟩,⟨2,0x128074a11681b30,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩,⟨2,0xab804a532c0cee,0x1001010210011,[.raw 2 0x1f77df5 14 0x13b02070201060138012d012c06]⟩,⟨2,0x5f5157ae458c32a,0x1001010110002,[.raw 2 0x1f775ff 10 0x13b0207040133020304]⟩,⟨2,0xc660dabe71ca7c,0x1001010111002,[.raw 2 0x1f7757f 10 0x13b0207020306013302]⟩,⟨2,0x591a14f9447b52a,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13b0207040133012d012c06]⟩,⟨2,0x29a3bd2f2d9fbc6,0x1010010020111,[.raw 2 0x1df7fd5 25 0x143a19372830012b0a270221061e061d020e0c0d3215012c02]⟩,⟨2,0x3c855db493559c8,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12e02012f020b04]⟩,⟨2,0x11889db2d1e47ac,0x1000200110110,[.raw 2 0x1fff5d7 12 0x13702010401390209020306]⟩,⟨2,0x2a1651cd38e230b,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x13b02060201060131020b04]⟩,⟨2,0x1fa7a8a8023c1b6,0x110121000011,[.raw 2 0x35ddff5 8 0x139020104013402]⟩,⟨2,0x535b5a8756ebcf8,0x110211000011,[.raw 2 0x35f5ff5 10 0x139020104012f020904]⟩,⟨2,0x14af4abbacce498,0x110211001011,[.raw 2 0x35f5f75 12 0x13902030201060137020904]⟩,⟨2,0x5396d700bc5ab74,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x1824e55951a86f0,0x101101112000,[.raw 2 0x375d5ff 6 0x12c02013002]⟩,⟨2,0x60237edd4a044c,0x2101101110000,[.raw 2 0x375d5ff 8 0x132020b04013002]⟩,⟨2,0x7712c5da6873b73,0x1001001210001,[.raw 2 0x1f7ddfd 10 0x13b0206040127020b04]⟩,⟨2,0xaf5d0120c194c2,0x110111201110,[.raw 2 0x35d5f57 27 0x22a0129022801261e21018e1e1e1a0a140a110a0d02ca15013b02]⟩,⟨2,0x2d5e50a08a3580f,0x1001000210001,[.raw 2 0x1f7fdfd 27 0x13b02022a0129022801261e21018e1e1e1a0a140a110a0d02ca15]⟩,⟨2,0x1cacd583f6bbc7,0x1001000210011,[.raw 2 0x1f7fdf5 28 0x13b02010419396438643419310428012632230a1f5a1e0a11029315]⟩,⟨2,0x3f8541f6d043f52,0x121101010001,[.raw 2 0x375ddfd 25 0x193b19397d38052b042806266e1d01fa093203039013012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2218.length) := [(0x1466c82fe2b48278,1,25),(0xa1b238de9bf8f0a,1,43),(0x18e1c0989901fb4,3,38),(0xabb22960fd2278c,11,16),(0x787304d1ce6b4,13,16),(0xd20fc5a7e6aee00,13,29),(0x70b8fafc69b2bd0,13,44),(0x1ef51e7a3b609946,13,45),(0x8d015f065c2ae9a,13,48),(0x135e2498191a8a00,13,53),(0x7fbdd2df7ec5ddc,14,14),(0x21b4a9cd3ce0144,14,25),(0x109d0fab8d1c5de,14,46),(0x1ce7922a551629be,14,48),(0xbb79000e63c9b4c,16,16),(0x3c6b95b4cc9a66c,16,43),(0x3a22bb62d1230ae0,16,45),(0x18dfd8417f56f23e,16,58),(0xc4fc98f05c389bc,17,44),(0x39a524ac55af49c,17,59),(0x118598395a763762,18,55),(0x1316a31f0cabc92e,20,45),(0x190cbca472d35826,21,46),(0x77dcd5e5c51df4,24,30),(0x18f7808f9fe2f90e,24,39),(0x8f27cbdec7a9d3e,24,45),(0xbf72b827508390c,24,54),(0x1758ebd7995d73a8,25,46),(0x150b1783903d28ae,25,48),(0x17163a6ce0706cb4,25,59),(0x1942d03d3fa40b52,26,44),(0x123163b57b2e35d8,26,46),(0x248614c72c0cf302,26,59),(0x24f466655099ff6,29,43),(0x34ac78665ab3460,29,44),(0x3ff8b8aee7f92b8a,29,45),(0x243f5eb463f28d28,29,50),(0x17fffaed0773c9a2,29,55),(0x13f516f7eca48f22,29,57),(0x137feed04601483c,30,46),(0x1b3afbebdd05dfc8,31,55),(0x2c596dcd30634d36,32,46),(0x4c5a0b16224e72,32,59),(0x16a380c3d0b52420,33,44),(0xfa08447311f511a,33,59),(0x674d95355fd2aa4,38,44),(0x42302a4045a59,38,57),(0x58d026541c2d1f6,38,59),(0x49ce7a5f3d4ba2b,40,48),(0x85d06b3aa5af374,41,44),(0x326f707ad81f27,42,44),(0xa542e33a6b5c94a,43,44),(0x518e7f542b85b5e,43,46),(0x94a78a80b41f667,43,48),(0x616e363693f62bc,43,57),(0x794862136045422,43,59),(0xeec2179fd3cc4ac,45,53),(0xee8be5ad9527436,45,57),(0x4143729cd79d133e,46,58),(0x214d3c11acd69ab2,47,47),(0x59e274f595807cda,47,55),(0x47bde83c10aed96,53,53),(0x1e7279ac29cf8cff,54,54),(0xa99e4fb1220ebdf,55,56),(0x251b834076c1d8ae,57,58),(0x8d921d889657dd1e,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t2218 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2218

namespace W113Vega13.C08.N2220
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2220
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2220.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x52b4b,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f02013b0135012e06]⟩,⟨2,84775,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩,⟨2,12417,0x1001010110200,[.raw 2 0x1f775ff 8 0x13a020133020304]⟩,⟨2,0x286c1,0x1000210101100,[.raw 2 0x1ff775f 26 0x13c02012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,31149,0x2010010001111,[.raw 2 0x3df7f55 10 0x13002013b0135013206]⟩,⟨2,76247,0x1010010020111,[.raw 2 0x1df7fd5 27 0x193b0a3a23371430232d032b041d041b0614060e0e0d4617012c02]⟩,⟨2,47786,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,18209,0x1010010001112,[.raw 2 0x1df7f57 11 0x13002192c012b012a1907]⟩,⟨2,11714,0x1001010110210,[.raw 2 0x1f775f7 10 0x13a0201040138020304]⟩,⟨2,46029,0x1001010111210,[.raw 2 0x1f77577 8 0x134020104013802]⟩,⟨2,42092,0x1001200110001,[.raw 2 0x1f7f5fd 28 0x3a93c01e13501e1320b2b012a01aa1d501614140a1203db13013b02]⟩,⟨2,13176,0x1101001210011,[.raw 2 0x177ddf5 10 0x1350206020106013102]⟩,⟨2,8931,0x1101001210001,[.raw 2 0x177ddfd 8 0x135020604012702]⟩,⟨2,0x192e6,0x121101010001,[.raw 2 0x375ddfd 35 0x193901af3832351931322e192c072b0428082601961d0a1801fa096403048d1b012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2220.length) := [(9561,0,0),(18504,0,1),(18623,0,2),(18481,0,3),(17857,0,4),(18711,0,5),(19374,0,6),(17887,0,7),(18733,0,8),(18463,0,9),(18409,0,10),(18342,0,11),(18718,0,12),(9257,1,1),(18541,1,2),(18557,1,3),(18521,1,4),(18569,1,5),(18516,1,6),(18535,1,7),(18571,1,8),(18553,1,9),(18507,1,10),(18529,1,11),(18549,1,12),(0x3b265,1,16),(0x3f338,1,17),(0x4c99b,1,19),(27653,1,38),(0x18fdf0,1,50),(96269,1,53),(9562,2,2),(18604,2,3),(18168,2,4),(18624,2,5),(18223,2,6),(17746,2,7),(18602,2,8),(18430,2,9),(18458,2,10),(19307,2,11),(18861,2,12),(9293,3,3),(18448,3,4),(18557,3,5),(18533,3,6),(18556,3,7),(18549,3,8),(18542,3,9),(18576,3,10),(18539,3,11),(18569,3,12),(9601,4,4),(18027,4,5),(18147,4,6),(19600,4,7),(18049,4,8),(19244,4,9),(18450,4,10),(18823,4,11),(18763,4,12),(9313,5,5),(18977,5,6),(18300,5,7),(18622,5,8),(18594,5,9),(18496,5,10),(18460,5,11),(18749,5,12),(9742,6,6),(18253,6,7),(18979,6,8),(18119,6,9),(18691,6,10),(17140,6,11),(17964,6,12),(0x1b99b6,6,48),(10008,7,7),(18320,7,8),(18656,7,9),(18700,7,10),(17899,7,11),(17973,7,12),(9301,8,8),(18608,8,9),(18484,8,10),(18452,8,11),(18795,8,12),(8774,9,9),(18720,9,10),(18633,9,11),(18005,9,12),(0x48f951,9,45),(9217,10,10),(18591,10,11),(18761,10,12),(9834,11,11),(18624,11,12),(8999,12,12),(0x6fafc1,12,35),(5256,12,43),(5237,13,43),(0x78c7c,13,48),(0x99fdb,14,35),(0x5ecbc,15,44),(0x4c773,15,60),(0xda575,16,35),(43250,16,60),(38501,17,53),(0x78e51,17,60),(40356,18,35),(97209,19,35),(24256,20,43),(0x29d68,23,44),(599,24,43),(0x248c6,24,44),(0x208bf,24,60),(0x5862d,25,44),(0x2f510,25,53),(0x45132,26,46),(41394,26,60),(0x2ae8f,28,44),(0x497e9,29,44),(49227,29,51),(0x11cecf,29,55),(89142,29,56),(0x9e3c9,29,59),(0x635ea,30,60),(0x385c0,31,60),(0x1b69a,33,60),(82985,35,37),(0xb81c0,35,45),(0xf731b,35,46),(0x1ed8db,35,51),(0x18fbd3,35,57),(0x1829d3,35,59),(0x600af6,36,48),(35205,38,44),(0x35181,39,45),(0x1e14a,43,44),(24979,43,45),(70249,43,46),(8391,43,50),(32214,43,52),(97701,43,53),(0xe9c16,44,50),(0x127dd4,45,52),(0x9e4fa,46,49),(0x4d1db,46,52),(0x28dd6,46,55),(0x2e8dc,46,56),(0x12901e,46,58),(0x38917,47,53),(42232,47,57),(0x7398f,48,48),(0x2f98b,48,57),(0x1082b0,52,53),(51371,53,55),(0x3e922,53,59),(0x20721,55,57),(0x2926ff,55,60),(0xb6b91,58,60),(0xf28c5,59,60),(0x39adc,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1192,![5,0,11,0,-5,6,-24,-8,6,40,8,-25,-17]),(192,![30,0,11,0,-35,14,30,-40,14,-10,-2,-11,4]),(273,![3,0,-25,0,2,2,30,27,2,-1,2,-40,-11]),(2740,![10,0,1,0,24,11,-20,-12,11,-40,12,-10,-35])]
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
theorem conclusion : AffineWireTree.Solves t2220 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2220

namespace W113Vega13.C08.N2221
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2221.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1f2cf,0x1000100121100,[.raw 2 0x1fdf75f 8 0x12f02013c020704]⟩,⟨2,0x18bd5,0x1000200111100,[.raw 2 0x1fff55f 10 0x12f0201390209020106]⟩,⟨2,36007,0x2000100111100,[.raw 2 0x3fdf55f 10 0x12f02013b0135012e06]⟩,⟨2,75321,0x2001101110000,[.raw 2 0x3f5d5ff 10 0x13202013b0135013006]⟩,⟨2,15358,0x1101001210001,[.raw 2 0x177ddfd 8 0x135020604012702]⟩,⟨2,40109,0x1101001210011,[.raw 2 0x177ddf5 10 0x1350206020106013102]⟩,⟨2,0x18ffb,0x110101020001,[.raw 2 0x35ddffd 12 0x13c0139012f060134020104]⟩,⟨2,26412,0x1001010120100,[.raw 2 0x1f777df 10 0x13a02013c0224020306]⟩,⟨2,13876,0x1001010121100,[.raw 2 0x1f7775f 8 0x13402013c022404]⟩,⟨2,0x27a0b,0x20110101100,[.raw 2 0x3fd775f 8 0x13102013c020c04]⟩,⟨2,20411,0x120101010001,[.raw 2 0x37dddfd 12 0x13c0139012f06012d020904]⟩,⟨2,77275,0x2110010001111,[.raw 2 0x35f7f55 10 0x13b0135013006013202]⟩,⟨2,53335,0x1010010020111,[.raw 2 0x1df7fd5 27 0x193b0a3a23371430232d032b041d041b0614060e0e0d4617012c02]⟩,⟨2,16688,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,75860,0x1201000110001,[.raw 2 0x1f7f5fd 6 0x13502013b02]⟩,⟨2,33911,0x110101000211,[.raw 2 0x35ddff5 6 0x13302013402]⟩,⟨2,15774,0x110101020011,[.raw 2 0x35ddff5 8 0x13c022404013402]⟩,⟨2,5925,0x1121001010011,[.raw 2 0x177ddf5 8 0x13c020c04013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2221.length) := [(8469,0,0),(16937,0,1),(16847,0,2),(16993,0,3),(16909,0,4),(17074,0,5),(16803,0,6),(16991,0,7),(17114,0,8),(16904,0,9),(17068,0,10),(16819,0,11),(16953,0,12),(8479,1,1),(16941,1,2),(16971,1,3),(17014,1,4),(16959,1,5),(17012,1,6),(16954,1,7),(16954,1,8),(17029,1,9),(16932,1,10),(16933,1,11),(16982,1,12),(94909,1,25),(0x3bd713,1,35),(4686,1,43),(57057,1,52),(0xe6cd1,1,55),(0x67f8d,1,58),(0x2c7a0,1,59),(0x2b4dba,1,60),(8270,2,2),(16930,2,3),(17798,2,4),(16645,2,5),(16780,2,6),(17734,2,7),(16817,2,8),(16597,2,9),(16759,2,10),(17010,2,11),(16796,2,12),(8494,3,3),(17008,3,4),(16923,3,5),(16978,3,6),(16960,3,7),(16911,3,8),(16977,3,9),(16977,3,10),(16968,3,11),(16928,3,12),(11158,3,43),(8185,4,4),(17010,4,5),(17496,4,6),(16638,4,7),(16676,4,8),(17119,4,9),(16719,4,10),(17532,4,11),(17414,4,12),(0x1cdb95,4,44),(8524,5,5),(16745,5,6),(16913,5,7),(17198,5,8),(17011,5,9),(17203,5,10),(16454,5,11),(16785,5,12),(8331,6,6),(17608,6,7),(16745,6,8),(16513,6,9),(16793,6,10),(17856,6,11),(16780,6,12),(8290,7,7),(16611,7,8),(17207,7,9),(16563,7,10),(17328,7,11),(17356,7,12),(8602,8,8),(17087,8,9),(17269,8,10),(16784,8,11),(16833,8,12),(8386,9,9),(17206,9,10),(17155,9,11),(16707,9,12),(0x74e7e,9,46),(8639,10,10),(16425,10,11),(16837,10,12),(79029,10,44),(8065,11,11),(17288,11,12),(37744,11,35),(8422,12,12),(0x19805,13,44),(0x4392d,13,48),(94090,15,44),(0x64c70,15,48),(0x54eb1,16,35),(15159,16,43),(41929,22,48),(0xc1e47,24,35),(24455,24,55),(28363,25,25),(18986,25,26),(0x2e7d0,25,44),(820,25,53),(96534,26,48),(84147,26,50),(85623,26,55),(0x440ad,27,45),(0x3d171,28,44),(87505,29,29),(551,29,43),(33637,29,45),(6341,29,60),(0x45777,31,45),(14763,31,55),(58761,32,44),(0xc1cda,35,46),(0x9d947,35,48),(0x15bb26,35,53),(0x144ebf,35,57),(6698,42,55),(15515,43,44),(51365,43,46),(17539,43,53),(31221,43,57),(0x795c9,44,54),(80398,44,58),(0x9d9dd,45,48),(0x52f19,45,49),(0x394be,45,53),(43882,45,56),(14595,46,54),(0x6e287,46,58),(0x4f9db,47,53),(0x6e764,47,55),(0x64b44,48,53),(0x46426,48,58),(0x14d0a0,48,60),(0x6a5a3,49,54),(0xe3d9d,52,53),(23541,53,59),(0xed86e,53,60),(0x4e82a,54,54),(0x2f7e1,54,57),(0x3dbca,55,55),(0x1b2030,57,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(186,![12,-2,-26,-1,-27,28,-35,-32,32,12,40,-36,-19]),(28043,![0,0,4,0,-4,1,4,-4,0,3,-1,-1,2]),(21,![4,0,39,0,-39,7,37,-40,-4,26,-7,-8,22]),(1880,![4,1,9,0,-13,9,-17,-9,-4,-8,6,40,-5]),(78479,![2,-1,-1,0,2,-4,2,-3,0,-2,3,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t2221 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2221

namespace W113Vega13.C08.N2222
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2222
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2222.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4287da626170bb8cac0348,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x19fda41ca55a55fe579d2,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,0xfacaee6e9e558d773075c,0x111211000011,[.raw 2 0x3575ff5 10 0x1390209020106012f02]⟩,⟨2,0x272d3606f1cda4029398a,0x110211000011,[.raw 2 0x35f5ff5 10 0x139020104012f020904]⟩,⟨2,0x72aa7d754c2e489a314da,0x101201111000,[.raw 2 0x377d57f 31 0x12c02053a0f39193705351e30052e041d061b02190418021402101401231b]⟩,⟨2,0x4130564876d49d014a1a6,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x9a0db70fcce6e6755142c,0x1001010121100,[.raw 2 0x1f7775f 24 0x1340201963a019637062b01290a213c1e3c1d3c0d02c511]⟩,⟨2,0x47801301c0c6faafe1812,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩,⟨2,0x5ea1f9a8a52a7b8433122,0x1001010111210,[.raw 2 0x1f77577 8 0x134020104013802]⟩,⟨2,0x3e2a430619c3759a34640,0x2110010001111,[.raw 2 0x35f7f55 8 0x130020b04013202]⟩,⟨2,0x7c8b3248ddf0f5472f060,0x110101020011,[.raw 2 0x35ddff5 24 0x1963a019637062b01290a213c1e3c1d3c0d02c511013402]⟩,⟨2,0xc102524d5d7c3bd9fa238,0x110101001012,[.raw 2 0x35ddf77 11 0x13a021934012b012a1907]⟩,⟨2,0x3fe389514ecae77a5dc5e,0x110101000211,[.raw 2 0x35ddff5 6 0x13302013402]⟩,⟨2,0x9667de1b7ca027801dcf6,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x32930c222e98057d3fef2,0x1010210000111,[.raw 2 0x1df7fd5 31 0x53a0f39193705351e30052e041d061b02190418021402101401231b012c02]⟩,⟨2,0x5d2e10dbe47577fb61b30,0x1101001210001,[.raw 2 0x177ddfd 8 0x135020604012702]⟩,⟨2,0xf7dc8a47c1705a923ab54,0x1101001210011,[.raw 2 0x177ddf5 21 0x53a0a3505330a2304190411020d14011411013102]⟩,⟨2,0x1dc471f6f1081d3039ada,0x110101000201,[.raw 2 0x35ddffd 8 0x138020134020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2222.length) := [(0x69dfb6e6f6db2555da0fa,1,43),(0x1c7f0b481edf7821e1c7c,11,16),(0xd2c149f2fefac9c760840,13,13),(0x16ba235c3f91c8626d7e4,13,29),(0x62f6479aaad35d68f3cc0,13,43),(0x2ca04c979fed603f89c910,13,44),(0x4f2f87600ccf86d7372c10,13,45),(0x2484183a2f2f2486578dee,13,53),(0x1da781a343b28cf37521a4,13,58),(0x29f381a8920c7272e18d98,14,14),(0x2ada2a0f0cad32afb44c70,14,25),(0x88119b69fc34475f7457e0,14,35),(0xa44e0c5086244a5a52d0c,14,53),(0x488c3ca329f7d7a58bc86c,14,58),(0x1a165580072473026ca15a,15,45),(0x22cf61a49130afb28f63b4,15,58),(0x3ee4355de32a47fa55824,16,32),(0x14fe3ff7e7c98383f0f43a,16,45),(0x17233f61cf0f536c1c87c4,16,48),(0xfb133abbf4742aaed1eec,17,44),(0xdc609802760f63cba1a5e,17,53),(0x10618492541b835b671f7a,17,55),(0x395bbd358ae87f24d1c6a,17,58),(0xb0d3f2667ae184c738654,18,55),(0x2f47364285504c24c17bec,19,58),(0x4f356f55e01655c3e159c,21,46),(0xa34461818e82e1833fa5c,22,25),(0x2149c2735938c7a13b095c,22,45),(0x998e353336d97ade61770,24,32),(0x42c07594e1d46dfc7c1fa,24,43),(0x36b061e43c85c03f2bbf58,24,49),(0x16889b8c4aacb3f455acce,24,50),(0x19927b6fe3267d492e5ee8,24,54),(0xb9a3df3d63f1e425af15c,25,26),(0x2236a211e80cc3ba5b6efc,25,29),(0x12617e23a58fe12e8ce6b4,25,35),(0x9d07ffb4ab4c9a47c52,25,43),(0x25a6c41891d67ea80f2c82,25,44),(0x11cc20579669dfd6f6f912,26,58),(0x118c9f01857d69fc58dcbe,27,46),(0x1fbca642e0bb3bf359d1f8,29,44),(0x154374fd7abfcc2b1637a6,29,45),(0x256e9af71b8798f7bc2cae,29,46),(0x2e5e06329eb329a9e7227a,29,54),(0x34a68d0aaf42c52c92b5ac,30,53),(0x94b8a2358a6cc6e7bcec4,31,53),(0x60e6aea8ec368645fbf788,32,58),(0xc970b54ba2acff484394,33,50),(0x1c2db51531fdef6dbaa46e,33,53),(0x22c5942bb34bd853fb721e,33,54),(0x1bb82b882bcf5517759a2e,33,57),(0x587a6d358caae71aa38cee,33,58),(0xa02033e6bc5c4978d5e2a,35,42),(0x5b74825922d6950f77c29,38,44),(0x48b67421810ed979af1d6b,39,46),(0x33e38b80888fc1ad822b2,40,45),(0x45f3441376f48a1b1fc8d,40,52),(0x5d6c2a9235d0e4a4534f6,41,44),(0x618f5d7e61cf708689810,41,45),(0x9d5cddfef1df62bb5a02a,43,44),(0xd77f1e25cc66e25926ef3,43,45),(0x9d517e60d19ead0700cc4,43,46),(0x277cd0d54586eb2b77b0f,43,50),(0x129e9fb85d608f2cf75003,43,53),(0x2c2bea2ad35674eef76b2,43,54),(0x8688acb50aa8ddec24d49,43,57),(0xb73a2a117a738280f6441,43,58),(0x47c59cb8cff4a429b5ece5,46,49),(0x1674f8cc3832b161e10898,46,52),(0x4af76198bbe8f8da1baec7,47,55),(0x792048d4141549a385791b,49,54),(0x21f6be15b6b3c11738147f,50,50),(0x3054acde2dc6fa5a785984,55,55),(0x3142ee889e9320f6cfa222,55,56)]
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
theorem conclusion : AffineWireTree.Solves t2222 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2222

namespace W113Vega13.C08.N2223
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2223.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,24115,0x101101112000,[.raw 2 0x375d5ff 6 0x12c02013002]⟩,⟨2,0x2a6a3,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,0x256c8,0x2101101110000,[.raw 2 0x375d5ff 8 0x132020b04013002]⟩,⟨2,79422,0x2110010001111,[.raw 2 0x35f7f55 8 0x130020b04013202]⟩,⟨2,0x2e09a,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩,⟨2,0x2e687,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,46900,0x1101001210001,[.raw 2 0x177ddfd 8 0x135020604012702]⟩,⟨2,10112,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13102013801350133020608]⟩,⟨2,9014,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,0x1e759,0x1101001210011,[.raw 2 0x177ddf5 12 0x13801350133020608013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2223.length) := [(15017,0,0),(31818,0,1),(32534,0,2),(30683,0,3),(30060,0,4),(32582,0,5),(31476,0,6),(31024,0,7),(31394,0,8),(32377,0,9),(31495,0,10),(31602,0,11),(32159,0,12),(16246,1,1),(31036,1,2),(31699,1,3),(31180,1,4),(31464,1,5),(31916,1,6),(31642,1,7),(31526,1,8),(30605,1,9),(30775,1,10),(32522,1,11),(31885,1,12),(0x962e5,1,53),(15279,2,2),(31989,2,3),(32668,2,4),(30507,2,5),(31350,2,6),(31788,2,7),(31576,2,8),(30750,2,9),(31351,2,10),(31060,2,11),(30981,2,12),(15396,3,3),(30825,3,4),(31940,3,5),(31427,3,6),(31121,3,7),(31313,3,8),(32055,3,9),(31632,3,10),(31719,3,11),(31470,3,12),(0x1892a,3,43),(15098,4,4),(32493,4,5),(31264,4,6),(31076,4,7),(31117,4,8),(32703,4,9),(31925,4,10),(31310,4,11),(31693,4,12),(15311,5,5),(31492,5,6),(31687,5,7),(31706,5,8),(30444,5,9),(31083,5,10),(31352,5,11),(31236,5,12),(15897,6,6),(31356,6,7),(31837,6,8),(31038,6,9),(30967,6,10),(31698,6,11),(31927,6,12),(15728,7,7),(31010,7,8),(31886,7,9),(31719,7,10),(31968,7,11),(31117,7,12),(0xc2ecc,7,44),(16073,8,8),(31246,8,9),(30913,8,10),(31022,8,11),(32309,8,12),(15560,9,9),(31914,9,10),(30781,9,11),(30491,9,12),(1132,9,36),(0xa7e23,9,46),(16154,10,10),(31143,10,11),(30462,10,12),(0x181cfc,10,56),(16562,11,11),(31195,11,12),(79293,11,43),(0x6f340,11,51),(16165,12,12),(37456,12,43),(0x8ae6e,13,44),(31701,13,53),(12546,14,46),(6606,16,31),(16682,16,43),(99272,16,51),(0x23c38,16,53),(0x6bc4e,20,56),(79980,21,53),(0x317d0,21,56),(19501,22,56),(0x1f076,23,56),(0x5636d,24,35),(16597,24,43),(77438,24,54),(0x37637,24,55),(0x23b34,24,56),(39830,25,44),(0x1e621,25,53),(22445,25,55),(0x244c5,26,46),(0x2033c,26,55),(0x668dd,27,45),(0xb891a,27,46),(0x5a133,27,50),(0x2769f,27,55),(0x23424,28,56),(824,29,29),(84942,29,31),(0x14a90a,29,35),(0x90197,29,36),(15952,29,43),(0x3ec4d,29,54),(0x3e12b,30,53),(21023,31,55),(0xd28ab,32,48),(0x86ac5,34,36),(0x1d9b91,35,46),(0x25338,35,53),(41675,36,43),(0x28eeb,36,44),(0xcd849,36,48),(0x1a82d7,36,51),(0x1995d,38,44),(671,38,56),(17272,40,48),(77899,43,44),(0x1e272,43,46),(99684,43,53),(0x1f624d,44,44),(86484,44,50),(0xf311e,44,54),(0x1bd559,44,55),(0x75eaf,45,53),(0xbaf64,46,52),(78128,46,53),(0xb26c3,46,56),(0x121366,47,54),(0x15ec7d,47,56),(0x922de,48,48),(0x1019f0,48,53),(0x11b4fd,48,54),(0x1793d7,48,56),(0x17da94,49,54),(0x4182e,53,54),(0x7a287,53,55),(76629,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(19,![3,-39,17,0,5,-8,3,1,10,15,-9,-40,12]),(480,![23,4,-29,0,40,-27,-6,3,15,-24,-5,-13,-11]),(885,![8,35,-6,-1,-15,8,24,-7,24,-31,-40,20,40]),(2991,![2,-14,0,-6,6,0,0,-18,24,1,-2,-40,16]),(154,![40,-11,-28,30,31,-27,1,17,0,-29,-7,-4,-9])]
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
theorem conclusion : AffineWireTree.Solves t2223 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2223

namespace W113Vega13.C08.N2226
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2226.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1f6b34063dd6766804,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12f0201380137013306]⟩,⟨2,0x59c849b5e771e1db94,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f0204f13804f1371a2b0126028e1e02841d0a1c0a1b141a02980d0aad15]⟩,⟨2,0x8856ad9683906fcf56,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0xa63659dfdfcf5ece4,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,0x2a498fe197b41c235c,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x132020130020b04]⟩,⟨2,0xb2a812add06180188,0x10110201100,[.raw 2 0x3dd7f5f 10 0x1310201350206020106]⟩,⟨2,0x59c973750f94d4e254,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,0x560a64fefb0b0bd422,0x2110010001111,[.raw 2 0x35f7f55 8 0x130020b04013202]⟩,⟨2,0x1d1c021d87aa2859e2,0x1101001210001,[.raw 2 0x177ddfd 8 0x135020604012702]⟩,⟨2,0x14d7ef32c71c2406f4,0x1101011210001,[.raw 2 0x1775dfd 10 0x1350207020606013902]⟩,⟨2,0x1d0d95827a84f493be,0x110121001011,[.raw 2 0x35ddf75 8 0x137022404013802]⟩,⟨2,0x65c461aaed2cae3664,0x1121011010001,[.raw 2 0x1775dfd 13 0x192e012b0126320b1909013902]⟩,⟨2,0x15d7fb393e21766cf0,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135020604]⟩,⟨2,0x15febf7d02117fb9ea,0x1101000110002,[.raw 2 0x177f5ff 25 0x1350219390f340f321e2e012b02201c1f0219041802113215]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2226.length) := [(0xc000b25f55112a41b0,1,16),(0x6fa90baca23cf00f50,1,25),(0x19989b7cc919940410,3,38),(0x1866698c227912155dc,7,57),(0x7334b95a6022bd3f8,13,29),(0x108278c5d7e53c8e62,13,43),(0xa49d5dcfad21590bb2,13,48),(0xffdb5afbec54371522,13,55),(0xaa6c9dfc9519ae529e,13,57),(0x223c12a7c851e26bd4,14,14),(0x36a908881b714fcc8,14,19),(0x99895aebda1a5158a2,14,53),(0x144ebac01616aaf6fe,14,55),(0x605971675414b1db0,16,16),(0x8a8e0df214cc6c374,16,25),(0x1319ccd43cd7d900cc,16,43),(0x143fa24c21e53a8cc48,16,45),(0x809bd391397f977bb2,16,53),(0x71a486d0fbd42f9002,17,44),(0x72f2c2bba1d1da3642,17,50),(0x55f6898193b591ea38,20,55),(0x5a50e98f91085df210,22,55),(0x4543ad699fbf6169e0,24,24),(0x2cbb63f3aa61d99bd8,24,25),(0xde37bb55ad9c8de8a,24,43),(0x7afd7986347550b186,24,45),(0x2714220d88c712ef98,24,47),(0x64a3e405ea0ec99560,24,48),(0x94692e86345c4813b6,24,49),(0x19d3f7a736dca075c98,24,50),(0xb830790fd1541992bc,24,54),(0x74a88d9af5e967f28,25,29),(0x147133c1a82f5319960,25,46),(0xaf6421fb3f4cc19596,25,50),(0x4a0edbf6878af0458c,25,53),(0xbcaed05561632e3f3c,25,57),(0x43387daca0e08104a8,26,46),(0x11f872c3de2f46c094c,27,36),(0x7260f621c163d574fa,27,46),(0x6ee6f0678468a6ad66,27,50),(0x785291dc2d24350ae0,29,36),(0xc50e5b100a328c9fe,29,43),(0xf37ddb1aa2374e8b3a,29,44),(0x156fc86d0679123f542,29,45),(0xdbd51821b16f436e42,30,53),(0x49b6808ccfac71ac58,31,46),(0x8b6376e33631345174,31,53),(0x223cc712c81d5f80ca,31,55),(0x1b25714ae8831b5d696,31,57),(0x9f9022445f367b966c,32,36),(0x7ca8134b47cebe0e44,36,43),(0x2525c2f7a849fe5f2a8,36,54),(0x13fe998efc95ad91f30,36,56),(0x19f6c94ab0ecb11104,38,44),(0x2254761f064fb303ba,38,55),(0x8933a936a6fad7a5,40,43),(0x1071af0ea7936581ac,40,55),(0xddf656a9d04a1eaf8,41,55),(0x100c7898a5e5d74849,43,46),(0x36a2c5b30248f9d96d,43,50),(0x4b1a33182fcffb1b39,43,53),(0x8f15ef3df91ef2cd,43,54),(0x3fd3becc709a1df414,43,55),(0xe3c489a0611f161086,44,50),(0x235ca98c09fb4b3cad1,45,53),(0x18716bca056ffd32f,46,52),(0x9038338734792f2f7,46,54),(0x22772ec25e524d9c1ac,46,56),(0xc75217e87069e5f53,48,48),(0x37330de8dc995adbdcc,48,52),(0x657c92c92e307af548,48,55),(0xc75217e87069e5f53,48,56),(0xb27181a0b49f73c72a,50,56),(0xe96fb4cc0d0b534222,52,53),(0xe40b2be43b14b664ea,53,53),(0x14755f7893dac442cdb,53,56),(0x23e4cba26ca2c05623e,54,55),(0x42d33d26a20dc844ae7,54,57)]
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
theorem conclusion : AffineWireTree.Solves t2226 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2226

namespace W113Vega13.C08.N2227
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2227
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2227.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x35f75,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x1a855,0x1000100121100,[.raw 2 0x1fdf75f 31 0x12f0204f13804f1371a2b0126028e1e02841d0a1c0a1b141a02980d0aad15]⟩,⟨2,53893,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩,⟨2,0x1cf63,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,1245,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x132020130020b04]⟩,⟨2,0x1fc6a,0x2110010001111,[.raw 2 0x35f7f55 8 0x130020b04013202]⟩,⟨2,0x25079,0x1101001210001,[.raw 2 0x177ddfd 8 0x135020604012702]⟩,⟨2,1178,0x1101001210011,[.raw 2 0x177ddf5 10 0x1350206020106013102]⟩,⟨2,79141,0x1101021010011,[.raw 2 0x177ddf5 8 0x139020104013102]⟩,⟨2,52907,0x10110201100,[.raw 2 0x3dd7f5f 10 0x1310201350206020106]⟩,⟨2,20160,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,39036,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,22312,0x110101000211,[.raw 2 0x35ddff5 6 0x13302013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2227.length) := [(2602,0,0),(6418,0,1),(6384,0,2),(6535,0,3),(6499,0,4),(6646,0,5),(5605,0,6),(7086,0,7),(6959,0,8),(6264,0,9),(7552,0,10),(6447,0,11),(5773,0,12),(3240,1,1),(6525,1,2),(6444,1,3),(6449,1,4),(6487,1,5),(6427,1,6),(6502,1,7),(6515,1,8),(6460,1,9),(6525,1,10),(0x751370,1,11),(6521,1,12),(33060,1,13),(0x3a56c,1,14),(0x5bf41,1,25),(69904,1,30),(0x1574fb,1,35),(0x15fdd6,1,46),(0x1f2cc7,1,50),(3033,2,2),(6453,2,3),(7251,2,4),(6322,2,5),(5743,2,6),(6817,2,7),(6274,2,8),(6791,2,9),(6705,2,10),(6292,2,11),(6198,2,12),(3228,3,3),(6548,3,4),(6449,3,5),(6508,3,6),(6468,3,7),(6453,3,8),(6478,3,9),(6486,3,10),(6509,3,11),(6459,3,12),(0x218d8,3,43),(2462,4,4),(6849,4,5),(7764,4,6),(5907,4,7),(7046,4,8),(5865,4,9),(6249,4,10),(6662,4,11),(6680,4,12),(3178,5,5),(6321,5,6),(6511,5,7),(6270,5,8),(6541,5,9),(6389,5,10),(6530,5,11),(6528,5,12),(2359,6,6),(7445,6,7),(6410,6,8),(7017,6,9),(7413,6,10),(5980,6,11),(5656,6,12),(0xf7839,6,53),(2981,7,7),(6396,7,8),(6281,7,9),(5869,7,10),(6726,7,11),(7045,7,12),(3000,8,8),(6624,8,9),(6059,8,10),(6630,8,11),(6817,8,12),(3008,9,9),(6536,9,10),(6959,9,11),(6708,9,12),(0x13a7cf,9,36),(0x6fa87,9,46),(2717,10,10),(6669,10,11),(7304,10,12),(2897,11,11),(6037,11,12),(2816,12,12),(95983,12,43),(0x4f2bf,13,44),(0x71d96,13,55),(0x18e7b,14,53),(11259,14,55),(0x1eb9e,15,44),(68510,16,39),(22591,16,43),(12837,16,47),(0x77312,16,48),(34448,16,54),(92834,23,44),(0x70bb6,24,44),(0x9098f,24,45),(0x8694c,24,47),(24444,24,50),(11861,25,29),(0x34a48,26,46),(0x37e16,26,50),(10669,26,53),(0x6de3b,29,35),(0x88061,29,36),(64450,29,39),(21310,29,43),(0x4703a,29,45),(0x765e5,29,47),(0x3d5fa,29,48),(41858,29,49),(0x235ee,31,53),(0x37630,32,44),(0x8c7ce,32,55),(88414,33,44),(0x1c8598,35,36),(0x19b4e3,35,53),(0xe03b8,35,57),(0x214b1,36,43),(15305,38,55),(0xc0877,39,45),(8249,43,44),(86321,43,46),(42640,43,53),(64148,43,57),(20962,44,50),(0x85571,44,57),(0x5829a,45,47),(0x126bcf,45,48),(0x3da2b,45,49),(0x16b999,46,55),(0xd14bc,46,56),(0x639a0,47,54),(0x2b0ad,47,55),(0x676b5,48,53),(0x8ecf7,48,55),(0x1202f0,48,56),(0x21ff7,50,54),(0xd8f7e,50,56),(13933,51,53),(0x60ddc,52,53),(0x4ca82,53,55),(12581,53,56),(0x3f8c3,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(69,![24,0,17,0,-31,5,40,-22,3,-6,-25,1,18]),(164,![37,0,-15,0,40,-11,-10,-4,-29,22,-33,-8,19]),(36413,![0,0,1,0,0,-1,2,-1,-2,-2,-1,4,3]),(2068,![5,0,8,0,-3,-6,23,-14,-15,-24,-14,40,31]),(0x269c7,![0,0,0,0,2,1,-4,0,-2,-1,1,3,-2])]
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
theorem conclusion : AffineWireTree.Solves t2227 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2227

namespace W113Vega13.C08.N2228
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2228
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2228.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xbad28724e8abd1d7da14,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x194ef550492be714dd6a,0x2111011000011,[.raw 2 0x3575ff5 8 0x12e020b04012f02]⟩,⟨2,0x17eb9c63605ad710f22,0x2001101110000,[.raw 2 0x3f5d5ff 8 0x132020130020b04]⟩,⟨2,0x1629fc3eda9d4e2e8c54,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402013302]⟩,⟨2,0x1ae28d42e2655b29ab90,0x2110010001111,[.raw 2 0x35f7f55 8 0x130020b04013202]⟩,⟨2,0x1eb1094ef6930d63ac1e,0x1010010001112,[.raw 2 0x1df7f57 11 0x13002192c012b012a1907]⟩,⟨2,0x14350e9ed46f0efe4a78,0x1101001210011,[.raw 2 0x177ddf5 21 0x5380a3505330a2304190411020d14011411013102]⟩,⟨2,0x1bb5da5499b04fba890a,0x110101001012,[.raw 2 0x35ddf77 11 0x138021934012b012a1907]⟩,⟨2,0x2434c08e10d5a535f636,0x110101000211,[.raw 2 0x35ddff5 6 0x13302013402]⟩,⟨2,0x5139aa5475264539014,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x2b50cabb1d27e9c18dfc,0x1101001210001,[.raw 2 0x177ddfd 8 0x135020604012702]⟩,⟨2,0x276cb2e79f287c28ba6,0x1101001211001,[.raw 2 0x177dd7d 14 0x1370135012f0206080136020104]⟩,⟨2,0x30215fcd5eebf61c92,0x10110201110,[.raw 2 0x3dd7f57 8 0x127020135020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2228.length) := [(0x5d79fc3f60ad88b5f8e8,1,16),(0x2bd8c58be9a49a9d5a2,1,40),(0x25b96a13720cab82609c4,11,11),(0x1b89c8b48284d0bb2694,13,13),(0x12689c9a2aff9e3ab8b0,13,43),(0xc83ebb8f2502fb4be68a,13,44),(0x10983bf009096dd5f8d0c,13,45),(0x41af33157473f930a4a6,13,55),(0x2225a6322b76d74a5c6,13,56),(0x75caba574554b682d85c,14,14),(0x1cff994796e83ac88a44c,14,35),(0x2f5ce3f177171bdeb52e,14,53),(0xaed392c5f7e3aaaf864a,14,56),(0xcfae7a9e05a04f668d0,16,32),(0x768067fcf81a6d49190,16,33),(0xefae10536993dac862c8,16,35),(0x7a5ac251ec3157576ae,16,43),(0x70010622be7f40fea606,16,45),(0x2b131e43ee6c05fe23a4,17,25),(0x5dbb76d6ba303f5fde68,17,53),(0x11591c073b93b740ab744,17,56),(0x32e2e8dd526111e3b7dc,20,44),(0x848c08b82e2a4242f59c,20,45),(0x1ecb6be910ba69e194f2,22,55),(0x5b64b2f8dd159566f70c,24,29),(0x6208a03e52ad1795f546,24,45),(0x197bc0b4b2b0c670002f4,24,47),(0x83d55e78546e572748f0,24,49),(0x483739d23a758a7918da,24,52),(0x45a7da8788c35effc458,25,29),(0x24fc4ab57baa73add68,25,32),(0x145af457b0ad16dcc2bbc,25,35),(0x8ca096e3e0599535986,25,47),(0x48eeb9633a3df3b25dda,25,50),(0x35e251c5e07376e9c6dc,25,51),(0x31f444a204b62089926a,26,50),(0x2612783e18d464fbea9c,26,56),(0x86f9cb6334665dc2b9cc,27,50),(0x549118ee36f8958f0b18,29,44),(0xaa2d670a545304730074,29,45),(0x716e9f439d504ce39034,29,54),(0x2af45f12c662d9929aee,29,55),(0x508a79b48be018536cda,29,56),(0x4ca804c96fed799be5c6,30,53),(0x51fbce887e4a1f2bbe98,30,56),(0x249ee0695e11fb55582,31,53),(0x28faed444c3a8a3e2572,32,53),(0xb6390d5bbed69f3a8152,32,56),(0x33f3e3f241869e50292c,33,53),(0x9879b7230265ce0925f4,33,54),(0xa560d68ece0c9ef2a870,33,56),(0x7d62cc22340771f1b5a,35,42),(0xe99c4ee5d5ebe01bdde,35,53),(0x2043a6a6dda3f6df52d6,36,43),(0x12f3e4359e216e80c2c2,38,44),(0xf3283425657dc945543,38,55),(0x76b81827bca3fd6b9c3a,39,46),(0x234b5cdd00c09e3f5e3,40,44),(0xa2df21b1be325a0be2a,40,45),(0xb34ea84a032c907663c,41,44),(0x47a19841741ab369038,42,44),(0x2289de52324339236840,43,44),(0x6caf3c0ac61d5041c14,43,45),(0x274ec4ec2d2e12fd3c31,43,46),(0x2c24a12ff017bb15ada3,43,53),(0x764a0d452ebcf127769,43,54),(0xd83458c89c1807d9b9a,43,55),(0x1d399ebe25ea2b1eeaee,43,56),(0x810e0b381b2d67965537,45,53),(0x1156481fb729388e307c0,45,55),(0x8916fd6aeac99c77e576,46,52),(0x66edae6aae579e82b5dd,47,54),(0xa4e6aa9d002ed54c879,48,54),(0x12d4b1e4592436965790f,49,54),(0x1585802bd76c5c46b09f,50,50),(0x177005db6b0cb79905e7,50,54),(0x609be4024ab615a33df3,52,54),(0x8c8a36e6f47a43fdbd08,52,55),(0x6805c83befc05bb1cac4,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2228 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2228

namespace W113Vega13.C08.N2230
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2230
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2230.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x184ebcce9f8a038ae8e0,0x1001200111000,[.raw 2 0x1f7f57f 27 0x134020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0xe1c70840310f563b866,0x1001020111000,[.raw 2 0x1f7f57f 27 0x133020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0xe2390432b888c6269e4,0x1000100121100,[.raw 2 0x1fdf75f 26 0x12f027d33052b0220341e321d021c041b041a300e080d018c15]⟩,⟨2,0x1a39c983842f05ca6e4a,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0xc0301e3ba44af41225e,0x1001010121000,[.raw 2 0x1f7777f 25 0x13302192f012b02210220081e0a1d021b021902100a0e1e15]⟩,⟨2,0xc81c105b884957983ae,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,0x43121754ad17e31fc98,0x1010010001112,[.raw 2 0x1df7f57 11 0x13002192c012b012a1907]⟩,⟨2,0x3d4b735b9b0a65aaac,0x101101112000,[.raw 2 0x375d5ff 6 0x12c02013002]⟩,⟨2,0x718eaf1e996e0e1dfe0,0x2010010001111,[.raw 2 0x3df7f55 8 0x130020132020b04]⟩,⟨2,0x22b1559aee157b2916,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12e02012f020b04]⟩,⟨2,0x56bb29e1fc9168f461e,0x2101101110000,[.raw 2 0x375d5ff 8 0x132020b04013002]⟩,⟨2,0x5363653ced2a50b5192,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2230.length) := [(0x404a0c22ac5a663f216,1,38),(0x175e68b05042ab4217c,1,40),(0xac8ebe1961b417e7320,1,41),(0xbf8d2ffa5bf622a7b5c,1,42),(0xca9cbdf15fa1a1cb944,11,18),(0x5759253c94cab556d0c,11,43),(0x270dc6db3ff131ecfc,13,29),(0x582552530ec553320038,13,35),(0x55151ec2d88f3361f0a8,13,44),(0x524e77144fad20306576,13,48),(0x311609569ce3268af316,13,51),(0x843bc43a01e78c5b69c,14,18),(0x12bbff9dafefb447b4c6,14,46),(0x14aedd231d6c850d229e,14,52),(0x47c04f77f030ddc80,16,16),(0x808341fd63edab2732c,17,36),(0x397159155e54d77a0,17,47),(0x5effbe2aae33878420,18,25),(0x12db07f9cc2310da2232,18,47),(0x2527e630ea211c0658a2,19,47),(0x2f8488f26199f0f01570,20,35),(0x204243d910c3fe3b70d4,20,45),(0x1fdd25b2f69d84db2c,22,25),(0x169f1f1c438d66097f40,22,45),(0x1b4e6195d84d040a4968,23,35),(0xa4eaff4e2255eacd74,24,35),(0x68615b0019a364d33fd8,24,52),(0x49deb02d5b2e042eac,25,28),(0x185f024e6f2b2df1dd0,25,31),(0x4d1ee81dbfd97c75634,25,44),(0xa2409f9be8e3c5262e,25,46),(0x206330689c16364cd97a,25,52),(0xa5113aa1e6e9e6f8b5c,26,35),(0x3fe60a625dcce8b45f3c,26,36),(0x23493ad83c6cd5fb2112,26,45),(0x3c9ea287fa600d6db7e,26,52),(0x2f980288aa1fceb8416,27,42),(0x19c28e5241cb7bef0926,27,49),(0x172cf1783a6deae37ca0,27,50),(0x3d7c2ba1730c2aadf554,28,36),(0x184fe277a1e48c867368,29,29),(0x12b1125ca0d4386d92,29,38),(0x6869ee7bc3d76dd188,29,41),(0x155f22d9b8793aedada,29,43),(0xe886370f6202ba955c2,29,45),(0x17b04493f48f2d88c484,29,49),(0xcdbb06e85022095654c,30,31),(0x1d2c24153a9e274a10,30,40),(0xa4f5e7453211c00101a,30,52),(0x18bd7a6cddf64277c7ec,31,32),(0xc3d7eab38e9f5edc0c28,31,36),(0x81eba4959f330d0a92,31,40),(0x2f920c311ad11c917dc,31,43),(0x342dbe36dddc2000112c,31,51),(0x541c53c15a704aa83532,32,52),(0x4648974fee8719032014,33,35),(0x367c2b7c8713dac9f50c,33,45),(0x144813f37d1c78a4c5c,33,50),(0x19a52e940f7ef045fba,34,42),(0x112e78601a6ca51acffe,34,43),(0x6d917a538e77cf0724a,35,38),(0x7580522ea1c819ad530,35,40),(0xf0ab39a2427ec52310,35,41),(0x9b1445fe47b1440ce64,35,42),(0x4f0998a36db242aade2,36,43),(0x47c1e0891cf939cea9ec,36,44),(0x54544a09d4709606d7e,38,44),(0xf1aa851b78936a64b,38,46),(0x400686d4a26e40db5,40,43),(0x2683897cfbf99b24171,40,51),(0x16ca3086c5ef3ac5fbc,41,44),(0x5b1e060dbbd38f62966,41,51),(0x304361f0ad79b224834,42,44),(0x2b15749b484182a058a,42,51),(0x4ea390459c4fa3ba1ba,43,44),(0xbc7a6ba3acdb602e66f,43,46),(0x4eadd1ac3907d3e674c,43,52),(0x36d51ae26db5dfda1d1,44,50),(0x2071f5332482f94bf851,47,52),(0x46494b11f0d495471854,49,49)]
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
theorem conclusion : AffineWireTree.Solves t2230 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2230

namespace W113Vega13.C08.N2231
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2231
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2231.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x294fa3179d6ae09ad8c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12f012e012c06013402]⟩,⟨2,0x247a666d674000b3b9a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x12f020134020904]⟩,⟨2,0x49fba59dcd8789332e,0x101102111000,[.raw 2 0x375f57f 10 0x12c020134012f012e06]⟩,⟨2,0x17472281de5a0ef5b74,0x1000100121100,[.raw 2 0x1fdf75f 26 0x12f027d347d33012b0126141e3c1d0a1c0a1b141a1e0d01c815]⟩,⟨2,0x1d70625217c83c6ed62,0x2000100111100,[.raw 2 0x3fdf55f 8 0x12f02012e020b04]⟩,⟨2,0x1cb259728a7a83f7d0a,0x1010012000111,[.raw 2 0x1df7fd5 10 0x134012f012e06012c02]⟩,⟨2,0xab1648310f82caf7fc,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13002012c02]⟩,⟨2,0xe8106a34a500ecc024,0x2010010001111,[.raw 2 0x3df7f55 8 0x130020132020b04]⟩,⟨2,0x7598a67b37ce99365e,0x1020010001111,[.raw 2 0x1ff7f55 21 0x1300205330a320a310a230220061d020e140b0f11]⟩,⟨2,0xb380b2013505839786,0x110012001111,[.raw 2 0x35f7f55 8 0x134020304013202]⟩,⟨2,0x1a33a6d65d374995fd0,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x132020134020304]⟩,⟨2,0x3156f2e1139e7c9176e,0x1001010121000,[.raw 2 0x1f7777f 27 0x133023234322f012b012a14210a201e1d0a190a180a100a0e6417]⟩,⟨2,0x21bae91361134e4d508,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x19b0dd5c57fce28706a,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2231.length) := [(0xa988abbe038a50d3c00,1,16),(0x440fb2dbc3543161064,1,20),(0x14b091c9c3409bb8e74,1,38),(0xebaeba2271f8434ae0,1,41),(0x12c550d5387e70809ba,3,43),(0x2e5969f0c885169f934,11,18),(0x442dc3806f5e540eb0,13,44),(0x95b842606fd97f27a92,13,48),(0x7001be71057b7806fc8,14,35),(0x1121e2882448e73bdc0,15,34),(0x100fcb42a9e3bda028,16,16),(0xe99845291598113570,16,31),(0x55f080b2f2333db1f8,16,34),(0x27024290d5eb58515fc,16,35),(0x4e2c64e0f899cf8a28,16,43),(0x12185bb09fd980deaf0,16,44),(0x1bfceac16d437f8236c,16,47),(0x7698939fe732cff7626,16,51),(0x334f2363c7a547c518,17,35),(0xfc7c3db51e13c4ede88,18,35),(0x4fe2e3337b54e279c8,18,43),(0x2898e2e1a6c4a639e8,19,19),(0x26681561f0269342464,19,36),(0x7370c75ebe2c0764356,19,47),(0xea9d4eb66264821a6e,19,50),(0x5b8de5980efc5758254,20,35),(0xad1f13be6311cfd3e04,20,45),(0x252d186135b411cf032,20,47),(0x87bc979024dd35986e,20,50),(0x4d70ce279d4cdea5cb8,20,52),(0x3a1c9c1f698fe004d1c,22,51),(0x40e174a2ffce6be696a,22,52),(0x5c1a3524f1a8bea3d6c,23,51),(0xb0f64aef8f623250900,24,35),(0xc945e145e6244f81d4,25,29),(0x1b85da1828834659080,25,34),(0x36fcf6306e194ffb58,25,42),(0x5f7906d7b52fb83466c,25,51),(0x28bfe9dc9b6648f5b38,26,36),(0xdeff2708c06a540c34,26,45),(0x4b4c7cbb9dbc0fd6cf2,26,50),(0x2df1d33ae8ec95bb2e,26,51),(0x14721166b7a2994ca3a,27,49),(0x43a533d9f2cf6550c8,29,29),(0xc704d1d6a629c395bc,29,32),(0x2e4ef6f8e0bf486ad4c,29,33),(0x1e79d57402ed267640b0,29,35),(0xca98dd53371659e0746,29,39),(0x47f93dee991e2a0850,29,43),(0x63114cd95d2a671edd2,29,50),(0x31517645b976266144c,30,48),(0x583229feb94244a6b6,30,51),(0x91650d494e80b51f0,31,31),(0x15f159c9cb03be117850,31,36),(0x79ab9e391df5aa3296e,32,44),(0x297002ca988f4c7feba,32,47),(0x62ec91a987512c224ae,32,48),(0xf4ff81968811a96518,33,48),(0x45bca9e9d11e485f6d6,33,51),(0x56c1616be6ac204a40,34,41),(0xc8ff7a28a4a89baf06,34,43),(0x22c6b0503775e8b2a00,36,43),(0x318acdcb9cd4b15be596,36,44),(0x1b5b12cec63d4b32676,39,47),(0x6c688ac103516cf5c76,39,49),(0x100c91e991ccd71ab8f,40,44),(0x9cc98f699c655f8523,40,51),(0x171d60d2609031842,42,42),(0xc6a17486b33f2330a1,43,46),(0x5be4cf62cf7d4c0d2d,43,48),(0x1685f8cdbbb9c76c49,43,49),(0xacc695545a1ac4ebb9,43,51),(0x57b98d0890a8fa7fdd9,44,50),(0x1caa56993da0786825dd,45,47),(0x424ae489abe72ffe228,45,48),(0x1304b58edf80d12ac5dc,45,51),(0x1088ca716388cb76be48,47,47),(0xf2c365b9e382c998ac0,49,49)]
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
theorem conclusion : AffineWireTree.Solves t2231 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2231

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve2231 : AffineWireTree.Solves t2231 goal := N2231.conclusion
theorem solve2230 : AffineWireTree.Solves t2230 goal := N2230.conclusion
theorem solve2229 : AffineWireTree.Solves t2229 goal := AffineWireTree.combine t2229 l2229 goal solve2230 solve2231
theorem solve2228 : AffineWireTree.Solves t2228 goal := N2228.conclusion
theorem solve2227 : AffineWireTree.Solves t2227 goal := N2227.conclusion
theorem solve2226 : AffineWireTree.Solves t2226 goal := N2226.conclusion
theorem solve2225 : AffineWireTree.Solves t2225 goal := AffineWireTree.combine t2225 l2225 goal solve2226 solve2227
theorem solve2224 : AffineWireTree.Solves t2224 goal := AffineWireTree.combine t2224 l2224 goal solve2225 solve2228
theorem solve2223 : AffineWireTree.Solves t2223 goal := N2223.conclusion
theorem solve2222 : AffineWireTree.Solves t2222 goal := N2222.conclusion
theorem solve2221 : AffineWireTree.Solves t2221 goal := N2221.conclusion
theorem solve2220 : AffineWireTree.Solves t2220 goal := N2220.conclusion
theorem solve2219 : AffineWireTree.Solves t2219 goal := AffineWireTree.combine t2219 l2219 goal solve2220 solve2221
theorem solve2218 : AffineWireTree.Solves t2218 goal := N2218.conclusion
theorem solve2217 : AffineWireTree.Solves t2217 goal := AffineWireTree.combine t2217 l2217 goal solve2218 solve2219
theorem solve2216 : AffineWireTree.Solves t2216 goal := AffineWireTree.combine t2216 l2216 goal solve2217 solve2222
theorem solve2215 : AffineWireTree.Solves t2215 goal := N2215.conclusion
theorem solve2214 : AffineWireTree.Solves t2214 goal := N2214.conclusion
theorem solve2213 : AffineWireTree.Solves t2213 goal := N2213.conclusion
theorem solve2212 : AffineWireTree.Solves t2212 goal := AffineWireTree.combine t2212 l2212 goal solve2213 solve2214
theorem solve2211 : AffineWireTree.Solves t2211 goal := N2211.conclusion
theorem solve2210 : AffineWireTree.Solves t2210 goal := AffineWireTree.combine t2210 l2210 goal solve2211 solve2212
theorem solve2209 : AffineWireTree.Solves t2209 goal := N2209.conclusion
theorem solve2208 : AffineWireTree.Solves t2208 goal := AffineWireTree.combine t2208 l2208 goal solve2209 solve2210
theorem solve2207 : AffineWireTree.Solves t2207 goal := AffineWireTree.combine t2207 l2207 goal solve2208 solve2215
theorem solve2206 : AffineWireTree.Solves t2206 goal := AffineWireTree.combine t2206 l2206 goal solve2207 solve2216
theorem solve2205 : AffineWireTree.Solves t2205 goal := AffineWireTree.combine t2205 l2205 goal solve2206 solve2223
theorem solve2204 : AffineWireTree.Solves t2204 goal := AffineWireTree.combine t2204 l2204 goal solve2205 solve2224
theorem solve2203 : AffineWireTree.Solves t2203 goal := N2203.conclusion
theorem solve2202 : AffineWireTree.Solves t2202 goal := AffineWireTree.combine t2202 l2202 goal solve2203 solve2204
theorem solve2201 : AffineWireTree.Solves t2201 goal := N2201.conclusion
theorem solve2200 : AffineWireTree.Solves t2200 goal := N2200.conclusion
theorem solve2199 : AffineWireTree.Solves t2199 goal := N2199.conclusion
theorem solve2198 : AffineWireTree.Solves t2198 goal := AffineWireTree.combine t2198 l2198 goal solve2199 solve2200
theorem solve2197 : AffineWireTree.Solves t2197 goal := N2197.conclusion
theorem solve2196 : AffineWireTree.Solves t2196 goal := N2196.conclusion
theorem solve2195 : AffineWireTree.Solves t2195 goal := N2195.conclusion
theorem solve2194 : AffineWireTree.Solves t2194 goal := AffineWireTree.combine t2194 l2194 goal solve2195 solve2196
theorem solve2193 : AffineWireTree.Solves t2193 goal := N2193.conclusion
theorem solve2192 : AffineWireTree.Solves t2192 goal := N2192.conclusion
theorem solve2191 : AffineWireTree.Solves t2191 goal := AffineWireTree.combine t2191 l2191 goal solve2192 solve2193
theorem solve2190 : AffineWireTree.Solves t2190 goal := AffineWireTree.combine t2190 l2190 goal solve2191 solve2194
theorem solve2189 : AffineWireTree.Solves t2189 goal := N2189.conclusion
theorem solve2188 : AffineWireTree.Solves t2188 goal := AffineWireTree.combine t2188 l2188 goal solve2189 solve2190
theorem solve2187 : AffineWireTree.Solves t2187 goal := AffineWireTree.combine t2187 l2187 goal solve2188 solve2197
theorem solve2186 : AffineWireTree.Solves t2186 goal := AffineWireTree.combine t2186 l2186 goal solve2187 solve2198
theorem solve2185 : AffineWireTree.Solves t2185 goal := N2185.conclusion
theorem solve2184 : AffineWireTree.Solves t2184 goal := N2184.conclusion
theorem solve2183 : AffineWireTree.Solves t2183 goal := AffineWireTree.combine t2183 l2183 goal solve2184 solve2185
theorem solve2182 : AffineWireTree.Solves t2182 goal := AffineWireTree.combine t2182 l2182 goal solve2183 solve2186
theorem solve2181 : AffineWireTree.Solves t2181 goal := AffineWireTree.combine t2181 l2181 goal solve2182 solve2201
theorem solve2180 : AffineWireTree.Solves t2180 goal := AffineWireTree.combine t2180 l2180 goal solve2181 solve2202
theorem solve2179 : AffineWireTree.Solves t2179 goal := N2179.conclusion
theorem solve2178 : AffineWireTree.Solves t2178 goal := AffineWireTree.combine t2178 l2178 goal solve2179 solve2180
theorem solve2177 : AffineWireTree.Solves t2177 goal := AffineWireTree.combine t2177 l2177 goal solve2178 solve2229
theorem solve2176 : AffineWireTree.Solves t2176 goal := N2176.conclusion
theorem solve2175 : AffineWireTree.Solves t2175 goal := N2175.conclusion
theorem solve2174 : AffineWireTree.Solves t2174 goal := N2174.conclusion
theorem solve2173 : AffineWireTree.Solves t2173 goal := AffineWireTree.combine t2173 l2173 goal solve2174 solve2175
theorem solve2172 : AffineWireTree.Solves t2172 goal := N2172.conclusion
theorem solve2171 : AffineWireTree.Solves t2171 goal := N2171.conclusion
theorem solve2170 : AffineWireTree.Solves t2170 goal := N2170.conclusion
theorem solve2169 : AffineWireTree.Solves t2169 goal := AffineWireTree.combine t2169 l2169 goal solve2170 solve2171
theorem solve2168 : AffineWireTree.Solves t2168 goal := N2168.conclusion
theorem solve2167 : AffineWireTree.Solves t2167 goal := AffineWireTree.combine t2167 l2167 goal solve2168 solve2169
theorem solve2166 : AffineWireTree.Solves t2166 goal := AffineWireTree.combine t2166 l2166 goal solve2167 solve2172
theorem solve2165 : AffineWireTree.Solves t2165 goal := AffineWireTree.combine t2165 l2165 goal solve2166 solve2173
theorem solve2164 : AffineWireTree.Solves t2164 goal := AffineWireTree.combine t2164 l2164 goal solve2165 solve2176
theorem solve2163 : AffineWireTree.Solves t2163 goal := N2163.conclusion
theorem solve2162 : AffineWireTree.Solves t2162 goal := AffineWireTree.combine t2162 l2162 goal solve2163 solve2164
theorem solve2161 : AffineWireTree.Solves t2161 goal := AffineWireTree.combine t2161 l2161 goal solve2162 solve2177
theorem solve2160 : AffineWireTree.Solves t2160 goal := N2160.conclusion
theorem solve2159 : AffineWireTree.Solves t2159 goal := N2159.conclusion
theorem solve2158 : AffineWireTree.Solves t2158 goal := N2158.conclusion
theorem solve2157 : AffineWireTree.Solves t2157 goal := N2157.conclusion
theorem solve2156 : AffineWireTree.Solves t2156 goal := AffineWireTree.combine t2156 l2156 goal solve2157 solve2158
theorem solve2155 : AffineWireTree.Solves t2155 goal := AffineWireTree.combine t2155 l2155 goal solve2156 solve2159
theorem solve2154 : AffineWireTree.Solves t2154 goal := AffineWireTree.combine t2154 l2154 goal solve2155 solve2160
theorem solve2153 : AffineWireTree.Solves t2153 goal := N2153.conclusion
theorem solve2152 : AffineWireTree.Solves t2152 goal := AffineWireTree.combine t2152 l2152 goal solve2153 solve2154
theorem solve2151 : AffineWireTree.Solves t2151 goal := N2151.conclusion
theorem solve2150 : AffineWireTree.Solves t2150 goal := N2150.conclusion
theorem solve2149 : AffineWireTree.Solves t2149 goal := N2149.conclusion
theorem solve2148 : AffineWireTree.Solves t2148 goal := N2148.conclusion
theorem solve2147 : AffineWireTree.Solves t2147 goal := AffineWireTree.combine t2147 l2147 goal solve2148 solve2149
theorem solve2146 : AffineWireTree.Solves t2146 goal := AffineWireTree.combine t2146 l2146 goal solve2147 solve2150
theorem solve2145 : AffineWireTree.Solves t2145 goal := N2145.conclusion
theorem solve2144 : AffineWireTree.Solves t2144 goal := AffineWireTree.combine t2144 l2144 goal solve2145 solve2146
theorem solve2143 : AffineWireTree.Solves t2143 goal := AffineWireTree.combine t2143 l2143 goal solve2144 solve2151
theorem solve2142 : AffineWireTree.Solves t2142 goal := AffineWireTree.combine t2142 l2142 goal solve2143 solve2152
theorem solve2141 : AffineWireTree.Solves t2141 goal := AffineWireTree.combine t2141 l2141 goal solve2142 solve2161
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
    have v2140 : Valid t2140 x := by
      refine push_valid 38 t2139 ⟨l2139, false⟩ x v2139 ?_
      change 0 ≤ evalLinear l2139 x
      rw [e2139]
      exact hpos 4412 (by decide)
    have e2140 : evalLinear l2140 x = signedMass w 5263 := eval_mask w 5263 l2140 (by decide +kernel)
    have v2141 : Valid t2141 x := by
      refine push_valid 38 t2140 ⟨l2140, false⟩ x v2140 ?_
      change 0 ≤ evalLinear l2140 x
      rw [e2140]
      exact hpos 5263 (by decide)
    exact solve2141 x (fun j => hw.nonneg _) (weights_mass w hw) v2141
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := W113Vega13.PhysicalCase.solution
