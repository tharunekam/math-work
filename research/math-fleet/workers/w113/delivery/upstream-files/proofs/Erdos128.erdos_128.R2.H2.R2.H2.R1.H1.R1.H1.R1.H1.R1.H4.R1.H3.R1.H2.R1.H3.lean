import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
def t8832 := AffineClosure.negative t0 l0
def l8832 : Linear 13 := ![1,1,-1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t8833 := AffineClosure.positive t8832 l8832
def l8833 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t8834 := AffineClosure.positive t8833 l8833
def l8834 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t10430 := AffineClosure.negative t8834 l8834
def l10430 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10580 := AffineClosure.negative t10430 l10430
def l10580 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t10581 := AffineClosure.positive t10580 l10580
def l10581 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t10582 := AffineClosure.positive t10581 l10581
def l10582 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t10583 := AffineClosure.positive t10582 l10582
def l10583 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t10584 := AffineClosure.positive t10583 l10583
def l10584 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t10585 := AffineClosure.positive t10584 l10584
def l10585 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10586 := AffineClosure.positive t10585 l10585
def t10587 := AffineClosure.negative t10585 l10585
def t10588 := AffineClosure.negative t10584 l10584
def t10589 := AffineClosure.negative t10583 l10583
def l10589 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t10590 := AffineClosure.positive t10589 l10589
def l10590 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10591 := AffineClosure.positive t10590 l10590
def t10592 := AffineClosure.negative t10590 l10590
def t10593 := AffineClosure.negative t10589 l10589
def l10593 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t10594 := AffineClosure.positive t10593 l10593
def l10594 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t10595 := AffineClosure.positive t10594 l10594
def t10596 := AffineClosure.negative t10594 l10594
def l10596 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t10597 := AffineClosure.positive t10596 l10596
def t10598 := AffineClosure.negative t10596 l10596
def t10599 := AffineClosure.negative t10593 l10593
def l10599 : Linear 13 := ![-1,-1,1,-1,-1,1,1,-1,1,-1,-1,-1,1]
def t10600 := AffineClosure.positive t10599 l10599
def l10600 : Linear 13 := ![-1,1,1,1,1,1,-1,1,-1,-1,-1,1,1]
def t10601 := AffineClosure.positive t10600 l10600
def l10601 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10602 := AffineClosure.positive t10601 l10601
def t10603 := AffineClosure.negative t10601 l10601
def t10604 := AffineClosure.negative t10600 l10600
def l10604 : Linear 13 := ![-1,1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10605 := AffineClosure.positive t10604 l10604
def l10605 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10606 := AffineClosure.positive t10605 l10605
def t10607 := AffineClosure.negative t10605 l10605
def t10608 := AffineClosure.negative t10604 l10604
def t10609 := AffineClosure.negative t10599 l10599
def l10609 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t10610 := AffineClosure.positive t10609 l10609
def l10610 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t10611 := AffineClosure.positive t10610 l10610
def t10612 := AffineClosure.negative t10610 l10610
def l10612 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10613 := AffineClosure.positive t10612 l10612
def t10614 := AffineClosure.negative t10612 l10612
def t10615 := AffineClosure.negative t10609 l10609
def l10615 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t10616 := AffineClosure.positive t10615 l10615
def t10617 := AffineClosure.negative t10615 l10615
def t10618 := AffineClosure.negative t10582 l10582
def l10618 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t10619 := AffineClosure.positive t10618 l10618
def l10619 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,1,-1]
def t10620 := AffineClosure.positive t10619 l10619
def l10620 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,1,1]
def t10621 := AffineClosure.positive t10620 l10620
def l10621 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t10622 := AffineClosure.positive t10621 l10621
def l10622 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t10623 := AffineClosure.positive t10622 l10622
def t10624 := AffineClosure.negative t10622 l10622
def t10625 := AffineClosure.negative t10621 l10621
def l10625 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t10626 := AffineClosure.positive t10625 l10625
def t10627 := AffineClosure.negative t10625 l10625
def l10627 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t10628 := AffineClosure.positive t10627 l10627
def t10629 := AffineClosure.negative t10627 l10627
def t10630 := AffineClosure.negative t10620 l10620
def t10631 := AffineClosure.negative t10619 l10619
def l10631 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10632 := AffineClosure.positive t10631 l10631
def t10633 := AffineClosure.negative t10631 l10631
def t10634 := AffineClosure.negative t10618 l10618
def t10635 := AffineClosure.negative t10581 l10581
def l10635 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t10636 := AffineClosure.positive t10635 l10635
def l10636 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t10637 := AffineClosure.positive t10636 l10636
def l10637 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t10638 := AffineClosure.positive t10637 l10637
def t10639 := AffineClosure.negative t10637 l10637
def l10639 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t10640 := AffineClosure.positive t10639 l10639
def t10641 := AffineClosure.negative t10639 l10639
def t10642 := AffineClosure.negative t10636 l10636
def l10642 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10643 := AffineClosure.positive t10642 l10642
def t10644 := AffineClosure.negative t10642 l10642
def t10645 := AffineClosure.negative t10635 l10635
def l10645 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t10646 := AffineClosure.positive t10645 l10645
def l10646 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10647 := AffineClosure.positive t10646 l10646
def t10648 := AffineClosure.negative t10646 l10646
def t10649 := AffineClosure.negative t10645 l10645
def l10649 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t10650 := AffineClosure.positive t10649 l10649
def l10650 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10651 := AffineClosure.positive t10650 l10650
def t10652 := AffineClosure.negative t10650 l10650
def t10653 := AffineClosure.negative t10649 l10649
def l10653 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t10654 := AffineClosure.positive t10653 l10653
def t10655 := AffineClosure.negative t10653 l10653
end W113Vega13.C00

namespace W113Vega13.C00.N10586
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10586
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10586.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x6dd94ec601ace2ca3b8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0x6bb1521e610206dc4be,0x1001010110002,[.raw 2 0x1f775ff 8 0x13402012f020304]⟩,⟨2,0x51e96a26b0cab32dcbc,0x1001010111200,[.raw 2 0x1f7757f 6 0x13502012f02]⟩,⟨2,0x23baeda04e2d1c412d6,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e02012f020704]⟩,⟨2,0x91221af280aaaf13ce,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020130020b04]⟩,⟨2,0xe72ccf8c4f699a8886,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0xfca23cf84cbccbbbfe,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x595e7d1fb0c8a4aeac,0x1001000111002,[.raw 2 0x1f7f57f 8 0x13202012f020704]⟩,⟨2,0x1c819e879dd1972b73a,0x110101001112,[.raw 2 0x35ddf57 8 0x12f020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10586.length) := [(0x1ad9325a61358877c14,1,13),(0x341cba345c59bd3d998,1,16),(0x64ab2f865c711b2784,1,19),(0x2c349db598257e83dde,4,39),(0x3dacd56a5e4678831c,7,40),(0xef09b91973c7d78f00,7,42),(0x1437d82cc06d2b43e00,13,13),(0x2717c4dc6cf935776ac,13,29),(0x355bb279b78ebfe9d14,13,33),(0xace4e09f385e2c35e60,13,35),(0x7392a17ea239a26d6a,13,39),(0x1953e31bae7011a22ee8,13,50),(0x134c4b519a08781763a,13,51),(0xda1ace8374aeae7044,14,14),(0xbc8b3cfd6374519938,14,31),(0x64ac75cdc0fc025564,14,39),(0x1e72b1259ce2201b52e,14,51),(0x149f1a662fe052c752,15,39),(0x44bc350c33f1c6390de,15,44),(0x4404347f08136983a2e,15,50),(0x1f000ea2a96016e2834,16,33),(0x14c274949f36dec5c8,18,32),(0x3659763f1cd9937b6c8,18,48),(0x998bd043c60bd459d0,19,35),(0x7fa9186061528a9b322,19,48),(0x2862ab54646eef2d3be,19,51),(0x557ca36355aaf4bee88,20,36),(0x115fb472cb1976b028c,22,36),(0x127165f118a1c548e4,23,32),(0x1125947f4d71db8ca0c,24,29),(0x1361f86e2982f54820ec,24,34),(0x36b6b72dccbf31f414,24,42),(0x6a7254bd7c2c2ead82,24,43),(0x165ecff8cf7f60e257b0,24,46),(0x99edd40b30d8b237a,24,50),(0x3f1254777f49b551da6,24,52),(0x3c2d7321ff5a17155bc,25,29),(0xbc8e1122701e2c3410,25,32),(0x124e21ac8f43d669e8,25,41),(0x2d5aa86bc83556b6306,25,43),(0x49b4322397b82dc2026,25,44),(0x62a9a1ae3d6a4f2378c,25,46),(0xce297a161fb9266a22,25,50),(0x14295864bdf10ddfa168,26,35),(0x3f52d309f99bcc8c098,26,50),(0xc5ebf49f9ad859e58,27,42),(0x342eb3a989344bf2c9c,29,29),(0x4a4f9c75de0d4d9dcc,29,38),(0x1b6f53fee24fc5adce,29,41),(0x8274c127d702bddef86,29,48),(0x20d8f68d5d5ae2b48b2,29,51),(0x1d8686e528854c6ba,30,38),(0xbbde5f85f732b787a,30,40),(0x34d0aadb0d3b9c06ee,30,42),(0x325597c32e388d93c2,30,43),(0x2a3ba08b3dd672f8378,31,31),(0xb32772546aaa3251840,31,36),(0x930676569d050e706,31,39),(0x1dfe48cc79e7b092872,31,48),(0x698a1996b956ccc942,31,49),(0x1015c4d3a354eb622a,32,40),(0xf2de7011025cd8ba3bc,32,46),(0x12ed5a67f6c7e4584c,32,49),(0x22e99b0b4b30608853e,32,51),(0x1442a18ed7c0e992aa0,33,36),(0x761dd01e594fe4d90,33,39),(0x645db5fbe38f2333bee,33,44),(0xe239d4ea9a4ece7ad3a,33,48),(0x52709c35b878efc224e,33,49),(0x31df7922d7789e31628,33,51),(0x22e98810dc927bf9e18,35,38),(0x470aafd102ee009a0c4,35,41),(0x17e07205f26a31c23b4,36,38),(0x2aeff48ec5ced0aea3,38,43),(0x658baf3f6ee3afc184,38,44),(0x2227045101c69ddbca,39,48),(0x762771208d2471f481,39,52),(0x1947a9b5d6f18830181,39,53),(0x15828f81a9116a8638,41,51),(0xc6bf8ba797002d6634,44,44),(0x487e09c327391e9bb88,44,48),(0x98a83bceb7916bcb773,50,53),(0xa55782539df2a74fa64,52,52)]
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
theorem conclusion : AffineWireTree.Solves t10586 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10586

namespace W113Vega13.C00.N10587
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10587
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10587.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x674ec43553d68,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x8ff3c0d75e940,0x1001010110002,[.raw 2 0x1f775ff 8 0x13402012f020304]⟩,⟨2,0x14fd2413e840d8,0x2000100111100,[.raw 2 0x3fdf55f 36 0x1300206d23503a93303a92c0329112814271e1f01aa191e161e12049c0e01e60d12ae19]⟩,⟨2,0x6b4cbabbdf808,0x2111011000011,[.raw 2 0x3575ff5 36 0x6d23503a93303a92c0329112814271e1f01aa191e161e12049c0e01e60d12ae19013002]⟩,⟨2,0x55cdc3ded4e0c,0x110101001112,[.raw 2 0x35ddf57 8 0x12f020304013402]⟩,⟨2,0x382b2e22a7680,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0x5efa2e12f4800,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x2c6e7b5cd1d18,0x110101001012,[.raw 2 0x35ddf77 10 0x1350203040134020204]⟩,⟨2,0x223448d277c38,0x1001000111002,[.raw 2 0x1f7f57f 8 0x13202012f020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10587.length) := [(0x818aae8e35090,2,39),(0x1063395b5c45b0,4,29),(0x42e544deb1e7c,4,39),(0x112a8b0ab1c80,4,40),(0x495de5258b9c8,13,13),(0x29b6d6cdae180,13,25),(0x7fbed0d17540,13,29),(0x1aa12e1b19168,13,32),(0x38b539da655660,13,35),(0xe2e142d3f4468,13,44),(0x11821e653c721c,13,46),(0xf8a5a124009ec,13,50),(0x85bd1d16829bc,13,51),(0x17151c00259bd8,13,53),(0x9d45885e932a0,14,14),(0x9288fc352a88,14,25),(0x4bf53b40f7690,14,26),(0x3e28fd47475f8,14,30),(0x4dcccd098b8a8,14,31),(0x4c5fa686bfb98,14,33),(0x9cb85281305f6,14,51),(0x5582b60e2b68c,15,44),(0x9873f07577d90,16,32),(0xea4b8ff20d58,17,51),(0x5b3269c0fa3e0,18,32),(0x4dc8522ddff30,22,31),(0x187414b213d938,24,24),(0xbda499e3658d0,24,32),(0x90409aaf90e4,24,38),(0x47b69594dd00,24,40),(0xc2e90d85c1f68,24,46),(0x418ce56d7116c,24,48),(0x57b811fbb5783c,24,53),(0xb4652ca5473d8,25,29),(0x16a8f4f5dd9f60,25,35),(0xf21d259be9cc,25,38),(0x2913eaa4b290,25,39),(0x5582b60e2b68c,25,44),(0x5194e5457a95c,25,46),(0x15ee894a6cb42,25,51),(0x118f8aa86fe90,25,52),(0x49b87cbb371d8,25,53),(0x23f95003a59e00,26,35),(0x133bf7780c53f0,26,44),(0x20489d50aa3308,26,48),(0x1bd172321bf80,26,50),(0x970724ff94dfa,26,51),(0x7e3b94b017698,29,32),(0x31a7cfc10c2f0,29,33),(0x2e9f93f8e7180,30,44),(0x376bcd6b088c8,31,32),(0xd5d65efa4bf54,31,44),(0x74c910b507ca2,31,51),(0x61d305ded29b0,32,33),(0x9c23bfdba2d4,32,39),(0xf21d259be9cc,32,40),(0x5137055c3e44c,32,44),(0x3da73e946b460,33,33),(0xe7add3ae60,33,39),(0x818d9374142b4,33,44),(0x1133322de3af50,33,48),(0x42d7b55a72ae0,33,50),(0x140e8401ebbf7a,33,51),(0x4bac2fdaab1f24,33,53),(0xd15f12656d80,35,40),(0x74a7dbb8d8d00,35,41),(0x235c6eeb401a8,35,42),(0x2d2b6ad07dd3c,38,44),(0x11035663feba0,38,51),(0xe7bcf7d69529,39,51),(0x5b7025b7e1d81,44,51),(0xd5c6c7236c85e,48,51),(0xf588515107541,50,51),(0x36d4573a0fc25,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t10587 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10587

namespace W113Vega13.C00.N10588
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10588
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10588.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xa12bdc9064868,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013402]⟩,⟨2,0x4d929a736da6f0,0x2000100111100,[.raw 2 0x3fdf55f 10 0x130020133012f012b06]⟩,⟨2,0x232308b0c96eec,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x11e79ad852da18,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0xac9498e5ff3dc,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e02012f020704]⟩,⟨2,0x6cd3beee8a410,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0x1483bf3f4ba734,0x2111011000011,[.raw 2 0x3575ff5 10 0x133012f012b06013002]⟩,⟨2,0xf428552fa6cc,0x1001000111002,[.raw 2 0x1f7f57f 8 0x13202012f020704]⟩,⟨2,0x9204a2d2bb3e4,0x1001000112001,[.raw 2 0x1f7f5fd 8 0x132020134020704]⟩,⟨2,0xf2d7b806daa2c,0x110101002110,[.raw 2 0x35ddfd7 6 0x13402012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10588.length) := [(0x20bed31d054be68,2,34),(0x10b5d8c79d827a4,4,29),(0x11028c439b7627c,4,34),(0x1efd2cdd97503bc,4,36),(0x15272966bda14c,4,39),(0xf4b20541588f8,4,42),(0x7b6ef72295ce6,4,50),(0x1abc0247608798,7,31),(0x192da325605668,13,25),(0x22b5507606ef8,13,29),(0x16f80144706668,13,31),(0x14b20982a8ca2d8,13,35),(0x113e0fee874b58,13,43),(0x6f2093deac8c10,13,44),(0x24c11aa02485b0,13,49),(0x7fba6b762b7bd8,13,50),(0x1854d0e8002cf8,13,51),(0x4514be5e72dd48,13,52),(0xec248aaac710,14,14),(0x136e14bb9b6fb8,14,27),(0x608d1e51f098,14,31),(0xa4a56a6859f98,14,44),(0x1b32cc0bc1517c,15,50),(0x31afedebae9d30,16,35),(0x4e6da11a8385c0,18,35),(0x4e0ee371e3100,22,35),(0x3ce97a6a3ea2f0,24,34),(0x9e0aaaab7307e0,24,36),(0x395a83df4ad68,24,42),(0xaae9d877cd9b84,24,46),(0x5adf0fa4fe5e82,24,50),(0x1544e5e00e368,25,25),(0xe472b32d46990,25,29),(0x6b16fddf4f980,25,32),(0x2a8ffffc2650a0,25,35),(0x1f66c4d2f5c02c,25,44),(0x42e0d03d673c1c,25,46),(0x294c1689f0a5f4,25,48),(0x18ad1de53fcfbe,25,51),(0x51a05782c69b04,25,52),(0x9d9496e6996218,26,35),(0x1180119c33185c,26,50),(0x12960c5d864e18,29,32),(0x17bb3cdf2d48b4,29,49),(0x5eedd892defde8,30,35),(0x51f9b9004dd79e,31,44),(0x48d43eed9bd4f0,31,48),(0xc3429c6dab3fa,31,51),(0x97990ca7b553f8,32,36),(0x5faf2b49e2c4,32,39),(0x2eeaba95699eac,32,43),(0x2bb653ba5e02c8,32,44),(0x5417700e669f4c,32,46),(0x3629cb189aef00,32,51),(0x49fc1a4e907d5c,32,52),(0x61bc5535b50240,33,35),(0x11432741d45b388,33,36),(0x3afdf9bf1f44a,33,44),(0x20b0b6ffee24e2,33,51),(0x3e65717a064dae,34,50),(0x1466abc5e20b3c,35,39),(0x148969ab048864,35,40),(0x35086a5a939b88,35,44),(0x3e77ee388bbc9e,35,51),(0x4c180b7e9235e,43,43),(0x29288cd1dcf78,43,49),(0x2e0c90cf6ea119,44,45),(0x10e7040f25bb528,44,48),(0x5ec8e74f9269a,44,49),(0x5416579e578301,44,51),(0x10e7040f25bb528,48,51),(0xf8a8c974e2e7aa,48,52),(0x92b0a46241d03,49,49),(0x8abe5fac233633,49,51),(0x1208bc82059746,51,52),(0x7c1328d6a2368e,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x233072f315facc,![0,1,-1,-3,1,-2,2,-4,-2,2,0,3,2]),(0x9f510df3ad60,![17,-26,-8,6,27,13,-1,-40,13,-5,-16,-17,-5])]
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
theorem conclusion : AffineWireTree.Solves t10588 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10588

namespace W113Vega13.C00.N10591
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10591
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10591.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1c3686866201e20,0x1001010111200,[.raw 2 0x1f7757f 6 0x13502012f02]⟩,⟨2,0x46650bd67e18c8e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0x29741afd36c288,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e02012f020704]⟩,⟨2,0x103e06c2c8ce600,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0x7484ab49c4873e,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0x1f35bea3213c3d4,0x1001000111002,[.raw 2 0x1f7f57f 8 0x13202012f020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10591.length) := [(0x5684cc417e67e64,3,3),(0x186ad4b9094ecb08,3,11),(0xa719955e23fd124,3,44),(0x247b32a5656ce3a,3,45),(0x497d13ae805c8047,4,46),(0x230c3b7ac82aa0,7,29),(0x6fe83387d05e9c8,7,44),(0x8503eff44bab834,11,13),(0x1048ed9ce6eaa28,11,15),(0x8e434d85fe86bc,11,32),(0x2676b5215e1b04,11,33),(0x62779240f0e90,11,38),(0x37f866280d67d24,11,49),(0x82e04aa42f2309c,11,52),(0x103f1fa76aa0235c,11,53),(0x88c9b08fbd2bc0,13,13),(0xeea0b509416038,13,30),(0xbc708a1f3b78de0,13,35),(0x1071f9311d57c,13,39),(0x4b5f0efad30ec7c,13,44),(0x373fdc26007e332,13,49),(0x3b7143261d9d4ee,13,52),(0xb0551d2b53cc8c,16,30),(0x313bc92078748,17,25),(0x466cf87b7c8810,18,35),(0xb57cc9e4031e9e0,19,35),(0x23ca38582deb4a0,22,35),(0xf435aa578deb3c,24,25),(0xf1315c8cb568e4,24,27),(0x4c1361c9a6c0068,24,34),(0x1fe81a6c13f6620,24,36),(0xe38350ddaa198,24,42),(0x4ed98c3266c3193,24,46),(0xb4ecc49d72ec74,25,29),(0xbf3bf259369010,25,32),(0x1fd008ec28eb69c,25,35),(0x260ad5881395e4c,25,46),(0x78cb8533e4c4ea,25,52),(0x55a0a684ef69076,25,53),(0x4b2b5789ecd5aa4,26,35),(0x4198e4dc839b234,26,36),(0x42f49aa0756850,26,46),(0x1c9e3e81f0e35e,27,42),(0x294ce9fb55a9e24,28,35),(0x27b3e7ab264990,28,36),(0x7f0c7ef07a850,29,29),(0x15d60471f961c,29,38),(0xcdf1772fe388,29,41),(0x65040c60c5d6ffb,29,46),(0x28c2ce961dd1ac,30,30),(0x65e704774a8c2e,30,44),(0x1b5bfd83266ab1c,30,46),(0x3159f4b68fbd4d2,30,49),(0x902cf74153c4fb0,31,36),(0x5c26aa7ad58cff0,31,48),(0x39209aa50eb0f84,31,52),(0x15d60471f961c,32,40),(0xd88eb7e3cba11fc,33,35),(0xf80350ee44eb9cc,33,36),(0x38711d7e7ce2704,34,46),(0x1360a9afb2a2b78,35,39),(0xeceb0bc314a7a6,35,40),(0x173a451b5bfa30c2,35,44),(0x151d038eb60b2a,36,39),(0x28b65208414a964,36,44),(0x22d68b16a42225ab,36,46),(0x2572b987e53aade,36,50),(0xf462d18fa21657,39,48),(0x2351396d3c2786,39,52),(0x97a969d81cbff5,39,53),(0x8ac5e3f199afe,40,48),(0x92508959eb1c5,40,52),(0x7d7d39007f4a34,40,53),(0xe9c1bc31502,42,42),(0x12766b6c2d2bb,42,51),(0x2be84bc6aa59d05,44,49),(0x2e48b1f701dd11e,44,52),(0xa80dcf6fa9b5916,44,53),(0x1ca63fa7fe93f1e,45,46),(0x27bfba1fe176ca8,46,49),(0x1afd9937cee9a446,48,50),(0x26938bb0d6f772f,49,49),(0x1a352f7ddb2d753,52,52)]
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
theorem conclusion : AffineWireTree.Solves t10591 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10591

namespace W113Vega13.C00.N10592
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10592
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10592.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1e4cadf3240,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0x506721a679,0x111201000011,[.raw 2 0x357dff5 10 0x1350209040130020704]⟩,⟨2,0x6a1a6c16be,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013502]⟩,⟨2,0x32ca6cd144,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x519588b56b,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x151d731381,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020130020b04]⟩,⟨2,0xdb631041ab,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0xb8e4bc60fd,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x2f9bbf04ae,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0x4e0ec7d2b1,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x289ff31014,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x458176b0a1,0x1001000111002,[.raw 2 0x1f7f57f 8 0x13202012f020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10592.length) := [(0x3f4c262df8,2,39),(0x1f82564d9a2,3,13),(0x65ef7401ee,3,16),(0x283ecda655c,3,25),(0x637764b9c8c,3,45),(0x95fe66772f9,3,49),(0x13ea7aabdf6,3,52),(0x31af3f2998,4,40),(0xa1f920f210f,4,46),(0x34ae29d2021,4,49),(0xc5257a78ad1,4,53),(0x248ba846886,7,20),(0x25dbe6853bc,7,22),(0x12331962742,7,28),(0x1c5b5cf04c8,7,32),(0x341ffe9acca,11,16),(0x69a474ba90,11,18),(0x34afcfab32,11,19),(0x40b4909a6c,11,25),(0x1d062bbd1e8,11,32),(0x13ccaf37d9a,11,33),(0x5735c21c652,11,52),(0x54724703f4,13,13),(0xc67969632,13,29),(0x52fc7df86a,13,30),(0x380dcb1ee2,13,32),(0x5b3e4474d82,13,35),(0x1c84168048d,13,44),(0x1405c0626b3,13,49),(0x9299d4bd87,13,52),(0x635e7e5330,14,14),(0x34bc8a4664,14,30),(0xc63cf36a7b,15,44),(0xa6ccc855c2,16,33),(0x96c5ddae3f,17,52),(0x9e544465c2,18,35),(0x4c4719adbe,23,35),(0x15fb8e4891a,24,24),(0xee0fd337e6,24,30),(0x191fc7c49,24,39),(0x4c2c49de951,24,46),(0xc0502da6e8,24,48),(0x4f2a2232e1,24,51),(0x47720fb117a,24,53),(0xf324fd31f8,25,29),(0x2eb7a1d658,25,32),(0x1776bee475e,25,44),(0x34bc8a4664,26,30),(0x91da71c499a,26,35),(0x17f7ef3931a,26,48),(0xeec43384d5,26,52),(0xa0ce434cf2,27,27),(0xb63091b658,27,35),(0x79f91eecf9,28,52),(0xcd290bb9a8,29,35),(0x1c9b0ac29ef,29,52),(0x252a617acf0,29,53),(0xfd41f48ada,30,32),(0x16c2dba791d,30,44),(0x8b24a5fb3,31,39),(0x15722db5333,31,44),(0x171f6507d73,31,48),(0x2aedfb14aa,31,52),(0x1a691d2ea4,32,44),(0x891fcf320a,32,45),(0x3980f2a3a46,32,46),(0x283f1aca3ec,32,53),(0x39a0c37bfb4,33,35),(0x250944d0fe9,33,53),(0x107d7503e64,35,39),(0xbe1f96fc8d,35,40),(0x3dc6b91222,35,41),(0x49a78d6a4e,39,52),(0x4206c8f49a,44,44),(0x222e7838dc9,44,48),(0x271fbafe267,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10592 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10592

namespace W113Vega13.C00.N10595
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10595
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10595.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xa0e7dcab0880674,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x632be014470cf88,0x2000100111100,[.raw 2 0x3fdf55f 10 0x1300201350134012b06]⟩,⟨2,0x1e1f26c94bdc988,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13502013402]⟩,⟨2,0x20bebf07df9a58,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13602013402]⟩,⟨2,0xb987febfc43d12,0x1001001210011,[.raw 2 0x1f7ddf5 28 0x5f354b334b324b3003276e2310201e1d4c1910160813028917013402]⟩,⟨2,0x1edd2150b8b632a,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201340130012b06]⟩,⟨2,0x65f7e58562cfc26,0x2111011000011,[.raw 2 0x3575ff5 10 0x1350134012b06013002]⟩,⟨2,0x6cc41b43d3a0ce,0x210110101100,[.raw 2 0x3dd775f 6 0x13402013502]⟩,⟨2,0x307c4e16f401b20,0x110120101100,[.raw 2 0x35df75f 6 0x13402013602]⟩,⟨2,0x3a5fb517b2a8df4,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10595.length) := [(0x18528b748a7107b0,1,14),(0x2429e9c85cd9c68,2,27),(0x185b5e743a7b4780,3,25),(0x1558de341955cf00,3,34),(0x11d1c59854c3fbc8,3,36),(0x3cbdc3033126abaa,3,46),(0x135d957bf9658c6,4,39),(0x3b312324ef364e,4,42),(0x92dd52c2dbd41212,4,50),(0x146d8dd29acffcde,4,51),(0xcedfe4cacc2003c,4,53),(0x545eb171d6f2894,13,31),(0x23dcc9685c67a14,13,53),(0x3b0e515c743c7d8,14,14),(0x26c73127f51921c,14,29),(0x301b50b06a8820,14,31),(0xcc651adef4f468,14,53),(0x770236ec4b7eae4,14,54),(0x4ed1a01ba77b380,16,52),(0x3b6caa8bc1c700c,24,25),(0xdfae861caf3f30,24,29),(0x349bda687739a8c,24,30),(0x139ebd214db9bbc,24,31),(0x1131e3a1d42782a0,24,34),(0x1883da9759993d58,24,36),(0x107c915e2419bf72,24,46),(0x8385a2052a1025e,24,50),(0xec258966dc8f230,24,51),(0x59c4ce7a31c04d4,25,29),(0x60817e264c77cb8,25,35),(0x1064c91735a60bc8,26,36),(0x7c87e8bb16bd98,26,39),(0x48831ff92b594,26,42),(0x1f7690d23f69b08,26,51),(0x2865b6b834054ac,27,27),(0x1578541d6d9498c,29,32),(0x13f23748e8c72838,29,36),(0xc1299e55c9d39c,29,38),(0x4ce73f5984c3a5e,29,48),(0xca2745d70b77096,29,51),(0x1102770df9993806,29,53),(0x12a745a32ec433a,29,54),(0x26ea78ba771b3f8,30,32),(0x1134bb2764c41cc4,30,35),(0x1b1b40ccb0a4954,31,32),(0xa50648721111040,31,35),(0x7f08664d5625cba,32,44),(0x12527d559e39f6c2,32,52),(0x10c809655d8d3be2,32,53),(0xcce0138df27355a,32,54),(0xd2998f1c80876fc,33,36),(0x2cd78bcc9d32146,35,39),(0x325e30c9b761dad6,35,44),(0x8f7bcca3de95d15c,35,45),(0x3a4580ccdcdd6a7c,35,46),(0x2a8049ae29e5ba66,35,53),(0x49ceb9cafa41b314,35,54),(0x145e1c62a53b5e34,36,44),(0x958f936902fc7,38,44),(0x1c6bb13038ed903,39,54),(0xecb6bda14abc410,44,44),(0xee4820fffac7dec,44,48),(0xf339728d686a4ce,44,49),(0x35da663912d32c70,44,52),(0x4a5a6e724788371e,44,54),(0x5d828e4ebed1d05,46,52),(0x12ddfb7e4cead6e6,48,52),(0x8a8d0b3e2d56548,48,53),(0x8b90081d81a518c,49,52),(0x12cb57ab50979402,50,52),(0xf339728d686a4ce,50,53),(0x3b9bdc042f79d619,50,54),(0x2abc895c2950e2e,51,53),(0x3838dcded1af926,51,54),(0x6828becedcdff20,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x57c54fb5473d3c4,![0,0,3,-4,-1,0,-1,0,0,1,1,-1,0]),(0x1f831465bedbb48,![2,2,2,2,-1,-3,-4,-3,-1,-2,0,3,4]),(0x8496ba46bb3a214,![1,1,-2,-1,0,0,2,-1,-2,-1,4,3,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t10595 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10595

namespace W113Vega13.C00.N10597
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10597
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10597.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1f674768a,0x2000100111100,[.raw 2 0x3fdf55f 10 0x1300201350134012b06]⟩,⟨2,0xcfadd744,0x1021011010011,[.raw 2 0x1f75df5 17 0x533052c022002190218040d0a0d013602]⟩,⟨2,0xb7fce32,0x1201011010011,[.raw 2 0x1f75df5 8 0x135020704013602]⟩,⟨2,0xf9a3c750,0x2000110101100,[.raw 2 0x3fd775f 31 0x1370219363235193319321e30052c01270a230a200c1d0816020e280d691b]⟩,⟨2,0x195910554,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x180cb889c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x55f73734,0x2111001000011,[.raw 2 0x357dff5 12 0x1360135012b060137020404]⟩,⟨2,0x799030e4,0x2111011000011,[.raw 2 0x3575ff5 10 0x1350134012b06013002]⟩,⟨2,0x32e596,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x39df532,0x1001000111002,[.raw 2 0x1f7f57f 8 0x13202012f020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10597.length) := [(0x18135bb168,1,2),(0x7c280cbd0,1,32),(0x6181dbb54,2,29),(0x6f1e278d4,2,30),(0x68b5ad34,2,39),(0x276c79c8c,3,13),(0xf083bd2bc,3,25),(0x5eb025ee,3,48),(0x17717502,4,39),(0x17b18995b8,4,50),(0x20b8c6204,4,54),(0x41c112fae,4,55),(0x7494d72e0,7,29),(0x3733866e,7,39),(0x3733866e,7,40),(0xb4eb4d526,7,44),(0x45b3c2bc,7,46),(0x5b645cdb8,11,32),(0x6e4af200,13,31),(0x284d560,13,32),(0x595f3864,13,33),(0xc4722d820,13,35),(0x4bd762890,13,44),(0x4ae86ec16,13,53),(0x77f252a0,14,14),(0x542a55bc,14,29),(0xa1a059fc,14,33),(0x4fa697e,14,44),(0x1d583a648,24,25),(0x303a047f4,24,29),(0x355e80a4,24,31),(0xe5d4274,24,39),(0x9d4e10e,24,46),(0x1671b7d54,24,50),(0xea85a0da,24,51),(0xe090cdde,24,53),(0xd07503e8,24,54),(0x6b6a6dd8c,24,55),(0x1e05a9dbc,25,29),(0x88e481ee4,25,35),(0x68b5ad34,25,44),(0x59c670ba,25,53),(0x446916abe,26,44),(0x44b8bd43c,26,53),(0x3de6e623e,26,54),(0x3de78b400,26,55),(0x1c939d31c,29,32),(0x3a4a6b970,29,51),(0x3a4a6b970,29,53),(0x413918400,30,35),(0xeef3c7a,31,44),(0x3a5af8720,31,54),(0x1352b9c5c,32,34),(0x2df3f5674,32,44),(0xccbc461c,32,45),(0x306935f40,32,46),(0x314841fcc,32,49),(0x916d916,32,53),(0xa32b289a,33,48),(0x22f11ba80,33,55),(0x1f4bb7ae,35,38),(0x8e024ae6,35,39),(0x2994d188,35,40),(0x13ff9ca42e,35,45),(0x653283c6,35,46),(0x18e40f76,43,53),(0xc7207bb,51,53),(0x25561731,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x23e382ea7c,![0,0,1,-1,0,0,0,0,0,0,0,0,0])]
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
theorem conclusion : AffineWireTree.Solves t10597 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10597

namespace W113Vega13.C00.N10598
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10598
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10598.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x94157840dc74,0x2000100111100,[.raw 2 0x3fdf55f 10 0x1300201350134012b06]⟩,⟨2,0x3553fb676e7c,0x2101001010011,[.raw 2 0x377ddf5 10 0x1350201340130012b06]⟩,⟨2,0x4fd1fb0ead8c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x130020137020704]⟩,⟨2,0x30f2bd9a0aea,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13502013402]⟩,⟨2,0xa4f488862ad6,0x2111011000011,[.raw 2 0x3575ff5 10 0x1350134012b06013002]⟩,⟨2,0x80f8f68da448,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩,⟨2,0x8f01eb0a7a6,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0x2e2b98496c74,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x8d6ac5501f64,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x2d416f6885a4,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0x5b9832a6164,0x111011020011,[.raw 2 0x3575ff5 8 0x137020704013002]⟩,⟨2,0x7abda0504df0,0x1001000111002,[.raw 2 0x1f7f57f 8 0x13202012f020704]⟩,⟨2,0x33684eb1be20,0x121001010011,[.raw 2 0x377ddf5 10 0x1370201340130012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10598.length) := [(0xa58f5368d6b0,1,14),(0xdbf67ef31ba4,1,24),(0x14b1ea6d1ad60,1,32),(0x225e83d5fc51a,1,51),(0x9fe6416049728,3,3),(0x39ac435b6ae6c,3,25),(0x151aa8204f2c0,3,30),(0x401fbf2bfb226,3,46),(0x4ea1095927798,3,49),(0x368bf8fd2a4d2,4,50),(0x1051837a62b664,4,54),(0x147a5c7be2ca,7,40),(0xa0c72c3edadc2,7,44),(0x911633bbaf528,7,50),(0x42ef54112f78c,7,54),(0x5078f9a04120,13,13),(0x1f235568ab6c,13,31),(0x36882a4382e2,13,44),(0x1ec11c8bcdf8,14,14),(0x1b80fcb6f66c,14,26),(0x2eda3e0ab6c,14,48),(0x63f8118a009e,14,53),(0xbd5786923b78,15,31),(0xdb4c50548300,16,48),(0xc220d2667a0,17,53),(0xb33742840bc0,22,35),(0xaf9e165f9e08,24,24),(0x23b7603840548,24,25),(0x9b4d5ae68c60,24,27),(0x2af94f378f18,24,29),(0x13290ec818e80,24,36),(0x1682582474148,24,46),(0x1f12fbfab78e0,24,51),(0x1c1358ba70ca,24,53),(0xb477c153715c,24,54),(0xd1f0596b1b70,25,25),(0x8a440f400b3c,25,30),(0xb352f2faf0b0,25,31),(0x3bed0fb99c3a,25,46),(0x1c7a56599a9e8,25,50),(0x2d976cd22e910,25,55),(0x69f5541a230,26,39),(0x36ebd106c91e,26,51),(0x22d561217e750,26,53),(0x10e89542f9166,26,54),(0x1cd621adb5736,27,51),(0xfd79d7737c4,29,32),(0xa09d17fdde00,29,53),(0x25bd392433a0,29,55),(0x3f03771b90f4,31,34),(0x505b314bea38,31,44),(0x3158a464c3cc,31,46),(0x6df4716cf920,32,36),(0xf25b13fd49c,32,44),(0x627167b21dae,32,46),(0x12cac8564cf30,32,53),(0x69a243af3a76,32,54),(0x6727eac05264,33,36),(0x51dc3a159724,35,39),(0x2f0cf9ae9692,35,40),(0x6e0cffec826b0,35,44),(0x2de3b5d3561e0,35,50),(0xaff8658f495,39,53),(0x816af2bdf90,39,55),(0x4669c9e15e0a,40,55),(0x582c9bdd7613,43,55),(0x1c3c48ba5ac3e,44,44),(0x3612e9c76d1dd,44,48),(0x35ad3a4829dd7,45,48),(0x5ac994c7c5b09,48,50),(0x8581a4e09614,49,55),(0x12c09db0d1a08,51,51),(0x25813b61a3410,51,53),(0x1b901c9b2b09e,51,55),(0x1e489f5144fc8,53,53),(0x1585d68b14279,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t10598 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10598

namespace W113Vega13.C00.N10602
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10602
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10602.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x5862a6717723462760419ca,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0xc2b9d92469ea8c2e3d292e0,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0x2845913f2561a2ab61ec8b4,0x1001000111002,[.raw 2 0x1f7f57f 8 0x13202012f020704]⟩,⟨2,0x4524180eb5e47286a288ed0,0x1001010111200,[.raw 2 0x1f7757f 6 0x13802012f02]⟩,⟨2,0x99eaec716d1d87bcd95dda,0x2100100111100,[.raw 2 0x37df55f 8 0x130020b04012b02]⟩,⟨2,0x13880bf17659efb09402f6a,0x1001000211001,[.raw 2 0x1f7fd7d 27 0x132021437193614350a341423081e0c1d081b04190210060d2d17]⟩,⟨2,0x1003493d6fd7be69147b756,0x1001001210011,[.raw 2 0x1f7ddf5 29 0x5381437143614332d32012714230421101d1219020e020d4119013402]⟩,⟨2,0x176c038e1e6ed3643917e0e,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0x290f2540b05712ed5810a74,0x10110201100,[.raw 2 0x3dd7f5f 30 0x13502463732364b3201275a230a1f301d141908130812120e3c0b018c19]⟩,⟨2,0xbf059b2da9c4d8571bf432,0x110110201100,[.raw 2 0x35d7f5f 29 0x1340205381437143614332d32012714230421101d1219020e020d4119]⟩,⟨2,0x313b51020687a5353441c92,0x1121001010011,[.raw 2 0x177ddf5 21 0x53705360532052c0220041d020e020d0a11013502]⟩,⟨2,0x39248a86aabeec44e5e5972,0x110101000211,[.raw 2 0x35ddff5 6 0x12f02013802]⟩,⟨2,0x3a8cb957cb8e04989f5064,0x1101010111002,[.raw 2 0x177757f 8 0x12d020b04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10602.length) := [(0xf3b9190f1b03434f3247974,3,25),(0x562f2c3971edd38abedaea,3,40),(0x13d25a0900e4b2c358eea64,3,41),(0x4596573f0c51879c3bec70,11,38),(0xa5d311cb9974d1e33cfc5c,13,13),(0x16ac57d2fea69511a7ff3bc,13,31),(0x1afd58f2873a832cf6561370,13,35),(0x6bf13e2edd95f13226eebc,13,39),(0x808c6bce26831ad295b9ca8,13,44),(0x3a33c9836be06af6e89cbfc,13,55),(0x4980e5b6915028224127f28,14,14),(0x397c8d1f38aaa59ad3ddd2,15,44),(0x22c266261fff916849aa70c,16,33),(0x5ad107c66de184f9c149e1a,16,48),(0x13ff5185a0c6695bac69b96,16,51),(0x36022952ea8e0a0b9312ec8,17,29),(0x58ae11ba22b03efb2de440,18,32),(0x7b700ae8d65c156fa9bc30,18,33),(0x2c105626ff7bb8b9a6b488c,18,48),(0x29499a1cb60723dab6fd66a,18,51),(0x466b0c98a5862e30883ee9a,18,54),(0x945e1c641f2c0e16479f0fe,18,55),(0x1765d6f3ad3ae8cf4f22fec,19,33),(0xa6aca78ce4d5f4e736eed4,21,44),(0x13462caa98ac7fe41ddecaa,22,44),(0x74080bcc638b2702166748,24,24),(0xa03c0c7eae70017b4d4ef20,24,34),(0xb8d87bfaf696f9d0cdd68,24,42),(0xf4862949a7d7d7d757e0ee2,24,46),(0x277cb58731e53684def3f48,24,50),(0x45eac101179e2e97afaa686,24,54),(0x332a12d97e3578f2cf5057c,25,25),(0x20fa57c676e7bcd4f175e98,25,28),(0x2d023c07eb839db9eee44bc,25,29),(0x34916e7c8f243c2c8493318,25,33),(0xd819a67ed6307fae0ce9be,25,39),(0xc3c3526a62e77d745f7a46a,25,50),(0x138e11882007fe7e3b313e0c,26,50),(0x76e170f2d88ecfa810ceda,26,55),(0x2b4e3136ca9a6bf86b59374,27,27),(0x69e254e4b589a26978d3380,27,34),(0xd067c7663cd10292feee48c,27,54),(0x72bcbcc7ba2fe685524438e,28,55),(0x5818317dab417ec3496e874,29,29),(0xe44c45de2da7801ef5e454,29,38),(0x8bc7e66a963aaeca5c1c54,29,41),(0x16e5ad3198921103905486,29,42),(0x7e524dc8284d2bd92e1edf4,29,54),(0x1550c59bd39c64dae5aba84,30,49),(0x70fcc8c649e9577a08f107c,31,32),(0x2925c5ab1255a6ec81a22,32,39),(0x702f5a6dcb18b1db47edb4,32,40),(0xdda12db4ec850da34a50310,32,46),(0x106712acac81e50af0cc71cc,33,44),(0x36c92fec614f089aa77c1f2,33,46),(0x3d62d0706b02f73ffcfe5c4,33,49),(0x516f018478d53504403e8c4,33,50),(0x82b57262d932198360ad1c2,33,54),(0x55a80af5a2ea26ae28cb722,33,55),(0x1bbe33c85e2c0d966742f2a,35,39),(0x18a718d65dfbc9d8f1e4bdc,35,40),(0xdb7b958e4fae80ddc1223,38,44),(0x1c1387e0be79174aa09a188,38,50),(0x6e6dee480a1b2746d5e198,39,51),(0x1f0e45a08303263fc08e863,39,53),(0x5150a7c669043881766c2c,39,54),(0x1d09fcebf85934bf8c5d51b,39,55),(0x24f6de6f2764e9108ce7c8b,39,56),(0xaa0ae10b186b15bdded2a6,40,44),(0x19b27aab4e84f927f2fc43,40,53),(0x1bfb9d1e630458dd2b58fe3,41,50),(0x2183e14d30f72e97699b188,41,56),(0x3df8a7eb6ba6dea3952faa,42,54),(0x10de671436d1cc2b37ba8b3b,46,48),(0x99d95ea2dc2a003c92bb13a,49,49),(0x7c7dc2e3a21a8dd285cf281,51,54),(0x5d74b1191781d68229fa6a6,52,53),(0xd8309a46d6419a38d098b2a,53,53),(0x4b5e908f5af0ecd63132578,55,55)]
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
theorem conclusion : AffineWireTree.Solves t10602 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10602

namespace W113Vega13.C00.N10603
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10603
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10603.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x520cd174772,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013802]⟩,⟨2,0xfafb2a5e76,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0xa2c8a51d8a1,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0x1804ba80742,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x1a6498feacb,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x2c1a350f9f8,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0x6183595544f,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x3956d91786d,0x20110101100,[.raw 2 0x3fd775f 21 0x13502053705360532052c0220041d020e020d0a11]⟩,⟨2,0x1f21fe10533,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0x1a350df89ec,0x1121001010011,[.raw 2 0x177ddf5 21 0x53705360532052c0220041d020e020d0a11013502]⟩,⟨2,0x8f2938b806,0x1001000111002,[.raw 2 0x1f7f57f 8 0x13202012f020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10603.length) := [(0x3ff4606a060,2,39),(0x2e6ec83504a2,3,25),(0xb8a3c96856c,3,33),(0x60194f3124a,3,38),(0xa0b8a9e3992,3,44),(0x2976df547476,3,48),(0x211c9ea983e7,3,55),(0x69a79491bea,4,29),(0x2a80a663307,4,39),(0xb906190158,4,40),(0xc2365966bdc,9,25),(0x6f0e65194aa,11,32),(0x752ff6a3bf6,11,33),(0x4325fb64d52,13,13),(0x46cc682d20,13,25),(0x4327df8a6c,13,29),(0x1f5357cc55,13,39),(0x93a08048422,13,44),(0x545509b038f,13,46),(0xe4b7a83ea59,13,50),(0x35130961dcc,14,14),(0x14acf308cfa,14,25),(0x4181040bf2e,14,31),(0xd5247be14f4,14,35),(0x49d04024211,14,55),(0x3f5e29ebab6,15,35),(0xb0ac8d411a,19,32),(0x140cb8c13ed6,22,35),(0x4bb312caf42,24,32),(0xf360d5e6aad,24,46),(0xbd2b9392190,24,50),(0x7c9da5cb88f,24,52),(0xa8fbb9e2acd,24,53),(0xa03b6677c0d,24,54),(0x46b17991836,24,56),(0x65c6da9589c,25,29),(0x11f2e24690b0,25,35),(0x276960f689c,26,31),(0x3f3259f87da,26,35),(0x66b96f223af,26,44),(0x92d373010c0,26,50),(0x7f8942df7d7,26,52),(0xc1e04a61d13,26,54),(0x7c14a8bca5a,26,55),(0xd6fbe6ab36,27,32),(0x10f5e6abe3d8,30,35),(0xc1b662b740,31,31),(0x1d3b5061a15e,31,35),(0x77be42dfa5c,31,44),(0xe8bbc367d73,31,53),(0x11cc40762d,32,39),(0x12767bdbbd,32,40),(0x727e5d367b,32,41),(0x3dc6ef0466b,32,44),(0x15b4cd75b56,32,45),(0x87fc4df947b,32,46),(0x2366eadac9,32,52),(0x23551564d06,33,44),(0x97eb0754486,33,49),(0xc57bf2b5917,33,50),(0xa03b6677c0d,33,55),(0x1f2c14c1ccb2,33,56),(0x38d32e10470,35,40),(0x146237d7916b,35,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t10603 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10603

namespace W113Vega13.C00.N10606
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10606
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10606.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2aad7a8ead2d9ad81c926,0x1000210111100,[.raw 2 0x1ff755f 12 0x1300207040137020b020106]⟩,⟨2,0xe4398a4f86160d9f67b52,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0x13fc86879868ad3d01468,0x1002010111100,[.raw 2 0x1ff755f 10 0x139020137020b020106]⟩,⟨2,0x88d2c2d1c42bd5047566e,0x1001010111200,[.raw 2 0x1f7757f 6 0x13902012f02]⟩,⟨2,0x4831e4d0349e23718049e,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0x28f295915c6cfbdb926e6,0x1001000111002,[.raw 2 0x1f7f57f 8 0x13202012f020704]⟩,⟨2,0x61d3bf1329df891cf72e0,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x25e555ad404ceb4c81aba,0x1100210111100,[.raw 2 0x17f755f 12 0x130020b0207060137020104]⟩,⟨2,0x611d95b31f4dfcae482c4,0x10110201100,[.raw 2 0x3dd7f5f 29 0x135020a360f3214230221041d061902130211020e020d320b1e012319]⟩,⟨2,0x4a91bfe63b0cd65ec1bce,0x1001001210011,[.raw 2 0x1f7ddf5 32 0x193846360a335f320127502310211c1d26190413060e0a0d5a0101af1b013402]⟩,⟨2,0x6ff3650dc3a87ce126a8,0x111211000011,[.raw 2 0x3575ff5 12 0x137020b0207020108013002]⟩,⟨2,0x27b1b23eaf87a46a667b8,0x112101000011,[.raw 2 0x35ddff5 10 0x137020b020106013902]⟩,⟨2,0xd4cdc89973b3c5e860,0x1100210111110,[.raw 2 0x17f7557 10 0x1380224020b06013702]⟩,⟨2,0x3b67dd935d79c21a79238,0x110101000211,[.raw 2 0x35ddff5 6 0x12f02013902]⟩,⟨2,0xbb9d435208f1cda0b2cc,0x1101000111002,[.raw 2 0x177f57f 10 0x132020b040133020704]⟩,⟨2,0x18cc8abd815177b1901aa,0x1101200111000,[.raw 2 0x177f57f 10 0x12e020b040133020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10606.length) := [(0xb37557f6aadd06f912c28,1,18),(0x23792ea2770a58a31a460,3,33),(0x16f4dde00c046c481396e,4,39),(0x293d9628cd627d5a1f086,7,39),(0xffd1450c10eaca765aac8,11,17),(0x7f63336e2ed7a4d2b81cc,13,30),(0x2d891635c4b136aa5f6d4,13,32),(0x192969aa49906a2bb650ec,13,35),(0x142367654671e6c3383630,13,44),(0xbf1f894025891f0a88696,13,49),(0x30a8560e401f28b9ebe50,13,50),(0x46f1d6807be6c5bdafd14,14,14),(0xae9ec335f99a7c93abe0,14,27),(0x32c8ca8b8f0ba289ca294,14,31),(0xfff2df11d42a08002f6c6,15,44),(0x2c94f0634b7a667e8f592,15,46),(0xe149548cc11c10432a99e,15,50),(0x10f52db052d8be11bc3c8,16,31),(0x42601e149429eee632304,16,32),(0x51b39772a94921b584ba8,16,33),(0xfa833325877821a3fbe46,16,48),(0x8ba0d0829cabe80e5514,17,25),(0x34d8526f816ae72e0d4,17,36),(0xcd84598136273fbe9c8f0,18,48),(0x2a52db1fa534127474cac,22,44),(0x1217b831432f010eb4578,24,24),(0xeb1a0b87eca2ee253c8fc,24,34),(0x1c9eb74e7bae6875956a5a,24,46),(0xfc11d9a2d1d6cfd7a08e,24,53),(0x46a4783c9319eac97c6e,24,54),(0xa61156ffe9b2e0cb9c39a,24,55),(0x70376d88e86cdfa8076b8,25,25),(0x229ea5b27066a9f6d3d28,25,29),(0x2b0464020d6655864c2b4,25,32),(0xbde428f10d66c289ef7c4,25,33),(0x18b66ae86cb1956f742ce,25,39),(0x3df7b37e273fc061a698d0,25,50),(0x941ef254659435c70df34,25,56),(0x772f456df6fdfe4b75a6,26,39),(0x5c968a984a4836fa2e282,26,44),(0xabd5924ac37cef6451160,26,50),(0x9ee7ed70a8ee484442c8,27,27),(0x235b3394a1d3072938efb4,27,35),(0x137b811199e3521d1ede04,27,54),(0x1bf6cc7ed371f45d5de5e,27,55),(0xcea975361f9241f041344,29,29),(0x19dbd97ebdd0e991d0b8,29,40),(0x7f3f7ab7288b073c384a4,29,54),(0x391e4b1a2300a0d4cad6e,29,55),(0xa5de662d73ad6b73fc64c,30,33),(0x39b797a16de79171d8f5c,31,33),(0x5e9912a576f8378bfdb9c,31,35),(0x2bd82ba38ace9bdac381e,31,54),(0x5522548f311e3924bc4e6,32,44),(0x1f71a9e8c1ba348b6e2184,32,46),(0x7a8843a9e69cd97ef9a62,32,49),(0x8e6874579ac9e75f82140,33,44),(0x9348743dd8cf82a099396,33,49),(0x240a0e37fde4231ce58f86,33,50),(0x11d64db2221e4cc920f628,33,54),(0x713c164bcc93a11a994a,34,38),(0x3d4f5ae651f70c93f4ad4,35,39),(0x48405e9c6be96a00ddd88,35,40),(0x588499be1aaa60ebfc3a,39,48),(0xeb3bc50658c2f5cd299b,39,53),(0x91a9c839187ad4f981e4,39,56),(0xa0c1ad5fd6900def3161,39,57),(0x208d587f8394992ca308,41,55),(0x1b1f6f395699a7fd88728,41,57),(0x304a70fc1215cde7026d8,44,53),(0x724c5f0ef86d7ebb622ab,46,48),(0x12982481646dccfaf45b2f,49,49),(0x12c22a2366fa60f4b2ba91,50,56),(0xe6c37226357801c647591,51,54),(0x25431ad7a7612a198974f1,53,53),(0x8fe0f6aa4cfebbcbd71a1,53,55)]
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
theorem conclusion : AffineWireTree.Solves t10606 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10606

namespace W113Vega13.C00.N10607
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10607
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10607.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x338874f9cf38,0x2000100111100,[.raw 2 0x3fdf55f 35 0x130027d396437643602932c032807276423141f4619640e01820d05ee0b640706a01b]⟩,⟨2,0x9c48ff8e794,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013902]⟩,⟨2,0x1f890d406d6,0x1001010111120,[.raw 2 0x1f7755f 6 0x13802013902]⟩,⟨2,0xb0cb6eb08d4,0x2111011000011,[.raw 2 0x3575ff5 35 0x7d396437643602932c032807276423141f4619640e01820d05ee0b640706a01b013002]⟩,⟨2,0xe759a48ff08,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x66b8d33442a,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x94a0adbbd4,0x110101000021,[.raw 2 0x35ddffd 6 0x13902013802]⟩,⟨2,0x17b30ec6e1b0,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x2e64a22c36e,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0x90d24d73d6,0x1001000111002,[.raw 2 0x1f7f57f 8 0x13202012f020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10607.length) := [(0x9e74e64370c,2,39),(0xe566c27bc460,3,13),(0x18703f1a9074,3,17),(0x5088f6102744,3,25),(0x12e70e19bd30,3,31),(0x2f7cd870222,3,38),(0x1915100564f1c,3,48),(0xc48c3aa85e4a,3,56),(0x37c1278b63dc,4,16),(0x8bb5cbca8c,4,29),(0x135f27e727444,4,46),(0x1a4d7bc6f3ddc,4,57),(0x15074b890000,7,20),(0x316b39511e60,7,22),(0x2a4fb97f16a,7,38),(0x384cad1091ea,7,53),(0x1509d47c6b8e,7,55),(0x18703f1a9074,11,14),(0x11a871d174fc,11,26),(0x6c7cd491b78,11,33),(0xea4f8f8ee08,13,13),(0x5289815d6f8,13,25),(0x6b2d2f49a1c,13,29),(0xabeae6fe9674,13,35),(0x18703f1a9074,13,44),(0x69297c3b506,13,50),(0x3a7447cc7c2,13,56),(0xb74a78dae4c,14,14),(0x3a7ec2d8a10,14,35),(0xa1890667e9a,14,54),(0x34aba61b2fc,16,33),(0x262cf6e115b0,16,35),(0x44ad97f1a34,18,32),(0x2a18b0ec0570,22,35),(0x1275675a42d8,24,24),(0xc1b7fab3c58,24,30),(0x41e6da925d4e,24,46),(0xad2633501e8,24,52),(0x214478034af2,24,53),(0xc6ffc73882c,24,54),(0x15c241532cee,24,57),(0x16196dd611a8,25,29),(0x7f8e6c07088,25,32),(0x13dc4f3e82a0,25,35),(0x4352a7f48b6,25,50),(0x4352a7f48b6,25,56),(0x1d025f0aa4,26,30),(0xc9d53c77415c,26,35),(0x188d4f4a8b1c,26,54),(0xa4b975f0568,29,32),(0xfc28d919a4c,31,31),(0x55c0de9e2754,31,35),(0x3de4c16dd6,31,38),(0x24a85ea7d8ae,31,44),(0x92a735e5c3a,31,48),(0xe59fe6fb498,31,50),(0x111ca1501ca,32,39),(0x215a3ebe4fc,32,40),(0x1e6e6d50704,32,44),(0x1a3ebd9a40aa,32,46),(0xbf2a891dd62,32,57),(0x189709d1a610,33,35),(0x25ce16408ff8,33,52),(0x4dd7438efb12,33,57),(0xfae0e5a7816,35,39),(0xcdc2359f96e,35,40),(0x46dd0538a4b8,45,49),(0xc65362db0ca,48,50),(0xc65362db0ca,48,56),(0x141cc7ea3943,49,50),(0x5af9cd22ddfb,49,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10607 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10607

namespace W113Vega13.C00.N10608
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10608.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x197f62ac8,0x1001010111102,[.raw 2 0x1f7755f 19 0x538052d0220041a0218020e0a0d0138020104]⟩,⟨2,0xd74218050,0x2000100111100,[.raw 2 0x3fdf55f 35 0x1300204f13806b92c0c29212701c823501f01fa195012039a0e02f20d09e20b14f317]⟩,⟨2,0x234c6e20c,0x1001010111112,[.raw 2 0x1f77557 20 0x12a012901280127012614215a1a01af0f013802]⟩,⟨2,0x656a264fb,0x110201000011,[.raw 2 0x35fdff5 24 0x138020104012a01290128012701261421141a461801af11]⟩,⟨2,0x3466a19c9,0x110101000012,[.raw 2 0x35ddff7 19 0x1380201040538052d0220041a0218020e0a0d]⟩,⟨2,0x1df4ff03e,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x1e65e866a,0x2111011000011,[.raw 2 0x3575ff5 35 0x4f13806b92c0c29212701c823501f01fa195012039a0e02f20d09e20b14f317013002]⟩,⟨2,0xe49c8530,0x1001000111002,[.raw 2 0x1f7f57f 8 0x13202012f020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10608.length) := [(0x73bc91fc,2,39),(0x10cf5458,2,56),(0x3602c45f9e,3,13),(0x97fd8a012,3,25),(0x378e51b560,3,26),(0x147d0ca21a,3,31),(0x238cfae9c,3,38),(0x5ce1b507eb,3,48),(0x97fd8a012,4,16),(0x12ffb14024,4,29),(0xe3f1bd44,4,39),(0x15ae796bc,4,40),(0x158e3fa4,4,41),(0x4168f41970,4,46),(0x175e3640b9,4,56),(0x91bb6c32,7,38),(0x2f7f3b205a,7,44),(0x48461e120,13,13),(0xc37235378,13,35),(0xdcd02802,13,46),(0x8c8903ac8,13,50),(0x3a17a6472,14,14),(0x4271fb32a,14,31),(0x24655e57a2,14,35),(0x59f14a08,14,39),(0x4bfec5009,14,54),(0x1e65e866a,16,32),(0x1e65e866a,16,33),(0x19f6c0ebc,23,32),(0xb5e608e52,24,24),(0x293176ef8,24,30),(0x457bd20,24,38),(0x7263cb57,24,39),(0x48877625d,24,46),(0x4bfec5009,24,54),(0x1e33b0cc13,24,56),(0x3ccbd0cd4,25,29),(0x22d50fe18,25,32),(0x2fad2441e,26,30),(0x3816721e12,26,35),(0x34afbf65,26,39),(0x97fd8a012,26,48),(0x4bfec5009,26,54),(0x1930a7640,30,32),(0x706ab3076,31,32),(0x255a8abe0,31,35),(0x894d2e39,32,39),(0x148f427b,32,40),(0x5f1420d5,32,41),(0x15a5cde37f,32,46),(0x36f4cfd39,32,56),(0xc65b2711a,33,35),(0x115823ab31,33,56),(0x2b30e10f3,35,38),(0x117d62d29,35,39),(0x39cae0c31,35,40),(0x5fd0b5e5,35,41)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10608 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10608

namespace W113Vega13.C00.N10611
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10611
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10611.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x54613e04e913f984924,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0x2d63d0e7ad43b2cb484,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12e02053814240220041b0219020e0f0d]⟩,⟨2,0x61b6d43e06af473034a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0xf617fede67cd5b192c2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0x1218264c702badd3514,0x2100100111100,[.raw 2 0x37df55f 8 0x130020b04012b02]⟩,⟨2,0x682386883e9c3dfb042,0x110211000111,[.raw 2 0x35f5fd5 17 0x53814240220041b0219020e0f0d012e02]⟩,⟨2,0x19ad403862562be278e,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020130020b04]⟩,⟨2,0x5cddb1cadeaa7dfbe9c,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0x91ecf38b5eb2a23654,0x110010002111,[.raw 2 0x35f7fd5 8 0x13802012e020604]⟩,⟨2,0x5d181cab023d54c3bd8,0x110110002110,[.raw 2 0x35d7fd7 8 0x137020132020604]⟩,⟨2,0xd74c04abd6a00f1f04,0x1001001112001,[.raw 2 0x1f7d5fd 8 0x132020604013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10611.length) := [(0x296fd8dbc5827b13b8,6,40),(0x16a11c683d33a2f1c30,13,13),(0x308ff83e0904698499ec,13,35),(0x9860bace7ab22914d2,13,39),(0x168a28cf5ca53ca7ec80,13,44),(0x715a74cc6c831d019cc,13,56),(0x57887a43d757df2d5f8,14,29),(0xabc83f339bb28429cc,14,39),(0x838639835fd33cbe8,14,42),(0x3ac340bc51f95ce0e8c,15,29),(0x430d67466103b787784,15,46),(0xc5b21e0923795beae10,15,50),(0xba9d9684db14116b818,15,55),(0x93166ced14b17d0a9be,16,48),(0x11bb4d20b7120511a7b6,16,56),(0x64acb8a42bec3dda0c,17,29),(0x11adb0f5c291e0e7c2c4,17,35),(0xd19bd83b22b266629e6,17,50),(0x1dffad6f5f2d8ff7ac3c,18,35),(0xca46c34b667c1c5294e,18,48),(0x80ec221c4d7ced7d894,19,29),(0x410632a534a5078cff0,19,48),(0x6c24b55e48269f47cc2,20,55),(0x2039545335e940cd086,21,56),(0xa018f2c246492b62fb0,22,25),(0x1a36199cd0b307595876,22,56),(0x2939d30074e0bc61f60,24,29),(0x2e0f11f20d6d7b9c7a,24,39),(0xf8e6d7cf3e159f47a4,24,42),(0x2460cbd711b8ba379a18,24,46),(0xdf01237ee4ce14e8176,24,53),(0x1560926e5ff1c0b9900,25,25),(0x185f9366ea9c1d5d0c8,25,30),(0x56aa517fd9cb0c31c94,25,32),(0x7319d0496de05b36b0,25,38),(0x1a9536470ba77cb0c6,25,39),(0x4a01a836672055495e,25,40),(0x70f93e4e130aabb9ec,25,41),(0x1eb23dac52d6fff9ccc8,25,44),(0xa2da57504cade4cd092,25,53),(0x94a0d3f6cf0a442530a,25,54),(0x16f2f252517cff3b7dbc,26,35),(0x20f1ba4b4019de4189f8,26,36),(0x1274373bb60eff6a18,27,42),(0x6c24b55e48269f47cc2,27,51),(0x1422e326c0411db7f84,29,29),(0x5e0eeab05b3214e3108,29,32),(0x24d3e84c355f5509e0,29,42),(0x328582f72864df2442a,29,48),(0xd1209ac5d2114b92960,31,35),(0x532ee86e96886a02744,31,50),(0x16993ad561be8f1adf0,31,53),(0x6b70e47b88a81c13630,32,36),(0x11d1e3ef65ef3395482,32,39),(0x14b759726589f1c7bd8,32,41),(0xf79092a237bad64352c,32,44),(0xc3881853684540365b0,32,49),(0x777099e4de44e433f7c,32,55),(0x2185ae9660a7eda51c34,33,35),(0x1995d8f5e82a7d352998,33,36),(0xbd9634c53e839c29872,33,55),(0x1462f1c9ef372c6b324,35,38),(0x2a7e8cb52b307e82844,35,39),(0x2a38fee5ad3c1851e4a,35,41),(0x29616f9f7902f305e22,35,42),(0xfc2d74505ffac41cbc,36,38),(0x18a3d3d5c171fcd243,38,39),(0xc4813a2e1d5eeea7f8,38,43),(0x3b04cbf183abe33fb73,38,50),(0x18126ce846748d21db9,39,48),(0xfb105f83023c2f77bd,39,56),(0x173078025e1e2ae777b,40,43),(0xab7902c3ebac214f43,40,48),(0x15be81e8a014a27a38d,40,50),(0x895fc8cf95def432c9,40,51),(0x1c26ead25e30e3f1677,40,56),(0x5d84def432be5368a98,44,48),(0x11928720c667fe9ebd3a,46,48),(0x205ea54dc8547433bf14,49,49),(0x8df14ebf02c4f148940,51,52),(0x22323817c475721605e9,53,53)]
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
theorem conclusion : AffineWireTree.Solves t10611 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10611

namespace W113Vega13.C00.N10613
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10613
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10613.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7d888f7a47e52a3a4,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x3334f9afd7fe71574,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0x78f0a991d3f661368,0x1001010111200,[.raw 2 0x1f7757f 6 0x13902012f02]⟩,⟨2,0x16bf95c1a848d4f3a,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e02012f020704]⟩,⟨2,0x1ed08c50e0eebbc6b4,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0x6c13287b8fc0f7328,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x268f822ee419deecc,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020130020b04]⟩,⟨2,0x1fbbda4bb9d69ddf0,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0x2e827f9d82bb69d8c,0x1001000111002,[.raw 2 0x1f7f57f 8 0x13202012f020704]⟩,⟨2,0x1000a0a02be0c030c,0x1101200111000,[.raw 2 0x177f57f 10 0x12e020b040133020704]⟩,⟨2,0x17e5fc214427212ce,0x1101000111002,[.raw 2 0x177f57f 10 0x132020b040133020704]⟩,⟨2,0x351f51ae913d2027e,0x1001001112001,[.raw 2 0x1f7d5fd 8 0x132020604013702]⟩,⟨2,0x41018ae1cd90ea1ca,0x1021001110001,[.raw 2 0x1f7d5fd 23 0xa38053505340a330f320a230220020e060d0f13013702]⟩,⟨2,0x18d2fabcc23639ae4,0x120110001110,[.raw 2 0x37d7f57 23 0x137020a38053505340a330f320a230220020e060d0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10613.length) := [(0x6a704959009603f16,4,39),(0x2528e29e1f1ddbc01c,11,29),(0x1e5bff31d451d5850,13,25),(0x53163299b7b1fde514,13,35),(0xb9a9238c7e4243e8,13,39),(0x1f186d3a31ffa732e8,13,44),(0x19b6f1d0bb66961b30,13,49),(0xa07e2dca842e9567c,13,50),(0x8c445a923881cd6f0,14,14),(0xa2cf8917cbbcd1dd0,15,29),(0x2366e0615e499079fa,15,50),(0x27d76652b9755741bc,15,55),(0x21f3c205e11e82e56,16,51),(0x3e4daf6e3ca54a78c,16,55),(0x32b06728ab35bceb4,18,32),(0x9d4f151e7e2f83cc,19,32),(0x19549a2d7da37ff390,19,48),(0x375dde2e0d40c0220,20,25),(0x191e5ee6d65384f458,20,36),(0x1ce85f64fc7367b18,22,25),(0x1f2edbea462cb1f40,24,29),(0x1cd724298ec32c7f84,24,34),(0x1a4775f5d2c7f4d690,24,36),(0x13c42696f5e9395854,24,53),(0x1dbc8cf6a7eb61b318,24,56),(0x3900d642dd3ca64ac,25,25),(0x6eac443294ed9de4,25,26),(0x123b2ea6e30e33e04,25,28),(0x2f9ad8cdb4534dba8,25,29),(0x1e2a74ee4fa4f12b8,25,32),(0xb14d9e6c7835ae4d0,25,33),(0x38e6377a9c2836ac,25,38),(0x13b0e2c3fe82b9234,25,40),(0x96e302fde029866f8,25,44),(0x14b9cd47c0788ccfd2,25,54),(0x46354709d6cffa0164,26,50),(0x9a9a307aeea2fb56,27,42),(0x7ee42b55b27189500,27,53),(0x5f25a3942df11233c,27,56),(0xa2cf8917cbbcd1dd0,29,29),(0x545245d275fb0f6,29,41),(0x28eddc40499674fdf2,29,56),(0x7ee42b55b27189500,30,48),(0x9f78ed9209706786,30,55),(0x37f59d032e41f1d0,31,43),(0x212d8ef303e7afbd4,31,53),(0x178e65b3ec73f3a89e,31,55),(0x50a0ec16fdf8a728,32,39),(0x12c05fed448c2ff10c,32,44),(0xf3a158b542037beba,32,46),(0xbdbde7f4931330850,32,49),(0xc48a51d233ccac01c,32,50),(0x4f57b3ffb2d31ff30c,33,35),(0x4cbb20ea849b9914c4,33,36),(0x2dedd95d837796ec2,33,44),(0x5cb7155732c0370fa,33,46),(0x6855c32f8de442c8e,33,55),(0xb2aa171aea53c5298,35,39),(0x38414adf1efd6149e,35,40),(0x8fb06a25c5540d2ac,35,41),(0x2094cdd7359e79562,35,42),(0x4b465b491620729ea,38,50),(0x18be6a1d00fa52e82,39,48),(0xd047d865a173c718,39,49),(0x4687dba75f2d00b8,39,51),(0x5c451f3ce84ed19f0,39,57),(0x2c4cdfc75a66e6d1c,40,48),(0x64878e9adb7238eb,40,50),(0x24041f1787b6c390,40,51),(0xa74112a70f73f143,41,48),(0x442d0d50b1aa7380e,41,57),(0x143d1c4faebf1c6d,42,51),(0xb88bd9bcebc1365a5,44,49),(0x2132013260fc92e927,46,48),(0x28bb6d4a083c7b5bdf,49,49),(0xbeb3315ec49172e9f,51,53),(0x2dbc9e0d784c2f8e6,51,55),(0x1234ea9eb5eb1efa57,53,53)]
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
theorem conclusion : AffineWireTree.Solves t10613 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10613

namespace W113Vega13.C00.N10614
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10614
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10614.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x480dd2dfb91e980,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0x1e37b6507057d6,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x11afee476b6b654,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0xec8e6cd404c2b8,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x154ab01e65edcc2,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0x8e274ccfcc35e0,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013902]⟩,⟨2,0x176b2f28aec70fa,0x110101000012,[.raw 2 0x35ddff7 8 0x13902012d020204]⟩,⟨2,0x82672558126b8e,0x110201000011,[.raw 2 0x35fdff5 22 0x13902012a01290128012701261421141a461801af11]⟩,⟨2,0x6d667a99a02e3a,0x1001000112001,[.raw 2 0x1f7f5fd 8 0x132020137020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10614.length) := [(0xd20e56434c391e,2,39),(0x129b0728276de8,2,42),(0x16fc4ecb2c877a86,2,57),(0xf373077991ffa90,3,13),(0x2d2429adbd3475c,3,26),(0x14716a75adb6568,3,31),(0x75cd1d68d0a4a8,3,38),(0x1173675b13a6b18e,3,48),(0x65d1b7dff9b8f6,4,39),(0x7392ef539cf718,4,41),(0x27bb74caa8d34bb6,4,57),(0x3294a89d6a40da4,6,17),(0xeecca6bb021f2,7,39),(0x6cdc56a44fb71fe,7,44),(0x1ad29f643f10060,13,13),(0xc3aa6fad104524,13,25),(0xcb656b317eb5030,13,35),(0x194a544eb5206d2,13,44),(0x292872915cf3fbe,13,50),(0x1684cca89eff718,14,14),(0x824aebf8a56c438,14,35),(0x11ca6d3faccba0,14,39),(0xaa603c8734486e,14,55),(0x12d4f308819a222,15,50),(0x3bf50195871de8,16,32),(0xb564ad49429256,16,55),(0xa1dbb52aed9c54,17,33),(0x1986bcd328688c8,17,50),(0x42378e3fb9a2c,20,32),(0x1b6d596601794e8,22,35),(0xdb6acb300bca74,22,49),(0x1bdb6bd1bb85ee0,24,24),(0x27010101b5dd146,24,53),(0x31dc7d806ecebce,24,56),(0x3a2a88f0856528,25,25),(0x73cdc892fd9afc,25,29),(0x19949a96690cd1c,25,32),(0x30a2e99a0a1b80,25,39),(0x194a544eb5206d2,25,44),(0x1d115563b5c7276,25,46),(0x2fe6cb6ef92e0fa,25,49),(0x15d353afcb0066a,25,54),(0x13c92817eb4ff1d4,26,35),(0x272b58dd106dea0,26,48),(0x218f705f66dedfa,26,50),(0xeb15a993416b24,26,55),(0xc02229b232b40,29,49),(0xba6f58c1c587dc,30,32),(0x5f16a8e9823810,31,31),(0x39b7c28412d620,31,33),(0x7aab419c407a76c,31,35),(0x3294a89d6a40da4,31,44),(0x480ccfa2d30380,31,48),(0x9576ccfcbda1fc,31,55),(0x4c2cdc5278a850,32,33),(0x195e7163274764,32,39),(0x41c4e6b93a373c,32,40),(0x2b215c72a6fa4a,32,41),(0xaee1cb81513af0,32,44),(0x39fd6a299a1ab66,32,46),(0x95e483f5d1cac4,32,54),(0x2eaffba68052034,33,35),(0x480ccfa2d30380,33,48),(0x249152365f3eb3c,33,50),(0x4b2ffdc2769d826,33,55),(0x26901db578bab1a,33,57),(0x11cf8272bc56e90,35,39),(0x914f8c2cdbdb4a,35,40),(0x5f129f949200fe,38,50),(0xb25501702b2d33,38,55),(0x601114d9195a0,39,48),(0x2252266faca2f6,39,55),(0x1d882850632dbd2,44,45),(0x5cf2b3d865c6093,48,55),(0xb42007170f88c0,54,57),(0x37ff8a614fe9f8,55,55)]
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
theorem conclusion : AffineWireTree.Solves t10614 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10614

namespace W113Vega13.C00.N10616
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10616
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10616.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x6adefcfab16ad4,0x1001210111000,[.raw 2 0x1f7757f 10 0x1380135012e06012f02]⟩,⟨2,0x36f7c14a2f7e4,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e0201380135012f06]⟩,⟨2,0x172f2c15f13e37c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0x1b8597a594478a2,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0xb49b86cc2a5a14,0x1101021010011,[.raw 2 0x177ddf5 6 0x13802013502]⟩,⟨2,0x1177a99fbcd9934,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0x8397b32472d07e,0x110110201100,[.raw 2 0x35d7f5f 8 0x134020137020104]⟩,⟨2,0x8384c6cf91971a,0x10110201100,[.raw 2 0x3dd7f5f 10 0x135020137020b020106]⟩,⟨2,0x58a3355804b8fa,0x110211000111,[.raw 2 0x35f5fd5 10 0x1380135012f06012e02]⟩,⟨2,0x67751f9931cdc,0x1001001210011,[.raw 2 0x1f7ddf5 8 0x137020104013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10616.length) := [(0x12047c712baf030,2,34),(0xbbe8372d61d06,2,42),(0x899aa4bc302da18,3,3),(0x546763caa15d288,3,25),(0x149dcbeda2446d4,3,30),(0x9c1a09781e298,6,25),(0x4e154c044718010,9,25),(0x43ced683046214,11,32),(0x13e6ab0c0e344bc,11,33),(0x7d73536cfaed912,11,54),(0x3fe69d73eebe034,13,35),(0x3c96338f5eefbc0,13,44),(0xa4ee5f6d12236a,13,50),(0x6f697cce63b4dc,14,14),(0x15f7952eec39a7c,14,35),(0x57c5b79a8a199c,14,56),(0x59880057defe5c,16,26),(0x1d0b3c3d1a3fd0c,16,35),(0x15c21e807633652,16,48),(0x29ced229ab470,16,51),(0xdd94b47fa96388,16,54),(0x44bb62f53f5900,17,25),(0x67b2ab00e739b4,22,35),(0x26e7589867a134,24,24),(0xacfd954e5e7520,24,25),(0xa26c819bcae744,24,27),(0x4f2cbcba9876544,24,34),(0x24603d0cd88ce2,24,39),(0x17d3d417b9f58a8,24,46),(0x38ac9091e8b0da2,24,50),(0x37181f4bd124d66,24,51),(0xbc38862a406640,24,53),(0xd190bc5a626028,25,25),(0x1247e184acd3c4,25,26),(0x57f8251a1cd10,25,27),(0x2330a24a2309f84,25,35),(0x201533e2bd8920,25,39),(0x582307b49ac246c,25,50),(0x286297c94563ac,25,51),(0x21296ee96ee72,26,39),(0x273c0604da7a04c,27,51),(0x158fbdf6274eb80,29,32),(0x2be5924bbdf063e,29,51),(0x2e24586d5f58300,29,56),(0x20a17ef1fa36e34,30,35),(0x82309244fb8e2a8,31,35),(0x393ddb8fa2f5dfa,31,44),(0x4055c5801bea23a,31,48),(0x166e63a09ab9be0,31,56),(0x1e19e881674d86,32,39),(0x1546b4167dac4d8,32,44),(0x19a1f1c5c650698,32,49),(0x2a0455720d5d252,32,50),(0x5c3722855be678,32,56),(0x3d0a98f100f5448,33,36),(0x28d4144453e35d2,33,56),(0x2764c2eaacbe5e2,34,51),(0x240d6ed0919018,35,39),(0x65392498c2efa6,35,40),(0x278c201a6a11df2,36,54),(0xc704ec9e88e9e,39,48),(0x2682800f6acd67,39,54),(0x37a5d5a8076b9b,39,56),(0x1d0a19583e7f81,40,54),(0x2e93f603f452c,42,51),(0x1734a64c3aa667b,44,44),(0x10e6851b59803ef,44,48),(0xa9b19b06260ad34,44,53),(0x886d0315ca9b4a0,46,48),(0x9dba27b473759c,47,48),(0xa87102e509392e1,48,50),(0xc706bd8cf8a549,48,51),(0x55b642fbb9dec1b,50,54),(0x55713fd35746b64,50,56),(0x14fb9f4d98defc7,51,56),(0x47ee9a9ce3022d7,53,53),(0x3a51553ed42c5d5,54,55),(0x11958f5cc253a7,55,56)]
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
theorem conclusion : AffineWireTree.Solves t10616 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10616

namespace W113Vega13.C00.N10617
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10617
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10617.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x6e5da413e150c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0x26b62ba0f8146,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0x4e26cd3e5d6ae,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x20acde36f6bbc,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0x3e32856ee575a,0x110110201100,[.raw 2 0x35d7f5f 8 0x134020137020104]⟩,⟨2,0x2465d802f4f0c,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0xb6ea1fca393e,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110138020b04]⟩,⟨2,0x1f284c014c86a,0x1021011010011,[.raw 2 0x1f75df5 19 0x538052b022102190218040d0a0d0138020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10617.length) := [(0x105a6fdda9ff8,1,24),(0x33f6dee53a040,1,26),(0x105a6fdda9ff8,1,31),(0x5c2cba7203dd0,2,19),(0xcd851eb294588,2,27),(0x2ea3cfb596544,2,29),(0x19aa28968d48e8,2,36),(0xddda3ab751ea,2,39),(0x6c13b9d6e5b4c8,3,3),(0x1ee00c1f10bba0,3,13),(0x127bd8435a8b5c,3,25),(0x3c6ecc0cdd30,3,39),(0xb146ad1a8141a,4,50),(0x1ccdfa43a13510,4,56),(0x9f300611bb378,7,31),(0x9156b0869ae5ec,7,35),(0x708482f284b7f4,7,44),(0x28e217aa28fec,7,50),(0x4e30ad237172d6,7,56),(0xdb5c98bb67f5c,11,32),(0x2d73807bdadf94,11,35),(0x44f81b878d42dc,11,48),(0x273845189a80be,11,54),(0x271f20f251e28,13,13),(0x15cdccf661aa8,13,14),(0xeea590c6bba30,13,35),(0x1fd73dd3ec8,13,38),(0x408c27030d916,13,50),(0x1355101acbd24,14,14),(0x1d394c514d16,14,39),(0x5f32ae2fd5a06,14,54),(0x4f32d01cec024,17,25),(0x122eb7706c47c,24,24),(0x2714ac13c557c,24,25),(0x207b47195b98,24,26),(0xe4eec015c0270,24,34),(0x4625fa2c04b2,24,42),(0x2e165d3901ee8,24,44),(0x9fc2ecca94380,24,46),(0x4ca8a954feb1c,25,25),(0x1a02d96c79e4c,25,26),(0x146695d581f7c,25,29),(0xbf7ae38f2b400,25,46),(0x55e21e3a7bc74,25,50),(0x97e8ab0f4c172,25,51),(0x3791eedd75a8,26,31),(0x122f45ecc7c4,26,36),(0x8ee37e1eb38,26,39),(0x3e82e9643f7a8,29,33),(0x19cb397e4c108,31,31),(0x20e87dfab7cefc,31,35),(0x10bf770a1a1962,31,48),(0x2e165d3901ee8,31,53),(0x98a94e7199be,31,54),(0x1f055027d0b6,32,43),(0x14ef502a369aec,32,46),(0x17d5f4a12db44,32,49),(0x161c82d5b1898,32,55),(0x3da79a2235010,32,56),(0xd3b09628800a0,33,36),(0x494fa9ec30cc9c,35,35),(0x10548d5dda4fc,35,39),(0xa06f48f3dbac,35,40),(0x2520bd5fbe0a52,35,44),(0x1644b5af07f34,35,49),(0x514e9be1588aa,35,52),(0x28610255253f1a,36,54),(0x11a22299964be,39,48),(0x9c1640db290b,39,54),(0x50b193d6fde2,40,54),(0xc68a3fb64f31b,43,54),(0x1b488f32de542a,44,48),(0x1430812a929f8d,48,48),(0x28f8aac91e2db0,48,50),(0x116c54fa0eef3f,50,54),(0x35bd4a47c9ee4,54,55)]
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
theorem conclusion : AffineWireTree.Solves t10617 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10617

namespace W113Vega13.C00.N10623
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10623
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10623.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x437c9a3908276,0x1001210111000,[.raw 2 0x1f7757f 10 0x134012e012b06012f02]⟩,⟨2,0x217c0d5bcc884,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x24b87ecf21194,0x1001010210001,[.raw 2 0x1f77dfd 14 0x136020132012f012e022302030a]⟩,⟨2,0x7c475a8302322,0x1001010110002,[.raw 2 0x1f775ff 8 0x13602012f020304]⟩,⟨2,0x9be3a81d29514,0x2000100111100,[.raw 2 0x3fdf55f 10 0x1300201350132012b06]⟩,⟨2,0x1a5c6dc50e084,0x2111011000011,[.raw 2 0x3575ff5 10 0x1350132012b06013002]⟩,⟨2,0x581ce37182b1c,0x110211000111,[.raw 2 0x35f5fd5 17 0x1e361e32052f012a0a210c1f3c0d012e02]⟩,⟨2,0x53a0f300a4438,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b020a3705360535053305300a220820021d1411]⟩,⟨2,0x859f6537d0ea,0x110120001110,[.raw 2 0x35dff57 8 0x137020136020604]⟩,⟨2,0xbc5df582db82,0x1021010000111,[.raw 2 0x1f77fd5 12 0x1330201320131012e022308]⟩,⟨2,0x42c23f865b2a0,0x110101001112,[.raw 2 0x35ddf57 8 0x12f020304013602]⟩,⟨2,0x2658657da0ee0,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x136020132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10623.length) := [(0x1f1521a59ca374,1,13),(0x781e0c1353b00,1,14),(0x2286e60c9de22,3,39),(0x2351e32164c4bc,13,35),(0x1b08e84c7262,13,39),(0x10d3f05d4143c6,13,44),(0x1982a3575fbe78,13,46),(0x1ab30a4c329ea6,13,47),(0x2d179df4540ca,13,48),(0x149240358616ec,13,53),(0x3b886d777b6a8,14,14),(0x2412e4c376708,14,29),(0x5fe3b36e136e,14,39),(0x1089a74bfb980c,14,44),(0xf24a3ab191798,15,35),(0x4d27a9a412f12,15,55),(0x227131bf24c28,16,25),(0x37cef69187ea4,16,35),(0x5d514ed823868,21,55),(0x4f21e3d26fdc0,22,55),(0x1da4e98a03df0,24,29),(0x1393e506ac1448,24,35),(0x16422850c84a58,24,36),(0xa2ab78b99700,24,39),(0xe66c128448ec,24,42),(0x12016da06dd366,24,44),(0x2a3f75a1daf428,24,46),(0x9727cd93aad1e,24,47),(0x5d6f61a7685e4,24,53),(0x70194794b1db8,25,29),(0x61ef6c8aabac,25,32),(0xf70b36b9b136c,25,35),(0x4037ee59b8,25,42),(0xd76843bc43c7a,25,43),(0x5cb685596620a,25,44),(0x4ebf3859c930c,25,46),(0x4a3c117174e92,25,47),(0xe892f56e61e9c,25,51),(0x4761d288e602e,25,53),(0x16f5915f822024,26,35),(0x2343621212d6,26,39),(0x726f2bc3e4cf2,26,47),(0x9c6317e2f6c58,27,50),(0xbb90f9aa08f20,29,32),(0xc76b9563a3f6c,29,50),(0x233303f88542e0,30,35),(0x90d079b71f1c0,31,44),(0x8a159117893c6,31,49),(0xccb94484be79a,31,54),(0x232d45cf71e7e6,31,55),(0x2258c73266b3d0,32,36),(0xd6c3761763c4a,32,44),(0xdc641198eecce,32,46),(0x17459b5876066,32,55),(0xaf9e44545c44,33,44),(0x110f22836d8b5a,33,46),(0x128a46bd89cd62,33,47),(0x67f4faad38a54,33,48),(0xd7af5b80b212a,33,53),(0x3ba6ee63b0214,35,38),(0x33865b8a5b410,35,41),(0x3245fa4bd54f4,35,52),(0x1922fd25eaa7a,43,45),(0x1659c4a26f007d,43,49),(0x116c2dc9275127,44,49),(0x1ffc5aa148ec3f,44,54),(0x880c9804d88c,47,55),(0x2b8a18916537bd,48,55),(0x264186662b0f3,49,49),(0x2b404a617f1c2,50,54),(0x27dc34835d2d8c,51,55),(0x29924afbb21135,54,54),(0xc923baa2af4ac,54,55)]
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
theorem conclusion : AffineWireTree.Solves t10623 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10623

namespace W113Vega13.C00.N10624
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10624.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xa8e551eb34b1d3845a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x5922a3d4ad63956ff0,0x1001210111000,[.raw 2 0x1f7757f 10 0x134012e012b06012f02]⟩,⟨2,0x239e120755f3ccd6696,0x2000100111100,[.raw 2 0x3fdf55f 10 0x1300201350132012b06]⟩,⟨2,0x223a343ba9636bbd116,0x1001010110002,[.raw 2 0x1f775ff 8 0x13602012f020304]⟩,⟨2,0x9b5a6a9b73cd436f88,0x1001010210001,[.raw 2 0x1f77dfd 14 0x136020132012f012e022302030a]⟩,⟨2,0x1642d65390856afc82,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12e021e361e32052f012a0a210c1f3c0d]⟩,⟨2,0x14ed08412537c1f681a,0x110211000111,[.raw 2 0x35f5fd5 17 0x1e361e32052f012a0a210c1f3c0d012e02]⟩,⟨2,0x100d409d91e7e8246aa,0x2111011000011,[.raw 2 0x3575ff5 10 0x1350132012b06013002]⟩,⟨2,0x1776c23a541c51aa22,0x1021010000111,[.raw 2 0x1f77fd5 12 0x1330201320131012e022308]⟩,⟨2,0x94fcaac42b2cd530ba,0x110101001112,[.raw 2 0x35ddf57 8 0x12f020304013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10624.length) := [(0x3110100fdf615be6c24,1,33),(0x1d5472c8e9236614aa8,4,29),(0x8efc47bc32af1b938a,4,39),(0x2f4be39e817cef413bc,11,33),(0x9998c05d6a0b57560,13,25),(0x100fb67063117045df0,13,29),(0x127b9ad5854092130,13,31),(0xe0c81cea031369cc2e2,13,35),(0x5ef8c99663e8e467b04,13,36),(0x1e5a6ce375e14eef10,13,39),(0x394d9b8e450ceeecd7e,13,44),(0x279e5485bef6ca1c1fe,13,46),(0x6ad12d4c9ae33a1a5cc,13,47),(0x2bba508a7dc826156b2,13,53),(0x14e2c335abb893cd306,13,55),(0x978a42542bc30c6870,14,31),(0x1b0163b2e88c5bb6884,14,44),(0xeaa39647491b30a554,15,35),(0xa02048c2049940efc0,17,50),(0x31b02fca264921b6fa,21,44),(0x5816ab098e811aeacc,21,52),(0x2a7e9bd0aee3726f5bc,22,50),(0xc3b39bcf2eb7e1285a,23,44),(0x4658fb83ddeef6e484,24,29),(0x480efc82091656039f8,24,34),(0x335041621e7e133c13c,24,36),(0x2dd66e772d3d833aac,24,39),(0x6e41f8fcff9fd562370,24,46),(0x5ba4e5c149858c8a900,24,47),(0x10afbdb28e26d5b70bf,24,53),(0x7265cddb3ff4c1aeb88,25,35),(0x12e1d89f96c90614a2,25,38),(0xfbfc8fc10dca0c0c,25,39),(0x1c59364fd16c8d4c538,25,44),(0x38c74f689c0de50342,25,46),(0x3e313723993a036d4c,25,53),(0x12ebe3dba6dd79dd55c,25,55),(0x57ab8ae1306d3254ff8,26,34),(0x285d441a02ae165ef60,26,44),(0x3b6db8cfd2823e7787,26,53),(0x309fac65ab769a7bf54,27,50),(0xb47448312e43a825a0,29,32),(0x7f388db0d73b716908,29,33),(0x1fa296ae2e10ee3a1fe,29,50),(0x50424313d98788b6152,29,55),(0x36bc219e66d8c9e561c,31,44),(0x3864568f5e75248bc20,32,36),(0x15a33d3948aab4ce96,32,39),(0x542471710485c915046,32,46),(0x1c48b8d295c1142afc5,32,53),(0x45161f102c65f9857d0,33,36),(0x149e4a7371459e45fae,33,44),(0x7251a7d4297ff026a,33,47),(0x2eeb4af8f9998ccc47,33,53),(0x3709828bfadd83b414,34,51),(0x95b40107afa8f77fec,35,38),(0x9352d73314370ad782,35,39),(0x2eec8e57dd7c4fe15a,35,40),(0x479828613096e7077c,35,41),(0x8e330a0412e1e8390b,35,42),(0x1596305c2a4edac3f3d,35,52),(0x78e5c6d0cbd376f67a5,35,54),(0x7afe0f259d6df53837,38,44),(0xd14b83f11ddf60ba5,39,50),(0x8bfe6fee6ed737aa8,42,52),(0x52c6f58710166b1ce2b,44,54),(0x30fa8f021b021477496,44,55),(0x2a431e90071771258a9,46,55),(0x7d9577b321f1042fc1,47,50),(0x24605feebe13f425663,47,52),(0x1f9bcaba18df68a56ea,49,49),(0x20fb048f3c23f00794a,51,52),(0x5be5715dc7e86db7bbe,52,55),(0x1e5770dba941749fd46,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xed04d7cce2eef4091c,![0,1,1,3,-1,0,-1,1,0,-4,4,3,-4]),(0x345e6b7dd8a68fc898,![0,4,-3,-2,4,0,0,-1,0,-2,2,-2,-2]),(0x162f59927ab74f35630,![0,2,1,1,1,-2,2,-4,-2,1,1,3,1])]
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
theorem conclusion : AffineWireTree.Solves t10624 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10624

namespace W113Vega13.C00.N10626
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10626.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1ca8b0ae87d8,0x2000100111100,[.raw 2 0x3fdf55f 10 0x1300201350132012b06]⟩,⟨2,0x6fd5ffc8d0c,0x2111011000011,[.raw 2 0x3575ff5 10 0x1350132012b06013002]⟩,⟨2,0xb2dff1919e0,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013602]⟩,⟨2,0xa81aa55e0c0,0x110211000111,[.raw 2 0x35f5fd5 27 0x534053305320531052f14240a23021f041b0219020e1917012e02]⟩,⟨2,0xcd85fb0e3d8,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x719e9a42970,0x1001210111000,[.raw 2 0x1f7757f 10 0x134012e012b06012f02]⟩,⟨2,0x61a8325fb8,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02013202]⟩,⟨2,0x845346eb14,0x1021010100110,[.raw 2 0x1f777d7 12 0x1330132012e022308013102]⟩,⟨2,0x101b321b654,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x4a2555b8814,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10626.length) := [(0xba2649078918,2,34),(0x37a375debd40,4,29),(0x6c00ae0b64c,4,42),(0x482bff48d6f4,4,46),(0x306e16305ade,6,55),(0x9dfb5174eb0,13,29),(0xaf3c58412dd4,13,35),(0xf95a7bf0f30,13,43),(0x256a786bfb72,13,44),(0x3a07372ea2b6,13,53),(0x49359fde696c,13,54),(0x1893229faa0,14,29),(0x40777140998,16,25),(0x2938ebb08cc0,16,35),(0x4c6347313d4,21,55),(0x5ae0031328e,23,55),(0x2e1bed922ef8,24,34),(0x4133a936f8d0,24,36),(0x1f239da52d8,24,42),(0x1c2b183b3ad0,24,44),(0x2dd4fce6723e,24,46),(0xc1e35c83aac,24,50),(0x8606c683118,25,29),(0x25903c70058,25,32),(0x15d11b09cb74,25,35),(0xd8a5d06e1dc,25,43),(0x2e9ccc9d246,25,44),(0x250637867952,25,46),(0x6b9a16389c,25,47),(0x106f264a0ed4,25,48),(0x5e30af78be8,25,51),(0x1d1c07c6c38,25,53),(0x1746685320d0,25,54),(0x1d270781e598,26,35),(0x975c4846b18,29,32),(0x49ee694528,29,33),(0x11c9ab2800,30,32),(0x42caac774214,30,35),(0x40b6091cb330,31,35),(0x2233b347f47e,31,44),(0x304f1072fb98,31,50),(0xd847b46610,31,52),(0x2507700c2fa,31,55),(0x24e3536c614,32,35),(0x1e0ea86bf6c8,32,36),(0xb725bd998c,32,39),(0x18be0ae4f706,32,44),(0x4aac006e06b2,32,46),(0x20991f2433c,32,54),(0x3a2e4aa7a8c0,33,35),(0x774ce2f8b460,33,36),(0x7fcffcdab88,35,39),(0x62894c472b4,35,40),(0x1cabe15603c,35,55),(0x46ef383fae1c,36,49),(0x104a00f665a,39,52),(0x6c0f0f5052,40,52),(0x1af377a38ce,42,51),(0xa7e7b64946,42,52),(0x559c1aa91490,43,43),(0xec7be8ac2d2,43,44),(0x1a20f06e4dbe,43,50),(0xa95c3c52d9a,43,52),(0x1ccba74df3b6,43,55),(0x2e5574547a39,44,44),(0x654912401148,44,48),(0x29c1e90b3941,44,50),(0xd94f4c2d30,44,51),(0x4b64e6744d20,44,52),(0x72b1e0b174f2,45,45),(0x817e211bce4,46,52),(0xaf3690d99a7e,48,54),(0x654912401148,48,55),(0xeac579bc226,49,49),(0x108a56e0c220,50,50),(0x14dcc82d5ec9,51,53),(0x33c39083ef32,54,54),(0x2e52e8c4ffd1,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t10626 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10626

namespace W113Vega13.C00.N10628
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10628
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10628.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5a431e548eafc42,0x2110011000111,[.raw 2 0x35f5fd5 8 0x138020604012e02]⟩,⟨2,0x5a08ed73ace9354,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13802012e020604]⟩,⟨2,0x222cb8f89d31cce2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0xd5fbf0f19d232d6,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0xdabe1c147ce48cc,0x1001210111000,[.raw 2 0x1f7757f 10 0x134012e012b06012f02]⟩,⟨2,0x1856609f352d1244,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0xf6c7db56da98c2,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02013202]⟩,⟨2,0xe3c68e8cbf322e2,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10628.length) := [(0x3468265c429e8bce,2,46),(0x67f3c77b7da4aff8,4,36),(0x6e048851d3dffb4,4,39),(0x6a517a29f0e90c8c,4,46),(0x8a4ac891fc4486ea,4,53),(0x18763f5537af3a34,11,32),(0x84a060997e81fe0,13,25),(0x1e5e73136ddf0eec,13,29),(0x97a812075ee73a8,13,31),(0xc343ced696892874,13,35),(0x30cfe8681d0c725e,13,44),(0x4108426c5d888128,13,53),(0x27ba80b8a1da20a2,13,54),(0x2e192bd7488b66c,14,25),(0x1f85c906db911770,14,50),(0x1a864dc0f5e159d4,16,35),(0x18e83cc28abc84ac,19,35),(0x48d06ac3551265a0,22,35),(0x7907828e2a3b4a4,24,25),(0x9de724fd2c1ad578,24,34),(0x2a7fff828ae9c134,24,36),(0x8302fad6620016,24,39),(0x1d5543e34a3b650,24,42),(0x263ad171305d62d0,24,44),(0xa65166ee083214a,24,46),(0x40dff9a42edd248,25,32),(0x190973a57ea4b5a0,25,35),(0x9249c272234478,25,38),(0xdba92f7b29d1e3a,25,44),(0x4cfc3ca2e2933ce8,25,46),(0x100be58f4af45d0,25,48),(0x344fe3f0f166d09c,25,54),(0x982c27636ff1518,26,44),(0x90d64651192a720,27,52),(0x7b29ad2f1a28864,29,32),(0x35945d93129294c,29,50),(0x4cecde09875ceb1e,29,55),(0x3b4f192d8df1c580,30,35),(0x4ceb7f28a47930e,30,52),(0x90570e4ae9c9f534,31,35),(0x1d9b781dd80ebf10,31,44),(0x15e09065af064f1e,31,52),(0xc66aa3e42bbd06c,31,56),(0xa417ce740e389c0,32,34),(0x271999a7e92187f0,32,44),(0x2e18e82b01e5226,32,46),(0x22215800c752bb34,32,53),(0x4e9c393b555d159c,33,35),(0x830de44872a0c104,33,36),(0x4241fdfe5e665aba,33,46),(0x1c91ff13fbd14c16,33,50),(0xa536e44edd1c240,35,41),(0x759bcd417a78d1a2,35,53),(0x22ec84a72d28a560,35,56),(0x8459a52a34770f88,36,45),(0x653c470993dc05f2,36,49),(0x5064bc814fcb01,39,52),(0x183a92ea6f57474,40,45),(0x1e813675e43fccf,40,51),(0x1a087c376c15666,40,52),(0x270d3aa2159ad5,40,55),(0xd420e2e10bb5a3,42,51),(0x26e5cb239e8e091a,43,43),(0x1eedf82153fc8c75,43,45),(0x7f1a6157859cb1c,44,44),(0x51fdb43c17cb932b,44,45),(0x608a7034fed23627,44,48),(0x127f3e7315ba5f0b,44,52),(0x49243fe627a773d4,44,56),(0xcec710f81ec89b83,46,52),(0x39a4f371ce326754,48,54),(0x6470081f911a3aa5,49,50),(0x4eca360bc33269dc,50,51),(0x562de4f75f1c60f,50,54),(0xce759c2b8d23949,52,52),(0x5e9e81c29d14ab07,52,55),(0x67f13f067d7194b0,54,54),(0x4385314710de0aa7,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5147960f8d3ef8c,![3,-2,-2,4,0,-1,-1,0,-1,-2,3,4,-2]),(0x99a58076ba2ca24,![2,-4,-2,4,3,1,-4,-3,1,3,-4,-4,3]),(0xd0675b86938002c,![4,2,2,-4,1,-2,-2,-2,-2,0,-1,3,0])]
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
theorem conclusion : AffineWireTree.Solves t10628 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10628

namespace W113Vega13.C00.N10629
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10629
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10629.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x461542d22f83860592,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0x1580ea043902dd407c,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013602]⟩,⟨2,0x276c426dda2dda28c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x3d1586241adb276ee,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e020537053414240a23021f041b020e020d1411]⟩,⟨2,0x126d50ff997b72bc1e,0x1001210111000,[.raw 2 0x1f7757f 10 0x134012e012b06012f02]⟩,⟨2,0xabd49d3fc26fa6d80,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0x51f1da6e999b16e06,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0x58d8d60d33be642c4,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02013202]⟩,⟨2,0xb1b1ac1a677cc8588,0x110101002110,[.raw 2 0x35ddfd7 6 0x13602012d02]⟩,⟨2,0x595b02b9cf808b4aa,0x110211000111,[.raw 2 0x35f5fd5 21 0x537053414240a23021f041b020e020d1411012e02]⟩,⟨2,0xcb925206080696964,0x1012010000111,[.raw 2 0x1df7fd5 8 0x133020138020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10629.length) := [(0xf56460d5076bb81e8,4,29),(0xca7e340375aba49934,4,34),(0x6f13b0ebfaf0c5f48,4,41),(0xfe40059ad08e9c7b4,13,25),(0x6cae3fffeda313f9c,13,29),(0xe1c4d3458269d8bcdc,13,35),(0x46ea9320fbd86642,13,39),(0x19de8cdcb630aee48,13,41),(0x5a2695122081b16d76,13,44),(0x731e64eab5d58222b2,13,53),(0x62904fe316f100ac48,13,54),(0xc1e3c66f553a337a0,14,14),(0xc536c5df394f5170,14,39),(0x1f163264de817c3ae,14,43),(0xdc28d89180dfb604c,15,44),(0x1521ca6a7be86b6c8,16,25),(0x15e17916028ffb4524,16,52),(0x17738b54884a7ba5d8,18,35),(0x4be3c893c8b5fa0a0,18,52),(0x1416f08f32cee1acfc,19,48),(0x11e75eed409abb286a,19,56),(0x16154071c421fc138c,22,35),(0x29be2ce5342f6f4e8,22,52),(0x69a804f9d38e32d4e0,24,36),(0x1e9a272f48321c2b2,24,42),(0x31df517889ee805536,24,44),(0x39b4906d5a78c52a9c,24,46),(0x25462f2beb3f249712,24,56),(0x7859ec7213e9b26a,25,39),(0x15dc357214ddb0a96a,25,44),(0x1792305688ed083a12,25,46),(0x1d762b0c86ed3f0dd8,25,53),(0x3d6e378bac635a1a4e,25,54),(0x2e97acc4a35b5a0740,26,34),(0xbca5c65bad5062f70,26,35),(0x10447cd448be4082cc,26,44),(0xc4503b8e48de4391c,29,32),(0xc891a52bb0a39ddc6,29,48),(0x5787045540ef4bde4,29,55),(0xc891a52bb0a39ddc6,29,56),(0x4395f0987ee7e8454,30,35),(0x645306b37e161ddfc0,31,35),(0x3e98c457147952ad98,31,44),(0x1e5c99d0989618531c,31,52),(0x276cce280b09a00ea8,32,34),(0x65fe413d7c093f3744,32,36),(0x36b269118da5d0aa48,32,44),(0x88169915392c059e4,32,53),(0x98837f86d7f78636d8,33,35),(0x10acdfe2325df45a9d4,33,36),(0x333dba78834bfb64f0,33,46),(0xbe91ff1a65ed416118,34,51),(0xb5c6f96e8aae4247ee,34,55),(0x23b3d7cce3ca944524,35,39),(0x318a45498bc64475e,35,40),(0xb0bee457a8b423db2,35,41),(0x3b5dabc85709ba7ad,38,44),(0x17bc63497b4f15fef,38,56),(0xc76871df5f3a2ee35,39,48),(0x4e8a78b3227df1ad2,39,52),(0x27a2f277b223cb4d0,40,52),(0x6d6a629bd75ffeda5,41,56),(0x529feb6cfb80bc383,42,51),(0x722725d77cabb2ae3,42,52),(0x19676e9aafe8ebc1d,42,56),(0x76186cb128a714901b,43,43),(0x7ce561081f8741f236,43,50),(0x154387eb50eee0e0ba,44,45),(0x5239165ab613df7f62,44,48),(0x2f803a0e7239c03cfa,44,51),(0xbe436fe2bd0b4d4ff,44,52),(0x3fda6462272ba7e134,45,45),(0x25cbbfb8c05808eebd,46,48),(0x8069c3f1d9f8ea748d,46,52),(0x2ac7c4b83c271b9d1f,48,53),(0x3318e7d5d771679af1,50,50),(0x3ef7c46c4b289d5eb0,50,54),(0xe5b32b051fb79d505d,54,54)]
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
theorem conclusion : AffineWireTree.Solves t10629 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10629

namespace W113Vega13.C00.N10630
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10630
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10630.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1b029,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0x3b859,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,32134,0x1001200111000,[.raw 2 0x1f7f57f 25 0x12e02053505340531052f0a240a22021f021b0219040e1415]⟩,⟨2,0x4a509,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,98813,0x110211000111,[.raw 2 0x35f5fd5 25 0x53505340531052f0a240a22021f021b0219040e1415012e02]⟩,⟨2,0x199b3,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,79499,0x110121000110,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,25844,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10630.length) := [(1275,0,0),(2311,0,1),(3061,0,2),(1374,0,3),(1733,0,4),(2738,0,5),(1732,0,6),(2301,0,7),(2794,0,8),(3567,0,9),(2524,0,10),(2704,0,11),(2241,0,12),(1549,1,1),(1930,1,2),(3643,1,3),(3450,1,4),(2063,1,5),(3605,1,6),(2214,1,7),(2083,1,8),(1178,1,9),(2475,1,10),(2357,1,11),(3068,1,12),(0x7754b2,1,35),(903,2,2),(3094,2,3),(3076,2,4),(2575,2,5),(2567,2,6),(3259,2,7),(2566,2,8),(1608,2,9),(2557,2,10),(1963,2,11),(1799,2,12),(1271,3,3),(2159,3,4),(2091,3,5),(3094,3,6),(1394,3,7),(2053,3,8),(3048,3,9),(2360,3,10),(0x55d16,3,11),(3984,3,12),(0x5e33d,3,13),(0x621789,3,36),(0x15c782,3,44),(0x45ed6,3,46),(1099,4,4),(2222,4,5),(2856,4,6),(1372,4,7),(2242,4,8),(2989,4,9),(2439,4,10),(3055,4,11),(3486,4,12),(1363,5,5),(1965,5,6),(2792,5,7),(2674,5,8),(2869,5,9),(2516,5,10),(2397,5,11),(2038,5,12),(1752,6,6),(1542,6,7),(1994,6,8),(2080,6,9),(2425,6,10),(2895,6,11),(3734,6,12),(88002,6,29),(1263,7,7),(2722,7,8),(4029,7,9),(2449,7,10),(2838,7,11),(2478,7,12),(1353,8,8),(2832,8,9),(2528,8,10),(2442,8,11),(1986,8,12),(778,9,9),(2564,9,10),(1581,9,11),(1009,9,12),(1249,10,10),(2546,10,11),(2449,10,12),(1094,11,11),(2260,11,12),(0x3944c,11,32),(0xeec3f,11,33),(0xcc322,11,48),(0x2855e,11,49),(1586,12,12),(0x1d948,13,18),(0x2abc1,13,29),(0x20836c,13,35),(18956,13,39),(0xc227b,13,44),(4253,13,46),(0x4b575,13,47),(36096,14,29),(90968,14,44),(11258,14,46),(0x19dbc,17,46),(45876,18,48),(54219,18,53),(0x7244e,22,35),(0x2779f,23,35),(82887,24,25),(0x130fcf,24,34),(0x5d6b3,24,36),(15232,24,39),(0xc30af,24,46),(35905,25,29),(31027,25,32),(0x875df,25,46),(34674,25,48),(64646,25,51),(67301,25,52),(35208,26,34),(0x3226e,26,36),(0x47c65,27,53),(0x46357,28,35),(69183,29,29),(0x278aa,29,43),(0x318d1,29,47),(0x5135e,29,48),(0x2912f,29,49),(0x61f70,30,35),(0xc1f74,31,35),(0x35f10,31,44),(0x2ae9e,31,48),(0x21e77,31,52),(0x4cb00,31,53),(0xa213c,32,36),(0xc13c3,32,46),(0x804aa,33,36),(0x3fdcc,33,46),(82421,34,53),(48019,35,38),(0x1f4f5,35,39),(0x2c762c,35,45),(0x20fe3f,35,49),(200,39,51),(1973,39,52),(6941,39,53),(17943,42,51),(20713,42,52),(796,42,53),(1756,44,44),(0x13aeda,44,45),(0x19881b,44,48),(0x34e3d,44,49),(0xd65b4,44,52),(0xe26e8,44,53),(0x8b716,46,49),(0x4f0e3,46,52),(0x7c2f2,46,53),(0xcb8ac,47,52),(0x7a445,47,53),(0x8541a,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(321,![23,-36,5,-31,-20,18,-40,26,18,26,2,-8,-40]),(27482,![2,-2,-3,3,3,0,1,3,0,-4,0,-2,-2]),(290,![20,-18,-28,29,26,1,9,27,1,-40,2,-21,-23]),(859,![23,15,-1,-31,23,5,-1,-40,5,-17,5,-2,-19])]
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
theorem conclusion : AffineWireTree.Solves t10630 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10630

namespace W113Vega13.C00.N10632
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10632.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1e4b92fdd55c12a2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0xbea328a7cda95e,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0xa0800ade4a5ebe,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩,⟨2,0xa7ee7c8b3ea8dc,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020130020b04]⟩,⟨2,0xb3f430a5280892,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0xbade56c6af08f80,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0xaec8089d14dd2e4,0x1001010111200,[.raw 2 0x1f7757f 6 0x13502012f02]⟩,⟨2,0x83593d319136880,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x2d0baf063dab9cc,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0x219632d9d16ba68,0x110121000110,[.raw 2 0x35ddfd7 6 0x13202012d02]⟩,⟨2,0x12ba000d1318750,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12f012e012d06013202]⟩,⟨2,0x55b650cc565a28c,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10632.length) := [(0xdd5b67ef824ffc,1,13),(0x25006019420aa3e4,1,49),(0x3d1a9e32605249a4,3,13),(0x53388169bf523ce,3,49),(0x36e30ee72ea96f44,4,46),(0x4650ec94dab31008,11,13),(0xf877a5a76edb23c,11,14),(0x115bb7c41d4215d4,11,17),(0x4eba1e64f953354c,11,33),(0x101062fa64d77a8,11,39),(0x851a981001547b5a,11,48),(0x1aff0140b006b916,11,52),(0x48f73a584cfdbcda,11,53),(0xa9a88db5fb4ae2c,13,29),(0xa8a6e6f45842c510,13,35),(0x1ad76a7ecfee9fee,13,44),(0x1b6a21d46abdeddc,13,46),(0xceb25e520e94184,13,52),(0xdd8ae1b94990fb8,14,52),(0xacc9fd6218ddaec,15,44),(0x3fd07fdb66be24a,15,52),(0x2baa9eccefbba48c,16,35),(0x4a5ece3e01e5d06,17,50),(0x32bc48d4c1649d6c,18,35),(0x1e8da4bda2c81120,22,35),(0x10d986384d535a52,23,50),(0x6de87565c09e0600,24,34),(0x1205bef80c771b9c,24,36),(0x1188f034d4390b4,24,40),(0x2309043ce73e6a30,24,46),(0x1bfaaf638c71a6a,24,50),(0x38171d5644d4664,24,52),(0x51127f31b9ec548,25,25),(0x39509bf4b839f78,25,32),(0x217c7bbac009474,25,33),(0x1b827caaa7803984,25,44),(0x28f234e749be1ce0,25,46),(0x48803c28429fb40,25,48),(0xfabcfd24f1e35be,25,49),(0xfb2b78bd7bd0e2a,25,53),(0x1204d9b5bf8725c,26,35),(0x27cd714085b13d94,27,34),(0x1d593ba3990deb9a,27,50),(0x7e63339e4b70cca,28,50),(0xba6714e5728ff0,29,32),(0x18cc214c0a88292e,29,46),(0x898468c08c57468,29,52),(0x28c44f34d0c5f12,29,53),(0x5c30bd35786f11dc,30,35),(0xb5530ab54a1a62c,30,44),(0x59059559df6be4,30,49),(0x30a4b40ef09e2ae0,31,35),(0x27f71b5186ca4024,31,36),(0x2264cb931ea5b776,31,44),(0x1997a7a2d10f5650,31,48),(0x1f40364512873236,31,50),(0x5c097b0ae88d3cb2,32,46),(0x634d85e7d07251c0,33,35),(0x8360b790441bbe9c,33,36),(0xaa90abc6b5798a2,33,44),(0x16d4dd0ab64c9b70,33,46),(0x144ce6de1a1fcac6,33,50),(0x10ce1831bf71f10,34,42),(0x1436dcc7c47b36f4,34,51),(0x267574376ac6674,35,40),(0x49a30495b60ae26,35,41),(0x45c253b9ff48926,39,48),(0x1e622ac491a5009,39,50),(0x28ddc645f695f93,39,53),(0x5e9ae45ff9c21,42,51),(0x3311d8d47aa787aa,44,48),(0x2801392dd35f7581,44,49),(0x579ed3fdb97451c7,44,53),(0x5e53dfb520eb0f39,46,48),(0x75f68c68913fcb2,46,49),(0xfe10da8e474f7bc,48,49),(0x3065fad692272bf9,49,49),(0x99a8554a3437c42,50,52),(0x1460a5835dc5cc09,52,53)]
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
theorem conclusion : AffineWireTree.Solves t10632 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10632

namespace W113Vega13.C00.N10633
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10633
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10633.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2c908547b66,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0x91042781c6,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x4d813f0dcec,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0xdd60c6ade4e,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0x3106d5ba920,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0x202be7faa5e,0x1001010111102,[.raw 2 0x1f7755f 8 0x12d020204013502]⟩,⟨2,0x1b23b970326,0x1001010211001,[.raw 2 0x1f77d7d 12 0x12d020132012f012e022308]⟩,⟨2,0x3b0dff021e6,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x135f050525e,0x120101011001,[.raw 2 0x37ddd7d 12 0x1310201330132012e022308]⟩,⟨2,0x10daedbfec2,0x1021010000111,[.raw 2 0x1f77fd5 12 0x1330201320131012e022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10633.length) := [(0x2b4b120642b6,2,53),(0x153a0042eb0,3,3),(0x46693471afc8,3,13),(0x1eacf823050,3,17),(0x137e4a327bbc,3,25),(0x863d8163160,3,31),(0x6c579cb6bd3a,3,48),(0x1c28b37687a,4,40),(0x1048b70c4d64,4,49),(0xbaf73e60888a,4,53),(0x103d514440,11,13),(0x223c63dcd90,11,14),(0x1eacf823050,11,26),(0x1ea445949b40,11,33),(0x4491eafb7a0,13,13),(0x304d87fccc04,13,35),(0x1701ba1a43c,13,44),(0xba1c132812e,13,46),(0x82d2892e34,13,52),(0x4fa31feee00,14,14),(0xa8567c000d4,14,35),(0x1083e044ec,14,39),(0x1c7b5dcea0,14,52),(0x32f28e2554,16,32),(0x4440b65c9fa,17,50),(0x1eacf823050,18,35),(0x85393e715b4,22,50),(0xf567c11828,23,35),(0xb3fd429425c,24,24),(0x2e4dbee0918,24,30),(0x5823e7dd60,24,39),(0x5f861098c0,24,40),(0xed18031ff1e,24,46),(0x53eed46f13c,24,53),(0x620dab75240,25,29),(0x44c762b00978,26,35),(0x36f71645da,26,39),(0x9447138b1ca,26,44),(0xf5222ca4da0,26,48),(0x49fbb6d575e,26,53),(0x114c4e6cf88,29,32),(0x45dfba0a2a0,30,32),(0x2d6d9aaedf0,31,31),(0x1a370ee4070,31,32),(0xb4238f75b90,31,35),(0x8ede8d4e44e,31,44),(0x265bac20c78,31,45),(0xec12bb75ac,32,34),(0x4691bbb5304,32,36),(0x1eacf823050,32,44),(0xd112d9c47da,32,45),(0x156a98fe264a,32,46),(0x8d65f1f5f8e,32,50),(0x34f0da25076,32,53),(0x16bdc7a53df4,33,35),(0x125cf59d7cb8,33,46),(0xd2d5600a0ce,33,50),(0x5f0d09b9a30,33,53),(0x5855c7def56,35,39),(0x576bde3ea98,35,40),(0xaa93d0c8a5,39,50),(0x714b3edd62b,44,45),(0xffa90e5874d,44,49),(0xce86f902027,44,50),(0x48b797c0f3e,45,49)]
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
theorem conclusion : AffineWireTree.Solves t10633 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10633

namespace W113Vega13.C00.N10634
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10634
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10634.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x856591b80e8,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0x209ada68e58,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0xdcfb32ce30,0x1001210111000,[.raw 2 0x1f7757f 10 0x132012e012d06012f02]⟩,⟨2,0x50412adb2e8,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x60ecada528,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020133020204]⟩,⟨2,0x3957da9d60,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12f012e012d06013202]⟩,⟨2,0x1259d419fd8,0x110201000111,[.raw 2 0x35fdfd5 10 0x12f020132012e012d06]⟩,⟨2,0x2543dff35f0,0x110101000112,[.raw 2 0x35ddfd7 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10634.length) := [(0xd3ab5929d0,2,29),(0x2617d16b698,2,42),(0x1150d4dcc810,4,29),(0x28696ee0b0,4,34),(0x1b55d5547e0,4,42),(0x497bbda82370,4,46),(0x15bc18c080c0,4,47),(0xf074b0c44f8,7,44),(0x885c70d2ff0,11,33),(0x68aa65d8388,13,14),(0x1803fd80408,13,33),(0x29ce14958cb8,13,35),(0x1b822161ca56,13,44),(0x45435373204,13,48),(0x120b046ca96e,13,51),(0x4d277a7280,14,25),(0x182fbcf2630,14,33),(0x2014c2ce83c,15,35),(0x26aee51e2c0,16,35),(0xbcd82707c8,16,50),(0x3e7bb39368,17,50),(0x1bf8c5ed330,22,50),(0x3e9e449ea90,24,24),(0x255761f1670,24,32),(0xa1b19225e3c,24,34),(0xd14a4ed2f04,24,36),(0x2badcb1c0,24,40),(0x953f398ce0,24,42),(0x5d279ce63d6,24,43),(0xecad58d675c,24,44),(0x29f9f9d8d2a,24,46),(0x2b719d2f5c8,24,50),(0x7d6985c5b22,24,51),(0x4b89a93650,25,27),(0x3c7d1a3e660,25,29),(0x4744f94f7ec,25,35),(0x96f818ea978,25,44),(0x96f818ea978,25,51),(0x211888e06174,26,35),(0x7ea909b28,26,39),(0x41ccdb83330,26,44),(0xc4e7c38943e,26,48),(0x9510726bc20,26,51),(0xbcd82707c8,28,50),(0x240f8e8ec30,29,32),(0x42ef2666618,29,49),(0xb2f1f771e5c,30,35),(0x2870b713cb8,31,35),(0x10b1c82c5788,31,44),(0x3cc99003930,31,50),(0x73aab3736a0,31,51),(0x1b2f4135044,32,34),(0xf810c7c35fc,32,36),(0x48ef2d4a0,32,41),(0x1965230afea,32,43),(0xf2201afbbd0,32,44),(0x42888bb1de,32,46),(0x90ff81f20,32,50),(0xc757059d3c2,32,51),(0x8d776abe680,33,34),(0x68a52769782,33,48),(0x6a1ccac0020,33,50),(0x3b038c326e8,34,49),(0x23eb187fbb2,35,39),(0x37709baba70,35,40),(0x1a051f28acb0,35,44),(0x14eabbfffe78,36,49),(0xf24fb21ce4,38,51),(0x1cabed4eb0,39,50),(0x559ba95ecc3,44,44),(0x1a2bd7cf31a0,44,45),(0x27fe77f70c86,44,48),(0xab3752bd986,44,51),(0x16692e23122c,45,51),(0x6167f12ef44,46,50),(0x2342e97c7c12,48,51),(0x559ba95ecc3,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10634 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10634

namespace W113Vega13.C00.N10638
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10638
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10638.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xe0c42b6212e4dc8,0x2000100111100,[.raw 2 0x3fdf55f 10 0x130020132012f012b06]⟩,⟨2,0x6d3fcf907eae50c,0x1001010200110,[.raw 2 0x1f77fd7 22 0x131027d3404290128322432233220321f0a1d019611]⟩,⟨2,0x3422b7551280a0,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b0201320130012f06]⟩,⟨2,0xd3f9605dfa2ba8,0x2111011000011,[.raw 2 0x3575ff5 10 0x132012f012b06013002]⟩,⟨2,0x257cffa58aceac8,0x110211000111,[.raw 2 0x35f5fd5 17 0x5330a240220021f041b02190f0d012e02]⟩,⟨2,0x1725b767c0ac80c,0x1001000211001,[.raw 2 0x1f7fd7d 27 0x134020f331e310a25322414230e200e1e081d081b061914074117]⟩,⟨2,0x49b7bf818fa1410,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0x3926a83be49aa24,0x1001000111002,[.raw 2 0x1f7f57f 17 0x1340205330a240220021f041b02190f0d]⟩,⟨2,0x264f8316134956c,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x153510b9a240ae0,0x110101211001,[.raw 2 0x35ddd7d 22 0x7d3404290128322432233220321f0a1d019611013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10638.length) := [(0x9d9e4d522736ea68,2,36),(0x650ca450db76678,3,25),(0xbe158adf110b2fbc,3,48),(0x350ff96002061ad0,4,29),(0x92165c1c702b0bb0,4,36),(0x4bc7bc35028c24c,4,39),(0x161323186279d58,6,13),(0xbcfdcccd818ad0,6,33),(0x32305191b783c28,7,27),(0x101600d54ce80c4,7,40),(0x11cebf8c23d4cb88,13,35),(0xbf95fe60c45054,13,39),(0x108afd6bbdf7f21c,13,43),(0xacbe60001243c78,13,52),(0x1310d7264c65a780,14,35),(0x2e54b0f44d559e0,14,36),(0x1e273ca1e3e2624,14,43),(0xaafe765eb2e5444,14,50),(0x52988cdfc97bba8,14,51),(0x3a5add34a5a7228,14,52),(0x6e9914008339478,15,35),(0x36f9e08e6c645e4,15,52),(0x36f9e08e6c645e4,16,49),(0xb292e2433a2f30,17,35),(0x2fb19442f4d7b20,18,32),(0x1d8ea24f8821ba8,19,52),(0x8fe1bc1b65b68c4,21,52),(0x4c19cf540f968a0,23,49),(0x355089537ab1b20,24,29),(0xae1df1f7a72c58,24,30),(0x794bfe5b75a7aa0,24,34),(0x2f1c31c25b0ea818,24,36),(0x802da960f23270,24,40),(0x36fc2551e1f14ce,24,44),(0xbbcf8aabe7753ec,24,46),(0x17ff8c80c8565c10,24,49),(0x177339c11d687e8,25,25),(0x53b6def39cb5df0,25,33),(0x2c04ae9dd7720c,25,39),(0xa0daa8630f6ca2a,25,44),(0x462b639b80dfb60,25,49),(0xe0d64c714ce48c4,25,50),(0x399712974e90678,25,52),(0x166b6a7f8b4a4768,26,35),(0x9c0a84666c36bc0,26,36),(0x128501ef8e6e0ac,26,44),(0x345d59eba84e640,29,32),(0xad8386f03d43810,30,49),(0x351dae0e20dbe78,31,31),(0x710d15e7be8b1c0,31,32),(0xde91e58de448a80,31,43),(0xf044af5beb81084,31,44),(0x4e89b57a4835a98,31,50),(0x5012095748263f8,31,51),(0x20fd1071d8e876c8,32,36),(0x1116fe181981d70,32,39),(0x14103e264091f98,32,40),(0xd9f6f8b2a53fe0e,32,44),(0xd64adc90e9650b8,32,52),(0x9ad5a6d3f545f20,33,35),(0x9d98ba033b280d0,33,36),(0x45d86c327b4a2a8,33,43),(0x547f0016690f034,33,48),(0x14bd313d4c2495a0,33,50),(0x89bd78493749ef4,33,51),(0x32958f4d6f9fa38,35,38),(0x1652facedb7d6b4,39,49),(0x15b921b8c7b598,39,50),(0x250c78a69e4e216,40,45),(0x13f1f4d32e5ec6c,41,52),(0x5337a714d2c512a,43,44),(0xff927c00aec27ff,44,44),(0xce55f283e1e6984,44,48),(0x13fc1052e61ffc9e,44,49),(0x2f251b939c9f5da9,44,50),(0x1142e82443bc324,46,49),(0xce55f283e1e6984,48,50),(0x36c1254c1e0ba90,49,49),(0x1c842b55ebee2c50,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t10638 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10638

namespace W113Vega13.C00.N10640
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10640.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4a580990da17f1b660a,0x1001010110002,[.raw 2 0x1f775ff 8 0x13502012f020304]⟩,⟨2,0x1731867e665a76989e8,0x1001010210001,[.raw 2 0x1f77dfd 14 0x135020134012f012e022302030a]⟩,⟨2,0x4501d33e54d06a3679e,0x1001010200110,[.raw 2 0x1f77fd7 21 0x131020535052c0a240a230420021f021d02120a11]⟩,⟨2,0xe90a41a4fcdc7e461ea,0x2000100111100,[.raw 2 0x3fdf55f 10 0x130020132012f012b06]⟩,⟨2,0x118e96841ea22c2340e,0x110211000111,[.raw 2 0x35f5fd5 17 0x1e351e34052f012a0a210c1f3c0d012e02]⟩,⟨2,0xf77f1e0ab0248e007a,0x2110011000111,[.raw 2 0x35f5fd5 8 0x133020604012e02]⟩,⟨2,0x50ed87b9390b61dd3e,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b0201320130012f06]⟩,⟨2,0x548602858b6a8f04208,0x2111011000011,[.raw 2 0x3575ff5 10 0x132012f012b06013002]⟩,⟨2,0x444d57f433fa9e39d1e,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13302012e020604]⟩,⟨2,0x10c2fb233c1cb0ea0d8,0x110211001110,[.raw 2 0x35f5f57 12 0x1340203040135012f012e06]⟩,⟨2,0x9198bf75a9bc67c4838,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x135020134020304]⟩,⟨2,0x72d641201a448789ed2,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0x14e6317df55b9164064,0x2001100111000,[.raw 2 0x3f5f57f 8 0x12e020133020604]⟩,⟨2,0x4a88baea764cbf41a14,0x110101001112,[.raw 2 0x35ddf57 8 0x12f020304013502]⟩,⟨2,0xec3c657aec46608e3e,0x1001200110001,[.raw 2 0x1f7f5fd 12 0x135012f012e060134020304]⟩,⟨2,0x38ef8e7ace3ee30eb2e,0x110101211001,[.raw 2 0x35ddd7d 21 0x535052c0a240a230420021f021d02120a11013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10640.length) := [(0x133de72a479bd8480e4,6,39),(0xa751d749072dbe35c0c,13,18),(0x767b0636086d72c40d4,13,29),(0x62bcbff5dccf36af0854,13,35),(0x13f508dff91effbc9810,13,44),(0x416d997661d97bee262,13,51),(0xb28a236fbfdf555400,14,25),(0xa02a19e7493591c7854,14,44),(0x891e9bf4bc73f79ecf4,14,50),(0x55b387a5b34a0d0e8a8,14,51),(0x206ab3123e9900c03adc,15,35),(0x151bd3e8014d44bded20,15,44),(0x44186e1037258b48004,16,32),(0x218caf02ee81c559570,16,33),(0x1823081f939eae74fc,17,25),(0x29d55a0489a12364194,18,33),(0x13f31e528c74a8a6312,18,50),(0x3580f0f3f733863600,19,24),(0x53001c4307615d66670,19,32),(0x6e7e20a7a0eaa741554,19,33),(0x5bc57073e5e261a9766,19,50),(0x1deb7c9ec0f78284ff8,21,25),(0x3a00633d221f7683f80,22,50),(0x69ece727d298f475b78,22,52),(0x1fe23c3a2d6497fe988,24,29),(0x20c6811e0cc4711fe3c,24,30),(0xa6566a9e2a638a23744,24,34),(0x2fbc9e5ec7fd1110b32c,24,36),(0x3c77ba4af2d7eacea8,24,42),(0x2e7feb0c50d9825801cc,24,46),(0x5697eeb2d7a799643a4,25,29),(0xf479730731be74c7d24,25,43),(0x123d8c02d317c2e9aa8a,25,46),(0xc9b2cdd5dfecd759190,26,35),(0x759ad109d67658e13a8,26,44),(0xf9989db039a988b09d6,26,46),(0x105af892300604b285e2,26,49),(0x2b804008a6323dba7e8,27,43),(0x6a50cc39950ef1af9dc,27,44),(0x55f548eebbc65465910,28,32),(0x44bb13d45306d046a98,29,32),(0x379affa8df3f34135ec,30,44),(0x13b438ecd2ccae57d6dc,30,49),(0x622aaffe1306862c648,31,31),(0x1053eb51fbed8c6f79f0,31,32),(0x52cdd87263f5a2cad2,31,38),(0x1dae3a3f6541f1a57e94,31,44),(0x915072fe5d8f4568ac,32,39),(0xe6ce5c0896ffdfcf1a,32,40),(0x71eef05896285586fc,32,41),(0x4cc06f474b0c73d00,32,42),(0x6dc688c68427676f964,32,46),(0x119739fbb0682af93d52,32,47),(0x2ed0496a0296c14846,33,39),(0x19c563828601a8ad0c88,33,46),(0xe13268916b4bba07696,33,47),(0x1963bd91b53bbbb9e786,33,51),(0x149bb9c877e3ccd52c8,35,38),(0x8f45cf45b864be7a47,38,44),(0x218b9a8f294aead8191,39,49),(0x376bb6c093e1219285,39,50),(0x826ee648f01eae84a2,40,43),(0x6883d1954614b1ce18,40,44),(0x194278cf25f96b9d53e,40,45),(0x96a16a7c31e239fdf4,41,49),(0xd231e998fe5d9ddb9e,41,53),(0xfcf067846c8d85d477,42,50),(0xfb8af38ac3ea5eabab,42,52),(0x4712dace93fa0d085e5,44,50),(0x15efd8a9794093c8ef90,48,50),(0x76d0f3030be68a94cd6,50,51)]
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
theorem conclusion : AffineWireTree.Solves t10640 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10640

namespace W113Vega13.C00.N10641
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10641.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x884194f10,0x110101002110,[.raw 2 0x35ddfd7 6 0x13502012d02]⟩,⟨2,0x1bc48e64c8,0x110211000111,[.raw 2 0x35f5fd5 17 0x5330a240220021f041b02190f0d012e02]⟩,⟨2,0x7818c557e8,0x2000100111100,[.raw 2 0x3fdf55f 10 0x130020132012f012b06]⟩,⟨2,0x501372d18,0x1001010112001,[.raw 2 0x1f775fd 6 0x12d02013502]⟩,⟨2,0x194a3d3818,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0xf9f340a18,0x1001020111001,[.raw 2 0x1f7f57d 6 0x12d02013402]⟩,⟨2,0x5f4a054ca0,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x26e2f4c848,0x2111011000011,[.raw 2 0x3575ff5 10 0x132012f012b06013002]⟩,⟨2,0x25d76f0070,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10641.length) := [(0x7b378afce8,3,50),(0xcf401e8290,4,18),(0x15cf8040e60,4,29),(0x24257fb9aa0,4,36),(0x12ca10450,4,40),(0x10c43d8a5b8,4,44),(0x7916ab7f4c8,4,46),(0x3ca8e9caa48,4,47),(0x387af896b58,6,50),(0x465516fe68,7,46),(0xdd5f3e2a0,13,18),(0x169e19f550,13,29),(0x31aceb98930,13,35),(0x37dd667668,13,43),(0x299adb8ddc,13,44),(0x330e3af930,13,53),(0x407f1e7520,14,29),(0x1b0f4c7eb0,14,43),(0x22aedf41b8,14,50),(0x5c4c08a2c0,14,51),(0xc6d473c710,15,35),(0x26b3a5b188,17,35),(0x1d27c6b850,18,25),(0x46ceb3d890,21,49),(0x3610553200,24,34),(0x150b7facb30,24,36),(0x384f38d5c,24,40),(0x3c1e0dc1ea,24,44),(0x2fc3e73cc0,24,46),(0x16f2fac6fd0,24,49),(0x12c9de3d300,25,35),(0xd1248bf6e6,25,44),(0x30a7e64fd8,25,46),(0xe79d15aa88,25,53),(0x143ea7a1938,26,35),(0x1e78766178,27,49),(0x5a2ee1a810,28,52),(0x2073ec3f90,29,32),(0xfa0dcebe88,30,35),(0x4e4b6daa30,31,32),(0xd5e246a290,31,35),(0x10542c78998,31,44),(0x5a2ee1a810,31,48),(0xf316ae3940,31,52),(0xa60c91abb0,32,35),(0x6552b07ae0,32,36),(0x3f6cab2d0,32,39),(0x8fc07efec,32,40),(0xe8ec37b61e,32,44),(0x14166549b30,32,46),(0x3cca990af0,32,49),(0xfc413bd768,33,35),(0x15983e30520,33,36),(0x45617bc2e8,33,51),(0x1e3578ebc00,34,49),(0xc1e5fb048,35,38),(0x1420c029c58,35,50),(0x33a7f17aae0,36,45),(0x1bbe32efc2,40,45),(0x1061d156b6,40,49),(0xacfc3ce674,43,43),(0x40a705c098,43,49),(0xcd8d8f973c,43,53),(0xaba071f3ad,44,44),(0x13a448a875a,44,45),(0x13d12a1d1e6,44,48),(0x1b93f9ca965,44,50),(0xa90251f59e,44,51),(0xc13d3ce5a2,44,52),(0x924ba4990c,45,45),(0x95480c307c,45,46),(0x652cb6f454,45,49),(0x12fdc59c790,48,50),(0x25fb8b38f20,48,53),(0x60a2edcf44,50,50),(0xb63899fff4,50,51),(0x14632095384,50,53),(0xa9b86611d0,51,53),(0x41532c9d38,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t10641 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10641

namespace W113Vega13.C00.N10643
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10643
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10643.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x11c78e471599b8dcbd39c,0x2000100111100,[.raw 2 0x3fdf55f 10 0x130020132012f012b06]⟩,⟨2,0xda016c3e648553e222e6,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402012f02]⟩,⟨2,0x64c21bbf60fa53300b28,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x5c13d0a0442449488a36,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e02012f020704]⟩,⟨2,0x49f330487a0527e06e4a,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x10bdd46babf4a2e075bc,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b0201320130012f06]⟩,⟨2,0x1323e8e8a3866654c6d8,0x2111011000011,[.raw 2 0x3575ff5 10 0x132012f012b06013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10643.length) := [(0x55b085ccf53a5a38aa30,4,18),(0x1fbc6bcee396a1edc65a,4,39),(0x3877dbf5dfe8d03ce0b8,7,42),(0x82765d9304a910528bc,13,13),(0x66890e1ffebc33b8cc8c,13,17),(0x14662154c12a4b1ba39c,13,18),(0x20540491a03dcf3c7974,13,29),(0x3e325aa176f728f6f7cc,13,33),(0x343bf86a9e19c412eadec,13,35),(0x15e663b6ca1d95ed80e,13,39),(0x1c083683fa8f19f30a8f0,13,44),(0x17d03cbe97d9d7193c4ac,13,46),(0xf48f16b98d685922ef36,13,50),(0x80185f3198272f89d858,13,51),(0x3aac19ff80d72c823f64,14,14),(0x302f54c616e3b96ad154,14,35),(0xe2a3bbe857498531753a,15,44),(0x71ebe70bbc83d135aca2,15,51),(0x3fe3a5949d24a87b5d0,16,31),(0xa46b5f2273774db6c078,16,35),(0x1dbb6696551d83e0fe40,18,25),(0x281162c0c2c8585be538,18,32),(0x51b5bbea31d503bdab8e,18,48),(0x57ced83ccf280a72118,19,32),(0x962b5fce8b0dd73e5250,19,35),(0x10f0e765c8be094e9ec78,19,48),(0x3cd00e8f8cdbb9447b8c,19,50),(0x8f031f60d2bce33c52f0,20,36),(0xca3a7ac3f5016b78e24,21,50),(0xf01162968f9e4da1752c,22,36),(0x3c033fe4236c8091476d0,24,34),(0xda0651471e205bc6c6a0,24,36),(0x40eb6181055c65a1e10,24,40),(0x2e9bedb96fb12e71d4c38,24,46),(0x107223c8adb618aac38e4,24,51),(0x4564b67478eff95b7da4,25,29),(0x12959060c86fa021b198,25,33),(0x18d510a26c72a93fdcbaa,25,44),(0xd244b4d2579b164f8772,25,51),(0x4e8a54144a4a8d21deb50,26,35),(0xf794f70e1f6e3d6a298c,26,36),(0x4c214e1a6ac1d11d5faa,26,50),(0x53d38dab948b746ef54c,27,34),(0x3c71fa7141f671eae6a,27,40),(0x1aa51cb548fad1c6784de,27,49),(0xf71bac00dc7f714a1374,28,36),(0x66727281fd43c41713a8,29,29),(0x49c671e84e7a54db3760,29,32),(0x12a46138ce65e05efac8,29,48),(0x569e4574658531620dc,30,31),(0xa5b214956a91db4d8788,31,31),(0x836331fa73565b0f2ffc,31,35),(0x2eb7a4647eb244e42e86c,31,36),(0x12467da0857cac87f9a,31,42),(0x462a989c5a2e1e878182,31,44),(0x195175e390fbbb69a68,32,39),(0x98e17d09bc41a302f0,32,40),(0x9ca951e3051a2acc18ce,32,44),(0x59f6b8ea356dcf04545a,32,46),(0x4b9c37b8277fd2ca2442,32,51),(0x4fffd392d476666b2cc2c,33,35),(0x5e4cd243762a73b849984,33,36),(0x626987445d747c0f5790,33,43),(0x100d4e13b6136b57dca0e,33,44),(0x12919f700a22b9143712e,33,46),(0xbeb9cedcdf2d0ccf283e,33,48),(0x128bdd80f04ae0fc22528,33,50),(0x14927ecfb0401aefc0a4,34,40),(0x80cbb6babb82b36df704,35,39),(0x6b34fd0a5dc64a92712c,35,40),(0x463a981ad95ca7ebaba2,35,41),(0x8b49989bf62e22d20,38,44),(0x42ee33244744999dd2a,38,51),(0x2bb5c610b84928d1ace0,39,48),(0x1ef857a51a03edbf12,39,49),(0xa05cee483bc6bf38c16,39,52),(0x1ef857a51a03edbf12,40,49),(0x2da65c242d8ac7fa0c2,40,51),(0x10652ba5fd3ed0d9fff,41,50),(0x10e3252dccdea53e29b,42,49),(0x58d5de09a394dd956e2a,43,44),(0x2c6d6080dd61898379ec5,44,52),(0x7bfe39e51d0866ee49c0,46,48),(0xa3887a893ae3cc6de325,48,50)]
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
theorem conclusion : AffineWireTree.Solves t10643 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10643

namespace W113Vega13.C00.N10644
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10644
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10644.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1ee00296bebb959b76,0x2000100111100,[.raw 2 0x3fdf55f 29 0x1300201aa345532552c04280427061f2219061606136c0e2e0d03d617]⟩,⟨2,0x19bb403949f16a1c4,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x6baf1e02b1332cd4c,0x2111011000011,[.raw 2 0x3575ff5 29 0x1aa345532552c04280427061f2219061606136c0e2e0d03d617013002]⟩,⟨2,0x5ac679462f8361542,0x1001010200110,[.raw 2 0x1f77fd7 15 0x131021e34052d01280c200a1a1e0b]⟩,⟨2,0x72481d6e0dcdc2986,0x110201000111,[.raw 2 0x35fdfd5 19 0x12f020a3405330532052c02190618020f0f0f]⟩,⟨2,0x145316ae6664083f4e,0x1001010200011,[.raw 2 0x1f77ff5 26 0x1340131012d06012a012901280127012614214620141a01af11]⟩,⟨2,0x2f639d8fb3c2574be,0x2100100111000,[.raw 2 0x37df57f 12 0x1340132013006012b020204]⟩,⟨2,0x7d3885dc234991cce,0x1001210111000,[.raw 2 0x1f7757f 19 0xa3405330532052c02190618020f0f0f012f02]⟩,⟨2,0x1e73854667c32700a,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0xca533496efc822dc,0x110101211001,[.raw 2 0x35ddd7d 15 0x1e34052d01280c200a1a1e0b013102]⟩,⟨2,0x32eb318339d8a4ddc,0x110101011021,[.raw 2 0x35ddd7d 19 0xa3405330532052c06210219020f0f0f013102]⟩,⟨2,0x72817ea43a8043716,0x110101001021,[.raw 2 0x35ddf7d 10 0x1340203040131020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10644.length) := [(0x139d0d5232d16a7c,2,39),(0x176371db320fd92f2,4,39),(0x5a535b363d0c9dfc,4,40),(0x24b608216e1a073c8,13,13),(0xebd7a6f8f04cad70,13,14),(0x3ec66c821e3134dbc,13,18),(0x8ff80156c60586be0,13,25),(0xc73b056e4054824e,13,39),(0x1f8e754b7198ececc6,13,44),(0xf5895f85f782b5b38,13,50),(0x62adc7389c94bad60,14,14),(0x3ca7218501cf2110,14,19),(0x20cbd2c7aba6be98c,14,22),(0x55a1e18cec938e34c,14,25),(0x4b943c4022f481ec78,14,35),(0x7a27f244a529684a,14,50),(0xfe1b5be2a2e05d12,14,52),(0x29344b9a4244531f0,15,31),(0x46ae5e0f32a731bdc,15,44),(0xa4234d8519e81198,16,31),(0x44d6300be090deebe,16,45),(0x6d54f56eb2071cf2c,16,50),(0x1e2f98ac6130f3b6e,17,48),(0x5cf6c0e15d77aff6c,17,50),(0x8979bd136fbb4f5c,18,33),(0x23b1803d143f62968,19,50),(0x44d6300be090deebe,20,48),(0x59e1dd2acaa2f6224,21,44),(0x56ae2d94ea58953a8,22,25),(0xcbd61dce6fc67fa5c,22,31),(0x1267f5854671abcbe,22,44),(0x18b70c11c47cb12424,24,24),(0x7053440885f5a54c0,24,30),(0xc8bd2ac6a9a735714,24,32),(0x2c1ad3dd2810571d6,24,46),(0x1197d4f9861af57d60,24,48),(0x13ca0dff994a8a191a,24,51),(0x588526975380ac5c5a,24,52),(0x330ba5bfed1b6fd04,25,25),(0xaba2a6a5e7fd1ae20,25,29),(0xd241f9b2940cacbb4,25,35),(0x20a26f76ae5bc5d58e,26,44),(0x1a99399a0779221bba,26,48),(0xd99629a623f792594,26,49),(0x13eefeaf05cff46a0c,26,50),(0x9228778d1a2a2d4c,27,31),(0x28b1505cb78cc982c,30,44),(0x29692bab327271aa,31,39),(0xdc4e6974e468898,31,40),(0x1ac9928c2662c2bba,31,44),(0x332c020ba008a4522,32,38),(0xb83ff8fbcba832a8,32,39),(0x14be28b9d201d518c,32,40),(0xa06e6f6a40f1e3ca,32,41),(0xeae75ad14a9ed62da,32,43),(0x1c40eb8a032ca353c,32,46),(0x46ae5e0f32a731bdc,32,48),(0x243b978068e13aed48,32,52),(0x1f37cf0e04a2a94c,33,39),(0x14032b0257e9bcb8,33,40),(0x44d6300be090deebe,33,48),(0x24d3def21c7fd0b3f2,33,50),(0x5715df41eb43630bd4,33,52),(0x21152985898665cbc,35,41),(0x205e81892e388bd22,35,42),(0x34daa866d0ca2db63,38,44),(0x423f00a3af173a11,38,48),(0x26cf0c1b2a94d37dd,38,50),(0xb8f46f1fad93bf36,38,51),(0x2d07cc4b74d35575,39,44),(0xec6f8cbf53f609f4,39,49),(0x221ce6cd78dd0b07,39,50),(0x2bd1157d0a0f0dd2e,40,45),(0x62e7bc38619a3b12,40,50),(0x226dbd65c8bd25024,41,45),(0xa64b5d9d90b07aac,41,51),(0x21058749b8d8b57f1,42,49),(0xbd15d66a0b16d3664,46,48)]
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
theorem conclusion : AffineWireTree.Solves t10644 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10644

namespace W113Vega13.C00.N10647
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10647
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10647.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x12b8376b93a5237dcb6a,0x1001010111200,[.raw 2 0x1f7757f 6 0x13402012f02]⟩,⟨2,0x2b0598f6ef79d6efdadf,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0x5b6072c4f4e4b473e66,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0x270f2fda2a6548c2633,0x2100100111100,[.raw 2 0x37df55f 8 0x130020b04012b02]⟩,⟨2,0x42586768f7a383b0566,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e02012f020704]⟩,⟨2,0x139811dc49094477b660,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x171bfd1106ef33b0ed88,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩,⟨2,0x2785d87c27b874ca3c2,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020130020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10647.length) := [(0x59199342bdd3a8cf51ac,3,13),(0x32908d234394e907c6c,3,25),(0x386ce86ee623cbcee6,3,39),(0x5847f95beaf7b0fb954,6,13),(0x6f573bdde974524ccbc,6,25),(0x1457dc659bab523f5d8,6,43),(0x4426e6f86718e0a5b75c,7,50),(0xe2d9403826cbcbc9a8e,11,15),(0x3e141fc479bb3502ea0e,11,17),(0x407f4b5e532becc84554,11,22),(0x229c39a3003305feb4d2,11,26),(0x55d8274ef6a7f26ffa42,11,33),(0x19782156114b9ff98d0,11,38),(0x35cf1525d72f5c737b2d,11,48),(0x2d271abbc9409a4d048,13,13),(0xa7ae6fcf1cb8c0d7750,13,18),(0xb47d9677e40f578ab34,13,29),(0xcdb7176b949365267b28,13,35),(0x1e4f73d9c3547927fdc,13,39),(0x4938454669be7f9919e8,13,44),(0xf2fc3ed557e66833a0e,13,46),(0x3cb7241c965607967e4,18,25),(0x42f8298d673826d09b4,18,32),(0x1efacfa2628b4ff4e20,18,48),(0x3a345ae61c16187ffea0,21,35),(0x1060440f65c2eb70477a,22,51),(0xafff52b72df98b9330c,23,36),(0xf8e1f90b25a77e406c0,23,51),(0x4918b9f89db9c70f6f1c,24,34),(0x30e918a14cb98d99603a,24,46),(0x1387d0bb2d73d08ad12e,24,51),(0x31cabb6028851a053a4,25,25),(0x959a3af5f6ad9dd22b0,25,33),(0x14f21a4293cded4ced7c,25,35),(0x24e955ed386bcf73c2f0,25,44),(0x3d7ff76e1dc913d49bc2,25,46),(0xb24208b991a66458c14c,26,35),(0x6712a8b600dcec997db4,26,36),(0x24810cfc3dc4c0f7958,27,40),(0x6fea91c730d61385b128,27,49),(0x3f75c89d006e96c7fef0,28,36),(0x1068a080dcce64d5cfd8,29,29),(0x156cb95cdf3d0502ee00,29,32),(0x20980393efe1732e2e,29,38),(0x94aacf3a7ccb0b28824,29,48),(0x84163837229145bfb5a,29,49),(0x1c8c0bf50dca47247cfa,29,52),(0x5a04fd9f12536b7f68f0,30,35),(0x667b05b7cb18ed2dc7e,30,45),(0xf037da6bfa1ccd8c8f4,31,31),(0x7e92b6c7bb5ff4e8d40c,31,35),(0x23a18ad96e4e7e69a8c0,31,36),(0x12d65f81fd982be54dc,31,40),(0x372910f62b02a7e292a8,31,51),(0x1ad58d9b3c8202a183ec,32,36),(0x108d93bb6d299c12830,32,39),(0x7b5fe0d920d4f1da08,32,40),(0xc4204e299eac8b605a8,32,43),(0x101f97f67d6c929202ea,32,44),(0x8a45f400df533b7c6a04,32,46),(0x3d674c2558387276a250,33,35),(0xa629f94f465418ca8138,33,36),(0x20152978f20b151cea00,33,44),(0x3b8ad2f3e8c3840056b4,34,34),(0x8b907a4655de3628cc,34,40),(0x3608fc608289c1bc280c,34,45),(0x73d9f7246acff02bf68,35,38),(0x690e4f659a3003d54ae,35,39),(0x804cf2acc13b7c8db72,35,40),(0xb4fe8a731d2124cea4,35,41),(0x2027b2b0e95519a02ff,39,45),(0xa3ae2e316a1271cac34,39,48),(0x1390d79743944cbc3e0,39,52),(0x53fe08ca5e13512c6ea,40,45),(0x1fb9a9f9f7428c4b5fd,40,49),(0x1f5caeb2baa31174b43,40,50),(0x384014670b33d147f23,42,51),(0x3177b408ae055ea3c218,44,48),(0x809847bef953dc184f9f,44,52),(0x395872c37b209c6a3c4f,45,46),(0x11b817970ffd340dc2df,46,46),(0x3eed6d7f8dfc134423fa,46,48),(0x816f9dfdb4256264e68c,46,52),(0x1779badd418cd533dbdd,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t10647 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10647

namespace W113Vega13.C00.N10648
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10648.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xd906602261172cda,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0x3c45b66cdd17eab2,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0x1b3ebc8cb8c2da02,0x1001010211001,[.raw 2 0x1f77d7d 27 0x12d026934018231012a0a213e200a1e0a1d0a150a130a1001b415]⟩,⟨2,0x2106f9e0245510b0,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x31a0c1ab0aed4448,0x1001010200110,[.raw 2 0x1f77fd7 15 0x131021e34052d01280c200a1a1e0b]⟩,⟨2,0x7c3620350b05650,0x1001010100120,[.raw 2 0x1f777df 25 0x131020a340533052e052d042102200219020d0a0b0a030f15]⟩,⟨2,0x439bb147948301fa,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0x2e1a684d71af9b2c,0x110101001021,[.raw 2 0x35ddf7d 10 0x1340203040131020404]⟩,⟨2,0x28465f3ea21b9a0,0x10201000111,[.raw 2 0x3dfdfd5 10 0x13202012e020b020706]⟩,⟨2,0x6ed5f3716bdb514,0x110101211001,[.raw 2 0x35ddd7d 15 0x1e34052d01280c200a1a1e0b013102]⟩,⟨2,0x302b00a6012080e8,0x1001010200011,[.raw 2 0x1f77ff5 26 0x1340131012d06012a012901280127012614214620141a01af11]⟩,⟨2,0x3b1095337366bfc,0x10101211001,[.raw 2 0x3dddd7d 29 0x3734193337321430052e552d192c01282c20081c141969170131020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10648.length) := [(0x2daa5c162b31c80e,2,40),(0x1c323a6999981a738,3,13),(0x6f25dd33ad37fb88,3,17),(0x78c82130c4ce11a,3,39),(0x1d3249b74117256e,4,39),(0x84cb73e52d8d988,4,40),(0x1ccfbb710ec72104,7,28),(0x7b8687c44cb42cc,7,42),(0x2221fc27d61537ac,11,14),(0x1ccfbb710ec72104,11,15),(0x138c042c46fccdb0,11,17),(0x1d8e41bdebcd8e8,11,26),(0x2091c53d207ff59e8,11,33),(0xc5b0ea707047efe,11,38),(0x3d413dc9f1f0f3f8,13,13),(0xd935cea315ac7d8,13,17),(0x56c6ffa9654f6ec,13,25),(0x26c4d14fb714e0984,13,35),(0x834867b0890e9e,13,39),(0x1031e011c173507a4,13,44),(0x25f4de87dcbe49cc,14,14),(0x1ea80b95cffddc5c,14,31),(0x189fd7ad5c6883a98,14,35),(0x613408ea1f0f5bc0,14,49),(0x11f54f1056df53cf4,14,52),(0xe67ddb887639082,16,45),(0x1a446efa52972664,17,17),(0x603f1a857ba3186,17,38),(0x18acceacfbad09bc,17,46),(0x2c18aaa99a2f4bac,17,49),(0x4bf0066642c35934,17,51),(0x2782d413c73e05a4,22,31),(0x258b4329611f3bea,22,45),(0x12f41d7e64db2e4e,22,51),(0x4b52a4c7c9993558,24,24),(0x226c61c015377d94,24,32),(0x7f7bc9323852362a,24,46),(0x11c0ca124f38ad166,24,51),(0x22e047500be8ecf34,24,52),(0x4e10d89cd0a0b0,25,25),(0x72c8475cb73b3530,25,29),(0x12752ea014101bec,25,35),(0x1a1e6288b1e4734,25,38),(0x7dac94866480f0,25,39),(0x28b340f1cc5ef5a,25,40),(0x34a26ca04a2f9b2,25,43),(0x97256a7789b46cc,25,44),(0x9c60216237e66d8,25,46),(0x16741739b13a36a6c,26,35),(0x11ef4b267ca1404f8,26,48),(0xb1751a814a5b4656,26,49),(0x2e0ca091275dd7b4,31,35),(0xb8204f4ecb4c6b74,31,44),(0x383fdc27c2b6bd02,31,45),(0x6762cf2dfd5a0842,31,49),(0x4f04f5b9858ac58,32,39),(0x162c6b74ab5c0610,32,40),(0x39486adaa3d1712,32,41),(0x12b6c4c3f3f5d5d0,32,46),(0xd01c9abeb0c77832,32,51),(0xfd934b40d271a33c,32,52),(0x54752b01263490,33,40),(0x45fa0c471716134,33,44),(0x48ef008e00ca0b9a,33,51),(0x17a6dd861ae00434a,33,52),(0x2c2c6dd495a2001e,35,39),(0xa6838b7a44185f0,35,42),(0x89ba2edf0b4a940,38,49),(0x10ce3ca0200f425,38,51),(0xa2bbf5911b572aa,39,51),(0x2303fd6737d9d510,40,45),(0x82c42ce14dd1612,42,49),(0x2403aa4d5278e945,48,51)]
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
theorem conclusion : AffineWireTree.Solves t10648 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10648

namespace W113Vega13.C00.N10651
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10651
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10651.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1d18905891bde45e22,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x359fb964c1049bdbb6,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0x540e6826b3e6ff04c,0x1001010111200,[.raw 2 0x1f7757f 6 0x13502012f02]⟩,⟨2,0x16ad171ae08b41006c,0x1001010200110,[.raw 2 0x1f77fd7 23 0x131020533052d052c14240a230420021f021d021c0f13]⟩,⟨2,0xb3b1d017c856462a,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0x8b3bdf3b1d192d42,0x1001200111000,[.raw 2 0x1f7f57f 17 0x12e0205340a240220021f041b02190f0d]⟩,⟨2,0xa0a54d243c63aee32,0x110211000111,[.raw 2 0x35f5fd5 17 0x5340a240220021f041b02190f0d012e02]⟩,⟨2,0x9b506eccafc520eb2,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13402012e020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10651.length) := [(0x3d3b0826de44ef2eb8,1,13),(0x1112fc3fcf841de2e98,3,3),(0x20d8f9d87e77069c00,3,16),(0xace6757792f3298464,3,25),(0x3e2b7ea33eabcd59d6,4,44),(0xb7159897e9efbd18bc,4,46),(0x3c3a5e001f45e7bbdc,7,28),(0x67f9542a9b08935714,7,31),(0xbdd59e88ec67548756,7,50),(0x2b61a0a4373aa89ad8,11,13),(0x5678c323378f55d80,11,16),(0x74a60b60b294cc9d4,11,26),(0x4cc87935b7e1c6b33c,11,33),(0x361c47544baa569a8,11,39),(0x1c8d6c5b0cc3e11b8,11,44),(0xa8f3ff8152190b5084,11,48),(0x65a73eb40f5cf34b6e,11,53),(0x47cdbe49167c7cec,13,13),(0x306bc118ec31bebfc,13,25),(0x6a42289b19cd9bbac,13,29),(0x90d85f9e142ecdb9c4,13,35),(0x3449ddd0d2f9b587ba,13,44),(0x21f271488e8e91ab6e,13,51),(0xd72a3f6c53b6977d6,14,52),(0x40fa6f79b59737660,15,31),(0xe3dcecb4178aaf574,15,35),(0xaa2d6e51342d3b378,18,32),(0x93cb3aa329e80d62,18,48),(0x9f5ce1c28b9db8208,22,36),(0x37554bb06993139bbc,24,34),(0x201bbcc11741e8ef24,24,35),(0x97f406dce970388960,24,36),(0x68d705937433aff6d8,24,46),(0x5d9bb1c33c9909378,25,25),(0xb899c274db3394b4,25,39),(0xdbdc13ad5e8719b4,25,44),(0x2735cab5ea086f177c,25,46),(0x18e574050190e8a43c,25,48),(0x2b1a5753e9f034b1fe,25,49),(0x8711892f8692234ca8,26,35),(0x2833239a6a0cb8abc,26,49),(0xdea92d5058278ddf8,27,36),(0xf1a10afabdfb3c08,27,40),(0x2fdf15438d328dcf30,27,49),(0x3584b95fb5e2c381b8,28,36),(0x953bfcb304ad834e0,29,29),(0x625ddff4b6ca152f0,29,32),(0x1c77ffda8b09c501e,29,38),(0x28bcdf62919924a66,29,46),(0x21b6e6e7cbc959133e,29,49),(0x1675824124f7d1e6cc,30,44),(0x21b7c3140598d31636,30,49),(0x2ffe770cfa29feed38,31,35),(0x1b126a58ff49d6b828,31,36),(0x14ac97ff12f8de0c8,31,38),(0x9fc1f2fd7cbb3a30,31,40),(0x6bd4d9872295728d6,31,44),(0x21ccc72e4392b7f9bc,31,49),(0x1121bcdb94528ba20,32,39),(0x22024ba5525bbf926,32,40),(0x3a1190f67932b1084,32,44),(0x200d3b1a297f4b9f76,32,46),(0xacd77dc05f4e256988,33,36),(0x20276cee8d63a07a24,33,44),(0x69e99ec905097c1d6,33,46),(0xd0139553a3910ceffc,34,34),(0xe2f188343e52401ec,35,38),(0x232ab7696022741f8,35,39),(0x99bc78e0f5fd57e38,35,40),(0x1832dfa2082c0fb79c,35,52),(0x906dfec36a0d895f8e,36,50),(0x14319769ffb7f10b2da,36,53),(0x1a94dc5b7537a1c73,38,50),(0x4bca1536cc49ce9fb,39,48),(0x40bc1a642649a269e,39,52),(0xa8cc3add5a1e6d62c,39,53),(0x7a4dc9bc94752ad25,40,45),(0x5b29d1471c4cfa72,40,50),(0xe43cb66d20ba2797d,44,52),(0x917f44a555f74fbd2d,44,53),(0x72a428468716adc46,45,45),(0xe46b62d8661f08dc,51,51),(0x6412159b8ae3d0d37,51,52),(0x19ffb08bfc6ac42d24,52,52)]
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
theorem conclusion : AffineWireTree.Solves t10651 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10651

namespace W113Vega13.C00.N10652
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10652
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10652.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x128c037bb334,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0x46f3614a6dc,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0x14af6095406,0x1001010100120,[.raw 2 0x1f777df 10 0x1310201350204020306]⟩,⟨2,0x48473851816,0x1001010200110,[.raw 2 0x1f77fd7 15 0x131021e35052d01280c200a1a1e0b]⟩,⟨2,0x54929b34c42,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0x105e46a087a,0x110211000111,[.raw 2 0x35f5fd5 17 0x5340a240220021f041b02190f0d012e02]⟩,⟨2,0x5369f31387a,0x1001010211001,[.raw 2 0x1f77d7d 27 0x12d026935018231012a0a213e200a1e0a1d0a150a130a1001b415]⟩,⟨2,0x1445fb77f56,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x489a37d84e,0x110101011021,[.raw 2 0x35ddd7d 10 0x1350204020306013102]⟩,⟨2,0x3c3637924a6,0x110101001021,[.raw 2 0x35ddf7d 10 0x1350203040131020404]⟩,⟨2,0x81520c8fae,0x110101211001,[.raw 2 0x35ddd7d 15 0x1e35052d01280c200a1a1e0b013102]⟩,⟨2,0x28e723dfcfe,0x1001010200011,[.raw 2 0x1f77ff5 26 0x1350131012d06012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10652.length) := [(0x1ab3df87796,2,40),(0xb353114aaca0,2,53),(0x31c74f9a01d0,3,13),(0x352f3b8b980,3,17),(0x75d7aa43d44,3,25),(0x292cb67ac2c,3,31),(0x109e2adcc66,3,38),(0x2cdcb544e30,3,39),(0x21f419438634,3,48),(0x1f1e868b5ce,4,39),(0xaf5e6184e8,4,40),(0xc028510d54,7,21),(0x1dd5f1bbc2c4,7,22),(0x6e10160da40,7,28),(0xf521ea7804e,7,50),(0x352f3b8b980,11,14),(0x222427b4f0d8,11,33),(0x674aed49968,13,13),(0x2454a6a678f8,13,35),(0x528075b2e6,13,39),(0xd4bcee2e60,13,43),(0x341fa71e4c4,13,44),(0x4b9c6935768,13,46),(0xc3c3a759a4,13,51),(0xc66d5132a98,13,53),(0x276b6ef7dcc,14,14),(0x4074d394b028,14,35),(0x664994b668,14,38),(0x37080b06d20,14,52),(0x7d220b88ce8,14,53),(0x414c870a180,16,32),(0xe52cc07d550,24,24),(0x7aac17ecd2c,24,32),(0x29f408c87a,24,46),(0x37080b06d20,24,48),(0x6efd3a34f52,24,49),(0x1a979dc5cc0,24,50),(0x2813d99cb02a,24,53),(0x8de6c294db8,25,29),(0xbdd6ef5f080,25,35),(0x126f8d81c720,26,35),(0x1a979dc5cc0,26,44),(0xf6899fe1bac,26,48),(0x106c6de90504,26,49),(0xa33f51993c0,26,52),(0x2b494f6dc40,29,32),(0x8e433661604,30,32),(0x4781007c1a,30,45),(0x20bc8d410f4,31,31),(0x30602b1e990,31,35),(0x8ee0aeb1e2c,31,44),(0x3b801b0e93a,31,49),(0x37080b06d20,31,52),(0x44934d96e8,32,39),(0xe82454c136,32,40),(0x1a979dc5cc0,32,44),(0x144d0127beb2,32,46),(0x1011457b2242,32,53),(0x1eb41dd0d8,33,39),(0x9cd82cbb700,33,44),(0x66360409ff6,33,46),(0xa1bd3903fa0,33,53),(0x114d4f048dc,35,40),(0xe8ad34c0ba,35,42),(0x1eb0502ac0,38,49),(0x29d45cb535b,39,49),(0x2881316292d,40,45)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t10652 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10652

namespace W113Vega13.C00.N10654
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10654
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10654.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xa9d997558737d9e7dbe2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0x708b1ab9b40e8966fa,0x2100100111100,[.raw 2 0x37df55f 8 0x130020b04012b02]⟩,⟨2,0x11067ea30c5832305550,0x1001010111200,[.raw 2 0x1f7757f 6 0x13502012f02]⟩,⟨2,0x366cfe2e51fc83196c7e,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x431e2e605d25a1846c28,0x1001010200110,[.raw 2 0x1f77fd7 23 0x131020533052d052c14240a230420021f021d021c0f13]⟩,⟨2,0x4c4ee8f5398bfb5e742,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020130020b04]⟩,⟨2,0xd19c48b868c7ded0c5e,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0x13b395104da57a258e2c,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e02012f020704]⟩,⟨2,0x1417e6af35fec37bed50,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0x4e01f6a3477f58eedfa,0x10211000111,[.raw 2 0x3df5fd5 10 0x132020704012e020b04]⟩,⟨2,0x22760e378c1f9e61f44,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0x1122b199c84d61f97266,0x110211000111,[.raw 2 0x35f5fd5 8 0x12f020704012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10654.length) := [(0xa7876123a4528b5e5214,1,13),(0x57884b666e6ca0f9bcb4,3,13),(0x14f9537c918b832413518,3,25),(0x27d62d3e2a0f9276cc,3,39),(0x77907b053120b33776d8,7,50),(0x26a37d46c3079d0306b0,11,13),(0xbc49bc8aac7c18ae45c8,11,15),(0x3416c0a485000e790e58,11,17),(0x3097305f498c4806ce88,11,25),(0xb2d92cc71c84bc681d88,11,33),(0xc7b387bd1515d713d4,11,38),(0x2130dd64c55cf8d4cd54,13,13),(0xce5d15f8a6ffaccc0f0,13,29),(0x17d3f86aac4395eaab9dc,13,35),(0x2e5197e5a2cc01186aa,13,39),(0x940d4a25b44b78900c5c,13,44),(0x7395ebd77e9592c0f134,13,46),(0x46410fe46e6a17e9de9e,13,51),(0x150b441410319dd6b0f8,13,52),(0x11beb4909dbe2af69ff0,14,31),(0x43161f4fc82461112202,15,44),(0x49f1d284cac5d309b48c,15,52),(0x7be91b012f570966650,18,32),(0x398a7ad7b1b65fae9d26,18,48),(0xb44daf49e2c3829f7562,18,53),(0x3a211bd6a9a055e3c35c,21,35),(0xee14481d50c82b11441c,22,36),(0x29696feb5c0f5c3e3fa4,23,35),(0x1e2e8fccf1dc2a13c1ae8,24,34),(0x3557770b7e75e2334b0a0,24,36),(0xc88945942832eb1dec7e,24,52),(0x1748398c592c7ff9ed8e,25,44),(0x1225125a064bf83fb158,25,46),(0xb9ff0ecc408abfb760,25,52),(0x121a79f361bbcfec64dfc,26,35),(0x240296ac16e1719b06b8,26,36),(0x5d778468e299fb9fb43a,26,49),(0x116cdf2c603088410f58,27,34),(0x22a327e074790ae93e2,27,40),(0x2270ea4168940a940406,27,50),(0x655409c1256f2e163608,28,36),(0x7350532af86fcee71d0,29,29),(0x502353abff7a641abb2e,29,49),(0x608ac83cd00c66c99176,29,52),(0x2270ea4168940a940406,30,44),(0x424cee484657d205958e,30,49),(0x36c9690734f59f376808,31,31),(0xa55e8ae6d6bd8d3599a8,31,35),(0x676681956ec364666,31,38),(0x2432f4bacbf657625ea,31,39),(0x2d11bb835964fbb90c,31,40),(0x170632b9302fe3872caa,31,44),(0x1d15691c5b824dfc36d0,32,36),(0xc641c4ceb224dbd708,32,39),(0x59e780fc7c9ce1c9e0e,32,40),(0xe556fa9565ef616c47a,32,44),(0x1adf561df10620560883c,33,35),(0x2bc8def3e5d6b1ebb7ea0,33,36),(0x7654928ce6c2eef484,33,39),(0x5c40db6cc6c4b8e64730,33,44),(0xbfd89926c60d25af0022,33,46),(0xc1a63357394a9a54877c,34,34),(0x95b49e3884b3b2653cc,34,40),(0x6b3aefd3612259a0880,35,38),(0x1eb364750c2df0f41404,35,39),(0x2d6bc6a59336f2bae30a,35,40),(0x3f92accadb90afd7172,35,41),(0xf08638d8baa3c659b6c,35,42),(0xd6c16e88e311f60cd07,39,48),(0x16fabe045c88dbe7ce87,39,53),(0x8d220ce92ce96e376,40,40),(0xf87ada5e301eaec3182,40,45),(0x4ada4f1c4259d9329e6,40,50),(0x13bf3eb39b06951297f,40,51),(0x4edccf53f1e5c516f17,41,52),(0x2ff4b42029e97612f17a9,44,53),(0x2322f8755af02aaf52c5,46,46),(0x8fda331b3c47ef3488df,46,52),(0xe89526bbbaa63d8a1be2,49,49),(0x191f4568988edb69d3ed,52,52)]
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
theorem conclusion : AffineWireTree.Solves t10654 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10654

namespace W113Vega13.C00.N10655
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t10655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t10655.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x30c01c765b508,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013002]⟩,⟨2,0x930b7762a733c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13002012b020b04]⟩,⟨2,0x207e396dd4a22,0x1001010111002,[.raw 2 0x1f7757f 6 0x12d02012f02]⟩,⟨2,0x8536bd57837e,0x1001010211001,[.raw 2 0x1f77d7d 27 0x12d026935018231012a0a213e200a1e0a1d0a150a130a1001b415]⟩,⟨2,0xb7370b49dae6,0x111201000011,[.raw 2 0x357dff5 10 0x1350209040130020704]⟩,⟨2,0xd8e5505a514,0x1001200111000,[.raw 2 0x1f7f57f 8 0x12e02012f020704]⟩,⟨2,0x8380a97ec946,0x1001210111000,[.raw 2 0x1f7757f 8 0x12e020704012f02]⟩,⟨2,0x8f31b131181c,0x1001010100120,[.raw 2 0x1f777df 10 0x1310201350204020306]⟩,⟨2,0x32b14c34d8752,0x110201000111,[.raw 2 0x35fdfd5 8 0x12f02012e020704]⟩,⟨2,0x258c38a92a3ee,0x1001010200110,[.raw 2 0x1f77fd7 15 0x131021e35052d01280c200a1a1e0b]⟩,⟨2,0x9949fe8a0ba6,0x110101011021,[.raw 2 0x35ddd7d 10 0x1350204020306013102]⟩,⟨2,0x1b50b0547a8d0,0x110101001021,[.raw 2 0x35ddf7d 10 0x1350203040131020404]⟩,⟨2,0x1d84ba269ec96,0x1001010200011,[.raw 2 0x1f77ff5 26 0x1350131012d06012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t10655.length) := [(0x4f7a32bdd692,2,40),(0x460674f0aafb7a,2,53),(0x18e1df38cef31c,3,13),(0x934bc52a6c5b0,3,17),(0x466bfef537388,3,26),(0xa44d06d8ef58,3,39),(0xc0188c915cb6,4,39),(0x8cf80fbd53d2,4,40),(0xaac135c9a754c,7,22),(0x1687d7453b9ec,7,28),(0x61d1ae9d405e0,7,32),(0x68cef0997f82,7,38),(0x9302264832e2,7,42),(0x49a5e295362d8,11,14),(0x5f16899d45618,11,25),(0x13cbfe6d5e9d04,11,33),(0x38539a2d150ce,11,48),(0x343592ebbd3c0,13,13),(0xc851b4bc3b610,13,35),(0x14b807334fec,13,38),(0x1f9bd6f13180,13,39),(0x92f17154ebd26,13,44),(0x29681c9788d7a,13,48),(0x24789d751a8e2,13,51),(0x1bdc6b81d96ea,13,53),(0x2bf2bda509390,14,14),(0x53326f67cbf0,14,31),(0x219372df0fe694,14,35),(0x6f038e4ffcd5a,14,49),(0xa93655906738e,14,53),(0x48191743f1fc,15,31),(0x3efd00398be64,16,32),(0x1b992b477cac,17,49),(0x780d428d84bc,22,31),(0x1b992b477cac,22,49),(0x39abbea3600bc,24,24),(0x2087e4e9ee900,24,31),(0x1a2c0e15f0af0,24,32),(0x2a7019d66a6c,24,39),(0x9d78808fddbfa,24,48),(0x4596b7e26fa06,24,49),(0x823930948cb1a,24,53),(0x49fa258c366dc,25,29),(0x923494ed3ff04,25,35),(0xab85384079a0,25,44),(0x15406a06f153a4,26,35),(0x3b4435eb840,26,39),(0x49a5e295362d8,26,44),(0x75fa3b9f01f36,26,48),(0x6a2d57e20971e,26,49),(0x74681322353c4,26,53),(0x2e88e0030ccde,29,52),(0x3038825bb5e0,30,32),(0x1b1caa0b4a28,31,31),(0x10bd45d52cd4,31,38),(0xb070d24f73418,31,44),(0xd7acebd9ae2,31,45),(0xdd52b42ef484,31,49),(0x1333e2b9c30a,32,39),(0x92a8934fede6,32,40),(0x24d2f14a9b16c,32,44),(0x96395791074d2,32,53),(0x520c36b83f64,33,48),(0x801af8c7101d4,33,53),(0x1785ced32e704,35,39),(0x15211eea09fb2,35,40),(0xafe1f9352b4b,38,52),(0x53c9ce484360,39,49),(0x11b3355acd056,40,45),(0x783928510e3f5,44,48),(0x5c0f5b3a83b8e,50,52),(0x1accd0ca13010,52,52)]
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
theorem conclusion : AffineWireTree.Solves t10655 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N10655

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve10655 : AffineWireTree.Solves t10655 goal := N10655.conclusion
theorem solve10654 : AffineWireTree.Solves t10654 goal := N10654.conclusion
theorem solve10653 : AffineWireTree.Solves t10653 goal := AffineWireTree.combine t10653 l10653 goal solve10654 solve10655
theorem solve10652 : AffineWireTree.Solves t10652 goal := N10652.conclusion
theorem solve10651 : AffineWireTree.Solves t10651 goal := N10651.conclusion
theorem solve10650 : AffineWireTree.Solves t10650 goal := AffineWireTree.combine t10650 l10650 goal solve10651 solve10652
theorem solve10649 : AffineWireTree.Solves t10649 goal := AffineWireTree.combine t10649 l10649 goal solve10650 solve10653
theorem solve10648 : AffineWireTree.Solves t10648 goal := N10648.conclusion
theorem solve10647 : AffineWireTree.Solves t10647 goal := N10647.conclusion
theorem solve10646 : AffineWireTree.Solves t10646 goal := AffineWireTree.combine t10646 l10646 goal solve10647 solve10648
theorem solve10645 : AffineWireTree.Solves t10645 goal := AffineWireTree.combine t10645 l10645 goal solve10646 solve10649
theorem solve10644 : AffineWireTree.Solves t10644 goal := N10644.conclusion
theorem solve10643 : AffineWireTree.Solves t10643 goal := N10643.conclusion
theorem solve10642 : AffineWireTree.Solves t10642 goal := AffineWireTree.combine t10642 l10642 goal solve10643 solve10644
theorem solve10641 : AffineWireTree.Solves t10641 goal := N10641.conclusion
theorem solve10640 : AffineWireTree.Solves t10640 goal := N10640.conclusion
theorem solve10639 : AffineWireTree.Solves t10639 goal := AffineWireTree.combine t10639 l10639 goal solve10640 solve10641
theorem solve10638 : AffineWireTree.Solves t10638 goal := N10638.conclusion
theorem solve10637 : AffineWireTree.Solves t10637 goal := AffineWireTree.combine t10637 l10637 goal solve10638 solve10639
theorem solve10636 : AffineWireTree.Solves t10636 goal := AffineWireTree.combine t10636 l10636 goal solve10637 solve10642
theorem solve10635 : AffineWireTree.Solves t10635 goal := AffineWireTree.combine t10635 l10635 goal solve10636 solve10645
theorem solve10634 : AffineWireTree.Solves t10634 goal := N10634.conclusion
theorem solve10633 : AffineWireTree.Solves t10633 goal := N10633.conclusion
theorem solve10632 : AffineWireTree.Solves t10632 goal := N10632.conclusion
theorem solve10631 : AffineWireTree.Solves t10631 goal := AffineWireTree.combine t10631 l10631 goal solve10632 solve10633
theorem solve10630 : AffineWireTree.Solves t10630 goal := N10630.conclusion
theorem solve10629 : AffineWireTree.Solves t10629 goal := N10629.conclusion
theorem solve10628 : AffineWireTree.Solves t10628 goal := N10628.conclusion
theorem solve10627 : AffineWireTree.Solves t10627 goal := AffineWireTree.combine t10627 l10627 goal solve10628 solve10629
theorem solve10626 : AffineWireTree.Solves t10626 goal := N10626.conclusion
theorem solve10625 : AffineWireTree.Solves t10625 goal := AffineWireTree.combine t10625 l10625 goal solve10626 solve10627
theorem solve10624 : AffineWireTree.Solves t10624 goal := N10624.conclusion
theorem solve10623 : AffineWireTree.Solves t10623 goal := N10623.conclusion
theorem solve10622 : AffineWireTree.Solves t10622 goal := AffineWireTree.combine t10622 l10622 goal solve10623 solve10624
theorem solve10621 : AffineWireTree.Solves t10621 goal := AffineWireTree.combine t10621 l10621 goal solve10622 solve10625
theorem solve10620 : AffineWireTree.Solves t10620 goal := AffineWireTree.combine t10620 l10620 goal solve10621 solve10630
theorem solve10619 : AffineWireTree.Solves t10619 goal := AffineWireTree.combine t10619 l10619 goal solve10620 solve10631
theorem solve10618 : AffineWireTree.Solves t10618 goal := AffineWireTree.combine t10618 l10618 goal solve10619 solve10634
theorem solve10617 : AffineWireTree.Solves t10617 goal := N10617.conclusion
theorem solve10616 : AffineWireTree.Solves t10616 goal := N10616.conclusion
theorem solve10615 : AffineWireTree.Solves t10615 goal := AffineWireTree.combine t10615 l10615 goal solve10616 solve10617
theorem solve10614 : AffineWireTree.Solves t10614 goal := N10614.conclusion
theorem solve10613 : AffineWireTree.Solves t10613 goal := N10613.conclusion
theorem solve10612 : AffineWireTree.Solves t10612 goal := AffineWireTree.combine t10612 l10612 goal solve10613 solve10614
theorem solve10611 : AffineWireTree.Solves t10611 goal := N10611.conclusion
theorem solve10610 : AffineWireTree.Solves t10610 goal := AffineWireTree.combine t10610 l10610 goal solve10611 solve10612
theorem solve10609 : AffineWireTree.Solves t10609 goal := AffineWireTree.combine t10609 l10609 goal solve10610 solve10615
theorem solve10608 : AffineWireTree.Solves t10608 goal := N10608.conclusion
theorem solve10607 : AffineWireTree.Solves t10607 goal := N10607.conclusion
theorem solve10606 : AffineWireTree.Solves t10606 goal := N10606.conclusion
theorem solve10605 : AffineWireTree.Solves t10605 goal := AffineWireTree.combine t10605 l10605 goal solve10606 solve10607
theorem solve10604 : AffineWireTree.Solves t10604 goal := AffineWireTree.combine t10604 l10604 goal solve10605 solve10608
theorem solve10603 : AffineWireTree.Solves t10603 goal := N10603.conclusion
theorem solve10602 : AffineWireTree.Solves t10602 goal := N10602.conclusion
theorem solve10601 : AffineWireTree.Solves t10601 goal := AffineWireTree.combine t10601 l10601 goal solve10602 solve10603
theorem solve10600 : AffineWireTree.Solves t10600 goal := AffineWireTree.combine t10600 l10600 goal solve10601 solve10604
theorem solve10599 : AffineWireTree.Solves t10599 goal := AffineWireTree.combine t10599 l10599 goal solve10600 solve10609
theorem solve10598 : AffineWireTree.Solves t10598 goal := N10598.conclusion
theorem solve10597 : AffineWireTree.Solves t10597 goal := N10597.conclusion
theorem solve10596 : AffineWireTree.Solves t10596 goal := AffineWireTree.combine t10596 l10596 goal solve10597 solve10598
theorem solve10595 : AffineWireTree.Solves t10595 goal := N10595.conclusion
theorem solve10594 : AffineWireTree.Solves t10594 goal := AffineWireTree.combine t10594 l10594 goal solve10595 solve10596
theorem solve10593 : AffineWireTree.Solves t10593 goal := AffineWireTree.combine t10593 l10593 goal solve10594 solve10599
theorem solve10592 : AffineWireTree.Solves t10592 goal := N10592.conclusion
theorem solve10591 : AffineWireTree.Solves t10591 goal := N10591.conclusion
theorem solve10590 : AffineWireTree.Solves t10590 goal := AffineWireTree.combine t10590 l10590 goal solve10591 solve10592
theorem solve10589 : AffineWireTree.Solves t10589 goal := AffineWireTree.combine t10589 l10589 goal solve10590 solve10593
theorem solve10588 : AffineWireTree.Solves t10588 goal := N10588.conclusion
theorem solve10587 : AffineWireTree.Solves t10587 goal := N10587.conclusion
theorem solve10586 : AffineWireTree.Solves t10586 goal := N10586.conclusion
theorem solve10585 : AffineWireTree.Solves t10585 goal := AffineWireTree.combine t10585 l10585 goal solve10586 solve10587
theorem solve10584 : AffineWireTree.Solves t10584 goal := AffineWireTree.combine t10584 l10584 goal solve10585 solve10588
theorem solve10583 : AffineWireTree.Solves t10583 goal := AffineWireTree.combine t10583 l10583 goal solve10584 solve10589
theorem solve10582 : AffineWireTree.Solves t10582 goal := AffineWireTree.combine t10582 l10582 goal solve10583 solve10618
theorem solve10581 : AffineWireTree.Solves t10581 goal := AffineWireTree.combine t10581 l10581 goal solve10582 solve10635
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
    have v8832 : Valid t8832 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e8832 : evalLinear l8832 x = signedMass w 5771 := eval_mask w 5771 l8832 (by decide +kernel)
    have v8833 : Valid t8833 x := by
      refine push_valid 38 t8832 ⟨l8832, false⟩ x v8832 ?_
      change 0 ≤ evalLinear l8832 x
      rw [e8832]
      exact hpos 5771 (by decide)
    have e8833 : evalLinear l8833 x = signedMass w 4793 := eval_mask w 4793 l8833 (by decide +kernel)
    have v8834 : Valid t8834 x := by
      refine push_valid 38 t8833 ⟨l8833, false⟩ x v8833 ?_
      change 0 ≤ evalLinear l8833 x
      rw [e8833]
      exact hpos 4793 (by decide)
    have e8834 : evalLinear l8834 x = signedMass w 3271 := eval_mask w 3271 l8834 (by decide +kernel)
    have v10430 : Valid t10430 x := by
      refine push_valid 38 t8834 ⟨negLinear l8834, true⟩ x v8834 ?_
      change 0 < evalLinear (negLinear l8834) x
      rw [evalLinear_neg, e8834]
      exact neg_pos.mpr (hneg 3271 (by decide))
    have e10430 : evalLinear l10430 x = signedMass w 4792 := eval_mask w 4792 l10430 (by decide +kernel)
    have v10580 : Valid t10580 x := by
      refine push_valid 38 t10430 ⟨negLinear l10430, true⟩ x v10430 ?_
      change 0 < evalLinear (negLinear l10430) x
      rw [evalLinear_neg, e10430]
      exact neg_pos.mpr (hneg 4792 (by decide))
    have e10580 : evalLinear l10580 x = signedMass w 4412 := eval_mask w 4412 l10580 (by decide +kernel)
    have v10581 : Valid t10581 x := by
      refine push_valid 38 t10580 ⟨l10580, false⟩ x v10580 ?_
      change 0 ≤ evalLinear l10580 x
      rw [e10580]
      exact hpos 4412 (by decide)
    exact solve10581 x (fun j => hw.nonneg _) (weights_mass w hw) v10581
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := W113Vega13.PhysicalCase.solution
