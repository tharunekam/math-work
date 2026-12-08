import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
def t0 := roots 4 true
def l0 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1792 := AffineClosure.negative t0 l0
def l1792 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t1793 := AffineClosure.positive t1792 l1792
def l1793 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1794 := AffineClosure.positive t1793 l1793
def l1794 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1795 := AffineClosure.positive t1794 l1794
def l1795 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t1871 := AffineClosure.negative t1795 l1795
def l1871 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t1872 := AffineClosure.positive t1871 l1871
def l1872 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t1873 := AffineClosure.positive t1872 l1872
def l1873 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1874 := AffineClosure.positive t1873 l1873
def l1874 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,-1,-1,1]
def t1875 := AffineClosure.positive t1874 l1874
def l1875 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,-1,1,1]
def t1876 := AffineClosure.positive t1875 l1875
def l1876 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1877 := AffineClosure.positive t1876 l1876
def l1877 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t1878 := AffineClosure.positive t1877 l1877
def t1879 := AffineClosure.negative t1877 l1877
def l1879 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t1880 := AffineClosure.positive t1879 l1879
def t1881 := AffineClosure.negative t1879 l1879
def t1882 := AffineClosure.negative t1876 l1876
def t1883 := AffineClosure.negative t1875 l1875
def l1883 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t1884 := AffineClosure.positive t1883 l1883
def t1885 := AffineClosure.negative t1883 l1883
def l1885 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1886 := AffineClosure.positive t1885 l1885
def t1887 := AffineClosure.negative t1885 l1885
def t1888 := AffineClosure.negative t1874 l1874
def l1888 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1889 := AffineClosure.positive t1888 l1888
def l1889 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t1890 := AffineClosure.positive t1889 l1889
def t1891 := AffineClosure.negative t1889 l1889
def l1891 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t1892 := AffineClosure.positive t1891 l1891
def l1892 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,-1,-1,-1]
def t1893 := AffineClosure.positive t1892 l1892
def l1893 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t1894 := AffineClosure.positive t1893 l1893
def t1895 := AffineClosure.negative t1893 l1893
def t1896 := AffineClosure.negative t1892 l1892
def t1897 := AffineClosure.negative t1891 l1891
def t1898 := AffineClosure.negative t1888 l1888
def t1899 := AffineClosure.negative t1873 l1873
def l1899 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t1900 := AffineClosure.positive t1899 l1899
def t1901 := AffineClosure.negative t1899 l1899
def l1901 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t1902 := AffineClosure.positive t1901 l1901
def l1902 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t1903 := AffineClosure.positive t1902 l1902
def t1904 := AffineClosure.negative t1902 l1902
def l1904 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1905 := AffineClosure.positive t1904 l1904
def l1905 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1906 := AffineClosure.positive t1905 l1905
def t1907 := AffineClosure.negative t1905 l1905
def t1908 := AffineClosure.negative t1904 l1904
def t1909 := AffineClosure.negative t1901 l1901
def l1909 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t1910 := AffineClosure.positive t1909 l1909
def t1911 := AffineClosure.negative t1909 l1909
def l1911 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1912 := AffineClosure.positive t1911 l1911
def t1913 := AffineClosure.negative t1911 l1911
def t1914 := AffineClosure.negative t1872 l1872
def l1914 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t1915 := AffineClosure.positive t1914 l1914
def l1915 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1916 := AffineClosure.positive t1915 l1915
def l1916 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t1917 := AffineClosure.positive t1916 l1916
def t1918 := AffineClosure.negative t1916 l1916
def t1919 := AffineClosure.negative t1915 l1915
def l1919 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t1920 := AffineClosure.positive t1919 l1919
def l1920 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1921 := AffineClosure.positive t1920 l1920
def l1921 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t1922 := AffineClosure.positive t1921 l1921
def t1923 := AffineClosure.negative t1921 l1921
def t1924 := AffineClosure.negative t1920 l1920
def t1925 := AffineClosure.negative t1919 l1919
def l1925 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t1926 := AffineClosure.positive t1925 l1925
def t1927 := AffineClosure.negative t1925 l1925
def l1927 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1928 := AffineClosure.positive t1927 l1927
def t1929 := AffineClosure.negative t1927 l1927
def t1930 := AffineClosure.negative t1914 l1914
def l1930 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1931 := AffineClosure.positive t1930 l1930
def l1931 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t1932 := AffineClosure.positive t1931 l1931
def l1932 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t1933 := AffineClosure.positive t1932 l1932
def l1933 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1934 := AffineClosure.positive t1933 l1933
def t1935 := AffineClosure.negative t1933 l1933
def l1935 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t1936 := AffineClosure.positive t1935 l1935
def t1937 := AffineClosure.negative t1935 l1935
def t1938 := AffineClosure.negative t1932 l1932
def l1938 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t1939 := AffineClosure.positive t1938 l1938
def t1940 := AffineClosure.negative t1938 l1938
def l1940 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t1941 := AffineClosure.positive t1940 l1940
def t1942 := AffineClosure.negative t1940 l1940
def l1942 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,-1,-1,1]
def t1943 := AffineClosure.positive t1942 l1942
def t1944 := AffineClosure.negative t1942 l1942
def l1944 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t1945 := AffineClosure.positive t1944 l1944
def t1946 := AffineClosure.negative t1944 l1944
def t1947 := AffineClosure.negative t1931 l1931
def l1947 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t1948 := AffineClosure.positive t1947 l1947
def l1948 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t1949 := AffineClosure.positive t1948 l1948
def l1949 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t1950 := AffineClosure.positive t1949 l1949
def l1950 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1951 := AffineClosure.positive t1950 l1950
def t1952 := AffineClosure.negative t1950 l1950
def t1953 := AffineClosure.negative t1949 l1949
def t1954 := AffineClosure.negative t1948 l1948
def t1955 := AffineClosure.negative t1947 l1947
def l1955 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1956 := AffineClosure.positive t1955 l1955
def t1957 := AffineClosure.negative t1955 l1955
def t1958 := AffineClosure.negative t1930 l1930
end W113Vega13.C04

namespace W113Vega13.C04.N1878
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1878
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1878.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x24e0ef4eb9b7b34057302,0x101001010021,[.raw 2 0x377ddfd 19 0x1360205370a2402200219041402100a030f0f]⟩,⟨2,0x2515193dc1fb04cdc5ca18,0x101001020011,[.raw 2 0x377dff5 21 0x1360205370a24022002190418020f140a0a030f11]⟩,⟨2,0x2683bd269a4911628a0d1a,0x1001001020011,[.raw 2 0x1f7dff5 23 0x13202053705360a2c0a240a2204200418020f0a030a13]⟩,⟨2,0x10f4646f078e4258838228,0x111011000021,[.raw 2 0x3575ffd 30 0x12c0201e13202ac31192d0c2b022903f42403f4226e206e186e1004a615]⟩,⟨2,0x38a351df528a5a34be852,0x110110100120,[.raw 2 0x35d77df 15 0x192c012b012632243222190b013102]⟩,⟨2,0x8118bc728ce7e2306b1c0,0x110110101120,[.raw 2 0x35d775f 29 0x2d2c012b28243c220820021f041e021d0a180a10020f32033c19013202]⟩,⟨2,0x1ec58c57a2434fbfec0952,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0xca0c49d867cd15add5b06,0x1001001011021,[.raw 2 0x1f7dd7d 15 0x13102192c012b012632243222190b]⟩,⟨2,0x744c81f1dbd7001615ce,0x111011001021,[.raw 2 0x3575f7d 17 0x12c0203041932012b012632243222190b]⟩,⟨2,0x207127a0a9005c583a40d2,0x1001010000211,[.raw 2 0x1f77ff5 24 0x13402012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0x9cc5c68c1dd45b67a269c,0x1000100111120,[.raw 2 0x1fdf55f 30 0x1e13202ac31192d0c2b022903f42403f4226e206e186e1004a615012c02]⟩,⟨2,0x1bf57212145d652c5b7aa,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x11e5667dfe3921e094abb4,0x1010010000211,[.raw 2 0x1df7ff5 30 0x13702193601c83001962c0f2b01270926501c0a1b0a1a46184611039017]⟩,⟨2,0x3a2a4f360e8d77b052d20,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013302]⟩,⟨2,0x168aa57b47113f36d9848,0x110111001120,[.raw 2 0x35d5f5f 17 0x192c012b012632243203190b0132022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1878.length) := [(0x293de757522b9cef55dfc,7,42),(0x20dd750a058848a2a8d7a2,13,40),(0x1adf2338f32e676b562094,15,32),(0x2a28a3cc5b4f73e206b6fc,15,53),(0x42d44a86b026bc3e3d131e,15,55),(0x48d17d569e6c7ffc0bbefc,16,18),(0x1c7e1aee4903ec135b988,16,21),(0x125943a3bd6af792276f5a,16,40),(0x19bafd3459b09e6c2cbc6a,16,55),(0x139396a4aae9e16d5823a,17,43),(0xe6811203914ca219b8d78,18,24),(0x3fb4100caaded7b041dbc,18,25),(0x325f3bfdf6db623717688,18,43),(0x3389b62afffe7b9754c874,18,49),(0x135babf3627bdf6cd8f7ce,18,54),(0x126f4b4419d5d778e8fe04,20,23),(0x7837bd374f165fe5d4f54,20,31),(0x45682e93b3aa0a84e5e0,20,39),(0x354adf383ad62427c3cdc,20,44),(0x2ea0f232b02a9f50d27ddc,20,52),(0x6a18ba5963880cb18ce84,21,24),(0x668dbf4797fd82189f58,21,30),(0x430f18a6991a355ab37cf8,21,44),(0x135babf3627bdf6cd8f7ce,21,53),(0x1609676cb29d35ef9f9274,22,24),(0x50f284382390f4474f9a8,22,30),(0x19ae53cfd4910bace32de0,23,24),(0x22012097834c8aa66a410,23,26),(0x17ba838c344760539dfa38,23,28),(0x1be1d5bc6b2e8aaabc5206,23,44),(0x5a7f4fc2a70b216c76a58,24,38),(0x104e20fc8613c3c0ee928,24,39),(0x290b4fe7bfd011d69b03be,24,40),(0x14778a5bbfdf836dc808,24,42),(0x2ecb4de920e8df9f31394,25,28),(0x1272d6e866fe609b8c424,25,32),(0x1f78e9523836915171b4a,25,39),(0xd621ae4fede0d1bc06eb6,26,40),(0x1388c1ff5c831faa997256,26,49),(0x4cfb9810474552ef5cb59c,26,50),(0x78cd1d749f3677bd34cf8c,26,55),(0x17784e46b176d591753b00,27,50),(0x781ed9e9a4f55cc7e0e296,27,55),(0x3be00bf6479ad3bd82373c,28,36),(0x2d154af68e227e6db3090,29,31),(0x2f7fa7327574e0a484358,29,39),(0x126b02c846ce8222682d40,29,44),(0x3eb8acb8f071afa11e7d4,29,54),(0x24c4c4a41ce351e35305d4,30,32),(0xd70e90ad056fd2664e80,30,39),(0x225ebb4925dea5f582c88a,30,40),(0x1135349eee2ec1c4729b80,30,55),(0x1c1167e44e87a605df8d74,31,49),(0x4a962196de687eabb069e,32,38),(0x3a146de3993459fe614e8,32,41),(0x7b53b1afc2150f8991c8,32,43),(0x2b7eb5af7841fa2ce6b3ac,33,54),(0x6597bf08cb448babe5b94,34,39),(0xb0414b93a8255db065584,34,42),(0x166c714a4881e1579e606,35,41),(0x5af24eb57b235e6ef2654,36,38),(0xe1de68565ef328b34284e,36,42),(0x4d50a73b6074c946de796,38,55),(0xfae34b540c410a77c8bb,39,43),(0x914bbf03f74a1d99f1511,39,44),(0xa2fc0e0428de7bb9fe284,40,41),(0x70cdd6e9463130725f19,41,44),(0x58aa37ee7b510f960379b,41,50),(0xbffb58b1084b15037e9b5,41,52),(0x1104b0da9c7c33a4aa23,41,53),(0x4a0927dfe0f579059a16e,42,54),(0x1c1b8e6702faa5e89925,43,43),(0x271c925882aa0c0bbd3ef,43,50),(0x3b7c631a04bb3315fa347,43,53),(0x1e649762217daec1a209,43,55),(0x1c602a113bfb4e67ad0ce7,45,53),(0xb6ae0ffbd79ebb13079251,50,54)]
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
theorem conclusion : AffineWireTree.Solves t1878 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1878

namespace W113Vega13.C04.N1880
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1880.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x29a0e,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,16067,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1380223020c06012802]⟩,⟨2,43491,0x1110210000110,[.raw 2 0x15f7fd7 8 0x138020c04012802]⟩,⟨2,0x26aa1,0x1200010000111,[.raw 2 0x1ff7fd5 8 0x135020137020a04]⟩,⟨2,72005,0x111011000021,[.raw 2 0x3575ffd 30 0x12c0201e13202ac31192d0c2b022903f42403f4226e206e186e1004a615]⟩,⟨2,89372,0x1001201111001,[.raw 2 0x1f7d57d 13 0x131012d012801250209013802]⟩,⟨2,87667,0x1001010000211,[.raw 2 0x1f77ff5 24 0x13402012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,64585,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,13360,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x4579e,0x1001001010021,[.raw 2 0x1f7ddfd 19 0x1320205380522021e011c011a011005030a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1880.length) := [(11148,0,0),(21831,0,1),(21535,0,2),(21935,0,3),(21902,0,4),(21982,0,5),(21605,0,6),(21801,0,7),(22142,0,8),(22174,0,9),(22220,0,10),(21757,0,11),(21921,0,12),(10780,1,1),(21432,1,2),(21964,1,3),(22195,1,4),(21548,1,5),(22434,1,6),(21288,1,7),(22231,1,8),(22214,1,9),(22399,1,10),(22542,1,11),(21286,1,12),(10831,2,2),(21922,2,3),(22429,2,4),(21542,2,5),(22751,2,6),(21689,2,7),(22013,2,8),(22016,2,9),(22205,2,10),(22320,2,11),(21196,2,12),(10990,3,3),(21855,3,4),(21827,3,5),(21871,3,6),(21855,3,7),(21885,3,8),(21887,3,9),(21935,3,10),(21916,3,11),(21898,3,12),(0x2a543c,3,36),(0x19444,3,39),(0xe51e7,3,45),(10962,4,4),(22072,4,5),(21738,4,6),(22852,4,7),(21276,4,8),(21334,4,9),(21419,4,10),(21035,4,11),(22251,4,12),(8155,4,39),(10945,5,5),(21934,5,6),(21603,5,7),(22249,5,8),(22247,5,9),(22179,5,10),(22067,5,11),(21663,5,12),(10970,6,6),(22731,6,7),(21033,6,8),(20992,6,9),(21135,6,10),(21363,6,11),(22242,6,12),(11564,7,7),(21769,7,8),(21737,7,9),(22492,7,10),(21133,7,11),(21201,7,12),(0x27aab8,7,52),(11014,8,8),(22028,8,9),(21683,8,10),(21760,8,11),(22556,8,12),(10973,9,9),(21689,9,10),(21768,9,11),(22512,9,12),(0x35819,9,50),(10819,10,10),(21195,10,11),(22545,10,12),(46834,10,23),(0x8943c,10,25),(0x30557,10,31),(0x6c6e6,10,32),(0x209a7,10,35),(0x168b47,10,36),(0xd6ef8,10,45),(0x10b3ef,10,48),(0x15f540,10,53),(11240,11,11),(22523,11,12),(10669,12,12),(0x5bb1d,12,24),(0x18c499,12,45),(0xea5d6,12,46),(0x1e47b3,12,52),(0x92c7f,13,50),(0x223cb,14,56),(6829,15,32),(0x85544,15,36),(73835,15,46),(0x194ab,15,50),(0x589bb,15,52),(0x50739,18,34),(0x8da0c,20,35),(88185,20,49),(0xd923e,22,44),(0xd8873,22,56),(0x80797,23,36),(0xc13be,24,36),(6351,24,38),(0xc3821,24,46),(0x3c925,24,49),(21360,24,50),(0x6c4dc,26,50),(0x3472c,27,50),(0x1dde7,28,34),(0x56e4f,28,35),(0x1d815,29,50),(0x6eb4b,31,50),(0x10db24,32,35),(14051,32,38),(0x120adf,32,49),(0x252ab0,32,56),(97788,33,50),(0x576cb,34,36),(59860,34,39),(0x1f33d1,34,49),(0x10dd40,34,53),(0x199f9,35,38),(25882,35,39),(0x1e58f0,35,45),(0x1b7e17,35,46),(0x2137d2,36,44),(0x2f67b0,36,56),(0xcddb4,37,40),(46191,37,43),(0x678b8,37,49),(0x8058d,37,52),(0xc5de8,37,56),(24266,39,40),(5894,39,49),(1560,39,54),(66401,39,56),(0x6c4d2,44,44),(0x8dee5,44,56),(0x9a537,45,49),(0x257fec,49,52),(0x881f9,50,54),(0x662ab,50,56),(0x19a85,51,53),(0x256800,52,56),(0xa686f,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(36155,![1,1,-1,0,-2,1,-2,-4,2,2,0,3,1]),(481,![6,7,-7,1,-22,6,-22,-40,16,16,-3,26,13]),(702,![37,-12,-27,-1,4,14,-38,24,26,26,31,-40,10]),(1516,![4,34,31,-1,-31,16,-36,21,-23,-23,-33,-24,40]),(1080,![18,31,-2,40,-12,-29,6,2,-7,-7,28,3,-1])]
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
theorem conclusion : AffineWireTree.Solves t1880 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1880

namespace W113Vega13.C04.N1881
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1881
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1881.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x128654a67976e03b6,0x111012000011,[.raw 2 0x3577ff5 13 0x12c021938012b012632241909]⟩,⟨2,0x4a47f9644e062794,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x2428661e567d84d60,0x1001001010021,[.raw 2 0x1f7ddfd 29 0x132022d2c012b28243c220820021f041e021d0a180a10020f32033c19]⟩,⟨2,0x35cc976bae0269e,0x1100010000112,[.raw 2 0x17f7fd7 8 0x135020128020a04]⟩,⟨2,0x1340d4d3256dca466,0x1001010000211,[.raw 2 0x1f77ff5 24 0x13402012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0xd0dbd81c8d0b8144,0x1200010000111,[.raw 2 0x1ff7fd5 8 0x135020137020a04]⟩,⟨2,0x3142bcec05ae32fc,0x1001001211001,[.raw 2 0x1f7dd7d 15 0x13802192c012b012632243222190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1881.length) := [(0x7543f8f6db4a0130,3,22),(0x24a825dc632aeaa40,3,28),(0x10e37e36aec231d3e,3,39),(0x2ee7fd2f8aea66e,3,42),(0x8cd069419edac2692,3,56),(0x1ee49fdcef1fd4754,4,50),(0x891039c3d0e251046,7,46),(0x113be0ba11a2bd06a,7,56),(0x115cfbf045cf07098,10,15),(0x3a579055049d76700,10,25),(0x27fda204c2e904038,10,54),(0x39e46c29393e92e16,13,46),(0x74c302a54d371388,13,50),(0x2673b8bf68630cb56,13,56),(0x10b95b16573f1e2e0,14,36),(0x5d36ad3bdc4eb98,15,36),(0x1d912f70bd9280c02,16,52),(0x139c86a6bf7de9a88,17,36),(0x4aacab35044a37a20,18,34),(0x436bb9958257b8b28,18,36),(0x485f38e32df00a14,20,32),(0x67ecaac46f2b05df8,20,36),(0x1117ff1a09a2e1300,20,44),(0x42c6ff67e3dd84292,20,52),(0x2eab03759d69862,21,43),(0x23bdebef916290be,21,44),(0x393adbf91ba6f62b0,22,36),(0x1177501612aa9f78,23,24),(0x6cd167b0c7f39e586,23,44),(0x60fa6b3459256b7a,23,50),(0x46b7d5b9775f27b0,24,24),(0x4d4172945e2e7568,24,32),(0x125aac28958f0d8c0,24,40),(0x7f4c9bb209ed945a,24,46),(0x5d37039d73cf55b68,24,50),(0x599c2645d03df45b4,24,52),(0x37bf65e3665778b24,24,56),(0xbba0bd2d4638a594,25,40),(0x5f4104db835cf0f54,26,36),(0x26e0ec593d288ffcc,28,34),(0x1530b59133569d4c,28,39),(0x1d913fb76dacd4d4a,28,49),(0x228954dbdbf7edf08,29,36),(0x107a0b320cd7480c,29,39),(0xf067cd107e97194a,29,50),(0x16d5a6374dbdfe8ba,29,53),(0xebe7869f1fbec76,32,38),(0x1e1582adf36fd266,32,43),(0x2eb006abd107da1ba,32,50),(0x1599406fc3c50bb20,33,36),(0x113e89bcfc580aca4,33,50),(0x9294f734921c817c,34,34),(0xdfd4dd53e1e22134,34,39),(0x10195706010d99eee2,34,46),(0x2e1f265c84e8d4cd2,34,52),(0x70ed89284bf405c9e,34,53),(0xec4a951cd9a06dae8,34,56),(0x2899147b331bf56a,35,43),(0x3611db7306de3ea,36,38),(0x13942d719001184c,36,42),(0x1e3048cfdd8ebc7,38,43),(0xa8346e7102f11c,39,39),(0x61592719fbe1b67,39,43),(0xa12682711d5ec80,39,53),(0x7ae7523a710e712,39,55),(0x44c360f1f9374b68c,40,44),(0x31fab8952c2567,43,43),(0xb2c5932b31d7bd02,43,44),(0x106dbac4e9a69fd2,43,52),(0x5fcec38730fa3d1e,43,56),(0x71b3fc98b654bb768,44,44),(0x7c7eb998500aa5526,44,52),(0x3eaedde6d2bcda9bc,44,56),(0x2586ab7b0824b45bf,45,49),(0x60c50d12165b56f8e,45,50),(0x2ac0429099b912fbe,46,49),(0x2ce54a16cf1fbc915,46,53),(0x51f5cc688612b7a29,49,51),(0x4dbd0a86a45c9ea42,49,52),(0x36dc3b3ef5076539f,49,56),(0x1468f27cdd7d1f823,50,52),(0xc7253e9aebc1ab608,50,54),(0xf9d8d76f88e3aeca,51,53),(0x40e41b1930943e931,53,53),(0x1058996c89fa67555,54,56)]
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
theorem conclusion : AffineWireTree.Solves t1881 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1881

namespace W113Vega13.C04.N1882
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1882
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1882.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x923b14b5780ec48962b3a,0x111012000011,[.raw 2 0x3577ff5 23 0x12c02323619354b321930012b01271e200a180a174b13]⟩,⟨2,0x1d67d1e29074178584b5e,0x111011000021,[.raw 2 0x3575ffd 30 0x12c0201e13202ac31192d0c2b022903f42403f4226e206e186e1004a615]⟩,⟨2,0x40397a744e28abcff6d38,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013602]⟩,⟨2,0x4dbc384aefeb379b1420e,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x132020136020b04]⟩,⟨2,0xbef764dda47bb72613992,0x1001002010011,[.raw 2 0x1f7fdf5 23 0x132023236193519304b2c012b01271e200a180a174b13]⟩,⟨2,0x300f8d18ae11686d29016,0x1001001010021,[.raw 2 0x1f7ddfd 29 0x132022d2c012b28243c220820021f041e021d0a180a10020f32033c19]⟩,⟨2,0x39ee6dec2af912cf4ca94,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x10844718dc3bd39fe4032,0x110112101100,[.raw 2 0x35d775f 23 0x3236193519304b2c012b01271e200a180a174b13013202]⟩,⟨2,0x59883baacc5cf5e3d2b98,0x2010110101100,[.raw 2 0x3dd775f 6 0x13602012f02]⟩,⟨2,0xc87ec45c0f9470d545680,0x1000100111120,[.raw 2 0x1fdf55f 30 0x1e13202ac31192d0c2b022903f42403f4226e206e186e1004a615012c02]⟩,⟨2,0x1952adc399cdaec1d86e72,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x1036f2b77735a3ee05f23c,0x101201010011,[.raw 2 0x377ddf5 21 0x193519323230192c012b01271e1d14184b11013602]⟩,⟨2,0x92c5da0bcb87df3f591cc,0x100102111100,[.raw 2 0x37df55f 15 0x1930012b0126190701360132012c06]⟩,⟨2,0x757b92f99836b3d21da92,0x1001010000211,[.raw 2 0x1f77ff5 24 0x13402012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0x35653e34cd39c76b676,0x1000100110120,[.raw 2 0x1fdf5df 17 0x1932012b012632243222190b012c020304]⟩,⟨2,0x120cebb153c2208b55b54,0x1011010200110,[.raw 2 0x1d77fd7 17 0x19361932192c012b01263222190d013002]⟩,⟨2,0x3c7abbf8d37524f5d7fea,0x1001010000112,[.raw 2 0x1f77fd7 8 0x134020130020a04]⟩,⟨2,0x533c885a54f2d570a23a0,0x1001001011021,[.raw 2 0x1f7dd7d 15 0x13102192c012b012632243222190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1882.length) := [(0x2aa14e3103c3d31e5137aa,13,52),(0x14dc6e6424ee83851bbcc,15,18),(0x107b7eb2eac0ffae3b9964,15,32),(0xa8bb4b7044cb582282988,15,35),(0x317e3e97a6fc8a5081f2e6,15,45),(0xcf7290e33cd446f27e7ba,15,53),(0xa039ec4f874d65c635e46,15,54),(0xaf581ce7d99926c8c4860,16,28),(0x63d566ba4e20f87435486,16,48),(0x15fe3ea328f043b6f8b48,17,24),(0x9fac8af3b7d2713e1298,17,43),(0x78f8496b6c9cf7cf80ec0,18,24),(0xe4508396fc1fc9a8c3f7c,18,34),(0x60f9fd2884cf54fe52512,18,43),(0x1d4ad78a7c4ab3707cf984,18,47),(0x3842e7271d62e504259bb0,18,48),(0x2ef78a75e8e09f3a7169a6,18,49),(0x7641511dcaa3b0febbf14,19,48),(0x426860f638993f79320a0,19,53),(0x1b97f8d728746c440974d4,20,40),(0x1988d4c4dad412a2f8d370,21,44),(0xbba099b0e716eb7e967a8,22,24),(0x1995a4f219bf0a84c04d94,22,36),(0x2096dbc30704c3d22156e,22,43),(0x133be0041f0696e43d243e,22,48),(0x13cf1cbbb766426ee50cf2,22,49),(0x182be73d986463e42a8bf6,22,53),(0xb53a889372c3cf14e628c,23,49),(0x74022e675dbaa4b8e188,24,24),(0x22b8213c34d5bddf616568,24,40),(0x30ce3f73be0e6e3454c6,24,42),(0x29875b6586e0eb6047c0,24,43),(0x6e2691e97b61d07203fe,24,45),(0x47d5260f420ad21f5a345e,24,54),(0x14d7660b62cc580c2db806,26,49),(0x37bf9f6183197e6a1d506,26,54),(0x18d5ec05d8a551afefa380,27,44),(0x2799ffce17b27ed3f5fe46,28,48),(0x596e2a276eeb7776deb78,29,31),(0x5478c8ae323a205582de,29,39),(0x4537bc4120397f4687f0c,29,40),(0xbcaaa31438d896b8dd340,30,32),(0x2087da75e5fa3e4da794,30,40),(0x225db7a4dfea9a625ba98e,30,54),(0x2c9cf2b87f32e888a3650,31,40),(0x1673f02a01f925ff640fe,31,43),(0x970ce2f7fed546dee324c,31,44),(0x270c5ff881b9269fd005c,32,32),(0x3261b71bd51b39a183a4,32,41),(0xb50512b08ea2807f67b2,32,43),(0x73bf472d6af40a4c6b4ba,32,53),(0x25cc83a38ea8ad0654bc4,33,34),(0x3e3fe96a43fccc3086dc6,33,48),(0x48733724fe313eb55be6a,34,39),(0x425e7d523fbedf691b726,34,42),(0x111370464a012fcef22f0,35,38),(0x14db1709d845411c610ea,35,41),(0x2f9223b02582bd19d4fb2,36,39),(0xf279d423761d9389982a,36,42),(0x402ed594a389bd004c356,38,50),(0x4fbff55bcd90b5d543c3,39,43),(0x21beba2a1b7577760bd9,39,49),(0x1989f0b1c461dddad349,39,50),(0x7f376859bb07ce342c879,40,41),(0x3fcefac320cf9f0befe9,41,44),(0x33f4a60235045dec79da2,41,50),(0x310f69d7eb779c0afa2ae,41,52),(0x25655961f247a2d6dbc4c,41,54),(0x2bd9ee88479646e0bbc1,42,43),(0x1c9238b608878e85983e6,42,53),(0x3c2967e74f5f7166d747,43,43),(0x165a784da71171be4253f,43,45),(0x4f240979f53cafa89aef9,43,53),(0x111731bc085b6f64b9b3a9,45,53)]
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
theorem conclusion : AffineWireTree.Solves t1882 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1882

namespace W113Vega13.C04.N1884
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1884
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1884.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x52a14557c6beb84,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x90809e3bf603b4c,0x111011000021,[.raw 2 0x3575ffd 29 0x12c020a352d321e310a30052d022b3c243c220a200e181210040f5019]⟩,⟨2,0x102c8fc2c4e57650,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x805ecdba6b4bc6c,0x1110010200110,[.raw 2 0x15f7fd7 8 0x136020b04012802]⟩,⟨2,0x2231a94ee7fd8e4,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x1c80b1c6ad15ba4,0x1010010200110,[.raw 2 0x1df7fd7 28 0x136026e30692c042b021e021d2c1c021b041a2a182c12021101e117]⟩,⟨2,0x10a0570d4739358,0x1000100111120,[.raw 2 0x1fdf55f 29 0xa352d321e310a30052d022b3c243c220a200e181210040f5019012c02]⟩,⟨2,0xadcd9f84f460c4,0x1001010000211,[.raw 2 0x1f77ff5 24 0x13402012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0xd18efa588ca7e4c,0x1001001010021,[.raw 2 0x1f7ddfd 29 0x132022d2c012b28243c220820021f041e021d0a180a10020f32033c19]⟩,⟨2,0x20fe44b6875d38,0x1001010000112,[.raw 2 0x1f77fd7 10 0x1340201350133013006]⟩,⟨2,0x2ff23fbe057a240,0x1120010000111,[.raw 2 0x17f7fd5 6 0x13302013502]⟩,⟨2,0x166b6a3e3133188,0x1001001011021,[.raw 2 0x1f7dd7d 15 0x13102192c012b012632243222190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1884.length) := [(0x386e6d497b524d00,0,44),(0x198134a8bcc7796c,3,15),(0x46a8a4ced28890c,3,16),(0x8dfb50bf26e26c,3,18),(0x1e8104f8c256aacc,3,22),(0x1f964f2a62341cb4,3,23),(0x303f04ae0e699a2,3,38),(0x23798346df2cc00,3,41),(0xc3af6b488e8cc6ba,4,50),(0xbe5e6df1aba79cc,4,51),(0xacc876fcf9cb330,4,54),(0x104aa87dd797ee594,7,46),(0x154c8597ac3bc4458,7,53),(0xe307dbe9dd1c0118,7,54),(0x3c4790d10d28f30,10,43),(0x55695b9681785fbe,10,44),(0x209dd346923a7900,11,53),(0x82e7048014158d78,12,34),(0x6e428905449fdc0,13,32),(0xeca6e8a97f26fe8,13,45),(0x1523529cb2861fc6,13,52),(0x113286a2f8ce36e0,15,32),(0x248949211b1f3c08,15,36),(0xfef8ba9d896ac46,15,52),(0xc85df209bfa6d74,16,52),(0x1533f0e823fa5d08,18,34),(0x6163da78a59b4c,18,39),(0x68231f63f2539c,18,43),(0x63413bc20e49e70,18,52),(0x1856662a496c7968,22,36),(0x1929f81ecca2d48,23,24),(0x31d2f05b9da72ba8,23,36),(0x3234ef527ea1f64,23,49),(0xd5fd6ff2f439e38,23,52),(0x7d913d0c66c48b0,24,32),(0x2460322bee436130,24,36),(0x9b11980ea9c67f8,24,45),(0x19cd159712f8ca1e,24,49),(0xec21d8a32ebf2ee,24,50),(0x46785dab4b2a80c4,24,52),(0xc62947fd1cfdf38,24,54),(0x70bb5a6a0c6bc7c,25,50),(0x1104f68174b6b078,26,36),(0xe604f5f2d2bfc6,26,49),(0x2d8b0ffd5ecd446,26,50),(0x15924c5ec0ecb220,27,36),(0xbbee404e309150,28,43),(0x13c9104cfd3677c0,31,36),(0xe5e14288bcf5588,31,49),(0x1d8a9b90071888c,32,43),(0x3e6aaebc582d48,32,50),(0x3c5b4a82d4649e0,34,39),(0x4567cdf532d84ecc,34,45),(0x24b2f0a110d4ac14,34,46),(0x2b31b70bcbea7b54,34,51),(0x19f375f57af4c0c,36,42),(0x1d11b35c9b55a13e,37,48),(0x175a98dc29353cec,37,52),(0x40865fd96e862,39,39),(0x6c3fea71c914b6,39,43),(0x54960f8196ffa2,39,48),(0x1fb1d004248993be,40,54),(0x2b47608adcdb2ab,43,50),(0xb71c0fdecee235c,43,51),(0x8a291846bcd3558,44,45),(0x3f242a99169f1e37,44,46),(0x10ce8f44d043750,44,51),(0xcc36a76b7d471c9,45,49),(0x10885a87d010e294,45,54),(0x171f329d460a140e,46,54),(0x24157fb9c389c3f4,48,49),(0xd65cc41525fe902,48,51),(0x94fa72a97448b50,49,49),(0x154d7dd94b5c8c7b,49,51),(0x264ccd6cfcf77e7b,49,52),(0x167ab2487a3a8e13,50,50),(0x3b0db7b7cb1e7f84,51,51),(0xf7441e93a4c21f4,53,54)]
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
theorem conclusion : AffineWireTree.Solves t1884 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1884

namespace W113Vega13.C04.N1886
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1886
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1886.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xc6568aacd5b21043da176,0x1001001010021,[.raw 2 0x1f7ddfd 31 0x1320205360535232c012b1e2432220420021f041e06180810040f1e03321b]⟩,⟨2,0x794ca52f7ee032660d614,0x111011000021,[.raw 2 0x3575ffd 29 0x12c020a352d321e310a30052d022b3c243c220a200e181210040f5019]⟩,⟨2,0x93f260c7f17d4302a952a,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x2dd39eee6539555360a6,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0xf3e416bced0fce83d7fa,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x303121623c2d4d28f9c68,0x1001010000211,[.raw 2 0x1f77ff5 24 0x13402012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0x1ca28c35b177cf7b50de4,0x110001000211,[.raw 2 0x35fdff5 24 0x13702012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x2991c6fe77f515ecff2c2,0x1120010000111,[.raw 2 0x17f7fd5 6 0x13302013502]⟩,⟨2,0x2f0a542b0e539e662555c,0x1001001011021,[.raw 2 0x1f7dd7d 15 0x13102192c012b012632243222190b]⟩,⟨2,0xc81f34a84a70dadb4ffc,0x101101011002,[.raw 2 0x375dd7f 10 0x13602012e0224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1886.length) := [(0x9cc112460de369c2dcbf8,3,20),(0x166de99ecf3acc315cd9d8,3,22),(0xc725487e200a6e59ab18,3,39),(0x21756be460bd769c3fbd18,7,46),(0x732b577f783a28fed6160,12,43),(0x1522ab1493e7fc07b36016,13,45),(0x696cd3c05374b76e3978,13,46),(0xcd85e8cabc0f035449c44,13,50),(0x16b092086afaf58b9ba44,13,52),(0xf6020e411d96a0aa7350e,13,53),(0x71994ebe1deff1264f3c0,13,55),(0x13be5df69308b22eca88,15,38),(0xe72081c3805e7d3b334e8,15,45),(0x1c0600c46c7d6e5ace664,15,46),(0x143b3a305e3bc3c5d790ba,15,50),(0x429d928dcfda6ff59eca4,15,52),(0xc2d6ed59a6842a837922,15,55),(0x150446562b7bc978b4944,16,22),(0x8aaa8749f8989c6f49d2e,16,52),(0x779d4b2a1943312a53b6e,16,55),(0x3911f32cd21854b6bb3e64,18,34),(0xb02b8cfff526ab9cb910,20,24),(0xe132dc86797c94671fdc4,20,36),(0xb5b2f4a4c55ebc6d3fdfe,20,52),(0x120e634da17d7bcc957774,21,34),(0x131cced9fb15c11ffc6e98,21,44),(0x32c2c45bdd795fa83ba,22,43),(0x5947b552f88ff6a28bed2,22,44),(0x88f81f475bd271a080930,22,51),(0x794735f0f1bdd5371d80,23,29),(0xaad4000d8ef8b7541fbec,23,34),(0x8c82e208ef4b9472070bc,23,36),(0x568ac2e066a90d04977c,24,24),(0x13d38fbfe2c719d4347bcc,24,46),(0x15b94db43cfcfa1180a2da,24,50),(0x74c8d20e43c6ef6a1be36,24,53),(0xa10f505c3534d23bfae9a,25,46),(0xf5e80c7d0185870a0520a,25,50),(0x5dc44a7f9dd76efad48f8,25,52),(0x133a8b0fcb59eef622f860,25,53),(0x1e7b5922a396ab53eaa8a0,26,36),(0xfd8949c505e4e0bec711c,26,50),(0x1cfc556e8d7fc1d64fd94,26,52),(0x2ca88663b733dd728cec,27,36),(0x140025bea37ec63ef499c0,28,36),(0x1d70bd5064fda6de57a02,28,49),(0x2de006a339ec7394af40c,29,50),(0x5ebef373781984d45032e,29,54),(0xb1cd4a2668dc7a43fba3e,29,55),(0x14014bdf38e30b039ff578,30,53),(0x839a6eec247339be9bdbc,31,36),(0x81510af0faed72ff104d6,32,55),(0x574739e2c11885fc8bd28,34,39),(0xba4b4661e1ec77741550,35,38),(0x31758058224693c638a1c,35,43),(0x399fd0fd206ddee2b918a,36,39),(0xde8aa364917c230386a6,36,41),(0x2dbc81f0aca9bb0ae554c,36,42),(0xd6e9f0d52d26e2b6be3b,37,43),(0xcb1c2a18ba1afd523b1,38,38),(0x1491c0d81ea581bf49aa,38,43),(0x46d7681f19cb96ba0e6,39,39),(0x1a797a19467bdd796160,39,43),(0x26f95802cc64529a4342a,39,54),(0x54304eb0ca0c4f5a537b,41,50),(0xe8da83a21927ac5beae2,41,52),(0x182127e9a82285d8c65c,41,53),(0xc9db6c34857ecb3eec19,41,55),(0xba7fe38d36b3364ae487,42,44),(0x94f7fefbb42192b904ac,43,45),(0x2263d50fbb8ad4187a9cf,43,52),(0x1374c839a706bfa57ffc,43,53),(0x326a24f4299f12a1d777b,43,55),(0x7a6815fd9b7fdefc29daf,44,46),(0x6c6fafc7fe831723bbe99,44,53),(0x1d4f52b6648af4c1386d1c,47,55),(0xb2f7daae30329e8183d8b,48,49),(0x83d329aa905e4acfd9150,48,55),(0x17f39bb2d0f6fbafc7bd7b,49,54),(0x40c95d4fe6c2efb08b09f1,50,54)]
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
theorem conclusion : AffineWireTree.Solves t1886 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1886

namespace W113Vega13.C04.N1887
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1887
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1887.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2f460911d2e871f68,0x1120010000111,[.raw 2 0x17f7fd5 6 0x13302013502]⟩,⟨2,0x8fcaa5f0f2eb2b972,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x6bb9d87307252985e,0x111011000021,[.raw 2 0x3575ffd 32 0x12c0202933701c83201af3101af2d122b032901c82401c8226e206e1004a615]⟩,⟨2,0x5f787607323d735b8,0x1001010000211,[.raw 2 0x1f77ff5 24 0x13402012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0xa91b89ccd8272100,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x1ac6e3845e9eed1b6,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x357c0aced63d1f09c,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x2c0e7ed3d74ce99f0,0x1101111200,[.raw 2 0x3f5d57f 11 0x12b192801261907013302]⟩,⟨2,0xbc5d22fe8b6c01d60,0x1001001010021,[.raw 2 0x1f7ddfd 25 0x132021437142c012b28220620081f021e021c0810020f2d15]⟩,⟨2,0xc8a9adc0e25f16e6,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013302]⟩,⟨2,0x11b76437b07f24f0,0x1001001011021,[.raw 2 0x1f7dd7d 15 0x13102192c012b012632243222190b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1887.length) := [(0x1a1ce6cb6d606cffa0,3,16),(0x812660ad0e3d1a684,3,20),(0x1eab4d882eb3be6d34,3,22),(0xd708f922c6ce95a6,3,43),(0x6df9a996addf9a56c,7,32),(0x13a4e5e16b5cdf2f0e,7,46),(0xa7fbbcf388068c310a,7,53),(0x1ec91d58f10329214,10,35),(0x12c661bfce2158cde,12,43),(0x6c81ceb9280923a08,13,36),(0x1f37d4144fd82855c,13,50),(0x7805a055f9bb84a20,13,52),(0x941bc9f530d037e54,15,32),(0x18a196b3c5ed50228,15,35),(0xc6f199626da7fce1c,15,36),(0x5c5d3fb19dc5cd3f8,15,49),(0x1a04e6ea4b5f3c2cc,16,36),(0x148dce7b028ec506e4,18,34),(0x3850747291866004,18,43),(0x281910ca0f2b443aa8,20,36),(0x15a7a70b57f7063de4,22,34),(0x1259b50981f410c700,22,36),(0x89470a172a458108,22,43),(0xe05ed6b3ae16d9cd6,22,44),(0x1c352837b9d2c4d6e,23,51),(0xc095a0cb241348360,23,55),(0x72aba7020d6f7b07c,24,49),(0xbcbb06b526637ff90,24,50),(0xd465d45a5bc38b780,25,50),(0xa75895b2b5e6b8a80,25,53),(0x21752445b1d989e76c,26,36),(0x1a5eec4cdfb8614db6,26,50),(0x197979273d95758ff4,27,36),(0x2329b0c773dd3b3b50,28,34),(0x9a69f746dee1f95a8,28,36),(0x503f03380ab889b2e,28,44),(0x116d4ba888c6e63b8,28,49),(0x4aa468081e8a252f8,29,35),(0x23ed4a73358863dbc,29,36),(0xeb52a8a86cc54dbd6,29,49),(0xb35f3396a5c06cc58,29,50),(0x8443af30207ae1608,31,36),(0x230935b034b02b710,32,43),(0x1db2cbe1d1504d284a,32,50),(0xbc0d33d249ff7d14,32,51),(0x61beaaf84b9bd247e,32,55),(0x8be08488fbd75fee0,34,35),(0x430337412454b6ea4,34,39),(0xc271a8029bd5a9a92,34,49),(0x2b33e83750852efbe,35,43),(0x565bf0b6ee1072d9a6,35,46),(0x28c2b10db3ca998d06,35,51),(0x6dad89bdde45e315e4,35,55),(0x2d1b38c080e9d318e,36,41),(0x2a4dff4a9cc0cbb19,37,43),(0x1a2e88d080dbee7d4,38,53),(0x7b9fd0dee622e050,38,55),(0x1781251db513885e,39,43),(0x161c4cfdb30bb4614,39,52),(0x9fdd41c65926fe1a,39,53),(0x1bed37cc843186124,39,54),(0x1306334908672410c1,40,44),(0xd6d40ac8aab64a08,43,49),(0x51b02fa80c1f34314,43,52),(0x1db25894b68e2d300,44,45),(0xbaddcafc5e89312e3,44,50),(0x34d1e512e4e6a8cb44,44,52),(0x2e427df6e2c181567b,44,53),(0xd890239115175e5e3,45,49),(0x18860c81a3aba93ba9,45,51),(0x3635a8b42fcb11ba02,45,55),(0x2390a759ad7991421e,46,52),(0x109de70e6b200fd98d,46,55),(0xe45466d7bd50acca3,48,49),(0x4c17f92a90d851b49,49,54),(0x2f87ab20f426ebad32,50,54),(0x8217eb3503499c4512,51,52),(0x19fc74a09930d88cfa,52,53),(0xa53323520d9d18759c,52,55),(0x234d0dfcf03a1f544b,53,55)]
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
theorem conclusion : AffineWireTree.Solves t1887 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1887

namespace W113Vega13.C04.N1890
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1890
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1890.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x2110c47c,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x9d9b6fd,0x111011000021,[.raw 2 0x3575ffd 32 0x12c0202933401c83201af3101af2d122b032901c82401c8226e186e1004a615]⟩,⟨2,0x1c70fe1,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802013302]⟩,⟨2,0xac9b9a2,0x1001001010021,[.raw 2 0x1f7ddfd 30 0x132024b3646344b304b2c032b041e021d021c021a1e183e10020f01a019]⟩,⟨2,0x41f8503,0x1001001020011,[.raw 2 0x1f7dff5 27 0x13202373632343730372c022b0220021e021d021a16182e0f7317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1890.length) := [(0x4b77d,0,0),(0x96e96,0,1),(0x971ac,0,2),(0x96e93,0,3),(0x97760,0,4),(0x97606,0,5),(0x974ee,0,6),(0x97297,0,7),(0x974b7,0,8),(0x97514,0,9),(0x97440,0,10),(0x971c7,0,11),(0x971f8,0,12),(0x4b69e,1,1),(0x97094,1,2),(0x9704f,1,3),(0x97b02,1,4),(0x97352,1,5),(0x9789e,1,6),(0x96f63,1,7),(0x9738b,1,8),(0x973c0,1,9),(0x9763c,1,10),(0x97501,1,11),(0x9701c,1,12),(0x4b878,2,2),(0x9738f,2,3),(0x9778c,2,4),(0x97306,2,5),(0x976ad,2,6),(0x97146,2,7),(0x97325,2,8),(0x972cd,2,9),(0x97563,2,10),(0x9742c,2,11),(0x9714f,2,12),(0x4b78d,3,3),(0x9764f,3,4),(0x972ff,3,5),(0x977b2,3,6),(0x96e9d,3,7),(0x9738f,3,8),(0x973a3,3,9),(0x9753a,3,10),(0x97765,3,11),(0x96e58,3,12),(0x4394c856,3,37),(0x1147947,3,39),(0xb2eb45e,3,45),(0x6605df53,3,46),(0x4b665,4,4),(0x970b1,4,5),(0x96f8a,4,6),(0x974b8,4,7),(0x971f8,4,8),(0x9717a,4,9),(0x97051,4,10),(0x972c6,4,11),(0x974c1,4,12),(0x4ba90,5,5),(0x96f5e,5,6),(0x9768c,5,7),(0x97423,5,8),(0x9745a,5,9),(0x9719b,5,10),(0x9714a,5,11),(0x975fa,5,12),(0x4b97f,6,6),(0x9736a,6,7),(0x9718a,6,8),(0x9714c,6,9),(0x9727c,6,10),(0x97497,6,11),(0x9744a,6,12),(0x196e70d4,6,34),(0x4b986,7,7),(0x974df,7,8),(0x97525,7,9),(0x973c0,7,10),(0x97323,7,11),(0x9714d,7,12),(0x8e4dc40,7,39),(0x13a4acb,7,46),(0x5b7fb7e8,7,50),(0x1f4647b05,7,54),(0x4b9a6,8,8),(0x97393,8,9),(0x972d2,8,10),(0x97252,8,11),(0x9747a,8,12),(0x4b9df,9,9),(0x972bb,9,10),(0x9726b,9,11),(0x974c8,9,12),(0x4b92c,10,10),(0x973e3,10,11),(0x973df,10,12),(0x4ba22,11,11),(0x974fa,11,12),(0x4b82b,12,12),(0x5068121a,12,24),(0x1e35f482,12,36),(0x9c5bee9,12,43),(0x184eda2,15,32),(0x1261e11d,15,50),(0x146809b4,16,32),(0x15a88da8,16,35),(0x22cd8b88,16,36),(0x1a2ce8e7,16,40),(0x90025bb,16,45),(0x158078ca,16,48),(0xb537c8,18,43),(0xad6406b,18,50),(0x22ecff27,21,36),(0x19f6016c,22,24),(0x9518ae4,22,44),(0xa892400,22,49),(0x9607a34,23,50),(0x10056207,24,32),(0x6dbd040a,24,36),(0x30107c86,24,45),(0x34b2db3d,26,50),(0x1212b6ff,27,50),(0xbfe7658,28,50),(0x7304a81,31,34),(0x111bdefc,31,36),(0xf59db3a,31,50),(0xe72bbea,31,52),(0x57576c12,32,34),(0x1067077,32,43),(0x4dbadd1b,32,51),(0x5f5b1c9,34,37),(0x68ff144,34,39),(0x14c06bb3,34,49),(0x31da4a32,34,54),(0x4a2b56d5,35,49),(0x9b0dd2d6,35,51),(0x1212a698,35,54),(0x3a341e1e,36,36),(0xc75eac,36,38),(0x2c08ce5,36,39),(0x3759f4,36,43),(0x20484656,36,46),(0xab6bfb98,36,49),(0xdfa1c6cc,36,51),(0x1120b6b,37,43),(0x4c62c9,37,49),(0x2e81d9,39,43),(0x883a2e0,39,44),(0x47b461,39,49),(0x10e6e22,39,51),(0x840fa1e,40,51),(0x105467c91,40,52),(0x2e01f7a,41,50),(0x8fa7b04,43,46),(0x100413ab8,44,45),(0x61e29229,44,46),(0x791069d4,44,52),(0x883ec1b2,44,54),(0x70b9f33b,45,51),(0x3110565c,47,54),(0x59cedaee,48,50),(0x492f5b44,48,52),(0x37ad803d,48,54),(0x1b7522c,49,54),(0x895f8782,51,54),(0x63d4ef9a,52,53),(0x4fb90cc1,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(13566,![26,9,-40,3,-18,36,-13,13,2,2,2,-4,5]),(0x1fa4e0,![1,26,13,3,-14,-15,4,-32,-10,-10,-3,40,-11]),(0x2e30200,![4,1,-3,2,-2,2,-3,1,2,0,-1,0,2]),(0x93093,![40,9,-28,16,-25,17,-25,14,17,5,-14,1,19]),(0x1ae2eb,![2,13,19,-13,-4,-15,7,-35,-10,-10,3,40,-18]),(0xa7cd8,![40,34,5,24,-31,1,-31,6,-10,-10,-11,2,13]),(0x20c67,![9,18,6,-38,-23,4,-5,-34,2,2,-13,40,-36]),(0x137b64,![33,-8,-33,-15,-16,40,-36,17,14,14,-13,-8,15]),(0x5aa3c,![20,40,28,22,-36,-22,-20,14,-9,-9,-17,-3,17])]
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
theorem conclusion : AffineWireTree.Solves t1890 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1890

namespace W113Vega13.C04.N1894
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1894
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1894.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x75072,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,0x56286,0x1001001010021,[.raw 2 0x1f7ddfd 28 0x13202019639012b012901fa22461e141c0a1b141a14100a0f02de15]⟩,⟨2,16564,0x111011000021,[.raw 2 0x3575ffd 32 0x12c0202933401c83201af3101af2d122b032901c82401c8226e186e1004a615]⟩,⟨2,18443,0x1021010000111,[.raw 2 0x1f77fd5 6 0x12e02013402]⟩,⟨2,44755,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,50538,0x1011010000112,[.raw 2 0x1d77fd7 6 0x12e02013002]⟩,⟨2,37452,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1894.length) := [(20334,0,0),(38669,0,1),(37499,0,2),(39766,0,3),(39816,0,4),(40352,0,5),(38908,0,6),(39353,0,7),(39700,0,8),(39671,0,9),(40379,0,10),(39306,0,11),(39414,0,12),(18952,1,1),(39098,1,2),(40239,1,3),(39261,1,4),(38712,1,5),(40484,1,6),(40658,1,7),(40151,1,8),(40130,1,9),(39032,1,10),(39657,1,11),(39713,1,12),(20639,2,2),(39059,2,3),(39237,2,4),(38129,2,5),(40184,2,6),(39684,2,7),(39268,2,8),(39340,2,9),(38498,2,10),(39745,2,11),(39519,2,12),(19802,3,3),(38782,3,4),(40029,3,5),(39174,3,6),(39191,3,7),(39129,3,8),(39005,3,9),(39073,3,10),(38958,3,11),(39298,3,12),(20034,4,4),(39479,4,5),(38608,4,6),(38785,4,7),(39227,4,8),(39335,4,9),(40209,4,10),(39460,4,11),(39190,4,12),(19354,5,5),(39489,5,6),(40374,5,7),(40191,5,8),(40242,5,9),(39682,5,10),(39197,5,11),(39293,5,12),(19751,6,6),(39012,6,7),(38810,6,8),(38698,6,9),(38521,6,10),(39176,6,11),(39329,6,12),(19298,7,7),(38671,7,8),(38548,7,9),(38982,7,10),(39007,7,11),(39299,7,12),(0x224562,7,46),(19454,8,8),(38849,8,9),(39480,8,10),(39141,8,11),(39258,8,12),(19417,9,9),(39610,9,10),(39179,9,11),(39261,9,12),(20262,10,10),(39341,10,11),(39163,10,12),(0x5050ae,10,56),(19703,11,11),(39248,11,12),(19656,12,12),(0x462fa,17,50),(0x456b8,18,34),(50961,20,45),(3058,21,50),(0x32c42,22,24),(0xc03a8,22,36),(81650,23,23),(0x6829e,23,36),(74055,24,24),(0x134d64,24,36),(0xa4757,24,46),(0x89493,24,50),(17666,25,36),(0x3707d,25,46),(0x1fc45,25,50),(0x4bb80,26,50),(92391,27,50),(80059,28,34),(0x240fa,28,50),(68400,29,50),(0x47279,30,50),(0x703ab,32,35),(0x1ab81,32,37),(7787,32,38),(77739,32,50),(0xaea3a,32,51),(0x2b5be,32,52),(93552,32,54),(0xc254f,32,57),(0x75d8e,33,50),(0x8156d,34,36),(0x14abab,34,37),(0x2f3bd,34,39),(0x37ad5,34,40),(0x427b3,34,45),(0x2adf4e,34,55),(0x3163da,35,40),(0x18ddd4,35,46),(0x32da4,35,55),(0x9c827,35,56),(0x2db7aa,36,36),(0x21b90,36,40),(0x1fbe06,36,44),(0x3e1f7,36,56),(0xcc4b3,37,40),(28718,37,43),(0x929d1,37,52),(0x21b92,37,55),(0x82127,37,56),(0xecfeb,37,57),(837,38,43),(14843,38,52),(15250,38,56),(51319,39,56),(70572,39,57),(0x17a46f,40,44),(0x21ea7d,40,50),(0xf138b,40,51),(0x108c81,40,52),(0x1f19d,40,54),(0x2fef0a,40,57),(0x24454,43,51),(7656,43,54),(0x1da4e1,44,46),(0x7fa5a,44,55),(0x39bf3,45,57),(0x1e047b,46,51),(0x1385b8,46,54),(0x17ba5f,46,57),(0x63034,50,56),(0x3d616,51,55),(44196,51,56),(0xcdf02,52,52),(0xedc6a,52,56),(0x1941ba,55,57),(0x427de,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(80493,![1,1,-1,0,-2,-1,-2,-3,2,2,-1,4,2]),(37242,![2,2,-3,4,-4,2,1,2,1,0,-3,-2,0]),(282,![16,24,-29,37,-40,24,13,22,6,-2,-25,-20,3]),(2011,![34,-15,-40,4,20,23,-23,-5,8,10,36,-3,-2]),(47,![3,-29,-10,13,5,-40,18,34,24,27,-2,4,1]),(6906,![1,3,-2,-3,-3,-2,3,0,1,-1,3,3,-4])]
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
theorem conclusion : AffineWireTree.Solves t1894 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1894

namespace W113Vega13.C04.N1895
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1895
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1895.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x2cf15,0x111012000011,[.raw 2 0x3577ff5 15 0x12c021939012b012632243203190b]⟩,⟨2,0x5809d,0x1001001010021,[.raw 2 0x1f7ddfd 31 0x1320246344b2c032b0196221e1f041e021d021c021a1e182010020f01a019]⟩,⟨2,0x4e01e,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,83230,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,52562,0x1001010200111,[.raw 2 0x1f77fd5 37 0x1c83903f43803db3301c8320a2b032a0c2732240ac622501864172816281207b61b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1895.length) := [(23169,0,0),(43376,0,1),(42574,0,2),(45664,0,3),(45604,0,4),(44870,0,5),(44424,0,6),(44498,0,7),(44764,0,8),(44740,0,9),(45372,0,10),(44857,0,11),(45745,0,12),(0xea952,0,50),(22084,1,1),(44866,1,2),(44855,1,3),(44006,1,4),(44963,1,5),(45077,1,6),(45052,1,7),(44993,1,8),(44979,1,9),(44936,1,10),(44995,1,11),(44805,1,12),(22959,2,2),(44231,2,3),(43564,2,4),(44796,2,5),(45151,2,6),(45074,2,7),(44889,2,8),(44888,2,9),(44448,2,10),(44809,2,11),(44107,2,12),(22522,3,3),(45036,3,4),(44462,3,5),(44116,3,6),(44191,3,7),(44343,3,8),(44346,3,9),(44829,3,10),(44453,3,11),(45118,3,12),(0xc0355,3,20),(0x1ecaf,3,39),(0x27e5fb,3,40),(0x1aa949,3,44),(0x1c1020,3,57),(22601,4,4),(44686,4,5),(44504,4,6),(44522,4,7),(44623,4,8),(44667,4,9),(44906,4,10),(44671,4,11),(45103,4,12),(0x122e43,4,50),(22226,5,5),(44424,5,6),(44442,5,7),(44434,5,8),(44437,5,9),(44447,5,10),(44447,5,11),(44482,5,12),(22295,6,6),(44561,6,7),(44478,6,8),(44486,6,9),(44219,6,10),(44415,6,11),(44079,6,12),(22263,7,7),(44475,7,8),(44468,7,9),(44254,7,10),(44449,7,11),(44179,7,12),(0x56fbf,7,40),(0x61f323,7,46),(22222,8,8),(44452,8,9),(44375,8,10),(44439,8,11),(44358,8,12),(22232,9,9),(44379,9,10),(44453,9,11),(44363,9,12),(22339,10,10),(44425,10,11),(44905,10,12),(0x26a67c,10,44),(22207,11,11),(44492,11,12),(22601,12,12),(15066,12,43),(0x1fed4,13,40),(42885,13,46),(0x21a94,13,57),(0x19692,15,36),(0x43e4c,15,55),(95434,15,57),(0x1de6a,16,29),(35718,16,36),(0x3f461,16,40),(82568,16,55),(0x895b3,18,34),(10834,18,43),(80632,20,24),(0x633ce,20,36),(64338,20,44),(87112,20,48),(83608,20,51),(0x78aab,20,56),(0xb128f,22,36),(0xd4099,24,36),(0x95e25,24,46),(0x61aed,24,49),(0x3a376,24,50),(76850,24,55),(0x925a4,24,57),(0x2819e,25,46),(0x4b285,27,36),(0x7440a,28,36),(0x24d01,29,35),(2818,29,39),(24356,29,49),(0x88e29,29,50),(52884,29,51),(0x1d4e7,30,36),(0x3dda0,31,36),(0x5a04f,34,34),(0x2179b0,34,36),(0x2387e,34,39),(0x8cb6f,34,45),(0x2e200b,34,46),(0xaa2bb,34,55),(0x1bb061,34,57),(31415,36,38),(40100,36,42),(0xc5f3a,36,44),(2257,38,43),(3592,39,43),(9022,39,44),(0x1ddf1f,40,44),(0x1d6e2,40,49),(0xe9b30,40,51),(0xcaead,40,52),(27225,43,46),(90702,43,51),(54638,43,55),(48915,43,57),(0x2d522,44,44),(0x10cb1e,44,46),(0x83c74,44,55),(0x124c9d,44,56),(0x11be75,44,57),(0x17bb27,45,50),(0x57af2,46,51),(0x477a0,46,54),(0x9e24d,48,50),(0x28d74,49,50),(0x90cf0,50,50),(0x16767d,50,56),(0x13cefc,51,55),(0xd1513,52,52),(0x1a8759,52,56),(0xb6021,52,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(58034,![0,1,0,1,-4,0,-1,-3,2,2,-2,3,2]),(67934,![1,2,-4,1,-3,3,0,4,1,1,-3,-1,-1]),(885,![40,-7,-30,30,18,1,-15,-12,-4,-4,20,1,33])]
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
theorem conclusion : AffineWireTree.Solves t1895 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1895

namespace W113Vega13.C04.N1896
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1896.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x95b22,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,71973,0x111011000021,[.raw 2 0x3575ffd 32 0x12c0202ed3814360a2d1e2b1421081a0c190192171414081304110c0f03a919]⟩,⟨2,7694,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x3391e,0x1001001010021,[.raw 2 0x1f7ddfd 31 0x1320246384b2c032b0196221e1f201e021d021c021a1e180410020f01a019]⟩,⟨2,95498,0x1021010000111,[.raw 2 0x1f77fd5 6 0x12e02013402]⟩,⟨2,452,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1896.length) := [(9459,0,0),(18155,0,1),(18472,0,2),(18707,0,3),(19182,0,4),(18420,0,5),(18841,0,6),(18585,0,7),(18735,0,8),(18837,0,9),(19048,0,10),(18954,0,11),(18970,0,12),(0x1099c9,0,50),(9122,1,1),(19922,1,2),(19313,1,3),(18662,1,4),(18294,1,5),(18666,1,6),(18577,1,7),(18555,1,8),(18435,1,9),(18547,1,10),(18683,1,11),(19846,1,12),(9070,2,2),(18185,2,3),(17881,2,4),(19219,2,5),(18733,2,6),(19004,2,7),(18953,2,8),(18904,2,9),(19469,2,10),(19162,2,11),(17726,2,12),(8629,3,3),(19022,3,4),(19370,3,5),(18168,3,6),(18149,3,7),(18488,3,8),(18383,3,9),(19426,3,10),(19355,3,11),(18353,3,12),(0x5267e,3,21),(0xb9dca,3,37),(3970,3,39),(0x318e3c,3,40),(0x26358c,3,46),(9229,4,4),(18703,4,5),(19053,4,6),(19075,4,7),(19131,4,8),(19307,4,9),(18775,4,10),(18948,4,11),(18223,4,12),(8563,5,5),(19297,5,6),(18493,5,7),(19215,5,8),(19130,5,9),(18739,5,10),(19074,5,11),(18966,5,12),(9161,6,6),(18457,6,7),(18336,6,8),(18206,6,9),(18521,6,10),(18789,6,11),(19207,6,12),(9065,7,7),(18539,7,8),(18421,7,9),(18851,7,10),(19154,7,11),(19221,7,12),(0x137ee1,7,32),(0x191e35,7,36),(0xdbcef,7,40),(0x4891e6,7,46),(0x209917,7,50),(58651,7,55),(9252,8,8),(18504,8,9),(18642,8,10),(18569,8,11),(19002,8,12),(9297,9,9),(18744,9,10),(18681,9,11),(18976,9,12),(8863,10,10),(18078,10,11),(18987,10,12),(0x30dbb4,10,44),(0x3084c,10,48),(0x1af08e,10,51),(8871,11,11),(18716,11,12),(8717,12,12),(79164,12,43),(6826,13,43),(61208,14,43),(9718,16,43),(7593,17,43),(13192,18,43),(2420,19,43),(0x2a3fd,20,24),(0x858cf,20,36),(0x6c179,21,36),(9166,21,43),(0x34630,22,24),(0x21f78,22,36),(0x854fd,23,36),(0x6d3a5,23,50),(0x7798f,24,35),(0xea4af,24,36),(3985,24,39),(0xbe889,24,46),(0xdbc80,24,50),(0xa6a32,24,52),(0x62aa3,25,40),(0x531bd,25,46),(59222,26,36),(0x56f59,31,35),(0x80ded,31,36),(7988,32,43),(0x49caf,32,44),(0x21422,32,51),(22582,33,43),(0x18f4b,34,39),(0x9b92c,34,40),(0x111cc5,34,46),(0x17cfc8,34,50),(0xfcfd0,34,55),(0xa047a,35,44),(0x4ac98,35,53),(0x1aadb6,36,40),(0xdc5cd,36,44),(0xe91e2,36,46),(0x46d7a,36,49),(442,39,43),(48282,39,44),(13441,39,48),(0x59b9b9,40,44),(0x1bff2,40,49),(0x53ca3,40,51),(0xa398a,40,54),(0x3a14b9,40,56),(53612,43,55),(67231,43,56),(0x255375,44,46),(0xb39bb,44,50),(0x1a6952,44,55),(0x719d6,44,56),(0x154677,46,51),(0xf1104,46,54),(0x905ed,48,50),(0x178bd8,48,56),(0x3e354,49,50),(0xc55d7,50,50),(32287,51,55),(0xee234,52,53),(0x1738eb,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(11046,![1,0,0,0,-4,0,-1,-2,2,2,-3,3,2]),(104,![4,19,-15,24,-30,16,38,40,-7,-19,-31,-29,9]),(665,![22,2,-8,0,-36,1,-25,-12,9,9,-40,36,13]),(1864,![4,-4,12,40,-13,-3,19,25,2,2,-30,-29,8]),(876,![11,37,-35,-8,-22,22,13,23,5,5,3,-7,-40]),(1176,![6,-3,0,-9,9,40,-16,3,-16,-16,-10,-14,13])]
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
theorem conclusion : AffineWireTree.Solves t1896 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1896

namespace W113Vega13.C04.N1897
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1897
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1897.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x6d7d2,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13302012802]⟩,⟨2,31565,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,65501,0x111011000021,[.raw 2 0x3575ffd 22 0x12c0232374b344b314b2d062b01290a181e10019611]⟩,⟨2,0x3cea9,0x1001001010021,[.raw 2 0x1f7ddfd 31 0x1320246344b2c032b0196221e1f041e021d021c021a1e182010020f01a019]⟩,⟨2,0x1cfcf,0x1011010200110,[.raw 2 0x1d77fd7 17 0x19371934322e012b01273223320d013002]⟩,⟨2,59801,0x110021000111,[.raw 2 0x35fdfd5 8 0x135020137020304]⟩,⟨2,518,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,25901,0x100101211001,[.raw 2 0x37ddd7d 17 0x1300219371934322e012b01273223320d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1897.length) := [(6023,0,0),(11040,0,1),(11491,0,2),(12001,0,3),(11573,0,4),(11969,0,5),(10905,0,6),(10663,0,7),(11932,0,8),(11378,0,9),(11208,0,10),(13287,0,11),(11766,0,12),(6303,1,1),(13177,1,2),(11380,1,3),(10937,1,4),(11101,1,5),(11157,1,6),(10927,1,7),(11291,1,8),(11191,1,9),(11596,1,10),(12549,1,11),(11622,1,12),(6059,2,2),(10893,2,3),(10875,2,4),(10816,2,5),(12229,2,6),(12000,2,7),(11304,2,8),(12019,2,9),(12001,2,10),(10729,2,11),(11455,2,12),(6026,3,3),(11786,3,4),(11730,3,5),(0x77b1e,3,6),(11752,3,7),(11744,3,8),(12250,3,9),(11502,3,10),(11389,3,11),(11761,3,12),(0x7c81c,3,21),(66575,3,22),(0x25f5f,3,23),(83756,3,32),(28182,3,38),(68115,3,39),(0x1d110a,3,45),(0x667686,3,46),(6779,4,4),(12246,4,5),(12543,4,6),(12584,4,7),(11025,4,8),(10897,4,9),(12965,4,10),(9405,4,11),(11214,4,12),(6186,5,5),(11321,5,6),(11950,5,7),(11340,5,8),(12413,5,9),(10559,5,10),(10903,5,11),(12240,5,12),(6100,6,6),(11954,6,7),(11200,6,8),(10672,6,9),(13075,6,10),(11244,6,11),(11370,6,12),(6353,7,7),(11202,7,8),(11246,7,9),(12049,7,10),(10416,7,11),(11705,7,12),(0x1b33d,7,22),(0x234c13,7,46),(0x8c60e,7,50),(6088,8,8),(12570,8,9),(10819,8,10),(12897,8,11),(12019,8,12),(5685,9,9),(10513,9,10),(12575,9,11),(11823,9,12),(7199,10,10),(10745,10,11),(10714,10,12),(0x37eeb,10,43),(7022,11,11),(11330,11,12),(5963,12,12),(0x3dc76,12,43),(43181,14,43),(565,20,43),(0x1872b,22,24),(1534,22,43),(0x7328d,22,44),(0x45e3a,22,55),(0x9051f,23,36),(0x16008b,24,36),(3661,24,39),(0xc879f,24,50),(84206,24,55),(0x340ca,28,44),(2678,29,39),(6655,29,43),(56517,31,35),(8754,31,39),(0x40c1e,31,52),(16520,32,43),(0x10cbfd,32,44),(0xfbb00,32,51),(0xc10d6,32,55),(3796,33,43),(73930,34,39),(0x9a4ca,34,53),(0x10e982,35,36),(0x5c34b,35,40),(0x1ef102,35,46),(16988,36,42),(0x1c0aa7,36,44),(0x208828,36,46),(0x21d90c,36,51),(71568,36,55),(1948,39,43),(24168,39,44),(31080,39,48),(24751,39,55),(0xe0e31,40,44),(0x18d147,40,49),(0x315ebc,40,51),(0x3f3191,40,52),(0x19e420,40,55),(1665,43,43),(28029,43,46),(40245,43,49),(2865,43,50),(0x4e471,44,44),(0x214f31,44,46),(0x18449f,44,50),(0x89a9c,46,48),(0x22b36,46,49),(0x2a6442,46,51),(1437,46,54),(0x364588,46,55),(0x222c6f,48,50),(0x25c45,49,49),(0x372a5,50,50),(0x1e6485,50,51),(0x1e6ff0,50,55),(0xb20e6,51,53),(0x6032c,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(31,![5,4,-1,0,-39,-6,-14,-21,26,26,-31,40,16]),(57112,![1,2,-2,0,-4,2,1,3,4,0,0,-3,-3]),(100,![12,23,-22,5,-37,16,10,28,40,-4,-1,-32,-30]),(656,![2,18,18,-26,-19,-40,19,3,-2,-15,28,23,-16]),(100,![32,23,-20,13,1,-35,21,0,-27,40,-5,-24,19]),(1493,![29,9,-12,2,-24,6,-23,-21,10,6,-30,40,-4]),(1069,![12,6,4,0,14,-26,12,-33,-14,-13,40,27,-9]),(379,![2,0,15,-22,23,9,-10,-19,-40,-5,-24,-3,31]),(3485,![27,18,-30,-13,-1,-25,20,6,-14,40,-2,-19,7])]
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
theorem conclusion : AffineWireTree.Solves t1897 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1897

namespace W113Vega13.C04.N1898
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1898
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1898.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x323294411f0072fb862a,0x112011000111,[.raw 2 0x35f5fd5 21 0x192d502c012b0c20021b021a0a180c0e3c11013502]⟩,⟨2,0x102c2adc362f185ce48a,0x1210010000111,[.raw 2 0x1df7fd5 15 0x1330219351930192c012b0126190b]⟩,⟨2,0x1de32e155c9e3bc50ae2,0x1002100111100,[.raw 2 0x1fdf55f 28 0x293357d2e01962d0b2b06260a1d321c3c180a163c1104bf15012c02]⟩,⟨2,0x47ed9b69b720d6c479ba,0x1021010000111,[.raw 2 0x1f77fd5 6 0x12e02013402]⟩,⟨2,0x11330e4194e1815b2706,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x229d7cdd8f60abc94d9c,0x110211000110,[.raw 2 0x35f5fd7 17 0x192c012b0126322419090135012d012c06]⟩,⟨2,0x87c0ed3f24769fc6b6a,0x111011000021,[.raw 2 0x3575ffd 32 0x12c0202c53502933402933102932d2c2b0929642414195a176e106e0f06eb17]⟩,⟨2,0x17a887f3b3f4036fbd3c,0x211011000011,[.raw 2 0x3d75ff5 15 0x12c02193519331930012b0126190b]⟩,⟨2,0xa83fc472981dd8c460a,0x1110210000110,[.raw 2 0x15f7fd7 17 0x19351933192c012b01263224190d012802]⟩,⟨2,0x30e3657674709b3b068,0x1011010200110,[.raw 2 0x1d77fd7 19 0x1935192e192c012b012632243223190f013002]⟩,⟨2,0x146e424581247d69bd2e,0x1001200111001,[.raw 2 0x1f7f57d 17 0x135012d012c06192c012b012632241909]⟩,⟨2,0x83561f64a001d5b2b7c,0x1002100111000,[.raw 2 0x1fdf57f 21 0x13502192d502c012b0c20021b021a0a180c0e3c11]⟩,⟨2,0x194723228b8b07e8b458,0x2001100111000,[.raw 2 0x3f5f57f 8 0x135020133020604]⟩,⟨2,0x2737274fc3e1ad6fb30,0x1001000111120,[.raw 2 0x1f7f55f 33 0x28350f310a2f032b01262823061c061a04160210040f040d0a03411b012c022404]⟩,⟨2,0x3794df92ca7ff8756ee,0x1001000111021,[.raw 2 0x1f7f57d 15 0x131022204192c012b012632241909]⟩,⟨2,0x241e601a15a313aa532e,0x1001000110021,[.raw 2 0x1f7f5fd 17 0x132022204192c012b012632243203190b]⟩,⟨2,0x558af368d2df170757b4,0x1001001010021,[.raw 2 0x1f7ddfd 31 0x1320246354b2c032b0196221e1f201e021d021c021a021804101e0f01a019]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1898.length) := [(0x4d64608808288a21fac,3,38),(0x558313eb6312df9760a8,4,25),(0x1fd0ae0aaac0077f2860,7,15),(0x5eaca8e84596f148e350,7,22),(0xd06e39df8a9ca358d54,13,50),(0x5e796d6c5857c9affc32,14,44),(0xeae2c497e416d69cc272,14,51),(0xb80cbac9771f757aea68,14,53),(0x87640669ff2b789d1490,15,35),(0x1317f393e9405fb9c200c,15,36),(0x1946be9b5486ebadffb8a,15,46),(0x106a4851930480c2f5fc,16,31),(0x14a74861861bd465e5ce0,16,35),(0x80088b579277138be2e0,17,35),(0x397ab7fa4511696ac8a6,17,51),(0x5bdcde8422c5e82bcd7c,18,35),(0x391d56a5feb6d69eb4,18,43),(0x52ddeb8328bb1df7f8a,18,48),(0x126eabc8837b48e54fbba,18,51),(0x12bbc0d505fda1ac66a0c,18,53),(0xb701655fd4542d26bf32,21,44),(0x40a139853efcc412dcc,22,22),(0x303583b678fae9cf0cf4,22,31),(0x2cfba8e52043e33ec4ea,22,51),(0x3b7fc00999bf19c2325a,22,53),(0xbbf13425ec0086243f2c,23,34),(0x7f57919da6bf5a927e96,23,44),(0xed612e54ea304da8644,23,52),(0xf1214fc243947f72b024,23,53),(0xc8cdc5ff8eb3d86ec770,24,36),(0x5e1321b634e9bce1f40,24,46),(0x70249bf7f6a31c2b6e3c,24,50),(0x765a653897913973d9a,24,52),(0x8e5a1653177264b33a9a,24,53),(0x3138e4c765735cb1ca24,25,32),(0x14038d12a400146f76bc2,25,46),(0x3a2b43bf0f404954b388,26,35),(0x10c628fb8ea6553fac476,26,50),(0x2d427b906b578133490a,26,51),(0x1b2daa883c632c2a6862,26,52),(0x367a74c586de56b12fb4,28,44),(0x140eaffc948d3350b4b8,28,51),(0x66512e68b2a2f626015c,29,36),(0x73b8a13f7f3638a0fcbc,29,44),(0x9163cf522cfb440ae8ac,29,50),(0x18a71d7652916baa6480,31,31),(0x12b5d2cb2bc98bcf871d4,31,36),(0x424b1a0da9de9f80a98,31,39),(0x7fd24413a2c88f4e2d08,31,53),(0x2e4445d8107f9040b6d0,32,32),(0x55bc6bee5d3240d18bc,32,43),(0x9190a80defdfb3aad18c,32,48),(0x6b8055edc52abb860f58,32,50),(0x38ccf11768e0c3b6dc92,32,52),(0x91560512ff8b90b60d08,33,51),(0x4d42b966fbfd441774e,35,38),(0x130cd00073e3b20357d8,35,41),(0x22a137333c480e304b0,36,41),(0x928f817b661d1d6177,38,43),(0x8b90fc8771fd28afcc,38,44),(0x19d651e12a8a7145b8a,39,43),(0x45f0150fd6bc3247421,39,48),(0x1619cecf4afe2ba77ff,41,44),(0xd61089fa33a0f56fda,42,43),(0xff3a301ae5f40a5a89d,42,44),(0x8f9a1e538b18cdbcb85,42,48),(0x1cd9197352ff49b114a8,42,53),(0x1a6b2ab04104e4ffbba,43,48),(0x17d4b9b0ec924596130e,43,51),(0x1833e25cdfebbd1b8b2c,43,53),(0xa5030831d43148afe8aa,45,53),(0x22e08bfadd233917d1733,48,50),(0x1cbd7f5417bdd3b4cc6e5,48,52),(0x3b47111ce1cb63be5193,49,49),(0xafa67012853543eefd64,50,50)]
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
theorem conclusion : AffineWireTree.Solves t1898 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1898

namespace W113Vega13.C04.N1900
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1900
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1900.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,67204,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020134020c04]⟩,⟨2,88382,0x1200100111100,[.raw 2 0x1fdf55f 8 0x134020c04012c02]⟩,⟨2,588,0x1002100111100,[.raw 2 0x1fdf55f 12 0x1340133012e020c08012c02]⟩,⟨2,0x22dfb,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013302]⟩,⟨2,0x2b07b,0x100100111200,[.raw 2 0x37df57f 8 0x13402012e020604]⟩,⟨2,13889,0x110110101120,[.raw 2 0x35d775f 29 0x5343233372c022b6e22161f041e021d021a02141610160f7819013202]⟩,⟨2,0x1c74d,0x2101111000,[.raw 2 0x3fdd57f 8 0x13302012e020b04]⟩,⟨2,34968,0x1101211000,[.raw 2 0x3f5dd7f 12 0x13302012e02240223020b08]⟩,⟨2,97427,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12e0224020b06013302]⟩,⟨2,30940,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,97015,0x1001001010021,[.raw 2 0x1f7ddfd 29 0x1320205343233372c022b6e22161f041e021d021a02141610160f7819]⟩,⟨2,0x20b30,0x1001001020011,[.raw 2 0x1f7dff5 10 0x132020134020a020706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1900.length) := [(1002,0,0),(2753,0,1),(2717,0,2),(2369,0,3),(2049,0,4),(2693,0,5),(2793,0,6),(2242,0,7),(2719,0,8),(2646,0,9),(2358,0,10),(1886,0,11),(1984,0,12),(1047,1,1),(2187,1,2),(2475,1,3),(2775,1,4),(2606,1,5),(2413,1,6),(3012,1,7),(2671,1,8),(2661,1,9),(2824,1,10),(2324,1,11),(2710,1,12),(1142,2,2),(2363,2,3),(2744,2,4),(2572,2,5),(2388,2,6),(2891,2,7),(2619,2,8),(2624,2,9),(2830,2,10),(2299,2,11),(2591,2,12),(1208,3,3),(2309,3,4),(2640,3,5),(2773,3,6),(2635,3,7),(2665,3,8),(2745,3,9),(0x210a32,3,10),(2019,3,11),(0x1c318f,3,12),(0x5bc7e,3,22),(86279,3,23),(0x1e6f9,3,28),(860,4,4),(2755,4,5),(2905,4,6),(2135,4,7),(2864,4,8),(2872,4,9),(2205,4,10),(1768,4,11),(1945,4,12),(1170,5,5),(2392,5,6),(2412,5,7),(2246,5,8),(2293,5,9),(2467,5,10),(3067,5,11),(2771,5,12),(1185,6,6),(2626,6,7),(2327,6,8),(2327,6,9),(2582,6,10),(3108,6,11),(2883,6,12),(1098,7,7),(2424,7,8),(2395,7,9),(2203,7,10),(2564,7,11),(2348,7,12),(71988,7,28),(1052,8,8),(2194,8,9),(2516,8,10),(3192,8,11),(2776,8,12),(1082,9,9),(2508,9,10),(3195,9,11),(2757,9,12),(1140,10,10),(2564,10,11),(2371,10,12),(0x12e947,10,35),(0x5d826,10,44),(0x46eb35,10,52),(491,11,11),(1656,11,12),(964,12,12),(0x10f15d,12,34),(0x33719,12,49),(0xebc1f,12,52),(0xa089b,13,36),(8430,13,44),(0xc5c01,13,46),(0x779b8,14,46),(15233,15,28),(0x321da,15,48),(67408,16,36),(0x3659d,16,45),(0xc3b88,16,46),(0x6ab7c,16,48),(15557,18,43),(56006,19,36),(0x2b13e,20,36),(23413,20,44),(0x51adb,21,36),(18119,22,24),(0xe1ebf,22,36),(15614,22,51),(0x82987,23,34),(0x5ad25,23,49),(19278,24,28),(76591,24,48),(8480,24,50),(6957,25,50),(43498,26,36),(62029,26,50),(0x64612,28,44),(0x26352,29,35),(19054,29,46),(0x46b8f,29,48),(0x2c9d1,29,50),(50362,31,44),(0x253eb,31,46),(0x235e7,32,44),(0x9dd17,33,36),(0x54613,33,44),(0xa10bc,34,34),(0x1e0e0d,34,35),(78914,34,45),(0x10679a,34,46),(0x1c663f,34,49),(0x2f4c40,35,46),(80061,35,49),(28558,36,41),(0x64b7a,36,45),(0x283e1,36,46),(0x19500,36,49),(10619,37,43),(3131,39,43),(13795,39,44),(13532,42,46),(16527,43,46),(531,43,50),(0xbad2f,44,44),(0x9fb62,44,46),(0x7e0a0,44,49),(0xa9781,46,46),(0xab5b5,49,50),(0x29335,50,50),(0xa6ae8,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(19,![24,-7,-3,10,17,-8,-15,3,-8,-8,-1,40,28]),(24,![5,-10,-33,17,-15,18,8,40,11,11,-15,-15,26]),(364,![13,-18,-16,2,40,-4,-14,21,-12,-12,22,13,15]),(23289,![0,3,3,1,1,-2,-1,-3,-3,-3,-1,4,0]),(1410,![3,-30,-28,-6,-7,20,12,26,28,28,8,-40,0]),(4463,![3,4,-4,1,0,3,-2,-1,0,0,-2,-1,1]),(1487,![17,-2,6,-9,10,-3,-20,-14,-10,-10,-2,40,14])]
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
theorem conclusion : AffineWireTree.Solves t1900 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1900

namespace W113Vega13.C04.N1903
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1903
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1903.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2ab93,0x1011012000011,[.raw 2 0x1d77ff5 11 0x134021930012b01261907]⟩,⟨2,0x1bd78,0x1001001020011,[.raw 2 0x1f7dff5 27 0x13202373632333730372c022b0220021e021d021a0218420f7317]⟩,⟨2,49968,0x1001001010021,[.raw 2 0x1f7ddfd 31 0x132022836053523332d302d2c022b0a22041e021d021c04182410120f641b]⟩,⟨2,0x2485e,0x1101001010021,[.raw 2 0x177ddfd 27 0x12f02283619352833012b5a2428230a22021e02140e100a0f4617]⟩,⟨2,52928,0x100102111100,[.raw 2 0x37df55f 11 0x1930012b01261907013402]⟩,⟨2,99167,0x111011000021,[.raw 2 0x3575ffd 32 0x12c0202933301c83201af3101af2d122b032901c82401c8226e106e0f04a615]⟩,⟨2,55658,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12e0224020b06013302]⟩,⟨2,41851,0x110110101120,[.raw 2 0x35d775f 31 0x2836053523332d302d2c022b0a22041e021d021c04182410120f641b013202]⟩,⟨2,4123,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020133020b04]⟩,⟨2,89717,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013302]⟩,⟨2,29916,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,57313,0x102101111000,[.raw 2 0x37dd57f 8 0x133020b04012e02]⟩,⟨2,80727,0x2101111000,[.raw 2 0x3fdd57f 8 0x13302012e020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1903.length) := [(9616,0,0),(18837,0,1),(19450,0,2),(19509,0,3),(19893,0,4),(19211,0,5),(18992,0,6),(19296,0,7),(19257,0,8),(19272,0,9),(19272,0,10),(19567,0,11),(20166,0,12),(0x2024f,0,50),(9825,1,1),(19687,1,2),(18890,1,3),(18792,1,4),(19246,1,5),(19331,1,6),(19578,1,7),(19477,1,8),(19484,1,9),(19591,1,10),(18958,1,11),(19091,1,12),(9850,2,2),(18620,2,3),(18984,2,4),(18962,2,5),(19452,2,6),(19451,2,7),(19131,2,8),(19103,2,9),(19928,2,10),(19819,2,11),(19058,2,12),(8919,3,3),(19823,3,4),(19455,3,5),(19442,3,6),(19220,3,7),(19791,3,8),(19755,3,9),(19055,3,10),(18622,3,11),(19210,3,12),(0x3a0aa2,3,35),(0x23bc9,3,45),(9785,4,4),(19167,4,5),(19263,4,6),(19636,4,7),(19158,4,8),(19153,4,9),(19793,4,10),(19988,4,11),(19658,4,12),(9818,5,5),(19369,5,6),(19376,5,7),(19607,5,8),(19589,5,9),(19053,5,10),(18678,5,11),(19015,5,12),(9530,6,6),(19474,6,7),(19536,6,8),(19527,6,9),(19074,6,10),(18629,6,11),(19359,6,12),(9311,7,7),(19094,7,8),(19120,7,9),(18785,7,10),(19645,7,11),(0x122694,7,12),(0x58e69,7,18),(92722,7,29),(83207,7,45),(0x24b12f,7,46),(0x20d80a,7,50),(9686,8,8),(19332,8,9),(18952,8,10),(19149,8,11),(18951,8,12),(9682,9,9),(18997,9,10),(19154,9,11),(18979,9,12),(9488,10,10),(19705,10,11),(19820,10,12),(0xc152b,10,48),(9767,11,11),(20233,11,12),(45334,11,43),(0x2aa674,11,45),(0x1416ba,11,53),(9691,12,12),(0x362243,12,48),(0x180c64,12,50),(0x2a75da,12,54),(0x454eb,13,54),(77303,14,29),(0x139cad,14,34),(75924,14,36),(1729,14,43),(0x6c9a0,15,52),(0x31b5e,18,24),(51862,18,43),(0x8605e,18,53),(0x1e467,20,36),(74443,21,36),(0x11a990,22,36),(81381,23,50),(32044,24,28),(0x9bd26,24,34),(0x22f22,24,36),(0x8873c,24,45),(0x30391,24,51),(0x1f13b,24,52),(0x5c8dd,24,53),(0x357e2,27,36),(0x4be03,28,48),(5555,29,43),(0xb6bcd,29,48),(97763,31,34),(0x6af3b,31,36),(0x2b89b,31,54),(24229,32,43),(0x9bafc,32,48),(12449,33,36),(0x267652,34,45),(83262,34,50),(0x3c0b0,34,53),(0x40a724,35,54),(2741,36,38),(36855,36,43),(0x1c48f,36,45),(0x20c294,36,46),(0x1edad5,36,53),(74822,38,54),(1655,39,43),(816,43,43),(41216,43,46),(96667,43,54),(0x4f63e,44,45),(47939,45,48),(0x8b662,46,50),(0xb9e7b,47,50),(81851,47,52),(0x25798,47,53),(0x429d5,47,54),(0x87b30,49,52),(1850,49,53),(0x84448,50,50),(0x2708a,50,52),(0x15bc55,52,54),(0x1a0da1,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1611,![20,-6,20,-13,22,-26,-16,4,-19,-19,22,40,31]),(0x1acfe,![2,2,-4,0,-1,4,-3,1,-1,-1,-1,0,4]),(1550,![11,-16,-18,-40,9,-3,1,11,11,11,10,-13,-2]),(406,![2,14,-6,-26,15,7,20,-40,-6,-6,-27,17,-6]),(720,![40,-1,-35,19,-18,3,28,8,-9,-9,26,34,-40])]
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
theorem conclusion : AffineWireTree.Solves t1903 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1903

namespace W113Vega13.C04.N1906
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1906
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1906.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1bcc87c2f3d19520d496ba4,0x1011012000011,[.raw 2 0x1d77ff5 11 0x134021930012b01261907]⟩,⟨2,0x159deee59d91c594b8faef0,0x111011000021,[.raw 2 0x3575ffd 32 0x12c0202933301c83201af3101af2d122b032901c82401c8226e106e0f04a615]⟩,⟨2,0xbb692461704bfb72e3b3fc,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013302]⟩,⟨2,0x37f4e8d12405ab0ed6203e6,0x1101001010021,[.raw 2 0x177ddfd 15 0x12f021935012b012632243222190b]⟩,⟨2,0x1fa965139a277e606415cd4,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x3b3c8d06fdaa62042979ce6,0x1001001010021,[.raw 2 0x1f7ddfd 31 0x132020537053528332d2c022b6e22141f061e021d021c04181610140f731b]⟩,⟨2,0x33f52083ed69dcf8a5ceb5e,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020133020b04]⟩,⟨2,0x1575aa8226bd099baad3898,0x100102111100,[.raw 2 0x37df55f 11 0x1930012b01261907013402]⟩,⟨2,0x371cdb1e3dee483e3d2751e,0x1011010200110,[.raw 2 0x1d77fd7 13 0x1934012b012632221909013002]⟩,⟨2,0x8aaa29fbe6d2fb8b767a262,0x110012000111,[.raw 2 0x35f7fd5 10 0x1380201360133012e06]⟩,⟨2,0xc4fb5ab2a783b06c3d19b6,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1380136012e06013302]⟩,⟨2,0xf6ef8ec1fcde67d37d166e,0x101001010021,[.raw 2 0x377ddfd 29 0x13702053519341433052d012b322402200219081604140c100a0f3c19]⟩,⟨2,0x29fe154dc06d2ab9119184,0x1010110101120,[.raw 2 0x1dd775f 29 0x53519341433052d012b322402200219081604140c100a0f3c19013702]⟩,⟨2,0x7c6df10db5ab48d71938fc6,0x101001020011,[.raw 2 0x377dff5 25 0x137020a3505340a320a2e1e240a230a2206200618080f1915]⟩,⟨2,0x3b8ab813a3c42f99ec7c740,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x946c07ddb100bf35e7ce44,0x110110101120,[.raw 2 0x35d775f 31 0x537053528332d2c022b6e22141f061e021d021c04181610140f731b013202]⟩,⟨2,0x6127b300292af8977b9074,0x1100100110120,[.raw 2 0x17df5df 15 0x192f012b012632243222190b013502]⟩,⟨2,0x1f2f926083d7a2bdf1764f0,0x1000100111120,[.raw 2 0x1fdf55f 32 0x2933301c83201af3101af2d122b032901c82401c8226e106e0f04a615012c02]⟩,⟨2,0x274f910e716b8b1ea99a402,0x1102111000,[.raw 2 0x3f5f57f 10 0x1330201380136012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1906.length) := [(0x13ff914876fa9aaedc9190e,11,43),(0x227aafa615e88ff18de4688,13,36),(0x1254e7fee84744a63e515800,13,46),(0xba1b0c8d9bde319c4da2724,13,55),(0x1a54e0cd5f69095727cc58f4,14,36),(0x6775a80691386f0be26056,14,43),(0x15182b6b14140e66b2901c4,15,15),(0x279eeca67874cd7bfb8a440,15,35),(0xd85c4cb098f75fa4ee65206,15,45),(0x15fbe236d64d90dd3616c8ce,15,56),(0xc43f900d676508008c50c,16,43),(0xc24232761ae86f57927bfe8,16,45),(0xa43205da0f73a95eeced84,16,49),(0x4fc7da36fa23ea91f4657e0,17,36),(0x2a3cc6924479abd2eb64c7a0,18,34),(0x125157d6ff8100af17f56958,18,36),(0xfbcca9b4c494620f68eef2,18,43),(0x8c6699a688468e63789628c,18,49),(0xf970ec3a85990a5e87894b8,18,53),(0x1c94003c9f6cce3d33b3d566,18,54),(0x270e81a122a438b9e1d3a84,19,34),(0x3b46866f2936c0faae8700,20,34),(0x197c32e321fd01d9a75a5da,20,53),(0x10cc90aa9a469a826496b48,22,34),(0x3df8e43b84fdb6d7775487e,22,46),(0x78b6450d55804d84858d19a,22,53),(0x1a15af365d26d8b97cb14b4c,23,34),(0x8f1412886580117112650,23,50),(0x1933bd441dbc475957cc856,23,53),(0x9d62e12fa2d9acc92dd58,24,28),(0xfb1c0073eb2108edcb33040,24,45),(0x195d79fdf7d11bde0297ce68,24,52),(0xa4826d9518aa4c8ea6d391e,25,46),(0x4589aa3eee4c7e9cfeacc6c,26,34),(0x43f0c84d1a1c643b91f648,26,36),(0x6a12f7533628c8f6db552fa,26,45),(0x18805094664bdbe447425d9c,27,36),(0x1d92a229bf89809487083098,28,36),(0xf4ecb77749ee6c05362f198,29,35),(0xfbd3743782dc6ea4e14428,29,36),(0x549b70f8713f9cf5dd00652,29,45),(0xa541aff0f68c28f6bac5a,29,48),(0x18a4a9319556c747e6ba206,29,53),(0x9cbf6e0ab89466f3746c8e,31,43),(0x9136e10e1874488ca823b88,31,53),(0x9d62e12fa2d9acc92dd58,32,32),(0x79d76bcd3f1bebd75591bb0,32,35),(0x157635fadc0669042928c,32,43),(0x2a666482367a5522ad47746,34,39),(0x145f55093b6982eecd00342,34,42),(0x3011a2d0f255b5c58b2f0ae,34,43),(0x65251c16e054f131cb0f88,35,38),(0x5003864ec0fdd1e0b7f752,36,39),(0x123f96953d32f3fa69f45b6,36,41),(0x26fe3ada9908e810860211,39,43),(0x82358106a2a2bd0f745e13,41,45),(0x1ec39d6ba1cf9294620cb3,41,46),(0x52814d47e3256f8e31af9b,41,50),(0x1151cc0f3e8373a9a257340,41,53),(0xbce6c0aef2b23c075dac8b,41,55),(0x243ea4d9755111b7a9598,42,43),(0xa7336a2a2ea2ffae077f0d,42,53),(0xf0767d7fdc9f6662ee371,43,43),(0x1d75075b5f1e9d29d3f943dd,44,52),(0xb170a7898693994637eff4,46,53),(0x10a5d452946dd3f80f335f35,46,56),(0x9f7ecdec53d7fae260e555,48,49),(0x8c04df536ff70e8fc95a630,48,55),(0x67a14b9714c7ac561d9f07d,49,49),(0x2de3a540037f49f5cd4be28c,50,55),(0x189e43f488794e48364f2992,51,51),(0x9352be4a833859e00c51e5a,54,55),(0x18c1e538b83b0e2fd1845067,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1906 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1906

namespace W113Vega13.C04.N1907
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1907
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1907.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x369a3a12b89ef2c72df062,0x1011012000011,[.raw 2 0x1d77ff5 11 0x134021930012b01261907]⟩,⟨2,0x5bc73ff1b7998035e889d2,0x112011000011,[.raw 2 0x35f5ff5 28 0x12c020293387d2e01962d0b2b06260a1d321c3c180a163c1104bf15]⟩,⟨2,0x971da5de65a1fbe1d03446,0x1002100111100,[.raw 2 0x1fdf55f 28 0x293387d2e01962d0b2b06260a1d321c3c180a163c1104bf15012c02]⟩,⟨2,0x5491300dc27e00e8c8b322,0x100102111100,[.raw 2 0x37df55f 11 0x1930012b01261907013402]⟩,⟨2,0x4568fe0ca43fe4960952c8,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0xeebf63666147e854bd85e,0x1002100111000,[.raw 2 0x1fdf57f 23 0x138020537052e052c0a230220021f021b0218020e0f13]⟩,⟨2,0x2ec80f3b16492c027de2f8,0x1101001010021,[.raw 2 0x177ddfd 15 0x12f021935012b012632243222190b]⟩,⟨2,0x29270184bf1e509c643ca0,0x1001200111001,[.raw 2 0x1f7f57d 17 0x138012d012c06192c012b012632241909]⟩,⟨2,0x3ef887163b950ffb2f5e58,0x1001001010021,[.raw 2 0x1f7ddfd 31 0x132020537053528332d2c022b6e22141f061e021d021c04181610140f731b]⟩,⟨2,0x1fd0414c5ec3ab1f3c1bb6,0x110211000111,[.raw 2 0x35f5fd5 27 0x192d322c012b64240a20021f0c1b0219020f0a0e28075017013802]⟩,⟨2,0x140ff7ceab8962dbd1ada,0x100101211001,[.raw 2 0x37ddd7d 13 0x130021934012b012632221909]⟩,⟨2,0x1d56271d79caeb158f1e46,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013302]⟩,⟨2,0x59c7f6ee81d13810a20d8,0x1011010000112,[.raw 2 0x1d77fd7 6 0x12e02013002]⟩,⟨2,0x10fbfa1a379a01f9015b38,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020133020b04]⟩,⟨2,0xd2cf8694909bb138c0cc8,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x834cdbb33a27a20959a0e4,0x101001020011,[.raw 2 0x377dff5 25 0x1370205380a3505320f2e1e240a23062002190418080f1915]⟩,⟨2,0x3683ebc3da3fcfbe58b968,0x101001010021,[.raw 2 0x377ddfd 31 0x137020a380a351434012b3c240820041902180217081606140c10060f411b]⟩,⟨2,0x32cc9333beae582aab0184,0x110211000110,[.raw 2 0x35f5fd7 17 0x192c012b0126322419090138012d012c06]⟩,⟨2,0x433a49ee518863293136ea,0x1011010200110,[.raw 2 0x1d77fd7 13 0x1934012b012632221909013002]⟩,⟨2,0x379f6dbf653faf4e994de,0x1000100111201,[.raw 2 0x1fdf57d 11 0x12d02192c012b01261907]⟩,⟨2,0xa61bfd44c11eedfac57a2,0x2101111000,[.raw 2 0x3fdd57f 8 0x13302012e020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1907.length) := [(0x2698d87c7eeabe1b0369a28,3,16),(0x27b66856c433c0f12430e6,11,43),(0x1af3503f321c3c35692474,13,13),(0xda42f1a7cf479c5658a3c,13,15),(0x77fdfb1a4817cdfd18723c,13,53),(0xa9aa2ce368d838dbd9eaae,13,55),(0x11026fb247efb5150606576,14,56),(0xa1386269d16475863280c,15,15),(0xaa620464bf4c92f7c10208,15,35),(0x401e56fa164816d70a000e,15,49),(0xa715b84fd9a8a1ddbe60b0,16,45),(0x9053732c217b7d85cd6c2,18,43),(0x1a6a36ba2aa1ad0deaf80ca,18,45),(0x8094f03376d11e16e571f2,18,54),(0xbd9fd293cbd7ad4bdd918,18,56),(0xc36f626e98182a04bba6ec,21,34),(0x3292d32aceea1ec81c1958,21,46),(0x4f1ebc66196c6b5f7f8e70,22,31),(0x60f8d44fbbe72a90365c,22,46),(0xc2dfa727e73c562b375d90,23,34),(0x1c12481cbe0d2b9a5a7d180,23,56),(0x227c6385270da38aadd7f4,24,40),(0x3f4dcf8da2c355c232330,24,42),(0x14adf5f383ff153c10d982e,24,45),(0xa92b15e56c551347998ac2,24,51),(0x3d426a621b92bb78bc03ee,24,52),(0x7de376ee0695e7a22f76e0,24,53),(0x9e592a15a464a8936bdb8c,24,56),(0x2b0788be57c6e2f0ab7e4c,25,44),(0xbd2746779140ac9f5cfaec,25,46),(0x804cf89e5336fd97688eda,25,55),(0xd3129f1f3b78dd165dd6fc,26,45),(0x6b340f1b09681f755a77cc,27,35),(0x2b86a2d92e73c138ee1af3c,27,36),(0x32ac9b49cbc88ba4e2396,27,43),(0x1edf4d7a2d04ecda961914,27,53),(0x56f81ca506298fa03340d0,28,36),(0x8cebe1e676b2f2e5b54f30,29,35),(0x104e7376b5a480fac71faa,31,43),(0x12f9baa6b0224b0d1ad608,31,45),(0x509193cb8955b2f7289e0,32,43),(0xf7b4fa0c3c18efec7320e6,32,48),(0x26981b04ca115f53917fa,32,55),(0x174784d198eb2951f36921a,33,48),(0x143ce3fc23689d172268a4,34,42),(0xd311a09fe7401a5edd232,34,43),(0xbc55269d95d86526a85c8,35,38),(0x1d722ec4267054434c7ec0,35,39),(0x204d5f1e209065ad9e5e7c,35,41),(0x6b6fef53185f97d85e1a2c,36,38),(0x41bb35808c09824c948a7e,36,41),(0x1ee0984acd576a4b7ebd2,38,48),(0x24506590db955ad25bf74,39,43),(0x2f70f0b7a0dac882adf5c,39,48),(0x321ad4fcf523344097a463,41,44),(0x14ba7cbfbe7b4ca79278b6,41,53),(0x10eafe62f476efc3d4c9c2,41,55),(0x14d0f08262e2000f0b7c0,42,43),(0xb99ed2adc081c39098917,42,45),(0x7fcddf9c10d13bb4f2d7d,42,51),(0xf5036861e4f36d4a41999,42,53),(0x18c1767a4975a9530e843,43,43),(0xd818fcf7a72dae5a18ca4,43,48),(0x395293ec793b73f04450ff,43,56),(0x1f6c25ae4a5c71024317298,49,55),(0x10ccb0e52bd8d2e457522cf,50,55),(0x3b7e987ec737b15fa9a05de,51,51),(0x825895e6840db8ec0cb23f,52,55),(0x6da425ada2adfbc32abdf5,54,54),(0x2803165be93e72878298279,54,55)]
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
theorem conclusion : AffineWireTree.Solves t1907 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1907

namespace W113Vega13.C04.N1908
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1908
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1908.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x21b77,0x111012000011,[.raw 2 0x3577ff5 15 0x12c02193719321930012b0126190b]⟩,⟨2,0x38a41,0x1000102111100,[.raw 2 0x1fdf55f 15 0x193719321930012b0126190b012c02]⟩,⟨2,15421,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020133020b04]⟩,⟨2,18633,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x1f77d,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013302]⟩,⟨2,0x1cf46,0x1001001010021,[.raw 2 0x1f7ddfd 31 0x132020535233305302d2c022b5a22101f041e021d021c04181410120f641b]⟩,⟨2,79681,0x102101111000,[.raw 2 0x37dd57f 8 0x133020b04012e02]⟩,⟨2,77534,0x1110210000111,[.raw 2 0x15f7fd5 10 0x12e0224020b06013302]⟩,⟨2,32794,0x2010110101100,[.raw 2 0x3dd775f 6 0x13702012f02]⟩,⟨2,3138,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x132020137020b04]⟩,⟨2,93039,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013702]⟩,⟨2,58649,0x1001002010011,[.raw 2 0x1f7fdf5 15 0x1320219371930192c012b0126190b]⟩,⟨2,3515,0x1101211000,[.raw 2 0x3f5dd7f 12 0x13302012e02240223020b08]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1908.length) := [(7989,0,0),(16431,0,1),(16387,0,2),(15490,0,3),(15952,0,4),(15188,0,5),(15534,0,6),(15496,0,7),(15975,0,8),(16204,0,9),(15538,0,10),(16090,0,11),(16160,0,12),(0x573ef,0,50),(7589,1,1),(17446,1,2),(15433,1,3),(16923,1,4),(14128,1,5),(17022,1,6),(15459,1,7),(15246,1,8),(15133,1,9),(16495,1,10),(15599,1,11),(15773,1,12),(7166,2,2),(15947,2,3),(15656,2,4),(16925,2,5),(14909,2,6),(15263,2,7),(16251,2,8),(16426,2,9),(14346,2,10),(16747,2,11),(16112,2,12),(8049,3,3),(16029,3,4),(16291,3,5),(15911,3,6),(16170,3,7),(15182,3,8),(15313,3,9),(16725,3,10),(16012,3,11),(16191,3,12),(68000,3,35),(0x4fe6bb,3,48),(0x90e40,3,55),(7481,4,4),(16580,4,5),(14599,4,6),(16263,4,7),(15979,4,8),(16022,4,9),(15841,4,10),(16156,4,11),(16314,4,12),(7372,5,5),(17833,5,6),(15773,5,7),(15721,5,8),(15440,5,9),(16626,5,10),(15205,5,11),(15286,5,12),(6801,6,6),(16677,6,7),(16191,6,8),(16424,6,9),(15715,6,10),(16055,6,11),(16357,6,12),(7706,7,7),(16247,7,8),(16264,7,9),(15283,7,10),(16024,7,11),(15631,7,12),(8128,8,8),(16163,8,9),(16010,8,10),(14945,8,11),(15088,8,12),(7933,9,9),(16225,9,10),(14922,9,11),(15127,9,12),(7502,10,10),(17102,10,11),(16575,10,12),(0x78b78,10,36),(8146,11,11),(16624,11,12),(27343,11,43),(8305,12,12),(0x4da355,12,45),(66734,14,34),(2436,14,45),(91957,15,36),(95140,15,45),(0xc4ce2,15,46),(0x2ff7b,15,55),(18182,16,43),(11130,17,43),(0x25751,18,24),(55736,18,43),(47321,18,53),(0x9d597,23,34),(11893,24,28),(18545,24,29),(0x37ceb,24,34),(0x1a536,24,45),(19953,24,48),(0xb8a2b,24,50),(0x2b916,24,51),(0x7b76d,24,53),(0xd3564,24,55),(0x2124b,25,50),(3106,27,43),(11632,29,43),(0xd5770,29,48),(47619,29,53),(0x6b6e2,29,55),(37623,32,36),(748,32,43),(0xed864,34,36),(16981,34,43),(0x1c78d7,34,44),(0x18dab1,34,45),(0x1bfdc7,34,48),(0x28c5e5,34,55),(0xb89be,35,36),(0x1893e7,35,46),(0xacadc,35,49),(83286,36,38),(0x573882,36,44),(28115,36,51),(0x2fd154,36,53),(0xb570b,36,55),(19981,38,45),(144,42,43),(5834,42,53),(3960,43,43),(44731,43,45),(17590,43,46),(0x286b3,43,55),(0xb8704,44,49),(15868,44,50),(0x1a1ef,45,45),(0x26bd08,45,54),(0x14bdef,45,55),(0x740b7,46,50),(0x28da87,46,53),(0x4cd89,48,51),(68538,48,54),(0x15950b,48,55),(0x46968,50,50),(0x2984e,50,53),(0x816f3,51,53),(0x41448,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(6525,![1,-1,1,-2,-4,1,1,-1,4,4,-2,-2,-3]),(8,![6,40,-40,19,-26,33,-32,-1,11,11,-25,26,15]),(3793,![40,22,9,-30,4,-19,-13,-2,-1,-1,-3,2,2]),(1580,![11,-5,-33,1,31,-10,40,-31,3,3,-29,18,-8]),(1166,![4,17,-3,23,2,-3,-6,-9,-28,-24,15,40,37]),(822,![40,-5,10,-16,2,-12,8,15,-9,-20,22,-9,-6]),(165,![15,20,-21,-27,-4,31,-40,11,-3,7,-2,1,5])]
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
theorem conclusion : AffineWireTree.Solves t1908 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1908

namespace W113Vega13.C04.N1910
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1910
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1910.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x219a9,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201360135013306]⟩,⟨2,0x21e9a,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1360135013306012c02]⟩,⟨2,0x29589,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13602013302]⟩,⟨2,0x1d3a2,0x1112010000111,[.raw 2 0x15f7fd5 15 0x1360135012e012c0209020b013302]⟩,⟨2,60893,0x1002100111100,[.raw 2 0x1fdf55f 12 0x13601350233012e08012c02]⟩,⟨2,55177,0x1110010001121,[.raw 2 0x15f7f5d 11 0x136021933012b01291907]⟩,⟨2,24921,0x1210010001111,[.raw 2 0x1df7f55 10 0x1360201350133012c06]⟩,⟨2,1735,0x2110010001111,[.raw 2 0x35f7f55 10 0x1360201350134013306]⟩,⟨2,42186,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x3059b,0x1001001010021,[.raw 2 0x1f7ddfd 31 0x1320246334b2c032b0196221e1f041e021d021c021a021820101e0f01a019]⟩,⟨2,30794,0x1011010200110,[.raw 2 0x1d77fd7 13 0x1934012b012632221909013002]⟩,⟨2,10024,0x1001000111021,[.raw 2 0x1f7f57d 15 0x131022204192c012b012632241909]⟩,⟨2,10614,0x1001000111120,[.raw 2 0x1f7f55f 15 0x1931012b012632221909012c022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1910.length) := [(25048,0,0),(50407,0,1),(50292,0,2),(50073,0,3),(50069,0,4),(50092,0,5),(50138,0,6),(50137,0,7),(50129,0,8),(50036,0,9),(50161,0,10),(50179,0,11),(50100,0,12),(25004,1,1),(50021,1,2),(50124,1,3),(50590,1,4),(50089,1,5),(50106,1,6),(50209,1,7),(50061,1,8),(50027,1,9),(50278,1,10),(50038,1,11),(50051,1,12),(25112,2,2),(50166,2,3),(50223,2,4),(50113,2,5),(50111,2,6),(50060,2,7),(50104,2,8),(50187,2,9),(50063,2,10),(50173,2,11),(50140,2,12),(25086,3,3),(50106,3,4),(50188,3,5),(50149,3,6),(50195,3,7),(50192,3,8),(50185,3,9),(50180,3,10),(50198,3,11),(50216,3,12),(7437,3,14),(0x5519d,3,24),(19750,3,39),(0x264241,3,44),(0xe1f7b,3,53),(25344,4,4),(49995,4,5),(50053,4,6),(50418,4,7),(50056,4,8),(49785,4,9),(50514,4,10),(49792,4,11),(49845,4,12),(0x7744f,4,36),(0x275e5,4,50),(25114,5,5),(50228,5,6),(50159,5,7),(50237,5,8),(50289,5,9),(50112,5,10),(50238,5,11),(50234,5,12),(25090,6,6),(50143,6,7),(50192,6,8),(50243,6,9),(50104,6,10),(50204,6,11),(50250,6,12),(25136,7,7),(50136,7,8),(50025,7,9),(0x200a6,7,10),(50000,7,11),(50112,7,12),(783,7,28),(0x250947,7,46),(0x57c5e,7,50),(0x4f5087,7,52),(25117,8,8),(50262,8,9),(50087,8,10),(50219,8,11),(50239,8,12),(25176,9,9),(49986,9,10),(50354,9,11),(50342,9,12),(47961,9,54),(25212,10,10),(50034,10,11),(50021,10,12),(24951,10,43),(0x136690,10,44),(25210,11,11),(50293,11,12),(25162,12,12),(7593,13,43),(99548,13,45),(47054,13,46),(89375,13,54),(9932,14,43),(0x3e055,14,51),(0x6402b,15,45),(65568,16,31),(15670,16,43),(0xd1763,16,45),(0x2772a,16,48),(0x69aa7,22,54),(0xaee1f,23,34),(0x779a4,24,34),(0xe7614,24,51),(0xe9bc7,24,52),(21796,26,54),(0x1a96f,28,35),(0x36e78,28,44),(0x68743,29,35),(0x3eb28,29,36),(0xdc265,29,44),(5796,31,39),(0x7a80c,32,35),(0x58a6d,32,36),(0x420d6,33,36),(0x202bb2,34,35),(0x184b96,34,36),(35320,34,42),(4285,34,43),(0x205526,34,44),(0x137a87,34,46),(0xd960e,34,52),(0x1cdc43,34,53),(0x9234f,34,54),(31422,35,39),(7183,35,43),(0xeaf4f,35,49),(0x4f170,35,51),(0x103dc2,35,52),(0x1a9c05,36,40),(0x1626cc,36,44),(0x292e41,36,46),(0x8d671,36,51),(32126,37,43),(704,38,43),(3025,39,43),(4699,42,51),(22088,43,44),(49830,43,46),(38604,43,53),(11332,43,54),(0x12e103,44,46),(0xcda1f,44,52),(0x1f580b,45,50),(0x4ff2c,46,50),(0x3eaaf,46,54),(0x24c3e,47,54),(0x5c631,48,52),(0x12a592,50,50),(0x25a3d,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(729,![1,10,-9,0,40,-6,-5,15,-6,-19,22,-20,-15]),(49084,![3,1,-1,-1,4,-2,-2,-3,-1,2,-4,2,1])]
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
theorem conclusion : AffineWireTree.Solves t1910 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1910

namespace W113Vega13.C04.N1912
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1912
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1912.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,87558,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020135020304]⟩,⟨2,98473,0x1200100111100,[.raw 2 0x1fdf55f 8 0x135020304012c02]⟩,⟨2,0x22212,0x1002100111100,[.raw 2 0x1fdf55f 12 0x1350133012e020308012c02]⟩,⟨2,278,0x1112010000111,[.raw 2 0x15f7fd5 8 0x12e020b04013302]⟩,⟨2,23018,0x1112010001111,[.raw 2 0x15f7f55 10 0x12e020b020306013602]⟩,⟨2,29558,0x1110010201111,[.raw 2 0x15f7f55 12 0x1370222020c020308013602]⟩,⟨2,0x3cd70,0x1001001010021,[.raw 2 0x1f7ddfd 31 0x1320246334b2c032b0196221e1f041e021d021c021a021820101e0f01a019]⟩,⟨2,6673,0x1001001011021,[.raw 2 0x1f7dd7d 15 0x13102192c012b012632243222190b]⟩,⟨2,88086,0x1110012000111,[.raw 2 0x15f7fd5 8 0x137020c04013302]⟩,⟨2,27461,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x13501340133060137020304]⟩,⟨2,46498,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04013702]⟩,⟨2,5469,0x1102110000,[.raw 2 0x3f5f5ff 10 0x136020137020c020306]⟩,⟨2,4471,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020137020c04]⟩,⟨2,13064,0x1101210000,[.raw 2 0x3f5ddff 12 0x1360201370222020c020308]⟩,⟨2,67268,0x110012000111,[.raw 2 0x35f7fd5 8 0x137020133020c04]⟩,⟨2,0x188c3,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020133020b04]⟩,⟨2,12584,0x1011010200110,[.raw 2 0x1d77fd7 13 0x1934012b012632221909013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1912.length) := [(2237,0,0),(6093,0,1),(7378,0,2),(5593,0,3),(5214,0,4),(6099,0,5),(6100,0,6),(5344,0,7),(6281,0,8),(4699,0,9),(5234,0,10),(5863,0,11),(4668,0,12),(2936,1,1),(5236,1,2),(5333,1,3),(6660,1,4),(6297,1,5),(6441,1,6),(4188,1,7),(6561,1,8),(4381,1,9),(4263,1,10),(6108,1,11),(4496,1,12),(1642,2,2),(5564,2,3),(7751,2,4),(6063,2,5),(6156,2,6),(4468,2,7),(6330,2,8),(5273,2,9),(4818,2,10),(6383,2,11),(5796,2,12),(2978,3,3),(5873,3,4),(6003,3,5),(5905,3,6),(5914,3,7),(5984,3,8),(5909,3,9),(5879,3,10),(5884,3,11),(5954,3,12),(60993,3,38),(0x24793,3,39),(0x16ad11,3,48),(0x73d1c,3,51),(98045,3,52),(17379,3,54),(0x1b127c,3,55),(1978,4,4),(5164,4,5),(5082,4,6),(7103,4,7),(5065,4,8),(6132,4,9),(6966,4,10),(5219,4,11),(5905,4,12),(0x69ed8,4,50),(0x259771,4,52),(2559,5,5),(5034,5,6),(6842,5,7),(4813,5,8),(7107,5,9),(6792,5,10),(5133,5,11),(6778,5,12),(2521,6,6),(6842,6,7),(4758,6,8),(7077,6,9),(6784,6,10),(5125,6,11),(6760,6,12),(2411,7,7),(7017,7,8),(5133,7,9),(4840,7,10),(6587,7,11),(5200,7,12),(0xd2743,7,44),(0x17da3f,7,46),(2422,8,8),(6506,8,9),(7216,8,10),(5535,8,11),(6921,8,12),(3115,9,9),(4581,9,10),(5418,9,11),(4827,9,12),(2493,10,10),(6813,10,11),(5134,10,12),(0x1bc7ca,10,44),(3190,11,11),(6569,11,12),(36328,11,43),(2444,12,12),(76750,12,43),(0x2cf90,15,35),(0x782b9,15,45),(0x1fec0,15,46),(0x85f98,16,45),(41088,16,48),(8850,18,43),(0x54516,22,34),(0x9b482,23,34),(22493,24,28),(67190,24,34),(0x3191b,24,36),(1022,24,43),(0x283d3,24,48),(0x505ff,24,50),(0x69af5,24,52),(0x35a58,29,35),(15423,29,43),(0x7161d,29,48),(50348,31,34),(0x55558,31,36),(0x2753f,32,35),(0x1bc89,33,52),(0x20dd20,34,36),(5173,34,38),(0x243d8,34,39),(22622,34,42),(0x33204,34,45),(0x1f992a,34,48),(0x8f2f3,34,55),(0x1ccbf0,35,46),(0xaec84,35,49),(0xc592b,35,50),(0xbd64a,35,53),(0x1bff6,36,40),(0x3145a,36,44),(0x30325c,36,46),(0x386a01,36,51),(0x282177,36,55),(759,38,43),(2274,39,43),(43389,43,46),(5373,43,47),(4720,43,52),(0xeb534,44,44),(0xcc29f,44,52),(0x80e96,44,54),(0x44d59,44,55),(0xd7417,45,49),(69100,45,50),(0x34017,46,53),(0x9a48e,46,55),(0xaa02d,48,49),(0x5f14d,48,52),(0x2c378,49,50),(39494,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3660,![0,0,1,0,-4,1,1,-2,0,1,-2,2,1]),(2313,![3,7,16,0,-5,-11,-11,5,10,-40,19,29,1]),(899,![7,-1,-6,0,12,3,3,10,10,8,16,-40,-32]),(3007,![28,2,-40,0,32,-8,-8,-6,-12,24,-1,-3,27]),(1374,![14,40,34,0,-38,-35,-35,39,-38,26,40,-20,27])]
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
theorem conclusion : AffineWireTree.Solves t1912 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1912

namespace W113Vega13.C04.N1913
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1913
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1913.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x47af4,0x1002100111100,[.raw 2 0x1fdf55f 28 0x293377d2e01962d0b2b06260a1d321c3c180a163c1104bf15012c02]⟩,⟨2,94160,0x112011000011,[.raw 2 0x35f5ff5 28 0x12c020293377d2e01962d0b2b06260a1d321c3c180a163c1104bf15]⟩,⟨2,36492,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,91189,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020133020b04]⟩,⟨2,99007,0x1001200111001,[.raw 2 0x1f7f57d 17 0x1370130012e06192c012b012632241909]⟩,⟨2,4063,0x110211000111,[.raw 2 0x35f5fd5 23 0x1e363c353c2e232c01290a240c203a1f0c197813013702]⟩,⟨2,0x1bf0e,0x112011000111,[.raw 2 0x35f5fd5 23 0x1930192e372c012b0c20021b021a0a180c0e3c13013702]⟩,⟨2,12653,0x1001200111000,[.raw 2 0x1f7f57f 23 0x137021e363c353c2e232c01290a240c203a1f0c197813]⟩,⟨2,21536,0x1012010001111,[.raw 2 0x1df7f55 10 0x12e0203040136020b04]⟩,⟨2,0x38d83,0x1001001010021,[.raw 2 0x1f7ddfd 31 0x1320246334b2c032b0196221e1f041e021d021c021a021820101e0f01a019]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1913.length) := [(3539,0,0),(7082,0,1),(7058,0,2),(7064,0,3),(7027,0,4),(7102,0,5),(7099,0,6),(7077,0,7),(7073,0,8),(7047,0,9),(7118,0,10),(7103,0,11),(7026,0,12),(3556,1,1),(7120,1,2),(7061,1,3),(6941,1,4),(7033,1,5),(7073,1,6),(7155,1,7),(7094,1,8),(7213,1,9),(6990,1,10),(7003,1,11),(7092,1,12),(3546,2,2),(7087,2,3),(7067,2,4),(7075,2,5),(7087,2,6),(7351,2,7),(7153,2,8),(7176,2,9),(7019,2,10),(6697,2,11),(6874,2,12),(3543,3,3),(7071,3,4),(7100,3,5),(7082,3,6),(7046,3,7),(7093,3,8),(7044,3,9),(7034,3,10),(7038,3,11),(0x6a46ff,3,12),(0x4d767,3,16),(0x736c2,3,24),(0x515528,3,35),(0x41311a,3,36),(0x2ac009,3,45),(0x1a0ff6,3,46),(0x268a2d,3,52),(0xb8881,3,53),(0x354908,3,55),(3352,4,4),(6970,4,5),(6941,4,6),(6544,4,7),(6953,4,8),(7051,4,9),(6992,4,10),(7926,4,11),(7739,4,12),(0x90593,4,44),(0xb95a3,4,46),(0x264c59,4,52),(7559,4,55),(3621,5,5),(7218,5,6),(7244,5,7),(7225,5,8),(7136,5,9),(6901,5,10),(6677,5,11),(6702,5,12),(3606,6,6),(7187,6,7),(7204,6,8),(7147,6,9),(6951,6,10),(6744,6,11),(6749,6,12),(3545,7,7),(7220,7,8),(7248,7,9),(6730,7,10),(6774,7,11),(6763,7,12),(0x10bcac,7,46),(0xadbaa,7,50),(3609,8,8),(7129,8,9),(6887,8,10),(6661,8,11),(6695,8,12),(3531,9,9),(6969,9,10),(6651,9,11),(6687,9,12),(3631,10,10),(7825,10,11),(7623,10,12),(0x3ea71,10,24),(0x14858a,10,48),(3976,11,11),(7829,11,12),(0x18bb93,11,34),(0x488258,11,35),(3871,12,12),(0x53784,13,48),(0x23f9b,14,34),(18756,14,45),(0x294b4,15,45),(0x78f99,15,48),(44738,16,45),(0x3950c,17,35),(0x216f1,18,34),(60941,18,35),(0x3c6ad,22,35),(0x19931,22,45),(0x2b987,23,34),(0xb482b,24,35),(0xddeba,24,36),(843,24,43),(0x4460d,24,45),(0x1a88d1,24,55),(0x7612a,28,35),(47341,28,48),(0x20ae3,29,48),(0x24d59,31,31),(0x23c02,31,32),(0x59ef3,31,35),(0x1aabe,31,43),(0xa3887,32,35),(0xc9c33,32,36),(8136,32,43),(0x63bda,32,52),(0x65793,32,55),(0xa9196,34,34),(0x31ac90,34,36),(71248,34,43),(0x2fe79d,34,44),(0x80a9a3,34,52),(0x262b05,34,53),(0x44f3f,35,43),(0x124baf,35,44),(0x3d823,35,51),(0x16d0f0,36,40),(15046,36,43),(0x17b28c,36,44),(0x6ed74,36,46),(0xb9255,36,51),(2364,38,43),(18807,43,45),(0x1aba9,43,53),(22519,43,54),(0x40545,43,55),(0xd7f57,44,50),(0x22cf9b,44,55),(0x122da7,45,46),(0xcac0f,45,53),(0x8fcc2,45,55),(0x58b19,46,50),(0x19ec06,48,48),(0x3ddd5e,48,55),(0x1b9a7b,50,50),(73592,51,52),(27254,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(687,![1,4,-10,0,40,-4,-3,18,-4,-11,21,-21,-14]),(884,![1,3,10,1,-21,15,14,17,15,12,-21,-40,-36])]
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
theorem conclusion : AffineWireTree.Solves t1913 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1913

namespace W113Vega13.C04.N1917
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1917
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1917.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x41b03682e8301005b4cfc,0x1011012000011,[.raw 2 0x1d77ff5 11 0x135021930012b01261907]⟩,⟨2,0x78002b9e308d092817896,0x1110010000112,[.raw 2 0x15f7fd7 8 0x134020c04012802]⟩,⟨2,0x7d86c6619c5537966aa4,0x100102111100,[.raw 2 0x37df55f 11 0x1930012b01261907013502]⟩,⟨2,0xf506313da3b52393a33c,0x111011000021,[.raw 2 0x3575ffd 15 0x12c021931012b012632243222190b]⟩,⟨2,0x7139aaf970bd798b6c16a,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013202]⟩,⟨2,0x696613c51168202acc62,0x1011010200110,[.raw 2 0x1d77fd7 13 0x1935012b012632221909013002]⟩,⟨2,0x1292f7aea70040caeae90,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1917.length) := [(0x11953a79f66ce96f6f1258,12,24),(0x28f68f7a4e57e46f692b2,12,43),(0x7dbfd93ab9c63fe7b7d4c,13,45),(0x15fd3fc531789db35ace8c,13,51),(0xb33df2f1b9d41d2db80a2,13,53),(0x256627d7df34d03dc09c,15,36),(0x3037e44fb57a45c291e82,16,40),(0x13b6bd06909c9218e320a,16,45),(0x4b17d385a9ab2e40e76f6,16,51),(0x33a46af5be5313773b6a8,16,53),(0x915e4c954c85f3c6ba14,17,29),(0x1123d4593cbb86e8a4c1c,17,34),(0x23488b8a245652ee81d2,17,49),(0xbbeb1a91445b34cd00d8,18,24),(0xd7798d11dafc5bfc3398,18,34),(0x587c25458fb9715b7a26,18,43),(0x15fa536c28ad0f683d3d86,18,47),(0x454fec624b68369fa7fe0,18,49),(0x27a0ea9b001d1fda50284,20,24),(0x1240a8f0369b5635713a88,20,48),(0x3860269ab80b7bd947a8c,21,49),(0xfba9ddf3320ac40f690dc,22,36),(0x474ca4b55f47ba4939e02,22,49),(0xcbd196d182911808a6470,22,52),(0x15ddddd373e5c793d5de38,23,34),(0x1597b13ba618259b76494,23,36),(0x83e5d3154963952614df6,23,49),(0xf194449993db5dc11da18,23,53),(0x11a4a7b877056f8a41dc0,24,24),(0xa070c3d19e8eb4047a8,24,34),(0x4d954ab7bcd075c87cbe,24,38),(0xaab94193e12fa1a851204,24,45),(0x1516c0062b4bcdcd318f72,24,53),(0x1e0c9ce1d156374b276c0,25,28),(0x2e09df7299b7a119f9e6c,25,32),(0x21790ed0b2aa644338a3a,25,45),(0x37bea6e7736a0f420d04e,25,50),(0x118383e8ffd8bb5786140,25,53),(0x17c9afca63457eb0883c8,28,36),(0x4afc78b1ba97443133976,28,44),(0x18d7e3ddb24404f74e44a,28,48),(0x4cde634fc7e67aaa12ba4,28,49),(0x58cd36c0ed291ca3d428,29,32),(0x33cab7cc1bfad5777ebe,29,38),(0x275b1afa7b4cfa51568,29,39),(0x275628c3869ab68fb8b8e,29,40),(0xac76648cdb56a429744,29,43),(0x64e865ae726d5eed555d6,29,48),(0x59ab02c32da640f74110,30,40),(0x3b968c89e97493b3fe776,30,50),(0x8d13b13c80ae9bd4845f2,30,51),(0xfba9ddf3320ac40f690dc,31,36),(0x34e5012fe535d710a2344,32,32),(0x501351d886a88ff4e4de,32,43),(0x7e989bf7ec0510cf3666a,32,44),(0x9d6397159ab7b7ac933d2,32,48),(0x3a684fa1df704f8da6dae,32,49),(0x163115329ae5963e8506c2,32,50),(0x7bf0fb590d40d3bfd4f1a,32,52),(0xb982ff925b1e3f27d6a2,33,49),(0x3212fba3e0933ed159188,34,39),(0x8f4caed1d451e615ba62,34,42),(0x68ac8d91d814d394cdf8,34,43),(0x1a64b81efac1504adf839a,34,45),(0x13b029e252f82d1faf98,36,38),(0xa1f291aa2d766917ccca,36,39),(0xae80eda71f2bb261887c,36,42),(0xa8a193449f7bbb8783f,38,43),(0x351d3fdc4fbc73362d04,38,49),(0x20c372802858609b1241,39,43),(0xace798d3df3efaff8290,39,44),(0x177b4ad6f24d0e4e5b432,39,49),(0x295a9e34465e50cd5f19,39,51),(0xf3b3cf6b8c641cae08a4,39,53),(0x1411567277aac27df20b20,40,50),(0x95143e32f2fb71190111,41,53),(0x3cd5e17351a2e6f114d,42,52),(0x2a6d1bd9ff9fb51df564b,43,46),(0x15b16603f9e658b25adb3,43,47),(0x558d76e81e7b1b33258d,43,52),(0xb579d608d9d01e0d8011d,44,53),(0x78f1ee003de6845b71743,45,49),(0x126369a8a490cd51562a17,45,52),(0x42aae3ebdd2b96ce70cb2,46,47),(0x1d03bd9e55d25b65774f1,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1917 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1917

namespace W113Vega13.C04.N1918
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1918
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1918.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x216ca,0x211011000011,[.raw 2 0x3d75ff5 8 0x12c020135020c04]⟩,⟨2,42805,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1340131012506013502]⟩,⟨2,0x2f0dd,0x100100111200,[.raw 2 0x37df57f 8 0x13502012e020604]⟩,⟨2,0x4d357,0x1110010000112,[.raw 2 0x15f7fd7 8 0x134020c04012802]⟩,⟨2,14942,0x1100100111200,[.raw 2 0x17df57f 10 0x135020c040133020604]⟩,⟨2,14849,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x3ac7a,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013202]⟩,⟨2,33461,0x210010000111,[.raw 2 0x3df7fd5 10 0x1340201350131012506]⟩,⟨2,7294,0x100101111002,[.raw 2 0x37dd57f 6 0x13002012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1918.length) := [(14990,0,0),(31996,0,1),(32135,0,2),(32135,0,3),(30674,0,4),(31410,0,5),(31561,0,6),(31191,0,7),(31501,0,8),(31472,0,9),(31640,0,10),(31806,0,11),(31205,0,12),(15604,1,1),(31146,1,2),(31304,1,3),(31798,1,4),(31411,1,5),(31359,1,6),(31711,1,7),(31293,1,8),(31313,1,9),(31353,1,10),(31034,1,11),(31269,1,12),(15494,2,2),(31087,2,3),(31733,2,4),(31514,2,5),(31352,2,6),(31889,2,7),(31380,2,8),(31460,2,9),(31299,2,10),(30923,2,11),(31568,2,12),(15114,3,3),(31537,3,4),(31499,3,5),(31030,3,6),(31409,3,7),(31620,3,8),(31647,3,9),(30920,3,10),(31303,3,11),(32602,3,12),(15473,4,4),(31498,4,5),(31305,4,6),(31523,4,7),(31515,4,8),(31568,4,9),(31344,4,10),(31302,4,11),(31823,4,12),(15655,5,5),(31502,5,6),(31008,5,7),(31434,5,8),(31403,5,9),(31514,5,10),(31906,5,11),(31199,5,12),(15670,6,6),(31464,6,7),(31562,6,8),(31497,6,9),(31339,6,10),(31505,6,11),(31888,6,12),(0x7c207,6,34),(15142,7,7),(31365,7,8),(31315,7,9),(31443,7,10),(32497,7,11),(31046,7,12),(0x202551,7,36),(0x20b659,7,51),(15711,8,8),(31376,8,9),(31568,8,10),(31585,8,11),(31187,8,12),(15647,9,9),(31551,9,10),(31546,9,11),(31122,9,12),(15651,10,10),(31477,10,11),(31895,10,12),(0x132cb5,10,23),(10612,10,32),(0xe77ef,10,35),(0x898ca,10,40),(64763,10,43),(0xee5a8,10,48),(0x2ba668,10,50),(0x82f67,10,53),(15291,11,11),(31839,11,12),(14984,12,12),(0x47461,12,43),(0x259b6d,12,51),(31325,13,18),(0x31742,13,28),(0x2d847,13,51),(17484,16,18),(79290,16,45),(0x46f31,16,49),(0x30f6a,16,51),(18630,18,29),(0x274d9,18,36),(0xca8f5,18,49),(0x4f070,20,35),(0x61dc0,20,36),(0x1bbd4,20,49),(2613,21,39),(0x78cce,23,34),(48314,23,36),(11993,23,39),(0x4143e,23,49),(0x3c3a8,24,36),(0x44da9,24,49),(0x5d022,24,51),(4422,25,39),(0x4e7eb,25,49),(0x5941c,25,51),(0x8c245,26,36),(13447,27,36),(11640,27,39),(0x1032e3,28,36),(24021,28,43),(0x90db9,28,44),(42882,29,32),(2095,29,39),(0x288f2,29,45),(95185,29,50),(0x521a1,30,36),(0x4bce9,31,36),(2287,31,39),(0x4d2fa,32,34),(3492,32,43),(0x4356d,32,52),(3293,34,38),(0x200883,34,40),(0x47cb9,34,49),(0x29281b,35,50),(0x140b83,36,44),(0x2db21b,36,50),(91,39,39),(7743,39,40),(361,39,42),(3567,39,43),(49262,39,44),(24452,39,49),(51821,39,51),(0x1067c5,40,44),(5220,41,49),(33426,42,49),(80595,43,52),(0x96aa3,44,49),(0x1fb544,44,51),(86004,45,52),(0x11d672,46,49),(0x117f3b,46,52),(0x6bc18,51,52),(0x41f2c,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23189,![0,2,2,-3,-1,-1,-1,-4,0,0,-1,4,2]),(728,![4,-16,-16,31,5,14,13,40,-3,-3,12,-36,-22]),(3459,![10,-3,-11,-30,-12,13,-9,25,9,9,-10,-21,40]),(35055,![3,-2,-1,1,1,-4,-3,2,1,1,0,2,0]),(193,![15,25,40,11,-9,-11,-27,8,-32,-32,11,-22,13])]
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
theorem conclusion : AffineWireTree.Solves t1918 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1918

namespace W113Vega13.C04.N1922
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1922
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1922.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xff95683705d8eb37f504c,0x11011000021,[.raw 2 0x3d75ffd 27 0x13702053405310a300a2f012b0a22021d021802120610060f1917]⟩,⟨2,0x5b7158957f5312189a4f4,0x1101001010021,[.raw 2 0x177ddfd 27 0x12f0214371935012b322432220820021e081802140610020f3217]⟩,⟨2,0x4c3139bccced971232bcc,0x111011000021,[.raw 2 0x3575ffd 31 0x12c0203db34048d316430322d2c2b042906d22406d222281401e60f089a15]⟩,⟨2,0x3189be6fa03a6ade16fa,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012f02]⟩,⟨2,0x7ac8e9854a467ff01137e,0x110110102100,[.raw 2 0x35d77df 6 0x13202013102]⟩,⟨2,0x6ca473dd9f94c947f9892,0x1100102111100,[.raw 2 0x17df55f 13 0x1930012b0126320c1909013702]⟩,⟨2,0xa0b98b185bfd776c56d8e,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013202]⟩,⟨2,0x34f63cc3a56321295da74,0x1100100111102,[.raw 2 0x17df55f 10 0x132012f012d06013702]⟩,⟨2,0x597b0f25825c97b3d545c,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x5f1a811cac069ac4958c,0x12110101100,[.raw 2 0x3dd775f 10 0x1340133013206012f02]⟩,⟨2,0x64436beb190b04fc9e394,0x1001001210011,[.raw 2 0x1f7ddf5 19 0x19371934192f192d012b01293223320f013202]⟩,⟨2,0x22c6499c57ed64bc0be3e,0x110110100120,[.raw 2 0x35d77df 11 0x1932012b01291907013102]⟩,⟨2,0x51adcabb8053d1481eed8,0x1101001010012,[.raw 2 0x177ddf7 10 0x12f0201370132012d06]⟩,⟨2,0x8168cf0ba179355aadf6a,0x12010000111,[.raw 2 0x3df7fd5 10 0x1330201340132012f06]⟩,⟨2,0xf12bd18998364503bc96e,0x110012000111,[.raw 2 0x35f7fd5 6 0x13602013402]⟩,⟨2,0xbc0f8b16e2f544cedef4,0x1000100111120,[.raw 2 0x1fdf55f 31 0x3db34048d316430322d2c2b042906d22406d222281401e60f089a15012c02]⟩,⟨2,0x3db1627e6896ec85647da,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1922.length) := [(0x2c7a7adcadcafc073924a0,3,16),(0x15afd29b28e725636594d0,13,45),(0xe9c9d64a6c24f8536eee,13,47),(0x7f8ac16eb1000be3d8ae2,13,49),(0xa34ca15f85768a7a3745a,13,51),(0x97c77148c4c9f04d76e2c,14,29),(0xc4bd143108686d77130c,14,43),(0xa7bbadae595c41542fdd6,14,49),(0xb266c453874c3b34a126,14,51),(0x29db77cf1d8b2cc10c638,15,15),(0x1880dcf37bfe691ec5efc,15,22),(0x2730b73370340d93b7cb22,15,45),(0x1852cad89b9c0369aec560,15,46),(0xd9a5f0bb62140f03f7da,15,49),(0x15a6a46482b61f734281d8,15,50),(0x227dfaaa048c37b9438d86,15,54),(0x231a0cdbec2a34397c778,16,16),(0x90396b2b11f84e2e76750,16,34),(0x256dac2902bb89cd6fcf34,16,45),(0x2060c9da5cfde4356e17e,16,49),(0x16d7ffbaa4274a17c35ca,17,43),(0x10eb4ee3ad8733e0dee9ec,18,18),(0xb2d86fb844698a6deefe4,18,24),(0x62afbe530963be973b560,18,29),(0x1bb9a024004425d679a2a,18,43),(0x343e9290e5b891670f8bb0,18,49),(0x7fda26529d508750598ba,18,52),(0x1225478d188819208eb83c,20,36),(0x23287c9b2e3efbbc8225c,22,24),(0x6ce2990dc57c09e723d10,22,36),(0x2d3b04ec461c885e19c092,22,49),(0x4e785e8a65497d348a7964,23,34),(0x1206efd922de0a3709dff2,23,55),(0x1313a987a8394c8b179b0,24,29),(0x890130bd0080e71cdd7f0,24,34),(0x4dc1c84b0f02b39c6a9f8,24,46),(0x11bcc1d7456bf2b28c16ea,24,51),(0x1233b28e959fc10e371780,25,45),(0x19212d8f4d8ecb1d6f36bc,25,51),(0x6b3b7f9c000874deec41e,26,45),(0xa042f85b4c72574c26892,26,51),(0x6d62b7c3d52adf439e0368,28,36),(0xc69132801e28df897bd08,28,48),(0x15c6eb69277f352e3a5d0,29,31),(0xfd2a20d4b3b2da57bb520,29,54),(0x4a59bff0342fb2277981a,30,48),(0x84d44021c013070b0f8c,31,43),(0x17559ca3e499fbc1a6a96c,31,51),(0x532ebb5b719bbd7d4cf1e,31,53),(0x1313a987a8394c8b179b0,32,32),(0xa1b5df0ba548c0cc16e,32,38),(0x95f96979b8891aa6c9c,32,43),(0x16a7b0c453da22065650de,32,48),(0x34758089f4cd670687b3e,33,48),(0x524a7a4b758d66f913018,33,49),(0xd539115fe955d33d09144,33,54),(0x1fdae88274e5d3e076f06,34,39),(0xabcf378a7b2e7c71a81ea,34,42),(0x280b522a67b1acb661e64,35,38),(0x557ac3a66e19dbbbbb36,36,39),(0xcc66db1712b81561520a,36,41),(0x3a47a0ee1ed5e89d3dc1c,36,42),(0x61f933d7ddbb06177018,39,43),(0x24f3579b6f28d4cfeb5a9,39,48),(0x551095ee28be42b3714f5,41,49),(0x13259b9a10fd751ee621,42,43),(0x3fd6053a234ed390abd1c,42,55),(0x69d47b1d4e36af9fd6f,43,43),(0x3ff9308c4e33122e2bd6a,43,45),(0x162b8c17e0724fb4b5905,43,48),(0x5dc530914b8491825b81,43,50),(0x15dee8fcc40a2a1267086,43,55),(0xef8a1ef711208e0b0aadb,45,49),(0x3fc24748f4b664a61f31df,51,54),(0x2b140a145204ae0dae28aa,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1922 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1922

namespace W113Vega13.C04.N1923
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1923
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1923.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x6a152e9af58c94379dc,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013702]⟩,⟨2,0x43c83586d174686826,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201370134013306]⟩,⟨2,0x10cd2aa2b5c8f06f66c,0x1100100111200,[.raw 2 0x17df57f 10 0x1370201360134013306]⟩,⟨2,0x577702f54897cd9014e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13702012c02]⟩,⟨2,0x19ec99fb66533a8820,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1370134013306012c02]⟩,⟨2,0x16afd6897862612c848,0x1101001010021,[.raw 2 0x177ddfd 15 0x12f021935012b012632243222190b]⟩,⟨2,0x3ffa82be7616410c36a,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012f02]⟩,⟨2,0x143d68d0f9db901ab30,0x11011200011,[.raw 2 0x3d75ff5 14 0x1340133012c022402230a013702]⟩,⟨2,0x195d02c84ec90b4d70a,0x10110101120,[.raw 2 0x3dd775f 15 0x1935012b012632243222190b012f02]⟩,⟨2,0x467851ab61ba795eb78,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x48e35450f38bfaf949c,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013202]⟩,⟨2,0xe01ee6c0870033a84c,0x12110101100,[.raw 2 0x3dd775f 10 0x1340133013206012f02]⟩,⟨2,0x58d5d7fc04f93c3928a,0x110012000111,[.raw 2 0x35f7fd5 6 0x13602013402]⟩,⟨2,0x3b02effe6abf8c5a194,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1923.length) := [(0x12f989841fcb58b2f7d4,10,15),(0x1603012de0f12f01de36,10,48),(0xbf6f73722c551cd2b06,10,49),(0x684a32aef14c61c613b6,12,49),(0x3be791c5b608674128,13,44),(0x35522fe793a03702f08,13,50),(0x9265a3adb67b1fdbbb0,13,51),(0x5b284e21a62a54c0252,14,51),(0x1d976dbbcd8a7495144,15,15),(0xe33c719e229ffc0d540,15,35),(0x1ab99eba4c58e71cb164,15,36),(0x51cfb580f4930b8a698,15,50),(0x5c3399fd6a0a1d1d16,15,53),(0x7980a4401c5c7ed3d26,15,54),(0xc6bc0da367df5ad97a8,16,34),(0x492a0c01f71cfb0c93c,16,45),(0x14ff4a3b273304165d0,18,25),(0x4589efc356a5c8e498,18,43),(0x405628c1befa2244118,18,52),(0xfd77a47a59c1fdce934,22,34),(0x78c6e81896610da428c,22,36),(0x3ec82eddd9270eb59560,23,34),(0x52154272f7fa3750ed8,23,35),(0x6944baf651de834a930,23,36),(0xb8490437c3bbc064b68,23,53),(0x1020494c7daa8af92734,24,35),(0x525b22a94021d5568f0,24,36),(0xe8cb5869ce8e65b8c34,24,51),(0x169ebee694f9467f47c8,25,51),(0x322e8ed2dd582ad687c,25,53),(0xcc816be9d9555d8ba8,26,35),(0x170b41466ea4b8b82660,26,36),(0xa199274f35e29a59128,26,53),(0x1e603f51759101fb0574,28,36),(0x3f82557adfe4204ace2,28,49),(0x7f56ce40ea8fd550214,28,53),(0x6819d17876a806efc40,29,44),(0x99e021f3bbfd2ce0b94,29,48),(0xd7f6a8ccb5eaa575230,30,36),(0x150c89d6db3b75e5901c,30,53),(0x3523797cbca1b8ee9fc,31,35),(0x13cba1d8165036183c60,31,36),(0x1d32fb96f67ec12e2b56,31,51),(0x1bc82f12ecfbee37dc8,32,35),(0x1e296a03c948473a4cd4,32,36),(0xbfe88e92939cb10b50,32,43),(0x259426b0eb3b4eda588,32,44),(0x8009729f29a36859486,32,48),(0x12df067cc8277b2bb62,32,53),(0x27afc42fcfa9185864,32,54),(0x111d2406c271ea9759e,34,39),(0x314c38f589ec0b30780,34,43),(0x2e8621610e4b79439540,34,45),(0x191c7119a09200c0d76,35,38),(0x5cf78e9159187fdf394,35,48),(0x419da44013ac4252dbb6,35,55),(0xf9abff5ebd8c6a2e0a0,36,45),(0x3a1a8e2aa35acb952dc,37,48),(0x3e39524102b29c9469,38,44),(0x14fd6aea0c8b9b5d984,38,53),(0x1c30fb2f0411c8da87,39,43),(0x19ddf9cf8b4efc8a12d,39,48),(0x6067db87957a757930,39,51),(0x5b08f8a4e003de8919,41,53),(0x144540e656294b4dd2,42,43),(0x165fbfc46dca4c2ab4c,42,52),(0xdc4ea83d34939e91b0,43,50),(0x1a6d47647a22f0ef432f,44,48),(0x59b79ec90597ecc31637,44,51),(0x149d724c49c9939ab56b,46,49),(0x10d6cb36389faa0f0d7d,46,51),(0x14ec318861a3f88c752c,47,47),(0x559abba170bfb89e62a,47,49),(0x14e1ec16cb32c9df8d22,49,49),(0x1421e58449e209dd2131,49,55),(0xae1d466691cee6a2296,50,54),(0x11efb3a31b13150c17a5,52,52)]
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
theorem conclusion : AffineWireTree.Solves t1923 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1923

namespace W113Vega13.C04.N1924
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1924
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1924.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x584209fd5dcba4545a7a62a,0x1002100111100,[.raw 2 0x1fdf55f 28 0x293367d2e01962d0b2b06260a1d321c3c180a163c1104bf15012c02]⟩,⟨2,0xc5bbd188886c93b8c8ef2a,0x112011000011,[.raw 2 0x35f5ff5 28 0x12c020293367d2e01962d0b2b06260a1d321c3c180a163c1104bf15]⟩,⟨2,0x256647ed5907df0a4db1e6,0x1000100111120,[.raw 2 0x1fdf55f 29 0x1913614342331372d082b46241e210e202c192c10160f01ff17012c02]⟩,⟨2,0x335c55e7786706ac11b98,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012f02]⟩,⟨2,0x7c645d6ac476a0a0044906,0x110110201100,[.raw 2 0x35d7f5f 14 0x1320201340133012f022402230a]⟩,⟨2,0x1ac59797a8561ace6e1dc58,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,0x2eb20ecb576206af5343bac,0x1101001010021,[.raw 2 0x177ddfd 36 0x12f0201963601fa357d3301e1320b2b012903c2246422462046191e142810140f03c21b]⟩,⟨2,0x1a48d216bfab0de7bc747b2,0x1012010000111,[.raw 2 0x1df7fd5 15 0x12e0219361930192c012b0126190b]⟩,⟨2,0x1b8999e79934aa3b2c793a,0x10110101120,[.raw 2 0x3dd775f 36 0x1963601fa357d3301e1320b2b012903c2246422462046191e142810140f03c21b012f02]⟩,⟨2,0x280474855dfd0050980518a,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013202]⟩,⟨2,0x18dc6c570fac26831f787d4,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x1ce3c4cfa1fcfc861b2c8e,0x12110101100,[.raw 2 0x3dd775f 10 0x1340133013206012f02]⟩,⟨2,0x7ffeec8fa178e9d6ed65d6,0x102101111000,[.raw 2 0x37dd57f 15 0x19361930192c012b0126190b012e02]⟩,⟨2,0x50e58e6c2a6457c800a62e,0x12011000111,[.raw 2 0x3df5fd5 10 0x1330206040136020b04]⟩,⟨2,0x179faccf8a13b06ae625620,0x110211000111,[.raw 2 0x35f5fd5 35 0x196337d32019630062b012a06d2243c20461f781b3c190a0f6e0e3c0d05ee1b013602]⟩,⟨2,0x1650132b482ed1f2bae6f42,0x112011000111,[.raw 2 0x35f5fd5 23 0x19331930322c012b01260a200a1b0a1a140e6413013602]⟩,⟨2,0x596567f334d8a6009a6eba,0x1011010200110,[.raw 2 0x1d77fd7 19 0x1936192e192c012b012632243223190f013002]⟩,⟨2,0x10f417060dce9a6a6d6fbd8,0x110211000110,[.raw 2 0x35f5fd7 17 0x192c012b01263224190901360130012e06]⟩,⟨2,0xd6fcfc308518b90f9ad14,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x1340133012f022402230a013202]⟩,⟨2,0x12c5a8ceae3e8c30ff47682,0x1100100110120,[.raw 2 0x17df5df 15 0x192f012b012632243222190b013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1924.length) := [(0xa16f778b232b99b1d70656,12,43),(0x2565e16582a8ac7355737b8,13,13),(0xb18766ed266ea1d798a8,13,14),(0xdb1305cf6ef3dce83db30dc,13,35),(0x33b1e7bbd1e648b81c06aa0,13,47),(0x3f197069e8e1e7a21b9dc4,14,43),(0x15d7dbb57111f2fa0581da0,15,15),(0x186b5ab868e55be54eed4e4,15,22),(0x39ea766dceabe35cf06d70,15,31),(0x11c1955b6d0821d48e7140,15,43),(0x9229b3166938a54666f3ec,15,45),(0x14f78cf482c91ec93761514,16,31),(0x198f4b605d35710d6a50be,16,43),(0xa9b31a5ec8801a376b10208,16,45),(0x22f36ec8293aeb00b6cb73e,16,53),(0x4b241d1565b877d50ba27e,17,43),(0x76e4d8ab140072a6c989f7c,17,54),(0x24d53d925701ecec525b54,18,43),(0x927f8c766f9c53801594782,18,49),(0x635a55984e8345e6e61a762,21,51),(0x59ca82a88131de9c1a7a688,22,46),(0x3a434fb7f5ce62cba0ecfa,22,49),(0x2c85869c817a084f70d5d0c,22,53),(0x12933d80b38cc01b03bbeaa4,23,54),(0x13fda9bd631898f340100c,24,43),(0x12f84ea9493fb311ac827a6,24,54),(0x243e934917fdcfbfcb4414,25,42),(0x2fca5b2d73474f58c1d43e,25,51),(0x176a17a0de8c995ef863bb0,25,53),(0x5772fe6061e628a76992194,26,35),(0xefd562769f943d118f8d300,26,36),(0x39bd99a1e016ecb4acf7716,26,45),(0x3c529be41bed42809e20c0,26,53),(0x2e41c86b5f223905272a3e8,27,35),(0xf7eddb3bafba16809010fd4,27,36),(0x126f8c79670c25181ccb5fd0,28,36),(0x116e38f5b960f9ddb9de25c,29,47),(0xb0214f573e6dda378ac61b8,30,36),(0x2900700acd36e04772afa4,31,31),(0x33a583d93ae76f64ec95330,31,35),(0x259d2c20f06c6c62cd1038,31,43),(0x3a17cbd0f4e3db85b6a29c0,31,50),(0x1203fa4ba6cab2230c449e,31,53),(0x152dd4f7620d38ded91f7c,32,38),(0x3a916b1a9c60555bb43d78,32,39),(0xa06304ecd5fc3d24f62d0,32,42),(0xadef3ee6c50b6f3935da4aa,32,48),(0xe9fb7f0910e4129f9038e,33,48),(0x11b1e8a80cd9fb765436a,35,38),(0x1df97599ec8119f2dd914a0,35,39),(0x79337fe2d8fdb6ce14c89e,35,41),(0x8c12316934e9895c405e7e,35,42),(0x29c3c1b3ed906d37a037142,36,38),(0xbc1e320cbf72e525b4716a,36,41),(0x892533d7a8f189b7cd7414,36,42),(0x263ad9bb734fccd61013652,36,43),(0xd3d8b839cd96348ec99b02,38,54),(0x124da98f0797381b89f2fc,39,43),(0x25c4a06bb3d26da6390900,39,48),(0x8b16d026f0cee328d6e45d,39,51),(0xd3353af5d21e6adadb7ad,39,53),(0x9de69cc598df3f1b75cab0,41,44),(0xe4a15f4421d0a61d5e0067,41,48),(0x26cab6b943b17ab7be8baf,41,51),(0x7ecdfee3e8d9a20cec8272,42,51),(0x4578e8f34f4dae6261e57,42,53),(0xb5aa96403809f56c7db0ba,42,54),(0x388583461c1f4bebd43ff6,43,45),(0xc9214dcf171f1264429aa,43,50),(0x17e1fb4fe0212e9cf8040f1,43,54),(0xb6657d64974d838c8ecb59e,45,45)]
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
theorem conclusion : AffineWireTree.Solves t1924 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1924

namespace W113Vega13.C04.N1926
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1926
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1926.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,20399,0x2011011000011,[.raw 2 0x3d75ff5 10 0x1360201350132013106]⟩,⟨2,0x21ea2,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201350132013106]⟩,⟨2,0x26fc9,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1350132013106012c02]⟩,⟨2,21081,0x1002100111100,[.raw 2 0x1fdf55f 14 0x13501340133013201310a012c02]⟩,⟨2,0x20f75,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,8213,0x1100100111200,[.raw 2 0x17df57f 12 0x13501320131060133020604]⟩,⟨2,33250,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012f02]⟩,⟨2,0x3e022,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013202]⟩,⟨2,0x23627,0x110210000111,[.raw 2 0x35f7fd5 10 0x1330224020b06013402]⟩,⟨2,1544,0x1011010200110,[.raw 2 0x1d77fd7 13 0x1936012b012632221909013002]⟩,⟨2,82959,0x1001201111000,[.raw 2 0x1f7d57f 10 0x1340201330224020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1926.length) := [(8692,0,0),(16028,0,1),(16805,0,2),(16136,0,3),(17102,0,4),(16720,0,5),(16806,0,6),(16305,0,7),(16181,0,8),(16035,0,9),(17403,0,10),(17432,0,11),(17549,0,12),(0x2a9c17,0,49),(8359,1,1),(18622,1,2),(15927,1,3),(16953,1,4),(15787,1,5),(17674,1,6),(15948,1,7),(15876,1,8),(15518,1,9),(17735,1,10),(16388,1,11),(16742,1,12),(8356,2,2),(17240,2,3),(15718,2,4),(17188,2,5),(14789,2,6),(17330,2,7),(16979,2,8),(17387,2,9),(15128,2,10),(17267,2,11),(17216,2,12),(7346,3,3),(16952,3,4),(16796,3,5),(17568,3,6),(15872,3,7),(16362,3,8),(17078,3,9),(16789,3,10),(16404,3,11),(17112,3,12),(0x137c56,3,35),(0x2be8bf,3,36),(32569,3,43),(0xcd764,3,44),(0x3594e,3,48),(7706,4,4),(17788,4,5),(16136,4,6),(16808,4,7),(17905,4,8),(18107,4,9),(15387,4,10),(17018,4,11),(16882,4,12),(7538,5,5),(17664,5,6),(16523,5,7),(16636,5,8),(15794,5,9),(18107,5,10),(16459,5,11),(16550,5,12),(7494,6,6),(18030,6,7),(17941,6,8),(18737,6,9),(14627,6,10),(16803,6,11),(16607,6,12),(7987,7,7),(16581,7,8),(16527,7,9),(17322,7,10),(16163,7,11),(16396,7,12),(38013,7,49),(0x4f4c98,7,51),(7834,8,8),(15901,8,9),(17974,8,10),(16077,8,11),(16071,8,12),(7653,9,9),(18800,9,10),(15609,9,11),(15413,9,12),(7117,10,10),(17583,10,11),(17596,10,12),(8692,11,11),(17351,11,12),(0x18636c,11,36),(8495,12,12),(0x1d4058,12,49),(0x6036e,13,48),(0x53fcb,13,50),(0x4eb55,13,54),(0xe0c8a,14,34),(14726,14,43),(64096,15,36),(0x22050,15,48),(55428,18,24),(63517,18,34),(31048,18,43),(0x2996e,18,44),(0x544df,23,34),(64933,24,28),(19100,24,51),(0x2cb2f,24,54),(51588,25,50),(92571,25,51),(0x68853,25,54),(3334,28,43),(2007,28,48),(6850,29,43),(0x21d8a,29,44),(0x989df,29,48),(0x1f128,29,50),(25933,29,51),(0x7b893,29,54),(0x74a32,31,44),(7258,32,43),(89097,32,44),(0x47f8e,33,36),(0x21c13a,34,35),(0xdccd6,34,45),(0x5b019,34,48),(0x394eb2,34,49),(0x328d28,34,51),(0x3ec63f,34,53),(0x15c83b,34,54),(0x4346f,35,35),(0x707c1f,35,36),(0x7c54c7,35,50),(6001,35,52),(0x6652c4,36,36),(0xc0ffa7,36,50),(0x50a0ed,36,51),(0x1a6f29,36,53),(515,39,43),(2533,43,43),(8539,43,46),(24427,43,49),(8333,43,51),(12932,43,54),(0x23d486,44,51),(18493,44,53),(0x838a2,45,49),(0x50979,46,49),(79766,48,48),(0x57797,48,52),(0xb92fa,48,54),(0x1d7be3,49,50),(0x146afe,49,53),(0x3b9f18,49,54),(0x2bd631,50,51),(43599,51,51),(0x21a150,51,54),(0x1ba1c0,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(345,![18,3,-14,16,40,-16,-31,24,-25,-25,16,21,18]),(316,![14,20,-26,16,-21,3,-40,17,32,32,-39,15,14]),(627,![35,8,4,1,10,-8,-36,0,-19,-29,9,40,39]),(319,![0,19,-19,-8,-15,40,-24,8,-4,25,-32,6,5]),(2052,![8,13,-6,40,-7,7,-4,10,2,-12,5,-1,-19])]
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
theorem conclusion : AffineWireTree.Solves t1926 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1926

namespace W113Vega13.C04.N1928
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1928.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1d39a,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201370136013406]⟩,⟨2,7131,0x1211011000011,[.raw 2 0x1d75ff5 13 0x1370131012c01250209013602]⟩,⟨2,0x384fe,0x100100111200,[.raw 2 0x37df57f 8 0x13602012e020604]⟩,⟨2,0x49c91,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13702012802]⟩,⟨2,0x40925,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013202]⟩,⟨2,75799,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13402013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1928.length) := [(12525,0,0),(25878,0,1),(26431,0,2),(26169,0,3),(25968,0,4),(27350,0,5),(26642,0,6),(25712,0,7),(26642,0,8),(26586,0,9),(25679,0,10),(26218,0,11),(26540,0,12),(12418,1,1),(25351,1,2),(26655,1,3),(27437,1,4),(27164,1,5),(26538,1,6),(25543,1,7),(26447,1,8),(26416,1,9),(25567,1,10),(26114,1,11),(26411,1,12),(12797,2,2),(26370,2,3),(27291,2,4),(26548,2,5),(26273,2,6),(25774,2,7),(26198,2,8),(26204,2,9),(25796,2,10),(26049,2,11),(26191,2,12),(13130,3,3),(25596,3,4),(25789,3,5),(26133,3,6),(26611,3,7),(26142,3,8),(26176,3,9),(26614,3,10),(26337,3,11),(26164,3,12),(0x403d57,3,35),(0xde71d,3,50),(12434,4,4),(25833,4,5),(26088,4,6),(26498,4,7),(26154,4,8),(26138,4,9),(26513,4,10),(26270,4,11),(26148,4,12),(12441,5,5),(25662,5,6),(26761,5,7),(25713,5,8),(25750,5,9),(26787,5,10),(26146,5,11),(25786,5,12),(12991,6,6),(26440,6,7),(25997,6,8),(26007,6,9),(26445,6,10),(26204,6,11),(26038,6,12),(10714,6,39),(13029,7,7),(26432,7,8),(26404,7,9),(25989,7,10),(26246,7,11),(26411,7,12),(0x2a434f,7,51),(0x69274,7,52),(13006,8,8),(26052,8,9),(26420,8,10),(26193,8,11),(26050,8,12),(13016,9,9),(26434,9,10),(26221,9,11),(26092,9,12),(12972,10,10),(26231,10,11),(26385,10,12),(0x2673e,10,24),(0x171faa,10,35),(59082,10,43),(0x253745,10,48),(0x113f6e,10,50),(0x1ad02d,10,54),(13111,11,11),(26180,11,12),(13058,12,12),(40775,12,43),(0x1bd38a,12,55),(0x1e34c,13,18),(0x19e85,13,28),(0x40ed9,13,51),(0x616bf,13,52),(0x2f598,16,48),(0x20347,16,49),(0x440ed,16,51),(21439,18,43),(0x75102,18,49),(0x2a344,20,51),(0x69dcc,23,34),(0x8d889,23,36),(2708,23,39),(68447,24,28),(0x4d592,24,49),(0xecfc0,25,36),(5773,25,39),(0x4e7b2,25,51),(57693,25,52),(0xb16c8,28,36),(0x91348,28,44),(22255,29,31),(53354,29,32),(0x3b5b2,29,48),(51442,29,50),(15602,32,43),(21664,32,44),(1711,32,49),(0x5e36f,32,50),(0x13dc18,34,35),(0xa5ceb,34,36),(0x16e47f,34,45),(0xfd333,34,49),(0xac579,34,52),(0x374512,35,36),(0x18205e,35,44),(0xeffc9,35,50),(0x354b1e,35,51),(0x101ce8,35,52),(0x7bb11,36,37),(99062,36,39),(0x99480,36,44),(0xf6456,36,47),(48412,36,49),(0x86fefb,36,50),(0x9debd,36,51),(0xa5fc0d,36,52),(0x97060,37,49),(0x2006a4,37,51),(608,39,42),(2985,39,43),(57796,39,44),(71649,39,49),(67185,39,51),(0x80e16,40,44),(0xe05ed,40,49),(20410,42,49),(24300,43,50),(68889,43,55),(0x48ba4,44,45),(0x626b4,44,50),(0x70350,44,51),(0xd3a2f,44,52),(75438,45,49),(0x23c8b2,49,52),(0x33ebc6,51,52),(330,52,54),(0x1b6eb6,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x195db,![0,2,1,-4,-2,0,0,-3,1,1,-2,1,3]),(62872,![1,0,-1,-1,-2,2,0,4,-1,-1,0,-3,4]),(22414,![0,1,-3,-1,-3,-1,4,2,3,3,2,-1,-2]),(13743,![35,34,17,-17,-14,-40,-17,15,-15,-15,17,-2,-13])]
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
theorem conclusion : AffineWireTree.Solves t1928 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1928

namespace W113Vega13.C04.N1929
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1929
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1929.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1f9af,0x211011000011,[.raw 2 0x3d75ff5 10 0x12c0201350132013106]⟩,⟨2,18645,0x200100111100,[.raw 2 0x3fdf55f 8 0x13602012c020c04]⟩,⟨2,0x28ecc,0x100100111200,[.raw 2 0x37df57f 8 0x13602012e020604]⟩,⟨2,60829,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012f02]⟩,⟨2,66866,0x1110210000111,[.raw 2 0x15f7fd5 12 0x132012f012e022408013702]⟩,⟨2,0x29280,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013202]⟩,⟨2,96371,0x1112010000111,[.raw 2 0x15f7fd5 10 0x132012f012e06013702]⟩,⟨2,0x2090e,0x2101111000,[.raw 2 0x3fdd57f 10 0x137020132012f012e06]⟩,⟨2,23890,0x1201111000,[.raw 2 0x3f7d57f 12 0x137020132012f012e022408]⟩,⟨2,19548,0x1012010000111,[.raw 2 0x1df7fd5 10 0x12e0201360134012c06]⟩,⟨2,61409,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,53394,0x12110101100,[.raw 2 0x3dd775f 10 0x1340133013206012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1929.length) := [(7663,0,0),(16100,0,1),(16660,0,2),(16575,0,3),(15811,0,4),(15463,0,5),(16703,0,6),(15981,0,7),(15916,0,8),(15906,0,9),(16506,0,10),(15743,0,11),(15662,0,12),(7964,1,1),(15848,1,2),(15935,1,3),(15996,1,4),(16021,1,5),(16129,1,6),(16186,1,7),(16108,1,8),(16075,1,9),(15994,1,10),(15653,1,11),(16027,1,12),(7290,2,2),(14992,2,3),(15377,2,4),(17301,2,5),(15602,2,6),(17016,2,7),(16724,2,8),(16746,2,9),(15068,2,10),(14903,2,11),(16924,2,12),(7624,3,3),(15667,3,4),(17061,3,5),(15367,3,6),(16521,3,7),(16472,3,8),(16463,3,9),(15223,3,10),(15710,3,11),(16739,3,12),(0x6f39c,3,15),(0x1a1638,3,35),(0x1e60d6,3,36),(0xd7527,3,44),(0x2004be,3,49),(0x1a8979,3,50),(0x2f3a9,3,51),(0x69879,3,55),(7504,4,4),(16826,4,5),(16251,4,6),(16960,4,7),(16645,4,8),(16675,4,9),(15578,4,10),(14782,4,11),(16637,4,12),(7324,5,5),(16483,5,6),(14967,5,7),(15251,5,8),(15241,5,9),(17012,5,10),(17101,5,11),(15032,5,12),(7550,6,6),(15870,6,7),(16038,6,8),(16039,6,9),(15472,6,10),(16537,6,11),(16314,6,12),(7465,7,7),(15246,7,8),(15260,7,9),(0x152af4,7,10),(17338,7,11),(15223,7,12),(0x23207,7,34),(0x41ef4,7,50),(0x23ccc4,7,51),(7737,8,8),(15472,8,9),(16454,8,10),(16931,8,11),(15462,8,12),(7769,9,9),(16491,9,10),(16919,9,11),(15459,9,12),(7639,10,10),(15617,10,11),(16725,10,12),(0x6063f,10,24),(0x1186ee,10,36),(0x214ce5,10,44),(0x142c5c,10,54),(7235,11,11),(16855,11,12),(0x1729cf,12,12),(92381,12,43),(0x336358,12,46),(0x300cc,12,47),(0x3cdd9,12,49),(32157,13,18),(89044,13,45),(0x220e8,13,48),(0x204a5,13,50),(9456,13,51),(45993,14,29),(0x382ea,14,44),(0x7eba9,15,34),(0xb8bb6,15,36),(11725,15,48),(0x4fb5e,15,50),(73574,16,35),(0x455f0,16,48),(0x27a6f,16,49),(13596,18,43),(0x2b5b7,18,49),(0x51d2b,20,36),(0x23d0d,20,51),(0xd0d15,22,36),(0x67cad,22,51),(0x447a4,23,49),(0x35bfb,23,55),(1883,24,28),(0x7667e,24,35),(0x8dfe3,28,36),(85565,28,51),(1828,29,43),(0x43ded,29,48),(0xe6fc8,30,36),(0x6cf82,30,51),(0x2a5ff,32,36),(0x1eca42,34,35),(0x93a24,34,45),(0x70971,34,48),(0x3140fe,34,49),(0x22e6a,34,50),(0xf4b73,34,51),(0x14b0e0,35,46),(0x34c17d,35,50),(81222,35,54),(31703,36,38),(0x174140,36,45),(0x26c0bf,36,50),(0x7996d,37,49),(0x20663,37,51),(2036,39,43),(13866,39,51),(193,43,43),(0x1fc0d,44,44),(0x81854,44,46),(18916,44,51),(0x85acb,50,51),(0xf39c7,50,55),(0xf984f,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(47787,![1,-2,-2,1,3,-1,-1,4,-1,-1,1,0,-1]),(9255,![1,0,-4,-2,-3,4,-1,3,3,3,-2,-4,3]),(784,![9,-5,-39,-24,-28,40,-6,34,25,25,-25,-36,29]),(171,![30,9,-7,-24,18,11,-40,-15,-7,-7,-19,29,5])]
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
theorem conclusion : AffineWireTree.Solves t1929 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1929

namespace W113Vega13.C04.N1934
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1934
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1934.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x39e64,0x110010000112,[.raw 2 0x35f7fd7 13 0x137020131012d012801250209]⟩,⟨2,58636,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1370133012e06012802]⟩,⟨2,66281,0x210010000111,[.raw 2 0x3df7fd5 28 0x1370219354b331931192f0327022632220a1d0a1c1418141201af17]⟩,⟨2,0x19f22,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1360133012e022208012802]⟩,⟨2,0x4ce54,0x101001010021,[.raw 2 0x377ddfd 19 0x13502053605311e240a2302160614020f140f]⟩,⟨2,88126,0x1210110101100,[.raw 2 0x1dd775f 10 0x1330132012e06013502]⟩,⟨2,71670,0x1011010000112,[.raw 2 0x1d77fd7 6 0x12e02013002]⟩,⟨2,6459,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1350201330132012e06]⟩,⟨2,50434,0x100101111002,[.raw 2 0x37dd57f 6 0x13002012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1934.length) := [(11126,0,0),(23013,0,1),(22941,0,2),(22246,0,3),(22128,0,4),(22299,0,5),(22467,0,6),(22396,0,7),(22200,0,8),(22141,0,9),(22286,0,10),(22299,0,11),(22247,0,12),(11025,1,1),(22084,1,2),(22051,1,3),(23227,1,4),(22182,1,5),(22328,1,6),(22281,1,7),(22339,1,8),(22598,1,9),(22168,1,10),(22218,1,11),(22094,1,12),(11059,2,2),(22379,2,3),(23072,2,4),(22292,2,5),(22221,2,6),(22018,2,7),(22379,2,8),(22378,2,9),(22306,2,10),(22488,2,11),(22461,2,12),(11144,3,3),(22693,3,4),(22490,3,5),(22513,3,6),(22765,3,7),(22438,3,8),(22399,3,9),(22424,3,10),(22403,3,11),(22576,3,12),(10899,4,4),(22409,4,5),(22212,4,6),(22035,4,7),(22327,4,8),(22051,4,9),(22350,4,10),(22442,4,11),(22498,4,12),(0xdd891,4,54),(11284,5,5),(22569,5,6),(22751,5,7),(22441,5,8),(22338,5,9),(22555,5,10),(22431,5,11),(22610,5,12),(11274,6,6),(22712,6,7),(22449,6,8),(22403,6,9),(22578,6,10),(22381,6,11),(22507,6,12),(11486,7,7),(22466,7,8),(22391,7,9),(22670,7,10),(22276,7,11),(22509,7,12),(11321,8,8),(22768,8,9),(22424,8,10),(22436,8,11),(22136,8,12),(11616,9,9),(22351,9,10),(22350,9,11),(21647,9,12),(11325,10,10),(22597,10,11),(22853,10,12),(0x1cd781,10,18),(0xd8db7,10,31),(0x181342,10,40),(0x77a8c,10,44),(0x274b46,10,55),(11377,11,11),(22935,11,12),(11925,12,12),(0x84187,12,55),(0x18849,13,32),(0x3e89a,13,40),(2195,13,43),(0x74535,13,55),(0x6cbbd,14,34),(0xf81c2,14,36),(98541,14,49),(0x75210,17,54),(0x24f35,18,36),(1136,20,39),(0x25f19,20,54),(14523,21,54),(27923,22,39),(0x932f7,23,36),(0x20a06,23,49),(0x4a99b,24,32),(0xa01ed,24,35),(0x77bbb,24,36),(0x851b2,24,40),(7740,24,42),(0x13208d,24,46),(0x1898f,25,46),(47749,25,49),(0x2e1b3,26,49),(72899,26,54),(0x483ab,27,49),(0x224fc,28,49),(0x31af0,28,54),(29912,29,29),(0x2ba86,29,32),(0x34fb8,29,53),(0xdb93f,32,34),(0xb10f9,32,54),(0x9b757,32,55),(88520,33,54),(0xe64b2,34,40),(0x23b72c,34,45),(0x3085fa,34,46),(0xbbff9,35,36),(5729,35,38),(37044,35,39),(0x2da7f6,35,44),(0x9e91b,35,51),(0x37f06,36,39),(0x26e0cd,36,40),(3716,36,43),(0x1c7b1c,36,44),(0x12b984,36,46),(0x227181,36,55),(62327,38,49),(35886,38,54),(1966,39,43),(650,39,46),(35640,40,49),(73920,40,54),(17000,41,46),(25083,43,44),(0x1a442,43,51),(0x1d5d8,43,55),(0x7bb5b,44,46),(0xe3d0d,45,49),(0xabf89,45,51),(54064,45,54),(0xeb2cc,45,55),(0xb0234,46,46),(0x166c8e,46,49),(0x4417ad,46,54),(0x126fcd,49,53),(0x41888,49,55),(0x149723,51,51),(0xb6020,51,55),(0xdf67d,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(964,![1,20,-7,34,-40,13,-3,-12,8,0,11,5,5]),(1442,![15,-7,-22,9,-5,15,18,40,-6,-13,4,-24,-10]),(516,![2,-9,1,4,7,5,2,1,-11,-28,10,12,40])]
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
theorem conclusion : AffineWireTree.Solves t1934 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1934

namespace W113Vega13.C04.N1936
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1936
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1936.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,61655,0x111012000011,[.raw 2 0x3577ff5 10 0x12c0201370136012d06]⟩,⟨2,0x31214,0x110012000111,[.raw 2 0x35f7fd5 6 0x13402013702]⟩,⟨2,61645,0x1000102111100,[.raw 2 0x1fdf55f 10 0x1370136012d06012c02]⟩,⟨2,68636,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1360133012e022208012802]⟩,⟨2,27240,0x1000100111120,[.raw 2 0x1fdf55f 28 0x19384b373231192d062b0129642464220a180a10140f019617012c02]⟩,⟨2,36678,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,78901,0x100101211001,[.raw 2 0x37ddd7d 12 0x1300201370136012e022208]⟩,⟨2,43655,0x1210110101100,[.raw 2 0x1dd775f 10 0x1330132012e06013502]⟩,⟨2,0x32552,0x101001010021,[.raw 2 0x377ddfd 19 0x13502053605311e240a2302160614020f140f]⟩,⟨2,35200,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1350201330132012e06]⟩,⟨2,16080,0x102001010011,[.raw 2 0x37fddf5 10 0x1350201370132012e06]⟩,⟨2,25766,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013202]⟩,⟨2,0x217bc,0x1012010000111,[.raw 2 0x1df7fd5 10 0x12e0201370135013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1936.length) := [(7698,0,0),(15623,0,1),(15348,0,2),(14998,0,3),(15301,0,4),(15119,0,5),(15308,0,6),(15088,0,7),(15456,0,8),(15459,0,9),(15025,0,10),(15155,0,11),(15069,0,12),(7202,1,1),(14683,1,2),(15125,1,3),(16144,1,4),(15259,1,5),(15473,1,6),(15287,1,7),(15713,1,8),(15729,1,9),(15180,1,10),(15158,1,11),(15078,1,12),(7903,2,2),(15480,2,3),(16043,2,4),(15046,2,5),(15144,2,6),(14892,2,7),(14999,2,8),(14987,2,9),(15175,2,10),(15725,2,11),(16031,2,12),(8432,3,3),(14975,3,4),(15804,3,5),(14918,3,6),(15934,3,7),(15011,3,8),(14987,3,9),(15951,3,10),(15003,3,11),(15587,3,12),(0xe6472,3,35),(7714,4,4),(14837,4,5),(15138,4,6),(14609,4,7),(15251,4,8),(15236,4,9),(14652,4,10),(15106,4,11),(15202,4,12),(7889,5,5),(15280,5,6),(15918,5,7),(15277,5,8),(15227,5,9),(15837,5,10),(15185,5,11),(15248,5,12),(7743,6,6),(15296,6,7),(15400,6,8),(15348,6,9),(15241,6,10),(15467,6,11),(15196,6,12),(8135,7,7),(15317,7,8),(15293,7,9),(16093,7,10),(14979,7,11),(14901,7,12),(7871,8,8),(15703,8,9),(15090,8,10),(14755,8,11),(14565,8,12),(7847,9,9),(15100,9,10),(14747,9,11),(14541,9,12),(8032,10,10),(15358,10,11),(15404,10,12),(0x1a7a6,10,44),(8317,11,11),(16558,11,12),(8435,12,12),(0x22dd3,12,43),(72513,13,45),(0x276e3,13,48),(0x986b9,14,36),(0x4981e,14,56),(0x46377,15,36),(18123,15,56),(97741,16,35),(0x3f89a,16,45),(0xab3c3,18,36),(0x8ebc2,22,36),(0x5a04f,22,46),(11560,24,31),(0x1ebec,24,40),(476,24,43),(0x217a5,24,45),(0x7bda0,24,46),(0x31ae1,24,52),(0x1ca01,24,54),(0x1d71d,24,56),(0x2bda6,25,44),(0x31e91,25,46),(0x54910,28,36),(0x23ebc,29,54),(0x44dbf,31,34),(0x54a1c,31,36),(0x47773,34,40),(21782,34,43),(0x17ab8f,34,45),(0x159367,34,46),(0xf1a84,34,50),(0x46b96,35,50),(0x103f97,35,51),(0x406ea,36,37),(2715,36,38),(48599,36,39),(0x5e8c4,36,44),(0x1923de,36,50),(0x1f31d3,36,52),(0xeb4b4,36,56),(29951,37,43),(0x32c7d,37,49),(311,38,43),(14657,38,56),(512,39,43),(0x73429,40,46),(0x2eb9f,40,54),(17132,42,49),(738,43,43),(37693,43,50),(8458,43,51),(34023,43,54),(4284,43,55),(0x6a215,44,46),(0x847fd,45,49),(0x362b4,45,51),(0x39a9e,45,53),(0xc896a,45,54),(0x7fdde,45,56),(0x11aa84,46,46),(0x11a7b0,46,50),(0x2ee02d,46,54),(0xfacc3,46,56),(0x3da74,49,53),(0x1bfe1e,50,54),(0x131dc0,50,56),(5108,52,56),(0xc9860,53,54),(0x1fe150,53,56),(0xb2dd7,54,54),(0x892a4,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1613,![7,9,-5,-40,6,-12,10,-17,9,9,-18,7,-7]),(51824,![4,2,-4,2,2,-4,3,-1,-1,-1,3,1,0]),(0x1d694,![3,-3,0,-4,3,-1,1,2,-1,-1,1,1,-2]),(1423,![4,8,-19,1,-3,6,1,15,18,18,2,-34,-40]),(889,![14,15,22,-2,31,-29,-11,-40,8,8,-36,-20,-6])]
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
theorem conclusion : AffineWireTree.Solves t1936 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1936

namespace W113Vega13.C04.N1937
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1937
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1937.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,41117,0x111012000011,[.raw 2 0x3577ff5 10 0x12c0201370136012d06]⟩,⟨2,0x2b7b1,0x110012000111,[.raw 2 0x35f7fd5 6 0x13402013702]⟩,⟨2,23944,0x1210110101100,[.raw 2 0x1dd775f 10 0x1330132012e06013502]⟩,⟨2,16432,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1360133012e022208012802]⟩,⟨2,0x1a7a8,0x101001010021,[.raw 2 0x377ddfd 19 0x13502053605311e240a2302160614020f140f]⟩,⟨2,0x1fe00,0x1001010200110,[.raw 2 0x1f77fd7 14 0x138013601310222080130020a04]⟩,⟨2,29497,0x1011010200110,[.raw 2 0x1d77fd7 12 0x1370136012e022208013002]⟩,⟨2,96777,0x1000100111120,[.raw 2 0x1fdf55f 31 0x3db37048d316430322d2c2b042906d22406d222281401e60f089a15012c02]⟩,⟨2,28081,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,34580,0x100101111002,[.raw 2 0x37dd57f 6 0x13002012e02]⟩,⟨2,0x2a04e,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1350201330132012e06]⟩,⟨2,23875,0x102101111000,[.raw 2 0x37dd57f 10 0x1370135013206012e02]⟩,⟨2,13128,0x110101211001,[.raw 2 0x35ddd7d 14 0x130020a04013801360131022208]⟩,⟨2,13149,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013202]⟩,⟨2,2702,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13702013402]⟩,⟨2,87496,0x1012010000111,[.raw 2 0x1df7fd5 10 0x12e0201370135013206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1937.length) := [(4029,0,0),(6245,0,1),(6147,0,2),(6756,0,3),(7227,0,4),(7451,0,5),(7871,0,6),(8218,0,7),(7601,0,8),(7621,0,9),(7405,0,10),(6044,0,11),(6343,0,12),(4446,1,1),(8452,1,2),(7725,1,3),(6712,1,4),(6492,1,5),(5676,1,6),(6125,1,7),(6818,1,8),(6744,1,9),(6786,1,10),(8033,1,11),(7380,1,12),(4243,2,2),(6763,2,3),(6726,2,4),(6794,2,5),(6852,2,6),(6559,2,7),(6765,2,8),(6649,2,9),(6576,2,10),(6807,2,11),(7044,2,12),(3892,3,3),(6327,3,4),(7234,3,5),(6451,3,6),(6540,3,7),(7495,3,8),(7522,3,9),(7035,3,10),(7752,3,11),(7423,3,12),(0xcda58,3,34),(58447,3,35),(0x1159a3,3,45),(0x1976fb,3,50),(3222,4,4),(7737,4,5),(8179,4,6),(7169,4,7),(7367,4,8),(7447,4,9),(7024,4,10),(6175,4,11),(6894,4,12),(3467,5,5),(7177,5,6),(7717,5,7),(7032,5,8),(7085,5,9),(7310,5,10),(7205,5,11),(7111,5,12),(4083,6,6),(8061,6,7),(6794,6,8),(6849,6,9),(7452,6,10),(6549,6,11),(6919,6,12),(3604,7,7),(7101,7,8),(7093,7,9),(7567,7,10),(6774,7,11),(6981,7,12),(0x18f8fb,7,46),(3528,8,8),(7098,8,9),(7422,8,10),(7763,8,11),(7286,8,12),(3590,9,9),(7422,9,10),(7743,9,11),(7326,9,12),(3616,10,10),(6637,10,11),(6792,10,12),(0x47332,10,45),(0x3a0b7,10,50),(0x7da7c,10,56),(3555,11,11),(7191,11,12),(0x18ee98,11,49),(0x2f4c2c,11,54),(3724,12,12),(4861,12,43),(0xea18b,12,54),(0x23cca,13,45),(0x24e3a,13,48),(0xe67f8,14,36),(0x24cda,15,36),(0x74860,15,45),(0x319cc,16,35),(1560,16,43),(0x32982,16,49),(50136,16,56),(0x83473,17,36),(0x1f061,17,49),(64446,18,36),(84774,18,49),(0x34ce0,22,34),(0x32913,22,36),(0x89fdb,22,46),(0x237ba,22,49),(33026,23,36),(73038,23,44),(0x2920b,24,44),(0x2589e,24,50),(13209,25,44),(0x24743,25,46),(0x32828,26,36),(0x2db43,26,49),(0x7b50b,31,34),(0x9d4d3,31,36),(9210,32,54),(3766,34,43),(0x1240e1,34,45),(0x6f56f,34,46),(0x173718,34,50),(0x2c7df5,34,56),(18867,35,39),(13055,35,43),(0x5556c,35,46),(0x1615c4,35,50),(0x1974a9,35,51),(93713,36,39),(0x15ba31,36,45),(0x2fbd31,36,50),(0x65956,36,56),(11011,38,54),(31008,39,49),(6888,42,49),(174,43,43),(29556,43,49),(6222,43,51),(35095,43,54),(45757,43,56),(0x75e6b,44,46),(0x8a2c0,45,54),(0x2cd53f,46,54),(0x44eae,49,50),(0x821c1,49,56),(0x20f489,50,54),(0x5be1e,51,56),(0xb02b4,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(200,![10,-23,-1,1,40,-17,1,38,-7,-7,6,-7,-10]),(51,![40,7,-31,23,-16,3,-24,12,21,21,17,7,-21]),(40557,![3,-4,-1,-2,3,0,3,4,-1,-1,1,-3,-2]),(119,![32,-40,-8,-25,32,0,33,40,-7,-7,11,-31,-20]),(932,![25,-17,8,5,23,-5,-9,-16,-20,-20,17,40,17])]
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
theorem conclusion : AffineWireTree.Solves t1937 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1937

namespace W113Vega13.C04.N1939
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1939
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1939.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xe63865,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021936012b01261907]⟩,⟨2,0x4cc646c,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1936012b01261907012c02]⟩,⟨2,0x302f718,0x100102111100,[.raw 2 0x37df55f 11 0x1930012b01261907013702]⟩,⟨2,0x2332937,0x102100111100,[.raw 2 0x37df55f 15 0x193619351932012b0126190b013702]⟩,⟨2,0xc59e32,0x100100111120,[.raw 2 0x37df55f 33 0x553537336e3255312330072b322401aa220c1e181d18180210180f01af1b013702]⟩,⟨2,0x6d6736d,0x110011000211,[.raw 2 0x35f5ff5 11 0x134021936012b01261907]⟩,⟨2,0x6ea7f81,0x1011010200110,[.raw 2 0x1d77fd7 13 0x1937012b012632221909013002]⟩,⟨2,0x3658743,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x3dd8d1e,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1350201330132012e06]⟩,⟨2,0x179842e,0x102001010011,[.raw 2 0x37fddf5 15 0x13502193719361932012b0126190b]⟩,⟨2,0x9243d9d,0x101001010021,[.raw 2 0x377ddfd 25 0x13502193714321931012b6e243223021e021616140c0f5515]⟩,⟨2,0x6f3d6f9,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013202]⟩,⟨2,0x25fff7a,0x1001200111001,[.raw 2 0x1f7f57d 13 0x13602192c012b012632241909]⟩,⟨2,0x30ccc87,0x110211000110,[.raw 2 0x35f5fd7 13 0x192c012b012632241909013602]⟩,⟨2,0x21206cd,0x1001100111002,[.raw 2 0x1f5f57f 6 0x13602013402]⟩,⟨2,0x1d7fbcd,0x100101111002,[.raw 2 0x37dd57f 6 0x13002012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1939.length) := [(0x3d9e9,0,0),(0x7b53c,0,1),(0x7b403,0,2),(0x7b37d,0,3),(0x7b485,0,4),(0x7b17c,0,5),(0x7b2c6,0,6),(0x7b6da,0,7),(0x7b215,0,8),(0x7b44b,0,9),(0x7b765,0,10),(0x7b139,0,11),(0x7b15e,0,12),(0x3d8f2,1,1),(0x7b1ad,1,2),(0x7b355,1,3),(0x7b325,1,4),(0x7b4ba,1,5),(0x7b4de,1,6),(0x7b4c6,1,7),(0x7b4c3,1,8),(0x7b4a5,1,9),(0x7b453,1,10),(0x7b2c7,1,11),(0x7b2ea,1,12),(0x3d985,2,2),(0x7b41c,2,3),(0x7b6d8,2,4),(0x7b2e8,2,5),(0x7b304,2,6),(0x7b380,2,7),(0x7b336,2,8),(0x7b33e,2,9),(0x7b45f,2,10),(0x7b3fd,2,11),(0x7b3cc,2,12),(0x3dbbc,3,3),(0x7b874,3,4),(0x7aeed,3,5),(0x7b1c9,3,6),(0x7b696,3,7),(0x7b03e,3,8),(0x7b444,3,9),(0x7b631,3,10),(0x7b23b,3,11),(0x7b134,3,12),(0xa1516db,3,35),(0x15e832f,3,43),(0x31b199a7,3,50),(0x3dca4,4,4),(0x7adfd,4,5),(0x7af31,4,6),(0x7b376,4,7),(0x7aef0,4,8),(0x7b14c,4,9),(0x7b42b,4,10),(0x7b6dd,4,11),(0x7b576,4,12),(0x3dca9,5,5),(0x7b6d0,5,6),(0x7b04e,5,7),(0x7b7d8,5,8),(0x7b3c5,5,9),(0x7b00e,5,10),(0x7b488,5,11),(0x7b5a0,5,12),(0x3dad3,6,6),(0x7b265,6,7),(0x7b5f0,6,8),(0x7b455,6,9),(0x7b1d3,6,10),(0x7b3b5,6,11),(0x7b461,6,12),(0x3db3d,7,7),(0x7b131,7,8),(0x7b421,7,9),(0x7b716,7,10),(0x7b366,7,11),(0x7b2ca,7,12),(0x3db62,8,8),(0x7b3b2,8,9),(0x7b0d4,8,10),(0x7b486,8,11),(0x7b545,8,12),(0x3da3e,9,9),(0x7b390,9,10),(0x7b392,9,11),(0x7b3e7,9,12),(0x3db26,10,10),(0x7b35e,10,11),(0x7b30e,10,12),(0x3d87c,11,11),(0x7b124,11,12),(0x3d8d1,12,12),(0x245add8,12,43),(0x54a9cee8,12,49),(0x1694766,13,55),(0x11def54d,14,34),(0xaa00ee9,14,35),(0x488205dc,14,36),(0x7e2aefe,14,49),(0xd525c9a,15,50),(0x74e94,17,49),(0x23e0d360,18,34),(0xf7ea35c,18,35),(0x33297900,18,36),(0x20bbeed6,18,49),(0x894693,24,32),(0xf2a8e,24,43),(0x5c1626f,24,50),(0x28cef009,24,54),(0x7d0007,29,35),(0x5818cae,29,55),(0x180611c,32,35),(0x492840b,32,36),(0x13388bc5,32,48),(0x1dbfdca,32,49),(0xb8edb03,32,50),(0x4741e70,32,53),(0x2edfc256,34,40),(0x117a0a5,34,43),(0x2a6dea55,34,50),(0x2345777e,34,54),(0xb0da734c,34,55),(0x163767c,35,38),(0xe33013,35,39),(0x278a3,35,43),(0x43c9eced,35,46),(0x7a602e23,35,50),(0xad6c822,35,53),(0x38e15a98,36,40),(0x130f020e0,36,50),(0x153cd50f,36,55),(0x445c548,37,53),(0x1f631,38,43),(0x1524f36,38,53),(0xcad8e,39,43),(0x952451,39,49),(0xbfeca7,42,49),(0x523d5b,42,53),(0x45ef93,43,43),(0x93739cc,43,50),(0x4cd7e29,43,51),(0x473ad54,43,54),(0x5843c0a,43,55),(0x2fa13efe,45,53),(0x2125af17,46,53),(0x7faf3b4,48,51),(0x1910f5b7,49,50),(0x10770dbc,49,51),(0x318debbe,50,51),(0x204e7019,50,54),(0x272fc524,51,54),(0x466fbb7,51,55),(0x3b6d27aa,53,53),(0x9d45e4d,53,55),(0x21eb3ef2,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6cf21,![40,-1,12,8,-16,-6,-15,-10,-8,-18,-6,35,35]),(0x204f7,![5,-7,5,36,40,-40,-20,21,-30,0,18,-2,-9]),(0x1539123d,![1,1,-1,-1,0,-1,1,0,-1,1,0,-1,1]),(0x12bf52c,![4,-1,2,0,2,-2,-2,0,-2,-2,2,0,0]),(0x21ec0,![23,-6,1,-14,1,18,5,-4,18,5,7,-40,-40]),(0x2b26716,![1,-3,-4,0,2,1,4,0,0,-1,0,3,-1]),(98511,![40,-17,21,0,19,-16,-16,26,-16,-16,-7,5,5]),(0xab096,![40,-8,17,0,10,-14,-21,5,-14,-21,5,21,21]),(0xd3785,![37,20,-10,1,-33,-12,7,40,-7,16,36,-24,-25])]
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
theorem conclusion : AffineWireTree.Solves t1939 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1939

namespace W113Vega13.C04.N1941
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1941
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1941.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,95648,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1380131012506013702]⟩,⟨2,0x2c0a9,0x100100111200,[.raw 2 0x37df57f 8 0x13702012e020604]⟩,⟨2,42752,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370133012e06012c02]⟩,⟨2,1272,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1936012b01261907012c02]⟩,⟨2,32542,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12e020604013702]⟩,⟨2,0x2dc0a,0x1110010000112,[.raw 2 0x15f7fd7 10 0x1380133012e06012802]⟩,⟨2,4145,0x110010000211,[.raw 2 0x35f7ff5 26 0x13802323619334b31192d062b022a4b28092632240a1501af15]⟩,⟨2,33950,0x110010000112,[.raw 2 0x35f7fd7 13 0x138020131012d012801250209]⟩,⟨2,24190,0x210010000111,[.raw 2 0x3df7fd5 23 0x13802193719361935193319310129022702260a126413]⟩,⟨2,44161,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x4141a,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1350201330132012e06]⟩,⟨2,86253,0x1001101111002,[.raw 2 0x1f5d57f 13 0x131012d012801250209013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1941.length) := [(4359,0,0),(9970,0,1),(9758,0,2),(9069,0,3),(8787,0,4),(8486,0,5),(9357,0,6),(9083,0,7),(9018,0,8),(8856,0,9),(9285,0,10),(9124,0,11),(8655,0,12),(5166,1,1),(9628,1,2),(8020,1,3),(8073,1,4),(8107,1,5),(9489,1,6),(10086,1,7),(8751,1,8),(8649,1,9),(9730,1,10),(9051,1,11),(9368,1,12),(4735,2,2),(8471,2,3),(8849,2,4),(8393,2,5),(9251,2,6),(9345,2,7),(9001,2,8),(8979,2,9),(9451,2,10),(9419,2,11),(8835,2,12),(5074,3,3),(10189,3,4),(8844,3,5),(8926,3,6),(8686,3,7),(9403,3,8),(9540,3,9),(0xe09f5,3,10),(9901,3,11),(8476,3,12),(85625,3,15),(0x13ec00,3,35),(17246,3,56),(5060,4,4),(9413,4,5),(8565,4,6),(8358,4,7),(9459,4,8),(9426,4,9),(8840,4,10),(9620,4,11),(8666,4,12),(5717,5,5),(9517,5,6),(8392,5,7),(9593,5,8),(9677,5,9),(8258,5,10),(8417,5,11),(9782,5,12),(4347,6,6),(9774,6,7),(8786,6,8),(8848,6,9),(8984,6,10),(8491,6,11),(10232,6,12),(4875,7,7),(8899,7,8),(8887,7,9),(9572,7,10),(9002,7,11),(9128,7,12),(4578,8,8),(9277,8,9),(8822,8,10),(9006,8,11),(9287,8,12),(4611,9,9),(8891,9,10),(9084,9,11),(9263,9,12),(4717,10,10),(9173,10,11),(9084,10,12),(0x62b9f,10,23),(0x46c38,10,24),(0x280927,10,35),(0x10f24d,10,40),(0x322f0d,10,50),(0x10dc88,10,55),(0x40ded,10,56),(4752,11,11),(8632,11,12),(4616,12,12),(0x3b096,13,40),(13914,13,50),(0x6a2ca,16,36),(0x29cb7,16,49),(31570,18,36),(4393,18,43),(0x8524d,18,49),(0x1a037,20,23),(0x8a2c5,20,36),(0x7a837,20,40),(86479,20,49),(41979,22,24),(0x9dbca,22,36),(0x3c6eb,22,49),(0x45c04,23,36),(71033,24,54),(1365,25,39),(0x9a9e2,25,46),(0x44f6c,25,54),(25114,27,49),(10558,28,29),(0x982fd,28,36),(1774,28,43),(0x3cd0a,28,49),(97953,29,32),(0x504f5,29,44),(0x44581,29,56),(29290,31,36),(0x24a46,32,34),(15042,32,43),(19148,32,44),(0x46fc3,32,56),(0x56322,34,49),(35521,35,39),(0x221c5c,35,50),(50750,36,38),(17644,36,42),(0x6e512,36,45),(0xac95c,36,48),(0x2b1303,36,50),(0x140208,36,51),(0x1f809,37,49),(15655,38,44),(4740,39,43),(64735,39,44),(0x1b59e,39,46),(7319,39,56),(32791,40,41),(0x1b53cf,40,44),(32067,40,51),(283,42,43),(3468,42,44),(22493,42,49),(42889,43,51),(44264,43,54),(27395,43,56),(50034,44,46),(0x78033,44,54),(0x213e2,46,46),(0x2f610b,46,56),(0x19b1f,49,50),(0x10bc3c,50,51),(0x5607e,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(23088,![0,1,1,-3,-2,-2,-2,-4,2,2,-2,3,3]),(451,![2,-10,11,37,28,-40,-27,-13,0,0,7,31,-34]),(58991,![2,0,1,1,0,0,-4,1,-1,-1,-1,-1,3]),(311,![16,-4,8,12,-1,5,-40,13,-10,-10,-7,-7,29]),(2556,![12,35,13,-12,-23,-40,7,26,-13,-13,19,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t1941 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1941

namespace W113Vega13.C04.N1943
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1943
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1943.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x219af,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012e012c06013702]⟩,⟨2,16932,0x1011011000211,[.raw 2 0x1d75ff5 8 0x12e020604013702]⟩,⟨2,0x41154,0x100100111200,[.raw 2 0x37df57f 8 0x13702012e020604]⟩,⟨2,28087,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021936012b01261907]⟩,⟨2,81002,0x1001010000211,[.raw 2 0x1f77ff5 24 0x13902012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,63317,0x110012000111,[.raw 2 0x35f7fd5 6 0x13402013802]⟩,⟨2,6846,0x110210000111,[.raw 2 0x35f7fd5 12 0x1350132012e022408013802]⟩,⟨2,55238,0x1012010000111,[.raw 2 0x1df7fd5 10 0x12e0201380137012c06]⟩,⟨2,0x2f39b,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1350201330132012e06]⟩,⟨2,79055,0x102001010011,[.raw 2 0x37fddf5 10 0x1350201380132012e06]⟩,⟨2,71859,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1943.length) := [(1209,0,0),(1387,0,1),(1782,0,2),(2002,0,3),(2584,0,4),(1139,0,5),(913,0,6),(1986,0,7),(1477,0,8),(1454,0,9),(1594,0,10),(2706,0,11),(1739,0,12),(1155,1,1),(2139,1,2),(2149,1,3),(1099,1,4),(1992,1,5),(2243,1,6),(1777,1,7),(1901,1,8),(1865,1,9),(1969,1,10),(1345,1,11),(1798,1,12),(1120,2,2),(2354,2,3),(1434,2,4),(1831,2,5),(1945,2,6),(1996,2,7),(1687,2,8),(1686,2,9),(2034,2,10),(1424,2,11),(1639,2,12),(1365,3,3),(1530,3,4),(1447,3,5),(1458,3,6),(2222,3,7),(1459,3,8),(1495,3,9),(2106,3,10),(1804,3,11),(1761,3,12),(0x36c32,3,13),(0xc11c9,3,35),(1472,4,4),(1241,4,5),(873,4,6),(1898,4,7),(1545,4,8),(1506,4,9),(1688,4,10),(2756,4,11),(1851,4,12),(1093,5,5),(2677,5,6),(1623,5,7),(2126,5,8),(2163,5,9),(1278,5,10),(1475,5,11),(1593,5,12),(1602,6,6),(1667,6,7),(2228,6,8),(2215,6,9),(1491,6,10),(609,6,11),(1543,6,12),(1068,7,7),(1538,7,8),(1563,7,9),(1690,7,10),(1920,7,11),(1659,7,12),(0x2b850,7,50),(0xba0a8,7,54),(1037,8,8),(2130,8,9),(1767,8,10),(1454,8,11),(1835,8,12),(1043,9,9),(1817,9,10),(1493,9,11),(1830,9,12),(636,10,10),(2578,10,11),(1817,10,12),(0x4dbd8,10,40),(0x43013b,10,50),(0x166597,10,56),(24199,10,57),(1191,11,11),(2309,11,12),(1057,12,12),(0x449cd,13,50),(87112,13,57),(0x645d0,14,44),(0x3404f,14,49),(46017,14,57),(0xaf5a8,15,36),(0x5e482,16,49),(77832,17,44),(0x100325,18,36),(628,18,43),(0x72952,18,49),(51846,19,44),(0x77bcd,20,35),(0x6f680,20,36),(0x2fcb4,20,40),(0x43d06,20,44),(0x402a6,20,57),(29026,21,44),(0x53ea9,22,36),(3781,22,39),(0x2042c,22,46),(0x2adef,22,56),(0x186cd,23,34),(0x3d752,23,44),(0x321bd,24,54),(0x3a8f0,25,44),(0x47813,25,50),(0xa6ad7,25,54),(0x3381b,27,36),(0x4b04b,27,44),(0x28dec,27,49),(0x1ac75,28,36),(86181,28,49),(0x31779,29,35),(0x2e6ee,29,44),(0x25695,29,49),(0x1b929,29,57),(0x5debf,31,34),(6550,31,43),(0x43f71,32,34),(12878,32,43),(0x97935,33,36),(0x3425e,33,44),(0x19139,34,40),(22470,34,49),(0x4817f,34,50),(7617,35,39),(0x241f3e,35,46),(55044,36,39),(28412,36,41),(17136,36,42),(0x3a75a5,36,46),(0x36aef6,36,50),(0x9d1bb,37,49),(61387,39,57),(10601,40,43),(6901,43,50),(30292,43,51),(12323,43,56),(10921,43,57),(0xe7a26,44,46),(0x375ac,44,56),(80490,46,56),(0x1f69b2,46,57),(0x20633,49,50),(0xc493a,49,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(25117,![1,-2,-1,0,4,-1,-2,4,-2,-2,0,1,1]),(628,![21,-11,14,11,11,-21,-18,-18,14,14,-7,7,-40]),(1418,![3,19,23,40,-18,-10,-9,15,-12,-12,15,-7,1]),(1014,![20,-13,-7,3,27,-25,-39,-1,-9,-9,2,40,10]),(189,![38,-28,5,13,40,-7,-12,36,-26,-26,-8,-2,-27]),(564,![8,3,-2,2,-4,23,9,10,-3,-3,34,-40,6])]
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
theorem conclusion : AffineWireTree.Solves t1943 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1943

namespace W113Vega13.C04.N1945
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1945
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1945.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,67151,0x100100111200,[.raw 2 0x37df57f 8 0x13702012e020604]⟩,⟨2,76706,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1936012b01261907012c02]⟩,⟨2,28358,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370133012e06012c02]⟩,⟨2,17887,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021936012b01261907]⟩,⟨2,0x1d42c,0x200100111100,[.raw 2 0x3fdf55f 10 0x137020133012e012c06]⟩,⟨2,9204,0x1211011000011,[.raw 2 0x1d75ff5 10 0x133012e012c06013702]⟩,⟨2,0x20ab4,0x110012000111,[.raw 2 0x35f7fd5 6 0x13402013802]⟩,⟨2,2420,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x1ee98,0x1012010000111,[.raw 2 0x1df7fd5 10 0x12e0201380135013206]⟩,⟨2,18911,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,67310,0x100101211001,[.raw 2 0x37ddd7d 12 0x13002013a0138012e022308]⟩,⟨2,25804,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13a0133012e022308012802]⟩,⟨2,75684,0x101001010021,[.raw 2 0x377ddfd 18 0x13502013a013801320131012e022402230e]⟩,⟨2,56698,0x1001201111001,[.raw 2 0x1f7d57d 25 0xa380531052e052d05280a24021c0217021504121e15013a02]⟩,⟨2,91332,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1350201330132012e06]⟩,⟨2,82254,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1945.length) := [(10676,0,0),(21161,0,1),(21415,0,2),(22238,0,3),(22592,0,4),(22419,0,5),(22500,0,6),(21777,0,7),(22216,0,8),(22184,0,9),(21939,0,10),(22732,0,11),(21710,0,12),(10955,1,1),(22284,1,2),(22251,1,3),(21959,1,4),(22532,1,5),(22233,1,6),(21896,1,7),(21943,1,8),(21901,1,9),(21986,1,10),(22333,1,11),(22005,1,12),(11550,2,2),(22443,2,3),(21847,2,4),(23171,2,5),(21759,2,6),(22042,2,7),(21210,2,8),(21239,2,9),(22052,2,10),(21605,2,11),(22489,2,12),(0x42b15,2,36),(11051,3,3),(22034,3,4),(22298,3,5),(21782,3,6),(22071,3,7),(21669,3,8),(21704,3,9),(0x413fd,3,10),(21660,3,11),(22234,3,12),(11009,4,4),(21926,4,5),(21946,4,6),(22257,4,7),(22107,4,8),(22140,4,9),(22197,4,10),(21838,4,11),(22256,4,12),(0x15ca46,4,44),(11425,5,5),(21358,5,6),(22164,5,7),(21085,5,8),(21117,5,9),(22085,5,10),(21046,5,11),(22675,5,12),(11030,6,6),(22147,6,7),(22439,6,8),(22428,6,9),(22071,6,10),(22086,6,11),(21888,6,12),(10934,7,7),(21982,7,8),(21950,7,9),(21920,7,10),(22237,7,11),(21851,7,12),(0x29e04,7,46),(0x2a6ee,7,57),(11379,8,8),(22799,8,9),(22031,8,10),(22661,8,11),(21556,8,12),(11391,9,9),(22028,9,10),(22654,9,11),(21530,9,12),(10966,10,10),(22111,10,11),(21971,10,12),(0x906de,10,58),(11021,11,11),(21864,11,12),(0xc7117,11,49),(11057,12,12),(0x1910d,12,58),(0x21e92,13,44),(0x1f1e8,13,49),(27570,13,57),(0x4bb0c,14,36),(39061,14,49),(0x6336e,15,36),(82359,15,49),(0x558e3,16,49),(0x26aa6,17,36),(0x4dc8d,18,49),(0x46fe3,19,36),(9421,19,49),(0x21524,20,36),(569,22,43),(0x5d997,22,46),(41895,23,44),(0x39d74,24,35),(0x3fd93,24,50),(0x24842,24,54),(79824,25,44),(0x43d38,25,54),(0x52392,26,36),(0x272f5,27,36),(0x574c8,28,36),(0x45ccd,31,36),(0x51509,32,35),(51949,32,44),(0x7b7ed,34,49),(0x54ead,34,54),(0x1a725,35,45),(0x3e471,35,46),(0x339eda,35,50),(0x1b18e0,35,54),(84547,35,55),(0x1326ba,35,58),(0x349079,36,50),(0xce1a6,36,55),(76500,37,49),(3257,39,43),(0x94f6d,40,44),(1392,43,46),(23947,43,56),(0x1a8b2,44,46),(0x1ed01,44,52),(0x55089,44,57),(0x51eef,45,58),(0x289ec,46,46),(0x8b760,46,50),(99976,46,58),(0x3899b,48,57),(0x1409ba,49,50),(0x813cc,49,54),(0x86f5f,50,50),(0x99136,50,57),(0x1a6223,50,58),(20104,51,53),(24705,51,55),(0x2cff8,53,53),(0x79608,54,55),(0x15e7fb,54,56),(0xb3c13,54,57),(0x41214,54,58),(35845,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1501,![21,-8,8,7,8,-15,-13,-10,-12,-12,-2,40,19]),(39338,![1,-1,-1,0,4,-1,0,3,-1,-1,2,-1,-1]),(709,![7,-6,-37,-14,-1,-40,17,1,34,34,1,25,-18]),(850,![40,24,7,-8,-18,-22,-15,16,4,4,7,-25,14])]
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
theorem conclusion : AffineWireTree.Solves t1945 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1945

namespace W113Vega13.C04.N1946
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1946
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1946.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,49617,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370133012e06012c02]⟩,⟨2,851,0x111012000011,[.raw 2 0x3577ff5 13 0x12c02193a012b012632241909]⟩,⟨2,35289,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021936012b01261907]⟩,⟨2,37228,0x200100111100,[.raw 2 0x3fdf55f 10 0x137020133012e012c06]⟩,⟨2,0x1a257,0x100100111200,[.raw 2 0x37df57f 8 0x13702012e020604]⟩,⟨2,72922,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1936012b01261907012c02]⟩,⟨2,0x1b4d2,0x110012000111,[.raw 2 0x35f7fd5 6 0x13402013802]⟩,⟨2,0x315e3,0x201001010011,[.raw 2 0x3f7ddf5 10 0x1350201330132012e06]⟩,⟨2,72472,0x102001010011,[.raw 2 0x37fddf5 10 0x1350201380132012e06]⟩,⟨2,32773,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013202]⟩,⟨2,23184,0x1000100111120,[.raw 2 0x1fdf55f 23 0x53905380a360531012b0a2402190210040f1413012c02]⟩,⟨2,33832,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13802013402]⟩,⟨2,0x1a82e,0x1012010000111,[.raw 2 0x1df7fd5 10 0x12e0201380135013206]⟩,⟨2,11841,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,49054,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,7810,0x100101111002,[.raw 2 0x37dd57f 6 0x13002012e02]⟩,⟨2,43406,0x1001001211001,[.raw 2 0x1f7dd7d 11 0x13a021932012b01291907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1946.length) := [(11406,0,0),(24661,0,1),(24731,0,2),(23178,0,3),(22971,0,4),(23398,0,5),(23532,0,6),(23460,0,7),(23305,0,8),(23349,0,9),(23426,0,10),(22636,0,11),(23123,0,12),(10626,1,1),(21606,1,2),(23693,1,3),(25284,1,4),(23535,1,5),(23781,1,6),(24387,1,7),(23620,1,8),(23664,1,9),(24085,1,10),(23783,1,11),(23938,1,12),(10082,2,2),(23421,2,3),(25230,2,4),(23585,2,5),(22777,2,6),(23871,2,7),(25121,2,8),(25075,2,9),(23162,2,10),(24657,2,11),(22670,2,12),(11710,3,3),(23487,3,4),(23523,3,5),(23377,3,6),(0x37a22,3,7),(23878,3,8),(23816,3,9),(23413,3,10),(23444,3,11),(23187,3,12),(0xaf9b7,3,34),(58208,3,49),(10966,4,4),(23721,4,5),(23617,4,6),(22423,4,7),(23143,4,8),(23123,4,9),(23067,4,10),(22933,4,11),(23348,4,12),(11621,5,5),(23250,5,6),(23762,5,7),(23494,5,8),(23462,5,9),(23523,5,10),(23974,5,11),(23635,5,12),(11319,6,6),(23268,6,7),(24251,6,8),(24255,6,9),(22972,6,10),(24684,6,11),(23031,6,12),(11235,7,7),(23667,7,8),(23637,7,9),(23032,7,10),(24110,7,11),(23507,7,12),(0x2edca1,7,50),(11118,8,8),(22171,8,9),(24125,8,10),(23037,8,11),(24668,8,12),(11133,9,9),(24135,9,10),(23043,9,11),(24718,9,12),(11527,10,10),(24173,10,11),(22973,10,12),(28335,10,25),(23351,10,35),(0x337797,10,50),(10750,11,11),(23549,11,12),(0x1309ab,11,49),(11216,12,12),(0x2184d5,12,49),(0x3ff83,13,58),(0xcbce2,15,36),(0x65d69,17,36),(0x23bff,20,36),(0x69b4d,20,58),(0x10cfc0,22,36),(0x6e4a1,22,46),(51722,23,36),(47185,23,57),(0x1d00b,24,54),(76713,25,44),(34210,25,50),(0x68257,25,54),(23351,25,57),(90279,25,58),(0x656c4,28,36),(89,29,43),(0x612e0,29,44),(76468,29,54),(0x91ecd,30,36),(45521,32,44),(0x232d86,34,50),(0x8c477,34,58),(7370,35,38),(18314,35,39),(0xea12c,35,46),(0x8caec,35,50),(18131,36,39),(0xd3826,36,45),(0x8230a,36,50),(0xbe404,36,55),(0x987f9,36,56),(22829,37,57),(5282,39,43),(16676,40,43),(0x1cab0,40,44),(0x1e65b,40,54),(7,43,43),(6515,43,44),(9612,43,46),(7423,43,49),(61649,43,54),(13924,43,58),(0xb58f2,44,49),(0x27e07,44,53),(0x125fb9,44,56),(0x805cf,44,58),(0x2eac9,48,49),(0x18d02,48,57),(0x1cc2ac,49,50),(0x32740,49,51),(0xb948a,49,54),(0x480a2,49,58),(58748,51,51),(0x2d8be,51,57),(0x4ad00,54,54),(0xe27a1,54,56),(0xcac02,54,57),(0x6b69a,56,58),(0x1ecad,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1380,![16,-3,4,8,5,-12,-14,-11,-14,-14,-3,40,22]),(107,![2,26,11,6,-40,15,2,-37,3,3,-14,3,-3]),(9287,![2,0,1,1,2,-1,0,-3,0,0,4,-1,-4]),(328,![4,2,-40,-8,9,-4,-28,-6,35,35,-20,28,-28]),(0x2caf7,![3,4,0,-4,-4,-4,0,4,0,0,3,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t1946 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1946

namespace W113Vega13.C04.N1951
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1951
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1951.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xdba0ca4abfd0a084b8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13902012802]⟩,⟨2,0x3c74b87e9744b4bcc0,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1370224022306012802]⟩,⟨2,0x157104837cda9cda00,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x2dbf98b2f20e2bd9d0,0x1110210000110,[.raw 2 0x15f7fd7 8 0x137022404012802]⟩,⟨2,0x6cee134d7ecedb4aa8,0x1000100111120,[.raw 2 0x1fdf55f 35 0x3235643301e131192d0d2b032901fa2402ac221e200a1d281814141e0f02de1b012c02]⟩,⟨2,0xc48e78488c22bf708,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012f02]⟩,⟨2,0x5ac88f6878b23df608,0x100102111100,[.raw 2 0x37df55f 11 0x1930012b01261907013802]⟩,⟨2,0x62ecfa1dc1363d3678,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013202]⟩,⟨2,0x94a4786ffd5ce1be48,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013502]⟩,⟨2,0x123c8e7bb715fb05e8,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1951.length) := [(0x13892049042a7bd3630,4,32),(0x1fe90ca4ef47fe9ca0,14,43),(0x473ad4bffcb856fee8,16,40),(0x2794508296fe6a40e0,16,43),(0x62e61f6ca366e191d0,16,45),(0x1b1baf65ea0a8c8698,16,54),(0x9de581831dc0042e8,17,43),(0x309922757ce69f63b0,18,35),(0x1153c0dccadaead5a6,18,43),(0xa47a3ce8b2daee2740,18,45),(0x62839c014b5aecbe80,18,48),(0x15a6ffcc0406df90e80,18,54),(0x1e0d0de1fd7625e2a0,19,45),(0x17abaf8e4f02a6e670,20,40),(0x1caeb16aeb0e7d1f00,22,34),(0xf8efda2519fea932a0,22,36),(0xa4734dcbf6da8517d8,22,54),(0x14fc0e5ca83d215870,23,36),(0xb0050c5cde59985ac0,23,56),(0x6dc088a0316e3da80,24,24),(0x5286c4405b59229a10,24,25),(0x1fa44566b2f920bf40,24,29),(0x39be8763ab76e5b550,24,32),(0x1581ce13d305fa5e0,24,38),(0x12be94c163a97646b18,24,45),(0x16fa0aeab6d147e00d0,24,49),(0x1f5ca34569dbff2fa18,24,53),(0x7a8e1b2a0cbac493d8,24,56),(0x2ed065e358dcc989c0,25,51),(0x2eddf3dfd94fe7b888,25,53),(0x440616054f625d18,26,43),(0x35f9db71e371f5a808,26,45),(0x24615bf815ecc9f7a58,26,53),(0x804cb5eb94acea830,28,34),(0x6d79be7b392676720,28,48),(0x14afa8ba5a01e59750,29,31),(0x46f7f97ba243de05c8,29,40),(0x5a69e7edd91c49ff90,29,50),(0x120f1665b123289710,29,52),(0x746ce29257deb32040,29,53),(0x818278efa4a2f9b6,30,43),(0x6a7f23432fb98aa050,31,36),(0x27fb60b969db307e88,31,49),(0x5d7b8fa138634b6c20,32,34),(0xc3e55b040961cd2030,32,48),(0x1ce0e2533dcff93e460,32,50),(0x40ccde364d54ce4d20,32,52),(0xddc5514f4c52d262b0,32,54),(0x4e5b6faca5f2ee0710,32,57),(0xa53b9d33d2d257ec0,33,36),(0xdb92b6c1b898859728,33,50),(0x2a4d3c59081c2955a78,34,45),(0x337fb5ecf2bb88d87c0,34,50),(0x41cac0f4885f56b4ca8,34,53),(0xe71a1fc6d057ba710,35,43),(0x2f0818227ff72ba9b0,36,40),(0x6e55b0ec972bc7b5e50,36,53),(0x4b6c0f27cf804b10c,39,40),(0x1c8c07a4cc6130e9,39,43),(0x1b7a7b2e2733f8eac8,40,41),(0x3d7f9d0bf89c438f0,41,45),(0x3c786f92b0fda9c6c,41,49),(0x4835bb24e8bb9210,42,43),(0x3802b2f91faa3d08,42,49),(0x9786bcfbf3f68a8f1,43,48),(0x373f24314e781565c,43,50),(0xc76dd8674a62d4bbc,43,54),(0x855ca4630807274f2c,44,46),(0xf6e0d6659d2da67e74,44,56),(0xf03600c4a03352cdd4,45,51),(0xd3c7360f75f2496634,45,54),(0x26dfefdd1cf6364ef8,46,46),(0x5b6bf53d83e28d718c,46,52),(0x110e4eee1a1f4e9449c,46,57),(0x2fb8dba7ccc47170e90,47,47),(0xd4076fa2ae2705d9a8,48,49),(0xe8ff19a0bc308006bc,48,51),(0x49659c127b8bd517cc,49,57),(0x1dcdd677f86bbb4d018,52,57),(0x21c701b9cf2ff78454,53,54),(0xa9b90d0a14597bf790,54,57),(0x9b2163d114773e25b0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t1951 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1951

namespace W113Vega13.C04.N1952
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1952
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1952.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x38d85,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1390137012d06012c02]⟩,⟨2,36624,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012f02]⟩,⟨2,0x3748b,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013502]⟩,⟨2,43841,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013202]⟩,⟨2,72489,0x100102111100,[.raw 2 0x37df55f 11 0x1930012b01261907013802]⟩,⟨2,68729,0x1112010000111,[.raw 2 0x15f7fd5 10 0x132012f012e06013902]⟩,⟨2,99538,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1340133012e06013902]⟩,⟨2,69621,0x110012000111,[.raw 2 0x35f7fd5 10 0x1340201390133012e06]⟩,⟨2,91214,0x1012010000111,[.raw 2 0x1df7fd5 10 0x12e0201390132012f06]⟩,⟨2,58663,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1390133012e06013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1952.length) := [(9774,0,0),(19082,0,1),(19092,0,2),(19759,0,3),(19744,0,4),(20079,0,5),(20019,0,6),(19613,0,7),(19536,0,8),(19461,0,9),(19507,0,10),(19454,0,11),(19484,0,12),(9642,1,1),(19270,1,2),(19851,1,3),(19282,1,4),(19954,1,5),(19979,1,6),(19767,1,7),(19883,1,8),(19771,1,9),(19885,1,10),(19892,1,11),(19730,1,12),(9636,2,2),(19871,2,3),(19244,2,4),(19923,2,5),(20010,2,6),(19751,2,7),(19907,2,8),(19799,2,9),(19883,2,10),(19956,2,11),(19778,2,12),(9582,3,3),(19667,3,4),(19412,3,5),(19446,3,6),(19362,3,7),(19593,3,8),(19640,3,9),(19368,3,10),(19363,3,11),(19423,3,12),(0x5b64a8,3,36),(0x1de3fc,3,45),(9913,4,4),(19694,4,5),(19668,4,6),(19653,4,7),(19544,4,8),(19523,4,9),(19587,4,10),(19698,4,11),(19734,4,12),(0x9a2ab,4,48),(0x2793a,4,50),(0x1a99a6,4,53),(9491,5,5),(19022,5,6),(19621,5,7),(19623,5,8),(19764,5,9),(19674,5,10),(19573,5,11),(19625,5,12),(9467,6,6),(19612,6,7),(19611,6,8),(19710,6,9),(19637,6,10),(19479,6,11),(19653,6,12),(9708,7,7),(19444,7,8),(19478,7,9),(19380,7,10),(19433,7,11),(19477,7,12),(9751,8,8),(19491,8,9),(19397,8,10),(19128,8,11),(19192,8,12),(9698,9,9),(19419,9,10),(19153,9,11),(19135,9,12),(9656,10,10),(19347,10,11),(19381,10,12),(0x1def3,10,36),(0x48d42,10,50),(9946,11,11),(19954,11,12),(9937,12,12),(0x7cb4b,13,44),(0x2f3c8,15,45),(0x32f89,15,46),(7324,17,43),(0x309bf,18,35),(46521,18,43),(0xa815f,18,49),(48273,21,34),(2980,24,32),(0x389ba,24,35),(96666,24,45),(0x28667,24,49),(0x7950e,24,53),(0x357a2,24,56),(76893,25,34),(193,29,43),(0x1ea6c,29,44),(57830,29,48),(11617,29,50),(0x50fc2,30,34),(181,32,43),(0x437a8,32,50),(0x2f58e,32,54),(0x2f309c,34,36),(0x54048,34,37),(0xf40c1,34,40),(9127,34,41),(0x3438c8,34,48),(0x16b399,34,50),(0x36f85,34,52),(0x272620,34,53),(0x17a197,34,56),(0x203b0e,34,57),(0x24cac,35,36),(0x3bf43,35,44),(0x60575f,35,46),(0x603c0,35,47),(0x2c43e8,35,54),(0x68b12,35,55),(0x11248f,36,40),(40455,36,43),(0x1d5488,36,45),(0x519228,36,46),(0x12cb9a,36,49),(0x3b3e51,36,52),(0xc26c6,36,54),(0x224ba2,36,57),(1754,39,43),(2574,43,43),(35877,43,50),(65618,43,53),(20930,43,54),(52787,43,55),(1847,43,57),(0x5f9a3,45,45),(0xbfa72,45,50),(0x221a6,45,54),(0x1a1a5f,45,55),(0x1946d,46,46),(0x197fca,46,49),(0x59d19,46,55),(0xb8b87,47,48),(0x5062f,47,54),(0x1c757f,48,51),(0xf647a,48,57),(0x53c36,49,53),(0x13e09d,49,57),(0x83379,52,52),(0x403a1,53,57),(0x8743b,54,55),(0x25d66,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1567,![8,-2,-3,8,-9,2,2,2,21,21,6,-40,-38]),(1601,![4,-5,-5,-40,6,4,4,-17,9,10,-14,0,0]),(715,![34,7,6,-5,6,-40,-40,10,15,24,17,10,13])]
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
theorem conclusion : AffineWireTree.Solves t1952 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1952

namespace W113Vega13.C04.N1953
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1953
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1953.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,33872,0x211011000011,[.raw 2 0x3d75ff5 13 0x12c02013801370133012d0209]⟩,⟨2,0x2030b,0x1200100111100,[.raw 2 0x1fdf55f 13 0x13801370133012d0209012c02]⟩,⟨2,33321,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,0x1bdae,0x100100111200,[.raw 2 0x37df57f 8 0x13802012e020604]⟩,⟨2,27678,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012f02]⟩,⟨2,0x28370,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013502]⟩,⟨2,0x29b95,0x1110210000110,[.raw 2 0x15f7fd7 8 0x137022404012802]⟩,⟨2,40168,0x1000100111120,[.raw 2 0x1fdf55f 15 0x193819351931012b0129190b012c02]⟩,⟨2,0x1a7b4,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013202]⟩,⟨2,75231,0x1112010000110,[.raw 2 0x15f7fd7 6 0x13702012802]⟩,⟨2,16156,0x1011010000112,[.raw 2 0x1d77fd7 6 0x12e02013002]⟩,⟨2,69155,0x100101111002,[.raw 2 0x37dd57f 6 0x13002012e02]⟩,⟨2,14385,0x2100101111000,[.raw 2 0x37dd57f 6 0x13302012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1953.length) := [(2518,0,0),(6663,0,1),(5427,0,2),(6188,0,3),(3342,0,4),(5449,0,5),(4843,0,6),(5885,0,7),(4383,0,8),(4343,0,9),(4952,0,10),(5380,0,11),(6151,0,12),(2316,1,1),(6372,1,2),(4063,1,3),(5831,1,4),(3614,1,5),(5390,1,6),(4114,1,7),(5616,1,8),(5540,1,9),(5811,1,10),(4887,1,11),(4104,1,12),(2998,2,2),(5483,2,3),(3805,2,4),(5103,2,5),(5279,2,6),(4504,2,7),(5108,2,8),(5088,2,9),(4089,2,10),(5917,2,11),(4942,2,12),(1472,3,3),(5524,3,4),(5996,3,5),(5572,3,6),(4339,3,7),(4905,3,8),(4983,3,9),(2734,3,10),(6534,3,11),(6979,3,12),(0x4a0c8,3,36),(649,3,46),(2296,4,4),(6580,4,5),(5284,4,6),(6219,4,7),(5365,4,8),(5461,4,9),(4758,4,10),(3630,4,11),(4933,4,12),(0x1ed2e4,4,53),(2273,5,5),(4647,5,6),(4989,5,7),(4869,5,8),(4913,5,9),(6681,5,10),(5703,5,11),(5137,5,12),(2473,6,6),(5155,6,7),(4935,6,8),(4921,6,9),(5449,6,10),(5853,6,11),(5321,6,12),(2480,7,7),(5908,7,8),(5864,7,9),(5823,7,10),(4049,7,11),(4164,7,12),(0xc35b3,7,53),(1975,8,8),(4002,8,9),(5031,8,10),(6443,8,11),(6970,8,12),(1983,9,9),(4999,9,10),(6455,9,11),(6980,9,12),(1151,10,10),(5492,10,11),(6765,10,12),(1901,11,11),(2921,11,12),(0x31254,11,43),(822,12,12),(0x1089b6,12,36),(0x249f7,12,43),(0x47a41,14,49),(0x4ec02,16,36),(27210,18,43),(35911,18,45),(0x42f60,18,49),(36956,23,29),(0x1f50d,24,34),(66722,24,49),(0x374c7,25,53),(0x6c46f,29,44),(0x51e69,29,48),(9426,29,52),(0x9d0d5,29,56),(0x48f0e,31,44),(0x5a6f2,32,36),(0x6fb08,32,44),(0x6fc0a,32,56),(12900,34,43),(0xe1f0c,34,49),(14520,34,52),(0x172e02,34,53),(0xdde6c,35,36),(0x14b544,35,53),(0x18e4d9,35,56),(5912,36,38),(16913,36,39),(0x11e74c,36,50),(0x1c641,36,51),(0x58286,36,52),(0x23acbb,36,53),(0x995d6,36,55),(0x69a54,36,56),(0x66035,37,49),(4943,39,52),(92191,40,45),(0x4bfcc,40,48),(0x799ea,40,53),(16183,42,49),(975,42,56),(3378,43,43),(43613,43,44),(13011,43,46),(66774,43,53),(4059,43,55),(0x117d69,44,46),(0xbe465,44,52),(0xdffd2,44,56),(0x3d2f9,45,48),(0x63e68,45,49),(14689,46,51),(0x1b5c9a,46,53),(0x11a659,48,56),(0x5d862,49,51),(24296,49,53),(38758,49,55),(0x8b6b6,49,56),(29924,50,52),(19420,51,52),(0x208c2,52,55),(0x281149,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(171,![31,5,2,6,-21,8,-18,17,4,4,18,-40,-5]),(929,![3,40,11,-16,-15,-36,11,5,-5,-5,4,4,-3]),(6685,![1,-3,3,-2,-3,-1,4,-2,4,4,-2,-2,-2]),(223,![16,-24,26,-38,15,-10,12,-8,-16,-16,-18,31,40]),(33496,![0,1,0,1,1,-2,-2,1,-2,-2,0,4,3]),(1454,![3,7,2,5,15,-16,-23,13,-21,-21,2,40,33]),(897,![14,-7,1,-40,3,19,-9,-7,2,2,-22,-7,23]),(70,![31,-1,40,16,-30,-5,4,-24,-5,-5,-14,30,10]),(121,![35,-33,13,15,14,-16,-7,-17,21,21,40,-27,-40]),(50,![21,0,-8,-16,-24,34,3,2,23,23,-40,-26,-12]),(777,![5,-22,-16,-28,40,-10,12,-28,9,9,-26,37,-7])]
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
theorem conclusion : AffineWireTree.Solves t1953 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1953

namespace W113Vega13.C04.N1954
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1954
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1954.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x461de,0x111012000011,[.raw 2 0x3577ff5 15 0x12c0219371935192f012b0126190b]⟩,⟨2,0x19dac,0x2010110101100,[.raw 2 0x3dd775f 6 0x13502012f02]⟩,⟨2,0x1dc0b,0x1000102111100,[.raw 2 0x1fdf55f 15 0x19371935192f012b0126190b012c02]⟩,⟨2,0x3835d,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013502]⟩,⟨2,0x1dd9c,0x1011010000112,[.raw 2 0x1d77fd7 6 0x12e02013002]⟩,⟨2,0x19f50,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩,⟨2,26209,0x100101111002,[.raw 2 0x37dd57f 6 0x13002012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1954.length) := [(11847,0,0),(23557,0,1),(23192,0,2),(23647,0,3),(23846,0,4),(23981,0,5),(23909,0,6),(24076,0,7),(24243,0,8),(24508,0,9),(23450,0,10),(23514,0,11),(23459,0,12),(11548,1,1),(23175,1,2),(24236,1,3),(23589,1,4),(24144,1,5),(24224,1,6),(24179,1,7),(23902,1,8),(23971,1,9),(24347,1,10),(24417,1,11),(24274,1,12),(11363,2,2),(24015,2,3),(23250,2,4),(24244,2,5),(24289,2,6),(24436,2,7),(24585,2,8),(24811,2,9),(23972,2,10),(23840,2,11),(24132,2,12),(11766,3,3),(23627,3,4),(23689,3,5),(23660,3,6),(23813,3,7),(23902,3,8),(23932,3,9),(23517,3,10),(23187,3,11),(23663,3,12),(83534,3,29),(0x25d730,3,36),(11878,4,4),(23853,4,5),(23853,4,6),(23866,4,7),(24370,4,8),(24563,4,9),(23438,4,10),(23746,4,11),(23469,4,12),(11793,5,5),(23608,5,6),(23580,5,7),(23520,5,8),(23400,5,9),(23799,5,10),(23657,5,11),(23796,5,12),(11816,6,6),(23521,6,7),(23549,6,8),(23574,6,9),(23647,6,10),(23827,6,11),(23540,6,12),(11709,7,7),(23544,7,8),(23198,7,9),(23850,7,10),(23752,7,11),(23940,7,12),(11341,8,8),(22422,8,9),(24250,8,10),(23812,8,11),(24153,8,12),(11120,9,9),(24255,9,10),(24555,9,11),(23829,9,12),(11646,10,10),(23048,10,11),(23557,10,12),(11919,11,11),(22639,11,12),(12033,12,12),(19830,12,43),(0x19b7c,13,54),(0x20d37,13,55),(0x3f68e,14,55),(34692,15,50),(0x1e5c9,15,53),(13061,17,43),(0x26101,17,55),(0x29086,18,24),(42127,18,43),(29520,18,47),(0xb14b8,18,49),(0x24c7b,18,55),(0x1ff79,21,55),(0x66152,22,55),(59598,24,28),(71627,24,29),(0x10a24c,24,34),(1361,24,39),(0x36bc6,24,44),(0xdc51e,24,46),(0x3de93,24,49),(0x59faf,24,53),(0xb82cc,24,55),(0x48bae,25,54),(0x834ac,28,36),(0x30e47,28,55),(51539,29,31),(13553,29,43),(90738,29,45),(0x2d82a,29,50),(0x64c76,29,51),(0x3470b,29,52),(0x51543,29,53),(0xeb53a,29,55),(0x4c0ce,31,34),(0xa91ef,32,36),(1181,32,43),(0x1a1e6,32,51),(4007,33,43),(28065,34,45),(0x11a85a,34,46),(0xc460e,34,49),(0x1babdb,34,50),(0xce842,34,52),(0x2c9363,34,53),(0x113e2e,34,55),(0x1307ee,35,36),(0xa2e37,35,54),(0x4b7e02,36,44),(0x1f9dfa,36,46),(0x217ae6,36,50),(0x357a9,36,54),(0x56bdc,37,49),(1513,39,43),(1874,39,45),(2570,43,43),(50727,43,45),(45902,43,46),(52514,43,49),(76750,43,53),(28672,44,45),(0x184fad,44,46),(0x586e7,44,47),(0xb1991,44,54),(0x227078,45,51),(0x13ae93,45,53),(13483,45,55),(0x132565,46,46),(0xae8a1,46,55),(0xd3303,47,47),(0x87481,47,54),(0x451e9,47,55),(0x16ad5f,49,50),(43251,49,51),(0xfa653,49,53),(0x39f4d,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(597,![13,-11,12,8,23,-3,0,-2,-38,-40,20,13,10]),(748,![7,3,-6,-12,11,-7,7,-9,-13,15,-11,40,-39]),(1041,![34,-6,20,18,7,-10,-8,-30,-10,-39,23,40,23]),(65011,![4,4,-3,0,-2,2,-3,2,-1,-1,1,0,-1]),(0x26889,![0,0,1,4,0,-3,0,2,0,0,2,-2,-2])]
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
theorem conclusion : AffineWireTree.Solves t1954 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1954

namespace W113Vega13.C04.N1956
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1956
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1956.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x56f9bc4f99dd93340,0x111012000011,[.raw 2 0x3577ff5 15 0x12c02193619311930012b0126190b]⟩,⟨2,0x2c92bf8c4d0b808a0,0x1000102111100,[.raw 2 0x1fdf55f 15 0x193619311930012b0126190b012c02]⟩,⟨2,0x2276a930beafee3fa0,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13702012802]⟩,⟨2,0x123a040598fca73060,0x1000100111120,[.raw 2 0x1fdf55f 35 0x3235643301e131192d0d2b032901fa2402ac221e200a1d281814141e0f02de1b012c02]⟩,⟨2,0x295417aab52c8b580,0x100102111100,[.raw 2 0x37df55f 15 0x1930012b0126190701360131012c06]⟩,⟨2,0xaea8998f0be730c0,0x1011010200110,[.raw 2 0x1d77fd7 17 0x19361931192c012b01263222190d013002]⟩,⟨2,0x1297ccbe0cc4a34750,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013502]⟩,⟨2,0x699ca87714c407630,0x1001001210011,[.raw 2 0x1f7ddf5 25 0x19361931052f012b2823061d041c0a19021306123215013202]⟩,⟨2,0x405ca3b20d9651180,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013202]⟩,⟨2,0xe51264f666adf1b0,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1956.length) := [(0x7f13c6f6bc8b0c100,3,33),(0xda2a6ba03d34a3e80,4,24),(0x765a6aa0ee97631c50,4,53),(0x1c791cec71b97b970,13,40),(0x73422f9de4626300,13,54),(0x2ba4b89c799a02ace,14,43),(0x89d75b411674ddf30,14,55),(0xbc32eaae41ed8a2c0,15,32),(0xc61dceac95442de40,15,35),(0x12f491aa663ba2780,15,40),(0x1ead53a3118bd7f780,15,45),(0x55de0eea204ceb33b0,16,40),(0x41052057e090458f6,16,43),(0xee0ec9578bbd1dc10,16,45),(0x27c471439e56fe980,17,35),(0x62c3ed0e31837ba8,17,43),(0x18143c2736e0719c0,18,34),(0x182536676d77f71ec0,18,35),(0x2a5a9421d13d595d0,18,43),(0xf5e421257164a72a0,18,48),(0xc7b1fe180859594b0,20,49),(0x3ba6a9e56d827de40,22,34),(0x3ba6a9e56d827de40,22,36),(0x786e86a112fefee0,22,43),(0xb35836e69aa528320,22,49),(0x9855d5c301050ee60,23,46),(0x43f16cb09b04f99290,23,49),(0x1f8c7ed69bf6af580,24,24),(0x1f8c7ed69bf6af580,24,29),(0x1daa51ed19faade9c0,24,34),(0x11522335cf582734c0,24,36),(0x11a2c7e3971407c500,24,40),(0x411a8103ffa4e11c0,24,45),(0x276d3ca5178c9187e0,24,49),(0x239254c69b56ddbfe0,24,53),(0x3757fabbe541253660,24,54),(0x29458e6b39d243d630,25,40),(0x20f7ab544236ae9580,25,54),(0x1aa73459358e41ff10,26,49),(0xcaacf126232347d30,26,53),(0xd2f2d04e04dfc6ed0,26,54),(0x1735ccca2b84f51bb0,28,48),(0x335c399d165627cc20,29,40),(0x97db82df392610560,29,48),(0x77be47be0d365adf0,29,50),(0x29f7328b6744c1a90,29,53),(0xf51817617ae3d9af0,31,49),(0x1d71758e7c4ac06cb0,31,54),(0x27c471439e56fe980,32,34),(0x13ffcea9ae1e6e200,32,43),(0x6c0a7b3304723de00,32,48),(0xef766f5ba6b057e30,32,49),(0xc5a5b61599b6b5ea0,32,50),(0xa0f8b6ccc796c3070,33,50),(0x38c6a3719af848c680,34,45),(0x363497c6c9b15346e0,34,50),(0x145557adc15c9341f30,34,53),(0x67c93d4f3059c50430,35,47),(0x17ba4c72e0edf28d70,35,51),(0x188ff441282d52c4b0,36,40),(0x729c1cf2e986b41070,36,53),(0x11870999e5ebe49d,39,43),(0x9c0917f93b4df750,40,41),(0xa3743caa2e43540,42,43),(0x248088b8ebfda03a0,42,49),(0xd5c054df2e05524,43,43),(0x2b0fa013aaa57202c,43,47),(0x133d92af6c256de38,43,51),(0x693f069e8ab1b7f0,43,54),(0x3ce46fecb2596a061,43,55),(0x35b5a714bdbc8ec8,44,44),(0x2deb9d49101f1722d8,44,52),(0x67cbeaed337baa0158,44,54),(0x4fe5da3987aedf5c8,45,49),(0x37c8a34e7360711fb8,45,51),(0x137feea00e3397aff0,45,55),(0x11871c76fb84cd67b0,46,46),(0x32f06cea4900811cd0,46,52),(0xe4d38116ae4174028,46,54),(0x5471906bf17eee0368,47,47),(0x532de09b371a96b880,47,48),(0x3115009b2f49f5a78,48,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t1956 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1956

namespace W113Vega13.C04.N1957
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1957
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1957.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,4527,0x111012000011,[.raw 2 0x3577ff5 21 0x12c0219371936193419331931192d012b01263211]⟩,⟨2,63081,0x1000102111100,[.raw 2 0x1fdf55f 21 0x19371936193419331931192d012b01263211012c02]⟩,⟨2,17437,0x210110101100,[.raw 2 0x3dd775f 6 0x13202012f02]⟩,⟨2,0x2ab3f,0x1000100111120,[.raw 2 0x1fdf55f 37 0x1cd375036503302d93101912d162b052901c824029822101d10184210620f04ba1b012c02]⟩,⟨2,27195,0x100102111100,[.raw 2 0x37df55f 15 0x1930012b0126190701360131012c06]⟩,⟨2,75333,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1350134012f06013702]⟩,⟨2,85027,0x2101001010011,[.raw 2 0x377ddf5 6 0x12f02013502]⟩,⟨2,0x357d6,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013202]⟩,⟨2,0x1cd35,0x1012010000111,[.raw 2 0x1df7fd5 10 0x12e0201370132012f06]⟩,⟨2,59321,0x1112010000111,[.raw 2 0x15f7fd5 10 0x132012f012e06013702]⟩,⟨2,48397,0x1001102111000,[.raw 2 0x1f5f57f 33 0x1e13701af364b3301c831322f0227032632220a1d0a180a141e12039019013402]⟩,⟨2,0x1a459,0x110012000111,[.raw 2 0x35f7fd5 33 0x1340201e13701af364b3301c831322f0227032632220a1d0a180a141e12039019]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1957.length) := [(4361,0,0),(7955,0,1),(7781,0,2),(8578,0,3),(8588,0,4),(8624,0,5),(8668,0,6),(8296,0,7),(8891,0,8),(8690,0,9),(8280,0,10),(8579,0,11),(8179,0,12),(4323,1,1),(8842,1,2),(8461,1,3),(7827,1,4),(8423,1,5),(8317,1,6),(8919,1,7),(8230,1,8),(8549,1,9),(8907,1,10),(8102,1,11),(8816,1,12),(4222,2,2),(8797,2,3),(8148,2,4),(8715,2,5),(8548,2,6),(8369,2,7),(8670,2,8),(8182,2,9),(8337,2,10),(8764,2,11),(7986,2,12),(4433,3,3),(8505,3,4),(8134,3,5),(8133,3,6),(9026,3,7),(7851,3,8),(8115,3,9),(8980,3,10),(8145,3,11),(9021,3,12),(24252,3,29),(0x30bbe2,3,35),(4524,4,4),(8367,4,5),(8403,4,6),(8849,4,7),(7745,4,8),(8079,4,9),(8798,4,10),(9109,4,11),(9524,4,12),(0x335f5a,4,50),(0x197ea0,4,54),(4138,5,5),(8285,5,6),(8430,5,7),(8313,5,8),(8591,5,9),(8490,5,10),(8113,5,11),(8633,5,12),(4183,6,6),(8479,6,7),(8319,6,8),(8672,6,9),(8500,6,10),(8177,6,11),(8674,6,12),(4081,7,7),(8335,7,8),(7665,7,9),(8046,7,10),(9149,7,11),(7983,7,12),(67036,7,46),(0x32a39,7,54),(4442,8,8),(9343,8,9),(8415,8,10),(7543,8,11),(8496,8,12),(4510,9,9),(7664,9,10),(8278,9,11),(7562,9,12),(3945,10,10),(9387,10,11),(8035,10,12),(3761,11,11),(8848,11,12),(0x57800,11,35),(25945,11,43),(3544,12,12),(0x32e068,12,34),(0x1c1353,12,49),(0x1c9d0,13,45),(0x3783f,13,46),(10133,13,50),(4077,14,43),(0xb96e1,15,45),(98046,15,48),(10806,16,43),(0x62b1b,16,45),(0x5faa4,17,34),(5409,17,43),(97480,17,49),(0xbf5da,18,34),(8139,18,43),(0x6b55c,18,49),(0x55fd6,22,34),(85777,22,36),(833,23,43),(3357,24,29),(57693,24,34),(69579,24,35),(47460,24,48),(0x10ecd9,24,49),(0xabb79,24,54),(10797,25,44),(13287,25,54),(0x28784,28,36),(0x22736,28,49),(4286,29,48),(0x4dfd9,29,49),(10586,31,43),(0x49f93,34,34),(0x117d9c,34,45),(0x49982,34,46),(0x13e8fd,34,49),(0x3946b,34,53),(0x181435,34,54),(0x29d1d0,34,55),(0x11e696,35,36),(13227,35,43),(0x164291,35,46),(0x4639c,35,50),(0x2273a3,36,40),(0x116111,36,44),(0xf154b,36,45),(0x14ca5f,36,46),(0x2d8667,36,50),(3461,39,43),(54253,43,45),(4208,43,51),(28944,43,53),(0x9a5d1,44,45),(0x5f9a1,44,47),(0xee5b6,45,49),(75439,45,51),(0x36f9c,46,46),(0xf5abe,46,52),(0x19928f,47,49),(0xae2b7,48,51),(0x119821,48,55),(0xde293,49,49),(0x1a797d,49,54),(0xe3db2,49,55),(0x6e41c,54,55),(0x34806,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(401,![11,-4,-6,-16,-27,6,6,-17,40,39,-13,-34,-33]),(2526,![3,7,1,40,-12,-4,-4,20,4,-6,16,-19,-10]),(46343,![4,3,-2,-3,-2,0,0,2,0,-2,2,0,1]),(690,![2,-3,-4,1,6,2,2,4,11,10,11,-40,-34]),(367,![8,-13,18,-17,-11,-12,-12,25,-21,15,28,-28,40])]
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
theorem conclusion : AffineWireTree.Solves t1957 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1957

namespace W113Vega13.C04.N1958
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t1958
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t1958.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5ac64,0x1002100111100,[.raw 2 0x1fdf55f 28 0x293347d2e01962d0b2b06260a1d321c3c180a163c1104bf15012c02]⟩,⟨2,87637,0x1000100111120,[.raw 2 0x1fdf55f 31 0x1913414332331372d082b46241e210e202c1908142410160f01ff19012c02]⟩,⟨2,74523,0x1012010000111,[.raw 2 0x1df7fd5 15 0x12e0219341930192c012b0126190b]⟩,⟨2,85371,0x1011010000211,[.raw 2 0x1d77ff5 11 0x12e021930012b01261907]⟩,⟨2,94784,0x112011000111,[.raw 2 0x35f5fd5 23 0x1930192e372c012b0c20021b021a0a180c0e3c13013402]⟩,⟨2,62162,0x110211000111,[.raw 2 0x35f5fd5 31 0x5321930192e142c012b64240a20021f0c1b02190a0e020d2807501b013402]⟩,⟨2,0x281fd,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12f02013202]⟩,⟨2,59362,0x100101111200,[.raw 2 0x37dd57f 11 0x1930012b01261907012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t1958.length) := [(1066,0,0),(915,0,1),(945,0,2),(1899,0,3),(2138,0,4),(1896,0,5),(1885,0,6),(1872,0,7),(1892,0,8),(1890,0,9),(1869,0,10),(1848,0,11),(1904,0,12),(0xe871a,0,36),(1014,1,1),(2077,1,2),(1901,1,3),(1072,1,4),(1883,1,5),(1773,1,6),(1769,1,7),(1885,1,8),(1881,1,9),(1839,1,10),(1884,1,11),(1873,1,12),(1068,2,2),(1863,2,3),(1056,2,4),(1853,2,5),(1779,2,6),(1769,2,7),(1857,2,8),(1833,2,9),(1846,2,10),(1883,2,11),(1851,2,12),(805,3,3),(1843,3,4),(1608,3,5),(1644,3,6),(1639,3,7),(1615,3,8),(1604,3,9),(1607,3,10),(1596,3,11),(1615,3,12),(0x1c0dc,3,15),(0x300e01,3,36),(0x1a2aa,3,38),(40253,3,43),(1038,4,4),(1841,4,5),(1838,4,6),(1874,4,7),(1845,4,8),(1851,4,9),(1844,4,10),(1804,4,11),(1865,4,12),(61327,4,22),(0xa23c7,4,31),(0xbcbf28,4,36),(808,5,5),(1649,5,6),(1656,5,7),(1615,5,8),(1619,5,9),(1619,5,10),(1628,5,11),(1621,5,12),(830,6,6),(1683,6,7),(1628,6,8),(1662,6,9),(1677,6,10),(1650,6,11),(1655,6,12),(21327,6,43),(829,7,7),(1650,7,8),(1658,7,9),(1649,7,10),(1642,7,11),(1648,7,12),(0x593b6,7,22),(0xe76b1,7,46),(808,8,8),(1612,8,9),(1613,8,10),(1596,8,11),(1613,8,12),(822,9,9),(1611,9,10),(1604,9,11),(1632,9,12),(832,10,10),(1641,10,11),(1597,10,12),(0x37c52,10,44),(819,11,11),(1610,11,12),(0x1154d2,11,49),(813,12,12),(1322,12,43),(0x284dc3,12,45),(0x3efdd,12,49),(0x36538,13,35),(0x118580,15,35),(0x599e3,15,49),(0x30a72,15,51),(0x30ebc,16,35),(354,17,49),(90327,18,35),(94383,18,49),(0x1c801,19,35),(58369,19,49),(4870,21,43),(0x6b7d0,22,49),(1769,23,32),(0x7f7b7,23,35),(7369,23,40),(295,23,43),(68912,23,52),(0x66c4a,24,50),(0x11fa7e,24,52),(0x32780,25,52),(0x44479,26,35),(0x1d2e2,26,36),(0x43404,26,52),(0x29770,27,35),(2439,27,52),(0xfe5fc,28,35),(0x3cd7e,28,36),(0x1e394,28,49),(7517,29,35),(0x3bfb1,30,35),(4312,31,43),(0x2d379,31,52),(57477,32,48),(0x8f110,32,50),(0x7f9fe,32,52),(0x50ccd,33,52),(0x67e4f,34,36),(0x22890a,34,44),(0x231f1c,34,46),(0x14d56e,35,44),(0x4ab5ea,36,40),(9639,36,43),(0x7bcf2,36,44),(0x3523b,36,48),(0x64ee51,36,50),(7556,38,45),(4891,39,43),(34920,39,45),(0x42569,40,40),(0xe7746,40,52),(0x21e16,43,45),(59326,43,50),(41533,43,51),(0x1fcc8,44,44),(0x713f8,45,45),(0xd4a9a,45,46),(0x15dec0,45,49),(0x29db46,45,50),(0xce371,46,50),(0x2a6ca,47,51),(0xca9a8,47,52),(0x4f36a,48,51),(0xc6333,48,52),(0xc120e,50,50),(0x18a44,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(32018,![1,0,-1,0,3,0,0,2,0,0,2,-4,-4]),(44213,![4,-3,-4,0,2,0,-1,3,0,0,2,4,3])]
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
theorem conclusion : AffineWireTree.Solves t1958 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N1958

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve1958 : AffineWireTree.Solves t1958 goal := N1958.conclusion
theorem solve1957 : AffineWireTree.Solves t1957 goal := N1957.conclusion
theorem solve1956 : AffineWireTree.Solves t1956 goal := N1956.conclusion
theorem solve1955 : AffineWireTree.Solves t1955 goal := AffineWireTree.combine t1955 l1955 goal solve1956 solve1957
theorem solve1954 : AffineWireTree.Solves t1954 goal := N1954.conclusion
theorem solve1953 : AffineWireTree.Solves t1953 goal := N1953.conclusion
theorem solve1952 : AffineWireTree.Solves t1952 goal := N1952.conclusion
theorem solve1951 : AffineWireTree.Solves t1951 goal := N1951.conclusion
theorem solve1950 : AffineWireTree.Solves t1950 goal := AffineWireTree.combine t1950 l1950 goal solve1951 solve1952
theorem solve1949 : AffineWireTree.Solves t1949 goal := AffineWireTree.combine t1949 l1949 goal solve1950 solve1953
theorem solve1948 : AffineWireTree.Solves t1948 goal := AffineWireTree.combine t1948 l1948 goal solve1949 solve1954
theorem solve1947 : AffineWireTree.Solves t1947 goal := AffineWireTree.combine t1947 l1947 goal solve1948 solve1955
theorem solve1946 : AffineWireTree.Solves t1946 goal := N1946.conclusion
theorem solve1945 : AffineWireTree.Solves t1945 goal := N1945.conclusion
theorem solve1944 : AffineWireTree.Solves t1944 goal := AffineWireTree.combine t1944 l1944 goal solve1945 solve1946
theorem solve1943 : AffineWireTree.Solves t1943 goal := N1943.conclusion
theorem solve1942 : AffineWireTree.Solves t1942 goal := AffineWireTree.combine t1942 l1942 goal solve1943 solve1944
theorem solve1941 : AffineWireTree.Solves t1941 goal := N1941.conclusion
theorem solve1940 : AffineWireTree.Solves t1940 goal := AffineWireTree.combine t1940 l1940 goal solve1941 solve1942
theorem solve1939 : AffineWireTree.Solves t1939 goal := N1939.conclusion
theorem solve1938 : AffineWireTree.Solves t1938 goal := AffineWireTree.combine t1938 l1938 goal solve1939 solve1940
theorem solve1937 : AffineWireTree.Solves t1937 goal := N1937.conclusion
theorem solve1936 : AffineWireTree.Solves t1936 goal := N1936.conclusion
theorem solve1935 : AffineWireTree.Solves t1935 goal := AffineWireTree.combine t1935 l1935 goal solve1936 solve1937
theorem solve1934 : AffineWireTree.Solves t1934 goal := N1934.conclusion
theorem solve1933 : AffineWireTree.Solves t1933 goal := AffineWireTree.combine t1933 l1933 goal solve1934 solve1935
theorem solve1932 : AffineWireTree.Solves t1932 goal := AffineWireTree.combine t1932 l1932 goal solve1933 solve1938
theorem solve1931 : AffineWireTree.Solves t1931 goal := AffineWireTree.combine t1931 l1931 goal solve1932 solve1947
theorem solve1930 : AffineWireTree.Solves t1930 goal := AffineWireTree.combine t1930 l1930 goal solve1931 solve1958
theorem solve1929 : AffineWireTree.Solves t1929 goal := N1929.conclusion
theorem solve1928 : AffineWireTree.Solves t1928 goal := N1928.conclusion
theorem solve1927 : AffineWireTree.Solves t1927 goal := AffineWireTree.combine t1927 l1927 goal solve1928 solve1929
theorem solve1926 : AffineWireTree.Solves t1926 goal := N1926.conclusion
theorem solve1925 : AffineWireTree.Solves t1925 goal := AffineWireTree.combine t1925 l1925 goal solve1926 solve1927
theorem solve1924 : AffineWireTree.Solves t1924 goal := N1924.conclusion
theorem solve1923 : AffineWireTree.Solves t1923 goal := N1923.conclusion
theorem solve1922 : AffineWireTree.Solves t1922 goal := N1922.conclusion
theorem solve1921 : AffineWireTree.Solves t1921 goal := AffineWireTree.combine t1921 l1921 goal solve1922 solve1923
theorem solve1920 : AffineWireTree.Solves t1920 goal := AffineWireTree.combine t1920 l1920 goal solve1921 solve1924
theorem solve1919 : AffineWireTree.Solves t1919 goal := AffineWireTree.combine t1919 l1919 goal solve1920 solve1925
theorem solve1918 : AffineWireTree.Solves t1918 goal := N1918.conclusion
theorem solve1917 : AffineWireTree.Solves t1917 goal := N1917.conclusion
theorem solve1916 : AffineWireTree.Solves t1916 goal := AffineWireTree.combine t1916 l1916 goal solve1917 solve1918
theorem solve1915 : AffineWireTree.Solves t1915 goal := AffineWireTree.combine t1915 l1915 goal solve1916 solve1919
theorem solve1914 : AffineWireTree.Solves t1914 goal := AffineWireTree.combine t1914 l1914 goal solve1915 solve1930
theorem solve1913 : AffineWireTree.Solves t1913 goal := N1913.conclusion
theorem solve1912 : AffineWireTree.Solves t1912 goal := N1912.conclusion
theorem solve1911 : AffineWireTree.Solves t1911 goal := AffineWireTree.combine t1911 l1911 goal solve1912 solve1913
theorem solve1910 : AffineWireTree.Solves t1910 goal := N1910.conclusion
theorem solve1909 : AffineWireTree.Solves t1909 goal := AffineWireTree.combine t1909 l1909 goal solve1910 solve1911
theorem solve1908 : AffineWireTree.Solves t1908 goal := N1908.conclusion
theorem solve1907 : AffineWireTree.Solves t1907 goal := N1907.conclusion
theorem solve1906 : AffineWireTree.Solves t1906 goal := N1906.conclusion
theorem solve1905 : AffineWireTree.Solves t1905 goal := AffineWireTree.combine t1905 l1905 goal solve1906 solve1907
theorem solve1904 : AffineWireTree.Solves t1904 goal := AffineWireTree.combine t1904 l1904 goal solve1905 solve1908
theorem solve1903 : AffineWireTree.Solves t1903 goal := N1903.conclusion
theorem solve1902 : AffineWireTree.Solves t1902 goal := AffineWireTree.combine t1902 l1902 goal solve1903 solve1904
theorem solve1901 : AffineWireTree.Solves t1901 goal := AffineWireTree.combine t1901 l1901 goal solve1902 solve1909
theorem solve1900 : AffineWireTree.Solves t1900 goal := N1900.conclusion
theorem solve1899 : AffineWireTree.Solves t1899 goal := AffineWireTree.combine t1899 l1899 goal solve1900 solve1901
theorem solve1898 : AffineWireTree.Solves t1898 goal := N1898.conclusion
theorem solve1897 : AffineWireTree.Solves t1897 goal := N1897.conclusion
theorem solve1896 : AffineWireTree.Solves t1896 goal := N1896.conclusion
theorem solve1895 : AffineWireTree.Solves t1895 goal := N1895.conclusion
theorem solve1894 : AffineWireTree.Solves t1894 goal := N1894.conclusion
theorem solve1893 : AffineWireTree.Solves t1893 goal := AffineWireTree.combine t1893 l1893 goal solve1894 solve1895
theorem solve1892 : AffineWireTree.Solves t1892 goal := AffineWireTree.combine t1892 l1892 goal solve1893 solve1896
theorem solve1891 : AffineWireTree.Solves t1891 goal := AffineWireTree.combine t1891 l1891 goal solve1892 solve1897
theorem solve1890 : AffineWireTree.Solves t1890 goal := N1890.conclusion
theorem solve1889 : AffineWireTree.Solves t1889 goal := AffineWireTree.combine t1889 l1889 goal solve1890 solve1891
theorem solve1888 : AffineWireTree.Solves t1888 goal := AffineWireTree.combine t1888 l1888 goal solve1889 solve1898
theorem solve1887 : AffineWireTree.Solves t1887 goal := N1887.conclusion
theorem solve1886 : AffineWireTree.Solves t1886 goal := N1886.conclusion
theorem solve1885 : AffineWireTree.Solves t1885 goal := AffineWireTree.combine t1885 l1885 goal solve1886 solve1887
theorem solve1884 : AffineWireTree.Solves t1884 goal := N1884.conclusion
theorem solve1883 : AffineWireTree.Solves t1883 goal := AffineWireTree.combine t1883 l1883 goal solve1884 solve1885
theorem solve1882 : AffineWireTree.Solves t1882 goal := N1882.conclusion
theorem solve1881 : AffineWireTree.Solves t1881 goal := N1881.conclusion
theorem solve1880 : AffineWireTree.Solves t1880 goal := N1880.conclusion
theorem solve1879 : AffineWireTree.Solves t1879 goal := AffineWireTree.combine t1879 l1879 goal solve1880 solve1881
theorem solve1878 : AffineWireTree.Solves t1878 goal := N1878.conclusion
theorem solve1877 : AffineWireTree.Solves t1877 goal := AffineWireTree.combine t1877 l1877 goal solve1878 solve1879
theorem solve1876 : AffineWireTree.Solves t1876 goal := AffineWireTree.combine t1876 l1876 goal solve1877 solve1882
theorem solve1875 : AffineWireTree.Solves t1875 goal := AffineWireTree.combine t1875 l1875 goal solve1876 solve1883
theorem solve1874 : AffineWireTree.Solves t1874 goal := AffineWireTree.combine t1874 l1874 goal solve1875 solve1888
theorem solve1873 : AffineWireTree.Solves t1873 goal := AffineWireTree.combine t1873 l1873 goal solve1874 solve1899
theorem solve1872 : AffineWireTree.Solves t1872 goal := AffineWireTree.combine t1872 l1872 goal solve1873 solve1914
end W113Vega13.C04

namespace W113Vega13.PhysicalCase
open scoped BigOperators
open AffineClosure QuadraticCertificate CanonicalCaseTable C04 FlatVega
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro w cut hpos hneg h1 h2 low0 low3 low4 hn hmass hp h10 h30 h43 hP hD hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hD
  have hw : Admissible w := ⟨hn, hmass, hp, h10, h30, h43, hP, hQ', hI⟩
  have fixed : chosen w = OuterForms.bits 4 := by
    funext j
    fin_cases j
    · change decide (11 / 50 ≤ pairMass w 0) = false
      rw [pair0]
      exact decide_eq_false (not_le.mpr low0)
    · change decide (11 / 50 ≤ pairMass w 1) = false
      rw [pair1]
      exact decide_eq_false (not_le.mpr h1)
    · change decide (11 / 50 ≤ pairMass w 2) = true
      rw [pair2]
      exact decide_eq_true h2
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
    have v0 : Valid t0 x := CanonicalCaseTable.valid 4 true w hw hc
    have e0 : evalLinear l0 x = signedMass w 4412 := eval_mask w 4412 l0 (by decide +kernel)
    have v1792 : Valid t1792 x := by
      refine push_valid 38 t0 ⟨negLinear l0, true⟩ x v0 ?_
      change 0 < evalLinear (negLinear l0) x
      rw [evalLinear_neg, e0]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e1792 : evalLinear l1792 x = signedMass w 4413 := eval_mask w 4413 l1792 (by decide +kernel)
    have v1793 : Valid t1793 x := by
      refine push_valid 38 t1792 ⟨l1792, false⟩ x v1792 ?_
      change 0 ≤ evalLinear l1792 x
      rw [e1792]
      exact hpos 4413 (by decide)
    have e1793 : evalLinear l1793 x = signedMass w 5767 := eval_mask w 5767 l1793 (by decide +kernel)
    have v1794 : Valid t1794 x := by
      refine push_valid 38 t1793 ⟨l1793, false⟩ x v1793 ?_
      change 0 ≤ evalLinear l1793 x
      rw [e1793]
      exact hpos 5767 (by decide)
    have e1794 : evalLinear l1794 x = signedMass w 6739 := eval_mask w 6739 l1794 (by decide +kernel)
    have v1795 : Valid t1795 x := by
      refine push_valid 38 t1794 ⟨l1794, false⟩ x v1794 ?_
      change 0 ≤ evalLinear l1794 x
      rw [e1794]
      exact hpos 6739 (by decide)
    have e1795 : evalLinear l1795 x = signedMass w 5766 := eval_mask w 5766 l1795 (by decide +kernel)
    have v1871 : Valid t1871 x := by
      refine push_valid 38 t1795 ⟨negLinear l1795, true⟩ x v1795 ?_
      change 0 < evalLinear (negLinear l1795) x
      rw [evalLinear_neg, e1795]
      exact neg_pos.mpr (hneg 5766 (by decide))
    have e1871 : evalLinear l1871 x = signedMass w 4699 := eval_mask w 4699 l1871 (by decide +kernel)
    have v1872 : Valid t1872 x := by
      refine push_valid 38 t1871 ⟨l1871, false⟩ x v1871 ?_
      change 0 ≤ evalLinear l1871 x
      rw [e1871]
      exact hpos 4699 (by decide)
    exact solve1872 x (fun j => hw.nonneg _) (weights_mass w hw) v1872
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := W113Vega13.PhysicalCase.solution
