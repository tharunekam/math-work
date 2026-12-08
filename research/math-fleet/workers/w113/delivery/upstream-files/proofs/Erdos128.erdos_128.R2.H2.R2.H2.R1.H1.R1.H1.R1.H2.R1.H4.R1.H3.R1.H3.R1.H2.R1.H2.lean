import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
def t2281 := AffineClosure.negative t1793 l1793
def l2281 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,1,-1,1]
def t2282 := AffineClosure.positive t2281 l2281
def l2282 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2283 := AffineClosure.positive t2282 l2282
def l2283 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2325 := AffineClosure.negative t2283 l2283
def l2325 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2326 := AffineClosure.positive t2325 l2325
def l2326 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2398 := AffineClosure.negative t2326 l2326
def l2398 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2399 := AffineClosure.positive t2398 l2398
def l2399 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2400 := AffineClosure.positive t2399 l2399
def l2400 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t2401 := AffineClosure.positive t2400 l2400
def l2401 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t2402 := AffineClosure.positive t2401 l2401
def t2403 := AffineClosure.negative t2401 l2401
def t2404 := AffineClosure.negative t2400 l2400
def l2404 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t2405 := AffineClosure.positive t2404 l2404
def t2406 := AffineClosure.negative t2404 l2404
def l2406 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,-1,1,1]
def t2407 := AffineClosure.positive t2406 l2406
def l2407 : Linear 13 := ![1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t2408 := AffineClosure.positive t2407 l2407
def l2408 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,-1]
def t2409 := AffineClosure.positive t2408 l2408
def l2409 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t2410 := AffineClosure.positive t2409 l2409
def t2411 := AffineClosure.negative t2409 l2409
def l2411 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2412 := AffineClosure.positive t2411 l2411
def t2413 := AffineClosure.negative t2411 l2411
def t2414 := AffineClosure.negative t2408 l2408
def t2415 := AffineClosure.negative t2407 l2407
def t2416 := AffineClosure.negative t2406 l2406
def t2417 := AffineClosure.negative t2399 l2399
def t2418 := AffineClosure.negative t2398 l2398
def l2418 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,1]
def t2419 := AffineClosure.positive t2418 l2418
def l2419 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,-1]
def t2420 := AffineClosure.positive t2419 l2419
def l2420 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t2421 := AffineClosure.positive t2420 l2420
def l2421 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t2422 := AffineClosure.positive t2421 l2421
def t2423 := AffineClosure.negative t2421 l2421
def t2424 := AffineClosure.negative t2420 l2420
def l2424 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2425 := AffineClosure.positive t2424 l2424
def l2425 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2426 := AffineClosure.positive t2425 l2425
def t2427 := AffineClosure.negative t2425 l2425
def t2428 := AffineClosure.negative t2424 l2424
def t2429 := AffineClosure.negative t2419 l2419
def l2429 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,-1,1,1]
def t2430 := AffineClosure.positive t2429 l2429
def l2430 : Linear 13 := ![1,-1,-1,1,1,-1,1,1,1,-1,1,1,-1]
def t2431 := AffineClosure.positive t2430 l2430
def l2431 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2432 := AffineClosure.positive t2431 l2431
def t2433 := AffineClosure.negative t2431 l2431
def l2433 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t2434 := AffineClosure.positive t2433 l2433
def t2435 := AffineClosure.negative t2433 l2433
def l2435 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2436 := AffineClosure.positive t2435 l2435
def t2437 := AffineClosure.negative t2435 l2435
def l2437 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t2438 := AffineClosure.positive t2437 l2437
def l2438 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t2439 := AffineClosure.positive t2438 l2438
def t2440 := AffineClosure.negative t2438 l2438
def l2440 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1]
def t2441 := AffineClosure.positive t2440 l2440
def t2442 := AffineClosure.negative t2440 l2440
def t2443 := AffineClosure.negative t2437 l2437
def l2443 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,1,-1,1,1,-1]
def t2444 := AffineClosure.positive t2443 l2443
def t2445 := AffineClosure.negative t2443 l2443
def l2445 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2446 := AffineClosure.positive t2445 l2445
def t2447 := AffineClosure.negative t2445 l2445
def t2448 := AffineClosure.negative t2430 l2430
def t2449 := AffineClosure.negative t2429 l2429
def l2449 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t2450 := AffineClosure.positive t2449 l2449
def t2451 := AffineClosure.negative t2449 l2449
def l2451 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2452 := AffineClosure.positive t2451 l2451
def t2453 := AffineClosure.negative t2451 l2451
def l2453 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t2454 := AffineClosure.positive t2453 l2453
def t2455 := AffineClosure.negative t2453 l2453
def l2455 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2456 := AffineClosure.positive t2455 l2455
def t2457 := AffineClosure.negative t2455 l2455
def t2458 := AffineClosure.negative t2418 l2418
def l2458 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t2459 := AffineClosure.positive t2458 l2458
def t2460 := AffineClosure.negative t2458 l2458
end W113Vega13.C04

namespace W113Vega13.C04.N2402
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2402.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x6963f,0x200100111100,[.raw 2 0x3fdf55f 8 0x13702012c020c04]⟩,⟨2,0x3fbdb,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907012c02]⟩,⟨2,58484,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x136022d372d2c022b50230e1d041c121902131012020d5a15]⟩,⟨2,59227,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,44491,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04013202]⟩,⟨2,40892,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13002012e02]⟩,⟨2,23672,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1320222020c06013302]⟩,⟨2,80472,0x101001210011,[.raw 2 0x377ddf5 25 0x2d372d2c022b50230e1d041c121902131012020d5a15013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2402.length) := [(20571,0,0),(39893,0,1),(40272,0,2),(40146,0,3),(39833,0,4),(40073,0,5),(39616,0,6),(39800,0,7),(40159,0,8),(39604,0,9),(40190,0,10),(40830,0,11),(39780,0,12),(20328,1,1),(39389,1,2),(40253,1,3),(40778,1,4),(39978,1,5),(39957,1,6),(40247,1,7),(39898,1,8),(39767,1,9),(40043,1,10),(39971,1,11),(39973,1,12),(20342,2,2),(39892,2,3),(39453,2,4),(40153,2,5),(40148,2,6),(39648,2,7),(40250,2,8),(40139,2,9),(39914,2,10),(40390,2,11),(40068,2,12),(20164,3,3),(40251,3,4),(39813,3,5),(40174,3,6),(39992,3,7),(39798,3,8),(40075,3,9),(39714,3,10),(40324,3,11),(40178,3,12),(20364,4,4),(39900,4,5),(39903,4,6),(40323,4,7),(39844,4,8),(39827,4,9),(40057,4,10),(39815,4,11),(39953,4,12),(0xdeeb4,4,36),(0x3ea379,4,44),(0x384647,4,52),(20081,5,5),(39824,5,6),(40137,5,7),(40221,5,8),(39931,5,9),(40377,5,10),(39849,5,11),(39829,5,12),(20313,6,6),(39920,6,7),(39723,6,8),(40551,6,9),(39484,6,10),(40044,6,11),(40492,6,12),(20164,7,7),(40074,7,8),(39977,7,9),(40318,7,10),(39636,7,11),(39970,7,12),(20151,8,8),(39905,8,9),(40401,8,10),(39873,8,11),(39794,8,12),(20256,9,9),(39696,9,10),(39906,9,11),(40399,9,12),(20398,10,10),(39666,10,11),(39624,10,12),(0x43a24,10,36),(0x4696e,10,48),(0x92ed7,10,55),(20460,11,11),(40092,11,12),(20189,12,12),(0x1b2f59,12,45),(0x77151a,12,48),(0x1f9570,12,51),(0x22740c,12,55),(0xa28ba,13,36),(0x1a430f,13,46),(0x957c3,13,48),(27138,14,46),(26157,17,43),(13402,17,46),(0x6160a,18,45),(6214,21,43),(4498,22,43),(6123,24,43),(0x2c7f7,24,46),(0x2d556,24,52),(0x5f561,24,54),(0x43929,25,46),(0x7394c,25,52),(0x30039,26,52),(27447,29,36),(0x34a94,29,46),(20265,30,43),(15717,31,43),(7444,32,43),(36069,33,44),(0x45d9d,34,35),(0x31bc37,34,36),(49228,34,47),(0x10322d,34,48),(0x8a376,35,35),(54580,35,47),(32891,35,48),(0x1aca23,35,49),(0x47d2d,35,51),(0xf8856,35,55),(0x412ee,36,36),(0x1fd0b0,36,44),(0x12cf62,36,48),(0xaab3a,36,49),(0x19449,38,46),(64937,40,43),(0x253bc,43,45),(81847,43,46),(96986,43,51),(6021,43,54),(0x2a60b,43,55),(0x2a82bf,44,45),(0x155622,44,48),(0x1695d4,44,50),(0x504c5a,44,51),(0x207fe,44,53),(0x4511d0,44,55),(0x3c4e01,45,46),(0x87ba3,45,52),(0x2dd4fa,45,54),(0x195956,46,46),(0x1a27c1,46,51),(0x1626d9,46,53),(0x235c98,46,55),(0x1d734,47,49),(0x8ca71,47,54),(0x28cde,48,48),(0x90de1,48,54),(0x31d59,50,52),(0x1c1b83,50,54),(0x36d41a,51,52),(0x52a5ba,51,54),(0x1cdc5d,52,53),(0x3c919e,52,55),(0xf51a1,53,54),(0x7ac86,54,54),(0x47d32b,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(551,![19,-37,40,4,-40,-8,23,-28,-5,20,-30,36,18]),(16003,![4,-1,1,-1,-1,2,-3,0,2,-3,3,1,-3]),(273,![40,-13,15,-12,-14,15,-33,-4,22,-26,30,13,-26]),(121,![34,28,-16,29,26,-16,-6,-8,-17,-19,-21,40,0])]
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
theorem conclusion : AffineWireTree.Solves t2402 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2402

namespace W113Vega13.C04.N2403
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2403
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2403.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x73954,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907012c02]⟩,⟨2,0x3701c,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021934012b01261907]⟩,⟨2,29908,0x1011012000011,[.raw 2 0x1d77ff5 28 0x1370246324b2e032b1e20021b021a1a1802171c120211020f019617]⟩,⟨2,0x29eb7,0x100102111100,[.raw 2 0x37df55f 28 0x46324b2e032b1e20021b021a1a1802171c120211020f019617013702]⟩,⟨2,80148,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13002012e02]⟩,⟨2,2580,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,16925,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2403.length) := [(5704,0,0),(10901,0,1),(10498,0,2),(10899,0,3),(11295,0,4),(10597,0,5),(11791,0,6),(10077,0,7),(10177,0,8),(11282,0,9),(10300,0,10),(10734,0,11),(11705,0,12),(46726,0,43),(0x1d4fd,0,47),(6524,1,1),(9839,1,2),(10768,1,3),(12204,1,4),(9898,1,5),(11426,1,6),(10206,1,7),(10174,1,8),(10753,1,9),(9709,1,10),(10269,1,11),(11746,1,12),(6594,2,2),(10787,2,3),(9311,2,4),(11609,2,5),(10179,2,6),(11019,2,7),(11408,2,8),(10509,2,9),(11716,2,10),(11338,2,11),(9487,2,12),(5448,3,3),(10904,3,4),(10888,3,5),(10904,3,6),(10950,3,7),(10907,3,8),(10950,3,9),(10927,3,10),(10873,3,11),(10982,3,12),(11779,3,38),(22321,3,43),(6001,4,4),(9956,4,5),(11980,4,6),(9976,4,7),(10014,4,8),(11315,4,9),(9487,4,10),(10495,4,11),(12598,4,12),(0x195cd5,4,52),(5738,5,5),(10157,5,6),(11642,5,7),(11594,5,8),(10748,5,9),(11732,5,10),(11315,5,11),(10071,5,12),(6276,6,6),(9290,6,7),(9417,6,8),(11461,6,9),(9706,6,10),(10339,6,11),(12342,6,12),(6316,7,7),(12363,7,8),(10464,7,9),(12073,7,10),(11439,7,11),(9718,7,12),(0x102ece,7,52),(6075,8,8),(10457,8,9),(12055,8,10),(11287,8,11),(9598,8,12),(5568,9,9),(10642,9,10),(10716,9,11),(11338,9,12),(5970,10,10),(11598,10,11),(9831,10,12),(0x49bf9b,10,34),(0x40e1f,10,49),(5505,11,11),(10145,11,12),(6834,11,43),(0x31fbcb,11,45),(0xf0c33,11,46),(0x323d52,11,48),(6136,12,12),(0x50573b,12,35),(0x1fb9b1,12,45),(0x30350e,12,48),(0x24d9b,13,48),(26346,14,48),(8224,14,54),(0x83b94,15,35),(0xdbcdf,15,46),(94271,16,45),(0x8c51a,17,46),(70618,18,43),(0x4315d,20,46),(41810,22,46),(0x1b176,24,43),(0xf78ab,24,46),(0x240831,24,52),(0x1e29fc,24,54),(0x2d568,26,52),(60356,27,46),(33283,28,43),(0x126331,28,46),(0x2bad1,29,36),(0x7d0a2,29,45),(99816,29,48),(21229,31,43),(45882,32,43),(0x9b788,32,46),(0x2ae2f,32,48),(0xc6ff2,32,52),(0x3fcd2,32,54),(0x2bb819,34,35),(0x18877,34,43),(0x5a2eb4,34,44),(0x100415,34,51),(0xa93a0,34,52),(0xa3b36,34,53),(0x3a8677,34,55),(0x32f102,35,36),(0xfdbbb,35,48),(0x9b11d,35,54),(0x43a9ab,36,44),(0x367e44,36,47),(26835,36,51),(0x35cf9,36,53),(31413,38,54),(8669,43,43),(0x272d8,43,45),(68476,43,46),(0x31794,43,54),(0x2b394c,44,45),(0x210db0,44,47),(0xb30b6,44,49),(0x11c3ef,44,51),(0x43018e,45,46),(0xbbd58,45,48),(0x405a21,45,52),(0x44acff,45,54),(0x18be7e,46,47),(0x10e0e8,47,48),(0xcf019,47,50),(0xbf045,47,55),(0x1c0ce,49,53),(0xa82b2,50,52),(0x70548,51,52),(0x1b1622,51,55),(0xa4c87,52,53),(0x1e49f1,53,54),(0x6e8c3,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(183,![0,17,-16,0,40,-3,-13,18,0,-13,19,-22,-24]),(7729,![1,-1,1,0,-3,1,-1,1,3,1,1,-1,-4]),(1178,![17,-40,40,0,-30,8,29,-36,-19,15,-7,11,10]),(751,![18,32,-32,0,38,-25,38,-35,-34,11,-35,-17,40])]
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
theorem conclusion : AffineWireTree.Solves t2403 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2403

namespace W113Vega13.C04.N2405
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2405.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2643a,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907012c02]⟩,⟨2,0x25ee6,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,21360,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021934012b01261907]⟩,⟨2,75933,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,52704,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x22c5e,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩,⟨2,42366,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13002012e02]⟩,⟨2,0x31f15,0x101001020011,[.raw 2 0x377dff5 21 0x13602053705320f2f052c0a2402190418040f1411]⟩,⟨2,84892,0x101001010021,[.raw 2 0x377ddfd 27 0x136022837282f012b502408190618021708150a142010020f7d17]⟩,⟨2,63655,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2405.length) := [(17518,0,0),(34798,0,1),(34555,0,2),(34896,0,3),(35107,0,4),(34844,0,5),(34571,0,6),(34724,0,7),(34846,0,8),(34847,0,9),(34872,0,10),(34802,0,11),(34714,0,12),(17317,1,1),(34983,1,2),(33890,1,3),(34045,1,4),(35324,1,5),(35281,1,6),(35106,1,7),(35553,1,8),(35548,1,9),(35384,1,10),(34564,1,11),(34522,1,12),(17409,2,2),(35063,2,3),(34026,2,4),(34823,2,5),(35133,2,6),(35329,2,7),(34887,2,8),(34873,2,9),(35027,2,10),(35599,2,11),(35391,2,12),(17112,3,3),(34747,3,4),(35248,3,5),(35096,3,6),(35404,3,7),(35280,3,8),(35276,3,9),(34836,3,10),(33888,3,11),(34404,3,12),(0xa5fc6,3,45),(17734,4,4),(35087,4,5),(35066,4,6),(34601,4,7),(35062,4,8),(35047,4,9),(35049,4,10),(34747,4,11),(34809,4,12),(17288,5,5),(34448,5,6),(34530,5,7),(34482,5,8),(34472,5,9),(34622,5,10),(35062,5,11),(34900,5,12),(17425,6,6),(34422,6,7),(34367,6,8),(34384,6,9),(34531,6,10),(34963,6,11),(35036,6,12),(17675,7,7),(34474,7,8),(34454,7,9),(34440,7,10),(34904,7,11),(35056,7,12),(17185,8,8),(34375,8,9),(34615,8,10),(35135,8,11),(34890,8,12),(17220,9,9),(34616,9,10),(35138,9,11),(34892,9,12),(0x41f6f,9,55),(17371,10,10),(34778,10,11),(34598,10,12),(16861,11,11),(34144,11,12),(0x29f39,11,36),(0x6dfe5,11,47),(0xb59df,11,55),(0x286d5a,12,12),(0x102aec,12,35),(0x1fa548,12,45),(0x10a17c,12,46),(0x2704a8,12,54),(0x3d5f8,15,45),(0x8cda9,16,45),(0x381e7,18,36),(5457,18,43),(0x51165,18,47),(96924,24,34),(0xcd342,24,36),(2926,24,42),(3752,24,43),(98284,24,45),(0x34faa,24,47),(0x3568e,24,52),(0x3415f,24,55),(0x50afa,25,52),(0x63849,27,36),(946,27,43),(0x196b1,27,47),(0x73a3e,28,36),(0x4bd2f,29,34),(0x2efb5,29,35),(0x2789e,29,52),(0x546a5,29,55),(6550,31,43),(0x221e6,32,36),(85297,32,47),(0x1d588,32,51),(62174,34,34),(28882,34,42),(7893,34,43),(0x6aab1,34,47),(0xe0fea,34,52),(0xe59d0,34,55),(0x6ae6d,35,48),(0x9e2c5,35,49),(0x5754a,35,54),(0x22fad1,36,44),(0x156392,36,46),(0x14f6db,36,50),(0xa6315,36,53),(0x236d58,36,54),(0x1cdb8,37,55),(1904,39,43),(11712,39,55),(1963,42,43),(14560,42,46),(1602,43,43),(3315,43,44),(24558,43,46),(49447,43,52),(19250,43,55),(0xa3e11,44,55),(0x33d11,45,47),(0x4bdd9,45,48),(0xad77c,45,52),(0x8d15b,46,46),(0xcdde8,46,47),(0x57fb2,46,51),(0x6c3a4,46,54),(0x2867a,46,55),(0x1f2bc,47,52),(0xaa8fe,50,52),(0x2d123,51,51),(0x140e75,51,52),(0x3f0f0,52,54),(0xcd19d,52,55),(0x123260,54,54),(71061,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(461,![1,-27,16,-40,-8,18,15,12,22,22,6,-40,-23]),(19367,![0,1,2,2,-4,1,1,-3,1,1,-1,1,-2]),(383,![10,19,-17,-19,20,1,-3,-40,3,5,14,-1,-18]),(733,![20,11,-8,8,-12,7,-40,19,10,8,7,0,-18])]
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
theorem conclusion : AffineWireTree.Solves t2405 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2405

namespace W113Vega13.C04.N2410
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2410
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2410.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3981ab04cbd6718466,0x1200100111100,[.raw 2 0x1fdf55f 8 0x137020304012c02]⟩,⟨2,0x77f0b5cdaae959efea,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907012c02]⟩,⟨2,0x20bd452eb2cba83c96,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021934012b01261907]⟩,⟨2,0x168037a7549b17096b0,0x1000100111120,[.raw 2 0x1fdf55f 36 0x1913b3c3401913101aa2f01912e3c2d0f2b22210a1a18190a170a135c1003cc1b012c02]⟩,⟨2,0x19dd790b6b7652a79cc,0x101001020011,[.raw 2 0x377dff5 8 0x13602012f020704]⟩,⟨2,0xaac7339cdc0c6d4888,0x101001010021,[.raw 2 0x377ddfd 21 0x1360219311930192f192c012b0127642432233211]⟩,⟨2,0x72bb997e6dbd8bad0a,0x200101111000,[.raw 2 0x3fdd57f 10 0x12e0201370130012c06]⟩,⟨2,0xc890a28603e29c9af6,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,0x133704e31212273a96c,0x1011010200111,[.raw 2 0x1d77fd5 30 0x6439192f7d2c042b02290226192532220a1846160a150a0d01e119012e02]⟩,⟨2,0xc95d18cf5c4a3e804,0x1011010201110,[.raw 2 0x1d77f57 23 0x19311930192f192c012b01273223320f0139012e012c06]⟩,⟨2,0x2d96967d11f2bb825e,0x2101111000,[.raw 2 0x3fdd57f 10 0x1330201370130012c06]⟩,⟨2,0x4637ff8d04a4d9046e,0x100101210001,[.raw 2 0x37dddfd 23 0x139012e012c0619311930192f192c012b01273223320f]⟩,⟨2,0xbbbe7f0da3fd353808,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,0x5b2f73acab296cb57c,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202013102]⟩,⟨2,0xae280986462b6326bc,0x1001001010021,[.raw 2 0x1f7ddfd 25 0x13b020f330531142c012b2822081f021e021c0810080f2d15]⟩,⟨2,0x18337e5d466afb6c74,0x1100100110200,[.raw 2 0x17df5ff 10 0x1370201330132013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2410.length) := [(0x1a9b17a9588234f0c8c,7,47),(0x59385f246653cdc066,12,45),(0x22445b388b85ef4664a,13,48),(0x31e25de1adeeac99ff6,13,57),(0x13fc6a6ef1cb1641764,13,59),(0xcf14e701551b357fc2,15,45),(0x1a3fa95d689200ef5c8,15,48),(0xca1e74004d64c00fc6,15,59),(0x2f6342d79df620d3eda,16,45),(0x52709a0c5a97d52fd6,16,48),(0xc5919d71e09bc43b68,16,59),(0x32d57601983b002ce54,18,35),(0x76c314d14523c5d0ef0,18,36),(0x2a65dfebbc656714ca,18,46),(0x3b66162e88d042e8b94,18,48),(0x1508c0eba7dc5c4038a,18,59),(0x51547e235a0427c4500,22,34),(0x1bf74faa3b49d211c24,22,36),(0x4c5958e0334b3f997e,22,43),(0xc8e104eeca33bd60fa,23,47),(0xde0ca0b64a8b2042c6,23,48),(0x13db76268a2a6370d84,23,49),(0x1fd10cd215d707c2cf4,24,36),(0x14e581c62b972ff6020,24,57),(0x39fef4966b6a16eed90,26,36),(0x37efa1554f0029369c,26,52),(0x602e377be3fa0e5d8a8,27,36),(0x8c7e286fee5aae9f818,28,36),(0x5e1f029d14e6d2edfe,28,48),(0x11b0f4b02bcb9f3ff2c,28,59),(0x2bdc0df307d9cce13a0,29,35),(0x1d6c21c265b286d0410,31,34),(0x79cc065ee07984f0d0,31,59),(0xb4feb1f5c0c9a2dbc8,33,59),(0x1463773e3f9250d7ccc,34,44),(0x9232b4e4edb891f76f2,34,52),(0x647f7d3e286aa9598c2,34,58),(0x4f3b7f55a184e1a8dc4,34,59),(0x106566e55d27633f620,35,37),(0x89d342aedbde56319c,35,38),(0x14badbab217b679e16,35,39),(0x2a2ed017a6968c2e9a,35,41),(0x12b8b383e482657f5e26,35,52),(0x3bfcdcdc0ecddd4e43e,36,40),(0x6d5c949c9dc0d0882,36,42),(0xbe3863521971f7d546,36,43),(0xa47afbf6d3b039f5328,36,58),(0x89ee5f66e383fcc06,38,57),(0x7e4d157886a555be3,39,43),(0x2ccde9afbe7c6cca9,41,48),(0x5d8160011df908a,41,59),(0xed74cd0aba8497c7,43,43),(0x2acc4d5dcc020ab110,43,52),(0xdeaa72aa183bf8f0d,43,56),(0x165ddef1e68c4f56ed,43,57),(0x2625c0297ee5fbc71b,43,58),(0x5df5aea321c01703022,44,44),(0x3afbb25b1029c1cea06,45,47),(0x1187f35850e3239e700f,46,46),(0xeb48b5621b4726910da,46,47),(0x4be0ee65ae27ecdd84,46,52),(0x641bfde868ac3cd5d6f,46,55),(0x1374d276de22b8e233cd,46,56),(0x2960944d992c99a4f09,47,49),(0x1f8f31e675fab980c82,47,53),(0xebd402fd545d2c8f95,47,58),(0x64806fd3944028fa459,48,52),(0x38c6d99655670d46689,49,52),(0xd84783f73edad43dc,49,57),(0xabf3c677b342ddcb46,50,58),(0xa12f62f1375e49a9052,51,51),(0xa0d9a682f0026a494c0,51,52),(0x19a2b32378d94c66518,52,59),(0xf0bd157698bf71bc5d0,54,59),(0x4dd6fa0c5a11799974,56,56),(0x3ffb902d550cdbc26f1,56,59)]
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
theorem conclusion : AffineWireTree.Solves t2410 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2410

namespace W113Vega13.C04.N2412
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2412
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2412.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,78217,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907012c02]⟩,⟨2,0x288cb,0x1200100111100,[.raw 2 0x1fdf55f 10 0x138012f012e06012c02]⟩,⟨2,0x18c25,0x110100121100,[.raw 2 0x35df75f 10 0x13b0136012f06013c02]⟩,⟨2,39879,0x1112010000111,[.raw 2 0x15f7fd5 8 0x138020a04013302]⟩,⟨2,31524,0x101001020011,[.raw 2 0x377dff5 10 0x13602013c013b012f06]⟩,⟨2,80563,0x101001010021,[.raw 2 0x377ddfd 19 0x1360219311930012b012764243223320a320f]⟩,⟨2,51557,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,70647,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,27105,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202013102]⟩,⟨2,0x22519,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,16338,0x1011010200111,[.raw 2 0x1d77fd5 30 0x6439642c042b02290226192532220a1846160a150a0d320a01e119012e02]⟩,⟨2,43508,0x1012010101110,[.raw 2 0x1df7757 17 0x19311930012b01273223320a320d013a02]⟩,⟨2,2237,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13c02013b02]⟩,⟨2,19472,0x201001010011,[.raw 2 0x3f7ddf5 8 0x13602013b020c04]⟩,⟨2,89831,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x136020c04013b02]⟩,⟨2,41051,0x1011010201110,[.raw 2 0x1d77f57 21 0x19311930012b01273223320a320d0139012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2412.length) := [(2989,0,0),(5801,0,1),(6039,0,2),(5818,0,3),(6875,0,4),(7453,0,5),(6252,0,6),(6008,0,7),(7188,0,8),(7209,0,9),(6634,0,10),(5184,0,11),(6580,0,12),(3684,1,1),(7638,1,2),(6077,1,3),(5948,1,4),(6724,1,5),(6205,1,6),(6107,1,7),(6467,1,8),(6516,1,9),(5799,1,10),(5921,1,11),(6707,1,12),(3610,2,2),(7133,2,3),(5730,2,4),(5600,2,5),(6853,2,6),(6473,2,7),(6154,2,8),(6065,2,9),(7801,2,10),(7609,2,11),(5981,2,12),(3038,3,3),(6883,3,4),(7321,3,5),(5782,3,6),(5644,3,7),(6714,3,8),(6669,3,9),(6316,3,10),(5458,3,11),(6900,3,12),(3509,4,4),(6192,4,5),(6751,4,6),(6499,4,7),(6377,4,8),(6332,4,9),(6983,4,10),(7301,4,11),(6995,4,12),(2874,5,5),(7191,5,6),(7541,5,7),(6318,5,8),(6309,5,9),(6951,5,10),(7357,5,11),(5674,5,12),(3073,6,6),(6430,6,7),(6556,6,8),(6557,6,9),(4932,6,10),(5314,6,11),(7262,6,12),(3602,7,7),(6887,7,8),(6910,7,9),(4634,7,10),(4484,7,11),(7116,7,12),(3251,8,8),(6476,8,9),(6386,8,10),(6820,8,11),(5846,8,12),(3255,9,9),(6391,9,10),(6825,9,11),(5866,9,12),(3481,10,10),(7204,10,11),(6278,10,12),(0x1ade75,10,46),(0x268c6a,10,48),(2782,11,11),(7024,11,12),(3976,12,12),(0x27acab,12,35),(91179,12,43),(0xf92f1,12,45),(0x3f1334,12,48),(0x232421,12,57),(12245,14,43),(51704,16,48),(0x64553,16,57),(19032,17,36),(11563,18,43),(25326,22,43),(0x1f43e,22,47),(9731,22,49),(0x574c2,22,51),(642,23,43),(0x58e6a,24,35),(0xa4304,24,36),(0x525e4,26,36),(0x2bf1d,27,36),(0x1fd1c,28,36),(0x23eec,28,46),(16403,29,36),(0x3d4f5,31,36),(228,31,43),(0x1a1b1,31,47),(0x1cecfe,34,48),(0xb6251,34,50),(0x138600,34,51),(0x92205,35,46),(0xb2f80,35,49),(0x1b91a,35,55),(0x3cfd1,35,56),(0x1758f2,35,58),(0x1a6fa7,35,59),(0x74abf,36,40),(21289,36,43),(0x82638,36,53),(0x1221f1,36,54),(0x8b6ed,36,58),(0x363d15,36,59),(2085,39,43),(44091,39,46),(269,43,43),(16107,43,45),(37548,43,46),(3590,43,56),(0xc50ef,44,45),(0x56089,44,47),(0x7bec3,44,48),(91933,44,49),(0xb4fb7,44,54),(0x11c0d4,44,60),(0x80f57,46,46),(0xb3f48,46,47),(0x1e6a85,46,52),(0x3313a,46,57),(0x54f89,47,59),(43146,48,55),(0x14d04c,48,59),(66026,49,52),(0xdba7d,50,59),(0x1e68e,51,52),(0x2c813,51,59),(0x181093,52,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(251,![6,-1,14,9,13,-8,-17,-40,-8,-8,30,32,2]),(0x3ff7e,![1,-3,0,3,2,4,-3,-2,1,1,-2,-3,3]),(1255,![4,-11,9,3,-10,6,-26,-10,11,11,29,19,-40]),(48,![25,-3,8,13,3,-14,-8,-1,-16,-16,-15,40,8]),(21093,![0,1,-1,0,-1,1,0,0,2,2,1,-3,-4]),(1287,![5,6,-9,-4,-14,14,2,1,17,17,9,-26,-40]),(484,![18,16,-39,3,7,4,10,20,6,6,-40,-24,24]),(449,![24,18,-36,32,-12,-38,36,37,-9,-9,36,40,-22]),(1152,![17,-1,-11,-40,12,-15,0,-14,7,7,-6,18,-9])]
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
theorem conclusion : AffineWireTree.Solves t2412 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2412

namespace W113Vega13.C04.N2413
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2413
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2413.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x61c1ca4d1a5e37a237e,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907012c02]⟩,⟨2,0x89e4f5d63dcb75121d8,0x110100201100,[.raw 2 0x35dff5f 24 0x13c0203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x2dda7e06959bf4af7be,0x210100101100,[.raw 2 0x3ddf75f 28 0x13c026938692e042b041f021a02190218281702130211580d01dc17]⟩,⟨2,0x9e2ed77395786d03dc,0x1000100111120,[.raw 2 0x1fdf55f 29 0x193405310530192f1e2e032b0a24021906170810080d0a0c3719012c02]⟩,⟨2,0x268b6207e3d74c3d8c4,0x1200100110100,[.raw 2 0x1fdf5df 10 0x137020130012e012c06]⟩,⟨2,0x411821506e643448acc,0x1110210000111,[.raw 2 0x15f7fd5 33 0x693c053b3739553837302d2c012b02fc24021b08180c140a0e380d01c31b013302]⟩,⟨2,0x1635cb6130e9e766754,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,0x1347c7630d9f914973c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x13c521339471c40e504,0x1112010000111,[.raw 2 0x15f7fd5 23 0x4b3c193932383230192c012b012a0a18280d7d13013302]⟩,⟨2,0x13a04ef5712cea7b5a4,0x201001010011,[.raw 2 0x3f7ddf5 8 0x13602013b020c04]⟩,⟨2,0x2883655c342d69ddc1a,0x101001010021,[.raw 2 0x377ddfd 19 0x1360219311930012b012764243223320a320f]⟩,⟨2,0x346a071eb31734d547c,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x136020c04013b02]⟩,⟨2,0x13e3fb5804139bf3e82,0x110200101100,[.raw 2 0x35ff75f 27 0x13c020f3a0f3314310f30012b4624021d06190417080e080d2817]⟩,⟨2,0x3837bc59b214902e946,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202013102]⟩,⟨2,0x7dd3e85ec9e341b5a4,0x110011000211,[.raw 2 0x35f5ff5 11 0x132021934012b01261907]⟩,⟨2,0x1882637396965cf076c,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,0x2cb6498f385e5a89f2e,0x1101211000,[.raw 2 0x3f5dd7f 25 0x13302053c0a3905380532052c0a24142302160410040d1415]⟩,⟨2,0x2350307bed7e9692d66,0x1001011210011,[.raw 2 0x1f75df5 24 0x3290127022614210a1f1e1a66190a150a12029813013c02]⟩,⟨2,0xdb1dd491e5e081383e,0x1001211010011,[.raw 2 0x1f75df5 27 0xf3a0f3314310f30012b4624021d06190417080e080d2817013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2413.length) := [(0x9b3c5a9a53fe597bc,3,17),(0xa1297466c4f9b5d9afc,3,33),(0x85978ed243c507093b0,12,13),(0x131f66c5efa3f374e10,12,14),(0x161b7ce0fb5dc8eef7f4,12,18),(0x1fc48c7d6af9080ec4,13,43),(0xbf19e2a92ca5d4bca6e,13,48),(0x8080b2c7fa0c699ccb6,13,53),(0x887c03462b66d137274,13,54),(0x80639f3ca381cc315cc,13,58),(0x3c6e6861e4c8a7695e,14,43),(0x14c81fe5bec155c8dcc,14,46),(0x9b47ce200a33aae1e42,15,48),(0x190206237bd50b58fee4,15,60),(0xd81da8661a7027ffa4e,16,45),(0xb48759b07e633c3e76,17,43),(0x864c1d8cd59b6f017e0,17,47),(0x6424de6334a70108992,17,48),(0x5a9881e955380c8fc8,18,43),(0x975233b126b0db94d82,18,45),(0x4715f482b5c035bd4a,18,46),(0x1234b9ad5adbd1c3bd50,18,54),(0x378b256ca1568e825d4,20,50),(0x55e89978e56d749dc2a,20,51),(0x1bbfaea941e8e281a70,22,23),(0x53ab8250b045948bc2,22,43),(0x4299e59ac5f69e82656,22,44),(0x55c8df4d438da6ea0d4,22,49),(0x3defe203817dbc077e6,22,52),(0x3d4bfe2dced6af8d928,22,58),(0xa2dc889a26de7f3d30c,23,25),(0x49139381e0988bfb10,25,25),(0x3b58e8b00803f30d30,25,43),(0x3bc7f5c7cbd0838d1d6,25,44),(0x72bee24e3df69794d62,25,57),(0x36a1873e6eb98f660dc8,26,36),(0x2fccbbcd1e75f0ed62,26,43),(0x1347e65e4f9dd1f41222,26,48),(0xb97bf442bee71c2dbac,27,36),(0x1fb1fd6ec88ce386ee,27,51),(0x10f63fd5e20a11f3ab64,28,60),(0x57013049b6b28454294,29,50),(0x1b2451c494a17c494f0,29,58),(0x2e22f9ad5f164c11c24,30,36),(0x7bcfa318f5bbdda797c,30,60),(0x219bfd602d7a77314950,31,36),(0x571d038f5a13871254c,31,47),(0x5c9a7c415374a1c7434,32,46),(0x1686b6319d736366fbd6,32,58),(0xc455e45b334521e89ec,33,36),(0x7dedb7be96bdb55cf76,33,48),(0x43fbbdb0ffea3e893c4,33,60),(0x35b608748df7ac6f5a,35,39),(0x25defd619249b751828,35,43),(0x226cbcaed11909a5bc,36,38),(0x1ea94355cb79c792104,36,41),(0x75fca67406ab8f3529,38,47),(0x63765707caaba64592,38,48),(0x1135ede19b723636cc,39,43),(0x5e34d0b8877ad42c9f,39,48),(0xdcbe7c84cf2681e911,39,50),(0x641b0852864f7e7aca,39,57),(0x10ebb15ac923af33d8e,41,48),(0x217aed167644aa0abe,41,51),(0x2ecf20a47a1a2593bd,41,57),(0x5a944ae3e0a0f94739,41,58),(0x12e46fb7ccfed1ce4a,42,43),(0x100708e2351b767f58,43,55),(0x10ab109057ee76bf90,43,56),(0x1dc330cd9092f7e76b12,44,44),(0x1ddb0eebc52b208a1fe8,49,57),(0x39c60249895531828d8f,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2413 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2413

namespace W113Vega13.C04.N2414
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2414.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xd37d743b1152,0x1200100111100,[.raw 2 0x1fdf55f 10 0x138012f012e06012c02]⟩,⟨2,0x258e413dcdcdc,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907012c02]⟩,⟨2,0x23aa01aa8a9a,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x84cce6eaff90,0x1112010000111,[.raw 2 0x15f7fd5 10 0x138012f012c06013302]⟩,⟨2,0x56014cd6ad84,0x1211010000111,[.raw 2 0x1d77fd5 10 0x138012f012c06012e02]⟩,⟨2,0x1015f9b2a71cc,0x1001010101120,[.raw 2 0x1f7775f 16 0x13a01380133060136012f012c022408]⟩,⟨2,0x1d9706dbd9d60,0x101001010021,[.raw 2 0x377ddfd 23 0x13602323a192f012b012932240a1f0a1714140a107d13]⟩,⟨2,0x143cb752cbf48,0x101001020011,[.raw 2 0x377dff5 8 0x13602012f020704]⟩,⟨2,0xfe6900a32894,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,0x178d2c1a174a0,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x2237953e0570,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04013202]⟩,⟨2,0xbd1e69ffa1ac,0x1001010200111,[.raw 2 0x1f77fd5 18 0x13a013901380133012c0a012f012e012c06]⟩,⟨2,0x1bd94e2ef63f4,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,0x5f4eb52516e0,0x110101211000,[.raw 2 0x35ddd7f 18 0x12f012e012c06013a013901380133012c0a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2414.length) := [(0xd46658d1b486,3,52),(0x27a4c0c79d72c8,7,36),(0x126a4370fa0f48,10,34),(0x20fc3808e40d10,12,12),(0x48dca9d110b8,12,43),(0x9a123d27aac42,12,45),(0x73e4cc2f198d0,12,46),(0x1111c7342cdf8,13,13),(0x6601ba8b1768,13,23),(0x293633ab5f9b8,13,48),(0x2ac09e3fda020,13,50),(0xee34f9299a56,15,47),(0x1cfea1e380b88,15,48),(0xea61ba510e08,15,50),(0x2b62963d9036,15,53),(0x40e26de17c1ec,16,46),(0x15f72e8a17618,16,57),(0x5d5a5f88dee,17,58),(0x3a4b627be535e,18,58),(0x3894c03b1fa54,22,58),(0x1e34eef91c706,24,58),(0x72ff436033c0,25,25),(0x11d4291c0dee6,28,58),(0x3713b1b3b1814,29,57),(0x1299265e5dc20,31,36),(0xe6d41c05fffa,31,58),(0xbd0b6148f100,32,47),(0x10b44a16f9dfd8,34,34),(0x283465d7727768,34,36),(0x13d72d60702970,34,44),(0xa13724a6a8a18,34,48),(0x509a1995e9e,34,50),(0x10b44a16f9dfd8,34,51),(0xf3d9d60c909e2,35,47),(0x1086e7ad0667c0,36,40),(0xdc0d24eeb728,36,43),(0x1feeee2bcc49d0,36,48),(0x18fecf1a92aa58,36,50),(0x6d14be1ef9138,36,51),(0xf30a7b81457c2,36,53),(0x73e2c238e8b74,36,54),(0x13677bd1071a3,37,57),(0x2712a41bd8c2,38,58),(0xa1b5b1eb262,39,43),(0x978d41d0890,39,46),(0x6138f7b06bac,39,57),(0x1f0460d236c,39,58),(0x899ebf3b19442,40,58),(0x427fd1371a5e,43,46),(0x11fc5132906a,43,52),(0x1038e1eb3e1a32,44,44),(0xd2846d0254607,44,49),(0x1235af2cc30b95,44,51),(0x7f196f462a898,44,54),(0x4a86b2774d76,44,57),(0xa506cd9f3e080,45,52),(0xdb140b3e9b45e,45,56),(0x11f66474da76be,46,46),(0x12bed80abe90e3,46,47),(0x6ae6d0259eaec,46,48),(0x2acd482547f62,46,49),(0xa5c37ccfd2f40,46,52),(0x44b223a6118f8,46,55),(0xd589298c5bda,47,50),(0x3288c82b2e7fd,48,57),(0xd086521ca7bb4,48,58),(0x2ef812765754e,49,50),(0x8cf9565ea8fda,49,52),(0xc58dbca294fea,49,57),(0xc4f9a416fce8f,50,55),(0x7da58671eaf0e,51,51),(0x14a6e21593bf77,51,52),(0x12d01ee62a7ab4,51,58),(0xcc2ea9257f11f,52,54),(0xfcf6f38af5704,54,54),(0x67c0146797a88,54,56),(0x7857894aa8c1b,56,57),(0x1fd4f7ca0a1fbb,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t2414 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2414

namespace W113Vega13.C04.N2415
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2415
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2415.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x50b30,0x1200100111100,[.raw 2 0x1fdf55f 10 0x138012f012e06012c02]⟩,⟨2,59240,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907012c02]⟩,⟨2,77246,0x1112010000111,[.raw 2 0x15f7fd5 10 0x138012f012c06013302]⟩,⟨2,89818,0x1211010000111,[.raw 2 0x1d77fd5 10 0x138012f012c06012e02]⟩,⟨2,10362,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1320222020c06013302]⟩,⟨2,86474,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,24147,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x1a03b,0x200101111000,[.raw 2 0x3fdd57f 10 0x12e020138012f012c06]⟩,⟨2,95683,0x101001010021,[.raw 2 0x377ddfd 29 0x136023239372f012b01c824021f0c190a1814160a150c14161001a017]⟩,⟨2,0x1bb32,0x101001020011,[.raw 2 0x377dff5 10 0x1360201320131012f06]⟩,⟨2,6472,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13002012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2415.length) := [(2386,0,0),(5225,0,1),(4840,0,2),(2726,0,3),(1833,0,4),(2556,0,5),(3088,0,6),(4743,0,7),(3797,0,8),(3626,0,9),(3236,0,10),(2017,0,11),(3677,0,12),(0x85136,0,57),(1885,1,1),(4127,1,2),(3435,1,3),(3644,1,4),(2293,1,5),(2531,1,6),(4056,1,7),(3217,1,8),(3300,1,9),(3519,1,10),(2766,1,11),(3616,1,12),(2393,2,2),(3644,2,3),(4152,2,4),(1752,2,5),(2475,2,6),(3911,2,7),(2570,2,8),(2620,2,9),(4740,2,10),(2630,2,11),(4767,2,12),(1807,3,3),(3452,3,4),(3700,3,5),(3601,3,6),(3181,3,7),(3427,3,8),(3543,3,9),(3420,3,10),(3978,3,11),(3621,3,12),(1493,4,4),(3988,4,5),(3508,4,6),(2827,4,7),(3498,4,8),(3840,4,9),(1893,4,10),(4141,4,11),(2751,4,12),(2513,5,5),(4629,5,6),(3111,5,7),(4064,5,8),(3844,5,9),(3158,5,10),(4044,5,11),(2610,5,12),(1989,6,6),(3324,6,7),(4082,6,8),(3965,6,9),(3338,6,10),(4033,6,11),(2624,6,12),(2165,7,7),(3717,7,8),(3437,7,9),(4771,7,10),(2793,7,11),(3864,7,12),(0x1e6bb4,7,44),(1923,8,8),(3595,8,9),(3933,8,10),(3463,8,11),(3259,8,12),(1784,9,9),(3830,9,10),(3822,9,11),(3776,9,12),(1466,10,10),(2719,10,11),(3987,10,12),(0x3d56e1,10,46),(0x1a524f,10,48),(0x83d8c,10,57),(2227,11,11),(3979,11,12),(2292,12,12),(0xcf3e3,12,35),(0x7ca35d,12,45),(0x92827,12,46),(19853,13,57),(0x23db9,14,57),(17552,18,43),(0x29ebd,21,57),(435,22,24),(12253,22,43),(0xa51e7,22,45),(0x3c8a9,22,46),(3961,23,43),(0x55dc4,24,35),(0x1dc3b5,24,36),(0x959b3,24,52),(0x2449f,24,57),(92921,25,48),(0x1b7fe,25,52),(0x9bb77,28,36),(56341,31,36),(5758,31,43),(0x2642f8,32,36),(0x35916e,34,36),(0x5cd3a,34,47),(0x33d438,34,48),(0x12e3f7,34,50),(0x11db17,34,51),(46337,35,38),(0x1cfec5,35,46),(0x20a7b9,35,47),(0x2b77c,35,51),(1799,35,52),(0x361f8,35,53),(0x2766bb,35,55),(0xd67a4,35,57),(35186,36,38),(8523,36,42),(0x6cc53,36,44),(0x2bbbd8,36,46),(0x1f86c4,36,50),(0xba3a8,36,51),(0x180ce1,36,56),(0xbdbe9,37,48),(3482,39,43),(137,42,43),(63970,43,46),(9978,43,52),(21529,43,56),(0x13e875,44,45),(0xa4c17,44,46),(0xf3d64,44,48),(0x107b19,44,49),(0x6f19d,44,54),(0x2fc463,46,52),(0xb790f,47,52),(65413,47,55),(0xe7e70,47,56),(0x7b540,48,49),(0x79ca0,48,57),(0x3765d,50,52),(0xcca1e,51,52),(82105,52,57),(0x11359a,53,57),(0x7b3e5,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(695,![13,-6,2,-3,-3,11,-14,0,12,12,16,-11,-40]),(60,![36,22,-32,-4,39,-5,0,-25,-14,-14,40,13,7]),(66867,![1,2,-2,-2,0,1,1,1,1,1,1,-4,-1]),(737,![13,35,-37,-4,18,-8,8,-4,-16,-16,-40,15,25]),(222,![15,-13,10,-6,-26,15,-21,6,15,15,2,7,-40]),(2525,![40,22,-34,-11,12,-1,3,-5,1,1,-1,0,-9]),(743,![18,-19,8,7,8,-7,-4,-5,-14,-14,13,40,5]),(2227,![33,28,40,-8,-24,-35,-21,25,-6,-6,21,-22,25]),(156,![14,-10,-1,-11,-28,22,8,27,26,7,7,-34,-40]),(36210,![1,-1,-3,-3,4,-2,2,0,0,4,2,-4,2]),(1540,![40,20,-10,-20,10,-21,-6,-24,15,-12,11,28,-36])]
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
theorem conclusion : AffineWireTree.Solves t2415 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2415

namespace W113Vega13.C04.N2416
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2416.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2a6470bdd6acee9843c2,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907012c02]⟩,⟨2,0x1ac270749a34f40d9c44,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370130012e06012c02]⟩,⟨2,0x2f497c2f46b841a8f7dc,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,0x50055d737b30de31dfc,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13102013202]⟩,⟨2,0x8c7fd61e858aeca7fa,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,0xcfb68cf7e3e3f5e9840,0x110011000211,[.raw 2 0x35f5ff5 11 0x132021934012b01261907]⟩,⟨2,0x16f934f04a5653bea086,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0xdee72742e3b6e4b0400,0x101101210000,[.raw 2 0x375ddff 14 0x1370133012c0601300224022306]⟩,⟨2,0x32ae8c55c3d04c05c1e,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩,⟨2,0x1e198989ed4a41f26f2,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13002012e02]⟩,⟨2,0x8cbfe4baef403eefe02,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202013102]⟩,⟨2,0x174ab8f0911afd0647ee,0x101001020011,[.raw 2 0x377dff5 21 0x1360205380532052f0a2404180216020f020d0f11]⟩,⟨2,0x30e0bc61c97336ef5608,0x101001010021,[.raw 2 0x377ddfd 27 0x1360228382830012b502408190618021708150a142010020f7d17]⟩,⟨2,0x3c083116ed400652e62,0x110211000110,[.raw 2 0x35f5fd7 13 0x192c012b012632241909013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2416.length) := [(0x50c310febb8807055a0,3,16),(0x2e8b1c3e4de5d2ff0194,12,14),(0x130bf83b5fdd5954796c,13,13),(0x63ad037266f4efde1832,13,45),(0x6845983812dd5ae5fa24,13,54),(0x11bed7394765a6134adc,14,14),(0x3bf7c9d566e6f55a1b74,14,55),(0x46684de1e1eea704b0e,15,45),(0xb78eb08ca83ea848270,16,35),(0x7782786edc3ff7768e2e,16,45),(0x5285ceea0cc0bd556722,16,46),(0x15f5ea20e508933e6e2,18,43),(0x550a98a26a9c27beb46e,18,45),(0xae172469e58e1f88360,18,55),(0x265b71eb9665b0e14dc2,18,56),(0xc8b1a7f437163af3748,21,24),(0x3d5d282caaa6bd3a9a,22,43),(0x29dba95cf4c72a18ebb4,22,48),(0x656ebefab6c8ef09cc,23,36),(0x766080721d1c489ce53c,24,34),(0x9f6c6bde1d48404c8b4,24,36),(0x4dd772f0efc3101198,24,42),(0x2c7ce1d727f086fb8bea,24,44),(0x1d7db6b84566948def2e,24,52),(0x862d78fc48962131889a,24,56),(0x5058f593713bb39d48d2,25,44),(0x34f9425daf09d019b70,25,49),(0x1587fe1f739fea3bd978,25,52),(0x77454e02bd19716944c,26,36),(0x5e34166a76749061efe8,26,52),(0x17e0808d0036bd3aab20,27,36),(0x2f8c360b45cdaa3daa8,28,34),(0x503487d43195e69e70bc,28,36),(0x1f7c6a760ca188017a36,28,52),(0x78ce90bc2fc22c53d344,28,56),(0x3152aba18801e1516120,29,34),(0x6f4521838bd5c661b2b0,29,35),(0x4ffdcc019e8b9d35a218,29,44),(0x4a5e58ca7d22579cce04,29,50),(0xa0f541a3de357dc19e6,29,56),(0x455469fb80ca56616dcc,31,34),(0xf44f1fdefd65fbe4eb38,31,36),(0x1f9ea5aa9b0533dd14e,31,43),(0x1e43b03af910d329048,32,43),(0x29078dca7e8ae730e71e,33,46),(0x1924e4179895f2c21fb40,34,34),(0xcdd3170882bcceabd37a,34,40),(0x90e347ee0f805e9793d2,34,44),(0xb85add8db1753707f44,34,49),(0x88044f50d71146fc8a4,34,51),(0x24fce3ce0f286746006a,34,52),(0xfbe08e16197cb238e04,35,39),(0x1bd417c802b5be1d6b22,35,48),(0x7ae49cc752e20bcf00e,36,54),(0x539e9a6b574f31be8cd,38,45),(0x91340f14c9f1dbcbd8,39,43),(0x806daeed7c10fb96c45,39,56),(0x7e8c72ab17f48dc26b9b,40,52),(0x890e9caa4e84150683,41,44),(0x6d4671881aabfe86c0,41,52),(0x4a9f4862b788da144a,42,43),(0x232ba6a25e21bdc71d5,42,56),(0x45fb180b99072e1162,43,43),(0x4d7fb97985e45aebfa9,43,51),(0x14786fcc1c5cb193f556,43,52),(0x65caf2640b0f9cd94318,44,44),(0xf6e269aa162e5358415e,44,56),(0x16e4fd3bb9edd25581c5,45,54),(0x2ea814554d010305ca35,45,55),(0x53fb83fab6c7c35c5c05,46,46),(0x903a6a2c655743e5ab62,46,47),(0x7e12edb2a1206a8d5006,46,52),(0x105ef53f74de961ddf1c9,46,54),(0x1518f7c9658385906313,48,50),(0x6961da065bf26854f3f,51,56),(0xfc3a9b6e3fda6fc95967,52,56),(0x784c020ac536d35612dd,54,54),(0xb7cc01701a7bb5f95696,54,56)]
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
theorem conclusion : AffineWireTree.Solves t2416 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2416

namespace W113Vega13.C04.N2417
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2417.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x23b2ed544387868954e,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907012c02]⟩,⟨2,0x619f49d013274b466e,0x1001010200111,[.raw 2 0x1f77fd5 32 0x2ac3504d82d04d82c0c2b072a02ac230a1a78183c0e04f113012f012e012c06]⟩,⟨2,0x5cef09dd0fa53da8be,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13002012e02]⟩,⟨2,0x1a82460ac5d084fa61a,0x1001010200110,[.raw 2 0x1f77fd7 32 0x2c5350d2b072a012602ac230a1a78183c0e058a1101340132012f012e012c0a]⟩,⟨2,0x341fa78eef5521b6e,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,0x2c502ee42a2566ec32,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,0xb3a766c7ff26430c74,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x419fbce3403c1ef94e,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0xbc288b7f798e853548,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021934012b01261907]⟩,⟨2,0x4c8e8438a84a17914,0x110101010120,[.raw 2 0x35ddddf 29 0xd2b0129072602ac240a213c203c1d3c0d02c511013501340132020308]⟩,⟨2,0x1907ca7305fa58bcdc,0x110101011120,[.raw 2 0x35ddd5f 29 0x1935192f192e022b022614210a1f0a1d0a0d32034b150135012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2417.length) := [(0x43ba249fc5f7930a740,3,14),(0x23eb0f560cd58d7060,3,38),(0x3c9bd9162946fdec9c,3,43),(0x8f615f2cc63299ad8b8,12,14),(0x1b46d4c9f187301dd68,12,43),(0x11c454d7ea08b83b9e0,13,13),(0x1b752f6bcdef5144a4,13,18),(0x509b2e733649993d814,13,35),(0x2ee025693adb6952fe,13,44),(0x19d53397fad303adfd0,13,46),(0x1b1be140b9936d49b0c,13,48),(0xa61f2a00eba960e52,13,52),(0x687532ee8d8eaada64,14,35),(0x10a8022590f5a2757a2,14,46),(0x1786283d9e23dd061ba,14,53),(0x320f94e60bf4b179b8,15,33),(0x3f7ad609d9ca74dc16,15,45),(0xfc352e1ddbb3d93764,15,47),(0x14014273a352e60b78c,15,48),(0x3accab97d5fc89a0a68,15,50),(0x1247b9ccd41faa2d8d8,16,45),(0xa167844ad6cf43354,17,43),(0x30376046e0bc611acd6,17,46),(0x30376046e0bc611acd6,17,48),(0xd6deed9eea35f8aa90,18,35),(0x453292c6daebe4217ce,18,45),(0x865db16e5ab3c497aa,22,45),(0x98feb6a5f87c3886b4,23,45),(0xfc352e1ddbb3d93764,23,47),(0x114a1d1c51fad83d450,24,33),(0x91faa291540e89fe2c,24,34),(0x9f028dc552fefb57f70,24,36),(0xb5e26f3f145a9826e,24,43),(0x53b29858ee62b1ef5c,24,46),(0xfc9d0baef1503028f2,24,47),(0x31409da6eed97852de0,24,48),(0x10e7209b39814251a76,24,49),(0x48fd5148aa0744ff16,24,51),(0x2c1b7ef49be6df069c4,24,53),(0x14014273a352e60b78c,25,48),(0xcaf7bc312348df2e3a,25,52),(0xa970d6aac8753267974,26,36),(0x345395eda2c79dfd12,26,45),(0x4b0c1154fb8f78dd98,26,47),(0x411d60b9e8fa428692c,26,48),(0x645aceb10b0f27b53d0,26,53),(0x1db3c957598c65520c,27,47),(0x9a2fc4cb223cb1c3e,27,53),(0x1016069c61d2b57d8fe,28,47),(0x1a1fb7f1b478ce383d6,28,53),(0x1ad3cdf12d7307bfb8,29,29),(0x21d17605cedf9fda34c,29,36),(0x334d7874cdf6d75bec8,29,44),(0x313cd8b1ee5a6809dae,29,49),(0x7d26f43f1de3bbb04c,29,51),(0x1ad0ceee65146cc1e1a,29,53),(0x4a8638d377c9fa401b4,31,47),(0xb4a4ee0e97980cefe6,31,50),(0x20e0fa2e633d2bc2ccc,33,45),(0x861b707f4fc3e6ddc8,36,43),(0x17f9f757a38e0c52ef6,36,50),(0xb9584197aaea119,38,43),(0x8410f63e8161f75682,38,45),(0xb9edfaa483abdf9ece,38,46),(0x58b62213892f444a79,38,47),(0x912c86640aa5618b42,38,53),(0x152f132afb0490ff9,39,43),(0x14d415a311ad6afea9,42,47),(0x638e602cbd54e73a52,42,50),(0x2c85e925bb81cfa3fc,42,53),(0x640077cfdacb087a4,43,43),(0x56430111e9553ed1e1,43,46),(0x20402cbc75bbb6ceaa,43,52),(0x196f3e7b4aa8958ecf4,45,47),(0x9657faebe295262c60,45,48),(0x88a4ca260499f0108ea,46,52),(0x11528762341f80a665,47,50)]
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
theorem conclusion : AffineWireTree.Solves t2417 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2417

namespace W113Vega13.C04.N2422
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2422
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2422.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xc0af823,0x200100111100,[.raw 2 0x3fdf55f 8 0x13702012c020c04]⟩,⟨2,0x4d94485,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,0x5ab52d9,0x1200100111100,[.raw 2 0x1fdf55f 8 0x137020c04012c02]⟩,⟨2,0x54df64e,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13502013302]⟩,⟨2,0x5005d4,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502012e02]⟩,⟨2,0xa8bd631,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x138022d372d2c022b50230e1d041c121902131012020d5a15]⟩,⟨2,0x17970b,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1350224022306013302]⟩,⟨2,0x57b9b4c,0x1110210000111,[.raw 2 0x15f7fd5 8 0x135022404013302]⟩,⟨2,0x39cbb2e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04013202]⟩,⟨2,0x20a4c73,0x101001210011,[.raw 2 0x377ddf5 25 0x2d372d2c022b50230e1d041c121902131012020d5a15013802]⟩,⟨2,0x9a72e34,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2422.length) := [(0x77b92,0,0),(0xef4a6,0,1),(0xef595,0,2),(0xef51a,0,3),(0xef2f3,0,4),(0xef6a2,0,5),(0xef47b,0,6),(0xef731,0,7),(0xef7e9,0,8),(0xef39a,0,9),(0xef95b,0,10),(0xef6f7,0,11),(0xef3ba,0,12),(0x1b42a1bf,0,29),(0x7785c,1,1),(0xef4d4,1,2),(0xefab5,1,3),(0xef739,1,4),(0xef863,1,5),(0xef597,1,6),(0xef410,1,7),(0xef427,1,8),(0xef638,1,9),(0xef3b5,1,10),(0xef5ab,1,11),(0xef553,1,12),(0x77900,2,2),(0xef771,2,3),(0xef973,2,4),(0xef2ae,2,5),(0xef4c8,2,6),(0xef67e,2,7),(0xef727,2,8),(0xef3d4,2,9),(0xef77f,2,10),(0xef5f9,2,11),(0xef515,2,12),(0x7791d,3,3),(0xef600,3,4),(0xef237,3,5),(0xef591,3,6),(0xef50f,3,7),(0xef3fc,3,8),(0xef5ab,3,9),(0xef3d6,3,10),(0xef4b6,3,11),(0xef6c4,3,12),(0x337e9e20,3,35),(0x832470d,3,47),(0x7beb3500,3,54),(0x77a04,4,4),(0xef775,4,5),(0xef589,4,6),(0xef37b,4,7),(0xef44e,4,8),(0xef6ad,4,9),(0xef28e,4,10),(0xef2c2,4,11),(0xef448,4,12),(0x778c8,5,5),(0xef649,5,6),(0xef71e,5,7),(0xef5d9,5,8),(0xef650,5,9),(0xef664,5,10),(0xef5d4,5,11),(0xef797,5,12),(0x77b07,6,6),(0xef5ae,6,7),(0xef62f,6,8),(0xef706,6,9),(0xef53a,6,10),(0xef3c2,6,11),(0xef515,6,12),(0x77adc,7,7),(0xef4f7,7,8),(0xef552,7,9),(0xef603,7,10),(0xef77d,7,11),(0xef621,7,12),(0x77a43,8,8),(0xef3e1,8,9),(0xef50e,8,10),(0xef976,8,11),(0xef7e4,8,12),(0x77d28,9,9),(0xef2e1,9,10),(0xef1f3,9,11),(0xef663,9,12),(0x77bae,10,10),(0xefac4,10,11),(0xef6f6,10,12),(0x578e998,10,48),(0x77b75,11,11),(0xef286,11,12),(0xf4fff3,11,43),(0x77944,12,12),(0x1514521,12,43),(0x1170e0009,12,45),(0x83133619,12,54),(0x9c1a4211,12,55),(0x596791f,13,48),(0x6744ef2,14,34),(0xe29a4,16,43),(0x9f09bd,17,43),(0x24095f,18,43),(0x5b4a829,18,45),(0x8181ae2,18,54),(0x7123a1,19,43),(0x18de2b39,22,55),(0xe6e133f,24,34),(0xd554bbd,24,46),(0x3da595b,24,48),(91592,25,43),(0x13804f62,28,34),(0x2b616672,29,34),(0x274f912,29,36),(0x26ca2566,29,44),(0x2edc4a67,29,46),(0xedb0f4a,29,48),(0x87559f9,29,54),(0x34175cb6,29,55),(0x12f478e5,29,56),(0x1ff860,34,35),(0x1a62f211,34,40),(0xa9ddbe2f,34,45),(0x6385c1fb,34,48),(0x19c1bb2f,34,50),(0x85a7a9,34,53),(0x4e4add07,34,54),(0x40958871,34,55),(0xfbfd6b6,35,36),(0x5a2832f,35,43),(0x6444f289,35,46),(0x142aa5ec1,35,49),(0x35c8cb81,35,55),(0x194b779,36,43),(0x5587dcd3,36,45),(0x607fa6a2,36,47),(0x2d4427d6,36,52),(0xa763d053,36,54),(0x4a2a9fb8,36,55),(0x21ffbf,42,43),(66478,43,43),(0x2056341,43,45),(0x40c69d0,43,55),(0x97497907,44,45),(0x7890f69f,44,52),(0x46ead468,44,55),(0x48eac32c,45,46),(0x1cf809e7,45,49),(0x1a6493c0,45,51),(0xb230513,46,51),(0x8783dab0,46,55),(0x1d9cfe91,47,48),(0x309f6183,47,56),(0x1142b5f6,48,48),(0x1e99b294,48,50),(0x32c5fb31,48,52),(0xf56dd6c,48,54),(0x8d89d11,49,54),(0x23b53999,51,51),(0x281f481,52,56),(0x9232406a,55,56),(0x1ad28c21,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4514eca,![0,2,-1,0,2,-1,-1,-1,-2,0,-3,3,4]),(94223,![38,30,-14,-20,-33,-8,-16,38,-38,40,33,4,1]),(0x4127a00,![2,-2,2,-1,0,0,1,-2,-4,0,-3,4,4]),(0x31234,![21,-16,20,-9,-2,4,13,-17,-39,2,-33,38,40]),(0x9a1ec,![25,-6,13,-9,-20,-3,-13,9,16,-40,33,36,-7]),(0x1522b4,![10,26,-23,-26,22,-40,4,12,-1,1,6,6,19])]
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
theorem conclusion : AffineWireTree.Solves t2422 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2422

namespace W113Vega13.C04.N2423
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2423.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1a7d9,0x200100111100,[.raw 2 0x3fdf55f 8 0x13702012c020c04]⟩,⟨2,37830,0x1200100111100,[.raw 2 0x1fdf55f 8 0x137020c04012c02]⟩,⟨2,96588,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,79420,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04013202]⟩,⟨2,0x1d103,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,86244,0x200101111000,[.raw 2 0x3fdd57f 6 0x12e02013502]⟩,⟨2,19179,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1340222020c06012802]⟩,⟨2,32400,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13502013302]⟩,⟨2,0x1a5b7,0x101001020011,[.raw 2 0x377dff5 10 0x1380201320131012f06]⟩,⟨2,36188,0x111001020011,[.raw 2 0x357dff5 12 0x138020a0401340131012d06]⟩,⟨2,88297,0x101001010021,[.raw 2 0x377ddfd 23 0x13802053405330530052f142402190216021404101413]⟩,⟨2,68754,0x1010110101120,[.raw 2 0x1dd775f 23 0x53405330530052f142402190216021404101413013802]⟩,⟨2,69672,0x100101112000,[.raw 2 0x37dd5ff 6 0x12e02013002]⟩,⟨2,19334,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502012e02]⟩,⟨2,30588,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13002012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2423.length) := [(2984,0,0),(6301,0,1),(4716,0,2),(4907,0,3),(4937,0,4),(5701,0,5),(5726,0,6),(5332,0,7),(5995,0,8),(5994,0,9),(5653,0,10),(5470,0,11),(4875,0,12),(0xae9cd,0,47),(2582,1,1),(5015,1,2),(6158,1,3),(6020,1,4),(5265,1,5),(5453,1,6),(5559,1,7),(5394,1,8),(5400,1,9),(7018,1,10),(5839,1,11),(3614,1,12),(2561,2,2),(6067,2,3),(6343,2,4),(5494,2,5),(5446,2,6),(5862,2,7),(5427,2,8),(5425,2,9),(4519,2,10),(4826,2,11),(6783,2,12),(0x26805a,2,36),(3046,3,3),(5544,3,4),(6246,3,5),(4677,3,6),(4859,3,7),(5702,3,8),(5697,3,9),(4394,3,10),(4613,3,11),(6206,3,12),(2612,4,4),(5632,4,5),(5349,4,6),(5183,4,7),(5563,4,8),(5550,4,9),(4974,4,10),(5043,4,11),(5758,4,12),(3058,5,5),(5077,5,6),(5026,5,7),(5741,5,8),(5736,5,9),(5603,5,10),(5625,5,11),(5468,5,12),(3058,6,6),(6148,6,7),(5335,6,8),(5360,6,9),(5619,6,10),(6016,6,11),(6021,6,12),(2854,7,7),(5373,7,8),(5377,7,9),(5317,7,10),(6014,7,11),(6069,7,12),(2771,8,8),(5512,8,9),(5846,8,10),(5975,8,11),(5294,8,12),(2765,9,9),(5866,9,10),(5952,9,11),(5313,9,12),(2137,10,10),(5333,10,11),(6370,10,12),(2476,11,11),(5685,11,12),(2852,12,12),(0x7d7ea,12,34),(31922,12,43),(0x413287,12,45),(0x16673f,12,54),(75773,16,48),(44349,18,35),(7406,18,43),(71943,18,47),(81076,18,54),(82669,20,48),(0x3741b,22,36),(0x1ca59,22,45),(25162,22,47),(0x1bfba,22,48),(0x73ed4,22,55),(0x5801a,23,36),(3427,23,47),(21163,25,45),(0x2b1ae,25,48),(0x1f2f2,26,36),(0x3b6a5,27,36),(0xbf586,28,36),(52966,29,35),(0x2b795,29,54),(0x6e2c9,30,36),(4253,31,36),(29326,31,48),(30430,31,52),(0x105c6f,34,40),(0x69da5,34,45),(71242,34,47),(0xe3bd7,34,51),(26451,34,56),(0x1fc33a,35,49),(0x4c20f,35,55),(0x386ad,35,56),(4750,36,38),(186,36,39),(0x8b77f,36,44),(0x394da,36,54),(0x3112d2,36,55),(590,39,43),(0x1fb27,40,47),(1005,42,43),(25538,42,48),(20254,43,47),(4189,43,48),(0x8f0bb,44,45),(0xf7fe1,44,47),(0x8ba0e,44,48),(0x62915,44,52),(0x9b0cd,44,54),(0x12cc4d,45,49),(0x56a74,45,52),(0x782c0,46,47),(0xaa5d5,47,55),(0x64e1f,48,48),(0xc29de,48,49),(0x247f5,48,50),(0x51db0,48,53),(0x1e78c,49,51),(0xa6522,51,51),(0xec8f0,52,53),(0x54ddd,52,55),(0x9e0bb,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(13120,![0,3,-3,4,3,-2,-2,-2,-2,-2,0,4,2]),(93621,![2,2,-1,1,-1,2,-2,-2,1,1,1,0,-4]),(160,![17,19,-14,14,-7,16,-17,-24,12,12,13,-4,-40]),(297,![18,-34,12,12,15,-4,-2,17,-13,-13,40,20,-18]),(26444,![1,1,2,1,0,-1,-1,-2,-2,-2,-1,4,1]),(858,![8,11,20,10,4,-13,-7,-24,-17,-17,-6,40,7]),(69023,![3,-2,-3,1,4,-2,-1,0,1,1,2,1,0]),(1106,![1,9,-15,-17,8,-2,-2,13,-5,-5,-27,-1,40]),(834,![19,25,-13,-40,-15,-21,18,12,-3,-3,14,14,-20])]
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
theorem conclusion : AffineWireTree.Solves t2423 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2423

namespace W113Vega13.C04.N2426
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2426
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2426.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xd71ad58cb611e2d8,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013302]⟩,⟨2,0xdad686276885c70e,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13502013302]⟩,⟨2,0x1c6cf0c339c8dc66,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0xd36b8aa409d1a8e,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502012e02]⟩,⟨2,0xbacc906993e6980c,0x100102111100,[.raw 2 0x37df55f 28 0x46324b2e032b1e20021b021a1a1802171c120211020f019617013702]⟩,⟨2,0x796c94d74e28a56e,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,0x89e6fc6a00bbed56,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1937012b012632221909012e012d012c06]⟩,⟨2,0x116f1bade14dfa776,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201340131012d06]⟩,⟨2,0x2cb0a8f7c55d244a,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13102013202]⟩,⟨2,0x6b96be93946ac690,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04013202]⟩,⟨2,0x99fc742a0d6eb6c,0x100100111120,[.raw 2 0x37df55f 27 0x5380f2e012b1422021f041d021a021802120210040f1917013702]⟩,⟨2,0x24bcaeecd7566fcc,0x101001011021,[.raw 2 0x377dd7d 21 0x13802193719341931192f012b012a322432223211]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2426.length) := [(0x687624565a362ed3a,12,45),(0x1702764a26106152,13,43),(0x1c620f96e55dfb59c,13,55),(0x359ce29cd898de90,13,56),(0x19b6c8674eaff56c4,13,57),(0x1e3548f9a5ccfbc04,14,46),(0x7d4baa3f0b2784d2,14,57),(0x529dddc1f0694a1e8,15,34),(0xb631d06c5ccdc6ee,15,47),(0x9833475eceeba88,16,43),(0x25786bd8da6d34b1e,16,45),(0x13b3363b0c4c3878,17,43),(0x4ba8217de38b8ec4,18,18),(0x8aa94faf9c94988,18,43),(0x29aeb37e223ba002,18,45),(0x1be7e9d3cae2ba1f8,18,56),(0x402bbd0c70f98670,20,52),(0x3bf49a97eda24db0,21,36),(0x4d4c6b6fca1677d6c,22,34),(0x29502d631a542d99c,22,36),(0xb74d5395c2a19d6,22,44),(0x10da884562e3865a2,22,52),(0x35eedf417bb895be0,24,34),(0x2960622482014b418,24,36),(0x1e301ddbe513a83a,24,43),(0xe3e8e3a4d33304cc,24,47),(0x695a819dc52a0762,24,49),(0x1bbb244776af07022,24,51),(0x32eb86c986a7a5f54,24,55),(0xdb9f2f737b9e900,25,43),(0x21e6a2e62934a69fc,25,55),(0x73e9f283b10e5dc8,26,34),(0x103b8ab9b14c83378,27,34),(0x2e0335ce3cac96334,27,36),(0x128a0f1555f7dcca4,27,55),(0xe16b087723243408,28,46),(0x9d350f13aa35c59c,28,57),(0xba7403fa49f758ac,29,29),(0x1e5a21d52afacd2f0,29,35),(0x303dc0b86dde59500,29,36),(0x2a4da75c68314ed76,29,45),(0x4b1c063238077c54,29,46),(0x4dc7cff56ec917846,29,52),(0xaa6b2fd956e16c6e,29,54),(0x12ecd9bab41bf890e,29,57),(0x20e5741b0cf58c590,31,52),(0x5b4e9f5bc3552b94,32,34),(0xd3ad8c0ba21530ea,32,46),(0x24f125badffa30a22,32,52),(0x80a24a39cbbfc0b98,33,34),(0xd914d4d856097d78,33,36),(0x12dd6394b2efe0044,33,57),(0x167a2640e7efb7c4,34,38),(0x672937f3d9497f1a,34,41),(0x2c43b1b423c47d74,35,43),(0xc0920ab202e9500e,36,40),(0xa5d660a3b0a6d5a20,36,47),(0x7853e6021259ff83c,36,54),(0x3de0ef5b391a912,38,46),(0x2bf1b6ce11fd447,39,43),(0x1f6d4452d97ac55e,41,55),(0x250f68292650b6,43,43),(0x12ccf792e8fca7a9,43,46),(0x189b41881ae24be9,43,52),(0x49e3b6e09664b571,43,53),(0x25850ce867012e33,43,57),(0x4b7384ac18f3e90e2,44,44),(0x2e619495199a6887c,45,49),(0x276081c7cb1c1b8e7,45,57),(0x2b54285c83b93d16c,47,49),(0x33d8ee849f0e78e83,47,52),(0x6eb6a47b2b4ff6954,47,54),(0x510a4e30053354da0,48,52),(0x26c3c3c742193455a,48,57),(0x7efc7a14f9e935929,49,54),(0x4cdd6bc8e9a953bf5,50,57),(0xa025a74da12682a,52,52),(0x110e53a309deb9b29,53,55),(0xe8dd5739b3f6c3ad,55,56),(0x16f8d4ffc3b8e892b,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2426 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2426

namespace W113Vega13.C04.N2427
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2427
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2427.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xc7e4560,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,0x91af5f7,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201340131012d06]⟩,⟨2,0x2961dad,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x948554,0x1110012001111,[.raw 2 0x15f7f55 12 0x1320130012e020c08013902]⟩,⟨2,0x14ac59,0x1110210001111,[.raw 2 0x15f7f55 10 0x1300224020b06013902]⟩,⟨2,0x1941951,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04013202]⟩,⟨2,0x2d23cd2,0x1112010001111,[.raw 2 0x15f7f55 8 0x130020b04013902]⟩,⟨2,0x44fd7de,0x1101210000,[.raw 2 0x3f5ddff 14 0x1390201320130012e0222020c0a]⟩,⟨2,0x2ea3f3e,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,0x62b77e,0x1011010200111,[.raw 2 0x1d77fd5 38 0x2ac3901af3703c23502ac3201962f01962d062b0b29058a223c1801e616781509b019012e02]⟩,⟨2,0x49e1412,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502012e02]⟩,⟨2,0x3190ec9,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1937012b012632221909012e012d012c06]⟩,⟨2,0x15cf385,0x1101210001,[.raw 2 0x3f5ddfd 18 0x139012d012c0601340130012e0222020c0a]⟩,⟨2,0x6940da9,0x100102111100,[.raw 2 0x37df55f 28 0x46324b2e032b1e20021b021a1a1802171c120211020f019617013702]⟩,⟨2,0x716f689,0x101001011021,[.raw 2 0x377dd7d 33 0x138027d3902ac374b344b2f092b042a03902402de221e180a1628103c0f039019]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2427.length) := [(0xbdf5d,0,0),(0x17baad,0,1),(0x17b7e5,0,2),(0x17beb0,0,3),(0x17bc15,0,4),(0x17badf,0,5),(0x17babf,0,6),(0x17bc5e,0,7),(0x17bc3b,0,8),(0x17bb72,0,9),(0x17ba1e,0,10),(0x17bf07,0,11),(0x17bf79,0,12),(0xbdbe7,1,1),(0x17bbc4,1,2),(0x17c0ed,1,3),(0x17bd9a,1,4),(0x17bb40,1,5),(0x17bb12,1,6),(0x17bae7,1,7),(0x17b9f0,1,8),(0x17bd81,1,9),(0x17bc41,1,10),(0x17bbb8,1,11),(0x17b874,1,12),(0xbdef6,2,2),(0x17b97f,2,3),(0x17be1e,2,4),(0x17bb15,2,5),(0x17bad3,2,6),(0x17ba1f,2,7),(0x17b7dc,2,8),(0x17badd,2,9),(0x17ba2b,2,10),(0x17bb98,2,11),(0x17ba80,2,12),(0xbdc57,3,3),(0x17bbab,3,4),(0x17ba66,3,5),(0x17ba80,3,6),(0x17bac4,3,7),(0x17ba27,3,8),(0x17ba9e,3,9),(0x17bb02,3,10),(0x17bb11,3,11),(0x17bc87,3,12),(0x7da26b70,3,45),(0xa339004b,3,52),(0xbdcc5,4,4),(0x17bb34,4,5),(0x17bb28,4,6),(0x17b997,4,7),(0x17bbad,4,8),(0x17bc98,4,9),(0x17bb57,4,10),(0x17b760,4,11),(0x17b82a,4,12),(0xbddbd,5,5),(0x17bb97,5,6),(0x17bbdd,5,7),(0x17bb68,5,8),(0x17bacf,5,9),(0x17ba82,5,10),(0x17bc95,5,11),(0x17bd33,5,12),(0xbddbe,6,6),(0x17bc01,6,7),(0x17bb79,6,8),(0x17bae8,6,9),(0x17ba94,6,10),(0x17bc91,6,11),(0x17bd7b,6,12),(0xbde39,7,7),(0x17bdb3,7,8),(0x17ba34,7,9),(0x17bd86,7,10),(0x17bb2b,7,11),(0x17bab3,7,12),(0x1b76f2e2,7,34),(0xbdfe7,8,8),(0x17b980,8,9),(0x17bc59,8,10),(0x17ba8f,8,11),(0x17be1c,8,12),(0xbdef1,9,9),(0x17b8fe,9,10),(0x17ba22,9,11),(0x17bc1f,9,12),(0xbdec7,10,10),(0x17bd1b,10,11),(0x17bcb9,10,12),(0xd721870b,10,34),(0xbdfd8,11,11),(0x17ba4e,11,12),(0x4a07c9a,11,43),(0x30e7def8,11,46),(0xbdcd5,12,12),(0x25bfbf0,12,43),(0x587734de,12,45),(0x16283e53,12,54),(0x35d3070e,12,56),(0x184dabcd,13,55),(0x14db6ce6,15,34),(0x8a7f08a,16,45),(0x3d0a8cf,18,54),(0x12c190cb,20,34),(0x942c230,21,34),(0x15e7cde5,22,36),(0xe24db3,23,34),(0x25fb56f7,24,34),(0x581160,24,43),(0x1cab046c,26,34),(0x835c599,27,34),(0x82ad59e,29,35),(0x24b5bcd9,29,45),(0x2e7eecaa,29,46),(0x34eaa2c,29,50),(0xf7149fd,29,52),(0x67c477f,29,54),(0x3c0d2fe,30,34),(0x1b436b2c,32,36),(0x4d8cbbe,32,46),(0x22d082a2,33,34),(0x8d1f3f0,34,36),(0x25aefc93,34,57),(0x38851f6,36,43),(0x220eb2a7,36,45),(0x73257c24,36,47),(0x490de663,36,48),(0xb17cd638,36,50),(0x36c65a0d,36,52),(0x7e904ec0,36,53),(0x96789db5,36,57),(0x13ec92,38,43),(0x40372,39,43),(0x564ec8,39,52),(0x2826e4,42,43),(39450,43,43),(0x302131,43,45),(0x18e3234,43,53),(0x202d88c,43,57),(0x260272b7,44,44),(0x8724761,45,47),(0x81ac696,45,48),(0x8375ab61,45,49),(0x945a00f,45,56),(0x2e5c59c,46,47),(0x281ee97,46,53),(0x411a4ac3,46,57),(0x1e2b5419,47,52),(0xc267cf5,47,54),(0x2503d5a1,47,56),(0x51363e11,48,52),(0xd07a3d1,48,56),(0x21899a60,49,55),(0x8f3a7382,53,55),(0x7698f54,55,56),(0x9c9edd99,55,57),(0x15ee617a,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x44b8f,![40,27,-21,9,0,-15,-15,7,5,9,3,17,-13]),(0x11f4ce,![5,-22,-20,-3,-6,3,3,22,40,-28,22,3,12]),(0x2bd75,![16,-23,18,-5,-33,19,19,-13,11,11,13,-18,-40]),(0x1f5593,![17,-9,17,-4,-7,4,4,-11,-21,-21,18,40,9]),(0xf90a3,![29,15,-19,-40,-1,7,7,-9,-1,-1,-9,-8,10]),(0x138867,![5,-20,15,-40,-24,20,20,-12,6,6,-10,-10,-13]),(0x179cc3,![13,6,5,2,-20,4,4,1,-13,-13,3,40,0]),(0x4f361,![40,-1,-29,-4,6,5,5,-7,7,7,-18,-1,26])]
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
theorem conclusion : AffineWireTree.Solves t2427 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2427

namespace W113Vega13.C04.N2428
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2428.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x39bd5be,0x100102111100,[.raw 2 0x37df55f 28 0x46324b2e032b1e20021b021a1a1802171c120211020f019617013702]⟩,⟨2,0x11aa4a37,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,0x54d96d4,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201340131012d06]⟩,⟨2,0x6f2448f,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04013202]⟩,⟨2,0x1a71deb,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502012e02]⟩,⟨2,0x1a72910,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13502013302]⟩,⟨2,0x318774c,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13002012e02]⟩,⟨2,0x7020ccf,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x2131155,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1340222020c06012802]⟩,⟨2,0x5ce873,0x1011010200110,[.raw 2 0x1d77fd7 17 0x1937012b012632221909012e012d012c06]⟩,⟨2,0xa1e1b2,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,0x30073e9,0x1010120100100,[.raw 2 0x1ddf7df 8 0x138020136020b04]⟩,⟨2,0x16b6aa8,0x1010110200100,[.raw 2 0x1dd7fdf 27 0x138020a360f2e052c012b0a230a22041c04160612040d0a0b1917]⟩,⟨2,0x52e4988,0x101021011011,[.raw 2 0x377dd75 8 0x136020b04013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2428.length) := [(0x25379,0,0),(0x4ad30,0,1),(0x4aeab,0,2),(0x4b0ff,0,3),(0x4b01f,0,4),(0x4ae44,0,5),(0x4ae89,0,6),(0x4b368,0,7),(0x4ac63,0,8),(0x4b128,0,9),(0x4ad69,0,10),(0x4ad15,0,11),(0x4b070,0,12),(0x254de,1,1),(0x4b2c5,1,2),(0x4b041,1,3),(0x4a9db,1,4),(0x4b14f,1,5),(0x4b0de,1,6),(0x4aeb6,1,7),(0x4ae2f,1,8),(0x4b254,1,9),(0x4aa7b,1,10),(0x4aba5,1,11),(0x4affa,1,12),(0x2565b,2,2),(0x4ad9b,2,3),(0x4b24e,2,4),(0x4acde,2,5),(0x4ac38,2,6),(0x4af69,2,7),(0x4ae84,2,8),(0x4ab24,2,9),(0x4b1c2,2,10),(0x4b0e4,2,11),(0x4ae0f,2,12),(0x256b1,3,3),(0x4af7f,3,4),(0x4aec3,3,5),(0x4aec2,3,6),(0x4ad56,3,7),(0x4adf1,3,8),(0x4ad6f,3,9),(0x4af04,3,10),(0x4b0de,3,11),(0x4af34,3,12),(0x26eec889,3,24),(0x1302b78c,3,35),(0x19ddffc9,3,46),(0x14ccb544,3,52),(0x2541a,4,4),(0x4b20e,4,5),(0x4b23f,4,6),(0x4ac15,4,7),(0x4af41,4,8),(0x4b31a,4,9),(0x4aad0,4,10),(0x4ab44,4,11),(0x4ae2b,4,12),(0x2565c,5,5),(0x4acb4,5,6),(0x4afcd,5,7),(0x4af2c,5,8),(0x4ac67,5,9),(0x4b155,5,10),(0x4b014,5,11),(0x4ae30,5,12),(0x2568d,6,6),(0x4aff3,6,7),(0x4af28,6,8),(0x4ac9a,6,9),(0x4b18e,6,10),(0x4b075,6,11),(0x4ae2c,6,12),(0x255ab,7,7),(0x4afa4,7,8),(0x4aed4,7,9),(0x4ae45,7,10),(0x4af19,7,11),(0x4ad96,7,12),(0xe8d7d383,7,34),(0x256ba,8,8),(0x4afda,8,9),(0x4acb9,8,10),(0x4ae0d,8,11),(0x4b08c,8,12),(0x255b3,9,9),(0x4b240,9,10),(0x4b130,9,11),(0x4ae2c,9,12),(0x25498,10,10),(0x4ad50,10,11),(0x4b185,10,12),(0x256bf,11,11),(0x4ae33,11,12),(0x255c3,12,12),(0x8ec17b66,12,45),(0x699af51a,12,54),(0x8ad27f9,13,48),(0xd280e2,15,43),(0x7ee7fd,16,43),(0x4eb42cf,16,45),(0xe5925e,17,43),(0x3dbc2c70,18,35),(0xd44cf,18,43),(0x1005e9,19,43),(0x2c879355,20,34),(0x4c030,20,43),(0x5e24e5,22,43),(0x142cc362,24,34),(0x132a72,24,43),(0x1af02e5a,24,46),(0x2c56026f,24,55),(0xab0625e,25,48),(0x3866b9a,27,34),(0x112cdc4,27,43),(0x4443f4,28,43),(0x87ec7c5,28,46),(0x1c5c6b62,29,34),(0x4a8b345,29,35),(0x1ae7a38,29,36),(0x1d35ec96,29,45),(0x2abebd72,29,46),(0xb8ec109,29,54),(0xc2663f3,29,55),(0x262b5f7,31,46),(0x1dd9c279,32,34),(0x36da1a75,32,36),(0x1667e73b,32,46),(0x41ed3e77,34,36),(0x28bc1da,34,40),(0x42cc0f2d,34,47),(0xf86c1c5,34,51),(0x6f6e1f0d,34,54),(0x355d9e38,34,56),(0x40bcc118,35,36),(0x8755ee,35,44),(0x167ea74e,35,48),(0x8b8cdbe3,36,45),(0xe76f7e2,36,47),(0x52cc00a9,36,52),(0x43a05d2b,36,54),(0x7235a2d,36,56),(0x1791b3,42,43),(0x113c8c1,43,45),(0xdff684d,44,44),(0x5adcf1a7,44,55),(0x3231e62d,45,48),(0xa28af4f3,45,49),(0x15c86f9b,46,48),(0x9794c2b,46,51),(0x2afe10a1,46,54),(0x13414c70,47,54),(0x14f4c533,48,50),(0x2e6739ed,48,52),(0x4d1c7d0,49,56),(0xf25f838,50,55),(0xd221506,52,55),(0xec9c8dd,54,55),(0x61445c0,54,56),(0x88af735,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1a18c3,![21,-11,22,7,-20,-7,-7,-2,13,-26,36,40,-17]),(87407,![14,-17,10,3,-40,16,16,-19,18,21,5,-26,-30]),(0x4150bc0,![3,-1,0,-3,-4,1,1,0,3,1,0,0,-4]),(0xc71bd,![30,21,-22,-40,1,21,21,-28,-37,4,-31,26,29]),(0x31f68,![22,33,-26,-9,28,-18,-18,-4,14,-30,40,19,-19]),(0x184423,![6,9,0,11,4,3,3,2,-38,-8,-9,40,21]),(0x56df0,![40,-8,12,-6,-17,6,6,-23,11,-6,-5,8,-1])]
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
theorem conclusion : AffineWireTree.Solves t2428 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2428

namespace W113Vega13.C04.N2432
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2432.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x6a341a31c8e360c93a,0x1000120111100,[.raw 2 0x1fdf55f 27 0x233914380a340f2f0f2e0f2d012b142204190e180a0d4117012c02]⟩,⟨2,0x447244bf6881f05b0,0x1110010200111,[.raw 2 0x15f7fd5 32 0x28390a3737364132732d692c022b6e236e22021904161a102c0d01b41b013302]⟩,⟨2,0x129a3e4e7c86884668,0x1110010200110,[.raw 2 0x15f7fd7 30 0x2839053732363234022b64235a22021902161610020f260d019b19012802]⟩,⟨2,0xb0f7ed72a5056988be,0x1000210101100,[.raw 2 0x1ff775f 24 0x139020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x830b6d04261667aca,0x102111100,[.raw 2 0x3fdf55f 12 0x1340133012d06012c020c04]⟩,⟨2,0x2ca25758e82e3ca1aa,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,0x434d06fb98f3f04988,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013902]⟩,⟨2,0x341dee2cb72213054c,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13002012e02]⟩,⟨2,0x14742f6685bcd32646,0x1011010200111,[.raw 2 0x1d77fd5 17 0x5360532021d0219021804160a0d012e02]⟩,⟨2,0x229223b3b3efe4dc96,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,0x1bc81ff39e8626626,0x1011210000111,[.raw 2 0x1d77fd5 19 0xa39053605320a30061d021902180a0f012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2432.length) := [(0x26b0f21355e7bbb7e,3,38),(0x5a0d12d3e9e889d44,13,14),(0x4ae57dfb29dca0b338,13,18),(0xe50bef41ae88e7954c,13,35),(0xdfad47b25649ba564,13,45),(0x3c4ae6aa88ccb63042,13,48),(0x4c3a4f14ed6f77b0e,14,43),(0x70a1514f2697edaace,14,48),(0x65ddf2a097a7949808,14,52),(0x616597aaa38ba48124,15,35),(0x944271478c2c630cc,15,43),(0x1eb6e2aa0ce3581572,15,45),(0x25fcb75a76908de9c,15,46),(0x3a8140543af393e332,15,56),(0x228b322ef2945687a,16,43),(0x77e0dff1b9e6268d4a,16,45),(0x428d5aaf0210a3258c,16,56),(0x4fc627cf14e24c2f26,17,46),(0x246db1eb4946b40e24,18,18),(0xad57535986d637f82,18,43),(0x12c8784afa2308aa14,20,43),(0x817e956491ac9e57e,20,57),(0x6e73ca0146bd3789d8,22,28),(0x2710b39a878797928c,22,34),(0x3cc0f1c7f559cd8588,22,35),(0x10ad83062ae461386,22,43),(0x1489ac73cd1a5e9b10,22,44),(0xcee5f2a0ac238756,22,50),(0x120baab084ee29d7086,22,56),(0x245f18c82c16e40f88,24,25),(0x99770a102acaf0878,24,36),(0x4385b5ddcce1565b84,24,47),(0x6a22f649cfe4dec4a8,24,57),(0x54bc686ed8a8e97780,25,45),(0x55bc05f24bbdb17dcc,25,48),(0x145c8a0dd17a918731c,26,35),(0x68852de32ddfc2dcea,26,45),(0x167e509d287fac9f2,26,47),(0x861b3a87ca4954f73c,26,48),(0x1e07138cf6afed6be,27,43),(0x14c3706d9b6456f45f4,28,29),(0x4c6ce4859cd0bde42c,28,34),(0xf20896cdf7dd374abc,28,36),(0xb4380cee3d1ec498,28,43),(0xb37aef5299998728c,28,54),(0x1e8fdd08307754e4e0,29,43),(0x88690f1fbcfcc7e2c6,29,44),(0x16b29851d8af9c1cfc,29,51),(0x1d029d86e73fc82296,30,56),(0x2951900f45f6cf19a2,31,52),(0xe91eec682fad55ea8,31,54),(0xabc0c02409de62588e,31,57),(0xde7ddc3c1282f19b68,32,36),(0x255f63911f287c4e4c,32,54),(0x9f6777f85b19b4e5c4,33,35),(0x535f520dbba271a64,33,43),(0x39fa2f1642af0940be,33,45),(0x561a03d220924c1686,33,46),(0x38717e2657e438cb6c,33,57),(0x2c38713b879ca84b4,35,38),(0x4b12ab999c400f44fa,35,39),(0x14eea4ba1cea44805e,35,41),(0x199981792eab95f77c,35,42),(0x299abad6f91e544882,38,46),(0x28d79d031396ea267c,38,57),(0xe67b01192fb8ddc,39,43),(0x762b2626dca2beba5,39,45),(0x1cb83dec765ac6259e,39,48),(0x2e4b6e7aad4bed27d,39,54),(0x117832a87f31cc063e2,40,51),(0x3f8fbbaacd909a45,41,43),(0x201a04029c990d00d1,41,57),(0x51f5b72473fa464d,42,43),(0xcb1a2d26e373930ae,42,44),(0x9bb367c4a6920cb48,42,48),(0x4be971c8f57a374dc3,45,47),(0xab70ab02b677546fd5,47,55),(0xf74378b76066b70174,47,56),(0xfa8d6759837eaf4ffb,50,52),(0x67e2602ab1a6ad34a,54,54),(0x69288863df061172f0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2432 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2432

namespace W113Vega13.C04.N2434
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2434
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2434.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xbb5bae65c0fc920f1130c,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202013102]⟩,⟨2,0x36d0c90801139447834c94,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,0xc21b067f2bdd25fd8aaffe,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,0x43f8ffd4c1cd3f31044956,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x11baed456df150d14ec8ae,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13502013302]⟩,⟨2,0xabc8e0ca3f2153b284086,0x1110010200111,[.raw 2 0x15f7fd5 29 0x53a053705360a320a2d052c0a230a22021902160210040d1419013302]⟩,⟨2,0x100f35b1c9f49f66e4e31c,0x1200110101100,[.raw 2 0x1fd775f 10 0x1370130012e06013902]⟩,⟨2,0x2466ce038f8a4afd0bb9e,0x110011000210,[.raw 2 0x35f5ff7 31 0x134021439143614351430322d012b2828021d021c141802160a12020e5f1b]⟩,⟨2,0x51f906eadde7812ec0966,0x100101211000,[.raw 2 0x37ddd7f 17 0x12e0205360532021d0219021804160a0d]⟩,⟨2,0x164d7dc3cc4073fb99a25c,0x200101111000,[.raw 2 0x3fdd57f 6 0x12e02013502]⟩,⟨2,0x28f95af0a6104412803264,0x110001020111,[.raw 2 0x35fdfd5 10 0x1390134012d06013102]⟩,⟨2,0x3083c9c8f55e30652c576a,0x110200001110,[.raw 2 0x35fff57 17 0x13a0205360532021d0219021804170a0d]⟩,⟨2,0x3132d6c84c346c4f416128,0x110100001120,[.raw 2 0x35dff5f 24 0x13a0203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0xf61b76c2d3e834f122780,0x111001020011,[.raw 2 0x357dff5 10 0x1390201340131012d06]⟩,⟨2,0x312fdaba4d73377f4548e6,0x211001010011,[.raw 2 0x3d7ddf5 10 0x1390201370130012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2434.length) := [(0x167b69ebd25827fa416ae08,12,14),(0x16b49bda9d31c73979172c,13,13),(0x22dfe56d8b22a6e3f1d0e4c,13,35),(0x1056ee600a67ef3e1c68a,13,43),(0xbe8a6941134a29ca5831e,13,58),(0x2eb3d8df88701f21840df4,14,14),(0x9e4389cba5e037b5afb4f0,14,35),(0x1d5247c52ca53777871c2,14,43),(0x1e5d915498e1154f2d73f6,14,46),(0xb2b7d665dc0d73dfc73178,14,48),(0x590bb597c772e2d7584f0c,14,52),(0x12faec5620203e8d9b8ed3a,15,45),(0x78fa948964275656155030,15,52),(0x1bf59f8757120bfa5682340,16,45),(0xe24cf367b43c438006448a,16,52),(0x26333778f3932fec0f03f0,17,58),(0x12adb8408eff1e1c4c170c,18,18),(0x1a8907b4d050770a54ba8,18,43),(0xacbc7e67fbdc1f767f71d8,18,45),(0x4d2b3b8574005702658900,18,48),(0xba45f55e4a5f5770509bda,18,57),(0x92b3b6777dcea9d5c5b440,19,35),(0x706b100614124b5cc5f1c4,19,58),(0x4b67420c7e31781bcd307c,20,34),(0x18de74b52bc5345d9a2894,22,22),(0xd5aa87829df540d660ecc8,22,34),(0x68d715b8fe2d07a31095a,22,43),(0xfd8c97d30a6853086d73f6,22,44),(0x279e817d0ed2e5e3baa346,22,50),(0x112e581af6c6e2e5a5ec788,22,56),(0x2c7cbfe53c11114fdf5434,24,24),(0x20610c9003a4899a43a0d84,24,36),(0x4a2ad3a1d92267f71b4c,25,43),(0x1098deca52b1a611da526b4,25,45),(0x7d6c64e2e5892cf8632714,25,57),(0x204231eed19fc4e9037f4e,26,48),(0x6e8665e2f4f5f9bae87dd0,26,54),(0x93bc41419e03f86c227b1a,26,58),(0x6af09399196387eb2f1a34,27,54),(0x849782128b646608315e70,27,58),(0xb25ba2d63e99f5847617ac,28,34),(0x6db59c6df949616d953848,28,36),(0x5ea0fa1080675f1235b6d8,28,54),(0xbd081e5369ebc0d7aaed60,28,58),(0xa533c671e0521f6c716518,29,36),(0x43894e315bb59287b65c70,29,51),(0x481b96fac4a13150303e28,29,58),(0xcc1b58e24e7a5498b56246,31,50),(0x603b5af50c9c22c7d3e36,31,52),(0x2bfebd6aef3b22417f0f18,31,54),(0x8b0e60c3e7200b89e25194,32,36),(0x6fcb5e69252e3bcd72a074,33,35),(0x1e97723d30c575342950e0,33,45),(0x11cdb47ec3f474357c1032e,33,58),(0xbea89d0fadd7b4ef078a44,34,51),(0x414ddca3d6882606be1afa,35,39),(0x1404e8ae3758d029537850,35,42),(0xc44845b6b3ecbbf764058e,36,56),(0x73eea5d9eeede732208b3,38,45),(0xf7bf5381b3fdc71346cee,38,58),(0x13ce8b5201192916c7eea3,39,58),(0x167bdb1de600afc38edafc,40,40),(0x1acadf8ebd085a64fc4dd30,40,51),(0x21510f39d0d401ae5abea9,41,45),(0x173db998077fa6478f8570,41,52),(0x15b308d59e309cfb27e26f,42,44),(0xcdb1441c371302e4cebf6,42,51),(0xb5c82cf10acb932d40fe6,42,52),(0x1120be3cc453b4da67c7a,43,43),(0xbdfdb74f46b4f76b75974,43,48),(0x8df8c927935e07b4617bd,43,49),(0x612f79adc029eeabba126,43,53),(0x1a59e5dfad964fb9ebcf09,43,54),(0x197c25d5fa02f5a4823cb22,46,57),(0xf3576caafed4d075ac1ad,47,55),(0xb5a84955e899cd87c1965,47,56)]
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
theorem conclusion : AffineWireTree.Solves t2434 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2434

namespace W113Vega13.C04.N2436
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2436
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2436.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,72000,0x1210010001111,[.raw 2 0x1df7f55 10 0x13b0201390137013306]⟩,⟨2,0x3d257,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13b02013302]⟩,⟨2,22324,0x1110010200110,[.raw 2 0x15f7fd7 32 0x283b05375a365a342831022b64235a22121902161610020f160d01c31b012802]⟩,⟨2,0x264b6,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,0x18f33,0x1000110121100,[.raw 2 0x1fd775f 10 0x1340131012d06013902]⟩,⟨2,62543,0x1101112000,[.raw 2 0x3f5d5ff 6 0x13302013b02]⟩,⟨2,16052,0x201101110000,[.raw 2 0x3f5d5ff 10 0x1390137013306013b02]⟩,⟨2,13876,0x1010010201111,[.raw 2 0x1df7f55 14 0x130022402230601390137013306]⟩,⟨2,35417,0x200101111000,[.raw 2 0x3fdd57f 6 0x12e02013502]⟩,⟨2,91333,0x100101211000,[.raw 2 0x37ddd7f 21 0x12e02193a19361932012b01290a1d0a181e164b11]⟩,⟨2,3921,0x111001020011,[.raw 2 0x357dff5 10 0x1390201340131012d06]⟩,⟨2,0x2a3e6,0x112001010011,[.raw 2 0x35fddf5 10 0x1390201370133013006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2436.length) := [(4821,0,0),(9381,0,1),(8819,0,2),(8284,0,3),(8854,0,4),(9460,0,5),(9055,0,6),(9740,0,7),(9334,0,8),(8689,0,9),(9239,0,10),(8446,0,11),(8908,0,12),(0x1b49f,0,35),(0x14f21c,0,36),(76050,0,43),(0xcda72,0,46),(0xa83cf,0,59),(4752,1,1),(9084,1,2),(8503,1,3),(8735,1,4),(9278,1,5),(9104,1,6),(9345,1,7),(9018,1,8),(8914,1,9),(9140,1,10),(8761,1,11),(9073,1,12),(4596,2,2),(9397,2,3),(9127,2,4),(8823,2,5),(9114,2,6),(8933,2,7),(8952,2,8),(9229,2,9),(9002,2,10),(9311,2,11),(9109,2,12),(4896,3,3),(9340,3,4),(8966,3,5),(8845,3,6),(8660,3,7),(8919,3,8),(9454,3,9),(9023,3,10),(9508,3,11),(9186,3,12),(0x4eba4,3,52),(4591,4,4),(9119,4,5),(9039,4,6),(8826,4,7),(9000,4,8),(9286,4,9),(9083,4,10),(9320,4,11),(9208,4,12),(4503,5,5),(9208,5,6),(9274,5,7),(9264,5,8),(8871,5,9),(9052,5,10),(8939,5,11),(8948,5,12),(4490,6,6),(9367,6,7),(9193,6,8),(8943,6,9),(9122,6,10),(8827,6,11),(8983,6,12),(4201,7,7),(8783,7,8),(9196,7,9),(9077,7,10),(9254,7,11),(9366,7,12),(4499,8,8),(9179,8,9),(9118,8,10),(9151,8,11),(9271,8,12),(4550,9,9),(9006,9,10),(9105,9,11),(8940,9,12),(4549,10,10),(9067,10,11),(9043,10,12),(0x2e587b,10,44),(4579,11,11),(8930,11,12),(4450,12,12),(0x2423cf,12,45),(17076,14,43),(10797,15,43),(14013,16,43),(11210,19,43),(0x12bff1,24,36),(0xa0505,24,48),(0x13d074,24,51),(37084,25,35),(5523,25,43),(0x3b06f,25,45),(92471,25,59),(0x50d8f,29,35),(0x5a978,29,46),(0x27d0a,31,47),(0x2d9f4,32,46),(0x341e8,34,35),(0x1bb1a5,34,36),(0x9fa0b,34,47),(0x145cf6,34,48),(0x475c8,34,54),(0x2f3e19,35,36),(0x1d1885,35,44),(0x280721,35,49),(0xbde6a,35,55),(0x63524,35,56),(0x2972b2,35,59),(0x18d7e,36,43),(0x294ee1,36,44),(0x2c61bc,36,48),(0x12e01c,36,55),(0x29da95,36,56),(0x135452,36,59),(0x4c723,40,46),(6314,43,45),(34838,43,52),(2282,43,53),(0x202d6,43,54),(26467,43,55),(71687,43,59),(0x287ca,44,44),(0x1298f4,44,59),(0xc955f,45,46),(0xa3ca0,45,47),(0x2bf68c,45,49),(0x51428,45,51),(0x19a7cb,45,52),(603,46,46),(0x1e77c6,46,54),(0x4536a,46,56),(0x160223,46,57),(0x59543,47,50),(36387,47,56),(0x3b0e0,48,48),(0xfb7e6,48,52),(0x174e57,49,52),(0x1b9eb,49,56),(0x13dd12,51,51),(0x3e584c,51,52),(0xde070,51,55),(0x159b52,52,52),(12582,52,56),(0x493fe,52,58),(0x1d084c,54,56),(0xa1b72,56,59),(0x4a8ae,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(97936,![2,1,-1,0,0,1,-3,-2,1,1,3,1,-4]),(292,![13,2,1,1,-6,1,11,-40,-17,14,-2,20,16]),(1041,![27,8,-9,-40,-16,7,11,-7,24,2,6,-31,12]),(0x323c6,![2,1,0,0,0,0,0,-4,0,1,3,1,-2]),(419,![40,21,-20,-40,-13,16,8,24,8,-18,6,-24,-4]),(2140,![20,22,-14,27,16,-40,19,5,14,-15,-13,10,-16])]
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
theorem conclusion : AffineWireTree.Solves t2436 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2436

namespace W113Vega13.C04.N2439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xda64680e6632fa9de95c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,0x2e8432584b3fc00affb8,0x1200110101100,[.raw 2 0x1fd775f 8 0x137020304013902]⟩,⟨2,0x12af8ee5da5f4ff351064,0x1002110101100,[.raw 2 0x1fd775f 10 0x1370133013006013902]⟩,⟨2,0x551591ed5438f705f758,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,0x43a42bc3169fc4d040e8,0x110012001111,[.raw 2 0x35f7f55 10 0x132020304013b020c04]⟩,⟨2,0x47027e9a7ff860c3db70,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x1cc957f03a49e8d6f73c,0x1110210000111,[.raw 2 0x15f7fd5 8 0x135022404013302]⟩,⟨2,0x4b70cb00fecae21503a4,0x1110210001111,[.raw 2 0x15f7f55 10 0x1350224020306013b02]⟩,⟨2,0x43629e47d729120c604,0x1110010201110,[.raw 2 0x15f7f57 16 0x1340222020c020308013c013b013906]⟩,⟨2,0x20d2c2ff5cf7bb78f2ec,0x102111100,[.raw 2 0x3fdf55f 12 0x1340133012d06012c020c04]⟩,⟨2,0x63fe62e818c50fe357c,0x1101210000,[.raw 2 0x3f5ddff 27 0x13b02373d323c0a32372e052d022b021a1816021204102c0d4117]⟩,⟨2,0x2bfd280225896fe109b2,0x110100201100,[.raw 2 0x35dff5f 24 0x13d0203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x22407bd197acf1981620,0x1011010200110,[.raw 2 0x1d77fd7 33 0x1963b019636019634019631072b012901260182163c0d02c513013c0139012e06]⟩,⟨2,0x45bed4cf08d7242b4420,0x1101211000,[.raw 2 0x3f5dd7f 33 0x133025a3c233937364b320a2d022b642301822204160213021216102e0d01af1b]⟩,⟨2,0xb57301e612b130491fb0,0x112001010011,[.raw 2 0x35fddf5 10 0x1390201370133013006]⟩,⟨2,0x3a3f4b9b22d3e41caa1c,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202013102]⟩,⟨2,0x51d4d1de66ac72cbe150,0x102110100,[.raw 2 0x3fdf5df 14 0x13b0134012d06012c020c020306]⟩,⟨2,0x228d15a97fbdc96fdc20,0x110100200110,[.raw 2 0x35dffd7 13 0x193d012b01291907013a020304]⟩,⟨2,0x4ee150bcf9beabca395a,0x110100201110,[.raw 2 0x35dff57 19 0x143d142e012b081d021c08160a102d0f013a02]⟩,⟨2,0x158c19140ef0c962412a4,0x110100101200,[.raw 2 0x35df77f 25 0x13d02053b0a3a0a380530012b02180212020e020d0a0c0f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2439.length) := [(0x101d8ccb7645384c87850,3,38),(0x1b5d08bd38cb2644dfa0,12,17),(0x2ddd7ef2e97f5d7739750,12,18),(0xd0083e81af351b26cbc0,13,13),(0x728de5039c403f52eff4,14,52),(0x1002aee853f3584bba60,15,43),(0x3a3118713678a340f546,16,43),(0x19f122c3c2a9c9aa4e8c8,16,45),(0x44b0a21e883f80b160a4,16,48),(0x1f0fb4ca91d9d3a03ee80,16,56),(0x1474c17ed0c383503008,17,43),(0x116c5a23dc06e37f76264,17,46),(0x26b8ce5be67810992e38,18,18),(0x11101dd2a12792a2f47f4,18,54),(0x1effa61a93453539b038,20,56),(0x9d8792a0109634fda538,21,60),(0x582147ee8e97c4a21e68,22,44),(0xdf9f3df0ee3632ced880,22,49),(0x7e43552b0f056137cb90,23,25),(0xdea89161cf2417b2612,23,43),(0x27eae6b2483d0ece6ddc2,23,60),(0x6a0ba0d99c6304c7f968,24,24),(0x63225845147c3bbee3a,24,43),(0x227a2a17a991b41872494,24,45),(0xca882c70c8287ae2da8c,24,47),(0xa29cc2f27ef9013453fa,24,51),(0x20b9bdb9b6cd42c1123d4,24,60),(0xc1bec71714185ff829d4,24,61),(0x11f8ed629e18f92bf2b8,25,25),(0x68437a96fc3e510fb74,25,43),(0x1162f22cc89bb3e883688,26,36),(0x6c110fa03d57f43530c,26,43),(0x2755bf540261c1400550,26,49),(0xe846270d20bcb10404f6,26,60),(0x1094d3ba4006be73ea32a,27,61),(0x31fbeedf91202e7adf420,28,36),(0x11099e726874a2ba02188,28,46),(0x3db49915d82c1358d9d8,29,44),(0xf2eb852969518c5e7a70,29,46),(0x340fdbb118f115f334678,29,61),(0x10a2b4be07d1b02df488,30,43),(0xaac50d6e5f57e4bb4874,30,48),(0x2567f7f48da0b4703e9be,30,60),(0xd3ebdf0ed60c5724ca38,31,48),(0xd36576c5b35d8a4a248,31,56),(0xef398d8b90337f7f551e,31,60),(0x821cbc24a9464d0f8662,31,61),(0x495b5e71f1b8efad73fc0,32,36),(0x16d11a4de834ba8d778f8,32,49),(0xa1e5d106bcd2af633460,33,36),(0x18efc1582dbc84ced0fc,35,39),(0x11ba532135dcb9901f80,38,48),(0x53bcab8aa5484a4b374a,38,52),(0x1afcd8a2cd31b1b8d06f,38,60),(0x12a46c57e1959271b338,38,61),(0x72833b96bf8d8ed94,39,43),(0x24b3daa34f25f341970e,39,48),(0x885966db8548647c3cf,39,51),(0x16568455aa32ef2f4dca,39,59),(0x125f7c082d5c7924c7a2,39,61),(0x1f293720cb5b4e1b2f82,41,48),(0xc48c451068dd11cecdb,41,60),(0x4090fdf0de127cdb019,42,43),(0x1500b2fe10a081ab9958,42,52),(0xe73c6f17b9b2babf05,42,60),(0x3a74f5a10fc05d601b,43,43),(0x306520eb519abf62bae,43,55),(0x221c54dbd2ec15bdd06,43,60),(0x1fecb139cd99027bac248,47,55),(0x32eadd26fc8a914a7155,51,51),(0x2dacb34e8c52ed3c372f,51,59),(0x7b44570ba22e1cafd1330,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2439 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2439

namespace W113Vega13.C04.N2441
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2441
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2441.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xf2884af1b1e34a21425a,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,0x4bd062f3f971b78bc7a8,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x3254a378312bfb1360d2,0x1110010201110,[.raw 2 0x15f7f57 33 0x283e2d372d3605340530022b78231a10020f260d02f20301a017013c013b013906]⟩,⟨2,0xad0af88f243aa2ed3992,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,0x208787d8330f3b409108,0x110012001111,[.raw 2 0x35f7f55 10 0x132020304013b020c04]⟩,⟨2,0x30144753798e3bfabec4,0x1000102111100,[.raw 2 0x1fdf55f 12 0x1340133012d020c08012c02]⟩,⟨2,0x3f5fbadc60698e2265f8,0x1110210000111,[.raw 2 0x15f7fd5 8 0x135022404013302]⟩,⟨2,0x79c3a13a213de5f61d2,0x1110010200110,[.raw 2 0x15f7fd7 28 0x283e2d372d3605340530022b78231a10020f260d320301a017012802]⟩,⟨2,0x41bf5954ae610202b6ea,0x1002110100100,[.raw 2 0x1fd77df 12 0x13b01370130060139020304]⟩,⟨2,0x7175f46fffdec30ed772,0x1010010200110,[.raw 2 0x1df7fd7 31 0x13e020c040a3c0a39053805370f2e142c012b05280a1c021a06180a122d19]⟩,⟨2,0x1cd4977c6b7799044ad0,0x1000110100120,[.raw 2 0x1fd77df 41 0x643e01963d01af3c193b01e13601fa31642e01c82c112b022702ac24141901960c03901b0139020304]⟩,⟨2,0x81400d4e58865718a18e,0x1000110101120,[.raw 2 0x1fd775f 39 0x643e01af3c1936193301fa3101962e01c82c112b022702ac24141604a60c01fa0303901b013902]⟩,⟨2,0xe3a6a64d47a4b61fa13c,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13b020132020c020306]⟩,⟨2,0x2a10ee88e8370325a6dc,0x1101210000,[.raw 2 0x3f5ddff 30 0x13b023c3c2339193605351e32052d012b462332221010160d01aa035f19]⟩,⟨2,0x4d25161bdb2a98852c2,0x1011010001211,[.raw 2 0x1d77f75 21 0x13002193b193919371932192e192d012b01263211]⟩,⟨2,0xbfc24685f43ac300a0a,0x1100120101100,[.raw 2 0x17df75f 19 0x137020304013e013d013b013901380130020d]⟩,⟨2,0x6e59c9bc133b0dc8fe2,0x1100120100100,[.raw 2 0x17df7df 19 0x13702013e013d01390138013301300203020f]⟩,⟨2,0x240879437a2eb05d9c64,0x102111100,[.raw 2 0x3fdf55f 12 0x1340133012d06012c020c04]⟩,⟨2,0x611ddcb787b39e48a958,0x111001020011,[.raw 2 0x357dff5 10 0x1390201340131012d06]⟩,⟨2,0x640d225cb5e5e13546b2,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201340131012d06]⟩,⟨2,0x6052db77ebd64d6cc3aa,0x111001010021,[.raw 2 0x357ddfd 39 0x13902643e01af3c1936193301fa3101962e01c82c112b022702ac24141604a60c01fa0303901b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2441.length) := [(0xc168750f3ba0514e6ba6,3,38),(0x1b3912c005b6c0e4ac1ec,13,13),(0x10663994c34cac0205f0,13,43),(0x22bc128aade095871eeb6,13,48),(0xe8d14e2a33c6bfee7734,13,54),(0x1cf5122f5bb2edb2d6a8,14,43),(0x72cd0245d8c01800b930,14,52),(0x2776035d12ae47a0a432,14,54),(0x7f022b645b6a491c740e,14,55),(0x19a9df3b3176f4fdaec,15,43),(0x19fb4982ce6ae3a919418,15,45),(0xea966cd52028143281cc,15,46),(0x1ce4b514a4ed64ee8381e,15,62),(0x19d83e74fa86a9283302,16,43),(0x118fd4c7f00af98d0ac48,16,45),(0xa145ba228fe60bf03c42,16,62),(0x6781822fab7b22cd09e,17,43),(0x9dcd42c39a8df58da7a4,17,46),(0x5e8b743109406f45c700,17,54),(0x97b4346cd1b8f3578ee0,18,18),(0x1722c21ab9be2bcf6152,18,43),(0x2fa45b43e44e4141f06,19,43),(0x9838bfcdde504b1952d4,19,54),(0x76974b54d0818f1937c,20,43),(0xde439f722aa9bb79f068,20,46),(0x13382dbb2cdd50b6e175e,20,62),(0x3208cdd5d845cbc49038,22,49),(0x1677e5051c821f670f4,23,43),(0x29bb2027658c6f4efc4,24,24),(0x11ab4d7abfa1f9ca5dba,24,43),(0xd35e3436895b12ab6ba0,24,60),(0x134234f69ee29423bd63c,24,62),(0x148ed4db3baaa4585b0dc,25,48),(0x468dfdfb978191ef4c46,25,61),(0x82566c236af643f0724e,26,60),(0x42af7e43f766dfa4053c,27,54),(0x175e7e4a285d70430daa8,27,60),(0x1eb546e43615eb3cabbcc,27,62),(0x1264e59ede0dd15f002e,28,46),(0x249eaf856d1fc15cd6310,29,46),(0x106866deb922dd773e01e,29,62),(0xd1e56f07c1059069d838,30,48),(0x1646326b77090451e6724,31,48),(0xd3bcb709f10375aab188,31,54),(0xe359342284a4205001b8,31,56),(0x929569340d8f48e64ba0,31,60),(0x540cd6192ada055c92fc,32,36),(0xbb5398ed58173d7ffab6,32,55),(0x147690a2b03d91ec97138,33,36),(0x1f3c80533bf34be31080,33,43),(0xfd13b9a01a67065c3242,33,54),(0x1151f8d491678037d9414,33,56),(0xe8e1e3ea7109ddd498a,35,41),(0x83f3595ca6dda2d43a6,38,48),(0xfcd787fa4811ef8b56a,38,55),(0xc38cf053e93ec800886,39,48),(0x2ad2e8dd7190895eea8a,41,45),(0x3b22164f47d422ebcc1e,41,46),(0x2238472a46ae8497c82d,41,60),(0x36564d04a7b220955206,41,62),(0x63c97d9a2c288b5cce,42,43),(0x9e37fab17f907046dd1,42,60),(0x10ff84ed19969b1bb75f,43,45),(0x186db431086f91a25ad95,45,45),(0x9f4df7895481ad9ab67c4,45,49),(0x641cd30548606f18c8ad,50,54),(0x39148d2cb133ae8acfb,52,53),(0x2a150d1f943a38ef5e3,55,55),(0x7650700bb66bccfe700a,56,56),(0x51b1817efc91a40297634,59,59),(0x5fe18626e1ddcf2051bb,62,62)]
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
theorem conclusion : AffineWireTree.Solves t2441 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2441

namespace W113Vega13.C04.N2442
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2442
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2442.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x115d6f66,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,0x4384f32,0x1200110101100,[.raw 2 0x1fd775f 8 0x137020304013902]⟩,⟨2,0x5170503,0x1000110121100,[.raw 2 0x1fd775f 10 0x1340131012d06013902]⟩,⟨2,0x5d16ca4,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x3752b08,0x1110210001111,[.raw 2 0x15f7f55 31 0xf3e053c0f3805370a3614300a2c012b1e2414220410040d1403231b013b02]⟩,⟨2,0x5475c15,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13502013302]⟩,⟨2,0x514a98d,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,0x1dabc97,0x1200110100100,[.raw 2 0x1fd77df 8 0x137020139020304]⟩,⟨2,0xa15fbee,0x112001010011,[.raw 2 0x35fddf5 10 0x1390201370133013006]⟩,⟨2,0x349e4f,0x2110100100100,[.raw 2 0x35df7df 8 0x13602013d020304]⟩,⟨2,0x1261242,0x100101211001,[.raw 2 0x37ddd7d 33 0x13c0139012e0601963b019636019634019631072b012901260182163c0d02c513]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2442.length) := [(42817,0,0),(84001,0,1),(83169,0,2),(84062,0,3),(84011,0,4),(83976,0,5),(83589,0,6),(84450,0,7),(83997,0,8),(82861,0,9),(84499,0,10),(85503,0,11),(83352,0,12),(42281,1,1),(84062,1,2),(84017,1,3),(83314,1,4),(83984,1,5),(83672,1,6),(84303,1,7),(84059,1,8),(83610,1,9),(84324,1,10),(84638,1,11),(83363,1,12),(42295,2,2),(83993,2,3),(83698,2,4),(83544,2,5),(84640,2,6),(83993,2,7),(83614,2,8),(83915,2,9),(83702,2,10),(84006,2,11),(84689,2,12),(41954,3,3),(84083,3,4),(83945,3,5),(83859,3,6),(83850,3,7),(83915,3,8),(83882,3,9),(83861,3,10),(83863,3,11),(83898,3,12),(0xaf043b6,3,14),(0x22f0290,3,27),(0xf31f59e,3,40),(0xb262ee27,3,56),(43592,4,4),(83101,4,5),(82880,4,6),(84309,4,7),(83095,4,8),(83029,4,9),(83124,4,10),(84784,4,11),(86317,4,12),(42449,5,5),(83583,5,6),(83359,5,7),(84868,5,8),(85146,5,9),(84544,5,10),(82754,5,11),(82341,5,12),(42954,6,6),(83759,6,7),(83535,6,8),(84029,6,9),(83530,6,10),(83656,6,11),(84789,6,12),(42300,7,7),(83412,7,8),(82749,7,9),(83771,7,10),(85323,7,11),(84190,7,12),(42425,8,8),(85081,8,9),(84480,8,10),(82664,8,11),(82396,8,12),(43176,9,9),(84195,9,10),(81189,9,11),(82817,9,12),(0xc474d43,9,46),(42279,10,10),(83674,10,11),(82453,10,12),(43484,11,11),(84789,11,12),(43659,12,12),(0x178b3dfb2,12,35),(0x7e472a6,13,35),(0xcae6233,13,48),(0x3d8ddc5,14,48),(0x12588437,16,35),(0x1d37e96,16,43),(0x10da9828,16,60),(0xf184d9,17,43),(0x8a1066a,17,46),(0x5a8d637,17,48),(0x71eda,18,43),(0x169e9424,18,48),(0x1a00d,19,43),(0xa76bce,20,43),(0xb740d2a,20,60),(0x25f1b2e,21,48),(0x2567633,22,52),(0xb653480,24,36),(0x3024e4ec,24,60),(0x354c176,25,52),(0x22df6482,25,60),(0x308db559,26,46),(0x938146e,26,48),(0x2a763431,28,46),(0x13e0d705,28,48),(0x13dd0716,28,54),(0x1a756b6e,29,46),(0x5b37471,30,48),(0x2aaf62a,31,35),(0x7ca343,31,43),(0x3bf818af,32,36),(0xaa4fcfa,32,54),(0x1604ab2,33,35),(0x63cfe46,33,48),(0x3364e536,34,47),(0x525763e7,35,37),(0x14e73ca,35,39),(0x57841d,35,41),(0x32dbafa8,35,53),(0x10093f47,35,54),(0x6d6bcf86,35,56),(0x4a78e00b,36,45),(0x2cddbecc,36,52),(0x9868d1df,36,56),(0x56a71176,36,62),(0x2ab7c62,37,43),(59897,39,43),(0x12fcf0c,39,60),(0x1a605b6,43,45),(0x28d35e5,43,47),(0x21bb610,43,54),(0x2a5dbc57,44,47),(0xf726df5,45,54),(0x20b715c3,46,51),(0x3b8f44a7,46,59),(0x7cb25ecf,47,49),(0x2124be6d,47,60),(0x53cfa865,48,50),(0xcced9a2,48,56),(0xe4f649e,49,60),(0x498ccca3,50,54),(0x1d09e9f7,52,60),(0x1520ea79,54,54),(0x4cc84d86,54,56),(0x291d61b4,54,62),(0x6166e04,55,60),(0x34b807e8,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(12382,![2,-5,11,0,40,-19,-5,5,-19,-25,-7,14,32]),(0x1b6119,![33,12,-11,0,-30,15,-5,-10,15,2,16,7,-40]),(0x25709b9,![3,1,0,0,1,-1,0,0,-1,-4,0,4,1]),(0x136447,![32,9,0,0,8,-15,4,5,-15,-35,-4,40,15]),(0xe40ba,![29,10,-8,0,25,8,-29,-40,8,10,-5,-6,9]),(18839,![11,12,-9,0,28,-5,-40,17,-5,-22,0,28,-3]),(0x5cea6,![16,8,-11,0,-7,22,-27,-17,22,16,20,-18,-40]),(0xdcc86,![2,2,-1,0,-40,-1,19,33,-1,-20,17,25,-29])]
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
theorem conclusion : AffineWireTree.Solves t2442 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2442

namespace W113Vega13.C04.N2444
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2444
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2444.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x151c9f60448a077a08d8da4,0x1110210001110,[.raw 2 0x15f7f57 18 0x13c01370130022402030a013b012d012c06]⟩,⟨2,0xf4281e307a5fd9375ae06e,0x1110210001111,[.raw 2 0x15f7f55 10 0x1350224020306013b02]⟩,⟨2,0x9e1894e299d1205678f978,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,0x47802fbfd70c5180b8312c,0x110012001111,[.raw 2 0x35f7f55 10 0x132020304013b020c04]⟩,⟨2,0x28b83c9576e570148cad3c,0x1110210000111,[.raw 2 0x15f7fd5 8 0x135022404013302]⟩,⟨2,0x59ae6ae6825c5fb660aa4c,0x1002100110100,[.raw 2 0x1fdf5df 16 0x13c013b01370130012d0a012c020304]⟩,⟨2,0x10af89243ae3034e57c3d64,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13c0137012d06012c020304]⟩,⟨2,0x5df5f93144e8aa07fbb320,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,0x466c3f44434197ed6a55c8,0x1200100111100,[.raw 2 0x1fdf55f 12 0x13c0137012d020308012c02]⟩,⟨2,0x53025991d7cd79dd4d2140,0x1101210000,[.raw 2 0x3f5ddff 29 0x13b02193d193705321930412d3c2c012b28246e231010160d6e035a19]⟩,⟨2,0x49c24e4b352f35143629c,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13502013302]⟩,⟨2,0x23d7fee31476edda439afa,0x1110010200111,[.raw 2 0x15f7fd5 31 0xf3d19370a360f32282d232c012b28243c2314220a160610160d4b1b013302]⟩,⟨2,0x12a61989511f27a195efe50,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202013102]⟩,⟨2,0x114405a6933d9485c3f035c,0x1002110101100,[.raw 2 0x1fd775f 10 0x1370133013006013902]⟩,⟨2,0x50fe1fd03d78c79f083b4c,0x120100101100,[.raw 2 0x37df75f 12 0x13d02013c013a0130022408]⟩,⟨2,0x22888905042308f21157e6,0x110100200110,[.raw 2 0x35dffd7 13 0x193d012b01291907013a020304]⟩,⟨2,0x11137c530214b0227f1332e,0x110100201100,[.raw 2 0x35dff5f 24 0x13d0203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x175f1e3e72cfd649d73cc0,0x2101111000,[.raw 2 0x3fdd57f 6 0x13302013502]⟩,⟨2,0x35ad675ca8084abd0881f8,0x1001120111001,[.raw 2 0x1f5f57d 10 0x131012d012c06013402]⟩,⟨2,0x45e2df2060df262efbdcb0,0x110201010010,[.raw 2 0x35fddf7 12 0x13c02240401370130012806]⟩,⟨2,0x2c43626b1beb427da93a40,0x110001020111,[.raw 2 0x35fdfd5 10 0x13c0132012d06013102]⟩,⟨2,0xc45497983bfa9562594a80,0x111001020011,[.raw 2 0x357dff5 10 0x1390201340131012d06]⟩,⟨2,0x23ef0fb59b1ba4ebb9de250,0x110100101200,[.raw 2 0x35df77f 25 0x13d02053b0a3a0a380530012b02180212020e020d0a0c0f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2444.length) := [(0x116acffb64540aed46dbaa4,3,38),(0x1c3b63371a61a6cba8faf68,12,13),(0x55a5d75066ed81e16ae64c0,12,18),(0x25e09346587cff76eb4c718,13,13),(0x67dd65bceed9dfb63c34d2,13,43),(0x21e1e990ab465aca486540,13,48),(0x4e4cd8b3643e587ef509b0,15,36),(0x9fe561427212ef375cfce,15,43),(0x58ad977810ddc5a0b48ca4,16,43),(0x3c7cf6e6e39e5a47aebbdb4,16,45),(0xb54d6baad34775ae314c48,16,52),(0x17ef443b76e682d4796c908,16,56),(0x2ab191c22233d1572835bac,17,46),(0x6dc1fd2c8f1485546a1e78,18,18),(0x101695665bf42ef358dbaa,18,43),(0x197d481d517e675d9dbe4a0,18,54),(0xb827be647ac86dea74c3c4,18,60),(0x1895ef02fc6598458562ba,19,43),(0x14e8e88c1de3d251e7b17f4,20,56),(0x136bac75c7f8c8cbdd56b0c,21,55),(0x1b16b1b662cd7b021a1cf0,22,23),(0x1d9be5c147c73f8dfe1f78,22,31),(0x23b2a5a9055a9b1de282878,22,49),(0x928a7ae18f7588a2efcd48,22,55),(0x1149db6e3e5d4647efb1180,23,25),(0x83080ac2671ff1ed984270,23,45),(0x12100319b0a5c32caf48f60,24,24),(0x93bc683c37ca773e8e10,24,43),(0x2eea6c553600e36a29c2ce4,24,61),(0xb2a3075796f965846ef800,25,45),(0x9b353a2a64eb7aff9df4180,26,36),(0x23f40a99244188cb41cde4,26,43),(0x3f0a775896ffaf281de0ea8,26,48),(0x48af776e6e8c4e315e44,27,43),(0x3e9f0019a8bf16d51bfc218,27,61),(0x298d438216fc9ee2df65f4,28,46),(0x350dae6bc9d6a0c0aef3dc4,29,44),(0xdd0da08b7c3b3defa02660,29,46),(0x62e9e2a2c566b6d4c9a5d4,29,56),(0x1b1fe9ea9fb68ee10878a2c,29,57),(0x7f6ab0c912d9ca0bc775178,29,61),(0x49598eb1ae14001453f480,30,48),(0x163507655db7e7298c7b164,31,44),(0x16bdb8cb1cb84d70f429614,31,48),(0x1b123b288a72a779255bd8c,31,56),(0x78866b282edbe4749944b8,32,36),(0x1d34db3815e32fbf33511c8,33,36),(0x17ff83cbdf29d28796e104,33,43),(0x764323c6caef83408a3d34,36,38),(0xaffd48f81f9739e19c4e40,36,41),(0x3d727962ec605c0f33449,38,43),(0x8e177246bc2ded559d8b0a,38,48),(0x223a02dc70ac6d2de7e58,38,55),(0x33422427457678fc1b8f2c,38,61),(0x72bd1520ef019d29126d40,39,45),(0x5df5849089a20cf30fedb4,39,48),(0xd90e3b12bd703764a82164,39,52),(0x166edf66dc0243eeb00fc5d,40,59),(0x12b8d0721ac3ed4e29a5,41,43),(0x1039673f85b9da90c444c0,41,45),(0x849e10a0ca212680b6a772,41,48),(0x1b161470331ca0ddb412a6,41,56),(0x81384c743740a556893d3,42,43),(0x142c717b8a3d17e17cdaf7e,44,44),(0x7bdad0bca6ff3ef5aac3ece,46,54),(0x4e28e0f10b0d3c17bf296ca,47,55),(0x55ef3d1f99dd83a3dfa87e4,56,56),(0xfef383561c10f29896eadce,59,59),(0x108bb69f5fbd248b9217a4c,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2444 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2444

namespace W113Vega13.C04.N2446
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2446
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2446.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x67d8d34b2d615473e8eab8,0x110201000110,[.raw 2 0x35fdfd7 18 0x13e013601340133013002240c0131020004]⟩,⟨2,0x11577f67446180d5bdec0c,0x110101001120,[.raw 2 0x35ddf5f 20 0x13e0136013401330130022402030e013d022204]⟩,⟨2,0x435555ef179f32bfa6640c,0x110102000110,[.raw 2 0x35dffd7 18 0x13e013601340133013002240c013a020304]⟩,⟨2,0x27a8aa5c91fe8325c06fe4,0x110102001110,[.raw 2 0x35dff57 18 0x13e0136013401330130022402030e013a02]⟩,⟨2,0x27eb482e64568593d29ea8,0x1110210001111,[.raw 2 0x15f7f55 23 0xf3e0a380a3705361e301e240221021206101e13013b02]⟩,⟨2,0x8ba3d7f4317a6745df74,0x110012001111,[.raw 2 0x35f7f55 10 0x132020304013b020c04]⟩,⟨2,0x37de74084daaa8dada0c44,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13c0137012d06012c020304]⟩,⟨2,0x6fffed8046f500fdae95e4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,0x242c34bc83667202a94898,0x1002100111100,[.raw 2 0x1fdf55f 27 0x233c053b23361e3328300a2f1e2d022b021c221814127d17012c02]⟩,⟨2,0xde61fff408b983545e058,0x1000110121100,[.raw 2 0x1fd775f 10 0x1340131012d06013902]⟩,⟨2,0x823496b6e3af5b8f63ff8,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13b020132020c020306]⟩,⟨2,0x1c9f16ef95459acf26e6e4,0x1101210000,[.raw 2 0x3f5ddff 31 0x13b020a3e05380537053605320530052d0a24142304160410020d1403141b]⟩,⟨2,0x1dfd3d61c70e5ecaf11fe8,0x1110010200111,[.raw 2 0x15f7fd5 27 0x53e053705360a32052d0a240a230a2204160210040d1417013302]⟩,⟨2,0x24f61402f1fa80f7441f38,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,0x18273022b48916eff7254,0x1001010110021,[.raw 2 0x1f775fd 20 0x13d022204013e0136013401330130022402030e]⟩,⟨2,0x3ab770af36dc9a3b00aa14,0x1011010200110,[.raw 2 0x1d77fd7 36 0x193c01963b01af3601af347d31062b01290a191418018c160a143c0d02f719012e020004]⟩,⟨2,0x128ed0528f9059f05e4378,0x120101110000,[.raw 2 0x37dd5ff 17 0x13c013b0138013602240223020d013002]⟩,⟨2,0xd16694f6759ffcac139004,0x201001010011,[.raw 2 0x3f7ddf5 23 0x13e021e381e3723360534053101270c160a0f46035a13]⟩,⟨2,0x11bbde4e71fb77c3a92da8,0x102001010011,[.raw 2 0x37fddf5 27 0x13e021e3b05380537233605340a331e31283001260a1f0c164117]⟩,⟨2,0x16f284db0c248557f0510c,0x101001010021,[.raw 2 0x377ddfd 21 0x13e020534052f142402190216041402100a031411]⟩,⟨2,0xa7c8e51da64d5fef54974,0x1101001010021,[.raw 2 0x177ddfd 16 0x13e020c04013401330130022402220a]⟩,⟨2,0x85c2103ab1f1b55564d20,0x1101211000,[.raw 2 0x3f5dd7f 27 0x13302053e053705360a32052d0a240a230a2204160210040d1417]⟩,⟨2,0x1bc1da5e891bc90bcf3d6c,0x100101211001,[.raw 2 0x37ddd7d 36 0x12e020004193c01963b01af3601af347d31062b01290a191418018c160a143c0d02f719]⟩,⟨2,0x9e0059a91eb82a33302ec,0x110101010020,[.raw 2 0x35dddff 32 0x13c02240402933e0293370b2b01270a1f141a6e1701e6160a1203f40304d815]⟩,⟨2,0x128664ed3bfc7a83bc5ebc,0x1011012000111,[.raw 2 0x1d77fd5 17 0x13d013b0136013202300206020d012e02]⟩,⟨2,0xa4328125cd287d662959c,0x1211010000111,[.raw 2 0x1d77fd5 6 0x13502012e02]⟩,⟨2,0x635e36b1df8902196c368,0x1011010001211,[.raw 2 0x1d77f75 23 0x13002143e0f3b143a2837012b06211220021d02173c13]⟩,⟨2,0x19a5eab72023a8e82dfd20,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201340222020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2446.length) := [(0x72ac2d984ff18a14d9dd38,3,43),(0x19733f727ac83466c47c20,13,35),(0x40cb77795a1d2f7b998dc8,13,62),(0xcdc9238ddd197a53d16e8,14,60),(0xbe8a871a2020e6898a555c,14,62),(0x10c51d2b57c12ec471f89a8,15,45),(0x4b0397815781c19a8c27dc,15,54),(0x36ecd1e761defeabf8eec8,15,56),(0x5c5074897bb433e66a92e0,16,35),(0x18886453a4ff31e160abd04,16,45),(0x21bb10bc73eadd606b91b84,16,52),(0x9988837450cf67e190b54,16,54),(0xbeb60226bf30f4d008214c,17,46),(0x215d67ac307899753f04e0,17,62),(0x3e9d3428cabd17f7931398,18,45),(0xd2f5120ba0ef3a6721e388,18,62),(0xaf444d2677b5cc2a2af4dc,22,44),(0x560152ee692a7e87f46014,22,48),(0x23e3669df588e81f361140,22,56),(0x68de052a215e9299ab355c,24,47),(0xcd245d4f3331a35144d4a8,25,48),(0xb395e818bb518b5fb5f7ec,25,54),(0x747905c6f9484c7ef6f060,25,55),(0x6cec0990fb155e87d53628,26,54),(0xdd917d2d017f4dbb08057c,28,56),(0xcd6022377aa11f9a303088,29,35),(0x7616cbad31ad1a03034d80,29,40),(0xf8e2277e330c56918bc380,29,50),(0x1edb7b06424e58eaffe430,30,54),(0x2440dccee965c5381854e00,31,36),(0x5cbfdaf6664b320d354c0,31,43),(0x43ff0741ff289cfb24934c,31,56),(0x9da43c057de98727ae4e0,32,36),(0xdac9f1ce04246dd028f958,32,49),(0xf74fb86c1887aa649f1a58,33,54),(0x1a1f2e4242aa33785cc4ec,35,39),(0x48150f0325d08938d39b50,35,41),(0xf01a91ac3db0a87ea614dc,35,49),(0x75cf62a8e7eb77b7e4c964,36,38),(0x19c7cb258b0860d765bd5c,36,42),(0x13d50f13dfbeebb6268220,36,43),(0x1998cf34bf75964fb71990,38,48),(0xbf390f6261d196f4cae6c,38,60),(0x11c16df024d72cfce52be2,39,48),(0xa17ec4716c8d62a824102,41,45),(0x113376fc7b6ee61b30e004,41,48),(0xa400ee34f5cf69f32171a,41,52),(0x1768a7d96d8cbcbfd87978,41,54),(0x1b4e056b72b493f04b725,43,43),(0x39d66f549a6672814f11a4,43,44),(0x31d796959dc095e126203e,43,48),(0x2f1c6f45e4f61ed3432506,43,51),(0x5c483d95c80bc3f1eee472,43,54),(0xdf54273892e6488bc4e92,43,62),(0x1849da97f71e76ada4948ce,45,45),(0x4a91716ba9848f9fb728fa,45,49),(0x950396dd05fbe852fd0f5e,45,55),(0x16b6ffc46ef9eea284176a,47,49),(0x33b9630ed965b9172fc592,49,58),(0x97ada16b793962e7f222b9,51,51),(0x432e9ff8725de7ccfa52ec,56,56),(0x363d8c431bc5af530d4bba2,59,59),(0x62d8c864c042485a46b7cb,60,60),(0x29ad44e5c7563bc5d6e5b81,61,61)]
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
theorem conclusion : AffineWireTree.Solves t2446 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2446

namespace W113Vega13.C04.N2447
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2447
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2447.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2045c,0x1110210001111,[.raw 2 0x15f7f55 10 0x1350224020306013b02]⟩,⟨2,0x192d1,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13502013302]⟩,⟨2,36504,0x1200100110100,[.raw 2 0x1fdf5df 12 0x13c0137012d06012c020304]⟩,⟨2,0x471c3,0x1200100111100,[.raw 2 0x1fdf55f 12 0x13c0137012d020308012c02]⟩,⟨2,51705,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,15696,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,17461,0x1110010200111,[.raw 2 0x15f7fd5 31 0x193719361e320f30052d012b28245a23322204160c10160d6400691b013302]⟩,⟨2,5821,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1340222020c06012802]⟩,⟨2,33748,0x1000110121100,[.raw 2 0x1fd775f 10 0x1340131012d06013902]⟩,⟨2,96723,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13b020132020c020306]⟩,⟨2,18550,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,3820,0x1010010201111,[.raw 2 0x1df7f55 33 0x1300224022306233c3c3b19393c371e2e192c012b0c1c021b021a0a180c127819]⟩,⟨2,20781,0x1020110101100,[.raw 2 0x1fd775f 6 0x13e02013902]⟩,⟨2,22147,0x2101111000,[.raw 2 0x3fdd57f 6 0x13302013502]⟩,⟨2,0x24bc4,0x121001010011,[.raw 2 0x377ddf5 6 0x13902013e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2447.length) := [(13153,0,0),(25529,0,1),(25089,0,2),(26177,0,3),(26463,0,4),(26576,0,5),(26548,0,6),(26963,0,7),(26565,0,8),(26299,0,9),(26129,0,10),(25965,0,11),(26540,0,12),(0x1b8a8f,0,34),(0x1c9938,0,60),(13042,1,1),(27256,1,2),(26954,1,3),(25210,1,4),(26008,1,5),(26428,1,6),(25928,1,7),(26044,1,8),(26400,1,9),(26098,1,10),(26342,1,11),(26377,1,12),(13648,2,2),(26772,2,3),(25594,2,4),(26175,2,5),(25622,2,6),(26508,2,7),(26013,2,8),(25730,2,9),(26128,2,10),(25628,2,11),(25781,2,12),(12896,3,3),(26216,3,4),(26019,3,5),(26005,3,6),(25962,3,7),(26044,3,8),(25988,3,9),(25953,3,10),(25993,3,11),(25999,3,12),(0x29455,3,26),(13067,4,4),(26345,4,5),(26920,4,6),(26262,4,7),(26473,4,8),(26640,4,9),(26000,4,10),(26352,4,11),(26795,4,12),(15435,4,46),(13052,5,5),(26359,5,6),(25792,5,7),(26197,5,8),(26409,5,9),(26229,5,10),(26506,5,11),(26276,5,12),(12855,6,6),(26452,6,7),(26245,6,8),(25942,6,9),(26636,6,10),(26260,6,11),(25883,6,12),(12553,7,7),(26006,7,8),(26626,7,9),(26420,7,10),(27092,7,11),(26241,7,12),(13118,8,8),(26285,8,9),(26305,8,10),(26428,8,11),(26234,8,12),(12983,9,9),(26314,9,10),(25982,9,11),(26049,9,12),(12858,10,10),(25860,10,11),(26487,10,12),(12736,11,11),(26299,11,12),(12992,12,12),(0x63bd13,12,35),(0x6ecc11,12,45),(0x113f11,12,56),(0x5ab49,14,48),(0x60cf5,15,46),(0x895df,15,48),(16273,16,43),(0x3a600,16,48),(6649,18,43),(4687,21,43),(0x22216,21,46),(0x1d6a8,21,48),(0x5d4d3,22,35),(13980,22,43),(0x74e34,22,56),(0x25d90,24,36),(91581,25,35),(0x59154,25,48),(0x28f31,25,56),(0x47d19,27,46),(0x2ba24,28,34),(0x36ce6,29,34),(0x34b58,29,46),(23237,31,43),(0x5bdfa,31,48),(0xa52be,32,46),(0x61307,34,34),(0x1f6dd4,34,40),(0x15109c,34,45),(0x24ca53,34,54),(0x101cd1,34,57),(0x2ecdb1,35,36),(42513,35,43),(27582,35,45),(0x2c5f22,35,49),(0x25651e,35,55),(0xf6910,35,61),(0x38e3e,35,62),(43744,36,43),(0x343e34,36,45),(0x28dcfe,36,49),(0x7d80e,36,52),(0x2cb337,36,55),(0x3ff340,36,56),(11096,37,43),(892,39,43),(2367,41,43),(980,42,43),(91755,43,44),(14983,43,54),(0xa2897,44,45),(0x79d4d,44,54),(92538,44,55),(0x411df9,44,56),(0x7f43a,44,60),(0x1523a2,45,46),(0xcb98f,45,48),(0x8d37d,45,52),(0x1e37e,46,50),(0x190b6,46,53),(0xbc28f,48,50),(0xcb9d1,48,55),(0x186dcc,50,54),(0xccbc3,51,62),(0xa72fb,52,54),(0x1d004,54,55),(0x4f5f1,54,62),(0x5bef5,59,59),(0x77b75,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x28cec,![2,-1,0,0,-2,1,0,0,2,2,1,-2,-4]),(597,![24,18,-11,0,38,0,-40,-13,-7,-13,40,25,-28]),(165,![18,-16,21,0,-11,-15,14,-40,-8,18,4,31,7])]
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
theorem conclusion : AffineWireTree.Solves t2447 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2447

namespace W113Vega13.C04.N2448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x74e50,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,19908,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13502013302]⟩,⟨2,0x2cbb2,0x1001010200110,[.raw 2 0x1f77fd7 31 0x37381937193414311e2c012b0c190e180a1602106e15012e012d012c020a08]⟩,⟨2,0x25a6c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,92736,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201340131012d06]⟩,⟨2,71118,0x110101211001,[.raw 2 0x35ddd7d 31 0x12e012d012c020a0837381937193414311e2c012b0c190e180a1602106e15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2448.length) := [(3703,0,0),(8349,0,1),(7186,0,2),(7566,0,3),(8706,0,4),(7064,0,5),(7492,0,6),(7958,0,7),(6975,0,8),(7080,0,9),(7039,0,10),(8019,0,11),(8458,0,12),(51988,0,36),(0x83b01,0,46),(0x12124d,0,52),(3469,1,1),(7919,1,2),(7569,1,3),(6445,1,4),(7878,1,5),(7851,1,6),(7237,1,7),(8003,1,8),(7753,1,9),(8006,1,10),(7608,1,11),(6805,1,12),(3743,2,2),(7559,2,3),(8220,2,4),(7358,2,5),(7422,2,6),(7694,2,7),(7245,2,8),(7402,2,9),(7499,2,10),(7671,2,11),(8038,2,12),(0x2c8713,2,36),(0xce6ca,2,46),(3789,3,3),(7569,3,4),(7590,3,5),(7565,3,6),(7570,3,7),(7584,3,8),(7571,3,9),(7540,3,10),(7556,3,11),(7582,3,12),(0x3c8a2,3,21),(0x187b35,3,32),(56146,3,43),(0x1a98f4,3,53),(35534,3,56),(2403,4,4),(8568,4,5),(7890,4,6),(6696,4,7),(8484,4,8),(8561,4,9),(8033,4,10),(7421,4,11),(5568,4,12),(0x35ef80,4,36),(0x25f3a3,4,56),(3581,5,5),(7494,5,6),(7899,5,7),(7196,5,8),(7181,5,9),(7352,5,10),(7729,5,11),(8550,5,12),(3337,6,6),(7700,6,7),(7587,6,8),(7496,6,9),(7495,6,10),(8359,6,11),(7710,6,12),(3633,7,7),(7935,7,8),(7979,7,9),(7783,7,10),(7425,7,11),(6838,7,12),(0x2f0637,7,56),(3538,8,8),(7361,8,9),(7061,8,10),(7672,8,11),(8534,8,12),(3554,9,9),(7513,9,10),(7573,9,11),(8499,9,12),(3468,10,10),(7810,10,11),(8265,10,12),(0x785dd,10,45),(0xda2ee,10,46),(3292,11,11),(6893,11,12),(2686,12,12),(0x1985ee,12,35),(0xa9ec5,13,35),(0xbccd0,13,45),(0x48bcd,13,48),(86455,13,52),(25080,13,56),(0xaa1b4,14,35),(0x307e4,14,48),(28337,15,48),(0x5a347,18,35),(0x19c97,19,48),(0x3724e,21,46),(0x3ecd3,23,56),(0x2a4b81,24,36),(0x34db0,24,46),(68404,24,47),(20835,24,56),(0xef3e6,26,36),(0xb0b57,26,46),(0x1007e5,26,48),(0x23024,27,36),(0x1de73,27,46),(0x9b433,27,48),(0xc7ebf,29,46),(14982,29,55),(0x351f6,29,56),(1874,30,48),(75388,31,56),(0xa019c,32,36),(0x5988b,32,46),(0x11b0d2,33,36),(10565,33,54),(0x13002e,34,45),(0x15abe4,34,47),(0x1b5f94,34,49),(0x2159d3,34,51),(0x24ec2,34,54),(0x19482b,35,44),(0xf3af6,35,48),(0x1ad5b8,35,50),(0x16b653,35,55),(0x2759b,36,40),(18781,36,43),(0x3ff096,36,50),(68759,36,53),(44570,43,49),(10297,43,52),(51177,43,54),(18680,43,55),(0x1a23d,43,56),(0x1abed7,44,52),(0x65607,45,47),(0x1ff37,45,49),(0x2c7d7,45,54),(0xc495e,47,49),(28840,48,50),(0x14e136,48,52),(0x19a777,50,54),(2522,51,56),(0x3c526,52,54),(0x37789,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(485,![18,-23,13,0,-40,13,27,-12,12,12,8,-23,-27]),(38,![4,4,-5,0,-2,0,40,15,-17,-17,-20,-16,25]),(51,![39,9,4,0,-13,-1,2,-15,-13,-13,-7,40,-1]),(1196,![19,-14,8,0,-40,15,-15,-12,15,13,7,19,-29]),(840,![12,-21,5,0,14,-6,-3,8,24,-24,40,-9,1]),(976,![40,14,-30,0,3,-14,12,22,5,-6,-12,11,-11]),(746,![4,5,-1,0,-7,13,3,-7,13,13,15,-33,-40]),(1002,![24,-5,6,0,-32,-1,17,-40,-1,-1,19,23,3]),(20950,![4,-4,-2,0,2,4,-4,0,1,1,2,0,2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t2448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2448

namespace W113Vega13.C04.N2450
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2450
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2450.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x154e4b92ee358e3f470cc4,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202013102]⟩,⟨2,0xe6a94cde19ce10a288652,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,0x134282dee98ac33d880320,0x110012000110,[.raw 2 0x35f7fd7 21 0x134020196377d36192f062b012a7817461202c50f]⟩,⟨2,0x817d3ad8723e25f52efb2,0x110011000210,[.raw 2 0x35f5ff7 29 0x13402143714362835322d012b2828021d021c141802160a12020e5f19]⟩,⟨2,0x6291685ce5419f94dcbd6,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0x2344f3e8c0ba5d79831ada,0x1002100111100,[.raw 2 0x1fdf55f 23 0x2d372d36052f022b021d28180216141202116913012c02]⟩,⟨2,0x16b546afc8f0a078254b28,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,0x9c915ee368539f35e7846,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201340131012d06]⟩,⟨2,0x5c77e4786ee7df54fcc72,0x110100001120,[.raw 2 0x35dff5f 24 0x1380203290127022614210a1f1e1a66190a150a12029813]⟩,⟨2,0x18609ee8a184c40b632ab8,0x110200001110,[.raw 2 0x35fff57 17 0x1380205360532021d0219021804170a0d]⟩,⟨2,0x229a20ce8df99424e9ed0,0x1120100100100,[.raw 2 0x17df7df 10 0x1360201370132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2450.length) := [(0x91fdceb112925703fc9f90,12,13),(0xa23947eb2ffef22c1d180,13,13),(0x3483545f9a04ce00bd618,13,14),(0x2a223c94097ac217e13f0,13,18),(0x9cf5060cd51736eeef9de8,13,35),(0x1fa52bde2bf532e74341a,13,43),(0x89b74af1504ba3e71e7e,13,45),(0x39c711f583b284cc701b4e,14,52),(0x67b53056be49a4cb8becc,15,15),(0x768d8f3ad5ab6bee42c30,15,22),(0x193ec9091d6df6c0486dd8,15,36),(0x16d99244baeba063545634,15,45),(0x6f9f25bbdbae1295954404,16,45),(0x2b520d3873dc6502be9dd8,16,50),(0x38a907f4b953de3f311ccc,16,55),(0x25e9e2b61d5f419d1cce0c,17,35),(0x19d45dff98b46295f7f19e,17,54),(0x284d2594d0fecadcecbf70,18,18),(0x4abe73d6f4ecb72911558,18,43),(0x7820efc4d0a52e9f608452,18,54),(0x6c70cc6d6b7720b8d278dc,18,55),(0xeba42e5a9bd7c348fe0e,19,46),(0x1a9678248fa0947c386678,20,34),(0x19edca5703b4dc3e1d8a70,22,24),(0x70450c9088085dfcb42e8,22,26),(0x20f93aa78c33a5bf2d968e,23,55),(0x26454836510c30d314021c,24,24),(0xf528cce0f29ec0419a5d1c,24,36),(0x1e0f575f7fc2fa2de53e2,24,43),(0x195a9de76ba4ffb340f378,24,47),(0x190a6ef823d2081247d048,24,49),(0x4b07aacaec3364b7e598a,24,51),(0x23075c801192f84a08136,24,54),(0x80a9e8515790fe30ffd04,25,32),(0x4bfe9e0660e5af33951e2,25,55),(0x25ed21970e1c4e67dcdde4,26,35),(0x15b1e791499854f2974c8,26,45),(0x2d848bb7eb995ba87833d0,26,54),(0x9303947b5f8e32efeb17a,26,55),(0x3a198674a150f95b1f6e00,26,56),(0x40883d2df0e39189c9ea28,27,34),(0x20c2023b11d31b62b89de0,27,54),(0x9302f16f2690b191b6404,28,56),(0x618840eecee4eae9953a70,29,36),(0x11bb3ae65fca1d7f5407f4,29,46),(0x3d2a931620dc597a4b8c28,29,49),(0x14890fdde097b1282403d8,29,51),(0x1ab65e92e95fd998c13752,30,45),(0x18b9e61822464e91ba0b8,30,54),(0x85d745477c9bcf10865c4,30,56),(0x6808be8725afec7171554,31,54),(0x6a65bea0de90a31de6256c,32,36),(0x530cf45f2417b5f60c08a0,33,35),(0x189781613b83b2f20797c4,33,55),(0x621404cb55b2db547bc78e,33,56),(0x14ccad787cb8034a485b28,34,41),(0x5267e0c932dff264161f2,35,38),(0x10b56f0f883d47ef2fec8e,35,39),(0x4b5c498e45996dc503174,35,43),(0x11ca8b8ac3ef0d1ee44c8,36,38),(0x7c4f819287c1138d6de1,38,54),(0x4174ded7d5bf393f3c64d,38,55),(0xf3fdbbb4ffad7595b9ebb,38,56),(0x48e00772a969bc42c983d,39,52),(0x3eb415396048d25bfdfe4,39,54),(0xe26c00ce48026f6de7,39,55),(0x378e6c87487cd7240da99,39,56),(0x60254a6e67e63266402f7,41,45),(0x73b2d137464f20adcceb,41,46),(0xb77b1e871f9dc3a2f7b65,41,52),(0x82b844d3ccba7d3586e4c,41,55),(0x3f432000364b6beca3fba,41,56),(0x2b80904158b260392bdbe,42,44),(0x525056757c062917ab393,42,52),(0x14b527d308b206c1d2f1b,42,56),(0x2da1762c649a96631ebd,43,43),(0x11cd7bf083324077c0c39,43,53),(0xf398913aa9aafdc369a20,43,56),(0x102d1d9b960a7debf317ef,46,54),(0x10eab9bb8febc281100687,47,55),(0x6d4f1ae0f57e58076da6b,51,51)]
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
theorem conclusion : AffineWireTree.Solves t2450 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2450

namespace W113Vega13.C04.N2452
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2452.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x22c5c0f86548fc5443b8ec8,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13902013302]⟩,⟨2,0x3c15458d8ac49e1c7ea300,0x110021000111,[.raw 2 0x35fdfd5 6 0x13202013102]⟩,⟨2,0xf84707d13aa671a8aeb8fc,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13502013302]⟩,⟨2,0x1363adb5a6314cfe8e13764,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,0x10f7252c6344c2366d84b4,0x110021000110,[.raw 2 0x35fdfd7 10 0x134020131012d012c06]⟩,⟨2,0x12bfe35f633d5601022df0,0x1110010200110,[.raw 2 0x15f7fd7 28 0x3239693669342831022b6e236e22161904181a10180d01dc17012802]⟩,⟨2,0x22036c52fd1c1f631b56b8,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x2ac000ede87ed540eabfc66,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,0xa65674d517569851a90d8c,0x1002100111100,[.raw 2 0x1fdf55f 23 0x2d372d36052f022b021d28180216141202116913012c02]⟩,⟨2,0x19db6c9739e21ecd09370a,0x1001120111000,[.raw 2 0x1f5f57f 6 0x13102013202]⟩,⟨2,0x103be457e3c90c741e5f266,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201340131012d06]⟩,⟨2,0x405a65bab3a15c45f8177a,0x1001102111000,[.raw 2 0x1f5f57f 8 0x133020c04013202]⟩,⟨2,0x19793b15ca8f8d2c7b5092,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,0xfdf56df60a2136fd6274bc,0x100101211001,[.raw 2 0x37ddd7d 37 0x12e012d012c0601963702ac3601963401963101962c072b012901263c193c18461602c517]⟩,⟨2,0x3d0063b695a705562a6dc8,0x110100201110,[.raw 2 0x35dff57 27 0xa3714360a310a30142e0a2c012b1422041f021c02101917013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2452.length) := [(0x148f62a9aba963d98ca4b2,13,43),(0x4a308899bf693c5f18482,13,55),(0x313668c2f8f7496d0e0364a,13,57),(0x8819ed94cbe5d88b699b0,14,43),(0x85e56ac3b688d802aa0ef2,14,57),(0x9aad3b7a7ca20e9c9d69a18,15,34),(0x13a25c8e7f6d6d6a8ea721fc,15,36),(0x6f0b6cdf8021fad540c0fc,15,43),(0xbc8b8cfc79caf621995574,15,44),(0x5d119ce418ac21d5e7121e,15,52),(0x72c06f44c04c1671c5ee958,15,55),(0x65fc9e906b8f6376a28e478,16,34),(0x2a5e5fe3a8d97503f3a4ec4,16,45),(0x28b85abe28cd057ca9a8e6a,16,55),(0x22797f63d541ffe75690514,17,46),(0x27540a828743bb2e98d2fdc,17,54),(0x1f867b62d337b61e6ba6ac6,17,55),(0xc80819f32adf3cbd034094,18,18),(0x77135ea0f7b64d9a82e150,18,43),(0x4265009d2744a75ef9e807a,18,46),(0x4f079bc4597c2024c83f040,18,57),(0x2d08882843e2c4a30a1940,20,43),(0x5b90886b67938e772f02b42,20,52),(0x160326a2177dcf0a23b9a50,22,24),(0x3fe92e8d2f46f19503f390,22,34),(0x4bfcfa1b3943abcfdf5e6b0,22,44),(0x27db2dc18321441db6957c8,22,49),(0x4c5a45c06df7ac51dd9eec4,23,55),(0x5b3e93ae942ce127772bd3c,24,36),(0x71345498698631a11f991a,24,48),(0xe39f43bd0714ea2efa8da8c,24,49),(0x600a0649d4f93ea23e9a6c6,24,51),(0x7cdfdcb32f3924759917196,24,52),(0x307c97fce1adcd0b1442cda,24,54),(0x19323fb6c559a156d7d37e0,25,25),(0x38bbcbba6089c71405b5208,25,36),(0x7cdcdc701d6813c70e4b496,26,54),(0x2657f84303ee153bd8b7762,26,55),(0x5b44ecc6fd44edd8c4d4d02,26,57),(0x4c79a74debba8f61a6b7c98,27,36),(0x20ff80d7aaa1b11a3921e2a,28,44),(0x11acafe7187b8a4ff5d486,28,46),(0x301e5c8dcd0a702dc0fdc8c,28,54),(0x24c248544e09955244d0ce4,28,57),(0x6e794cd3a13bea96868c98c,29,34),(0xf79b5b0d2eafd6f4c5f50,29,43),(0x51b2a888362bbcaa425d92c,29,46),(0x7135c2f4999a17aeda2e4f4,31,34),(0x49f762ba01f0a42c3857900,31,36),(0x364f9a8d2a5b38a261f6bde,31,52),(0x111acff2f496d13577e69a4,31,54),(0x17230c7d114eafa5b9bb206,32,44),(0xa0993c090774459d1daa0a,32,49),(0x120cd6c4d6bdeb57e52b4f4,32,57),(0x10dcfacd6048565eadf544,33,43),(0x2aad37e2c069a84394702aa,33,55),(0x4fbdb2697266da067d8466,34,41),(0x5abbe839dcd27e06a0f2,36,41),(0x10d3bbb32b6e2a13c8722c6e,36,45),(0x59cb654baaa0c2566f227a,38,46),(0x70fe53782439bf076dc53b,38,54),(0x5097e461c4e90dda9069f,38,55),(0x1c930d277cb0557da1cce4,41,45),(0x44f524c245fb8e093ab1e2,41,55),(0x85620c38118a9ecf9aaa7,43,43),(0xf7839c56c9fd1fc73f012,43,47),(0x759b37fa3944961b905fca,43,48),(0x651553fc117de80506ef9,43,54),(0x18a0c2a1c71d6e391fbe0ca8,45,49),(0x26cd0ed545cb608a48164fb,46,54),(0x351777c62c1a9ba79c66363,46,55),(0xedc4d25d8de70b775766562,49,55),(0x4d1d251671aa1183468b019,49,56),(0x5eba10d70d97bd2f5e1e109,50,57),(0xa35a9d5c37001069d49358,51,51),(0x172b5beda46ac845fd48903,52,52),(0x2272084ee305f8ce21e157f,56,57)]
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
theorem conclusion : AffineWireTree.Solves t2452 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2452

namespace W113Vega13.C04.N2454
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2454
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2454.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xfb601d212afc29d66a5894,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,0xcb66846a52be13bd1ff2cc,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,0xb15c8686f66f0d165d1124,0x1002100111100,[.raw 2 0x1fdf55f 23 0x2d372d36052f022b021d28180216141202116913012c02]⟩,⟨2,0xd9d32a63ca909982da888,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x204c9afa0224378ec28f74,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x4f2bd92ee47792ab13fde0,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0xb68696a9c3597b88d4910,0x112011000011,[.raw 2 0x35f5ff5 23 0x12c022d372d36052f022b021d28180216141202116913]⟩,⟨2,0x4962dd2137f7c1aca4a8b0,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201340131012d06]⟩,⟨2,0x45a68d3cb41562a86852c4,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0xb408b168462b14fcc4a58c,0x20110101100,[.raw 2 0x3fd775f 34 0x13a020adf370af8364b2f3e2b022714210a1d1e1c14160a1504e21209ce0d17b819]⟩,⟨2,0x89af0548163106ab837a0,0x1110210000111,[.raw 2 0x15f7fd5 8 0x135022404013302]⟩,⟨2,0x7f64c19ee6bc6c32f2f310,0x1110210001111,[.raw 2 0x15f7f55 12 0x1350130012e022408013902]⟩,⟨2,0x519f553ca3d908223b9c44,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13a02072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,0x9c768c53ba0023f00ce95c,0x1121001010011,[.raw 2 0x177ddf5 34 0xadf370af8364b2f3e2b022714210a1d1e1c14160a1504e21209ce0d17b819013a02]⟩,⟨2,0x12cb88cf94ccb9b1317510,0x110011000210,[.raw 2 0x35f5ff7 27 0x13402143914351430322d012b021d0a1c0c1802160a12020e4b17]⟩,⟨2,0x7c5f5e8bca63ed3cbce44,0x102111100,[.raw 2 0x3fdf55f 12 0x1340133012d06012c020c04]⟩,⟨2,0x59b44c72637f2d5ad45eb8,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1390201320130012e020c08]⟩,⟨2,0x3eb337cd10f1c651bc3430,0x1101210001,[.raw 2 0x3f5ddfd 18 0x139012d012c0601340130012e0222020c0a]⟩,⟨2,0x5df273a1c25d68c588e54c,0x1000102110100,[.raw 2 0x1fdf5df 16 0x1390134012d020c080130012e012c06]⟩,⟨2,0x34a1da42929f378bdf0c40,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15013a02]⟩,⟨2,0x23b4bba1fc3156b541eb54,0x1120100100100,[.raw 2 0x17df7df 8 0x136020137020704]⟩,⟨2,0x38c3cea7553f9aeea683a4,0x100101110200,[.raw 2 0x37dd5ff 14 0x13901350134012e012d0a013002]⟩,⟨2,0x1f1b10bef4c01ab59fed70,0x1001001210011,[.raw 2 0x1f7ddf5 32 0x78377336052f052b022062190216021504133212020d01ff17013a0135012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2454.length) := [(0x770355f7c8b7cc4352dfd4,3,38),(0x124b87be8404b4244d60e1c,13,13),(0x9a20211e9c75cc5cd2d9dc,13,45),(0x311ab8aff80089e1e3a1dc8,13,48),(0x20ed16a73354fed8bdc0b0,14,43),(0x19a5248f8a6e367bb4bde8,15,15),(0x14f8d1dc5ae2d6eed99ca70,15,36),(0x82ec963e016719985db8a4,15,45),(0x3d81c2925fd67b8fe2a9f0,15,46),(0x96b55ee6999ccf1b6f114,15,48),(0x18670cda7cc319b4fc6fec,16,43),(0x328f76bf3edbe39f75203a4,16,45),(0xa49d655fdea92c67fb586,17,43),(0x15e110138f7e18e6af61bd0,17,54),(0x10fc058af179743e08c273c,18,18),(0x288d659a992fe4de5104c2,18,43),(0x30451285fe66917f4a693d4,18,55),(0x6ae36134b12f360fdbf4c,19,43),(0x18fe6ce22e3e6ec0a4a43fc,19,45),(0x99b7ef2546c27b3069f94,20,43),(0x5656b13e4e0cd442442cf4,21,48),(0x4d631b6c6d7b099b12ef60,22,24),(0xe711377c8fd5a516fc0710,22,49),(0x1cb2551298419c218ab1f0,23,54),(0x5d028c83f426fc7104a94,24,43),(0x1c3c5e518f2e4fdce4931f8,24,45),(0x155286c774355166ba98734,24,54),(0x2deb17878f2b8117b18e21c,24,55),(0x61423ce6bb04dd314b6c80,25,49),(0x36e84e77b88c12829db660,25,53),(0x316ed2064e3f29b87132240,26,36),(0x7df5712de942ac23cb350,26,43),(0x8725954db4d7af083a3904,26,45),(0xb70191bfc3293ab39004e0,26,49),(0x12327bad277bb8de601c90,27,43),(0x12b4c6867d3c20cfd1a2e88,27,54),(0x1237990478784d33040b6c4,27,58),(0x89ee6e259226580a12b2a0,28,36),(0x3cc1ef5d62f82436908534,28,46),(0x4a79041cfe2cc20518123ec,29,46),(0xda34ce301b33fe3c28b88c,29,54),(0x2628fd945103049096a8ba0,29,55),(0x3e7c3e040fea6f6362879e8,30,34),(0x60ebb376dd85407dcf1290,31,34),(0x75e2a5c9752fb46a70f7ac,31,50),(0x18ba24944346fa44dd63e70,31,55),(0x2018ca60c4ac4981f9a1330,32,36),(0x377d8d3dbc177dc04e234d0,33,36),(0xa2fc0871de9e5ec875db0,33,43),(0x4f14ce5d76e55cc0ca1030,33,45),(0x6884e127edb3560e2d4b2c,33,48),(0xddcbac973a3bd523a25ec,33,54),(0x335add67a113a8cff5ceb8,34,41),(0x1b76d373f7b1dcca13d87,38,43),(0x462ccbab179dc54406c19e,38,46),(0x13a6892d88425fb104b4fa,38,54),(0x26acb60b6bc79df882aec,39,43),(0x16fd820b6dd92cca84ecc2,39,46),(0x2610a6762131b3ee6074ce,39,55),(0x303117ae2603b483cfdc3e,41,45),(0x1c325d4187c912e2f578,42,43),(0x28d97127dd8ce2099d8410,42,44),(0x46e3a9a6c6ac0b2ddfe4074,44,44),(0x14175b6fe26efc67666487c,44,50),(0x5e442be04bab5532936ac,45,45),(0x73f68a1d55793af6f807d4,47,48),(0x2dde6935c5425d22e5608c,47,49),(0x4c54cff2ef000dcf13b062e,57,57),(0x62ab847267cdb220bdf3e97,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2454 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2454

namespace W113Vega13.C04.N2456
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2456
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2456.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x13477ff4cd7246c237f57018,0x110201000110,[.raw 2 0x35fdfd7 20 0x13b013901360134013002240c0131012d012c06]⟩,⟨2,0x44b0ba3371a7237ad47d3ac,0x1110210001111,[.raw 2 0x15f7f55 10 0x1300224020b06013902]⟩,⟨2,0x3582034e990843d12890352,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,0x91900133a3fd0d9898c75d4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,0x7715336c53405ad25d4d61c,0x1002100111100,[.raw 2 0x1fdf55f 23 0x2d372d36052f022b021d28180216141202116913012c02]⟩,⟨2,0xa91fd9fcdc29e84898aaca2,0x1200100111100,[.raw 2 0x1fdf55f 14 0x13b013601340131012d0a012c02]⟩,⟨2,0x87575ac613c5c8ab3816a32,0x110102000110,[.raw 2 0x35dffd7 18 0x13b013901360134013002240c0138020304]⟩,⟨2,0x1942d93c1327c50208f45da,0x211011000011,[.raw 2 0x3d75ff5 14 0x12c02013b013601340131012d0a]⟩,⟨2,0x853c9f495ad2a974c5771da,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201340131012d06]⟩,⟨2,0x7e23120f814987521ee996e,0x1101001010021,[.raw 2 0x177ddfd 14 0x13a02013401330130022402220a]⟩,⟨2,0x5c3de50de001ec22d9ef2ac,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13502013302]⟩,⟨2,0x8dc6a52316db44073167710,0x1102110000,[.raw 2 0x3f5f5ff 10 0x139020132020c020306]⟩,⟨2,0x19808a064ff8b6f31c5603e,0x1101210000,[.raw 2 0x3f5ddff 12 0x1390201320222020c020308]⟩,⟨2,0xbfdaa1c56ed7731ef635072,0x201001011011,[.raw 2 0x3f7dd75 8 0x13b020136020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2456.length) := [(0x46f82a1480aefad091e88f0,13,13),(0x30181eb93a9e17a13e0109e2,13,55),(0x5d9a136d2e513506ece2ba6,13,58),(0x2a9bb0da92ce5e29ffca618,14,54),(0x1f017b9b15ad23d0f81f74f8,15,36),(0xe668273ba66acf451a3e5ca,15,45),(0x945bdfb25e97f46e0b518f6,15,54),(0x1e1a4c5acbc909594c4d73bc,16,35),(0x29c62eec941ecf9a27d11894,16,45),(0x3c9e70db180d1901a5b1e1e2,16,52),(0xe9afe347d84c8bae3736d7a,17,54),(0xf83a50114ac5857ff8f1d6,18,43),(0x8a7908b464c964dba29c348,18,54),(0x1441f20a9b0787214c3a7494,18,55),(0x552b2e1226eb981e6174d02,19,54),(0x165e74d386f9ae30ce8d5de8,21,34),(0x15ed6d76be2826ad7ea76370,21,36),(0x8151609eea80eb0b48397d4,21,44),(0xa4d52ee66383861c1c733e,22,43),(0x15654a357dccd0000bedbf6e,24,48),(0x784ba24aa437d910dee3ab2,24,55),(0x23f879bb28f4324d0d55a3c,25,25),(0x11a549d01c67c306dae4a220,25,54),(0xa777b865ee6d2127480d9b0,26,36),(0x5b506b1567764918b0c4b14,26,48),(0xd87c5004e361003edc90d3a,26,54),(0x2376eec5e696dd1c49d6b118,27,36),(0x1acb27c9a7658c0d2d19e3a8,27,44),(0x2aa663e208d43178b7cb6574,28,34),(0x7e4a4b0951d225b6ce1415e,28,44),(0x1d449f172b262abd8c744d24,29,45),(0x1b39bbe39b2e6f184f4dd5a2,29,46),(0x3a8c80b3421ca7cdcdbd83ae,29,50),(0x23b5dd2ef53129e194a40e6,29,55),(0xa2c94ff0a946e30cac20786,30,54),(0xb33f30c344ff02cb0c48da0,32,34),(0x56733fd760500cbc8b2e1ae0,32,36),(0x170663b3de17f725d4de6464,32,48),(0x657bd9edbbda7140a92dbdc,32,49),(0xc34f126bfe2e7e0dcf1d4ac,32,54),(0x1c40e48f65deafc5bde7792e,32,59),(0x211f8c7de7d1835a2059b29c,33,34),(0x18fa64950302d554e0dd4ec0,33,54),(0x6fa0fb69980108378ebc5f2,34,38),(0x42fa79022e81cdf51ca768c,34,42),(0x3f91d067742bb02ea36b050,35,41),(0x54739029ad7f7a377e06c708,35,58),(0x1dd02ea80b846e4c2bdd13c,36,38),(0xcafe833d43fe35d8e2928c,36,42),(0x2b9b4f5995c440a4153bc4a,36,43),(0x8e472663db6ed4bbea03618,36,56),(0xdc07a85940920b70d040ab,38,55),(0x2172ac7f5a89db54afb63,39,43),(0x11c8a517626082822b389a3,39,52),(0x3dc292ca3744f5abfb52dd9,39,55),(0x19653ae185ed05ce53f3950,41,45),(0x1ff99203d26410c538d1c6,41,55),(0x4d37f995cbd6c99dd7158b,43,43),(0x6eea1cfe03f1ab2a56aba46,43,44),(0x3a5e743354a23ea33d37595,43,48),(0x69d200298feb1b52767237,43,49),(0x44e367cae25c79d126f3664,43,51),(0x7ad05a88128cd184da03347,43,54),(0x11535c10a530781bb30e356,43,58),(0x1a21b879c68805429e8e8ad,43,59),(0x1f1c0f83e0d9e7bab93c4652,44,50),(0x1075b2b469d033b90cfa0ff8,44,57),(0x21119d6e87e31ee3655d46af,45,45),(0x1e68d3d2a670f20d156d4733,45,48),(0x52f18e5a888943dfefeede1c,45,49),(0x150a0dd460c0bf4cc735465c,46,59),(0x21e8cceae0ae30c761c8bad6,48,50),(0x725cb10acaaae35f77f9e6a,48,56),(0x6941f588a287a1811ea56c81,51,57),(0xb3cfe3d1224eee83bff1848,52,58),(0x1592b14ed7e88d5ee432b840,57,57),(0x1bb86cd7c44324a6943bab17,58,58),(0x1e2626e5e8eeddfe32131ff,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2456 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2456

namespace W113Vega13.C04.N2457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x75497ec72e36bc90754890,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x8296355b0c09017fc1403a2,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,0xf76055e8c6e53ff7deacea,0x1002100111100,[.raw 2 0x1fdf55f 23 0x2d372d36052f022b021d28180216141202116913012c02]⟩,⟨2,0xd44d3bf37bed12b9386400,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x26b16d18ea26e509264b14e,0x1110210001111,[.raw 2 0x15f7f55 10 0x1300224020b06013902]⟩,⟨2,0x523d0ed89e5bde8fa5180e,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201340131012d06]⟩,⟨2,0xb65727618bb2601e2bc732,0x1101001010021,[.raw 2 0x177ddfd 29 0x13a02323b23370a342331232e0f2c022b4622121f041604140a034619]⟩,⟨2,0x51b4e4028f36291a5810d80,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,0x30675bd2afaeb046fee5988,0x1102110000,[.raw 2 0x3f5f5ff 10 0x139020132020c020306]⟩,⟨2,0x9a33a4da9201c44c77e93e,0x1101210000,[.raw 2 0x3f5ddff 12 0x1390201320222020c020308]⟩,⟨2,0x2186e46246404e313f5c7e,0x1101210001,[.raw 2 0x3f5ddfd 16 0x139012d012c0601340222020c020308]⟩,⟨2,0x425ec5e136307ea005e9ca,0x1020110100100,[.raw 2 0x1fd77df 8 0x13b020137020b04]⟩,⟨2,0x2fa5d3714ab809f756ea1f4,0x121001011011,[.raw 2 0x377dd75 8 0x137020b04013b02]⟩,⟨2,0x4baf1d86bb64b12920914f6,0x2101001010011,[.raw 2 0x377ddf5 8 0x13a02013b020304]⟩,⟨2,0xcf0fb3477a2adb6325b44,0x1011012000111,[.raw 2 0x1d77fd5 34 0x8e53b08cc3732302f2b02261e210a1d03e01728150a1407980e140d12e019012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2457.length) := [(0x23d3c4209299a7e34cfd3d8,3,38),(0x6067ceb335aed73aff4657e,13,46),(0xbcc95af02f6982332fc9f5a,13,48),(0x28f220a010e848c87c2ea6a,13,52),(0x3a604d15d94ab66906241c,15,15),(0x9b95b62ed04cbd02e4cec5c,15,36),(0x3ecf633773fc540f5bafb0e,15,45),(0x1ec2acc74b65136cd1911ac,15,46),(0xebe17175dce6b7158880020,16,45),(0x4e880e0e0533a3a1de66d88,17,54),(0x6cfbb2c33c58994fe4fb72,18,43),(0x6580a707c0ec6bc11957d90,18,45),(0xc43021b586e040f4ab81d9e,18,46),(0xc3a7b4977df6163f6d3dfe2,18,55),(0x354fd2ee791b1e02a647ae4,20,55),(0x104354073018a3d69365a4a,20,59),(0x6904a9e51f4b4516e652072,21,44),(0x2ace38e002bd365e9803346,21,54),(0xb43a832f2bddaa645691e0,22,22),(0x3a103c29e2afe823715b88c,22,34),(0x2962642a5d415143425034a,22,49),(0x3c9a1572f39af9dd1ce3de2,22,57),(0x37b7a40bfbb303806cb33a6,22,59),(0x6414e92dc5c16bfa77c7c0,23,43),(0x9490eefe68ef6273d35130,24,43),(0xfb4355bbf29466d6fcccde6,24,45),(0x5da4bd942852b66ab9dcd4e,24,46),(0xac569af45662ab9294e47c8,24,55),(0x18a602fa031b1a1c69a895c,24,59),(0x26d9a5627d281d3e4c0a44c,25,48),(0x19fd578898907abaac8b392,25,54),(0xd75f9f444b322453f54488,26,36),(0xc0dc11f3cddf69de742da2,26,48),(0x536e88768615598718438a,27,46),(0x38a83901e333c780ae53e16,28,54),(0x59703f11cf505feeb4d8ee0,29,35),(0x7b3acc842fb14c45ddcd6b6,29,45),(0x16508b5fb40aa9124550f698,29,46),(0xd764b5268106a64d8d92f6,29,54),(0x86696d2ec35f21a67b6a594,29,55),(0x2f4914a949cf331223ec6f0,29,59),(0x12d0c03155a07d64faeec8b4,30,34),(0x2b6f29d9113cbc8d8e78a00,31,34),(0x79631cc8542b714d6b15a5c,31,36),(0xf31623cd0b1438ea391aba,31,43),(0x14037292d959ba636468872,31,45),(0x654a5ac36be6f9c2b2e71dc,31,50),(0x9ec2fefd992e7441ce0f0,34,39),(0xaa99dda5bbef1fe45e747e,34,41),(0x84ba73b9253797bf573ecc,35,39),(0x2af7cca66f5cb2000f77b1e,35,49),(0x3a35063be0199b6bca36d61c,35,58),(0xc63e793fb64aeba76f18d0,38,46),(0x1b16a711db91cbc0f280b2,38,54),(0x31f57835faaebaedc0c05c,38,55),(0xe3a6f77b030c6dca3a5ac,39,43),(0x35717a709cb1fbe40434e3,39,55),(0x21cffd2b01b53c79c17c2f7,41,45),(0x5c7067257346f244a63372,41,46),(0x1f95ad98afdac0b5970177d,42,44),(0xb4ae3a091cb5696144149,43,43),(0xe28a7322287b8ef8a98e58,43,44),(0x3f5d2ae5a109ff5d1862c6,43,48),(0xad0b786cd687ef779facd7,43,51),(0x2a9b93de946b443a9db343f,43,54),(0x4c7ef3b63b4670fe879b21,43,57),(0x379095a095438c589f1cd26,44,44),(0xb5e43fc1eb815fc2da1161f,45,45),(0x4ece2b51f1e831e84025c50,48,55),(0xf81fd8f4f38711ce2e342f,49,55),(0x10e0f247300c99756dfa14bc,49,59),(0xa491713a07e5026187cedbf,51,57),(0xb9d243d0bc557e7c916d55d,52,58),(0x4136c3f1e6f55ea0c342c6c,53,55),(0x71dfbae6e035b7b7dd07eb2,54,57),(0x1365e13bf439abde774a847a,57,57),(0x1e247de3494d585e56986993,58,58)]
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
theorem conclusion : AffineWireTree.Solves t2457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2457

namespace W113Vega13.C04.N2459
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2459
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2459.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x820da,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,80310,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201340131012d06]⟩,⟨2,58886,0x1111010002111,[.raw 2 0x1577fd5 8 0x130020b04013502]⟩,⟨2,86473,0x1111010200111,[.raw 2 0x1577fd5 25 0x12b012a012901d222141c141a0a100a0f3e0e019b13013502]⟩,⟨2,34655,0x1111012000111,[.raw 2 0x1577fd5 27 0x12a0329012703261e210a1f1e1a0a160a1201880e02d415013502]⟩,⟨2,24443,0x1111210000111,[.raw 2 0x1577fd5 19 0x53605300a240a22041d0218040e0a0f013502]⟩,⟨2,0x2c907,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2459.length) := [(8547,0,0),(17586,0,1),(17632,0,2),(16993,0,3),(17144,0,4),(16941,0,5),(16977,0,6),(17156,0,7),(17138,0,8),(16865,0,9),(17232,0,10),(17039,0,11),(16950,0,12),(7928,1,1),(16022,1,2),(17143,1,3),(17672,1,4),(17366,1,5),(17380,1,6),(17850,1,7),(17992,1,8),(17575,1,9),(17600,1,10),(17351,1,11),(17764,1,12),(7999,2,2),(17667,2,3),(16989,2,4),(17803,2,5),(17760,2,6),(17420,2,7),(17432,2,8),(17587,2,9),(17656,2,10),(17753,2,11),(17457,2,12),(8323,3,3),(17976,3,4),(16557,3,5),(16506,3,6),(17739,3,7),(17915,3,8),(16586,3,9),(17325,3,10),(16530,3,11),(17242,3,12),(0x20178,3,54),(8051,4,4),(17941,4,5),(17906,4,6),(16133,4,7),(15856,4,8),(17857,4,9),(16616,4,10),(17863,4,11),(0xf76e44,4,12),(0x1ae60,4,29),(0x963eea,4,34),(0x361039,4,48),(0x5ab5ac,4,53),(0x698c4,4,54),(8241,5,5),(16473,5,6),(17685,5,7),(17816,5,8),(16638,5,9),(17191,5,10),(16474,5,11),(17236,5,12),(8256,6,6),(17670,6,7),(17828,6,8),(16664,6,9),(17225,6,10),(16516,6,11),(17208,6,12),(8178,7,7),(16146,7,8),(17289,7,9),(17004,7,10),(17681,7,11),(16691,7,12),(7924,8,8),(17411,8,9),(16918,8,10),(17845,8,11),(16615,8,12),(0x3efed,8,34),(62391,8,43),(8687,9,9),(16557,9,10),(16566,9,11),(17542,9,12),(8822,10,10),(17373,10,11),(16546,10,12),(8290,11,11),(17131,11,12),(8607,12,12),(0x162a2b,12,24),(0x53592a,12,35),(0x2d1aee,12,45),(0x141e0e,12,46),(0x911ed,12,50),(0xe13c6,12,52),(27249,13,48),(0x3e095,15,29),(0x3785d,15,34),(15538,15,43),(0x5ae03,15,48),(8558,16,43),(17320,16,45),(11314,16,48),(217,19,43),(0x3e893,19,48),(0x26274,20,24),(7494,20,43),(0x72d5b,20,45),(0x1d7c4,23,48),(20994,23,53),(83498,24,29),(0x44294,24,34),(0x39390,24,36),(7171,24,43),(49667,24,48),(0x1b6643,24,53),(0x82b0b,24,54),(59859,26,29),(0x3ea85,26,34),(98375,26,48),(0x31eba,27,34),(98894,27,48),(0x15e011,28,34),(0x94108,28,36),(0x1dee5,28,53),(0x2d1e2,29,35),(19863,29,43),(0x129c85,29,45),(0xf696a,29,46),(0x8818c,29,52),(59702,29,53),(0x4ffe8,30,34),(0x26b4d,30,48),(0x4f74f,30,53),(0x3b70c,31,34),(0x4571c,31,48),(0x5197c,32,36),(0x879db,32,53),(0x5219d,32,54),(2247,33,43),(0x29d05,33,53),(27787,34,43),(0x245b20,34,49),(0xf94b2,34,54),(0x8467e,35,54),(0xf1794,36,45),(0x1f3801,36,46),(0xca013,36,47),(0x32a5b,36,48),(71540,39,44),(2528,42,43),(46371,42,44),(351,43,43),(8719,43,45),(45569,44,47),(0xa6787,45,49),(0x2869f1,45,54),(0x35f20,47,50),(0xe0133,47,52),(0x1a15a,50,54),(0x2451fd,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(35244,![1,-3,2,-3,-4,2,2,0,2,3,0,-3,-1]),(1038,![4,11,-9,27,-40,27,27,-30,-39,17,-7,27,-10]),(1087,![9,-6,8,9,-17,2,2,9,8,-38,40,9,-27])]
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
theorem conclusion : AffineWireTree.Solves t2459 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2459

namespace W113Vega13.C04.N2460
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2460
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2460.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x52b4db41e46b40,0x111021000011,[.raw 2 0x357dff5 10 0x12c0201340131012d06]⟩,⟨2,0x11b4af4b4e0aed8,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1340131012d06012c02]⟩,⟨2,0x116f41df8ae5b4c,0x1102111000,[.raw 2 0x3f5f57f 8 0x133020132020c04]⟩,⟨2,0x9588e34c804078,0x111001020011,[.raw 2 0x357dff5 12 0x136020b0401340131012d06]⟩,⟨2,0x243c0d08f4194,0x1000110121100,[.raw 2 0x1fd775f 12 0x1340131012d060136020b04]⟩,⟨2,0x6a4c4900d4d000,0x110012000111,[.raw 2 0x35f7fd5 8 0x132020133020c04]⟩,⟨2,0x244539850229ac,0x1110012000111,[.raw 2 0x15f7fd5 8 0x132020c04013302]⟩,⟨2,0xe1348b0af8e5c,0x1100110121100,[.raw 2 0x17d775f 12 0x1340131012d020b08013602]⟩,⟨2,0x589e9bb2509e08,0x1011010200111,[.raw 2 0x1d77fd5 19 0x53605300a241e2202180415040e140f012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2460.length) := [(0x181871acb30ccb8,0,29),(0x128e9bed14a4e0,0,39),(0x101fa9110973cec,3,46),(0x20b993c203c1a088,11,12),(0x161eebc8beee294,11,47),(0x3831e9dfc992b38,12,18),(0x23a66709deab950,12,24),(0x63359cf8ee6be0,12,28),(0x18b02844399fb14,12,45),(0x82b0f229063dc70,12,46),(0x1e09e3203ee0fda8,12,54),(0x41af03a8af0e0,13,29),(0x88f7bc7882ce80,13,48),(0x75a9c073e21c8,14,42),(0x2f6f8ad119538e0,15,36),(0xd60558f3302ec4,16,48),(0x4dd882764f4498,16,52),(0x859ad253835e0,17,43),(0x25881c8081c7a8,18,18),(0x7575ca316cf0c,18,43),(0x30259fe1827504,18,53),(0x2360e7a85030d4,18,54),(0x3f41b6f483988,19,43),(0xd2c5e8963a3974,20,34),(0x2d5d4831792a8,20,43),(0x80fb745041206c,20,45),(0x66856409273478,20,53),(0x5d00a4ca628302,22,53),(0x13201d1894db6a8,24,36),(0x8f884f78a62f4,24,43),(0x509160b54651e8,24,45),(0x3fa7082e6cb728,24,53),(0xd3c873f540e114,25,48),(0xe917b5817763ec,25,49),(0x4a86e4f3e3ec404,26,34),(0x2da668b4d879f8,26,48),(0x522a90f96b1a2bc,28,34),(0x5191ccf0763351a,28,53),(0x40d4a3e86823410,29,34),(0x22fe1a6bdc97918,29,35),(0x443edff98719670,29,36),(0xe5747d51dfa38,29,43),(0x892e289e1b6588,29,44),(0x3e68b1db8e99364,29,46),(0x1431d68a17d13b8,29,48),(0x166f75e84703ef0,29,50),(0x1eb363046418a04,29,54),(0x45c2a1f057cc,32,43),(0xd8ba8cfd9be3bc,33,34),(0x259da10f86cbef4,33,48),(0x170ab3a56c021c,34,38),(0x397fdb42b28af0,34,39),(0x4da2c58abe69c9a,34,48),(0x1bdfc857e7ca10e,34,49),(0x82efb45a0c47b2,34,51),(0xa09836f7d062b0,34,54),(0x8f12dd0e677f4,35,39),(0x1bf1af2cd036da8,36,36),(0x11ecfbc7379c96c4,36,45),(0x308cece685980b0,36,47),(0xb450ef1f33be11c,36,52),(0xd06f92a58914,39,43),(0x414b1fc5d6f12,39,45),(0x47824b4a96a,39,50),(0x426c2353c41d8,39,53),(0x4c4aa0c3a976,41,43),(0x353b4f5519478,41,48),(0x10aaa2d43e518,42,43),(0x3e499cb36505ae,42,44),(0x933de015bb456,43,47),(0xce3f478e29a48,43,51),(0x5ce8e719710863,43,53),(0x615304d84dd8dfe,44,48),(0x5f5b16b1a733408,44,53),(0x11360629dd7c7fa,44,54),(0x59422dd1fdaedd8,45,49),(0x458aeff9a1d3b70,46,46),(0xe340a936536b6a,47,52),(0x34983f833c1076d,48,53),(0x19e689e2674776,48,54),(0x106ac519885fa3c,49,49),(0x7ca5dfe340b13d9,49,53),(0x91c3f5a8ee5531,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2460 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2460

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve2460 : AffineWireTree.Solves t2460 goal := N2460.conclusion
theorem solve2459 : AffineWireTree.Solves t2459 goal := N2459.conclusion
theorem solve2458 : AffineWireTree.Solves t2458 goal := AffineWireTree.combine t2458 l2458 goal solve2459 solve2460
theorem solve2457 : AffineWireTree.Solves t2457 goal := N2457.conclusion
theorem solve2456 : AffineWireTree.Solves t2456 goal := N2456.conclusion
theorem solve2455 : AffineWireTree.Solves t2455 goal := AffineWireTree.combine t2455 l2455 goal solve2456 solve2457
theorem solve2454 : AffineWireTree.Solves t2454 goal := N2454.conclusion
theorem solve2453 : AffineWireTree.Solves t2453 goal := AffineWireTree.combine t2453 l2453 goal solve2454 solve2455
theorem solve2452 : AffineWireTree.Solves t2452 goal := N2452.conclusion
theorem solve2451 : AffineWireTree.Solves t2451 goal := AffineWireTree.combine t2451 l2451 goal solve2452 solve2453
theorem solve2450 : AffineWireTree.Solves t2450 goal := N2450.conclusion
theorem solve2449 : AffineWireTree.Solves t2449 goal := AffineWireTree.combine t2449 l2449 goal solve2450 solve2451
theorem solve2448 : AffineWireTree.Solves t2448 goal := N2448.conclusion
theorem solve2447 : AffineWireTree.Solves t2447 goal := N2447.conclusion
theorem solve2446 : AffineWireTree.Solves t2446 goal := N2446.conclusion
theorem solve2445 : AffineWireTree.Solves t2445 goal := AffineWireTree.combine t2445 l2445 goal solve2446 solve2447
theorem solve2444 : AffineWireTree.Solves t2444 goal := N2444.conclusion
theorem solve2443 : AffineWireTree.Solves t2443 goal := AffineWireTree.combine t2443 l2443 goal solve2444 solve2445
theorem solve2442 : AffineWireTree.Solves t2442 goal := N2442.conclusion
theorem solve2441 : AffineWireTree.Solves t2441 goal := N2441.conclusion
theorem solve2440 : AffineWireTree.Solves t2440 goal := AffineWireTree.combine t2440 l2440 goal solve2441 solve2442
theorem solve2439 : AffineWireTree.Solves t2439 goal := N2439.conclusion
theorem solve2438 : AffineWireTree.Solves t2438 goal := AffineWireTree.combine t2438 l2438 goal solve2439 solve2440
theorem solve2437 : AffineWireTree.Solves t2437 goal := AffineWireTree.combine t2437 l2437 goal solve2438 solve2443
theorem solve2436 : AffineWireTree.Solves t2436 goal := N2436.conclusion
theorem solve2435 : AffineWireTree.Solves t2435 goal := AffineWireTree.combine t2435 l2435 goal solve2436 solve2437
theorem solve2434 : AffineWireTree.Solves t2434 goal := N2434.conclusion
theorem solve2433 : AffineWireTree.Solves t2433 goal := AffineWireTree.combine t2433 l2433 goal solve2434 solve2435
theorem solve2432 : AffineWireTree.Solves t2432 goal := N2432.conclusion
theorem solve2431 : AffineWireTree.Solves t2431 goal := AffineWireTree.combine t2431 l2431 goal solve2432 solve2433
theorem solve2430 : AffineWireTree.Solves t2430 goal := AffineWireTree.combine t2430 l2430 goal solve2431 solve2448
theorem solve2429 : AffineWireTree.Solves t2429 goal := AffineWireTree.combine t2429 l2429 goal solve2430 solve2449
theorem solve2428 : AffineWireTree.Solves t2428 goal := N2428.conclusion
theorem solve2427 : AffineWireTree.Solves t2427 goal := N2427.conclusion
theorem solve2426 : AffineWireTree.Solves t2426 goal := N2426.conclusion
theorem solve2425 : AffineWireTree.Solves t2425 goal := AffineWireTree.combine t2425 l2425 goal solve2426 solve2427
theorem solve2424 : AffineWireTree.Solves t2424 goal := AffineWireTree.combine t2424 l2424 goal solve2425 solve2428
theorem solve2423 : AffineWireTree.Solves t2423 goal := N2423.conclusion
theorem solve2422 : AffineWireTree.Solves t2422 goal := N2422.conclusion
theorem solve2421 : AffineWireTree.Solves t2421 goal := AffineWireTree.combine t2421 l2421 goal solve2422 solve2423
theorem solve2420 : AffineWireTree.Solves t2420 goal := AffineWireTree.combine t2420 l2420 goal solve2421 solve2424
theorem solve2419 : AffineWireTree.Solves t2419 goal := AffineWireTree.combine t2419 l2419 goal solve2420 solve2429
theorem solve2418 : AffineWireTree.Solves t2418 goal := AffineWireTree.combine t2418 l2418 goal solve2419 solve2458
theorem solve2417 : AffineWireTree.Solves t2417 goal := N2417.conclusion
theorem solve2416 : AffineWireTree.Solves t2416 goal := N2416.conclusion
theorem solve2415 : AffineWireTree.Solves t2415 goal := N2415.conclusion
theorem solve2414 : AffineWireTree.Solves t2414 goal := N2414.conclusion
theorem solve2413 : AffineWireTree.Solves t2413 goal := N2413.conclusion
theorem solve2412 : AffineWireTree.Solves t2412 goal := N2412.conclusion
theorem solve2411 : AffineWireTree.Solves t2411 goal := AffineWireTree.combine t2411 l2411 goal solve2412 solve2413
theorem solve2410 : AffineWireTree.Solves t2410 goal := N2410.conclusion
theorem solve2409 : AffineWireTree.Solves t2409 goal := AffineWireTree.combine t2409 l2409 goal solve2410 solve2411
theorem solve2408 : AffineWireTree.Solves t2408 goal := AffineWireTree.combine t2408 l2408 goal solve2409 solve2414
theorem solve2407 : AffineWireTree.Solves t2407 goal := AffineWireTree.combine t2407 l2407 goal solve2408 solve2415
theorem solve2406 : AffineWireTree.Solves t2406 goal := AffineWireTree.combine t2406 l2406 goal solve2407 solve2416
theorem solve2405 : AffineWireTree.Solves t2405 goal := N2405.conclusion
theorem solve2404 : AffineWireTree.Solves t2404 goal := AffineWireTree.combine t2404 l2404 goal solve2405 solve2406
theorem solve2403 : AffineWireTree.Solves t2403 goal := N2403.conclusion
theorem solve2402 : AffineWireTree.Solves t2402 goal := N2402.conclusion
theorem solve2401 : AffineWireTree.Solves t2401 goal := AffineWireTree.combine t2401 l2401 goal solve2402 solve2403
theorem solve2400 : AffineWireTree.Solves t2400 goal := AffineWireTree.combine t2400 l2400 goal solve2401 solve2404
theorem solve2399 : AffineWireTree.Solves t2399 goal := AffineWireTree.combine t2399 l2399 goal solve2400 solve2417
theorem solve2398 : AffineWireTree.Solves t2398 goal := AffineWireTree.combine t2398 l2398 goal solve2399 solve2418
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
    have v2281 : Valid t2281 x := by
      refine push_valid 38 t1793 ⟨negLinear l1793, true⟩ x v1793 ?_
      change 0 < evalLinear (negLinear l1793) x
      rw [evalLinear_neg, e1793]
      exact neg_pos.mpr (hneg 5767 (by decide))
    have e2281 : evalLinear l2281 x = signedMass w 5436 := eval_mask w 5436 l2281 (by decide +kernel)
    have v2282 : Valid t2282 x := by
      refine push_valid 38 t2281 ⟨l2281, false⟩ x v2281 ?_
      change 0 ≤ evalLinear l2281 x
      rw [e2281]
      exact hpos 5436 (by decide)
    have e2282 : evalLinear l2282 x = signedMass w 5775 := eval_mask w 5775 l2282 (by decide +kernel)
    have v2283 : Valid t2283 x := by
      refine push_valid 38 t2282 ⟨l2282, false⟩ x v2282 ?_
      change 0 ≤ evalLinear l2282 x
      rw [e2282]
      exact hpos 5775 (by decide)
    have e2283 : evalLinear l2283 x = signedMass w 3143 := eval_mask w 3143 l2283 (by decide +kernel)
    have v2325 : Valid t2325 x := by
      refine push_valid 38 t2283 ⟨negLinear l2283, true⟩ x v2283 ?_
      change 0 < evalLinear (negLinear l2283) x
      rw [evalLinear_neg, e2283]
      exact neg_pos.mpr (hneg 3143 (by decide))
    have e2325 : evalLinear l2325 x = signedMass w 3271 := eval_mask w 3271 l2325 (by decide +kernel)
    have v2326 : Valid t2326 x := by
      refine push_valid 38 t2325 ⟨l2325, false⟩ x v2325 ?_
      change 0 ≤ evalLinear l2325 x
      rw [e2325]
      exact hpos 3271 (by decide)
    have e2326 : evalLinear l2326 x = signedMass w 7303 := eval_mask w 7303 l2326 (by decide +kernel)
    have v2398 : Valid t2398 x := by
      refine push_valid 38 t2326 ⟨negLinear l2326, true⟩ x v2326 ?_
      change 0 < evalLinear (negLinear l2326) x
      rw [evalLinear_neg, e2326]
      exact neg_pos.mpr (hneg 7303 (by decide))
    exact solve2398 x (fun j => hw.nonneg _) (weights_mass w hw) v2398
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := W113Vega13.PhysicalCase.solution
