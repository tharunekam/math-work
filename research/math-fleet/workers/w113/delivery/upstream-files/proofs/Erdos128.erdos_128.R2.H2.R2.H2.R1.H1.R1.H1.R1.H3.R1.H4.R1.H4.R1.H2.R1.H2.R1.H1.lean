import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
def t4650 := AffineClosure.negative t4608 l4608
def l4650 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t4651 := AffineClosure.positive t4650 l4650
def l4651 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t4652 := AffineClosure.positive t4651 l4651
def l4652 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t4653 := AffineClosure.positive t4652 l4652
def l4653 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t4654 := AffineClosure.positive t4653 l4653
def t4655 := AffineClosure.negative t4653 l4653
def l4655 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t4656 := AffineClosure.positive t4655 l4655
def t4657 := AffineClosure.negative t4655 l4655
def l4657 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,1]
def t4658 := AffineClosure.positive t4657 l4657
def l4658 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t4659 := AffineClosure.positive t4658 l4658
def t4660 := AffineClosure.negative t4658 l4658
def l4660 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,-1,1]
def t4661 := AffineClosure.positive t4660 l4660
def t4662 := AffineClosure.negative t4660 l4660
def l4662 : Linear 13 := ![-1,1,1,-1,-1,1,1,1,-1,1,-1,-1,1]
def t4663 := AffineClosure.positive t4662 l4662
def t4664 := AffineClosure.negative t4662 l4662
def t4665 := AffineClosure.negative t4657 l4657
def l4665 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,1,-1,1]
def t4666 := AffineClosure.positive t4665 l4665
def t4667 := AffineClosure.negative t4665 l4665
def l4667 : Linear 13 := ![1,1,-1,-1,-1,-1,-1,1,-1,1,-1,1,1]
def t4668 := AffineClosure.positive t4667 l4667
def l4668 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t4669 := AffineClosure.positive t4668 l4668
def t4670 := AffineClosure.negative t4668 l4668
def t4671 := AffineClosure.negative t4667 l4667
def t4672 := AffineClosure.negative t4652 l4652
def l4672 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t4673 := AffineClosure.positive t4672 l4672
def l4673 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t4674 := AffineClosure.positive t4673 l4673
def l4674 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,-1,1,-1,1]
def t4675 := AffineClosure.positive t4674 l4674
def l4675 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t4676 := AffineClosure.positive t4675 l4675
def t4677 := AffineClosure.negative t4675 l4675
def l4677 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t4678 := AffineClosure.positive t4677 l4677
def t4679 := AffineClosure.negative t4677 l4677
def t4680 := AffineClosure.negative t4674 l4674
def l4680 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t4681 := AffineClosure.positive t4680 l4680
def t4682 := AffineClosure.negative t4680 l4680
def t4683 := AffineClosure.negative t4673 l4673
def l4683 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,1]
def t4684 := AffineClosure.positive t4683 l4683
def t4685 := AffineClosure.negative t4683 l4683
def l4685 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t4686 := AffineClosure.positive t4685 l4685
def t4687 := AffineClosure.negative t4685 l4685
def t4688 := AffineClosure.negative t4672 l4672
def l4688 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,-1,1,-1,1]
def t4689 := AffineClosure.positive t4688 l4688
def l4689 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t4690 := AffineClosure.positive t4689 l4689
def t4691 := AffineClosure.negative t4689 l4689
def l4691 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t4692 := AffineClosure.positive t4691 l4691
def l4692 : Linear 13 := ![-1,1,1,-1,-1,1,1,1,-1,-1,1,-1,1]
def t4693 := AffineClosure.positive t4692 l4692
def l4693 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,1]
def t4694 := AffineClosure.positive t4693 l4693
def l4694 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t4695 := AffineClosure.positive t4694 l4694
def t4696 := AffineClosure.negative t4694 l4694
def l4696 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t4697 := AffineClosure.positive t4696 l4696
def t4698 := AffineClosure.negative t4696 l4696
def t4699 := AffineClosure.negative t4693 l4693
def t4700 := AffineClosure.negative t4692 l4692
def l4700 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,-1,1]
def t4701 := AffineClosure.positive t4700 l4700
def t4702 := AffineClosure.negative t4700 l4700
def t4703 := AffineClosure.negative t4691 l4691
def l4703 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t4704 := AffineClosure.positive t4703 l4703
def l4704 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t4705 := AffineClosure.positive t4704 l4704
def t4706 := AffineClosure.negative t4704 l4704
def l4706 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t4707 := AffineClosure.positive t4706 l4706
def t4708 := AffineClosure.negative t4706 l4706
def t4709 := AffineClosure.negative t4703 l4703
def l4709 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t4710 := AffineClosure.positive t4709 l4709
def t4711 := AffineClosure.negative t4709 l4709
def l4711 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t4712 := AffineClosure.positive t4711 l4711
def t4713 := AffineClosure.negative t4711 l4711
def t4714 := AffineClosure.negative t4688 l4688
def l4714 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,-1,1]
def t4715 := AffineClosure.positive t4714 l4714
def t4716 := AffineClosure.negative t4714 l4714
def l4716 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t4717 := AffineClosure.positive t4716 l4716
def t4718 := AffineClosure.negative t4716 l4716
end W113Vega13.C08

namespace W113Vega13.C08.N4654
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4654
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4654.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1b2d6a7b9b446898960,0x1011011020011,[.raw 2 0x1d75ff5 8 0x133020a04013002]⟩,⟨2,0xb09e1a22ce49cd19750,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x1122aa39b92e2f880b2,0x101001020011,[.raw 2 0x377dff5 13 0x13402012b19270126320c1909]⟩,⟨2,0x60f341b18a4036eee6,0x102001010011,[.raw 2 0x37fddf5 8 0x134020131020a04]⟩,⟨2,0x3610899d583f7920048,0x101001010021,[.raw 2 0x377ddfd 8 0x134020127020c04]⟩,⟨2,0x810fe24b8e3c20a4e30,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x45ac5c732bd8de06550,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1958a61745e92f207a0,0x1001011020011,[.raw 2 0x1f75ff5 8 0x133020130020a04]⟩,⟨2,0xde5322a48a140bba70,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x128306ab760dd807500,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x31e66b6e3ae17ad5b0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x51085a6b414525b47b0,0x1002101111000,[.raw 2 0x1fdd57f 8 0x13502012f020b04]⟩,⟨2,0xe1c8cf52d0c8ea31f0,0x1001201111000,[.raw 2 0x1f7d57f 10 0x13502012f0224020b06]⟩,⟨2,0x3ab90944971d0c5a30,0x1001101211000,[.raw 2 0x1f5dd7f 12 0x13502012f02240223020b08]⟩,⟨2,0x4b504932ee9299fed30,0x110210000111,[.raw 2 0x35f7fd5 10 0x12f0224020b06013502]⟩,⟨2,0x3047c21473756464690,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0xe253a82f99a0f9bd0,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x50e0ec27720d98bd30,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x475ae39fe4f529aa90,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4654.length) := [(0x1b91892c965b22f32f20,3,15),(0x2a9fc18328122a22e340,3,16),(0x72ffc8b17157c587660,3,33),(0x26bb4878290f5bc3010,3,42),(0x2847f162ed4261de350,3,43),(0x8cb8ac35af415de8d8,10,40),(0x6e433fa1390832546e0,12,15),(0x67f217d18172c45a720,12,16),(0x11b48fa9b2fa88cdb60,13,13),(0xfe7657940e8ef41d40,13,14),(0xe0f90e9a5787f3a7660,13,35),(0x2cb0145b9fcbccf9086,13,52),(0x717f8e337d054ac2e0,14,16),(0x4e8a79cca4b882d23f8,14,52),(0x122e586bb59577cdba,15,43),(0x46d93ffca1eced50220,16,16),(0x160c5912e478c4b08d0,16,43),(0x2ea64fd27db8e23708,17,43),(0x622c2cc8ef60599de5e,17,52),(0xa9475fe30355d771a,18,43),(0x61160063ff7bf940240,20,35),(0x2c35c8d0f4a47d6138,20,43),(0x128eadf65988c6fa1b60,20,53),(0x2aa86a89953cf4898770,21,47),(0xc57b17aeae2e892720,22,22),(0x13c4f8913abea8e29420,22,36),(0x9168982bcc43540630,22,43),(0xf94a8b700c91ac2c4e0,22,53),(0x33c13314503c73d660,23,47),(0x1177d02c49be9502da0,25,25),(0xc65cabd2fd3f5289400,25,47),(0x1caa10b069e33e68c0,25,52),(0x1e8026e0a25dce5f220,26,36),(0x18349488d34f60493800,27,36),(0x294c126beae4241d560,28,36),(0xd2779bce251f5e3b3b0,28,53),(0x1313123baebef7e6ea0,29,31),(0x2fe64cf13fc8bf98550,29,52),(0x46db9c5d1774eab6840,30,31),(0x11b4171a4942db8c1a0,31,31),(0x8cab82f23daf75d7a0,31,40),(0x8b9df347438360e66a0,31,47),(0x12146b3e0af34bf5029e,31,52),(0x21397c024213c93e1a0,32,32),(0x2a1bc55666d9ca33c0,32,38),(0x578e8925b7bc8c6fa0,32,40),(0x25567c6ddc5afd94bb60,32,45),(0x13749265e1bec4feffd0,32,48),(0xbab577c562ef1e9a560,33,35),(0x1ef88ee5a976c12370,33,40),(0xbd6bbc65275c82e0532,33,52),(0x14d7ebd9bde54cb65c0,35,41),(0x7792db0536bac7a430,35,42),(0x3af363d2bf0bf5ef90,36,40),(0x26939f8479db1d21e80,36,41),(0x1240c0e4340265edc90,36,42),(0x1de9cd662d77a9648,38,48),(0x3a6c107b9430719b03,40,43),(0x4c3cbf1b369872996c,40,46),(0x1638aa5a529c62c1a80,40,47),(0x20f85803d8a2088c508,40,51),(0x70b69dcdc9fe41e690,42,53),(0x8efac41c3e629d39dc,43,47),(0x3f53e262ba979a43edf,43,48),(0x38845c0316403fe180,43,49),(0x4f7c65efaad3e31d4bf,43,50),(0xcb8070fe169cc0ef0e0,44,53),(0x371f205be4f8c4891ad8,45,51),(0x38e68913a83b7f217bd0,48,51),(0x644b599fec1233bce00,49,53),(0x22af0455b809eaa2b48,50,50),(0x22c87bb322d7810d2e4d,51,52),(0x1944e7b7858d6b5378b8,53,53)]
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
theorem conclusion : AffineWireTree.Solves t4654 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4654

namespace W113Vega13.C08.N4656
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4656.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x472b3f3c1fb14816538,0x101001010021,[.raw 2 0x377ddfd 8 0x134020127020c04]⟩,⟨2,0x496024b31b3206fe504,0x102001010011,[.raw 2 0x37fddf5 8 0x134020131020a04]⟩,⟨2,0x316eca8367f7fc399be,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x55c8b551606b0b8ce0a,0x1001011020011,[.raw 2 0x1f75ff5 8 0x133020130020a04]⟩,⟨2,0x4a28fd0cf128d0785d4,0x1100101011002,[.raw 2 0x17ddd7f 31 0x1360224041930018c2f022a0a27142350221020061e0a1c1a19101601a517]⟩,⟨2,0x291a123d5f4cd7754fc,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x8f3152d83b1e03a756,0x100101010012,[.raw 2 0x37dddf7 18 0x13402240401360131012f02240223020a0c]⟩,⟨2,0x3d4b14f422bbac831a,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x1cfc330f47775cefdd2,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x1714a49f44fc687bca,0x100101111002,[.raw 2 0x37dd57f 16 0x136012d0127022402230a012f020c04]⟩,⟨2,0x3c07862de300db3d930,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x2f98b022be1bd65884,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x331d1ef2f00c464b42,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4656.length) := [(0x272cbb77e92b3459fb8,3,40),(0xb86eb8ec7cf99464fc8,6,24),(0x19da0c0b4b5c3d708d8,6,27),(0x1bcf6313549f8096b0d8,6,29),(0x15129318ee1dcfaf952,6,42),(0xc847b65b4e93e72b6d8,6,44),(0x407f7bfbd08ca6498f0,13,35),(0x34b0a57752aa7b175a,13,39),(0x11dfef2caafa4be259c,13,53),(0x380e9b7f1eb6aaf50b0,14,35),(0xc69aa92095ce8018e6a,14,39),(0x2b1d87727913b79ce42,14,52),(0x83dc5688d5697496800,15,54),(0xbbd6e146c9b0536d94c,16,36),(0x5751153f38eb5bde6d0,16,39),(0xf6cf9735db31af5b662,16,54),(0x32983d3ae30022b4cce,18,54),(0x12639c6bb0165b90110,20,20),(0x2b90a21e92c1223cfa8,20,21),(0xfc47ff01331eb2b0d8,20,23),(0x3e158e94091fdecaf44,20,36),(0x4465c9cbe86c0a7bdb0,20,39),(0x2518362a9f6efaecee0,20,47),(0x54d18b79024916ad700,20,49),(0x11b5c15bf844b7ad0f9c,21,35),(0x66caeb15efbd00f3b08,21,47),(0x2326c31c01b45c8c920,21,52),(0x66348ece2cc226960ac,22,36),(0xf0e657b89d7aa1090,23,29),(0xee21603d80ec4a113e,23,47),(0x25a3fdb4d89b292968,23,49),(0x7374e3d5fbcb71b8a8,24,43),(0x2bc02dfd1ff8b30b7b0,25,25),(0x17844a1b94aa018ea8,25,42),(0xb105a3cd0807dc41a82,25,52),(0xa414f60532f60852be4,26,36),(0xa4a5494b4ed862041b0,26,54),(0xe6d31b32d069dad1d4,27,54),(0x38c921348278ddf316c,28,36),(0x98d127d040840196eb0,29,45),(0xce87b92485c6e4b187c,29,54),(0x1a6b11d9b8d956e00fe8,30,36),(0x13b2f4a364c0d31b286,30,51),(0x39b790a0ce743b4a7e0,30,53),(0x1ec1bd7198565d3376a,31,39),(0x6f1c1947e8f360a0bbc,31,51),(0x8cf2a12601e8714bab2,31,52),(0x5e3755a5f5251adfec4,32,32),(0x7f86a9706a1e02a0564,32,35),(0x5b976fa1813cf99f36,32,43),(0x58efce1553783eb033e,32,44),(0x14e15959fd17a94c847c,32,45),(0x51e684a326fa3a6d810,32,47),(0x7063ccf7bb84eea0aec,32,49),(0x90420cead6e6e59e62,32,52),(0x52ffbf9d0b6ef2e5bb6,33,54),(0x16403ee313b4c9759c2,34,43),(0x15e2dc2d2b931540bde,35,38),(0x53bbde4812af865cb6,35,43),(0x1284acf3c07aa159538,36,40),(0xfa63e9a66e074e2e10,36,41),(0xdd2cfa242fd7f00b0b,37,43),(0xaf68a2742bb4189359,38,47),(0x5a264ad7de078ab889,39,40),(0x63a736515d14d648be,39,42),(0xb091addf5e3b8b715,40,43),(0xa41c526557fa12e3a3,40,47),(0x86679bfeaee124b968,40,51),(0xbbb3f0d46ae64dfdf1,41,47),(0x454b6e01e76f4af88,43,43),(0x26dcc29a47cb4a2f5e,43,44),(0x5419058853f154c717,43,54),(0xcff38be695a626a0e4a,44,51),(0x7d8908d787ac552c77,45,45),(0x1eafb6429460c1df3676,49,51),(0x2c8344caa5572c9bb53a,51,53),(0x1b6c32d3c4da06ab392e,53,53)]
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
theorem conclusion : AffineWireTree.Solves t4656 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4656

namespace W113Vega13.C08.N4659
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4659
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4659.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1b62252b032e619f48c6,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xb4fc7e45baa98b1c2c20,0x101001010021,[.raw 2 0x377ddfd 8 0x134020127020c04]⟩,⟨2,0x97fd2e53422aba00f2e2,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x1161ed0f642d29e4915d2,0x102001010011,[.raw 2 0x37fddf5 10 0x1340201370131012706]⟩,⟨2,0x2ebd0f2eae5be3679e6,0x100100121100,[.raw 2 0x37df75f 10 0x1300201370133012706]⟩,⟨2,0xa150f013f0d8a1c0cea,0x1101001210001,[.raw 2 0x177ddfd 19 0x1380137013601320131012d0423020f012702]⟩,⟨2,0xa9c5a181532336454996,0x1100201011001,[.raw 2 0x17fdd7d 29 0x1380201c8364b34642f322c032a02263223141d0a1c1e18321402ac17]⟩,⟨2,0x3f64ce6ff6d01376d2c2,0x1100101011002,[.raw 2 0x17ddd7f 23 0x1380219360530372f012a32230a1c081a021902165013]⟩,⟨2,0x39acccbc0bd474f5fbb8,0x1101001211001,[.raw 2 0x177dd7d 23 0x233805371e340531052c012646230c160a124113013602]⟩,⟨2,0x12043684879400ff9bc20,0x1001011020011,[.raw 2 0x1f75ff5 10 0x1330201370130012706]⟩,⟨2,0x76825a6235e185a2579a,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x416293607e41d07fccb8,0x1010210100110,[.raw 2 0x1df77d7 12 0x136020c040138012f012c06]⟩,⟨2,0x10a7f2831128bd2ea5f2,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x3ed7ca08cbd67ac10d58,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x139a6743fb23b31b7486,0x110100120100,[.raw 2 0x35df7df 12 0x13701360130060133020304]⟩,⟨2,0x221fbc8ebdd972f07152,0x110100121100,[.raw 2 0x35df75f 10 0x1370130012706013302]⟩,⟨2,0x3a92b477b4e5382c277c,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x6bb9ac29b6c513e2f934,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4659.length) := [(0xa022c0b9f9280b06bb60,3,14),(0x2d6b54807eb85706bc64,3,41),(0x11a3f7c93d1d7200b93a,3,42),(0x438b4074a5f438123d78,6,19),(0x1398d51996d3bc5365a1c,6,29),(0xe019dda15b2de9a3520,6,41),(0x84b953321cebf4f1cd84,6,42),(0x19f1497f13affc6e7286,13,52),(0x1828c0e3b8bdded09dac0,13,56),(0x120d9e8a80d4fca0873bc,15,35),(0x3970bdb516553a6ce2a0c,16,56),(0xff64d397b341e53bb050,17,35),(0xa44ef115a8238d0c6cc,19,35),(0x167b5d440ab31e3d5217e,19,56),(0x807d7a8fd30954135db0,20,21),(0x1f5c58bfae86165c15a0,20,22),(0x2289782a676b962b51260,20,47),(0x230abe0616ef0f8552666,20,49),(0x578a8fad4b3910573e48,21,54),(0x35701541f948a683a808,22,22),(0xac6fe32e7659f13b2050,23,29),(0x2d765862616778a4f908,23,47),(0x3a548bcc12303207a3fe,23,52),(0xa57eef61aa654d3d8ce,23,54),(0xdb6fe10b8c9829e7864c,25,25),(0x2d6372ec490dbaefb7ff2,25,52),(0x1c125ca1e1f341002b398,25,54),(0x1eac69fc9079a56ccc4c8,26,56),(0x1e4121f774decd7c1250,27,56),(0x7d4e7bd82b8cafddeb9a,29,45),(0x18c14f7625bd9905630f8,29,52),(0x807118358bbaa400a012,30,47),(0x66b492ad07993d1d43c,31,31),(0x605347a5ba39d94bbad6,31,51),(0x2246e4cbdc5b35145595c,31,52),(0xc566818938d5c63c407c,31,56),(0x135fca8b486124ac64ad0,32,32),(0x2ec1f6944ee2bf170ab8,32,35),(0xccc07c0f37e01ff71c,32,38),(0x54e1f3d20904d84407e,32,43),(0x20addd5b24d443f70f6aa,32,44),(0x3f065bfd4b10eb2292eac,32,45),(0x2e2f82bcdda23f8632db0,32,47),(0xabcc1238dbd5b86fe870,32,49),(0xf373960cd778860fe23c,33,35),(0x6bdd5dc3ede0ac3cb24e,33,47),(0x56f84a7c2add201b9db8,33,52),(0x18af590af2d2b43ee2d4,35,41),(0x9a1888217758d7ba4948,35,43),(0xd7ab220c2e4cd9a564e,36,40),(0x5d547525842b8a69a,38,38),(0x1ecc9812861c099a422,38,43),(0x19f7d0b479a88799433d,38,52),(0x32d45de003d36db9b624,39,40),(0x23a4bcb6b72ca915db,40,40),(0x13229622d652edd698a,40,43),(0x1a861e37fb8157c5baf,40,47),(0x249e75a93203806f7745,40,51),(0x7de525d8f02a74162e7,40,52),(0x30319f1bd34f4fc7748,40,54),(0x6a14d8d50aaafddfc2e6,41,47),(0x31daaefd897df7954bf8,41,56),(0x52344a798a47953ea0,43,43),(0x82fc869adbd87a03640,43,44),(0x834588a51c146c834f76,43,49),(0x7a08964f017861725437,43,55),(0x744d280a35a5a9605914,43,56),(0x4bc9207bc24066fdd2493,44,51),(0x32817cdd9cfc3f2567f0,48,55),(0x9a93473d4089c3ad15cb9,49,51),(0xc3569bc15ce6d4ffa9fbc,51,53),(0x2f8940d9cfa6a8d653f16,52,52),(0x6d9ee7d8d9fb64a139861,53,53),(0x1ce6482ff75771c92a2dd,54,54)]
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
theorem conclusion : AffineWireTree.Solves t4659 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4659

namespace W113Vega13.C08.N4661
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4661
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4661.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x23cf3b300bbc7e76375445e6,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2924879772329029d3c9f10,0x101001020011,[.raw 2 0x377dff5 13 0x13402012b19270126320c1909]⟩,⟨2,0x9a7481695367db1041c49c8,0x102001010011,[.raw 2 0x37fddf5 10 0x1340201370131012706]⟩,⟨2,0x106ecf8f90e8ef2e6624384,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x7b93e091d313d8c65d363e8,0x1001011020011,[.raw 2 0x1f75ff5 10 0x1330201370130012706]⟩,⟨2,0xfbe854fbf8407f3e6ae449e,0x101001011021,[.raw 2 0x377dd7d 10 0x1340203040136020c04]⟩,⟨2,0xd92403ad5a76bebdd2d6f78,0x1110010000211,[.raw 2 0x15f7ff5 23 0x135020c040a39053605340f31052f052d082002190f11]⟩,⟨2,0x147f0778a2a81543bd44d12a,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,0xd08cba18a5dc710b6a0e670,0x100100121100,[.raw 2 0x37df75f 33 0x1300202c539323701fa36323532334b2f032b052808260196241e155a0d039019]⟩,⟨2,0x171dc53f6d8511bb07dae29c,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x108839779afd5fa942559998,0x110010000112,[.raw 2 0x35f7fd7 31 0x1350246390a371e362d310a2d012b012a012828241e230a20041c0812461b]⟩,⟨2,0x8a0dfa5791952e629f48940,0x110010001112,[.raw 2 0x35f7f57 20 0x1350203040139013701360131012d022402230e]⟩,⟨2,0x3530051c8692217517af3d2,0x1012110101100,[.raw 2 0x1dd775f 10 0x1370131012706013402]⟩,⟨2,0x73754122f981b9360aa0f70,0x1001100111200,[.raw 2 0x1f5f57f 16 0x13901370136013101300a0135020604]⟩,⟨2,0x55738165d14f62103ea9908,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040136020c04]⟩,⟨2,0xdd8663db318305593969754,0x200100111100,[.raw 2 0x3fdf55f 10 0x1300201390135012506]⟩,⟨2,0x29b71d75538730c762f1db2,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x6063f50aa72914dada179ae,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x2ec778eb8226f5eabaa68ee,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0x68ec90f72e5a3380e2a711e,0x100100211100,[.raw 2 0x37dfd5f 14 0x130020139012f0125022402230a]⟩,⟨2,0xadc18adb8750314162c7e2,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x227d2b0db71f7eeb1d054c,0x1110101010002,[.raw 2 0x15dddff 18 0x137022404013901350131012d012702230c]⟩,⟨2,0x2eab78e4640429a5accb046,0x1100101111200,[.raw 2 0x17dd57f 10 0x130020c020606012f02]⟩,⟨2,0x711d75b1bf867e42297578e,0x1002001011011,[.raw 2 0x1ffdd75 10 0x139020130012f012506]⟩,⟨2,0x39eb0c2cba657f903fbaee2,0x21010101110,[.raw 2 0x3f77757 10 0x1380203040137022404]⟩,⟨2,0x3abbbe0cfa4e5cb40d1e7ee,0x1010101112,[.raw 2 0x3f77757 18 0x13901350131012d012702230c0137022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4661.length) := [(0x3c9f665588cc5f139787162,6,41),(0x7e4e37d54b530252418713c,14,31),(0x20aed9279046029b4539829c,14,53),(0xc4bf96bb3ee898f3766f134,16,16),(0x4374dff35cb048d45b944ec,16,22),(0x1fb4e5fc0e7ca8ad3ac1abc,16,31),(0x131873b7a12f863b4328bd48,16,32),(0x653fd472c5417b9b2d8dc98,16,43),(0x106a0bb09481a2a6ea54ad14,18,57),(0xf40b9f93f27e0f0bf8f9b34,20,20),(0x1f20662d2b8f39d28a75c00,20,22),(0x3ab4cff0f89e78448676662,20,40),(0x71bf927d00ea932d6bf41de,20,49),(0x312a0ae2afc38adcee0d928,21,40),(0x2bdabbd701f2fad525079120,21,56),(0xe3882502d99d1c0502555e0,22,54),(0xd198b331dcbce0e4edf108,23,25),(0x6b43b4f54c09011b1c9d6c,23,40),(0x4924cd4848946c7a23532c52,23,56),(0x4d50837a675fb6b14e45f74,24,25),(0x1690a1a49b24ebec8b8ad48,25,43),(0x15a2afc1d995f5e3322cec9c,25,49),(0xc9c3a89a1e1df50f36d6e10,25,54),(0x3bf8309d9afd5e328b5b9198,26,36),(0x3d723e5a7cb6264e31afb1c8,26,57),(0xd06ec9d917557a8be399ff0,27,57),(0x12461a6a4a093a52428e57c,29,32),(0x6f322ee5200025e7a1120,29,38),(0x13b00a76ed36505365921d2,29,40),(0xeaa1b7d684fb496e17364a6,29,45),(0xe03d6fcba30a6de95deb490,29,52),(0x1c11bc4d1811cf1ea53382b0,30,31),(0x59f88bb19918c473307c34,30,42),(0x36fed9b134fed98791cbfd4,31,31),(0x28b7b902a1b5ba97a1e97e6,31,40),(0x269033429161809daf4e0b32,31,53),(0x612dfe24ebe7eaf0d8d32e,32,38),(0x7e183245fd54be008ad59e,32,41),(0x5bce2efc9a0355a4ac6d193a,32,44),(0x2eaa1f450dfd07b2b6b2c02e,32,48),(0x13c5eccb4eaad05c1bbb3794,32,52),(0x1b73bea48f3df54d75dc8bb6,33,52),(0x4e9a7f9b22f2e2320d89af4,35,41),(0xcb4e9d8db086ceada4939a2,36,40),(0x2112df1b196fd3aa43e2932,36,42),(0xbeb1e60d70d993995753a6,36,43),(0x12c8a5aa0f44fa0709ac312,37,43),(0x13be0293e7128f23710de2,38,40),(0x27eaad73bf23acf0e07760,38,43),(0x5be5cc7506fd0c512f89ad,38,48),(0x2df81078084f5f7dcad7caa,38,55),(0x176f76018b2512d0ad3145e,38,56),(0x3607c3c8a33bea4731b3f2,40,40),(0x12b023cbbee17a54313e012,40,43),(0x6a53091e1b0295593f5c5a,40,51),(0x6eb8905b29c750fbbe7a080,40,54),(0x7f802e351a88bb4b8f74864,40,57),(0xa665fb47ad55cbe2581a410,41,45),(0xce2717a7493943a3ca09239,41,57),(0x40fa03047dea1e5d4c37cc2,42,52),(0x180bc19fe557520045df71be,42,54),(0x467006a8e601e48d3fa96f6,42,57),(0x44d27696e0feee9cefecfed,43,48),(0xab311de1ebb5d7f401248d3,43,50),(0x632e5f666176bdee45e727c,43,53)]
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
theorem conclusion : AffineWireTree.Solves t4661 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4661

namespace W113Vega13.C08.N4663
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4663.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xcd81912,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x1bd7c57,0x101001020011,[.raw 2 0x377dff5 13 0x13402012b19270126320c1909]⟩,⟨2,0x9a3f8d9,0x101001010021,[.raw 2 0x377ddfd 8 0x134020127020c04]⟩,⟨2,0x517bda,0x101001011021,[.raw 2 0x377dd7d 10 0x1340203040136020c04]⟩,⟨2,0x7016934,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x3c591c7,0x102001010011,[.raw 2 0x37fddf5 10 0x1340201370131012706]⟩,⟨2,0x5b9d67,0x101001021011,[.raw 2 0x377df75 15 0x1340203041936012b0126320c1909]⟩,⟨2,0xc70658,0x1201001011011,[.raw 2 0x1f7dd75 8 0x132020304013902]⟩,⟨2,0x11d33bf,0x100100121100,[.raw 2 0x37df75f 10 0x1300201370133012706]⟩,⟨2,0xd489b3,0x1010110120100,[.raw 2 0x1dd77df 15 0x1936012b0126320c19090134020304]⟩,⟨2,0x1c8164,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013502]⟩,⟨2,0x304afb8,0x1100101210001,[.raw 2 0x17dddfd 14 0x12d02240223020c080138020304]⟩,⟨2,0x1c3af17,0x1011010200110,[.raw 2 0x1d77fd7 14 0x138020c04012d02240223020308]⟩,⟨2,0x168959f,0x1012010100110,[.raw 2 0x1df77d7 10 0x138020c04012d020304]⟩,⟨2,0x2aa335,0x1001011020011,[.raw 2 0x1f75ff5 10 0x1330201370130012706]⟩,⟨2,0x11234bf,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x133020139020304]⟩,⟨2,0x98d579f,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x1885be,0x1011011020011,[.raw 2 0x1d75ff5 10 0x1370133012706013002]⟩,⟨2,0x4043895,0x1001011100210,[.raw 2 0x1f757f7 14 0x13a0201370130012f022402030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4663.length) := [(58668,0,0),(0x1c5af,0,1),(0x1c987,0,2),(0x1cd3f,0,3),(0x1cf87,0,4),(0x1ccbb,0,5),(0x1c6ca,0,6),(0x1ccdc,0,7),(0x1c78c,0,8),(0x1d259,0,9),(0x1cacb,0,10),(0x1ca63,0,11),(0x1ce8e,0,12),(58789,1,1),(0x1ce52,1,2),(0x1cc99,1,3),(0x1c998,1,4),(0x1cd56,1,5),(0x1caeb,1,6),(0x1ca49,1,7),(0x1cb93,1,8),(0x1c95a,1,9),(0x1cb64,1,10),(0x1cf6c,1,11),(0x1caaf,1,12),(0x288eace2,1,45),(59074,2,2),(0x1cb9f,2,3),(0x1c6f0,2,4),(0x1cb9c,2,5),(0x1cd33,2,6),(0x1ccbb,2,7),(0x1cc9f,2,8),(0x1c936,2,9),(0x1cd50,2,10),(0x1cc7c,2,11),(0x1c9c7,2,12),(58714,3,3),(0x1cc26,3,4),(0x1caa4,3,5),(0x1caa6,3,6),(0x1cabf,3,7),(0x1caa8,3,8),(0x1cab9,3,9),(0x1cab2,3,10),(0x1caa0,3,11),(0x1caa0,3,12),(0x11d410dc,3,15),(0x10568d5f,3,17),(0x2cc7d610,3,18),(0x876159b,3,19),(0x1bb569c7,3,25),(0x18c11b93,3,30),(0xd9b0a55,3,32),(0xa86bb47,3,35),(0x8dd0aec,3,37),(0x1325eeef,3,48),(0x5e30d118,3,50),(58534,4,4),(0x1cd06,4,5),(0x1ce0d,4,6),(0x1d27f,4,7),(0x1cad6,4,8),(0x1d2a1,4,9),(0x1ce14,4,10),(0x1c324,4,11),(0x1d113,4,12),(58521,5,5),(0x1cb11,5,6),(0x1c94f,5,7),(0x1cae2,5,8),(0x1c9af,5,9),(0x1c950,5,10),(0x1cd8c,5,11),(0x1c86b,5,12),(59490,6,6),(0x1c4ae,6,7),(0x1d139,6,8),(0x1c336,6,9),(0x1c893,6,10),(0x1d421,6,11),(0x1c626,6,12),(0x1d4154a8,6,16),(0x30e8aba,6,32),(0x436e8152,6,35),(0x178b7e48,6,39),(0x79b2d1a,6,44),(0x19f5d625,6,52),(0x6e205c46,6,56),(58246,7,7),(0x1c6b2,7,8),(0x1c9d3,7,9),(0x1c7a3,7,10),(0x1cecb,7,11),(0x1c6de,7,12),(59725,8,8),(0x1c4b9,8,9),(0x1cb61,8,10),(0x1d1a4,8,11),(0x1c9ac,8,12),(59159,9,9),(0x1c870,9,10),(0x1c807,9,11),(0x1cd3f,9,12),(58707,10,10),(0x1cf4c,10,11),(0x1c85d,10,12),(0x23101862,10,49),(58407,11,11),(0x1cbd5,11,12),(58971,12,12),(0x10fc7c,12,40),(0xf46895,16,43),(0x35107622,18,36),(0x13a60973,18,51),(0x54dde25,20,55),(0x15399a2b,22,36),(0xa5400f,32,40),(0x2adb8a90,32,45),(0x1aa5342b,35,36),(0x8f60ef,35,43),(0x24e36438,35,45),(0x67a6203a,35,47),(0x75ac070,35,51),(0x2de20cb1,35,55),(0x35877d5,36,40),(0x27a94f6,36,44),(0x73e9f21,36,47),(0x7e3c08ae,36,48),(0x7463f4c,36,49),(0x50b78ba3,36,52),(0x1124b55f6,36,53),(0x7a072090,36,55),(0x107420,38,43),(0x36f2b0,40,43),(0x1a30478,40,47),(0x18561f7,43,44),(0x16a3ef7,43,48),(0xbe3fa9,43,50),(0x1d14c5,43,51),(0x265f69e,43,52),(0x128d9fd,43,58),(0x142e923e,44,55),(0x7c5ee0bb,45,51),(0x20a0980,45,52),(0xc602f5c,45,54),(0x33dc269,48,51),(0xb46dc62,48,55),(0x646e8ba,49,51),(0x1f589194,49,54),(0x1630d8b6,50,55),(0x780cad5,51,52),(0x46a002c9,51,53),(0x243f3f73,52,55),(0x3e5be1,55,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5764f8e,![0,1,-1,0,-2,1,0,-1,4,4,-1,-4,1]),(0x5225e6b,![2,3,0,0,-3,-4,0,2,0,0,2,2,-2]),(0xea361,![21,27,-1,0,-27,-40,0,20,-2,-5,21,22,-15]),(0xdc4c8,![23,-2,-9,0,-27,12,12,34,1,4,28,-40,34]),(0x790e4,![18,5,0,0,15,3,-25,12,-40,16,-16,-19,-15]),(0x178b9b,![1,-28,3,0,40,-6,-25,-23,-14,-22,-9,31,-8]),(0x112f91,![9,9,25,0,-23,-22,-33,28,-20,-16,40,10,-22]),(0xef79f,![33,-11,-16,0,16,-6,-40,7,-27,35,2,-35,36])]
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
theorem conclusion : AffineWireTree.Solves t4663 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4663

namespace W113Vega13.C08.N4664
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4664.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x36f6d,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,9267,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013502]⟩,⟨2,0x2729d,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,57199,0x201001010011,[.raw 2 0x3f7ddf5 10 0x134020139020c020306]⟩,⟨2,3333,0x1201001010011,[.raw 2 0x1f7ddf5 8 0x132020139020304]⟩,⟨2,44602,0x102001010011,[.raw 2 0x37fddf5 10 0x1340201370131012706]⟩,⟨2,36854,0x101001010021,[.raw 2 0x377ddfd 8 0x134020127020c04]⟩,⟨2,13994,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,24280,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,14666,0x1101001211001,[.raw 2 0x177dd7d 12 0x12d0223020c020308013602]⟩,⟨2,0x1b6d9,0x110201011001,[.raw 2 0x35fdd7d 12 0x13a02060401360132013106]⟩,⟨2,0x1b8a7,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,7467,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,53323,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909013402]⟩,⟨2,15411,0x1210110101100,[.raw 2 0x1dd775f 10 0x139020c020306013402]⟩,⟨2,14558,0x1011011020011,[.raw 2 0x1d75ff5 10 0x1370133012706013002]⟩,⟨2,65080,0x1001010100112,[.raw 2 0x1f777d7 16 0x1320131012f022402230a013a020604]⟩,⟨2,8581,0x1001010120110,[.raw 2 0x1f777d7 14 0x13801330130020c08013a020604]⟩,⟨2,20685,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4664.length) := [(8210,0,0),(17286,0,1),(17059,0,2),(16242,0,3),(16235,0,4),(15318,0,5),(16181,0,6),(17392,0,7),(15678,0,8),(15654,0,9),(16124,0,10),(16336,0,11),(16062,0,12),(7897,1,1),(16101,1,2),(16274,1,3),(17351,1,4),(15453,1,5),(16246,1,6),(17574,1,7),(15656,1,8),(15551,1,9),(16450,1,10),(16264,1,11),(15956,1,12),(7918,2,2),(16233,2,3),(16200,2,4),(17042,2,5),(16241,2,6),(15163,2,7),(16838,2,8),(16815,2,9),(17051,2,10),(15819,2,11),(16201,2,12),(8206,3,3),(16179,3,4),(16427,3,5),(16480,3,6),(16486,3,7),(16434,3,8),(16489,3,9),(16436,3,10),(16420,3,11),(0x9f4ea,3,12),(0xa7c74,3,16),(0x35732,3,17),(0x19250,3,20),(0x77dc6,3,32),(0x1989a,3,42),(0x1675aa,3,44),(0x8b901,3,48),(0x6f2c3,3,49),(0x14f0f2,3,55),(0x2e980f,3,58),(7794,4,4),(16915,4,5),(16196,4,6),(14943,4,7),(17242,4,8),(17324,4,9),(16389,4,10),(15327,4,11),(16363,4,12),(8376,5,5),(16483,5,6),(16308,5,7),(15886,5,8),(15922,5,9),(15808,5,10),(17407,5,11),(16608,5,12),(8204,6,6),(16502,6,7),(16451,6,8),(16440,6,9),(16430,6,10),(16415,6,11),(16506,6,12),(0x96fce,6,16),(0x88f75,6,20),(0xa0296,6,30),(0x38a8c8,6,35),(0x22b0b,6,37),(0x2bc41f,6,56),(0x1f9b38,6,58),(8008,7,7),(17385,7,8),(17355,7,9),(17264,7,10),(15410,7,11),(16336,7,12),(7840,8,8),(15720,8,9),(15461,8,10),(17206,8,11),(16521,8,12),(7835,9,9),(15471,9,10),(17221,9,11),(16527,9,12),(8093,10,10),(17402,10,11),(16424,10,12),(7874,11,11),(16440,11,12),(0x20c388,11,36),(8233,12,12),(86767,12,43),(0x34ff52,12,49),(25961,14,51),(0x1934d,15,36),(0xbc118,18,51),(0x9ba41,20,35),(92354,22,51),(0x281a9,24,35),(0x1aefc,24,52),(0x795f6,26,36),(22099,28,36),(70608,31,36),(0x2f5c2,31,51),(0x5a09d,32,35),(0xa3660,32,36),(7295,32,40),(0x45fcd,32,45),(0xf7750,32,49),(0x46e1c,32,50),(0xaa92f,32,52),(94838,32,58),(0x4b34d,33,36),(0x1cddc,35,43),(0x52902,35,49),(0xa3e66,35,58),(19508,36,43),(0x14b588,36,55),(0x17de72,36,57),(0x1f337f,36,58),(347,37,43),(686,38,43),(39793,38,58),(0x11f798,39,49),(2407,40,43),(30201,40,47),(30363,43,44),(0x65e06,47,53),(0x1dc7e3,49,51),(0xce081,49,56),(0x20fd8,50,52),(0x15eab1,51,52),(0x1e512,51,53),(0x525de,51,58),(0x5839b,52,52),(0x12853c,52,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(347,![18,19,-29,0,-37,23,0,-40,39,39,27,-34,0]),(372,![28,40,-23,0,6,-39,0,25,4,4,-23,-14,0]),(58794,![2,0,-2,0,-4,0,0,-1,4,4,1,-3,0]),(286,![16,0,-24,0,-36,1,0,-6,40,40,7,-25,-2]),(1908,![25,23,6,0,-34,-20,0,34,-19,-19,40,2,-10]),(498,![12,40,-7,0,3,-22,0,-4,2,2,-32,8,6]),(727,![1,-1,-1,0,1,-1,0,-1,0,0,1,1,-4]),(0x1dfb1b,![0,0,0,1,0,0,-2,0,0,0,0,0,0])]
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
theorem conclusion : AffineWireTree.Solves t4664 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4664

namespace W113Vega13.C08.N4666
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4666
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4666.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4a047,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,3809,0x1012110101100,[.raw 2 0x1dd775f 8 0x131020a04013402]⟩,⟨2,0x21a4b,0x101001010021,[.raw 2 0x377ddfd 8 0x134020127020c04]⟩,⟨2,0x32941,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,20721,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013402]⟩,⟨2,13977,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,15544,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909013402]⟩,⟨2,82745,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013502]⟩,⟨2,11928,0x1001011020011,[.raw 2 0x1f75ff5 8 0x133020130020a04]⟩,⟨2,1307,0x1011011020011,[.raw 2 0x1d75ff5 8 0x133020a04013002]⟩,⟨2,80454,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,41445,0x102001010011,[.raw 2 0x37fddf5 8 0x134020131020a04]⟩,⟨2,79922,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4666.length) := [(1114,0,0),(3492,0,1),(3601,0,2),(2029,0,3),(742,0,4),(2387,0,5),(2376,0,6),(2463,0,7),(2078,0,8),(2324,0,9),(2935,0,10),(1412,0,11),(1632,0,12),(808,1,1),(1885,1,2),(2140,1,3),(3186,1,4),(2261,1,5),(2137,1,6),(2187,1,7),(2207,1,8),(2211,1,9),(2473,1,10),(1632,1,11),(1960,1,12),(943,2,2),(2176,2,3),(3165,2,4),(1764,2,5),(1857,2,6),(2272,2,7),(2018,2,8),(1814,2,9),(2404,2,10),(2297,2,11),(1703,2,12),(1200,3,3),(2117,3,4),(2418,3,5),(2463,3,6),(2458,3,7),(2398,3,8),(2478,3,9),(2380,3,10),(2449,3,11),(2461,3,12),(0xf1e68,3,15),(0x4b429,3,18),(0x5013f,3,19),(90494,3,23),(69674,3,25),(55520,3,26),(0x11178a,3,30),(0x5f9d4,3,37),(0x24e85,3,48),(0x8e330,3,50),(0x185f62,3,52),(0xb3860,3,53),(1209,4,4),(2473,4,5),(2284,4,6),(1577,4,7),(1944,4,8),(2086,4,9),(969,4,10),(3114,4,11),(2782,4,12),(1072,5,5),(2314,5,6),(2328,5,7),(2571,5,8),(2387,5,9),(2224,5,10),(2459,5,11),(2587,5,12),(1250,6,6),(2428,6,7),(2320,6,8),(2868,6,9),(2586,6,10),(2168,6,11),(2485,6,12),(14539,6,13),(0x2e0fa,6,16),(0x1f985,6,20),(0xd4371,6,35),(0x2343ce,6,39),(1836,6,40),(0x2588e,6,46),(0x39d516,6,53),(0x3832a,6,54),(1377,7,7),(2488,7,8),(2514,7,9),(3036,7,10),(2155,7,11),(2035,7,12),(1876,8,8),(1601,8,9),(2628,8,10),(2029,8,11),(2527,8,12),(1889,9,9),(2546,9,10),(2087,9,11),(2529,9,12),(1873,10,10),(1517,10,11),(1991,10,12),(1694,11,11),(2936,11,12),(948,12,12),(0xefe55,12,55),(0xe2f1f,12,56),(0x873c7,16,36),(29129,16,43),(0x1a5b5,17,56),(0x59fae,18,51),(0x4fdc3,18,55),(0x99b85,18,56),(0x4c39e,21,55),(57735,22,55),(37403,25,47),(4353,32,40),(6219,32,43),(0xd9719,32,45),(0x108abd,34,36),(25098,35,43),(0xefd24,35,45),(0x2117a3,35,51),(37085,35,55),(0x1e8310,35,56),(49915,36,40),(0x226f8b,36,44),(0x107866,36,45),(0x7bdc7,36,48),(0x5d916,36,49),(0x11282a,36,52),(0x2699c1,36,53),(1192,38,43),(3350,40,43),(46630,40,47),(1229,40,51),(12817,40,55),(1631,43,46),(41409,43,48),(68234,43,50),(34379,43,52),(45467,43,56),(0x27d2f2,45,51),(0x6b4cf,45,52),(4064,47,51),(0x1f02b,47,52),(0x5e779,49,51),(0x98f19,49,56),(0x280d3,50,56),(63056,55,56),(34975,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(3059,![2,-1,-2,0,-1,0,1,4,-2,-2,3,1,0]),(37,![18,-6,-22,0,-12,-2,6,40,-18,-19,32,6,-3]),(2093,![15,15,-3,0,-23,8,-1,3,17,16,11,-40,-2]),(1020,![33,17,13,0,-35,-14,-10,14,6,7,12,-27,40]),(337,![40,1,-15,0,29,-18,-34,-3,-10,-12,-12,-4,-13]),(244,![5,2,-3,0,3,-4,10,0,-40,39,-3,0,0]),(1425,![24,7,12,0,-36,-9,4,21,0,0,40,-19,-11]),(1239,![21,12,-28,0,10,-40,22,1,-4,-4,8,36,-1]),(616,![7,-13,2,0,4,-3,2,13,-7,-7,2,-6,40]),(0x1e26e,![3,0,1,0,1,-1,-4,1,-2,-2,-2,0,-1]),(978,![28,0,10,0,10,-10,-40,6,-18,-18,-15,0,-12])]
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
theorem conclusion : AffineWireTree.Solves t4666 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4666

namespace W113Vega13.C08.N4669
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4669
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4669.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x239415bf29a43c994bc,0x110201011001,[.raw 2 0x35fdd7d 10 0x13a0201360132013106]⟩,⟨2,0x3c9be36a7eeb1b79ee,0x110101011002,[.raw 2 0x35ddd7f 21 0x13a02193719321931192f012b012a3223320c3211]⟩,⟨2,0x8192fb25777ea4be1c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x53601a44136ef4b58a,0x101001010021,[.raw 2 0x377ddfd 8 0x134020127020c04]⟩,⟨2,0x3120f93603d3bb4d918,0x102001010011,[.raw 2 0x37fddf5 8 0x134020131020a04]⟩,⟨2,0x509afc9b2aa776dc0c,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xe96ff83c64eea58fac,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x15dd1f2cbb522ecc54,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x564a2ab3cd8e6e1f38,0x1100100111200,[.raw 2 0x17df57f 10 0x130020c04012f020604]⟩,⟨2,0x96b5026cd725551ccc,0x200100111100,[.raw 2 0x3fdf55f 10 0x130020139020a020606]⟩,⟨2,0x39890a5c8a0d7d5f8,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0xf8837a0dff45d4a2d0,0x1211010000011,[.raw 2 0x1d77ff5 19 0x139020a040538053705330620021202110f0d]⟩,⟨2,0xa3fb16df3e166b9196,0x1010100112,[.raw 2 0x3f777d7 21 0x193719341931192f012b012a3223320f013a020c04]⟩,⟨2,0x1ecebb8479c0f427004,0x100100121100,[.raw 2 0x37df75f 8 0x130020133020a04]⟩,⟨2,0x101e8ca7936dfde90dc,0x200101111100,[.raw 2 0x3fdd55f 19 0x538053705330620021202110f0d0139020a04]⟩,⟨2,0x15fcdb470f1e6c7c82,0x1210100110,[.raw 2 0x3f777d7 12 0x1360134013106013a020c04]⟩,⟨2,0xf7466d72e56e426fae,0x1001210100110,[.raw 2 0x1f777d7 10 0x1360132013106013a02]⟩,⟨2,0x439a02299b7751ffb0,0x100101111200,[.raw 2 0x37dd57f 19 0x538053705330620021202110f0d012f020c04]⟩,⟨2,0x1496660ec26773c18c4,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x2adfcb454c6be7e0aa,0x121101110,[.raw 2 0x3fdd757 15 0x1370206041939012b0126320a1909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4669.length) := [(0x2da2a4f13a08ab2863c,3,16),(0x10976b7e4ce0b3563e8,3,20),(0x1d3941638904d9519c,3,38),(0x1302d8cc5f53251eb08,6,32),(0x37534b73977b4575b6a,6,41),(0x1089023c4918e20520,6,42),(0x30a5368bc00690cf00,6,43),(0x3224abaa299964217e,10,40),(0x3047b66b0180f613c88,12,15),(0x5acef88a2c3f748700,12,38),(0x3406bbafa2eede1d36,12,40),(0xdda6ebaf39afcf348e,12,43),(0xd6f8259b3d9453a20c,13,55),(0x936ce9eb25e1befce86,13,57),(0x4e5f76ee573b006a842,13,58),(0x7266774b36707e61f6,14,55),(0x131da4b6baef82962cc,16,55),(0x14ac80165fc383386a0,16,57),(0x3d6bcd2dcbf88ee4bd2,17,50),(0x17b2f2892ee9fc7e2c4,17,52),(0x951b203aae8a41fc50,18,32),(0x3387ecb48344bb11aa,18,43),(0x279244861923548c2ca,18,50),(0x118b77a95a990175fa,20,40),(0x4e2ab6bb8390ec5df8e,20,49),(0x7eba38e28a656f75a4,21,21),(0x11f47dd247975b584c2,21,47),(0xc71909eb9a88680aee,21,54),(0xfe0f5a9320c7046f76,22,51),(0x2964635c94aec48ca0a,22,58),(0x35faffdbbdc557e3cec,23,32),(0x3c5bd619e152f2c388,23,46),(0x22ae6a6f543dc02f948,24,25),(0x7ac564c1f6b6b1d53c,24,57),(0x1a356d66c81a16c60e,25,43),(0x472d9f5c61dc1da5390,25,47),(0x3181a92d1e514062910,26,55),(0x206ac516d28c07d8460,29,55),(0x35d5f3fb4e574b0d4f8,29,58),(0xcf58608bfc6e0d57bc,30,56),(0x1a7dd22adf28066b7e,31,53),(0x45171482684626ed18,31,56),(0x159d5725a923646620,31,58),(0x31fb17d431781331a58,32,32),(0xe9a7238b6692c87ce,32,42),(0x6de377b928d0a734f8,32,43),(0x9219aa667c7ebd88e94,32,56),(0x4f11727ee941da5f102,33,56),(0x1484294780c2a48fdea,33,57),(0x2496af429135e40226c,33,58),(0x3f92aef4e8756ecd4,35,38),(0xb05062acaf000caa5c,35,43),(0x2b2908350ca7446106,36,43),(0x2263d5c17bec465ab1,38,51),(0x82e5c23537330e7d22,38,55),(0xd32130f80dd057717,40,43),(0x7ab6c60e047a1afe62,40,47),(0x3974be00cab197f430,40,51),(0x362840b33348973295,40,58),(0x44b0a05de218bf3518,41,55),(0x26addf0d5a61431cf1,42,51),(0x2653e571edc4f46f2,43,43),(0x10cba015cba4e558f6,43,45),(0x5493d2cf2f3e45bba2,43,49),(0xe939c728e014a70d61,43,57),(0xa5ea32ef00c7015e71,45,52),(0x1b93ea2f16612dd46c1,51,53),(0xc531ff07b4ba27e2141,51,57),(0x96e59740b34f5ee8d4,52,52),(0x9d14c19481573b4707e,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4669 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4669

namespace W113Vega13.C08.N4670
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4670
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4670.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,600,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13a02012d020a020306]⟩,⟨2,68729,0x1001010100120,[.raw 2 0x1f777df 10 0x13a02012e0224020306]⟩,⟨2,54012,0x1001010101120,[.raw 2 0x1f7775f 10 0x13a020304012e022404]⟩,⟨2,13970,0x110101211001,[.raw 2 0x35ddd7d 26 0x192e012b012801962464230a200a1f1e1c320c32037d15013a02]⟩,⟨2,20947,0x1001010200110,[.raw 2 0x1f77fd7 26 0x13a02192e012b012801962464230a200a1f1e1c320c32037d15]⟩,⟨2,11058,0x110101210001,[.raw 2 0x35dddfd 14 0x12d02240223020a08013a020304]⟩,⟨2,3431,0x110101010201,[.raw 2 0x35dddfd 23 0xf2f142d012b2824102002140a0e1e0c2811013a020304]⟩,⟨2,0x2b45f,0x101001010021,[.raw 2 0x377ddfd 8 0x134020127020c04]⟩,⟨2,24355,0x101001011021,[.raw 2 0x377dd7d 10 0x1340203040136020c04]⟩,⟨2,89368,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,46930,0x1001010201110,[.raw 2 0x1f77f57 14 0x13a020304012d02240223020a08]⟩,⟨2,0x18863,0x200100111100,[.raw 2 0x3fdf55f 10 0x130020139020a020606]⟩,⟨2,0x1dd88,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,58709,0x102001010011,[.raw 2 0x37fddf5 8 0x134020131020a04]⟩,⟨2,58697,0x100100121100,[.raw 2 0x37df75f 8 0x130020133020a04]⟩,⟨2,56813,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,92435,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4670.length) := [(12334,0,0),(24513,0,1),(24042,0,2),(24907,0,3),(25760,0,4),(24652,0,5),(24885,0,6),(24118,0,7),(25398,0,8),(25390,0,9),(24342,0,10),(25007,0,11),(24961,0,12),(12510,1,1),(24887,1,2),(24875,1,3),(24067,1,4),(24835,1,5),(24926,1,6),(25203,1,7),(24959,1,8),(25011,1,9),(25291,1,10),(24970,1,11),(24951,1,12),(11715,2,2),(24888,2,3),(24848,2,4),(23780,2,5),(24969,2,6),(24320,2,7),(26521,2,8),(26601,2,9),(25544,2,10),(25359,2,11),(24982,2,12),(12392,3,3),(24951,3,4),(24761,3,5),(24757,3,6),(24732,3,7),(24752,3,8),(24753,3,9),(24743,3,10),(24775,3,11),(24716,3,12),(0xa6dbe,3,14),(0x53843,3,18),(0x20a2c,3,24),(0x69ae1,3,26),(0x49f82,3,31),(71039,3,40),(18235,3,43),(69983,3,57),(12098,4,4),(25210,4,5),(24952,4,6),(26152,4,7),(24193,4,8),(24255,4,9),(25706,4,10),(24691,4,11),(24955,4,12),(11719,5,5),(24771,5,6),(24430,5,7),(26339,5,8),(26311,5,9),(25582,5,10),(24925,5,11),(24726,5,12),(12370,6,6),(24745,6,7),(24749,6,8),(24742,6,9),(0x3f4ad4,6,10),(24738,6,11),(24707,6,12),(0x993ad,6,13),(0x825a6,6,14),(0x20614,6,16),(0xae849,6,20),(0x7d215,6,30),(0x3eb15,6,32),(55111,6,38),(0x135206,6,39),(0x191d2a,6,46),(7438,6,53),(0x8ced9,6,54),(0x8c45a,6,58),(11569,7,7),(25550,7,8),(25530,7,9),(23624,7,10),(25037,7,11),(24723,7,12),(11341,8,8),(22681,8,9),(24095,8,10),(24535,8,11),(24725,8,12),(11329,9,9),(24077,9,10),(24445,9,11),(24706,9,12),(11519,10,10),(24841,10,11),(24716,10,12),(36740,10,40),(0x1f1c1c,10,47),(0xc82a1,10,49),(0x22b039,10,57),(12234,11,11),(24697,11,12),(0xaf521,12,12),(0x27f7b,12,23),(0x150237,12,35),(23122,12,40),(21875,13,43),(0x121ad8,14,36),(0x4a60f,15,36),(11527,16,36),(0x9e8a9,18,36),(0x5cd8c,18,51),(6101,20,40),(0x1c5f4,22,36),(7739,22,51),(16920,25,43),(0x1a1c1,25,47),(6894,29,40),(0x1ca05,32,32),(25738,32,40),(53282,32,43),(0x3ab2e,32,45),(0x5b9bc,32,52),(53133,32,55),(83679,32,56),(0x19357,32,57),(0xa1171,33,36),(7285,35,43),(0x2c6925,35,49),(23295,36,40),(0x32d42b,36,49),(0x1b0295,36,53),(0x139339,36,57),(15976,38,57),(0x2d9fe,39,47),(2270,40,43),(21144,40,47),(18577,40,51),(23571,43,44),(5331,43,50),(4714,43,51),(4204,43,52),(47534,43,57),(0xe0347,45,51),(0x117468,47,57),(0x5ae9e,51,56),(0x121ab8,51,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(330,![16,-6,20,0,-18,32,0,22,-40,-40,-3,1,0]),(4136,![2,9,-1,0,2,-25,0,2,-17,-17,3,40,0]),(735,![13,4,40,0,-30,8,0,37,-25,-25,16,-20,0]),(425,![13,-11,-22,0,-15,-20,0,22,19,19,40,2,0])]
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
theorem conclusion : AffineWireTree.Solves t4670 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4670

namespace W113Vega13.C08.N4671
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4671
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4671.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3ced5,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,2451,0x100100121100,[.raw 2 0x37df75f 8 0x130020133020a04]⟩,⟨2,0x32b95,0x101001010021,[.raw 2 0x377ddfd 8 0x134020127020c04]⟩,⟨2,0x1ace3,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,23320,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,1342,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,33546,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013402]⟩,⟨2,21819,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,48788,0x1010210100110,[.raw 2 0x1df77d7 10 0x136020c04012d020304]⟩,⟨2,4619,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909013402]⟩,⟨2,18702,0x101001020011,[.raw 2 0x377dff5 13 0x13402012b19270126320c1909]⟩,⟨2,8241,0x1000110121100,[.raw 2 0x1fd775f 13 0x1937012b0126320c1909012e02]⟩,⟨2,50143,0x110010000211,[.raw 2 0x35f7ff5 10 0x1350201390132013106]⟩,⟨2,39839,0x101001021011,[.raw 2 0x377df75 15 0x1340203041936012b0126320c1909]⟩,⟨2,2272,0x1010110120100,[.raw 2 0x1dd77df 15 0x1936012b0126320c19090134020304]⟩,⟨2,31262,0x1001101111200,[.raw 2 0x1f5d57f 10 0x1390132013106013502]⟩,⟨2,0x1a539,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,38707,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4671.length) := [(688,0,0),(2358,0,1),(3261,0,2),(3066,0,3),(1942,0,4),(3187,0,5),(3033,0,6),(3003,0,7),(3035,0,8),(2921,0,9),(3311,0,10),(2830,0,11),(2838,0,12),(1556,1,1),(2629,1,2),(2697,1,3),(1912,1,4),(2509,1,5),(2774,1,6),(2681,1,7),(3209,1,8),(3225,1,9),(3057,1,10),(2682,1,11),(2819,1,12),(1380,2,2),(2436,2,3),(3397,2,4),(2238,2,5),(2497,2,6),(2568,2,7),(2001,2,8),(2045,2,9),(2296,2,10),(3121,2,11),(2590,2,12),(1299,3,3),(2806,3,4),(2594,3,5),(2628,3,6),(2614,3,7),(2605,3,8),(2632,3,9),(2597,3,10),(0x1f7de4,3,11),(2636,3,12),(0x6ad26,3,16),(0x23a32,3,22),(0x8888d,3,28),(0x64e44,3,34),(0x373e7,3,35),(0x41ee6,3,37),(0x349cb,3,46),(0x1c6d39,3,53),(1660,4,4),(2511,4,5),(2675,4,6),(2439,4,7),(2535,4,8),(2505,4,9),(2493,4,10),(3174,4,11),(2654,4,12),(1046,5,5),(2587,5,6),(2392,5,7),(3429,5,8),(3251,5,9),(3566,5,10),(2655,5,11),(2585,5,12),(1362,6,6),(2685,6,7),(2607,6,8),(2592,6,9),(0x6345d3,6,10),(2720,6,11),(2615,6,12),(0x37c5b,6,16),(0xd3d56,6,20),(0x1eaa69,6,46),(0x1749c6,6,54),(1384,7,7),(2636,7,8),(2494,7,9),(3446,7,10),(3009,7,11),(2647,7,12),(1636,8,8),(3542,8,9),(1745,8,10),(1153,8,11),(2676,8,12),(1872,9,9),(1885,9,10),(1149,9,11),(2668,9,12),(1181,10,10),(2223,10,11),(2716,10,12),(0x22c12,10,36),(3012,10,40),(0x15bf3c,10,56),(1848,11,11),(2673,11,12),(1343,12,12),(0x1fec5,12,21),(0x65289,12,22),(0x29d6f,12,23),(0x124ec6,12,35),(49047,12,36),(34401,12,40),(0x94a9d,12,49),(0xf2821,12,55),(35025,12,57),(21846,13,43),(909,16,43),(0x9a96c,18,36),(0x7f74e,18,51),(0x1d386,18,57),(0x1c2c6,21,55),(0x810b5,22,36),(51318,22,51),(80590,32,32),(0x35725,32,36),(13291,32,43),(0x3092f,32,45),(75702,32,51),(0x5f1ea,32,52),(34472,35,43),(0x1937e2,35,47),(0x87b89,35,49),(0x53e60,35,51),(22199,36,40),(9267,36,43),(0x4763d,36,47),(0xe3246,36,48),(0x4b72be,36,53),(442,38,43),(516,40,43),(27519,40,47),(17703,40,53),(34219,40,57),(82148,43,44),(18785,43,50),(12464,43,52),(0x10212e,44,57),(0x76dd7,45,51),(0x1f05a,45,52),(55913,45,57),(0x10ca4c,47,47),(0x13701c,49,57),(0x2d8ca,50,57),(0x25e0e,51,52),(0x985ca,51,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(344,![31,5,-17,0,-40,37,0,-6,23,18,2,-33,-1]),(184,![19,-6,-7,0,-15,7,6,23,-23,-29,40,15,-1]),(147,![0,11,2,0,7,30,2,16,-31,-22,-40,-13,3]),(1725,![17,-25,-14,0,29,6,-40,-7,-2,-3,5,-10,0]),(1017,![7,8,-22,0,-20,11,0,-3,40,40,12,-40,-1]),(0x29f13,![1,0,1,0,-3,1,1,4,-1,-1,0,-2,0]),(52671,![0,1,1,0,-2,-2,1,0,0,0,4,2,0])]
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
theorem conclusion : AffineWireTree.Solves t4671 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4671

namespace W113Vega13.C08.N4676
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4676
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4676.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3455c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,40434,0x2010110101100,[.raw 2 0x3dd775f 6 0x13402013202]⟩,⟨2,0x1ea9c,0x100100111200,[.raw 2 0x37df57f 12 0x130020137012f012d020c08]⟩,⟨2,89743,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,73136,0x1010210101100,[.raw 2 0x1df775f 8 0x13402012d020104]⟩,⟨2,0x1e683,0x1001011020011,[.raw 2 0x1f75ff5 8 0x133020130020a04]⟩,⟨2,41763,0x110101011002,[.raw 2 0x35ddd7f 16 0x13502240401320131012f022402230a]⟩,⟨2,24678,0x100100121100,[.raw 2 0x37df75f 8 0x130020133020a04]⟩,⟨2,32016,0x110100121100,[.raw 2 0x35df75f 8 0x130020a04013302]⟩,⟨2,0x1a406,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,28051,0x1010010001112,[.raw 2 0x1df7f57 11 0x13802192c012b012a1907]⟩,⟨2,98147,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4676.length) := [(21536,0,0),(44419,0,1),(44029,0,2),(42409,0,3),(42848,0,4),(43498,0,5),(43252,0,6),(43083,0,7),(43168,0,8),(43220,0,9),(42884,0,10),(43251,0,11),(43389,0,12),(20949,1,1),(42902,1,2),(43630,1,3),(44679,1,4),(43555,1,5),(42179,1,6),(42764,1,7),(43173,1,8),(43143,1,9),(43081,1,10),(42744,1,11),(43406,1,12),(21078,2,2),(43620,2,3),(43585,2,4),(43412,2,5),(43216,2,6),(43790,2,7),(43441,2,8),(43747,2,9),(43727,2,10),(42844,2,11),(43010,2,12),(22113,3,3),(42767,3,4),(42662,3,5),(44686,3,6),(43452,3,7),(43737,3,8),(43605,3,9),(43867,3,10),(43826,3,11),(43232,3,12),(21184,4,4),(43282,4,5),(43898,4,6),(43729,4,7),(43370,4,8),(43122,4,9),(43522,4,10),(43635,4,11),(42837,4,12),(21860,5,5),(42978,5,6),(43209,5,7),(43205,5,8),(43354,5,9),(42995,5,10),(43174,5,11),(43655,5,12),(21640,6,6),(43121,6,7),(43509,6,8),(43718,6,9),(43497,6,10),(43078,6,11),(43633,6,12),(0x29cfb9,6,39),(0x212c45,6,47),(0x1352fd,6,53),(0x8ab57,6,54),(21692,7,7),(43083,7,8),(42721,7,9),(43107,7,10),(44066,7,11),(43446,7,12),(0x1f881,7,50),(21740,8,8),(43616,8,9),(43362,8,10),(43197,8,11),(43581,8,12),(21314,9,9),(43968,9,10),(43683,9,11),(42933,9,12),(21468,10,10),(43183,10,11),(44019,10,12),(21726,11,11),(43568,11,12),(16364,11,43),(21415,12,12),(0x1d7ef,12,47),(0x3f9439,12,49),(54858,12,54),(0x6a261,13,45),(0x54d8a,13,56),(0x1e2c9,16,51),(0x1baed,16,55),(0xaa760,16,56),(0x3a5d3,18,51),(4908,20,25),(51692,20,56),(0x1d9a8,21,47),(17983,25,34),(37347,25,37),(0x3848c,25,47),(0x7654e,25,49),(0x42221,29,45),(23079,29,49),(0x4a625,29,56),(36206,31,53),(0x1ed70,31,56),(21221,33,56),(0xa0027,35,35),(0x4647b2,35,36),(35593,35,43),(0x1aea3,35,48),(0x236109,35,51),(0xaa8af,35,54),(0x56075,35,55),(0x2b82b0,36,36),(78134,36,40),(9994,36,43),(0xb589e,36,45),(0x1abcea,36,48),(0x1f0106,36,49),(0x1bf9c0,36,50),(0x150043,36,51),(0x18ebd,36,54),(46070,37,43),(0x49987,37,47),(0x3cab3,37,54),(21233,37,55),(4826,38,45),(25133,38,48),(10533,38,53),(0x1dd6ff,39,45),(0xbcef6,39,56),(135,40,43),(5995,40,51),(13186,40,54),(28862,40,55),(0x1f04d,43,50),(48550,43,56),(99837,44,55),(0x109bf7,45,53),(0xead44,47,52),(88787,47,55),(0xf6247,47,56),(0x80322,48,53),(0x1c711,49,50),(0x7aca7,49,53),(0x11592c,50,51),(0x45274,50,54),(0x2e2f8,51,54),(7285,53,56),(0x4b76c,54,55),(0x4009c,54,56),(41901,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(834,![11,11,5,1,-10,9,7,-40,15,14,12,-34,3]),(1268,![13,-5,-40,7,-10,12,-2,24,8,9,23,-12,-17]),(2632,![15,-40,-5,23,33,-1,-30,-9,-6,6,-11,-16,13]),(13,![18,10,-5,-40,0,23,-26,1,-9,-10,-12,-5,2]),(1598,![10,-15,8,3,2,7,-2,-19,6,-40,24,14,-24])]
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
theorem conclusion : AffineWireTree.Solves t4676 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4676

namespace W113Vega13.C08.N4678
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4678
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4678.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x6c28e0c20bd8f1b6d83410,0x100100111200,[.raw 2 0x37df57f 25 0x130023739193705340533372f012b322402210215220e5a15]⟩,⟨2,0x40f17b6325f070ae57f80,0x100100121100,[.raw 2 0x37df75f 36 0x1300201c83901fa37193501fa3402ac3301c82f0b2b01266e1d0a15141401be0d068719]⟩,⟨2,0x731cee1f9caf523cd9e4c8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2ff55d8e25feb8a85f4178,0x1101001210001,[.raw 2 0x177ddfd 12 0x1340132012d022308012702]⟩,⟨2,0x1a28538ad4d46308b65f0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,0x4605b94f1c8e733e2700,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x162aa921e81fa22a22e9a0,0x1010210101100,[.raw 2 0x1df775f 10 0x134020132012d012706]⟩,⟨2,0x54db3fed0b5fd9ebc7870,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x1451ee29e5458196b9b48,0x1020110101100,[.raw 2 0x1fd775f 6 0x13402012e02]⟩,⟨2,0xfcee42b14da9ceda07a28,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0xd20e5aa63c129af5a9450,0x101201010001,[.raw 2 0x377ddfd 21 0x12d0219370534012b32240221021916140c105511]⟩,⟨2,0xe3104a9607c52c79123f8,0x1101201010001,[.raw 2 0x177ddfd 10 0x1340132012d06012702]⟩,⟨2,0x1701a70a051a4407c6d228,0x1001011020011,[.raw 2 0x1f75ff5 10 0x1330201340130012e06]⟩,⟨2,0xd29682af0df25160c2e00,0x112010000111,[.raw 2 0x35f7fd5 8 0x12f020b04013902]⟩,⟨2,0x125a7f00a3a65c80c04988,0x1011011020011,[.raw 2 0x1d75ff5 36 0x1c83901fa37193501fa3402ac3301c82f0b2b01266e1d0a15141401be0d068719013002]⟩,⟨2,0x356c8c5e3ef0c678cff288,0x110210000111,[.raw 2 0x35f7fd5 10 0x12f0224020b06013902]⟩,⟨2,0x5e16e959955fa4f8cc520,0x1001010100112,[.raw 2 0x1f777d7 16 0x1320131012f022402230a0135022404]⟩,⟨2,0x1e64ec2fc7040bd38a26b0,0x1002101111000,[.raw 2 0x1fdd57f 8 0x13902012f020b04]⟩,⟨2,0xcf40edd3ac3c2436212b8,0x1001101211000,[.raw 2 0x1f5dd7f 12 0x13902012f02240223020b08]⟩,⟨2,0x184a6dc4c03eb5573cdb10,0x102101111000,[.raw 2 0x37dd57f 10 0x12c0201340132012f06]⟩,⟨2,0xcdad5702c9c47a57d8240,0x102101110000,[.raw 2 0x37dd5ff 12 0x13802013602340132012f08]⟩,⟨2,0x6b57df8f917430c2e3cd0,0x110010200111,[.raw 2 0x35f7fd5 12 0x12f02240223020b08013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4678.length) := [(0x23ea9d2aefd0b55daf5fb0,13,14),(0x8cd2cbb1eb0db844b20c0,13,31),(0x5897b29ffe8c3c61d001e,13,43),(0x2ec0f2973ffdd94b97af28,13,53),(0x4ad77a350b5f23e2785298,13,54),(0x7f8203c241ab63e82ae30,14,43),(0x5c56c0c4088c9518f0d3c0,16,16),(0x1864b5ed88eafb3cc3fac0,16,43),(0x4a4cf23e2599a8e6b4cf60,16,55),(0x13b21d601a32cb5de97d80,17,48),(0x54f11971c1315b780bee0,17,54),(0x8b9cbcd0fad8e1382e52e,18,43),(0x34fbcd33351034a0b80948,19,54),(0x46916b38e1fc61c5d72630,20,52),(0x8482e8e2b348c5e062d818,20,57),(0xe52e31b9140b3ecdc25e0,21,35),(0xf59bb3ba8a6d0e905bf810,21,47),(0xeb5dd552dedff0a4f5f8,21,56),(0x29615b45d89342df76070,22,43),(0x50a2fd92477c289668a398,22,52),(0xcf4f5554bfba8857fa0b68,22,57),(0x28a65e66752ebf69885bc0,23,35),(0x687d35369d2ce6aace778,24,43),(0x1d2be733e988fc212f2800,25,25),(0x8715427e71b77ef93f850,25,35),(0x159172561a7bc3c095900,25,42),(0x335c6638039aad868d6b98,25,45),(0x850fb6384b0e4d10257710,25,47),(0x2c2bd34668e02ad10aaf30,28,36),(0x4adfc1aaccec513b476a8,29,43),(0x86330b64c62096ba74c78,29,45),(0x4e4079a92c476541b196f0,30,31),(0x17519ad78a4c1a86c00970,31,35),(0x61fec1134ddcc91b26a248,31,47),(0x3b3696fc5b2ad30de1bde0,31,53),(0x686f037cabef3ead35d200,31,54),(0x70d0fc50ff3e036977fc98,31,56),(0x10d766e020ab8bee5e7c50,32,32),(0xf19c690c72824b52697238,32,45),(0x61d967953a581d82c56b00,32,56),(0x19b23fb470f14eafcab6b8,33,48),(0x56ad3a7bb2beabe2d93938,33,54),(0x16eb04f8e8678647c6a30,35,38),(0x10f0b42d2e493c9982d18,36,38),(0x258a856d4aa1faecff6a10,36,40),(0x2e651b117750ad125bb700,36,42),(0xec7c008a4d56620ea2a78,38,48),(0x33612694dc61cdcf0c104,38,53),(0x151515d16666c9142fffd,40,43),(0x1091cf7893611569bf2298,40,47),(0xd20e22e91d214d19272b8,40,51),(0x5287bf1a876b6b858a524,40,52),(0x7806773e1dc04dca5f5d0,40,53),(0xba37a97e14e5fc6e3c4a4,40,55),(0x378f3ca700fb16485eeac,41,54),(0x15c9cd4105439d66994078,42,47),(0xcc44e2193563ee39d046c,42,54),(0x9fb30dc32962337fdfc4,43,43),(0x22f0fc4d3678df1d4cb554,43,48),(0x126cbf4a896fa7e600b1ed,43,50),(0x1e4c98c7852b8997caae8,43,53),(0xf580269b01a96c2a41360,43,54),(0xf41391047cef45427e3998,45,56),(0x15d5858a9de466ca883e29c,47,55),(0xa922f4b1abd5079b82a1cc,48,50),(0xa1892352261aed47f765a0,48,51),(0x13696003a0feedbcd056360,48,55),(0x91db002008165603443798,55,56),(0x1a931d3f4ee4737dc7488dc,56,57),(0x134bbdde8361a35a09d0b24,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4678 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4678

namespace W113Vega13.C08.N4679
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4679
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4679.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2bd1d,0x100100111200,[.raw 2 0x37df57f 12 0x1300201340132012f020608]⟩,⟨2,4499,0x100100121100,[.raw 2 0x37df75f 10 0x1300201340133012e06]⟩,⟨2,0x23b3a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,37559,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x1320201390134012c06]⟩,⟨2,12616,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013402]⟩,⟨2,0x195ae,0x1010210101100,[.raw 2 0x1df775f 10 0x134020132012d012706]⟩,⟨2,1408,0x210110101100,[.raw 2 0x3dd775f 10 0x1390134012c06013202]⟩,⟨2,78775,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,74737,0x1101001210001,[.raw 2 0x177ddfd 12 0x1340132012d022308012702]⟩,⟨2,51541,0x110101011002,[.raw 2 0x35ddd7f 16 0x13502240401320131012f022402230a]⟩,⟨2,73679,0x1001010100112,[.raw 2 0x1f777d7 16 0x1320131012f022402230a0135022404]⟩,⟨2,22137,0x1001121111000,[.raw 2 0x1f5d57f 10 0x1340133012c06013902]⟩,⟨2,80603,0x110020000111,[.raw 2 0x35fffd5 10 0x1390201340133012c06]⟩,⟨2,50895,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1340132012f06012c02]⟩,⟨2,81978,0x210010000111,[.raw 2 0x3df7fd5 10 0x1390201340132012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4679.length) := [(19152,0,0),(38227,0,1),(37863,0,2),(37988,0,3),(39854,0,4),(36536,0,5),(37595,0,6),(36844,0,7),(38057,0,8),(38115,0,9),(37702,0,10),(36937,0,11),(37757,0,12),(18893,1,1),(37742,1,2),(37629,1,3),(37723,1,4),(38269,1,5),(37742,1,6),(38061,1,7),(37645,1,8),(37701,1,9),(37609,1,10),(37840,1,11),(37918,1,12),(18766,2,2),(37800,2,3),(36343,2,4),(39020,2,5),(38048,2,6),(38667,2,7),(37684,2,8),(37648,2,9),(37837,2,10),(38461,2,11),(38017,2,12),(19450,3,3),(37838,3,4),(37943,3,5),(37947,3,6),(37868,3,7),(37720,3,8),(37733,3,9),(38121,3,10),(38121,3,11),(37158,3,12),(0x17aa22,3,51),(0xc3e00,3,52),(17908,4,4),(37413,4,5),(38029,4,6),(39071,4,7),(37884,4,8),(37879,4,9),(38905,4,10),(39062,4,11),(37360,4,12),(17798,5,5),(38389,5,6),(37885,5,7),(38846,5,8),(38827,5,9),(39472,5,10),(38519,5,11),(37807,5,12),(18896,6,6),(37817,6,7),(37764,6,8),(37732,6,9),(37605,6,10),(37712,6,11),(37980,6,12),(0x91214,6,25),(0x5eab1,6,54),(0x1347d3,6,56),(18557,7,7),(37974,7,8),(37933,7,9),(37366,7,10),(37223,7,11),(38130,7,12),(18756,8,8),(37515,8,9),(37349,8,10),(37747,8,11),(37973,8,12),(18772,9,9),(37314,9,10),(37731,9,11),(37972,9,12),(18337,10,10),(37150,10,11),(38005,10,12),(18569,11,11),(38132,11,12),(19087,12,12),(0x4c40b,12,52),(0x23bf05,12,54),(57800,13,36),(0x2bbc1,16,36),(17527,16,43),(30577,16,53),(97415,18,51),(6662,19,54),(0x2d5c0,20,45),(0x4bb4b,20,49),(0x5c8db,20,55),(20783,21,25),(0x33361,22,51),(0x38448,24,50),(99029,25,45),(0x3a1d0,25,47),(0x5b20a,25,49),(17877,29,31),(0x6f6d4,29,45),(0x38041,29,49),(0x37ad2,29,54),(0x2ab53,30,53),(0x1cb52,31,54),(7787,32,38),(0x4284f,32,51),(0x5f255,32,54),(71223,34,55),(0xa39ac,35,36),(15224,35,43),(0xc67b2,35,51),(0x1ddd13,36,36),(51795,36,38),(0x36800,36,39),(34855,36,40),(89763,36,51),(0x8b11c,36,54),(0xf7738,36,55),(0x85cbf,36,56),(0x102ee9,36,57),(42026,37,47),(0x30d5e,37,54),(0x408ca,37,55),(990,38,43),(0x74bbd,39,45),(3687,40,43),(2836,40,47),(22449,41,54),(747,42,54),(26674,42,55),(29807,43,49),(74286,43,50),(17585,43,51),(33195,43,56),(0x1f679,47,55),(0x77b2a,48,48),(0x47bcd,48,50),(0xdacd3,49,55),(0x7470b,49,56),(0x48abf,50,55),(0x249ac,51,52),(0x6961b,51,53),(0x128a4a,52,52),(0x51249,54,55),(0x938c3,55,56),(0xf98da,55,57),(0x849c5,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(61133,![1,3,-3,0,-2,2,0,-3,3,3,3,-4,0]),(102,![40,-12,-31,-6,-26,39,-5,20,-18,-18,-13,9,-4]),(1114,![9,2,-3,-3,-40,-34,9,21,11,11,35,28,-8]),(82830,![2,3,-1,2,0,-2,-2,0,0,0,-1,0,4]),(2781,![6,-4,-5,40,7,-2,0,-5,-4,-4,7,2,-24])]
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
theorem conclusion : AffineWireTree.Solves t4679 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4679

namespace W113Vega13.C08.N4681
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4681.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x96c9f8e86c4ca496fb118,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x4de96c43be9dc62d0668,0x100100121100,[.raw 2 0x37df75f 8 0x130020133020a04]⟩,⟨2,0x3459c346941d1113c3c68,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x2b394c073a1f964aec5d0,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,0x5f6a7528cab08465869d0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2902cde3d0c74fc93f7d0,0x1002101111000,[.raw 2 0x1fdd57f 21 0x138020a3705360f2f0a23021e0210020f040e1411]⟩,⟨2,0x1790cfb7c52c189aecc60,0x1001201111000,[.raw 2 0x1f7d57f 21 0x138021437142f012b2824081e021b0a10080e2d11]⟩,⟨2,0x2e596791c093d7fc01a0,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xe69a1e6ed9b8c6720b48,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xd48f362bb1d13b8a438,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x17207baceebac6b472900,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x174ed11a873bd3a057200,0x1010210101100,[.raw 2 0x1df775f 8 0x13402012d020104]⟩,⟨2,0xb8d4175d44171e403230,0x112010000111,[.raw 2 0x35f7fd5 21 0xa3705360f2f0a23021e0210020f040e1411013802]⟩,⟨2,0x44677728f82e6b112e628,0x110210000111,[.raw 2 0x35f7fd5 21 0x1437142f012b2824081e021b0a10080e2d11013802]⟩,⟨2,0xc494a83f0c51435afe10,0x1001010100112,[.raw 2 0x1f777d7 16 0x1320131012f022402230a0135022404]⟩,⟨2,0x4ba48c34fab8e502a4f0,0x1101000210001,[.raw 2 0x177fdfd 12 0x1370223020c060127020604]⟩,⟨2,0x3028ce9a400613fbc73f0,0x1001011020011,[.raw 2 0x1f75ff5 8 0x133020130020a04]⟩,⟨2,0x4a70e137e6c885559890,0x100101111002,[.raw 2 0x37dd57f 16 0x1360134012d022402230a012f020c04]⟩,⟨2,0x146329e2950f15ee046d8,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0xd5f2cab6e58ade4beb98,0x1011011020011,[.raw 2 0x1d75ff5 8 0x133020a04013002]⟩,⟨2,0xc19160af022d5c334ca0,0x1100100111002,[.raw 2 0x17df57f 18 0x1370136013402240223020c0c012f020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4681.length) := [(0x24031b9057ab2c9e664e,3,43),(0x5c46e9fca09bbfef0030,6,29),(0xdfe071af0cac5eeda4470,12,16),(0x15e8f5d7daff15b1e00c0,13,14),(0x30c48805a61ce9e98d590,13,31),(0x17a46dd0040e581218878,13,53),(0x598f88d314f7e73994260,13,54),(0x9557c7ad1b986593c922,15,43),(0x23b7cf4a7ee2c5bd27680,15,54),(0x55311f19881ead9bb66d0,16,16),(0x1806b561022e5fdd6e9ae,16,43),(0x1660a772fc6c744fc5d948,16,52),(0x85b0e844f1f1ae07a7808,16,54),(0x40b9c1ba8c92145fc8628,17,50),(0x9f3c492dcfda6d319632,18,43),(0x3beb7c6e74e6ce6a27b90,19,54),(0x2d619e50f94b2aef49160,20,35),(0x3037315155f7397fbf6e0,20,52),(0x11171b5b12b0a2a98daee8,20,56),(0x95c76897c57aeb766540,21,25),(0x13c9e7383a32530cfb8ab0,21,47),(0x82288d11ef16c6b1d760,21,56),(0x5057745a3302847e4aca0,22,52),(0x64dea02a9a2f9acbd3cf0,22,56),(0x1e9a03ef30d4dbabfa360,24,32),(0x7726d4fa69ad00f772c50,24,35),(0x28a10b7ca7d7176775d6,24,43),(0x34706dd686d793d94a970,24,48),(0x171ea85d97c63d6f3e738,24,56),(0x27e1045d6eb2fd55d36b0,25,25),(0x9e660ba7c86150e0184d0,25,47),(0x3df3ca7c6facafa76c34,26,43),(0x3ab751b087e372adb3810,26,54),(0xd9a816188b85c62f67d10,28,36),(0x594028e53997cb37894d8,28,56),(0x6565c1b6feaadf0646140,30,31),(0x75219475bda5db8aec120,30,51),(0x877b478b3046d99dd890,31,31),(0x80b6b1e8bd0fd90e94828,31,47),(0x570a9cc6422e064db5490,32,32),(0x4eec68bfce624ffa378,32,38),(0x12262d2a089e513334ecd8,32,45),(0x2cf31bd81399da731beb8,32,48),(0x662423216fe449665b7e8,32,55),(0x10bbed26211ed62c507860,33,35),(0xcff8d2c157ccfafaf01f0,33,54),(0xb8e85086baa107afbcb70,33,55),(0x829b8d19f53248ec7b08,35,38),(0x24506455ae237ccac778,35,41),(0x14140151104ad7dab9910,35,42),(0x214b0e53c767f79f742e,35,43),(0x38f4ce46da925a9d6ca0,36,38),(0x665a658dc6bc76a0b088,36,40),(0x4056fab8a9338fb533330,36,42),(0x192ee1a87338f082c144,40,43),(0xcf96cb230f5b62b60cc0,40,47),(0xcce1ca99a2c8d55ab2f8,40,51),(0x7a7d76926066ada48ca4,40,53),(0x5ccc0afb21705a68bb48,41,54),(0x194ea71324e3612e7a8b4,42,47),(0xf1367ce6ed24acd8274c,42,54),(0xf0708c0bd5d98982e628,42,56),(0x22021d9a484707fafa2,43,43),(0x250e87ada53d62f7fd7f,43,49),(0x17cb277d491f45a164213,43,50),(0xc1678d868a856a35b08,43,53),(0x9766b828e0f2f85227f8,43,54),(0xe4b42d8f74429539460ec,44,56),(0x18bbf1fcf604d0bf1dc31c,48,51),(0x235f64e06729fa2e4986cc,51,55),(0x130aa151276e131f705f58,56,56)]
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
theorem conclusion : AffineWireTree.Solves t4681 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4681

namespace W113Vega13.C08.N4682
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4682.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3a0ca,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,8421,0x1011011020011,[.raw 2 0x1d75ff5 8 0x133020a04013002]⟩,⟨2,93946,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,93829,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,48450,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013402]⟩,⟨2,52834,0x1201001010011,[.raw 2 0x1f7ddf5 10 0x1320201380134012c06]⟩,⟨2,38330,0x110101011002,[.raw 2 0x35ddd7f 16 0x13502240401320131012f022402230a]⟩,⟨2,58053,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,83269,0x1010210101100,[.raw 2 0x1df775f 8 0x13402012d020104]⟩,⟨2,0x1c28d,0x1001010100112,[.raw 2 0x1f777d7 16 0x1320131012f022402230a0135022404]⟩,⟨2,5100,0x1001121111000,[.raw 2 0x1f5d57f 10 0x1340133012c06013802]⟩,⟨2,8268,0x1001021010011,[.raw 2 0x1f7ddf5 10 0x1330201380134012c06]⟩,⟨2,45459,0x210010000111,[.raw 2 0x3df7fd5 8 0x13802012c020c04]⟩,⟨2,63328,0x110020000111,[.raw 2 0x35fffd5 10 0x1380201340133012c06]⟩,⟨2,47603,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4682.length) := [(9938,0,0),(19701,0,1),(18751,0,2),(18715,0,3),(19037,0,4),(18541,0,5),(18339,0,6),(18557,0,7),(18705,0,8),(18734,0,9),(18354,0,10),(18372,0,11),(18736,0,12),(9418,1,1),(18482,1,2),(19040,1,3),(19664,1,4),(18578,1,5),(18312,1,6),(18826,1,7),(18786,1,8),(18803,1,9),(18431,1,10),(18595,1,11),(19009,1,12),(0x2f1e62,1,49),(9478,2,2),(18856,2,3),(19158,2,4),(18974,2,5),(19095,2,6),(19048,2,7),(18590,2,8),(18649,2,9),(19099,2,10),(19191,2,11),(18763,2,12),(9615,3,3),(18980,3,4),(18946,3,5),(18553,3,6),(18914,3,7),(19230,3,8),(19037,3,9),(18381,3,10),(18767,3,11),(0x398b03,3,12),(0x194dd,3,44),(18721,3,50),(9538,4,4),(18764,4,5),(18436,4,6),(18688,4,7),(18685,4,8),(18498,4,9),(18105,4,10),(18691,4,11),(19193,4,12),(9513,5,5),(19136,5,6),(19068,5,7),(18842,5,8),(18861,5,9),(19291,5,10),(19149,5,11),(18749,5,12),(9864,6,6),(19016,6,7),(18806,6,8),(18932,6,9),(19884,6,10),(19334,6,11),(18253,6,12),(0x7d84e,6,16),(0xbd1ea,6,20),(0x123ec5,6,25),(0x376d6,6,30),(0x5c3aa,6,35),(0x65a4a,6,39),(0x8f963,6,44),(0x162419,6,54),(9522,7,7),(18831,7,8),(18878,7,9),(19003,7,10),(19063,7,11),(19049,7,12),(9840,8,8),(19472,8,9),(18798,8,10),(18666,8,11),(19180,8,12),(9712,9,9),(19089,9,10),(18729,9,11),(18921,9,12),(9913,10,10),(19362,10,11),(18426,10,12),(9638,11,11),(18712,11,12),(9709,12,12),(85856,12,49),(0x4d000,16,36),(8591,16,43),(0x5d547,18,51),(25750,20,52),(0x4a0c0,21,51),(0x3859a,22,51),(0x46b1b,23,52),(97996,25,47),(0x4ccf7,25,52),(0x201d1,29,36),(0x6ab4d,29,54),(0x349f4,30,54),(11886,31,51),(68880,32,35),(0xdf69f,32,36),(6504,32,40),(0x58321,32,49),(0x47b5a,32,55),(0x78557,35,39),(95510,35,43),(0xd71e0,35,47),(0x195f14,35,49),(0x52537,35,51),(0xb081e,36,36),(38280,36,38),(0x14993a,36,51),(0xede6f,36,52),(0x131d07,36,53),(0x12ed20,36,54),(0x12dc04,36,55),(0x2195a2,36,56),(0x77009,37,54),(449,38,43),(38926,38,54),(1103,40,43),(1718,40,47),(80033,43,44),(5457,43,49),(62555,43,50),(9546,43,55),(69554,44,52),(0x74d8a,45,51),(0x56cdf,47,49),(0x89301,48,50),(60015,48,53),(0x5e20a,49,52),(63752,50,54),(0x74acd,51,52),(0x4aa71,51,53),(0x18083d,51,55),(0xa54d7,52,52),(0xd1d61,52,55),(0x7cf9d,53,54),(0x2efd6,53,56),(0x61e48,54,54),(26256,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(28839,![3,2,-3,0,-4,2,0,-4,4,4,3,-4,-1]),(29033,![2,-1,-1,2,-1,-3,-3,-1,0,-1,4,3,2]),(135,![3,7,-9,26,28,-13,-30,-7,24,6,-40,-18,28]),(1049,![13,4,-25,1,-31,-7,-1,-6,39,40,9,-20,-3]),(0x26b00,![3,3,2,-1,-4,-3,0,3,-2,-2,4,1,0]),(726,![11,-24,-25,40,29,-29,-24,14,6,-13,28,1,-39]),(1470,![20,27,-9,19,7,-4,-40,7,-3,-5,-30,-13,28])]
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
theorem conclusion : AffineWireTree.Solves t4682 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4682

namespace W113Vega13.C08.N4684
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4684
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4684.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x57b52,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,56112,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013402]⟩,⟨2,27250,0x1101201010001,[.raw 2 0x177ddfd 10 0x1340132012d06012702]⟩,⟨2,54003,0x1101001210001,[.raw 2 0x177ddfd 12 0x1340132012d022308012702]⟩,⟨2,73856,0x2010110101100,[.raw 2 0x3dd775f 6 0x13402013202]⟩,⟨2,40902,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,4034,0x100100111200,[.raw 2 0x37df57f 25 0x130020f37053505330531052f021d021502140211020e1915]⟩,⟨2,0x1d500,0x110101011002,[.raw 2 0x35ddd7f 16 0x13502240401320131012f022402230a]⟩,⟨2,442,0x1001010100112,[.raw 2 0x1f777d7 16 0x1320131012f022402230a0135022404]⟩,⟨2,64474,0x1001011020011,[.raw 2 0x1f75ff5 27 0x13302193619353730192e012b0c20021d02160a140a10020f5517]⟩,⟨2,20464,0x1010011000211,[.raw 2 0x1df5ff5 34 0x137021935019632323103c23002932f01962c0428012632220a1d3214321103db19]⟩,⟨2,44099,0x100101111200,[.raw 2 0x37dd57f 12 0x13002060401340132012f06]⟩,⟨2,0x20f8a,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1340132012f06012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4684.length) := [(9999,0,0),(22000,0,1),(22331,0,2),(21742,0,3),(20245,0,4),(21753,0,5),(21852,0,6),(22050,0,7),(21427,0,8),(21667,0,9),(21465,0,10),(22153,0,11),(21846,0,12),(10644,1,1),(21279,1,2),(21569,1,3),(22217,1,4),(21345,1,5),(21566,1,6),(21778,1,7),(20969,1,8),(21255,1,9),(21165,1,10),(21735,1,11),(21226,1,12),(0x405841,1,55),(10242,2,2),(21214,2,3),(21620,2,4),(21498,2,5),(21067,2,6),(20645,2,7),(22262,2,8),(22164,2,9),(22578,2,10),(20296,2,11),(21747,2,12),(11155,3,3),(21894,3,4),(21264,3,5),(21653,3,6),(21667,3,7),(21278,3,8),(21667,3,9),(0x16b5bf,3,10),(21293,3,11),(21641,3,12),(0xc2293,3,13),(0x4a8bf,3,16),(0x8463f,3,32),(0x16027c,3,36),(0x152814,3,39),(0x38ec1,3,46),(0x1cd7ea,3,53),(0x13c1b4,3,54),(9857,4,4),(21924,4,5),(21775,4,6),(21033,4,7),(22472,4,8),(22622,4,9),(22610,4,10),(20742,4,11),(22221,4,12),(10671,5,5),(21373,5,6),(21937,5,7),(21402,5,8),(20938,5,9),(21096,5,10),(21994,5,11),(21063,5,12),(10866,6,6),(21894,6,7),(21433,6,8),(21401,6,9),(21331,6,10),(21697,6,11),(21122,6,12),(10042,7,7),(22355,7,8),(22643,7,9),(22545,7,10),(19861,7,11),(21638,7,12),(10095,8,8),(20496,8,9),(20282,8,10),(22830,8,11),(21199,8,12),(10068,9,9),(19998,9,10),(22978,9,11),(20913,9,12),(9918,10,10),(23098,10,11),(20995,10,12),(9722,11,11),(21783,11,12),(25880,11,43),(10767,12,12),(0x26aec,12,43),(0x71d6b,13,55),(6048,16,43),(21629,18,47),(40473,18,51),(0xaabf7,20,49),(9118,25,47),(0x3e217,25,49),(4907,25,51),(0x39d66,25,53),(63934,29,47),(0x45e7d,29,49),(0x173dfe,30,35),(0xa8b7b,30,45),(0x27000,31,35),(0xdff92,31,36),(0x34a7b,31,53),(0xe2aac,32,45),(0x1a26b,35,43),(0x75395,35,44),(0x94027,35,45),(0x11b9cc,35,47),(0xce8ea,35,48),(0x4416d,35,50),(0x2d0890,35,51),(0x9bb99,35,55),(0x8bf55,36,45),(0xe8a59,36,47),(0x126081,36,48),(0x1b8e2d,36,53),(14751,38,55),(0xd6a5d,39,45),(0x9c0f3,39,49),(0x91e50,39,50),(0xc9892,39,55),(2057,40,43),(11345,40,48),(260,43,43),(16222,43,48),(0x1a1c8,43,49),(0x26e61,43,50),(57742,43,53),(83028,43,54),(0x7bd58,44,55),(0x88c25,45,46),(0x348ab5,45,51),(0xcb45f,45,53),(0x3c76d,46,55),(0x213bc,47,50),(0x17a4f0,47,53),(0x1dc80,47,54),(0x1eaaf7,47,55),(0x131066,48,50),(0x90e5a,48,53),(0xada0f,48,55),(0x9a56c,49,51),(0x45ca3,49,54),(0x1d68e8,50,51),(0x3c255,51,53),(0x25d01,51,55),(0x1276a0,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(373,![7,12,-4,0,-16,13,11,-40,21,20,14,-37,0]),(78882,![1,4,-4,0,-2,2,0,2,1,-2,1,2,-3]),(1983,![1,-10,8,-40,-5,10,-11,-9,9,-12,0,7,-10]),(847,![6,2,-30,0,-18,5,-2,-18,26,32,40,-34,13]),(207,![2,-23,15,0,20,-18,-40,-11,-2,-9,6,-8,34]),(1051,![11,13,-4,0,-3,-20,-16,8,40,-24,-1,1,-18])]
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
theorem conclusion : AffineWireTree.Solves t4684 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4684

namespace W113Vega13.C08.N4686
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4686
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4686.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x326d5,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x20cca,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,25144,0x1102001010011,[.raw 2 0x17fddf5 17 0x13202013601350131012f012c0127020d]⟩,⟨2,94667,0x1101001210001,[.raw 2 0x177ddfd 23 0x53814360535193205300f2d3c230812020e2d13012702]⟩,⟨2,0x1ab50,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,24513,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,32777,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,26705,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040136020104]⟩,⟨2,16726,0x110101011002,[.raw 2 0x35ddd7f 16 0x13502240401320131012f022402230a]⟩,⟨2,0x32207,0x1001010100112,[.raw 2 0x1f777d7 16 0x1320131012f022402230a0135022404]⟩,⟨2,1988,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,22399,0x1011011020011,[.raw 2 0x1d75ff5 8 0x133020a04013002]⟩,⟨2,32543,0x1011011000211,[.raw 2 0x1d75ff5 10 0x12f020c020606013002]⟩,⟨2,66933,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4686.length) := [(41081,0,0),(81251,0,1),(82004,0,2),(79993,0,3),(80841,0,4),(81066,0,5),(80660,0,6),(80756,0,7),(81099,0,8),(80359,0,9),(81729,0,10),(81090,0,11),(81012,0,12),(40553,1,1),(80965,1,2),(81450,1,3),(81530,1,4),(81143,1,5),(81178,1,6),(81187,1,7),(81164,1,8),(81344,1,9),(80962,1,10),(81101,1,11),(81295,1,12),(40764,2,2),(80811,2,3),(81511,2,4),(81016,2,5),(80571,2,6),(80958,2,7),(80999,2,8),(80749,2,9),(81157,2,10),(80964,2,11),(81583,2,12),(41258,3,3),(81238,3,4),(81333,3,5),(81444,3,6),(81567,3,7),(81309,3,8),(82013,3,9),(80614,3,10),(81185,3,11),(81710,3,12),(0x106dcc,3,29),(0x44da8,3,30),(0x12c134,3,35),(0x130691,3,44),(0x2fb05,3,45),(0x77b78,3,53),(40478,4,4),(81154,4,5),(81095,4,6),(81227,4,7),(81158,4,8),(81155,4,9),(81138,4,10),(81255,4,11),(81225,4,12),(40668,5,5),(81376,5,6),(81169,5,7),(81294,5,8),(81406,5,9),(81195,5,10),(81094,5,11),(81176,5,12),(40983,6,6),(81381,6,7),(81401,6,8),(81621,6,9),(81262,6,10),(81393,6,11),(80553,6,12),(0x722f7,6,16),(0x4d2ce,6,30),(0x8c3fc9,6,35),(0x505a40,6,47),(0x877db,6,51),(0x3b976f,6,55),(40755,7,7),(81162,7,8),(81331,7,9),(81061,7,10),(81414,7,11),(81146,7,12),(40647,8,8),(81411,8,9),(81210,8,10),(81134,8,11),(81156,8,12),(40956,9,9),(80898,9,10),(81152,9,11),(81325,9,12),(40777,10,10),(81201,10,11),(80832,10,12),(40741,11,11),(80957,11,12),(0x103a9b,11,36),(41144,12,12),(0x887a5,12,25),(0x98491,12,47),(0x1a5d0,13,36),(0xa4712,14,35),(0xb03c7,14,36),(11679,14,43),(35085,16,43),(0x31c5c,17,56),(0x3555c,18,56),(0x1bac8,20,49),(0x41e7c,21,56),(88757,23,56),(0x9798b,25,49),(0xd1fa7,25,50),(0x7125d,25,54),(72159,25,56),(62280,26,56),(0x27026,27,50),(0x1a639,28,50),(0x89302,28,56),(561,29,29),(15083,29,45),(0x25c17,29,50),(0xba940,30,36),(95870,31,31),(32509,31,35),(0x286e4,31,36),(0x7b204,31,50),(0x2ca24,31,56),(28246,32,35),(0x1472c2,32,36),(0x570f5,32,50),(16748,32,55),(0x30f27,33,35),(0x30342,33,47),(0x1ffda,33,50),(0x96e7b,33,56),(0x264f31,35,35),(0x2f7df1,35,47),(0x426975,35,48),(0x91447,35,56),(0xb68bc,36,47),(0x25cdd6,36,48),(0xfe825,36,53),(1305,40,43),(4108,42,50),(0x1a49f,43,50),(13912,43,53),(32630,43,54),(73549,43,55),(73979,43,56),(0x1e1d8,44,56),(0x7c3dd,45,50),(15762,45,55),(0x4cea9,47,47),(0x18945,47,51),(0x9ce08,47,54),(0x497a4,48,48),(0x7b4dd,49,54),(42440,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1043,![14,3,-4,-1,-10,23,12,-37,23,28,9,-40,6]),(0x23fdc,![2,0,-4,2,0,0,-2,0,0,0,2,0,1]),(4574,![1,5,20,12,2,-4,-28,-4,-4,-1,-12,-9,40]),(472,![40,-10,17,-40,-3,-4,-16,-12,-4,-28,18,-2,-6])]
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
theorem conclusion : AffineWireTree.Solves t4686 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4686

namespace W113Vega13.C08.N4687
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4687.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x480b1c8,0x110101011002,[.raw 2 0x35ddd7f 16 0x13502240401320131012f022402230a]⟩,⟨2,0xa63636,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x88c23ab,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013402]⟩,⟨2,0x6333f3a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2e4de00,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xbccf86,0x101201010001,[.raw 2 0x377ddfd 10 0x12d0201380134013306]⟩,⟨2,0x2d923bd,0x2010110101100,[.raw 2 0x3dd775f 6 0x13402013202]⟩,⟨2,0xc1d848e,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x24f4fd2,0x1001010100112,[.raw 2 0x1f777d7 16 0x1320131012f022402230a0135022404]⟩,⟨2,0x39d74cb,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x52424e8,0x1001011210001,[.raw 2 0x1f75dfd 21 0x193632331931192d012b0128642332064b11013802]⟩,⟨2,0x9cbd3bd,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x247499,0x110100201110,[.raw 2 0x35dff57 21 0x13802193632331931192d012b0128642332064b11]⟩,⟨2,0x1af773,0x1012011000111,[.raw 2 0x1df5fd5 10 0x12f020c020606013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4687.length) := [(0x600fe,0,0),(0xc03e9,0,1),(0xc0712,0,2),(0xc0588,0,3),(0xc0ac8,0,4),(0xc070e,0,5),(0xc03cb,0,6),(0xc017a,0,7),(0xc04b5,0,8),(0xc048b,0,9),(0xc00f0,0,10),(0xc0a84,0,11),(0xc0586,0,12),(0x601b5,1,1),(0xc0709,1,2),(0xc0547,1,3),(0xc0957,1,4),(0xc082d,1,5),(0xc0404,1,6),(0xc025f,1,7),(0xc065c,1,8),(0xc05ec,1,9),(0xc015d,1,10),(0xc0521,1,11),(0xc06b1,1,12),(0x604cb,2,2),(0xc0562,2,3),(0xc04f0,2,4),(0xc065a,2,5),(0xc053f,2,6),(0xc04c0,2,7),(0xc047a,2,8),(0xc0460,2,9),(0xc055a,2,10),(0xc02c8,2,11),(0xc06d2,2,12),(0x602e2,3,3),(0xc0610,3,4),(0xc060c,3,5),(0xc05a5,3,6),(0xc0586,3,7),(0xc0608,3,8),(0xc05e0,3,9),(0xc0572,3,10),(0xc0562,3,11),(0xc05c0,3,12),(0x3ccc6e54,3,13),(0x8ab0fbe,3,16),(0x9402be,3,20),(0x2ef81718,3,24),(0x42faf825,3,39),(0x1ba1cc4,3,40),(0x6e43f96a,3,51),(0x4f026519,3,52),(0x102d29d8,3,54),(0xad397b90,3,55),(0x5fff9,4,4),(0xc02ec,4,5),(0xc07bd,4,6),(0xc0964,4,7),(0xc0580,4,8),(0xc05f4,4,9),(0xc0b9c,4,10),(0xc01c8,4,11),(0xc0554,4,12),(0x5fe15,5,5),(0xc0441,5,6),(0xc0c3c,5,7),(0xc0468,5,8),(0xc045e,5,9),(0xc0866,5,10),(0xc0ca8,5,11),(0xc074a,5,12),(0x6046d,6,6),(0xc03d7,6,7),(0xc05cd,6,8),(0xc0597,6,9),(0xc047b,6,10),(0xc0bf3,6,11),(0xc00e3,6,12),(0x83a7620,6,25),(0x600a5,7,7),(0xc0799,7,8),(0xc078f,7,9),(0xc0186,7,10),(0xc032e,7,11),(0xc07d8,7,12),(0x60249,8,8),(0xc0475,8,9),(0xc0686,8,10),(0xc098e,8,11),(0xc0501,8,12),(0x6025a,9,9),(0xc0630,9,10),(0xc09ea,9,11),(0xc051d,9,12),(0x5ffd2,10,10),(0xc09a6,10,11),(0xc0520,10,12),(0x5fb9d,11,11),(0xc019c,11,12),(0x176915a,11,43),(0x605e3,12,12),(0x74895af,12,43),(0x9082be,13,45),(0x2a25c404,15,36),(0x5d3580,16,43),(0xb1e042c,20,49),(0x2ab74d0,22,51),(0xae617f7,24,50),(0x107e0e31,25,49),(0xdf32e0c,25,52),(0x6d7dd6,25,54),(0x839ed4f,29,49),(0x8b73e4,31,31),(0x1e69fb4c,31,36),(0x53bdd17,31,47),(0x2403164a,31,50),(0xd7aabd4,31,53),(0x183949bb,32,36),(0x28fe56,32,43),(0x4ab250a,32,45),(0xbec3881,32,49),(0x52e4048,35,43),(0x304a859f,35,45),(0x284da673,35,47),(0x14bd0e7da,35,51),(0xe073c2,36,38),(0xc8d28c,36,40),(0x3c1bf18,36,43),(0x52027c66,36,45),(0x6361765,36,48),(0x9fbd61d8,36,51),(0x37c8edae,36,52),(0x9a85275b,36,55),(0xdb6f3d,37,43),(0xa01b4,38,43),(0x2058d67,39,49),(0x7293a1,43,50),(0x38f977e,43,53),(0xc41212,43,54),(0x1b743b5,43,55),(0xeb100e2f,45,51),(0x2147251b,45,53),(0x903804,45,54),(0x9d06617,47,51),(0x36adce49,47,52),(0x43ab29e,47,53),(0x397c68e9,47,54),(0x1f1aa250,49,51),(0x18d13b7f,49,53),(0x224c3e12,49,54),(0x3ba84d4f,50,51),(0x2f36306,50,53),(0x1f8c2557,51,56),(0x9f5da91,52,55),(0x1bc05e5a,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x314d2a3,![0,0,1,1,0,2,-1,1,-2,1,-1,-3,4]),(0x7b420,![2,5,-40,1,-11,18,3,-9,29,31,15,-27,-10]),(0x6682658,![1,3,1,0,-4,-2,1,2,-1,0,4,0,0]),(0x6a4e2,![15,33,6,4,-40,-22,8,18,-7,-5,40,3,1]),(0xa3f1b,![20,4,-11,-1,-17,22,16,1,3,6,16,-40,-6]),(0x9ac07,![4,-10,-11,-1,-4,12,-2,-12,27,27,-1,-40,11]),(0x2a24e41,![4,2,1,0,-3,-4,0,4,0,0,3,-3,0]),(0xd7596,![40,24,12,0,-31,-36,1,38,-5,-5,30,-31,2]),(0x415f1,![3,-3,-2,0,0,-40,-7,21,-2,-2,-3,40,11]),(0x1a0c0,![19,29,40,0,-15,-14,10,-6,-20,-20,12,-3,-17]),(0x2e0d7b,![6,10,12,0,-4,-2,-33,13,-2,-2,-3,-26,40])]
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
theorem conclusion : AffineWireTree.Solves t4687 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4687

namespace W113Vega13.C08.N4690
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4690.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x1f5747c97735db5cdd2c958,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x4451b3479120309c0029ea,0x2001001010011,[.raw 2 0x3f7ddf5 8 0x137020134020b04]⟩,⟨2,0xf8a3303290ae471f30103e,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,0x1c5944df56ebfa0fab1b224,0x1001001210001,[.raw 2 0x1f7ddfd 33 0x1370134012d022308193001af2f01962c062b0128501e0a1d0a1a018c1002f713]⟩,⟨2,0x39958f99414388c52be27c,0x1001011020011,[.raw 2 0x1f75ff5 10 0x1330201340130012e06]⟩,⟨2,0x1ca2471d4fc6bb3f5ed0d8a,0x1000100111200,[.raw 2 0x1fdf57f 34 0x137013401300604f12f192e04f12c1a2b0126028e1e0a1c141b141a04920e0ac615]⟩,⟨2,0x8198ec2a076ffd520f2cb8,0x101201010001,[.raw 2 0x377ddfd 30 0x12d0203903619351934102b012905bc2414210a1702c01401aa1009c915]⟩,⟨2,0x5638cc234ad1c005ea4dee,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0xb5dfce6d5d21253bc3176,0x102101111000,[.raw 2 0x37dd57f 10 0x12c0201340132012f06]⟩,⟨2,0xf16ade0238c7fee16307ea,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1340132012f06012c02]⟩,⟨2,0xda822583d3fc9ff1e5eeb8,0x100100121100,[.raw 2 0x37df75f 27 0x130021937323619343233192f022b01280126141d0a14140d7d17]⟩,⟨2,0x581adb108909075623bbfa,0x111011020011,[.raw 2 0x3575ff5 34 0x4f12f04f12c1a2b0126028e1e0a1d0a1c0a1b141a04920d0aad1501370134013006]⟩,⟨2,0x4fc79ef8845a420f5e1e72,0x1002101111000,[.raw 2 0x1fdd57f 12 0x1370134012c06012f020b04]⟩,⟨2,0x3a054e7e8b27c88a22a058,0x112110100100,[.raw 2 0x35d77df 12 0x130012f0125060137020304]⟩,⟨2,0x532eebc71c8d432be09492,0x101201111000,[.raw 2 0x377d57f 27 0x12c02283705352d34232f142d012b3c24021f021d1010080e3c17]⟩,⟨2,0x49d74f3539c7b63df79816,0x111201010001,[.raw 2 0x357ddfd 12 0x134012e012d060135020304]⟩,⟨2,0x48c290a9403d8fc76f0e36,0x1002001011011,[.raw 2 0x1ffdd75 12 0x1370203040130012f012506]⟩,⟨2,0x1fdfdd3f5e9d319ca6727e,0x1001001111002,[.raw 2 0x1f7d57f 18 0x1370134012d022302030a012f0224020b06]⟩,⟨2,0x8e0f8e41fece7f35ef480,0x1011010000211,[.raw 2 0x1d77ff5 12 0x1340132012f060130020604]⟩,⟨2,0x1f53e73b6279b9147f605e,0x1010210000111,[.raw 2 0x1df7fd5 27 0x283705352d34232f142d012b3c24021f021d1010080e3c17012c02]⟩,⟨2,0x10bd6b8a68c201ff582902,0x100100211100,[.raw 2 0x37dfd5f 16 0x130020137012f01250224022302030c]⟩,⟨2,0xa97fd2761ea5df66772fe6,0x110210000111,[.raw 2 0x35f7fd5 14 0x12f0224020b0601370134012c06]⟩,⟨2,0x46915737da27e8c8dfb582,0x1010010200111,[.raw 2 0x1df7fd5 31 0x1e137193601e13401e12f0b2b062a039024058a236410280e03db15012c02]⟩,⟨2,0x33ded2ce3b5a3a5054795e,0x110110001112,[.raw 2 0x35d7f57 41 0x1932193002ac2f01e12d0b2b012801821f0a1d0a180a1201dc1003f40304bf1901370134012d022308]⟩,⟨2,0x7977b02e4d0795ba6a828a,0x111010000211,[.raw 2 0x3577ff5 14 0x12f020b04013701340130020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4690.length) := [(0x17e6a80622efe1a990ade0,3,41),(0x13222266e7f55061cfcaff4,13,14),(0x6101873993db65141dbd00,13,31),(0x18086fb9b3ff2064011748,13,40),(0x46260af5b8f4b9a95b269c,14,43),(0x970967888962b8f1bca288,15,16),(0x30d5ab39ad033891104658,15,43),(0x3b8fb9f99faac6bd1d90c1c,16,16),(0xc143d179a0939b9df8acd8,16,22),(0x30badeda72a4415e6c344,16,40),(0x5e161af50e64d349f0735a,16,43),(0x3c0a716d22c1f18c1021ba,18,43),(0x1d2c95e6f6d5f8bb29d5b18,20,47),(0x49d8468febc800930ee116a,21,47),(0x14dceb90f8ae8939433794,22,22),(0x20a5aa691f15df4df27174,22,24),(0x660aede20f55b923f1b9e,22,40),(0x594c6f696384137cc39c2c,23,25),(0x55948edb84a2458a9cc3234,23,44),(0x37f2a3453e3c3c41fea6248,23,47),(0x19deafc91f02fe0d9428cc,24,24),(0x47c642bd861c823894154,24,38),(0x5c5eb43b3352a62668e9222,26,55),(0x532824a38f76849491181c,27,30),(0x1dd83d0e20d47de3b4b7006,28,55),(0x2a83917f6cba0e369104a04,29,45),(0x2b368a87ff46d64184504,30,30),(0x4bb57833ff10924bcda524,30,31),(0x75455e672d6a3dfea9613c,30,32),(0x204e84f7d9b66c16d934f8,30,42),(0xb2ba679d3baf569045b99e,30,45),(0x55dcfc9e6d4daf0afd9c8c,31,31),(0x764e2444372938f84a204,31,40),(0x23b6c2c8e4d35933c14e4,31,43),(0x1d54f6791084fcc21ff245e,31,46),(0x29d725e5510f38168630e58,31,47),(0x4a5f7964e10eae8fab85a,32,41),(0x307b1d46cb2d33f1f1cde28,32,45),(0x210506c2948c25472cbc108,33,35),(0x1a078ee4d4f1bd92982d70,33,44),(0x2feaf6db84f0662923c9f8,33,47),(0x1d78ed53b636bcae20be1a,35,38),(0x86a5d1207d5949d49a54da,35,41),(0xb8d4dfc9fb7dff1a106cd1,38,48),(0x3a883e7d0b90f8eed47d0b,38,52),(0x1ad1328b41c32a3a67f19d,38,54),(0x90e2fe429e7d62bdcad0c3,38,55),(0x7bbc2c0f9f5a2072f25193,39,40),(0x37863b8a030cf7c6caec2,40,40),(0x5b6f87e308bbba4f40a04,40,43),(0x286a0ebac4eeb023768675,40,47),(0x188e42dc52abca4d3ce147,40,51),(0x3974fd8e008393540109f5,40,52),(0x2c8bc512a73455e8c10deb,40,54),(0x4b8aa12ff710a087e3f4b4,40,55),(0x4b78e07426830b70d10360,41,45),(0x42852fbc0dd0aaafc0e9ff,41,47),(0x6a9213e98a9bfe6ac89d06,41,55),(0x174ca800876715c59df02d,42,44),(0x2f1c7ac51675cb5c959f2c,42,47),(0x3f980954b3f16cead540c6,42,52),(0xbe449d5d280afd2f48604,42,53),(0x160ca7050f91f48eef1846,42,55),(0x58dc50819504d1fa7f2c6,43,43),(0x3ae58523e9e9edff43fb4,43,49),(0x90926de218254ffbbd8453,43,50),(0x4cc0966a476f7d7c15be22,43,52)]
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
theorem conclusion : AffineWireTree.Solves t4690 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4690

namespace W113Vega13.C08.N4695
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4695
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4695.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xb280d4f719fc10373b20d8,0x1010210101100,[.raw 2 0x1df775f 25 0x1340214380f35053305300f2d021f0a1d021b021804133215]⟩,⟨2,0x5a135c6305b728b7a8a88a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x5ee1c11403b43af3f48c46,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,0x24f662839ca3eb50dc80a2,0x101201010011,[.raw 2 0x377ddf5 25 0x14380f35053305300f2d021f0a1d021b021804133215013402]⟩,⟨2,0x8524e0bbb143c619f0bc28,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013702]⟩,⟨2,0x35d6243a66941b2177c576,0x210110101100,[.raw 2 0x3dd775f 6 0x13702013202]⟩,⟨2,0x19b13b1908490640656006,0x101001011021,[.raw 2 0x377dd7d 10 0x1380201350134012e06]⟩,⟨2,0x2fce553724d7b8b85a2c5e,0x100100121100,[.raw 2 0x37df75f 10 0x1300201340133012e06]⟩,⟨2,0x978bd54342a6afaadbc0c0,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x485aa8aa4a92b6c2a0b80,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x3d46295806ca4157cdf276,0x1010010101112,[.raw 2 0x1df7757 30 0x2f73b01e136122b082a01af2702de230a1e641650125a1006b915012d02]⟩,⟨2,0x9a6d4ada3714b65679ff42,0x1010210101110,[.raw 2 0x1df7757 28 0x463a32365f355f34022b0129462714210a1744141e10038117012d02]⟩,⟨2,0xcc8cd5025c2dda8aa2efca,0x1001011020011,[.raw 2 0x1f75ff5 10 0x1330201340130012e06]⟩,⟨2,0x1cd399acc73e0e6af768a4,0x110120101100,[.raw 2 0x35df75f 6 0x13702013302]⟩,⟨2,0xd77f52c1308b828087ea4,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x60b50ce388d6455d8c3928,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,0x1bd159b24b6ec6ba2e0b88,0x110100121100,[.raw 2 0x35df75f 10 0x1340130012e06013302]⟩,⟨2,0xcee0e385a09756c8eb3a14,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0xa1d5b79220128a91166a7e,0x1010010001211,[.raw 2 0x1df7f75 34 0x13b024b3964357d3001962f4b2e01af2d4b2c022a032632231e2014193c1102ac1b]⟩,⟨2,0x69b4542012a8e6da95d346,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013702]⟩,⟨2,0x7f772047362b48dfee411a,0x1010010001121,[.raw 2 0x1df7f5d 10 0x13b020135012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4695.length) := [(0x28ebc2c9254cd450c1de0c8,6,20),(0x2151787baca4f6a24bffe3c,6,29),(0xef07844480e047e12a5d7e,13,59),(0xf252d5afe165c4d9f908ca,14,51),(0xd92acffb7489a695e30c9c,14,53),(0x1300d92226ca010cd3f894a,14,59),(0x1a94a43f6f9052d0eb54c8,15,53),(0x3c8b2af7833574345794690,16,53),(0x5892a6e2d795988457c6c22,16,59),(0x1b0360d2c8a35266c06afc2,17,53),(0xee9c99a7c7083c3b893cb2,17,56),(0x1d1a86b26f7b2cb2c939928,18,53),(0x366b4702a588d5ff3b7ea34,20,45),(0x17198da60c242303a41a25c,20,47),(0x371cc78dc8f7c363254a334,20,49),(0x91cee241bd1f028e02d1a8,20,57),(0x592a6c7401fef6a62d25e2,22,51),(0x1b6edf5cf4bd7a470df0d9c,23,44),(0x42f988971af0cf30f16500,24,35),(0x2fad05c29c3fc70a5e78d92,24,50),(0xcf7a6ccbdb811d7737011c,25,25),(0x1fba7b8751be9e18e6cd9c6,25,49),(0x32a5fb5b7773629513c5ed4,26,59),(0x12d4cb86cd048a99fee56ae,27,57),(0x601bcc1a3d809e8a1f4d4,28,52),(0x161f3ec98e23a6e1660f4,29,29),(0x13dac889ce8d60b64332fe,29,44),(0x55849557cf439499b29dd4,29,45),(0x3da7ab721540150dced2660,29,47),(0x121fef125cd19e4d1fb5ab0,29,56),(0xd61b9c339b92ffdc636448,30,57),(0x48daa005cdb0e34c0c7250,30,59),(0x20e86796d37750adc19b412,31,47),(0x34d0194ecfab906b5c3d78,32,32),(0x430b6ca8899bdaaac564b80,32,45),(0xcfb5f19f776bdb5e1b6dd4,33,56),(0x4b014defb441bb8c63b6c8,35,38),(0x3aa314b40da21828f62eb2,35,43),(0x87382cdb17a71c92dae460a,35,51),(0x2afb81d05276c32d49038e2,35,53),(0x3b8b5bb9090a0f5fcdb9e,38,38),(0x5451b12308691279c7d446,38,48),(0x3ea1e8761cd34bf1d699be,38,56),(0x54ef7e247d4d94c7060dc5,38,59),(0x2d9a4234bfcb3414cd27c1,39,40),(0x7f703ff6dcded83a25722c6,39,57),(0x1dc44dc31e2f506f09149,40,40),(0xf823abb6264b8a168009,40,43),(0x102fc08f434375d72d8c65,40,47),(0x1c80e6ee5c4513d8729412,40,51),(0x422ca6cb4d958a2ad75d5c,40,53),(0x500479092e435ba54e445b,40,55),(0x53d679a186104a7b6213cf,40,56),(0x6adaa99e700efcf8be8e6f,40,59),(0x814ed574c62ce921f51406,41,45),(0x16f600b028c05382e646dd,42,53),(0x3f55c26f2a3cbb68d6e272,42,56),(0xf36659125d68075423d66,42,59),(0xf823abb6264b8a168009,43,43),(0x16398648c67782b7ae454d,43,45),(0x2798ed3e68df7710f4c09d,43,49),(0x276c002497f8e415d37c9a,43,50),(0x75becf614dc4579cd145c3,43,52),(0x5ce6b47db8297500ce0fe51,45,58),(0x1cb9317f9ba1e4c193bf1a,47,47),(0x13a78683e02f4902d3ef625,47,57),(0x297d93c3206269c8a863cb2,50,50),(0x13b54eb924e8a0c48d26af9,50,51),(0x3c6b7449185d9a79467622f,50,53),(0x180e5f48687e001bc4da5fe,55,55),(0x478423a7b899bd7fd6818a1,56,58)]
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
theorem conclusion : AffineWireTree.Solves t4695 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4695

namespace W113Vega13.C08.N4697
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4697.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x8c4cec8ee5c700e3fa181588,0x100100111200,[.raw 2 0x37df57f 25 0x13002283c053a0f39053505341e2f012b061f0214140e3715]⟩,⟨2,0x2ab6eab80b051a6b549a3b5c,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1e6a26d7a15f1c854f9adbc,0x100100121100,[.raw 2 0x37df75f 39 0x1300201fa3c193a02ac3602933402de3302932f0d2b0128022601821d0a15141401dc0d079d1b]⟩,⟨2,0xd8b5d61bcdc04217fe5758c,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x56a99809c02321f3c159151c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x14384628a772dbcec67bc578,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,0x8e9413cec4c4fa688f048cc,0x210110101100,[.raw 2 0x3dd775f 6 0x13702013202]⟩,⟨2,0x15ea96add9c417950d70e4ae,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x224c808cb37935e355f2c36e,0x101201010001,[.raw 2 0x377ddfd 28 0x12d02463a32365f355f34022b0129462714210a1744141e10038117]⟩,⟨2,0x1682ac3b3b467f4f799327be,0x102101110000,[.raw 2 0x37dd5ff 10 0x13b02013a0131012f06]⟩,⟨2,0x8b4847b6b192976070dd580,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x32914ca560b6a8d749f667f6,0x1002101111000,[.raw 2 0x1fdd57f 10 0x13c0201370132012f06]⟩,⟨2,0x2cd9c300e904e4422b5b018,0x1001101211000,[.raw 2 0x1f5dd7f 14 0x13c0201370132012f022402230a]⟩,⟨2,0x7ea663bf77b84a587bfa604,0x112010000111,[.raw 2 0x35f7fd5 10 0x1370132012f06013c02]⟩,⟨2,0x500441140248bc4312b6b024,0x110210000111,[.raw 2 0x35f7fd5 12 0x1370132012f022408013c02]⟩,⟨2,0x2dcd624ed05c66d188a54bde,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013702]⟩,⟨2,0x1835d8045fabb46ccdf21286,0x1010210101110,[.raw 2 0x1df7757 28 0x463a32365f355f34022b0129462714210a1744141e10038117012d02]⟩,⟨2,0x617954da9b7387df68540ea,0x1000110121100,[.raw 2 0x1fd775f 10 0x1340133013006012e02]⟩,⟨2,0x1ca74b36f2cf89cc85309998,0x1011011020011,[.raw 2 0x1d75ff5 39 0x1fa3c193a02ac3602933402de3302932f0d2b0128022601821d0a15141401dc0d079d1b013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4697.length) := [(0x14d1393f1a310a6f6bba7e38,13,14),(0x96fcbd90e908bd1654eef60,13,31),(0xa665fffa23d73db42c494d8,13,43),(0x19a4bd3a26dd261895884842,13,56),(0x7b5194b8159becda869fa42,14,43),(0xb94849455b391f661e66f7ce,14,56),(0x21b5eec9335ffc52b63bf92,15,43),(0x191411aeb9d1fc38ec0362,15,58),(0x3d53407ae6aa55f1eb6a48b0,16,16),(0xf187fa3a615c680fe29694e,16,43),(0xa675892ddabc6f9649179b66,16,52),(0xa7de0bdb2129e02c0efb16c0,16,58),(0x97b117e3506caf8c0055540,18,43),(0x474585a3398fb8f8d31e911a,19,56),(0x2adc54efb4c76bc1e6b906b4,20,35),(0x50ed8dd0b1d34500d19b0a8,20,49),(0x21e4255b72906a9f535d0a8e,20,52),(0xa8609ae90f755c5d7e8e888,20,53),(0x187446b261acafe06cdd24036,21,47),(0x6a65607392abb1c80ac5d8c8,22,52),(0x4d25017b9a5b59d63cf9cc42,22,53),(0x7b28477ba7cab1a21893ddd0,23,35),(0x1344891d96f3cf538cdf00e2,23,47),(0xa365d64776b04c262d1d90a,24,48),(0x93436e3d5cc85825129b4d6c,24,60),(0x239884850aa67ba103426ec2,25,47),(0x2b59d782285a28823151760,26,43),(0x1b8059ae82b8f5054ca80c3e,26,53),(0x1a17d0f22f1ade0a04180f3a,26,56),(0x2d1b398245a95cc07453436c,27,56),(0x1b55547a09cfa4d4a430ed6a,27,57),(0x4570ca902a934e241045deb2,28,57),(0x1362239b38fc06b3498743b86,28,60),(0x4f5f50147501f5ed1ce8c45a,29,45),(0x4b01a4b5b9c8ff095c6581f8,30,31),(0xf8307995af2e4183737c2ba,30,47),(0x1b91de25b55f01c7f19152e6,30,57),(0x3409fb9a6b32511878b7d6f0,31,35),(0x6af4d26d7a1ea883d6ee670,31,40),(0x2eb1c269a51ca95a5caf37e,31,43),(0x2415b8915b0ea5121cf5cf42,31,46),(0x88db10640f6ba6725b100050,31,47),(0x5f7dcc86316190d285c95fda,31,55),(0x558182d8c337f1aa81291e2c,31,59),(0x12f06bbebf1422d01941688,32,32),(0x1882b67131539ace3099da0,32,38),(0x13304e9205f90e1b0f00c5958,32,45),(0xb10890de8129835d6ed84b90,33,56),(0x4af179cea60988d6ad4dc88,35,41),(0x33864b830ab3a80f30e45bc8,36,42),(0x164508453fffa3e77f39b73a,38,48),(0x53dcd94f8bc07639162a664,38,57),(0x526dbf3d465df17fd5eb57,40,40),(0x1545603e5fe0ec310235ab9,40,43),(0x24de7b492170a750d129a739,40,47),(0x6ee7d763f9740a9b0cc2289,40,51),(0x1ef39fc74ef3ce001705a59,40,57),(0x697fcd79b5e139052bd3811,40,58),(0x8fd18f5bec15ac65660fc6,41,43),(0x176bc0a4f27f16c4a26cc5,41,53),(0x685be4273bf23577a09e331,42,45),(0xad31dae1eaeb763a0c6d5d1,42,47),(0x6c2ce478b678754a57d626d,42,53),(0xdfbefff3100fcff78cc61ff,42,56),(0x42878a612afac587edbc73,42,57),(0x8628e02b69dd2f37a92f72,43,43),(0x2e0ca17fac1e767b2e93822b,43,48),(0x165e952dcb4a05b8bfd90ac9,43,56),(0xb0d6bd13a31644755a501a6a,47,54),(0x1a1de0675c9c7b2ffb6f93ba,55,58),(0x7fa786fcdc6e6bd0c5ba7019,57,59),(0x1433b181f566e387bff74a269,60,60)]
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
theorem conclusion : AffineWireTree.Solves t4697 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4697

namespace W113Vega13.C08.N4698
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4698
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4698.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,87773,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2b655,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,99458,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013402]⟩,⟨2,34964,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x2c160,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,8440,0x210010000111,[.raw 2 0x3df7fd5 8 0x13c02012c020c04]⟩,⟨2,0x195d2,0x110020000111,[.raw 2 0x35fffd5 10 0x13c0201340133012c06]⟩,⟨2,29394,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13c020c04012c02]⟩,⟨2,2375,0x100100121100,[.raw 2 0x37df75f 10 0x1300201340133012e06]⟩,⟨2,13628,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013c02]⟩,⟨2,5474,0x1001121111000,[.raw 2 0x1f5d57f 10 0x1340133012c06013c02]⟩,⟨2,21266,0x1210010001111,[.raw 2 0x1df7f55 10 0x13c013a013106013b02]⟩,⟨2,90984,0x1012010001111,[.raw 2 0x1df7f55 10 0x13a0131012f06013b02]⟩,⟨2,88531,0x1010210101110,[.raw 2 0x1df7757 28 0x463a32365f355f34022b0129462714210a1744141e10038117012d02]⟩,⟨2,44994,0x110020001111,[.raw 2 0x35fff55 14 0x13c0138013406013b0134013306]⟩,⟨2,10505,0x1011011020011,[.raw 2 0x1d75ff5 10 0x1340133012e06013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4698.length) := [(18279,0,0),(36395,0,1),(35589,0,2),(36063,0,3),(37606,0,4),(35406,0,5),(36173,0,6),(35239,0,7),(36763,0,8),(36818,0,9),(36543,0,10),(35088,0,11),(35996,0,12),(17898,1,1),(36066,1,2),(36230,1,3),(35553,1,4),(36629,1,5),(36104,1,6),(36696,1,7),(35757,1,8),(35796,1,9),(35800,1,10),(36971,1,11),(36459,1,12),(18185,2,2),(36346,2,3),(35143,2,4),(36733,2,5),(36362,2,6),(36704,2,7),(36081,2,8),(35970,2,9),(36096,2,10),(36825,2,11),(36309,2,12),(18060,3,3),(36199,3,4),(36143,3,5),(36138,3,6),(36126,3,7),(36129,3,8),(36182,3,9),(36108,3,10),(36133,3,11),(36139,3,12),(7547,3,40),(0x3e433c,3,52),(17840,4,4),(36666,4,5),(36197,4,6),(36787,4,7),(35693,4,8),(35494,4,9),(35913,4,10),(36908,4,11),(35934,4,12),(17898,5,5),(36291,5,6),(35629,5,7),(36600,5,8),(36503,5,9),(36547,5,10),(35354,5,11),(35840,5,12),(18168,6,6),(36212,6,7),(36072,6,8),(35791,6,9),(36224,6,10),(36179,6,11),(35587,6,12),(0x110048,6,29),(0x3831b,6,59),(17793,7,7),(36715,7,8),(36782,7,9),(36592,7,10),(35269,7,11),(36193,7,12),(17802,8,8),(35540,8,9),(35803,8,10),(36848,8,11),(36070,8,12),(17946,9,9),(35586,9,10),(37093,9,11),(36897,9,12),(17963,10,10),(36637,10,11),(35881,10,12),(17568,11,11),(36322,11,12),(18747,12,12),(0x12a970,12,36),(0x27fcc,13,36),(0x65ea4,13,56),(62970,14,56),(0x27ee3,16,36),(0x55144,18,51),(41004,18,56),(0x33f92,20,45),(0x4adb3,20,47),(0x1b50c,20,54),(52547,20,57),(0x3a8fc,21,51),(0x44426,21,56),(0x5b342,22,51),(0x48a3c,25,52),(11994,28,56),(0x187f2,29,45),(0x581a5,29,52),(0x28dbb,29,56),(22917,30,56),(0x3626a,30,57),(7675,31,40),(9291,32,32),(4469,32,38),(0x258af,32,56),(0x23241,32,60),(0x1d432,33,56),(0x1beb58,35,36),(30399,35,60),(0x9f6ac,36,37),(957,36,38),(15986,36,40),(0x1140f5,36,49),(0x125aed,36,50),(0xf747e,36,58),(0x21b1f6,36,60),(0xcc8b2,37,57),(1950,38,43),(49729,38,56),(3881,38,57),(1945,38,58),(0x15d331,39,45),(0x52cee,39,52),(2995,40,43),(34042,40,47),(14716,43,51),(9909,43,53),(38125,43,58),(89418,43,59),(0x79dff,44,54),(0x1c5d3,45,51),(0x10ed23,45,59),(0x8bd27,47,47),(0x654c7,47,53),(0x8c942,47,57),(0x2821d,48,58),(0xa10ee,49,57),(0xbe3e5,49,58),(0x39050,50,58),(11947,51,58),(0x17d2b5,52,52),(0x78feb,53,53),(0x35973,53,58),(0x4c1c5,54,54),(0x1cfbf,58,58),(0x19d8b6,58,60),(0xd890e,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(77681,![3,2,-4,0,-3,3,0,-2,2,2,2,-2,-1]),(40,![37,-25,-17,0,-27,24,-4,30,-27,-30,-20,40,1]),(511,![6,-14,-11,0,40,31,-14,-16,-18,-8,-20,-29,14]),(37,![2,7,-4,0,-8,-9,-16,0,-3,22,-9,8,40])]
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
theorem conclusion : AffineWireTree.Solves t4698 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4698

namespace W113Vega13.C08.N4699
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4699
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4699.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1901c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,41942,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013702]⟩,⟨2,51463,0x101201010011,[.raw 2 0x377ddf5 33 0x1f53801c33501c32d012b0a210a1f0a1e621d141b1e1828130a0d049c19013402]⟩,⟨2,7394,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,14832,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013402]⟩,⟨2,62246,0x1010110100120,[.raw 2 0x1dd77df 10 0x1350134012e06013802]⟩,⟨2,64760,0x2010110101100,[.raw 2 0x3dd775f 6 0x13402013202]⟩,⟨2,34182,0x1010110201100,[.raw 2 0x1dd7f5f 28 0x13402193a323819321930012b012a0196230a1e141d0a190a137d17]⟩,⟨2,39808,0x1010110102100,[.raw 2 0x1dd77df 6 0x13402013802]⟩,⟨2,0x41548,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,28450,0x100101110200,[.raw 2 0x37dd5ff 16 0x1390130012d0601380134012f020c08]⟩,⟨2,64188,0x101001021011,[.raw 2 0x377df75 15 0x1380219351934192e012b0126190b]⟩,⟨2,15168,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x30df1,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,4723,0x1001011020011,[.raw 2 0x1f75ff5 10 0x1330201340130012e06]⟩,⟨2,647,0x1011011020011,[.raw 2 0x1d75ff5 10 0x1340133012e06013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4699.length) := [(1082,0,0),(3205,0,1),(2766,0,2),(3163,0,3),(674,0,4),(1970,0,5),(2908,0,6),(3249,0,7),(3219,0,8),(3228,0,9),(4348,0,10),(3346,0,11),(3402,0,12),(1781,1,1),(3243,1,2),(2598,1,3),(1741,1,4),(1415,1,5),(2331,1,6),(2966,1,7),(2454,1,8),(2457,1,9),(3679,1,10),(2801,1,11),(3045,1,12),(1473,2,2),(2569,2,3),(2078,2,4),(2356,2,5),(2432,2,6),(2769,2,7),(2629,2,8),(2586,2,9),(2766,2,10),(2348,2,11),(2680,2,12),(1229,3,3),(3137,3,4),(2381,3,5),(2417,3,6),(2394,3,7),(2391,3,8),(2434,3,9),(2383,3,10),(2421,3,11),(2409,3,12),(38208,3,41),(0xe2b23,3,48),(0xebe4a,3,55),(1236,4,4),(4334,4,5),(3172,4,6),(2807,4,7),(3151,4,8),(3034,4,9),(1930,4,10),(3064,4,11),(2996,4,12),(2056,5,5),(3010,5,6),(1607,5,7),(2371,5,8),(2320,5,9),(1130,5,10),(2178,5,11),(2124,5,12),(1462,6,6),(2195,6,7),(2643,6,8),(2632,6,9),(2084,6,10),(2118,6,11),(2138,6,12),(0x16d190,6,47),(1735,7,7),(2088,7,8),(2221,7,9),(2493,7,10),(3005,7,11),(2413,7,12),(1227,8,8),(2509,8,9),(2635,8,10),(2324,8,11),(2313,8,12),(1284,9,9),(2768,9,10),(2411,9,11),(2354,9,12),(1850,10,10),(2238,10,11),(2584,10,12),(0x1d07e3,10,36),(47873,10,58),(1274,11,11),(2394,11,12),(0x188004,11,36),(0x103daa,11,56),(1370,12,12),(9760,12,43),(0x1eda3,13,56),(10818,15,43),(0xb7563,16,36),(18319,16,43),(0x5f72b,16,54),(0x285d2,16,58),(0x8f108,18,51),(10817,18,54),(0x22814,19,56),(3412,20,31),(55354,21,47),(0x1c030,22,57),(0x29ba0,22,58),(11501,25,45),(0x3b00c,25,52),(0x2c63d,26,52),(0x8106b,28,36),(94616,29,31),(18173,29,43),(85607,29,56),(0xb3cc6,29,58),(89797,31,54),(0x2f8df,31,57),(0x200ee,32,35),(0x71f02,32,36),(4939,32,40),(40259,33,56),(0x13c43d,34,52),(0x38ba2d,35,36),(0x1a0056,35,47),(0x34b44d,35,51),(0x29eba,35,58),(0x7fcfd,36,37),(48869,36,38),(228,36,42),(0x6a7c0,36,50),(0x48fec,36,54),(0x7a72e,39,45),(1777,40,43),(5241,40,52),(5881,40,54),(35844,40,56),(25264,40,58),(24110,41,56),(12085,42,57),(180,43,43),(22055,43,45),(20776,43,48),(0x8ff67,44,56),(0x86644,45,51),(0x1d9c8d,45,53),(0x3e1eb,47,47),(0x228b0,47,57),(0x8b817,50,58),(0x16ebf1,52,58),(0x86206,54,58),(0x3a7c2,56,56),(0x28c1a,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(553,![16,11,-4,0,-14,16,10,-40,21,18,11,-36,1]),(19489,![3,2,1,0,-2,-4,-2,0,0,0,4,1,1]),(810,![27,21,5,0,-20,-40,-22,4,-1,1,37,9,11]),(33275,![3,1,-4,0,-3,4,1,-1,1,1,1,-3,-1]),(3131,![22,40,13,0,-25,-30,-6,16,-6,-3,16,-4,15]),(0x49666,![1,-2,-1,0,0,-2,1,0,1,0,4,1,-2]),(857,![18,26,-15,0,-20,20,-3,-13,20,20,-12,-40,0]),(464,![18,6,6,0,-40,-35,18,23,14,14,39,6,-24])]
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
theorem conclusion : AffineWireTree.Solves t4699 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4699

namespace W113Vega13.C08.N4701
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4701
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4701.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4381a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,19132,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013702]⟩,⟨2,0x21081,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013402]⟩,⟨2,24122,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,0x1c555,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,32700,0x1010210101100,[.raw 2 0x1df775f 33 0x1340201f53801c33501c32d012b0a210a1f0a1e621d141b1e1828130a0d049c19]⟩,⟨2,9056,0x1020110101100,[.raw 2 0x1fd775f 6 0x13402012e02]⟩,⟨2,0x1a4a8,0x1000110121100,[.raw 2 0x1fd775f 10 0x1340133013006012e02]⟩,⟨2,10140,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,9040,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,44282,0x1001001211001,[.raw 2 0x1f7dd7d 10 0x13a0201370135012e06]⟩,⟨2,0x1d0c0,0x1001001111002,[.raw 2 0x1f7d57f 10 0x13a02012f0224020b06]⟩,⟨2,97007,0x1011011000211,[.raw 2 0x1d75ff5 10 0x12f020c020606013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4701.length) := [(33565,0,0),(67105,0,1),(65965,0,2),(64546,0,3),(65579,0,4),(65191,0,5),(65252,0,6),(65328,0,7),(65097,0,8),(65614,0,9),(64679,0,10),(64706,0,11),(64874,0,12),(32437,1,1),(65290,1,2),(64461,1,3),(66874,1,4),(65556,1,5),(65101,1,6),(65709,1,7),(65488,1,8),(66119,1,9),(64796,1,10),(64747,1,11),(65189,1,12),(32708,2,2),(66084,2,3),(66370,2,4),(65616,2,5),(65499,2,6),(65537,2,7),(65735,2,8),(65376,2,9),(66036,2,10),(66025,2,11),(65926,2,12),(32391,3,3),(65252,3,4),(66260,3,5),(65330,3,6),(66709,3,7),(66197,3,8),(67170,3,9),(65403,3,10),(65260,3,11),(66296,3,12),(32437,4,4),(65483,4,5),(65281,4,6),(65781,4,7),(65486,4,8),(65846,4,9),(65460,4,10),(65339,4,11),(65809,4,12),(32895,5,5),(65543,5,6),(65877,5,7),(65943,5,8),(65674,5,9),(66272,5,10),(66247,5,11),(66334,5,12),(31658,6,6),(66600,6,7),(66059,6,8),(66604,6,9),(66233,6,10),(65916,6,11),(67858,6,12),(3762,6,47),(0x15225e,6,53),(32718,7,7),(65858,7,8),(65199,7,9),(66221,7,10),(66336,7,11),(65533,7,12),(32966,8,8),(65705,8,9),(66076,8,10),(66137,8,11),(65926,8,12),(32353,9,9),(66505,9,10),(66696,9,11),(65641,9,12),(0xf91af,9,58),(32772,10,10),(65571,10,11),(65669,10,12),(32746,11,11),(65882,11,12),(32281,12,12),(0x4df3c,12,43),(0x10119e,12,48),(0x374847,12,52),(0x3ef5c4,12,53),(0x223663,12,57),(14921,14,24),(0x1ac3e,14,29),(92050,14,32),(1000,14,43),(0x6c9c4,14,47),(0x6f211,14,51),(0x559d1,14,56),(27034,14,57),(90608,17,53),(0x1e00e,20,53),(0x475af,20,58),(31667,21,58),(0x2957f,23,58),(25022,24,50),(0x6fd01,25,58),(0x27686,26,58),(14639,29,31),(0x63212,29,45),(57735,29,53),(0x5bd57,29,58),(0x91334,31,36),(0x3cadd,31,47),(0x2ca15,31,56),(32134,31,57),(4565,32,40),(1973,32,43),(0xa2b4c,32,45),(0x1a9f1,32,51),(52896,33,58),(0x705247,35,36),(61761,35,43),(40484,35,54),(0x554d8,35,56),(0x2d54aa,36,45),(0x1a6da1,36,47),(0x30dcf,36,49),(0x13c626,36,57),(0xafd4d,37,47),(0x66c73,37,51),(45,38,38),(2049,38,43),(10161,38,48),(19235,38,57),(56970,38,58),(0x78938,39,45),(256,40,43),(28366,42,51),(37263,42,54),(20311,43,50),(53560,43,57),(0x1590ee,45,47),(0x7c508,45,51),(0xdcf5a,47,47),(0x18464d,47,52),(0x14339b,47,53),(0x21a095,47,58),(0x28d39,48,52),(0x85eca,49,53),(0xefa23,51,57),(0x721f8,52,52),(0x1983c,52,53),(0x152f71,52,54),(0xefe79,52,57),(0xafb73,53,57),(0x31d7c,54,57),(0xf181e,56,58),(0x5a143,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(78583,![1,3,-2,0,-4,0,1,-4,4,4,3,-3,0]),(643,![17,20,-14,17,0,-17,-40,-5,-4,-18,21,18,33]),(560,![8,21,-4,33,7,-2,40,-22,-6,-33,10,16,-25])]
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
theorem conclusion : AffineWireTree.Solves t4701 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4701

namespace W113Vega13.C08.N4702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x31a99,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x26d7b,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,47240,0x101201010011,[.raw 2 0x377ddf5 27 0x53a1e381435192d0221021f0c1d021b0219041806134617013402]⟩,⟨2,11800,0x2010110101100,[.raw 2 0x3dd775f 6 0x13402013202]⟩,⟨2,0x251dd,0x1010110201100,[.raw 2 0x1dd7f5f 21 0x134021e3805351930052d012a46230c1d0a193c11]⟩,⟨2,13657,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,53679,0x101021010011,[.raw 2 0x377ddf5 17 0x13a01380133012d02230207020d013402]⟩,⟨2,77391,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,0x19530,0x1001020111001,[.raw 2 0x1f7f57d 14 0x13901340133022308013a020604]⟩,⟨2,14895,0x1011011000211,[.raw 2 0x1d75ff5 10 0x12f020c020606013002]⟩,⟨2,30991,0x110120001110,[.raw 2 0x35dff57 16 0x13a013801340601340133012d022308]⟩,⟨2,0x203e9,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4702.length) := [(4018,0,0),(7068,0,1),(7207,0,2),(7716,0,3),(9554,0,4),(8646,0,5),(7998,0,6),(7209,0,7),(7418,0,8),(7367,0,9),(6933,0,10),(7977,0,11),(8111,0,12),(3861,1,1),(7633,1,2),(8096,1,3),(8126,1,4),(9044,1,5),(8238,1,6),(7533,1,7),(8070,1,8),(7997,1,9),(7157,1,10),(7799,1,11),(8089,1,12),(4153,2,2),(8069,2,3),(8183,2,4),(7849,2,5),(7906,2,6),(7670,2,7),(7608,2,8),(7647,2,9),(7626,2,10),(8758,2,11),(8788,2,12),(3946,3,3),(7604,3,4),(7868,3,5),(7899,3,6),(7999,3,7),(7937,3,8),(7996,3,9),(7973,3,10),(7915,3,11),(7915,3,12),(32,3,40),(34612,3,43),(4058,4,4),(6538,4,5),(7284,4,6),(7981,4,7),(7733,4,8),(7670,4,9),(8485,4,10),(7547,4,11),(7317,4,12),(4109,5,5),(7833,5,6),(8215,5,7),(8854,5,8),(8809,5,9),(8165,5,10),(6105,5,11),(6325,5,12),(3973,6,6),(8182,6,7),(8149,6,8),(8146,6,9),(8275,6,10),(7529,6,11),(7490,6,12),(0x6041d,6,29),(0x183cf8,6,51),(0x5de57,6,53),(0x5da0c,6,58),(4004,7,7),(7797,7,8),(7834,7,9),(7902,7,10),(8446,7,11),(8376,7,12),(4096,8,8),(8185,8,9),(7448,8,10),(7376,8,11),(7613,8,12),(4085,9,9),(7481,9,10),(7507,9,11),(7782,9,12),(3908,10,10),(9030,10,11),(8814,10,12),(4644,11,11),(8828,11,12),(4280,12,12),(79934,12,43),(0x2c8f57,12,51),(0xe3708,12,57),(25694,13,43),(0x1dc76,13,54),(37228,14,58),(94883,18,53),(0x21d02,18,54),(9158,20,43),(0x3a406,20,49),(62365,20,53),(6409,24,43),(12730,25,47),(0x32e80,25,52),(0x1cf8f,26,52),(0x29b77,26,54),(0x29361,27,54),(0x43d30,29,45),(0x38db8,29,49),(64198,29,53),(0x6058b,31,54),(0x66352,31,58),(0xaa1c6,32,35),(0x93feb,32,36),(1211,32,40),(14765,32,43),(67095,32,51),(0x43b401,35,36),(24929,35,43),(0x1717bb,35,47),(0x630382,35,51),(0xc12d5,35,56),(0xe34d9,35,57),(0x97811,35,58),(0x64050,36,36),(36999,36,40),(0x50d41,36,44),(0x4c082f,36,50),(0x1fd8cb,36,57),(0x7c4da,36,58),(790,38,51),(33942,38,57),(17506,40,47),(65697,40,56),(2392,40,58),(225,43,43),(6831,43,44),(21562,43,50),(98334,43,57),(14246,43,58),(7589,44,51),(0x179908,44,56),(0x6d1e1,44,57),(0x153723,45,51),(11756,46,51),(0x2c7cf0,47,50),(0x6dce2,48,56),(0xcbd35,49,50),(0x9cebf,49,51),(76447,49,53),(0x153f7f,50,53),(0x419251,50,56),(0xdf6d6,51,57),(83330,52,53),(0xccffb,52,56),(0x3ac8b,53,57),(0x2c5ec,54,56),(0x6e068,54,57),(0x99987,56,58),(0xa7e4e,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(512,![9,6,-29,0,-14,26,14,8,20,14,7,-36,-40]),(661,![0,18,-1,0,-6,35,-2,-14,16,16,-30,-40,-20]),(2509,![40,25,11,-2,-36,-38,-11,19,14,14,35,-23,-31])]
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
theorem conclusion : AffineWireTree.Solves t4702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4702

namespace W113Vega13.C08.N4705
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4705
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4705.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 38 → CachedRows.Data := ![⟨2,0x1d23e676dce5e2e1e18,0x1100100110200,[.raw 2 0x17df5ff 31 0x1380132013006643a37366e2f052c022b0221141f02172a0e039a0301a015]⟩,⟨2,0x983b49aef149aeb378,0x1100100111200,[.raw 2 0x17df57f 28 0x130020c04643a37366e2f052c022b0221141f02172a0e5a0301a015]⟩,⟨2,0x444992e2241adcdf566,0x100100111200,[.raw 2 0x37df57f 30 0x13002373a193605340533322f012b02210a1f0216180e01960c32035519]⟩,⟨2,0x166dff84ccdbd80ba52,0x1201110000,[.raw 2 0x3f7d5ff 23 0x13a020f2f142d012b081f02141010020e460c28032813]⟩,⟨2,0x2b69998e52fd1f5cfe,0x2101110000,[.raw 2 0x3fdd5ff 12 0x13a02012f020c020b020308]⟩,⟨2,0x5271eebd0ce4a91a44,0x2101111000,[.raw 2 0x3fdd57f 12 0x13a020304012f020c020b06]⟩,⟨2,0x26e45810ea383377550,0x1101210000,[.raw 2 0x3f5ddff 36 0x13a024b36019632019630152b0628058a236e1f018c16321202a21001820e640306a019]⟩,⟨2,0x1dae302a2e640e12f36,0x1101211000,[.raw 2 0x3f5dd7f 33 0x13a020304492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0x55aff202e2786f843e,0x2010110100100,[.raw 2 0x3dd77df 8 0x138020132020304]⟩,⟨2,0x1176d872f598ce9baa2,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x29fdcf5a1cea048adc,0x12110101100,[.raw 2 0x3dd775f 10 0x134012f012c06013202]⟩,⟨2,0x2eb2def0624b5b0b4a,0x2010110101100,[.raw 2 0x3dd775f 6 0x13402013202]⟩,⟨2,0x1e3c02d38675c895c0,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x26665588527d612080,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xd8220cd17e37ffc704,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013702]⟩,⟨2,0xd261ef0463cc2bd5c4,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,0x1ca150f9215fe74982,0x1102001010011,[.raw 2 0x17fddf5 10 0x132020134012f012c06]⟩,⟨2,0x26244a60f064f341968,0x1101001010012,[.raw 2 0x177ddf7 16 0x132020134012f012d0224022302030c]⟩,⟨2,0x13f54c955da6e97fc6e,0x1110210000111,[.raw 2 0x15f7fd5 29 0xa38053505320f2f142d012b061f021d1010040e320c2817013a020304]⟩,⟨2,0x1c7b14d7aec9c68b444,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xbaaa9c803a3e708aa,0x1001010100210,[.raw 2 0x1f777f7 32 0x1390202933402932d0c2b02260182216e200a1f0a160a126e0e03f40304d817]⟩,⟨2,0x4054faa8423aa9c8d8,0x1001010200110,[.raw 2 0x1f77fd7 28 0x139021934322e012b012801962464230a200a1f141c0a1232037d17]⟩,⟨2,0x3a67eb71291d2a905a,0x1001010100120,[.raw 2 0x1f777df 10 0x13902012e0224020306]⟩,⟨2,0xeaecdd5d3fc3dde10c,0x1001010101120,[.raw 2 0x1f7775f 10 0x139020304012e022404]⟩,⟨2,0x720f49624a9bcb12f0,0x10110101102,[.raw 2 0x3dd775f 16 0x134012f012d0224022302030c013202]⟩,⟨2,0x730d1b60edc26ee2b6,0x1002010101110,[.raw 2 0x1ff7757 12 0x1390203040134012e012d06]⟩,⟨2,0x24c06e334f6ce4c0e46,0x1112010000111,[.raw 2 0x15f7fd5 12 0x12f020c020b06013a020304]⟩,⟨2,0x161ca56577fbe36bc4e,0x110210000111,[.raw 2 0x35f7fd5 14 0x12f0224020b06013a020c020306]⟩,⟨2,0x3bbb6e0b50eb616eae2,0x101201010001,[.raw 2 0x377ddfd 30 0x12d0203903619351934102b012905bc2414210a1702c01401aa1009c915]⟩,⟨2,0x387027a3070d9db9e4,0x110101010021,[.raw 2 0x35dddfd 10 0x12e0224040139020304]⟩,⟨2,0xc8279f7ffe33873868,0x1012010001111,[.raw 2 0x1df7f55 12 0x12f020c020306013a020b04]⟩,⟨2,0x13ccb30ae653a43e5d6,0x1001011020011,[.raw 2 0x1f75ff5 10 0x1330201340130012e06]⟩,⟨2,0x3539f1dccd0d30cdda,0x1000110120100,[.raw 2 0x1fd77df 13 0x1935012b01261907012e020304]⟩,⟨2,0x15d77e0cc3fc738ffe2,0x1000110121100,[.raw 2 0x1fd775f 10 0x1340133013006012e02]⟩,⟨2,0xda860519c4eccfce6c,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013702]⟩,⟨2,0x7a14be33163036f53a,0x110120101100,[.raw 2 0x35df75f 6 0x13702013302]⟩,⟨2,0x664f10000eeb7eea7c,0x101001110002,[.raw 2 0x377d5ff 14 0x12d022304012f0224020c020308]⟩,⟨2,0xa2d35bd66696827e68,0x1101001110002,[.raw 2 0x177d5ff 14 0x12d0223020c06012f0224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4705.length) := [(0x365a094dd437429f634,3,40),(0x5f80ab0644db9bc757c,13,14),(0x12b54a4ba653b93592,13,40),(0xa52af67c03606ee78a,13,43),(0x300302c3ea6a3d4988c,14,31),(0x67144b2d24df2562f8,14,43),(0xa777ab3114bc9518814,16,16),(0x2b782c2604e43bb335c,16,31),(0x277c0ab7b2d1c7c9978,16,43),(0x2ad4763de7c262f30e2,16,56),(0xb75091247c714ba5d8,18,43),(0x396a4a3c1f8b44e7ed2,18,51),(0x112b2375c7c7cbd0446,19,58),(0x42950b714eb91ea9540,20,54),(0x598ede7d7e843829be2,20,56),(0x36d63149858ca83e2e6,21,47),(0x16f750e4d96ae85cc54,22,22),(0x13a97ceec90a3541c90,22,57),(0x8bfabcb2ac5985bc102,23,58),(0x5d38f6ba88193cf62c,24,43),(0x9313b1f8dd04e2dab4,24,53),(0x1321f636fe51d48c2cc0,24,54),(0x2b178bf2cc2cb637580,25,47),(0x2051d43f5dec42998a,26,43),(0x464dee3c6c9c5842688,26,57),(0x618ced52e88db25e08,27,43),(0x919e9077b0f83088c4,28,58),(0x3a23297956e32cbcd0c,29,32),(0x1f556daa05374ac0c20,29,58),(0x4017cfc750bf52c7410,30,31),(0x725bc9dceff7409294,31,31),(0xb163bfcd78f516aefc,31,32),(0x942a3d4956839d8ef0,31,33),(0x18e7a7de499259d97c,31,42),(0x1c24c161af8729d542,31,43),(0x3c1a651277e2f3cf32,33,45),(0xbb282e0fffd13067de,36,38),(0x229e12c1c41ec3620da,38,48),(0x838e893cc9a59fc5f8,38,52),(0x95d36ca9cd3709e91,38,53),(0x11afd8428944a98c5e,38,58),(0x365748a4cccc76ab6,40,40),(0x15cc5bc8749d8b638c,40,43),(0x1699280795e620078fc,40,47),(0x1ab7fd1892cc598138,40,51),(0xa8d8aa4d0224627fd8,40,54),(0x9639fa42cd150c96b4,40,58),(0x4f4f0c550c1e2f5dd2,41,58),(0x53519697a0bc8f9dcf,42,47),(0x20a484302e9e1b7268,42,57),(0x17077e0c6ec3766a9e,43,43),(0x2dd01a32eed09262e2,43,45),(0x1e86887a90a1f0d6dc9,43,48),(0xba072b46af2699c538f,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4705 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4705

namespace W113Vega13.C08.N4707
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4707
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4707.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x196253cb9d0720d72d0c80,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013702]⟩,⟨2,0x1f0df5f85e9b0f93a0921a0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xb5394653f15a615ae5929c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,0x11c02d5cc9b938906ef8d16,0x1001010101120,[.raw 2 0x1f7775f 10 0x139020304012e022404]⟩,⟨2,0x42a081b42689c38356b6ec,0x1002010100110,[.raw 2 0x1ff77d7 12 0x139020134012e012d020308]⟩,⟨2,0x84f6461258c803ca2c5016,0x1001010100210,[.raw 2 0x1f777f7 32 0x13902029334192f01fa2d0c2b02280182216e200a1f14116e0e03f40304d817]⟩,⟨2,0xe1aaf336734359cf4b1f7c,0x1010210100100,[.raw 2 0x1df77df 26 0x1380219391e351e321e2d1e2c012b0c1f181d021a01e6035a15]⟩,⟨2,0x52731eea87fde406ed8bba,0x1020110100100,[.raw 2 0x1fd77df 8 0x13802012e020304]⟩,⟨2,0x88992fa6091e6351d70270,0x1020110101100,[.raw 2 0x1fd775f 6 0x13402012e02]⟩,⟨2,0x15edf383cd177de0acf9960,0x1110010001112,[.raw 2 0x15f7f57 10 0x13a02013b012d012706]⟩,⟨2,0xda28552625197ebc136f26,0x101201010011,[.raw 2 0x377ddf5 25 0x19391e351e321e2d1e2c012b0c1f181d021a32035a15013402]⟩,⟨2,0x31901ea00c252695a29d48,0x101201011011,[.raw 2 0x377dd75 26 0x19391e351e321e2d1e2c012b0c1f181d021a01e6035a15013802]⟩,⟨2,0x59ec8b424e11d2c3d62892,0x1001011020011,[.raw 2 0x1f75ff5 10 0x1330201340130012e06]⟩,⟨2,0x2ffdabf38239ecbde07756,0x1000110120100,[.raw 2 0x1fd77df 13 0x1935012b01261907012e020304]⟩,⟨2,0xb2ea5bf33c72a5d3ddcaf6,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0xd1a1c17131892808998a2c,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013702]⟩,⟨2,0x30ca0348a1236c75832b50,0x110101011021,[.raw 2 0x35ddd7d 10 0x12e0224020306013902]⟩,⟨2,0x4337088ede5f81593f1a36,0x112101011001,[.raw 2 0x35ddd7d 12 0x134012e012d020308013902]⟩,⟨2,0x170ac81d48d5d50466354c,0x110101211001,[.raw 2 0x35ddd7d 32 0x193a1936022b022801c82401962314200a1f141d281c0a12320301c819013902]⟩,⟨2,0x148f16257b97038e5fbed10,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x13b020537192f192c012b0c1e021d021a16103c11]⟩,⟨2,0x647e5d00581b2f4f30c5c8,0x1001001211001,[.raw 2 0x1f7dd7d 12 0x13b02030401370135012e06]⟩,⟨2,0xd60ba80decab14e972b2c,0x110101010201,[.raw 2 0x35dddfd 26 0x1963801962d072b012a012646213c203c0e02c5110139020304]⟩,⟨2,0xab0038ec048c9d6331819a,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x6d3973d2a533237ef6ad9e,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0x40c7a8ca62bbdcc93a461c,0x1001001111002,[.raw 2 0x1f7d57f 21 0x13b020304013a01370135012f012e012d0224020f]⟩,⟨2,0x33da98f0982fded46ff6d6,0x110110001112,[.raw 2 0x35d7f57 23 0x53a142f142d052c012b0a1f021410101e032d13013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4707.length) := [(0x3b89f87726c6f4aa30802e,3,38),(0x13896c2370972a7622434b2,3,40),(0x10decc96d6dd5f7d4cd014e,6,43),(0x85934970dd5a5a06e637da,12,43),(0x657ca028b08937519871e2,13,51),(0x4e86e199623cf5e25a0ec0,14,31),(0x2da3528b819a739462c5f82,14,47),(0x7b7ab551ead096930db9ec,14,51),(0x54f3a65ed1b0da8a1ff0876,14,54),(0x8fd7fe1ab1d159962aa94c,16,53),(0x4ff854d290082064f42d88,17,50),(0x131f8170e2c3ce2a16b32c0,17,53),(0x1ac2716a0ae69ab37f059ac,17,58),(0x95d75858962d12be4b9ee0,19,57),(0x132cda2d4b9360ddc322074,20,49),(0x6dff6ec350cdbc168bc1b8,22,51),(0x318528711bf5964a8bc2006,24,50),(0x1a8222263234ce2fdd92654,24,58),(0x4f173ed1594e50f8fa89762,24,59),(0x5d2c131a4226649835f5f90,25,45),(0x122eb2a8e35eb9911ff68e0,25,51),(0x8381dbb130be6792df61c1e,25,59),(0xbcc009db5bdde3417ff236,26,51),(0x1a32c0db2bc59937e40e3e6,26,57),(0x31a4de4e7fee22cdbef2b3c,27,51),(0x10cb5bdad5a25c270303078,27,54),(0xf1f9d79004eee7ff8758,29,29),(0xa4e27dd2c942bf0bbd23106,29,45),(0x6d569d1fe791a50f5d8f0f0,29,47),(0x2a75eb2db75ef53648783a0,29,59),(0x5d40edd88463cd0857482,30,59),(0x23227378fac7fd5708f9118,31,32),(0x15f02ee871a09de68ebe63a,31,47),(0x61cc40d1132df5836a49c0,31,50),(0x30df3792a5479e31eb53a2,31,54),(0x5ec53ff2f02e5f82f564fc6,32,45),(0x6d329267a8b3f1891386ce8,33,50),(0x30df25b98aa22e18d554e,38,38),(0xd16e56b9d30a8b9091703,38,43),(0x78e9e0f298ff65ff6df568,38,48),(0x3308ce394fe6c0680f0f4e,38,51),(0x507695a76b8976f18d2a50,38,54),(0x1f51649ba79b164af25b980,39,59),(0x12b55fda485fd13287d699,40,44),(0x430314abe89a67c070100a,40,47),(0x18ce56861fd179f77f45fb,40,54),(0x5cf4a959bdef96d84dc8fa,41,45),(0x2e36b0c72ec24c257fbdfb,42,57),(0x6ae593f813f42a0313d181,43,45),(0x1f62d30369f1ef1693892e,43,48),(0x56c1792286fd37548706e,43,50),(0x1c531940ac6603183540e3,43,56),(0x168b8bbe53d364a9d93f494,43,58),(0xa65d6e79c3e90475773630,43,59),(0x57fa76b8f4137d37825092c,44,54),(0xe8239ddd9ca9de330f43d7,45,54),(0x3fcbc4ea07cebedcaaeffa7,47,51),(0x997c5be933305aa6b96484c,47,54),(0x8f0951f38fbac196f9583c,48,48),(0x462f0e500fdbda2cf1a3fbd,48,58),(0x794fbee9ee06e5118ade34,49,52),(0x25723e3be8e5714b19f8551,49,53),(0x33d2b14b78ae9ec593b19f5,52,52),(0x5f4fc7b0b262ac1fe9fa3e7,53,58),(0x5eab4ff6f71fff35dfd6eee,56,56),(0x2deca54cc147b78fe34963e,58,58)]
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
theorem conclusion : AffineWireTree.Solves t4707 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4707

namespace W113Vega13.C08.N4708
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4708
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4708.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,43363,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013702]⟩,⟨2,39952,0x1201001011011,[.raw 2 0x1f7dd75 14 0x132020304013b0138012d022308]⟩,⟨2,0x1bc9c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,8121,0x1002010100110,[.raw 2 0x1ff77d7 12 0x139020134012e012d020308]⟩,⟨2,39366,0x1002010101110,[.raw 2 0x1ff7757 12 0x1390203040134012e012d06]⟩,⟨2,16616,0x1001010100120,[.raw 2 0x1f777df 10 0x13902012e0224020306]⟩,⟨2,16235,0x1001010101120,[.raw 2 0x1f7775f 10 0x139020304012e022404]⟩,⟨2,24229,0x2010110100100,[.raw 2 0x3dd77df 8 0x138020132020304]⟩,⟨2,8543,0x2010110101100,[.raw 2 0x3dd775f 6 0x13402013202]⟩,⟨2,51225,0x1020110100100,[.raw 2 0x1fd77df 8 0x13802012e020304]⟩,⟨2,48728,0x1020110101100,[.raw 2 0x1fd775f 6 0x13402012e02]⟩,⟨2,8847,0x1010210100100,[.raw 2 0x1df77df 26 0x1380219391e351e321e2d1e2c012b0c1f181d021a01e6035a15]⟩,⟨2,35523,0x101201010011,[.raw 2 0x377ddf5 25 0x19391e351e321e2d1e2c012b0c1f181d021a32035a15013402]⟩,⟨2,0x25f38,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,27927,0x110101011021,[.raw 2 0x35ddd7d 10 0x12e0224020306013902]⟩,⟨2,0x1dcc0,0x1001020110001,[.raw 2 0x1f7f5fd 13 0x1939012b01281907013b020604]⟩,⟨2,0x2e0d8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,43502,0x110120001110,[.raw 2 0x35dff57 13 0x13b021939012b012832061909]⟩,⟨2,7875,0x1001021110001,[.raw 2 0x1f7d5fd 13 0x1939012b012832061909013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4708.length) := [(2639,0,0),(4081,0,1),(4656,0,2),(5677,0,3),(5690,0,4),(5645,0,5),(5822,0,6),(5986,0,7),(5536,0,8),(6290,0,9),(6482,0,10),(4793,0,11),(5405,0,12),(2804,1,1),(5067,1,2),(5578,1,3),(4603,1,4),(6264,1,5),(6171,1,6),(6017,1,7),(5763,1,8),(6669,1,9),(5393,1,10),(4186,1,11),(5186,1,12),(2602,2,2),(5407,2,3),(5528,2,4),(5811,2,5),(5722,2,6),(6110,2,7),(4948,2,8),(6044,2,9),(5334,2,10),(4735,2,11),(5095,2,12),(2637,3,3),(5551,3,4),(5282,3,5),(5261,3,6),(5269,3,7),(5236,3,8),(5234,3,9),(5259,3,10),(5258,3,11),(5286,3,12),(0x42054,3,16),(0xcdc0d,3,55),(2807,4,4),(5053,4,5),(5098,4,6),(5342,4,7),(5579,4,8),(4621,4,9),(5768,4,10),(6931,4,11),(5569,4,12),(2601,5,5),(5114,5,6),(4716,5,7),(5780,5,8),(4675,5,9),(4814,5,10),(6039,5,11),(5563,5,12),(2568,6,6),(4770,6,7),(5671,6,8),(4904,6,9),(5046,6,10),(5735,6,11),(5663,6,12),(12068,6,40),(0x14e21a,6,59),(2418,7,7),(5135,7,8),(4338,7,9),(5168,7,10),(6519,7,11),(5751,7,12),(2865,8,8),(5840,8,9),(4771,8,10),(4338,8,11),(5222,8,12),(2220,9,9),(5490,9,10),(6237,9,11),(5527,9,12),(3095,10,10),(4675,10,11),(5621,10,12),(10721,10,43),(2104,11,11),(4974,11,12),(1912,12,12),(42044,12,43),(0x83897,12,47),(0x41d29,14,36),(0x8ae06,14,54),(0x3c884,16,52),(0xace8f,18,51),(7518,21,56),(0x3dcdd,22,51),(0x50a37,24,35),(0x2c86d,24,52),(38576,25,56),(18647,26,56),(0x3a1c0,27,52),(79592,29,31),(0x79d88,29,45),(41845,31,54),(0x65293,32,35),(28896,32,36),(4781,32,40),(5629,32,43),(0x3ab6c,32,50),(0x45a8c,32,53),(0x1b9c6,33,56),(0x1d1fec,35,36),(5837,35,43),(0x210d5e,35,51),(0x5e291,35,59),(0xddfc0,36,47),(0x55405,36,57),(2508,38,43),(3976,38,53),(328,38,57),(1751,40,43),(5689,40,45),(2419,40,47),(1239,43,43),(289,43,44),(21106,43,48),(97396,43,50),(2840,43,56),(25144,43,59),(0x6e47a,44,49),(0x28612,44,57),(0x164bc9,45,50),(0x6cd62,45,51),(0xac1a6,45,54),(0x14515f,45,59),(0x136030,47,47),(0x1110a9,47,50),(0x8a6a3,47,54),(0x11668e,47,56),(0x1c741,47,58),(0xbfcbc,48,52),(0x4ceb0,49,50),(0x1c88f,49,54),(0x1db734,50,57),(0x1817b5,50,59),(0x23931,51,57),(0x35789,52,53),(0x7f8bf,53,56),(0x4e790,54,57),(0x2f3b4,54,58),(0xddf1b,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(458,![26,23,-14,0,-23,-2,7,-25,29,19,23,-40,0]),(438,![14,28,23,0,-25,-19,-15,-24,12,-31,3,40,15]),(673,![25,-15,3,0,9,-22,-12,7,-27,-2,40,-2,1]),(4517,![6,0,-1,0,14,-2,-6,-7,-5,6,-13,-9,40])]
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
theorem conclusion : AffineWireTree.Solves t4708 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4708

namespace W113Vega13.C08.N4710
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4710
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4710.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,45473,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013702]⟩,⟨2,0x2dfb0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,76043,0x1001010100112,[.raw 2 0x1f777d7 33 0x3c23503c23203c23103c22f0c2b072a0784233c1f0a1a3c163c12079d17013902]⟩,⟨2,0x42649,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x1d33d,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,7698,0x110101011002,[.raw 2 0x35ddd7f 33 0x1390203c23503c23203c23103c22f0c2b072a0784233c1f0a1a3c163c12079d17]⟩,⟨2,0x42069,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,19446,0x100101111200,[.raw 2 0x37dd57f 10 0x130020604012f020c04]⟩,⟨2,1005,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4710.length) := [(4989,0,0),(9401,0,1),(9195,0,2),(9237,0,3),(8000,0,4),(9083,0,5),(9394,0,6),(9686,0,7),(9706,0,8),(9613,0,9),(9574,0,10),(9457,0,11),(9198,0,12),(4066,1,1),(9694,1,2),(9250,1,3),(10141,1,4),(9576,1,5),(9601,1,6),(8987,1,7),(8725,1,8),(8740,1,9),(8467,1,10),(9452,1,11),(10181,1,12),(4041,2,2),(9253,2,3),(9083,2,4),(10108,2,5),(9687,2,6),(8545,2,7),(10005,2,8),(9942,2,9),(9613,2,10),(8044,2,11),(8849,2,12),(4616,3,3),(9227,3,4),(9235,3,5),(9209,3,6),(9284,3,7),(9229,3,8),(9263,3,9),(9230,3,10),(9248,3,11),(9232,3,12),(0x166a23,3,20),(0x40af1,3,23),(0x13bfc7,3,25),(0x36b62,3,28),(0x4bf80,3,32),(55111,3,38),(0x1ef22b,3,56),(4672,4,4),(8607,4,5),(8654,4,6),(9664,4,7),(9492,4,8),(9315,4,9),(9922,4,10),(9569,4,11),(8330,4,12),(3782,5,5),(8588,5,6),(10711,5,7),(8905,5,8),(8960,5,9),(9613,5,10),(10844,5,11),(8773,5,12),(4470,6,6),(9438,6,7),(9255,6,8),(9327,6,9),(9576,6,10),(9555,6,11),(9188,6,12),(0x469f99,6,35),(15755,6,40),(0x44d33,6,50),(3969,7,7),(9288,7,8),(9369,7,9),(9112,7,10),(7803,7,11),(9562,7,12),(4358,8,8),(8819,8,9),(8744,8,10),(9715,8,11),(9800,8,12),(4478,9,9),(8797,9,10),(9692,9,11),(9827,9,12),(4202,10,10),(9309,10,11),(9836,10,12),(3702,11,11),(9225,11,12),(0x234f0b,11,57),(4309,12,12),(0xb1ba6,12,47),(0x50cb12,12,53),(0x2ec651,12,57),(60608,14,47),(0x30af0,14,57),(12227,16,43),(70319,16,53),(0x918d3,16,54),(0x4c9ba,16,58),(0xa6a19,18,58),(80127,20,53),(0x3d3a2,22,54),(0x2628a,22,56),(0x612ba,22,58),(64099,26,58),(0x2f5b0,27,58),(16341,29,43),(0x2e7da,29,58),(0x4a6a3,30,45),(54931,31,31),(0x1d13a,31,58),(11487,32,40),(0x33a42,32,53),(0x39dd9,34,54),(0x79679,34,58),(0x404ad,35,45),(0x5c233,35,49),(0x8bd60,35,53),(0x5e076,35,56),(0x2c94a,35,57),(23369,36,38),(0x45b18,36,48),(0x3c338,36,50),(96829,36,56),(31998,37,43),(0x5634b,37,45),(33083,38,53),(15410,40,45),(26905,40,51),(25668,40,57),(2739,42,54),(23773,43,50),(25235,43,58),(0x7ce96,44,45),(0x18659a,44,53),(0x13d231,45,54),(0xe5fae,45,58),(0x1b19e,47,47),(0x17d6b4,47,50),(0x1bb8db,47,54),(0x340348,47,56),(0xff759,48,57),(0x1332ab,48,58),(0xbf50b,49,50),(0x108b18,50,51),(0xae0bb,50,52),(10768,50,54),(0x19c024,53,56),(0x559f8,55,57),(0x34779,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(34417,![1,2,-3,0,-2,2,0,-2,3,3,2,-4,-1]),(26,![13,22,-33,0,-24,23,3,-24,25,25,22,-40,-14]),(21186,![1,1,3,0,-2,-3,0,-4,1,1,1,1,4]),(88,![15,12,30,0,-21,-35,-1,-35,11,11,12,7,40]),(563,![15,-24,3,1,28,37,8,-40,-14,-14,-23,-23,29]),(65141,![2,-1,1,2,0,0,-4,0,-1,-1,1,-1,-1]),(217,![40,2,-8,0,-35,13,2,-12,10,10,8,-12,7]),(1679,![9,40,23,0,-22,-36,-14,3,-6,-6,8,21,-28]),(2056,![21,14,-13,-1,-40,-6,12,8,23,29,18,-17,-16]),(284,![19,1,36,1,-23,-40,-33,-16,-7,-4,28,21,29]),(78034,![0,4,1,-2,-1,-2,4,-1,0,-1,-2,3,0])]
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
theorem conclusion : AffineWireTree.Solves t4710 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4710

namespace W113Vega13.C08.N4712
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4712.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x2508121a9c74500e6c8950,0x100100111200,[.raw 2 0x37df57f 27 0x13002283b053814360535232f012b0a24041f021d160e0a0c3c17]⟩,⟨2,0x303c8d5b489a5016b1f50,0x100100121100,[.raw 2 0x37df75f 38 0x1300203c23b02933901e13803f43604a63303c22f162b02266e1d141501821403900d0c8e19]⟩,⟨2,0x2d52dd8fbb6f758c63438,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,0x1598ab4a64daf2d5edb4c0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x103d1e8e7da4902742918,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013402]⟩,⟨2,0x36d92be33488b0d2eeea8,0x2101001011011,[.raw 2 0x377dd75 8 0x132020304013802]⟩,⟨2,0xfcbb00605b24757e9a948,0x1101001210001,[.raw 2 0x177ddfd 21 0x193a19384b321931192d012b012864234b11012702]⟩,⟨2,0x497837207f7b0681de1e8,0x110101011002,[.raw 2 0x35ddd7f 33 0x1390203c23503c23203c23103c22f0c2b072a0784233c1f0a1a3c163c12079d17]⟩,⟨2,0x54e9ddf991ad271b2bb0,0x1000110120100,[.raw 2 0x1fd77df 13 0x1935012b01261907012e020304]⟩,⟨2,0x339de884b8b2fcee9e670,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0xabc982656c11df3115928,0x210110101100,[.raw 2 0x3dd775f 6 0x13702013202]⟩,⟨2,0x7830a19162ea7a2955ab0,0x1001210100110,[.raw 2 0x1f777d7 23 0x538413523320531232f232c012a0a180c145f13013902]⟩,⟨2,0x3320b24f9cfc98c54ae78,0x1010210100100,[.raw 2 0x1df77df 26 0x1380237353732192f1e2d372c012b0c1f181d021a0298037315]⟩,⟨2,0xb14effecb5903a13038d8,0x101201010001,[.raw 2 0x377ddfd 31 0x12d02193b01fa36193519340b2b01290390240a210a1f01c8146e10068717]⟩,⟨2,0x125658e91697218f23588,0x12110101100,[.raw 2 0x3dd775f 10 0x134012f012c06013202]⟩,⟨2,0x3c63caffe3fc4156d7608,0x1001101211000,[.raw 2 0x1f5dd7f 12 0x13b02012f02240223020b08]⟩,⟨2,0xe62ebbf01893287bd6630,0x1002101111000,[.raw 2 0x1fdd57f 8 0x13b02012f020b04]⟩,⟨2,0x1092b17de2fb377b778b58,0x110210000111,[.raw 2 0x35f7fd5 10 0x12f0224020b06013b02]⟩,⟨2,0x1e0931433b86382370b8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩,⟨2,0x670b04095a8c5e3adb980,0x102101111000,[.raw 2 0x37dd57f 8 0x12c02012f020c04]⟩,⟨2,0xd0c20818d0d04084b52d8,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13302013702]⟩,⟨2,0x1820bfa81f8535e805b78,0x1001010210011,[.raw 2 0x1f77df5 8 0x133022204013a02]⟩,⟨2,0x47a420833b1c8a1fc3c18,0x1011011020011,[.raw 2 0x1d75ff5 38 0x3c23b02933901e13803f43604a63303c22f162b02266e1d141501821403900d0c8e19013002]⟩,⟨2,0x244cd7bb8fedee3ea4c50,0x112010000111,[.raw 2 0x35f7fd5 8 0x12f020b04013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4712.length) := [(0x2a657e2b70ae4ee6996640,3,15),(0x92eb88e6829b59ae628770,3,16),(0x53b9ef30e650c676503d8,3,41),(0x806e7a469da8ce13bdce,13,43),(0x193eabe5dd763d52c5ce80,14,51),(0x10ad7a26b80df997cf3b8,15,43),(0xfb4e706ba56b3e6515100,16,16),(0x419a4c457e7954c6e1a70,16,43),(0x276dbb0bb7ffa4b0e84de8,16,52),(0x204b4a6c02daafe4f7aa38,17,48),(0x1a0e14f8387c8c21f564e,18,43),(0x112ab4ce4b6c435d28b678,18,47),(0x1e2e04fb4df31154777e08,20,53),(0x147a2ab259c0b4c770a998,20,59),(0x5c51e741054d47614a0e30,21,47),(0x9f26d6939689e92019eb0,22,53),(0x2c3ea78d0943b02fae7880,23,35),(0x6a0490e476475308a5378,23,47),(0x2f25a3f4f0980dfc4b980,25,25),(0x61f46616cbb78b1df3d0,25,43),(0x289735ce056154d1e34310,25,45),(0x3895a2197747ebd682b620,25,47),(0x2e53683715c99cd6716128,25,53),(0x2a3c53942397cf81429a78,25,58),(0x268825236687a6fd0d708,26,43),(0x37a8aa67e278df9751a378,28,59),(0x118c54332341e41f067a38,29,45),(0x13284bc9479f82cf7d7a60,29,58),(0x85b9a442209ed1ec200f0,30,31),(0x736099ff833e05c8de88,30,43),(0x10648c62049631377c3d8,30,51),(0x9fc4f31507c51776f9160,31,31),(0x4fd3d452daa59f980b88f0,31,35),(0x5550f1eb3037512aa6ed50,31,45),(0x28a8ec5198fe018566a170,31,46),(0x380b154573becf94589b0,31,50),(0x601778a26015beb8aefe00,32,45),(0x28095ddf644e819de3e988,32,48),(0x48093df50348f3a85fdb8,34,52),(0x5291e9f6f663c7678aa18,35,38),(0x71ccaf058ce91d04f0f5c0,35,51),(0x1e0bd39ef2a71bf9582dc,38,48),(0x3592aac5c634b71502774,38,51),(0x1cec89058dfc8c8b4da0,39,53),(0x977ef64297ae0c6b64ad,40,43),(0x3c0803f19b82d8b8e0374,40,47),(0xcbce1b7fb55f7dc1120,40,52),(0x16bfabcaa9d8d474fd300,40,56),(0x2d8074241e9327ad5bc8,41,53),(0xb0b164862215735db28,43,43),(0x2187c834de462ad5b9b48,43,44),(0x55a0a204a0410d49b2aa0,43,48),(0xb26b837f0a7393e456105,43,50),(0x1ad0bc05f8a20cdb7e59c,43,51),(0x83d5deef809cd88276c8fc,44,51),(0x2ff34b5933a8586a300640,44,54),(0xc2f0dc5b8ce4a842a9d60,44,59),(0x1474b217ddf61845122f08,45,45),(0xf7417b9bef61009f76840,45,51),(0x14bf74e4767fd7ba6ae4dc,47,54),(0x3566d2702f4d0598c2b228,47,59),(0x1ddb5835afd01b8a93c2c,48,50),(0xa69d7b22ff204240fd8c0,49,59),(0xb5d5d3b42e0de690717ac0,50,50),(0x11aadc5d2345ed1d7d02bc,51,55),(0x15824476065d7606e265a8,53,53),(0x32936743cfbc4759e0241c,54,55),(0xbe4a81210e1a9235c9ee10,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t4712 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4712

namespace W113Vega13.C08.N4713
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4713
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4713.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x10c8686d123847ca90,0x1020110101100,[.raw 2 0x1fd775f 6 0x13402012e02]⟩,⟨2,0xaa2243fcdb0282178,0x210110101100,[.raw 2 0x3dd775f 6 0x13702013202]⟩,⟨2,0x3eabd2cf2514920ef8,0x2010110101100,[.raw 2 0x3dd775f 6 0x13402013202]⟩,⟨2,0x27d40d85193dc160d0,0x1010210101100,[.raw 2 0x1df775f 25 0x1340237353732192f1e2d372c012b0c1f181d021a32037315]⟩,⟨2,0x1a3a0d8528ef97387c,0x1001010100112,[.raw 2 0x1f777d7 33 0x3c23503c23203c23103c22f0c2b072a0784233c1f0a1a3c163c12079d17013902]⟩,⟨2,0x18316e5496bab38910,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x3f57df58fca07edf6c,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013702]⟩,⟨2,0x2d2098bc615b4cf7c,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,0x23805a300dafaf0ed4,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013402]⟩,⟨2,0x683605b6d2ce539df4,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x3d8126e0ecc9fb1400,0x110201011001,[.raw 2 0x35fdd7d 23 0x139020538413523320531232f232c012a0a180c145f13]⟩,⟨2,0x6aa362d5e2b67b9a0,0x1011011000211,[.raw 2 0x1d75ff5 10 0x12f020c020606013002]⟩,⟨2,0x13c0ea36a858ce1274,0x1001210100110,[.raw 2 0x1f777d7 23 0x538413523320531232f232c012a0a180c145f13013902]⟩,⟨2,0x6066092837b837950,0x1010210101110,[.raw 2 0x1df7757 30 0x3903619351934102b012905bc2414210a1702c01401aa1009c915012d02]⟩,⟨2,0x54e4b89a82aa2db04,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13b020c04012c02]⟩,⟨2,0x4bc7a713b20f0edeb0,0x110020000111,[.raw 2 0x35fffd5 10 0x13b0201340133012c06]⟩,⟨2,0xf9726e4c45026b80,0x210010000111,[.raw 2 0x3df7fd5 8 0x13b02012c020c04]⟩,⟨2,0x31a5fa89b8036cce1c,0x210010001111,[.raw 2 0x3df7f55 12 0x13b02030401380132012c06]⟩,⟨2,0x54bd6ee16f98f3b64,0x1001121110000,[.raw 2 0x1f5d5ff 12 0x1380133012c06013b020304]⟩,⟨2,0x16d58238cea534844,0x1001121111000,[.raw 2 0x1f5d57f 10 0x1340133012c06013b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4713.length) := [(0x2eed408da48bdfd7ab0,3,13),(0x12249d88d57b4440f0,3,15),(0x7bd8196fd323f1d050,3,20),(0xf8849155cfe219340,3,38),(0x459d79581fca1f8ae4,3,41),(0x26fcaed3fc63b4d858,3,43),(0x4cc6aafae51f25dad8,6,44),(0x1bfee3df368980e858,13,45),(0x4a730d7bdd97394b10,19,53),(0x1c557a6ffde3053470,20,20),(0xe7864dcc0ab77de084,20,49),(0x4dba375ffb4e7633e0,20,53),(0x37b63d1adc2f1d04ec,21,53),(0x2dfdde72b66f9b6f20,22,53),(0x125d4cd8e388a30646,22,54),(0x1d7aa97d3945287f02,24,54),(0x39a9e2c19fb94cc620,25,25),(0x32b3a3fcbdf6356264,25,45),(0x3d068bff09213081c8,25,47),(0x4c80a00ba8b8cfec28,25,49),(0x9a9ce7f3291934b41c,25,53),(0xa0bf4e14cd0edc6ec0,25,58),(0x77acf1faee3e16d6c,26,53),(0x27dee389a20a39225c,26,54),(0xb975fdb063d5b2bd1e,27,54),(0x1f0a2bafbdd910cf78c,29,45),(0xdbf4f345c7e0ae4720,29,47),(0x1038bd1bd4497bedac,29,49),(0x5b6788c15af73c076c,29,53),(0xab22c200474d7a0bdc,29,58),(0x2d6d501fe1c5e6300,30,54),(0xe9873834b6f4ce4e4,30,57),(0x54ffa36e4b35b00324,30,58),(0x868c6f2cc5fa18438,32,53),(0x2a84f4770654bd33c88,35,45),(0x5440b33e1ca8717f80c,35,51),(0x9506110464a36cd960,35,57),(0x1f8f0322a012c3b4,38,43),(0x13b1258723e3e0b9e2,38,48),(0x1af5fbeaea735784f6,38,51),(0x3e4c0355380980b3c,38,53),(0x65c646cdfe034fc6c,38,59),(0x6614a80a9cddc15b4a,39,45),(0x1a1a3921ba153843a94,39,57),(0x2a145cc5171d3c706,40,43),(0x1314e06db100fbc74c,40,47),(0x6071b703847605c9e,40,57),(0x921cc27f9b2378c6c,40,58),(0x2505433c33b8f09c,41,53),(0x42abe0508925a7dd2,41,58),(0x5201d6b1a485ddb34,42,54),(0x142742c9381d251e98,43,44),(0x15070068d24ece2c46,43,53),(0x24f0f56bf1710289f72,44,47),(0xbc92f4fbb349fa3678,44,49),(0x186e47a1371f1ce3076,44,54),(0x311b7a57e8d6bf2506,44,57),(0x1b7a3367bd460286d36,44,58),(0xde7d3522ed4f78bfa4,46,49),(0xdf5bfffcfef300abb0,46,53),(0x12bcd6c9037ec261270,47,51),(0x1842ef25c7ab8cb2de9,47,54),(0x36cf85c958ef21a745e,48,48),(0x3a40f9286cf300d212,48,50),(0x1f70664367be0d035b8,48,51),(0x81079627486e8dda72,48,54),(0x975fe9f08211aa50e,48,59),(0x9d97cae3f14e18bced,49,54),(0x2b93a28d945c3fd5736,50,50),(0x1686fe63ffe443585f8,54,55),(0xc496532c80e1181720,56,56),(0x35c43d638d0b598840a,59,59)]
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
theorem conclusion : AffineWireTree.Solves t4713 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4713

namespace W113Vega13.C08.N4715
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4715
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4715.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x4b501,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,77688,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013402]⟩,⟨2,0x20656,0x100100111200,[.raw 2 0x37df57f 12 0x1300201340132012f020608]⟩,⟨2,88683,0x1000110121100,[.raw 2 0x1fd775f 10 0x1340133013006012e02]⟩,⟨2,24141,0x1001011020011,[.raw 2 0x1f75ff5 10 0x1330201340130012e06]⟩,⟨2,30050,0x1020110101100,[.raw 2 0x1fd775f 6 0x13402012e02]⟩,⟨2,75940,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,0x1ace6,0x1001001211001,[.raw 2 0x1f7dd7d 29 0x137021e361e35192f052705250a2428230a200a1e021d0a10080d3719]⟩,⟨2,5987,0x1001210101100,[.raw 2 0x1f7775f 8 0x13102012e022404]⟩,⟨2,27412,0x1011011020011,[.raw 2 0x1d75ff5 10 0x1340133012e06013002]⟩,⟨2,43056,0x1001001111002,[.raw 2 0x1f7d57f 33 0x1370201af36323501af2f072b022a01c8241420281f281e5010280e140d02f719]⟩,⟨2,27269,0x1011010000211,[.raw 2 0x1d77ff5 12 0x1340132012f060130020604]⟩,⟨2,48801,0x1011011000211,[.raw 2 0x1d75ff5 12 0x1340132012f020608013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4715.length) := [(27764,0,0),(57927,0,1),(58713,0,2),(57814,0,3),(56610,0,4),(58053,0,5),(58762,0,6),(57815,0,7),(57703,0,8),(58295,0,9),(57447,0,10),(57578,0,11),(57191,0,12),(29610,1,1),(57666,1,2),(57587,1,3),(56381,1,4),(56530,1,5),(57521,1,6),(58368,1,7),(57124,1,8),(58188,1,9),(58518,1,10),(57321,1,11),(57942,1,12),(28753,2,2),(57336,2,3),(58304,2,4),(56771,2,5),(56892,2,6),(58136,2,7),(56683,2,8),(56976,2,9),(57600,2,10),(57713,2,11),(57724,2,12),(28764,3,3),(57602,3,4),(57596,3,5),(57589,3,6),(57542,3,7),(57561,3,8),(57557,3,9),(57485,3,10),(57520,3,11),(57527,3,12),(0x12d302,3,14),(0x98873,3,31),(0xe9155,3,36),(0x1bd50,3,43),(0x11b091,3,50),(0x19becd,3,51),(0x3ad257,3,52),(0x1c2239,3,53),(29307,4,4),(58064,4,5),(57572,4,6),(57518,4,7),(57349,4,8),(56927,4,9),(56825,4,10),(58006,4,11),(57412,4,12),(29040,5,5),(56842,5,6),(56629,5,7),(58373,5,8),(57130,5,9),(57472,5,10),(57595,5,11),(57879,5,12),(27955,6,6),(57444,6,7),(57796,6,8),(57032,6,9),(58459,6,10),(57698,6,11),(58736,6,12),(50003,6,29),(0x2b3ba5,6,36),(0xf31d0,6,39),(0x2055de,6,46),(0xb26f1,6,53),(29510,7,7),(56163,7,8),(57196,7,9),(57708,7,10),(57997,7,11),(57736,7,12),(29452,8,8),(58080,8,9),(57498,8,10),(57003,8,11),(57261,8,12),(28957,9,9),(58402,9,10),(57201,9,11),(58012,9,12),(0x531de,9,55),(28792,10,10),(57119,10,11),(57032,10,12),(28916,11,11),(57299,11,12),(28317,12,12),(0x24983,12,43),(0x539a35,12,53),(0x122468,12,54),(44961,14,29),(0x33f78,14,32),(0x19e50,14,39),(4456,14,43),(0xab168,14,47),(0x8caea,14,51),(0x227f2,20,54),(0x2f6f7,20,55),(90814,21,55),(0x2a4de,23,55),(0x2549d,24,52),(0x25983,24,54),(45708,24,55),(0x8e186,25,55),(84185,26,55),(59132,29,31),(80204,29,45),(66509,29,53),(0x25793,29,55),(88643,30,51),(0x70006,31,36),(71239,31,47),(6604,32,38),(0x5d265,32,45),(0x2af9e,32,52),(0xb127d,32,54),(48854,33,54),(0x8f72e,33,55),(0x744416,35,36),(20383,35,43),(17217,35,50),(0x3361a1,36,45),(0x26feab,36,47),(0x11b674,36,48),(23936,36,53),(2932,37,43),(0xdf67f,37,47),(0x8d87b,37,51),(2157,38,43),(77800,38,55),(397,40,43),(16455,42,51),(60751,43,50),(32652,43,54),(0x7698d,44,50),(0x2d6ce,44,51),(0xe1090,45,47),(0x86c19,45,53),(0xe15f9,47,47),(0x1cea3f,47,53),(0x4ad70,47,54),(0x2989d9,47,55),(0xa8a1d,48,50),(0x8c658,49,53),(0xa3589,50,51),(0x23f3a0,51,54),(0xfb757,52,53),(0xbae09,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(947,![8,26,-21,0,-37,1,6,-32,40,37,25,-29,2]),(2115,![22,-6,-11,1,3,-15,-40,-3,6,-15,21,7,30]),(27,![3,40,17,-1,-20,-29,4,35,-28,9,16,1,5])]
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
theorem conclusion : AffineWireTree.Solves t4715 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4715

namespace W113Vega13.C08.N4717
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4717
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4717.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1894d,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,58192,0x2010110101100,[.raw 2 0x3dd775f 6 0x13402013202]⟩,⟨2,45022,0x1010210101100,[.raw 2 0x1df775f 25 0x134020538053605350532052d052c0221021f041d02191415]⟩,⟨2,27424,0x1010120101100,[.raw 2 0x1ddf75f 14 0x1340201370133012d022302030a]⟩,⟨2,14681,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x1340219380f351432192d0f2c012b7823061f041e101d02134117]⟩,⟨2,64693,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x1320201370134012d022302030a]⟩,⟨2,4863,0x1201001011011,[.raw 2 0x1f7dd75 14 0x13202030401370134012d022308]⟩,⟨2,2431,0x101001210011,[.raw 2 0x377ddf5 27 0x19380f351432192d0f2c012b7823061f041e101d02134117013402]⟩,⟨2,53800,0x1001010101120,[.raw 2 0x1f7775f 8 0x13802012e022404]⟩,⟨2,27450,0x1002010101110,[.raw 2 0x1ff7757 8 0x13802012d020a04]⟩,⟨2,0x21a66,0x1001020110001,[.raw 2 0x1f7f5fd 16 0x1360134013302230801370206020306]⟩,⟨2,0x34a22,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,0x186bf,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,75118,0x112101010001,[.raw 2 0x35dddfd 8 0x12d020a04013802]⟩,⟨2,72195,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4717.length) := [(6356,0,0),(11296,0,1),(10826,0,2),(12218,0,3),(14523,0,4),(12922,0,5),(11954,0,6),(12355,0,7),(13360,0,8),(14232,0,9),(11348,0,10),(11536,0,11),(11895,0,12),(5782,1,1),(11160,1,2),(12700,1,3),(12927,1,4),(13630,1,5),(12218,1,6),(12733,1,7),(14064,1,8),(14778,1,9),(11702,1,10),(11480,1,11),(11747,1,12),(5764,2,2),(12734,2,3),(13726,2,4),(13497,2,5),(12301,2,6),(13075,2,7),(13462,2,8),(13823,2,9),(11446,2,10),(12362,2,11),(12304,2,12),(6375,3,3),(12226,3,4),(12736,3,5),(12723,3,6),(12730,3,7),(12742,3,8),(12694,3,9),(12727,3,10),(12737,3,11),(12715,3,12),(0x673d2,3,14),(0x42d57,3,15),(0x3ad65,3,16),(0x37643,3,17),(0xaecb1,3,18),(0x1b8ce,3,19),(0x1d218b,3,34),(0x2d0187,3,35),(38912,3,43),(0x1c3209,3,48),(6993,4,4),(11324,4,5),(12697,4,6),(12455,4,7),(10607,4,8),(9869,4,9),(12877,4,10),(13849,4,11),(13277,4,12),(6280,5,5),(13445,5,6),(12960,5,7),(12239,5,8),(11884,5,9),(13386,5,10),(12442,5,11),(12205,5,12),(6303,6,6),(12538,6,7),(13087,6,8),(13279,6,9),(12054,6,10),(12004,6,11),(12132,6,12),(0x3e6db,6,29),(0x4995a,6,50),(0x19c399,6,55),(6125,7,7),(12421,7,8),(12334,7,9),(12391,7,10),(12833,7,11),(13155,7,12),(6275,8,8),(12317,8,9),(13878,8,10),(12536,8,11),(12733,8,12),(6006,9,9),(14508,9,10),(12334,9,11),(12454,9,12),(0x2831b,9,51),(5900,10,10),(12098,10,11),(12635,10,12),(0x2389ff,10,45),(0x2a4a4d,10,54),(6941,11,11),(13463,11,12),(73891,11,51),(6379,12,12),(0x5db0c,12,36),(0x23c12,12,43),(0x12ca9c,12,55),(0x82193,12,56),(16815,13,43),(76142,13,54),(83340,13,56),(37608,14,51),(36416,14,55),(0x3d201,14,56),(26065,15,36),(0xf9c7d,18,51),(0x23bcc,20,36),(0x4df19,21,52),(0x5bacf,22,51),(0x7c5b3,22,52),(4253,23,51),(0x23002,24,36),(75514,24,51),(17252,25,52),(81821,28,51),(26987,29,31),(87498,29,36),(2345,29,43),(0x244aa,29,53),(34572,30,52),(0x262aa,31,52),(0x10be74,32,35),(0x6eb6f,32,36),(14658,32,40),(95093,33,36),(0x2799c,34,52),(0x10ce51,35,47),(0x33049f,35,51),(0x39bd0,35,54),(0xebd41,35,55),(94307,36,38),(0xea0da,36,48),(0xf58fc,36,50),(0x848c2,36,54),(0x5538f,36,55),(0x7b342,39,52),(330,43,43),(2091,43,44),(20466,43,54),(31703,43,55),(0x7b85d,45,50),(0x932b5,45,55),(0x98a09,47,50),(0x4919e,49,50),(0x1cb85,49,51),(0x2cd64,50,55),(0x77a44,51,56),(0x388b3,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(434,![40,39,35,0,-36,-19,9,-10,-23,-37,32,10,10]),(1352,![21,23,-6,0,-40,-15,0,-3,16,22,29,-12,-7]),(796,![4,15,1,-1,-20,25,18,-4,8,16,-6,-40,-28]),(4015,![14,22,4,0,-30,-33,18,27,-3,-9,40,8,-13]),(807,![14,-28,-16,0,18,-8,-23,11,12,-4,10,-7,-40])]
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
theorem conclusion : AffineWireTree.Solves t4717 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4717

namespace W113Vega13.C08.N4718
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t4718
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t4718.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x396e4,0x100100111200,[.raw 2 0x37df57f 10 0x13002012f020c020606]⟩,⟨2,44182,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,31076,0x2101001010011,[.raw 2 0x377ddf5 6 0x13202013402]⟩,⟨2,70462,0x1201001010011,[.raw 2 0x1f7ddf5 14 0x13202013801370131022302030a]⟩,⟨2,18802,0x1201001011011,[.raw 2 0x1f7dd75 14 0x132020304013801370131022308]⟩,⟨2,37647,0x1102001010011,[.raw 2 0x17fddf5 10 0x132020134012f012c06]⟩,⟨2,96423,0x2010110101100,[.raw 2 0x3dd775f 6 0x13402013202]⟩,⟨2,26451,0x1020110101100,[.raw 2 0x1fd775f 6 0x13402012e02]⟩,⟨2,19063,0x110201011001,[.raw 2 0x35fdd7d 23 0x13802030405360f35052f052c021904140211020e1411]⟩,⟨2,20068,0x110101010002,[.raw 2 0x35dddff 27 0x1380228352d322d31232f052c012b50230a1f0c1606126e035517]⟩,⟨2,68208,0x110101011002,[.raw 2 0x35ddd7f 35 0x13802030403c23503c23203c23103c22f0c2b072a0784233c1f0a1a3c163c12079d17]⟩,⟨2,68,0x1001010100112,[.raw 2 0x1f777d7 35 0x3c23503c23203c23103c22f0c2b072a0784233c1f0a1a3c163c12079d170138020304]⟩,⟨2,0x1bad4,0x1001020110001,[.raw 2 0x1f7f5fd 16 0x1360134013302230801370206020306]⟩,⟨2,56760,0x1001210100110,[.raw 2 0x1f777d7 23 0x5360f35052f052c021904140211020e14110138020304]⟩,⟨2,12131,0x110120000110,[.raw 2 0x35dffd7 19 0x1370219331931012b0128322332063203320f]⟩,⟨2,67084,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12f020c040130020604]⟩,⟨2,82974,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12f020c04012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t4718.length) := [(1429,0,0),(1450,0,1),(3019,0,2),(2904,0,3),(6268,0,4),(3697,0,5),(2667,0,6),(2707,0,7),(2668,0,8),(2549,0,9),(1450,0,10),(3584,0,11),(3094,0,12),(916,1,1),(3185,1,2),(3256,1,3),(4902,1,4),(4205,1,5),(3196,1,6),(3231,1,7),(3162,1,8),(3241,1,9),(1788,1,10),(3564,1,11),(3488,1,12),(955,2,2),(3299,2,3),(2797,2,4),(3345,2,5),(3327,2,6),(3842,2,7),(4459,2,8),(4569,2,9),(3269,2,10),(2081,2,11),(2835,2,12),(1669,3,3),(2956,3,4),(3319,3,5),(3261,3,6),(3296,3,7),(3327,3,8),(3305,3,9),(3323,3,10),(3287,3,11),(3313,3,12),(0x74428,3,13),(0x864ee,3,15),(0xd1038,3,18),(4909,3,26),(0xcca1a,3,32),(0x2eee3,3,33),(37114,3,38),(47346,3,40),(0x1334ce,3,44),(0x37a55,3,48),(0x159356,3,51),(736,4,4),(1730,4,5),(3097,4,6),(3197,4,7),(3378,4,8),(3306,4,9),(4998,4,10),(2356,4,11),(2620,4,12),(1351,5,5),(3294,5,6),(3416,5,7),(3420,5,8),(3417,5,9),(4196,5,10),(3326,5,11),(3259,5,12),(1648,6,6),(3331,6,7),(3276,6,8),(3288,6,9),(3158,6,10),(3673,6,11),(0xb1f92,6,12),(0x5f399,6,20),(36995,6,39),(0x1b604e,6,47),(1558,7,7),(2875,7,8),(2850,7,9),(3155,7,10),(3675,7,11),(3497,7,12),(1161,8,8),(2262,8,9),(3102,8,10),(4336,8,11),(3750,8,12),(1099,9,9),(3110,9,10),(4462,9,11),(3833,9,12),(891,10,10),(3752,10,11),(3494,10,12),(0x32f013,10,49),(856,11,11),(2690,11,12),(1558,12,12),(0xd1f8c,12,49),(0xc02c3,12,51),(4317,13,43),(0x4e4d8,14,51),(16368,14,55),(0x2a28f,17,53),(0x51320,18,51),(1935,20,43),(0x2e935,20,49),(0x1bd49,20,53),(0x29bf8,22,51),(0x230fa,24,35),(0x597fa,24,50),(14873,24,53),(0x200d5,25,52),(0x20f12,30,52),(0x6eb3d,31,51),(0x562d7,31,55),(0x10344f,32,35),(0x157e1f,32,36),(10819,32,40),(22906,32,53),(0x8d3f4,32,54),(35477,35,43),(0x1305da,35,47),(0x50ac97,35,51),(0x40aae,35,53),(0x10d097,35,55),(29988,36,38),(157,38,56),(0x3a998,39,52),(936,43,43),(48123,43,44),(45085,43,50),(0x1e8ff,43,52),(2562,43,54),(14319,43,55),(0xdbb2e,44,53),(0x28db8,45,46),(0x22ee5,45,55),(0x12dc91,47,52),(0x4c472,47,56),(46845,49,50),(0x2b928,49,55),(0x83319,50,51),(0xd5811,50,53),(0x43d93,50,54),(0x10d151,51,53),(0x23f42b,51,54),(76170,52,52),(0x16f37e,52,53),(0x3006d,54,55),(0x78b45,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(61,![26,21,40,0,-21,6,34,-18,-36,-33,26,-3,7]),(620,![29,25,-26,0,-40,-13,6,12,25,26,27,-32,-12]),(1132,![18,30,30,0,-34,-24,-10,-5,-20,-26,23,40,14]),(3966,![15,-2,-6,0,10,-10,-40,-2,4,2,-7,-3,3]),(1919,![28,32,9,0,-40,-20,-2,0,0,2,32,-4,-4])]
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
theorem conclusion : AffineWireTree.Solves t4718 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N4718

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve4718 : AffineWireTree.Solves t4718 goal := N4718.conclusion
theorem solve4717 : AffineWireTree.Solves t4717 goal := N4717.conclusion
theorem solve4716 : AffineWireTree.Solves t4716 goal := AffineWireTree.combine t4716 l4716 goal solve4717 solve4718
theorem solve4715 : AffineWireTree.Solves t4715 goal := N4715.conclusion
theorem solve4714 : AffineWireTree.Solves t4714 goal := AffineWireTree.combine t4714 l4714 goal solve4715 solve4716
theorem solve4713 : AffineWireTree.Solves t4713 goal := N4713.conclusion
theorem solve4712 : AffineWireTree.Solves t4712 goal := N4712.conclusion
theorem solve4711 : AffineWireTree.Solves t4711 goal := AffineWireTree.combine t4711 l4711 goal solve4712 solve4713
theorem solve4710 : AffineWireTree.Solves t4710 goal := N4710.conclusion
theorem solve4709 : AffineWireTree.Solves t4709 goal := AffineWireTree.combine t4709 l4709 goal solve4710 solve4711
theorem solve4708 : AffineWireTree.Solves t4708 goal := N4708.conclusion
theorem solve4707 : AffineWireTree.Solves t4707 goal := N4707.conclusion
theorem solve4706 : AffineWireTree.Solves t4706 goal := AffineWireTree.combine t4706 l4706 goal solve4707 solve4708
theorem solve4705 : AffineWireTree.Solves t4705 goal := N4705.conclusion
theorem solve4704 : AffineWireTree.Solves t4704 goal := AffineWireTree.combine t4704 l4704 goal solve4705 solve4706
theorem solve4703 : AffineWireTree.Solves t4703 goal := AffineWireTree.combine t4703 l4703 goal solve4704 solve4709
theorem solve4702 : AffineWireTree.Solves t4702 goal := N4702.conclusion
theorem solve4701 : AffineWireTree.Solves t4701 goal := N4701.conclusion
theorem solve4700 : AffineWireTree.Solves t4700 goal := AffineWireTree.combine t4700 l4700 goal solve4701 solve4702
theorem solve4699 : AffineWireTree.Solves t4699 goal := N4699.conclusion
theorem solve4698 : AffineWireTree.Solves t4698 goal := N4698.conclusion
theorem solve4697 : AffineWireTree.Solves t4697 goal := N4697.conclusion
theorem solve4696 : AffineWireTree.Solves t4696 goal := AffineWireTree.combine t4696 l4696 goal solve4697 solve4698
theorem solve4695 : AffineWireTree.Solves t4695 goal := N4695.conclusion
theorem solve4694 : AffineWireTree.Solves t4694 goal := AffineWireTree.combine t4694 l4694 goal solve4695 solve4696
theorem solve4693 : AffineWireTree.Solves t4693 goal := AffineWireTree.combine t4693 l4693 goal solve4694 solve4699
theorem solve4692 : AffineWireTree.Solves t4692 goal := AffineWireTree.combine t4692 l4692 goal solve4693 solve4700
theorem solve4691 : AffineWireTree.Solves t4691 goal := AffineWireTree.combine t4691 l4691 goal solve4692 solve4703
theorem solve4690 : AffineWireTree.Solves t4690 goal := N4690.conclusion
theorem solve4689 : AffineWireTree.Solves t4689 goal := AffineWireTree.combine t4689 l4689 goal solve4690 solve4691
theorem solve4688 : AffineWireTree.Solves t4688 goal := AffineWireTree.combine t4688 l4688 goal solve4689 solve4714
theorem solve4687 : AffineWireTree.Solves t4687 goal := N4687.conclusion
theorem solve4686 : AffineWireTree.Solves t4686 goal := N4686.conclusion
theorem solve4685 : AffineWireTree.Solves t4685 goal := AffineWireTree.combine t4685 l4685 goal solve4686 solve4687
theorem solve4684 : AffineWireTree.Solves t4684 goal := N4684.conclusion
theorem solve4683 : AffineWireTree.Solves t4683 goal := AffineWireTree.combine t4683 l4683 goal solve4684 solve4685
theorem solve4682 : AffineWireTree.Solves t4682 goal := N4682.conclusion
theorem solve4681 : AffineWireTree.Solves t4681 goal := N4681.conclusion
theorem solve4680 : AffineWireTree.Solves t4680 goal := AffineWireTree.combine t4680 l4680 goal solve4681 solve4682
theorem solve4679 : AffineWireTree.Solves t4679 goal := N4679.conclusion
theorem solve4678 : AffineWireTree.Solves t4678 goal := N4678.conclusion
theorem solve4677 : AffineWireTree.Solves t4677 goal := AffineWireTree.combine t4677 l4677 goal solve4678 solve4679
theorem solve4676 : AffineWireTree.Solves t4676 goal := N4676.conclusion
theorem solve4675 : AffineWireTree.Solves t4675 goal := AffineWireTree.combine t4675 l4675 goal solve4676 solve4677
theorem solve4674 : AffineWireTree.Solves t4674 goal := AffineWireTree.combine t4674 l4674 goal solve4675 solve4680
theorem solve4673 : AffineWireTree.Solves t4673 goal := AffineWireTree.combine t4673 l4673 goal solve4674 solve4683
theorem solve4672 : AffineWireTree.Solves t4672 goal := AffineWireTree.combine t4672 l4672 goal solve4673 solve4688
theorem solve4671 : AffineWireTree.Solves t4671 goal := N4671.conclusion
theorem solve4670 : AffineWireTree.Solves t4670 goal := N4670.conclusion
theorem solve4669 : AffineWireTree.Solves t4669 goal := N4669.conclusion
theorem solve4668 : AffineWireTree.Solves t4668 goal := AffineWireTree.combine t4668 l4668 goal solve4669 solve4670
theorem solve4667 : AffineWireTree.Solves t4667 goal := AffineWireTree.combine t4667 l4667 goal solve4668 solve4671
theorem solve4666 : AffineWireTree.Solves t4666 goal := N4666.conclusion
theorem solve4665 : AffineWireTree.Solves t4665 goal := AffineWireTree.combine t4665 l4665 goal solve4666 solve4667
theorem solve4664 : AffineWireTree.Solves t4664 goal := N4664.conclusion
theorem solve4663 : AffineWireTree.Solves t4663 goal := N4663.conclusion
theorem solve4662 : AffineWireTree.Solves t4662 goal := AffineWireTree.combine t4662 l4662 goal solve4663 solve4664
theorem solve4661 : AffineWireTree.Solves t4661 goal := N4661.conclusion
theorem solve4660 : AffineWireTree.Solves t4660 goal := AffineWireTree.combine t4660 l4660 goal solve4661 solve4662
theorem solve4659 : AffineWireTree.Solves t4659 goal := N4659.conclusion
theorem solve4658 : AffineWireTree.Solves t4658 goal := AffineWireTree.combine t4658 l4658 goal solve4659 solve4660
theorem solve4657 : AffineWireTree.Solves t4657 goal := AffineWireTree.combine t4657 l4657 goal solve4658 solve4665
theorem solve4656 : AffineWireTree.Solves t4656 goal := N4656.conclusion
theorem solve4655 : AffineWireTree.Solves t4655 goal := AffineWireTree.combine t4655 l4655 goal solve4656 solve4657
theorem solve4654 : AffineWireTree.Solves t4654 goal := N4654.conclusion
theorem solve4653 : AffineWireTree.Solves t4653 goal := AffineWireTree.combine t4653 l4653 goal solve4654 solve4655
theorem solve4652 : AffineWireTree.Solves t4652 goal := AffineWireTree.combine t4652 l4652 goal solve4653 solve4672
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
    have v4650 : Valid t4650 x := by
      refine push_valid 38 t4608 ⟨negLinear l4608, true⟩ x v4608 ?_
      change 0 < evalLinear (negLinear l4608) x
      rw [evalLinear_neg, e4608]
      exact neg_pos.mpr (hneg 3155 (by decide))
    have e4650 : evalLinear l4650 x = signedMass w 6739 := eval_mask w 6739 l4650 (by decide +kernel)
    have v4651 : Valid t4651 x := by
      refine push_valid 38 t4650 ⟨l4650, false⟩ x v4650 ?_
      change 0 ≤ evalLinear l4650 x
      rw [e4650]
      exact hpos 6739 (by decide)
    have e4651 : evalLinear l4651 x = signedMass w 4819 := eval_mask w 4819 l4651 (by decide +kernel)
    have v4652 : Valid t4652 x := by
      refine push_valid 38 t4651 ⟨l4651, false⟩ x v4651 ?_
      change 0 ≤ evalLinear l4651 x
      rw [e4651]
      exact hpos 4819 (by decide)
    exact solve4652 x (fun j => hw.nonneg _) (weights_mass w hw) v4652
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
