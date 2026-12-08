import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
def t2808 := AffineClosure.negative t1792 l1792
def l2808 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2809 := AffineClosure.positive t2808 l2808
def l2809 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2887 := AffineClosure.negative t2809 l2809
def l2887 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3261 := AffineClosure.negative t2887 l2887
def l3261 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3262 := AffineClosure.positive t3261 l3261
def l3262 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3263 := AffineClosure.positive t3262 l3262
def l3263 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3309 := AffineClosure.negative t3263 l3263
def l3309 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3310 := AffineClosure.positive t3309 l3309
def l3310 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3311 := AffineClosure.positive t3310 l3310
def t3312 := AffineClosure.negative t3310 l3310
def l3312 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t3313 := AffineClosure.positive t3312 l3312
def t3314 := AffineClosure.negative t3312 l3312
def l3314 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t3315 := AffineClosure.positive t3314 l3314
def t3316 := AffineClosure.negative t3314 l3314
def l3316 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3317 := AffineClosure.positive t3316 l3316
def l3317 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,-1]
def t3318 := AffineClosure.positive t3317 l3317
def l3318 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,-1,1,1]
def t3319 := AffineClosure.positive t3318 l3318
def t3320 := AffineClosure.negative t3318 l3318
def l3320 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3321 := AffineClosure.positive t3320 l3320
def t3322 := AffineClosure.negative t3320 l3320
def t3323 := AffineClosure.negative t3317 l3317
def l3323 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t3324 := AffineClosure.positive t3323 l3323
def t3325 := AffineClosure.negative t3323 l3323
def t3326 := AffineClosure.negative t3316 l3316
def l3326 : Linear 13 := ![-1,-1,1,-1,-1,1,-1,-1,1,-1,1,1,1]
def t3327 := AffineClosure.positive t3326 l3326
def l3327 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t3328 := AffineClosure.positive t3327 l3327
def t3329 := AffineClosure.negative t3327 l3327
def l3329 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3330 := AffineClosure.positive t3329 l3329
def l3330 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t3331 := AffineClosure.positive t3330 l3330
def t3332 := AffineClosure.negative t3330 l3330
def l3332 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3333 := AffineClosure.positive t3332 l3332
def l3333 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3334 := AffineClosure.positive t3333 l3333
def l3334 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,-1,1,1]
def t3335 := AffineClosure.positive t3334 l3334
def t3336 := AffineClosure.negative t3334 l3334
def l3336 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t3337 := AffineClosure.positive t3336 l3336
def t3338 := AffineClosure.negative t3336 l3336
def l3338 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,1]
def t3339 := AffineClosure.positive t3338 l3338
def t3340 := AffineClosure.negative t3338 l3338
def t3341 := AffineClosure.negative t3333 l3333
def t3342 := AffineClosure.negative t3332 l3332
def t3343 := AffineClosure.negative t3329 l3329
def t3344 := AffineClosure.negative t3326 l3326
def l3344 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,-1,-1]
def t3345 := AffineClosure.positive t3344 l3344
def t3346 := AffineClosure.negative t3344 l3344
def l3346 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3347 := AffineClosure.positive t3346 l3346
def l3347 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3348 := AffineClosure.positive t3347 l3347
def l3348 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,-1,-1,1]
def t3349 := AffineClosure.positive t3348 l3348
def t3350 := AffineClosure.negative t3348 l3348
def l3350 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,1]
def t3351 := AffineClosure.positive t3350 l3350
def l3351 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,-1,-1,1,1,1,1]
def t3352 := AffineClosure.positive t3351 l3351
def l3352 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,-1,-1,1]
def t3353 := AffineClosure.positive t3352 l3352
def t3354 := AffineClosure.negative t3352 l3352
def l3354 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t3355 := AffineClosure.positive t3354 l3354
def t3356 := AffineClosure.negative t3354 l3354
def l3356 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t3357 := AffineClosure.positive t3356 l3356
def t3358 := AffineClosure.negative t3356 l3356
def l3358 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,1,1,-1,-1,1]
def t3359 := AffineClosure.positive t3358 l3358
def l3359 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,-1,-1,1]
def t3360 := AffineClosure.positive t3359 l3359
def t3361 := AffineClosure.negative t3359 l3359
def l3361 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,-1,1,-1]
def t3362 := AffineClosure.positive t3361 l3361
def t3363 := AffineClosure.negative t3361 l3361
def l3363 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,-1,-1,1]
def t3364 := AffineClosure.positive t3363 l3363
def t3365 := AffineClosure.negative t3363 l3363
def l3365 : Linear 13 := ![1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t3366 := AffineClosure.positive t3365 l3365
def t3367 := AffineClosure.negative t3365 l3365
def l3367 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1,1]
def t3368 := AffineClosure.positive t3367 l3367
def t3369 := AffineClosure.negative t3367 l3367
def l3369 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,-1,1,1]
def t3370 := AffineClosure.positive t3369 l3369
def t3371 := AffineClosure.negative t3369 l3369
def t3372 := AffineClosure.negative t3358 l3358
def t3373 := AffineClosure.negative t3351 l3351
def t3374 := AffineClosure.negative t3350 l3350
def l3374 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,-1,1,-1]
def t3375 := AffineClosure.positive t3374 l3374
def t3376 := AffineClosure.negative t3374 l3374
def l3376 : Linear 13 := ![1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t3377 := AffineClosure.positive t3376 l3376
def t3378 := AffineClosure.negative t3376 l3376
def l3378 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t3379 := AffineClosure.positive t3378 l3378
def t3380 := AffineClosure.negative t3378 l3378
def l3380 : Linear 13 := ![1,-1,1,-1,-1,1,-1,1,1,-1,1,-1,1]
def t3381 := AffineClosure.positive t3380 l3380
def l3381 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,-1,1,1]
def t3382 := AffineClosure.positive t3381 l3381
def t3383 := AffineClosure.negative t3381 l3381
def t3384 := AffineClosure.negative t3380 l3380
def t3385 := AffineClosure.negative t3347 l3347
def t3386 := AffineClosure.negative t3346 l3346
def t3387 := AffineClosure.negative t3309 l3309
def l3387 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t3388 := AffineClosure.positive t3387 l3387
def t3389 := AffineClosure.negative t3387 l3387
def l3389 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t3390 := AffineClosure.positive t3389 l3389
def t3391 := AffineClosure.negative t3389 l3389
def l3391 : Linear 13 := ![1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t3392 := AffineClosure.positive t3391 l3391
def l3392 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3393 := AffineClosure.positive t3392 l3392
def t3394 := AffineClosure.negative t3392 l3392
def t3395 := AffineClosure.negative t3391 l3391
end W113Vega13.C04

namespace W113Vega13.C04.N3311
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3311.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x44531,0x1000120101100,[.raw 2 0x1fdf75f 8 0x13502012c020404]⟩,⟨2,0x1d8fd,0x1000210101100,[.raw 2 0x1ff775f 24 0x135020329012702261e21661d0a1b141a0a160a12029813]⟩,⟨2,0x198c1,0x1000120111100,[.raw 2 0x1fdf55f 8 0x135020404012c02]⟩,⟨2,28855,0x111021000011,[.raw 2 0x357dff5 8 0x12c020135020404]⟩,⟨2,34396,0x1112010000110,[.raw 2 0x15f7fd7 8 0x132020b04012802]⟩,⟨2,0x34405,0x1012010000110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,83982,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1340222020c06012802]⟩,⟨2,78796,0x110012000110,[.raw 2 0x35f7fd7 8 0x13402012f020004]⟩,⟨2,49147,0x111201010011,[.raw 2 0x357ddf5 24 0x329012702261e21661d0a1b141a0a160a12029813013502]⟩,⟨2,5220,0x1000120111101,[.raw 2 0x1fdf55d 10 0x1350204020006012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3311.length) := [(46465,0,0),(92796,0,1),(92815,0,2),(92865,0,3),(92829,0,4),(92959,0,5),(92896,0,6),(92950,0,7),(92900,0,8),(92934,0,9),(92910,0,10),(92907,0,11),(92961,0,12),(0x1c2aa,0,16),(21488,0,22),(29019,0,23),(0x36174,0,25),(22266,0,41),(46323,1,1),(92903,1,2),(93141,1,3),(93344,1,4),(92898,1,5),(92847,1,6),(92875,1,7),(92929,1,8),(92699,1,9),(93080,1,10),(92759,1,11),(92766,1,12),(46344,2,2),(93104,2,3),(92701,2,4),(93013,2,5),(92960,2,6),(92598,2,7),(93074,2,8),(92948,2,9),(92731,2,10),(92908,2,11),(92613,2,12),(46375,3,3),(92758,3,4),(92825,3,5),(92841,3,6),(92864,3,7),(92835,3,8),(92873,3,9),(92826,3,10),(92856,3,11),(92881,3,12),(0xa8542,3,13),(0x3966d,3,15),(0x6848f,3,17),(0x5a850,3,21),(0x8e97a,3,26),(0x464cf,3,30),(0x98e61,3,33),(20717,3,39),(74757,3,41),(0x5a1cd,3,44),(45702,4,4),(93107,4,5),(92931,4,6),(92607,4,7),(93072,4,8),(93063,4,9),(92794,4,10),(93313,4,11),(92444,4,12),(0x4c696,4,49),(0xd63de,4,50),(46370,5,5),(92897,5,6),(93021,5,7),(92742,5,8),(92820,5,9),(92770,5,10),(93071,5,11),(93195,5,12),(46412,6,6),(92980,6,7),(92871,6,8),(92859,6,9),(93045,6,10),(92770,6,11),(92875,6,12),(46412,7,7),(92982,7,8),(93130,7,9),(92727,7,10),(92848,7,11),(92879,7,12),(0x55534,7,53),(46373,8,8),(92796,8,9),(92747,8,10),(93051,8,11),(93158,8,12),(46364,9,9),(93111,9,10),(93135,9,11),(93081,9,12),(45988,10,10),(93309,10,11),(93446,10,12),(0xa349a,10,34),(21123,10,43),(0x10de34,10,46),(0xcdaae,10,52),(0x1819a3,10,53),(45909,11,11),(92499,11,12),(0xc6c97,11,36),(46176,12,12),(0x20192a,12,35),(0x226a3,12,46),(1356,12,52),(0x210d21,13,35),(0x75f97,14,35),(13993,14,43),(29913,15,43),(46524,15,49),(0x554e2,15,50),(0x52426,15,53),(0x535af,16,35),(21655,16,43),(0x24352,17,35),(8274,21,43),(0x2c163,21,53),(0x83524,23,53),(0xcda30,24,35),(0xa288e,24,36),(0x33295,24,51),(0x2bd6a,24,53),(0x238b7,25,35),(7268,25,53),(51582,26,33),(34059,26,35),(13196,27,43),(26584,27,53),(0x4a58e,28,34),(15130,28,45),(0x27e70,28,52),(0x523f5,30,35),(20404,31,35),(0x1b514,31,53),(0x6020a,32,34),(0x1081dc,32,36),(1102,32,43),(0x4856b,32,45),(4733,33,43),(0x121d2e,34,34),(0x16bc6d,34,36),(0xf7981,34,40),(13158,34,43),(0x41bf4,34,46),(0x605c1,35,46),(0x2b4df,40,45),(1291,42,43),(3896,43,46),(0x9bc99,46,48),(0x96ab8,46,51),(10842,46,53),(0x775ab,49,50),(0xaeabb,49,52),(0x57cdf,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(82132,![0,0,0,0,1,-1,1,0,-1,-1,-4,4,4]),(224,![0,4,2,0,7,-14,6,3,-14,-6,-37,40,37]),(1657,![0,7,-14,0,-40,8,4,-9,8,8,-8,15,-9]),(3153,![0,6,-15,0,14,6,7,-24,6,27,-40,-35,5]),(75440,![0,1,-1,0,-2,-2,-2,3,-2,4,2,-2,3])]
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
theorem conclusion : AffineWireTree.Solves t3311 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3311

namespace W113Vega13.C04.N3313
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3313.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,81119,0x110012000110,[.raw 2 0x35f7fd7 10 0x134020136012f012806]⟩,⟨2,19210,0x1110010000211,[.raw 2 0x15f7ff5 11 0x13602012b192801261907]⟩,⟨2,0x7c116,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13602012802]⟩,⟨2,0x39765,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13602012f02]⟩,⟨2,0x20a46,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1320224020b06012802]⟩,⟨2,22422,0x1012010000110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3313.length) := [(8810,0,0),(17813,0,1),(17807,0,2),(17613,0,3),(0x29ffca,0,4),(17595,0,5),(17556,0,6),(17638,0,7),(17603,0,8),(17554,0,9),(17660,0,10),(17626,0,11),(17622,0,12),(0xdc7b6,0,35),(0x149631,0,51),(8765,1,1),(16890,1,2),(17679,1,3),(17601,1,4),(17934,1,5),(18183,1,6),(17941,1,7),(17494,1,8),(17647,1,9),(17467,1,10),(17497,1,11),(17725,1,12),(8789,2,2),(17692,2,3),(18045,2,4),(17464,2,5),(17499,2,6),(17279,2,7),(18019,2,8),(18192,2,9),(17817,2,10),(18011,2,11),(17683,2,12),(8830,3,3),(17629,3,4),(17655,3,5),(17600,3,6),(17666,3,7),(17640,3,8),(17604,3,9),(17671,3,10),(17639,3,11),(17653,3,12),(0x2b4a8,3,14),(0xfcd6b,3,23),(0x1f48d4,3,24),(0x290fd,3,31),(0x290e9,3,32),(0x1237a9,3,33),(0x1c49b8,3,36),(0x3a08a4,3,40),(0x326d2d,3,46),(0x3e5cc,3,49),(0x11e9c7,3,54),(8838,4,4),(17458,4,5),(17314,4,6),(17383,4,7),(17814,4,8),(17766,4,9),(17796,4,10),(17810,4,11),(17541,4,12),(0x1bcac,4,18),(0x78a68,4,32),(29669,4,33),(0x1cb250,4,36),(0x3310dd,4,40),(0x3cc56,4,48),(8921,5,5),(17848,5,6),(17934,5,7),(17429,5,8),(17381,5,9),(17549,5,10),(17435,5,11),(17638,5,12),(8947,6,6),(17943,6,7),(17343,6,8),(17293,6,9),(17472,6,10),(17358,6,11),(17579,6,12),(9020,7,7),(17393,7,8),(17338,7,9),(17524,7,10),(17384,7,11),(17614,7,12),(0xef7ec,7,32),(0x11b12d,7,36),(0x265083,7,49),(0xcc587f,7,50),(8905,8,8),(17787,8,9),(17779,8,10),(17813,8,11),(17666,8,12),(8862,9,9),(17738,9,10),(17782,9,11),(17605,9,12),(8882,10,10),(17768,10,11),(17626,10,12),(0x267cb4,10,45),(8900,11,11),(17646,11,12),(0x43871,11,43),(0x20b9b,11,53),(8824,12,12),(0x4e20a,12,43),(0x9a230,15,40),(25333,15,43),(3002,16,43),(25458,17,43),(61816,18,35),(0x6a1ec,22,54),(0x2e3470,23,36),(0x284854,24,35),(0x27fc63,24,36),(0xe110d,24,50),(0x7c7ea,24,53),(84838,25,25),(0x38d59,26,48),(0x55f4f,26,51),(43802,28,53),(82940,29,34),(3339,29,43),(0x692c3,29,53),(0xd59b4,31,36),(0x104f5f,31,53),(0xae9a8,32,34),(3305,32,43),(0xa1352,32,45),(0xb8828,32,52),(0x938c8,32,54),(0x332605,33,34),(13113,33,43),(0xd5c1f,33,52),(0x6b0a45,34,34),(0x8b689,34,40),(0x2ff313,34,46),(15639,34,49),(0x497bf,34,53),(0x38c194,35,44),(0xda397,36,36),(0x9a83a,36,40),(9371,36,43),(0x2450b8,36,46),(0x352a49,36,49),(0x2bd76e,36,52),(0x28bb89,40,45),(0x15dfa2,40,51),(853,43,43),(60124,43,50),(81078,43,51),(7423,43,54),(0xcdb17,45,49),(0x25c00,45,54),(31341,50,50),(0x1a58e9,50,52),(0xb436d,50,54),(0x2e8cd,52,52),(0x1a00a4,52,54),(0x12d594,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(466,![0,8,-12,0,-16,-12,3,-22,8,8,-33,11,40]),(1746,![0,7,-14,0,-40,8,-10,-9,13,13,10,14,-24]),(810,![0,33,-40,0,-25,28,37,37,-28,-28,-18,-27,0])]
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
theorem conclusion : AffineWireTree.Solves t3313 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3313

namespace W113Vega13.C04.N3315
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3315.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,79630,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013602]⟩,⟨2,0x83ead,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13702013602]⟩,⟨2,99442,0x1110010001121,[.raw 2 0x15f7f5d 11 0x137021936012b01291907]⟩,⟨2,0x2d65a,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,94650,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020136020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3315.length) := [(8484,0,0),(16948,0,1),(16921,0,2),(16964,0,3),(0x823c02,0,4),(16964,0,5),(16959,0,6),(16951,0,7),(16959,0,8),(16942,0,9),(16969,0,10),(16976,0,11),(16971,0,12),(0x176d5f,0,25),(0xa09daf,0,34),(0x43b462,0,36),(0x9d636e,0,45),(0x3e1305,0,51),(0x564794,0,55),(8709,1,1),(17614,1,2),(16489,1,3),(17156,1,4),(17215,1,5),(16470,1,6),(16603,1,7),(16628,1,8),(16652,1,9),(16900,1,10),(17029,1,11),(16685,1,12),(8972,2,2),(16155,2,3),(17442,2,4),(17524,2,5),(16126,2,6),(16282,2,7),(16393,2,8),(16488,2,9),(16885,2,10),(17131,2,11),(16529,2,12),(8772,3,3),(16443,3,4),(16433,3,5),(17539,3,6),(17585,3,7),(17262,3,8),(17549,3,9),(17024,3,10),(16684,3,11),(17364,3,12),(0x129aa9,3,46),(8778,4,4),(17552,4,5),(16403,4,6),(16378,4,7),(16605,4,8),(16651,4,9),(16933,4,10),(17215,4,11),(16705,4,12),(0x761e5,4,46),(0x256924,4,49),(8779,5,5),(16420,5,6),(16335,5,7),(16666,5,8),(16490,5,9),(16903,5,10),(17247,5,11),(16632,5,12),(8726,6,6),(17669,6,7),(17056,6,8),(17871,6,9),(17057,6,10),(16560,6,11),(17486,6,12),(8793,7,7),(17451,7,8),(17195,7,9),(16987,7,10),(16731,7,11),(17260,7,12),(0x89ae5,7,32),(0xda107,7,36),(0xf4d9c3,7,50),(8341,8,8),(18093,8,9),(17065,8,10),(16511,8,11),(17455,8,12),(7962,9,9),(16897,9,10),(17313,9,11),(16782,9,12),(8493,10,10),(16989,10,11),(16934,10,12),(49869,10,24),(0x68e15,10,55),(8451,11,11),(16970,11,12),(0x64e43,11,43),(0x28680d,11,53),(0x2188c,11,54),(8520,12,12),(0xd7b26,12,34),(0x392e1,12,43),(0x45b47,13,36),(0xf3924,13,40),(6540,13,43),(0x33f9c,13,53),(4637,13,54),(5981,14,43),(0x822c0,15,36),(4714,15,43),(88047,15,53),(0x1702eb,15,54),(0x6c11d,15,55),(0x38400,18,34),(8535,18,43),(0x25050,18,45),(52238,24,32),(0x296fe4,24,35),(0x1e608d,24,36),(0x4811e,24,53),(0x3bcb5,24,54),(0x2c1c7,25,49),(0x23fb0,25,53),(0x283c5,25,55),(0x236852,26,36),(0x507b5,26,50),(0x855b7,26,55),(0xbe235,29,34),(0x1a9ab,29,35),(0x4d806,29,36),(0xe976f,32,34),(23344,32,43),(0x88605,32,45),(0xa8af9,32,52),(0x487888,34,35),(0x782623,34,36),(0x358547,34,46),(33019,34,48),(0x30b31a,34,53),(0x233dcb,34,55),(85754,35,43),(0x3b5372,35,44),(0x4c4f5,35,45),(0x621ac,35,46),(0x3fce2,35,55),(69132,36,41),(0x22be53,36,44),(0x879649,36,46),(0x5c251e,36,49),(11134,37,43),(0x33108,43,50),(7804,43,52),(0x458de,45,48),(0xef967,45,49),(0x12dfa4,46,53),(0x2c9b2c,46,55),(0x22819,49,55),(0x225a08,50,52),(0x27026,52,52),(0x2b8f78,52,53),(0x30dcc7,52,54),(0x62cfd,53,55),(0x70399,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x277fa,![0,1,0,-1,2,0,2,2,-2,-3,-3,-2,4]),(259,![0,22,40,-34,32,33,-36,-36,-23,-22,-3,13,-19]),(8493,![0,1,0,-6,-1,3,-16,4,-27,40,3,-15,12]),(0x2f8bb,![0,2,-2,-1,-1,0,0,-2,0,0,-3,0,4]),(0x1cf61,![0,0,0,2,2,-3,-3,-4,3,3,2,2,0])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C04.N3315

namespace W113Vega13.C04.N3319
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3319
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3319.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,40785,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013602]⟩,⟨2,4436,0x1112010001111,[.raw 2 0x15f7f55 8 0x13a020a04013702]⟩,⟨2,0x28f75,0x1001010100120,[.raw 2 0x1f777df 18 0x13a01370132022402230a01350224020306]⟩,⟨2,0x1cb69,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020136020b04]⟩,⟨2,56998,0x1001010101120,[.raw 2 0x1f7775f 35 0x643a283928366433052b1e2401a023502218180a1710120a10780301b91b0135022404]⟩,⟨2,0x3c73f,0x20110101100,[.raw 2 0x3fd775f 10 0x1390203040135020c04]⟩,⟨2,68600,0x10210100100,[.raw 2 0x3df77df 27 0x13902193a192f012b2d2401210a1d01170a1201100a0d2d033217]⟩,⟨2,12694,0x20110100100,[.raw 2 0x3fd77df 10 0x139020135020c020306]⟩,⟨2,0x209e4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,28086,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013602]⟩,⟨2,56611,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013702]⟩,⟨2,21424,0x110101010021,[.raw 2 0x35dddfd 35 0x135022404643a283928366433052b1e2401a023502218180a1710120a10780301b91b]⟩,⟨2,43741,0x1101201010011,[.raw 2 0x177ddf5 31 0x143a0f3705330f32022b5a240c1d041802131c12020e120d4b190139020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3319.length) := [(8630,0,0),(16716,0,1),(16820,0,2),(17281,0,3),(17285,0,4),(17394,0,5),(17258,0,6),(17284,0,7),(17162,0,8),(17126,0,9),(17216,0,10),(17304,0,11),(17262,0,12),(0x23a428,0,13),(0x12ab89,0,34),(0x8ac394,0,36),(91000,0,45),(0x129b5f,0,52),(9308,1,1),(18582,1,2),(16687,1,3),(16681,1,4),(16799,1,5),(16780,1,6),(16728,1,7),(16661,1,8),(16710,1,9),(16694,1,10),(16770,1,11),(16740,1,12),(9316,2,2),(16712,2,3),(16869,2,4),(16686,2,5),(16782,2,6),(16954,2,7),(16615,2,8),(16591,2,9),(16910,2,10),(16842,2,11),(16614,2,12),(8651,3,3),(17272,3,4),(17316,3,5),(17258,3,6),(17281,3,7),(17266,3,8),(17280,3,9),(17249,3,10),(17247,3,11),(17311,3,12),(1039,3,13),(0x10e15a,3,15),(0xabdd8,3,26),(0x36a2e6,3,35),(21086,3,43),(0x25eaa4,3,46),(0xc9c57,3,52),(0x354af,3,56),(0x8a8c8,3,57),(9318,4,4),(16733,4,5),(17058,4,6),(17921,4,7),(17141,4,8),(17080,4,9),(17301,4,10),(17029,4,11),(17347,4,12),(47781,4,49),(0x4bc3b9,4,50),(8703,5,5),(17382,5,6),(17265,5,7),(17444,5,8),(17085,5,9),(17433,5,10),(16948,5,11),(17648,5,12),(8651,6,6),(17185,6,7),(17254,6,8),(17184,6,9),(17222,6,10),(17252,6,11),(17335,6,12),(8806,7,7),(16893,7,8),(16991,7,9),(17262,7,10),(17414,7,11),(17104,7,12),(8684,8,8),(17558,8,9),(16996,8,10),(17372,8,11),(17261,8,12),(8848,9,9),(17165,9,10),(17206,9,11),(17182,9,12),(8618,10,10),(17682,10,11),(16900,10,12),(8650,11,11),(17020,11,12),(42310,11,43),(8896,12,12),(0x47694,12,43),(0x1c4062,12,58),(0x5e167,13,46),(0xa9482,14,36),(0x6a807,15,46),(0x8c333,15,49),(0x7b036,15,52),(0x1b2fb0,18,34),(0x2078d,18,35),(0x117db5,18,36),(2031,18,43),(0xca142,18,51),(0x26616,18,56),(39644,18,58),(0x281b6,21,58),(0x7e4c0,22,58),(0x2d603,23,34),(0x1e1bac,23,35),(0x257c1,23,36),(75346,23,56),(0x15fb0d,24,35),(0x278c20,24,36),(50058,26,49),(0x1ed3a,26,50),(0x173625,32,36),(96787,32,58),(0x3d639,34,56),(0x1c850b,34,57),(0x1226b2,35,35),(0x24d10,35,43),(0x25388c,35,52),(0x663b3a,35,57),(0x14dc8c,35,58),(0x2ae47,36,43),(0x2fc58,36,49),(0xba280,36,56),(0x1e74db,36,57),(0x34472,40,58),(2819,43,43),(0x1cd45,43,44),(22633,43,45),(6123,43,46),(56788,43,57),(850,43,58),(0x73055,46,52),(0x66d47,47,58),(0x2802c,48,57),(0x3ee4a,48,58),(0xe472a,49,52),(0xa12a2,50,57),(0x7b256,51,51),(0x45c60,51,56),(0xa900e,51,57),(0x8d504,56,56),(0xf1243,56,57),(0xda4ae,57,57),(0xda1a5,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(628,![1,-2,8,0,40,-12,-6,23,-11,-10,4,0,-4]),(745,![1,6,-8,0,16,10,1,-7,4,0,-24,-26,40]),(569,![12,3,9,0,-16,26,11,15,-18,-40,11,2,13]),(1431,![10,12,-2,0,-18,-40,3,19,27,-7,38,-35,14])]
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
theorem conclusion : AffineWireTree.Solves t3319 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3319

namespace W113Vega13.C04.N3321
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3321
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3321.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x1f8c05497a545294cbc,0x11021000011,[.raw 2 0x3d7dff5 10 0x13802013b0224020b06]⟩,⟨2,0x13bbf67387eea861e9c,0x11012000011,[.raw 2 0x3d77ff5 23 0x138020f3b1434012b1e24082002171012020f280c2813]⟩,⟨2,0x2795bfcf2c5ec1fd94c,0x1000120111100,[.raw 2 0x1fdf55f 8 0x13b022404012c02]⟩,⟨2,0x1c3b5c6106906cf441c,0x1100102111100,[.raw 2 0x17df55f 23 0xf3b1434012b1e24082002171012020f280c2813013802]⟩,⟨2,0x41ef6ed51ac24f94970,0x20110101100,[.raw 2 0x3fd775f 10 0x1390203040135020c04]⟩,⟨2,0x1da59540194118c2c8,0x1020110100100,[.raw 2 0x1fd77df 10 0x139020c040135020304]⟩,⟨2,0x2c13e880d35c49fda44,0x110012000110,[.raw 2 0x35f7fd7 23 0x13402193a1931052f012b02210c170216161228033c13]⟩,⟨2,0xb2f8f06b522478cffc,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x9950c70feebb0bf084,0x111001020011,[.raw 2 0x357dff5 8 0x13502013b022404]⟩,⟨2,0x4298aa38eeb7ffb130,0x121001010011,[.raw 2 0x377ddf5 10 0x135020139020c020306]⟩,⟨2,0x869dcdb7f157f2e804,0x1012010000110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,0x16996ec60225e2974e8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020136020b04]⟩,⟨2,0x61575e621b4cc52bc4,0x1021010000110,[.raw 2 0x1f77fd7 12 0x13202013a020b0203020008]⟩,⟨2,0xb5eb6da56fe45a09c0,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1320224020b06012802]⟩,⟨2,0x156a3806db88c875518,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13202240223060128020b04]⟩,⟨2,0x692700589aba48664,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1340222020c06012802]⟩,⟨2,0x89118c96ff51f59cf4,0x1102111000,[.raw 2 0x3f5f57f 8 0x13602012e020c04]⟩,⟨2,0x16558516f3c1ecf2dc4,0x1101001210011,[.raw 2 0x177ddf5 29 0x72b02de230420021e041a02164c134812020e4a0d02ed150139020304]⟩,⟨2,0xa4ec74238b9d4ae0b4,0x121001011011,[.raw 2 0x377dd75 10 0x1350203040139020c04]⟩,⟨2,0xc36a48527bed284f10,0x1101001211011,[.raw 2 0x177dd75 32 0x196350b2b012702ac230a210a1a3c1901b4123c103c0d04a60303c217013902]⟩,⟨2,0x678d8612fe991c8b64,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201340222020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3321.length) := [(0x803124e39f02fc55cc8,0,13),(0xbc00daa5afb04761668,0,15),(0x7c467a607a73fd58118,0,16),(0x1e6edfae12364cc8b8d8,3,15),(0x1af5294df1790ce10c0,3,22),(0x35487c648272d1cf4c,3,38),(0x28ced27b20444ab40c,3,39),(0x10ea92d8f0a65f5f69c,3,41),(0xf3ee3d53626434931c,3,42),(0x2e12beb6dbad5180fb98,11,46),(0x426b0043d3061af3748,12,12),(0x1a207f3cf75266f72c8,12,13),(0x64f7df5e04297b4d790,12,15),(0x2b41e46fb9156ae59210,12,49),(0x477468252111f62741c,12,58),(0x1faa25339e02ff97dc0,13,13),(0x18c71bfee4a6a5729b8,13,49),(0x801c4ab6a822125e4a,14,43),(0xecd4c463e8af95c9320,15,36),(0xb35e43536a80e3e12e0,16,35),(0x733675774c691e6e18,16,43),(0x95415aa76e4938a38e0,18,18),(0xbd4d76b17cf09e44810,18,34),(0x1518524ac178fcce0238,18,36),(0xbe117f4e12d3881728,18,43),(0x1e8c1836c024300ec78,18,54),(0x23de0c6759aee0c0b30,18,55),(0x11c3c5d30a70dd7b3e5c,18,56),(0x124adffb1a6d6587fe4,18,58),(0x174d9d85be1f172414,19,43),(0x382dfb6fe36d0c7372,20,43),(0x121e2b4fc9f41e72d440,22,36),(0x17dfed2af72dd7411c0,23,34),(0x57da4666fed5c990e2,23,43),(0x12148247c524bec9a980,24,34),(0x50e54cdb8cd5e080218,24,35),(0x1036b0d760d744375a,24,43),(0x32bb0d6a9f206a6c2c0,25,35),(0x1b10cd039454cc57998,26,34),(0x44edbc1d62935f85140,26,35),(0xda28711ced88f926c4,26,59),(0xc801e8aea6e08eb78f0,29,36),(0x3e3689a120db006dec,29,43),(0x55524a7ec215aed3fd0,31,34),(0x6e26aa15b088e992b68,31,35),(0x19a398bff1d36bf0dc,31,43),(0x1e1c3aefc364ce972d8,32,36),(0xdb5e2dade4d8e76b20,33,33),(0x214b8e7a8e9792beb30,33,36),(0x32945da8a47b5effb4,33,43),(0x16736ccd4d523c964fac,35,57),(0x1ed922d888983aee5338,36,50),(0x18e6fd01a5d795e3dd28,36,58),(0x2328a1e7e60714143,39,43),(0x94b8cac06294793d4,42,43),(0x1f20739a77eabe1adb,43,51),(0x556f42c4f2e031c3d68,44,46),(0x352710480b4eda782a6,45,57),(0xbd6baf9a8c66cb0ffa,46,46),(0xca846787d4821866726,46,49),(0x3ddf47340f638489c62,46,53),(0x99512641dc340c0504,48,50),(0x21d500447969ff6d7fe,49,52),(0x401eb875cbf5f561f64,49,59),(0x9e8b9f0194efd17271a,50,59),(0x1923c2948cbd6185216,51,59),(0x1fe3722cf588d0c2b3a2,56,56),(0x320d8a2e7257ac73f96,56,57),(0x1011e0b33682fb8908e,56,59),(0x154d0d8cce91fe6f4978,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3321 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3321

namespace W113Vega13.C04.N3322
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3322
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3322.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1c2037992a0ade12,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2c5b815430d78a0,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013602]⟩,⟨2,0xb09bc523be9154c,0x20110100100,[.raw 2 0x3fd77df 10 0x139020135020c020306]⟩,⟨2,0xba3adcddf1fa87a,0x20110101100,[.raw 2 0x3fd775f 10 0x1390203040135020c04]⟩,⟨2,0x6c0586e754c8870,0x1121001010011,[.raw 2 0x177ddf5 10 0x135020c040139020304]⟩,⟨2,0x10b1ab5e250a0520,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020136020b04]⟩,⟨2,0xd62670bf87e586a,0x110201000011,[.raw 2 0x35fdff5 24 0x13b02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x72947af4c60f77e,0x110101000021,[.raw 2 0x35ddffd 22 0x13b0219367d2f7d2d062b0127781a3c0f0a0d02ac11]⟩,⟨2,0x314fd0c8b584de2,0x1001010110120,[.raw 2 0x1f775df 25 0xd2b0129072602ac220a1a3c193c183c0d02c511013b020304]⟩,⟨2,0x20d10386c11b422,0x1001010111120,[.raw 2 0x1f7755f 22 0x19367d2f7d2d062b0127781a3c0f0a0d02ac11013b02]⟩,⟨2,0x50571716a913740,0x1121001011011,[.raw 2 0x177dd75 10 0x135020c020306013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3322.length) := [(0x97eaea873f671b8,0,13),(0x142617c54750d3f0,0,15),(0x4def9f42c832dec0,3,15),(0x4d4bef15b4a9386c,3,22),(0x1fd5fb175eb4cb14,3,26),(0x1c3ff658b79cd3b4,3,28),(0x98b0eceebfa6b96,3,43),(0xd1d0d1f5223695c0,3,46),(0x11466c102e9ce8d66,3,57),(0x10bfc6c1610eab398,7,35),(0x13765856b880c51e0,11,12),(0x61b4c930bb48280,11,18),(0x38338f4f36d797c4,11,32),(0x454efa138c50c7a0,11,58),(0xb9358d6d9f01408,13,18),(0x7da6b4810131ce0,13,32),(0xf70c7143ea32874,13,33),(0x7e5c0d0a45a2cce,13,46),(0x4573a9f677e39114,13,49),(0xa84b3dc28e39364,13,53),(0xda92f07cd084980,14,34),(0xa53bf2b3cb5c958,15,18),(0x5b739402a290874,15,32),(0x387916edd617844,15,43),(0x3a6e420ad73ccd56,15,46),(0x15a2da1f50a974f8,16,35),(0xd2ce4a3005cd944,16,59),(0x77cb52bb89536134,18,34),(0x6e8fc48b0869982,18,43),(0x1566b0fe817a49e4,18,45),(0x2a5c5ed68b7bfbf0,18,51),(0x1ebdd58460720434,18,59),(0xef39caad65f8d52,20,59),(0x2029e1ba4e225126,22,59),(0xf685d05c933bb18,23,35),(0x70d8dc19512bc9c,23,59),(0xb4ab1c1998c61af0,24,35),(0x3f878ed710bcefc0,24,50),(0x1b22db5867e66490,25,35),(0x17f476c90818ac78,26,35),(0x11f622102a6f2f48,26,46),(0x1edb61381ad1dd0c,26,49),(0x192ee8a6f06c0c10,32,36),(0x5e454661f1dbd4,32,43),(0x567d2d7c12051e2,32,45),(0x29ec50c881274b50,33,50),(0xc092e31c5b7a34d4,34,35),(0x1456080533c413f32,34,46),(0x71b6f6ae488e0308,34,49),(0x8ca115fdd236565a,34,57),(0xf1e8e0d4f554598,35,36),(0x98e36bfc1f1e3da,35,43),(0xb8a59beeced9c60c,35,56),(0x5d7451bed9b7ed4e,35,57),(0x1df2fa41f6d08fb6,36,46),(0x12f74eeafaf87448c,36,49),(0x4667b04d11159de0,36,57),(0x7b2146f65493c00,40,50),(0x9bef6f315e6f9dfe,40,59),(0x1faae758629defe,42,59),(0x5540b3a39409b9,43,43),(0x3e1d164e59d8496,43,45),(0x437f06cf1bc8335,43,50),(0x62dae736706a0b,43,51),(0x725a471db412440,43,52),(0x4a2399906ffa4ef,43,57),(0x73354a611ecc8c0,43,59),(0x729a6808d3f8187f,46,46),(0x66a23a27346412bd,46,52),(0x3951530d053192ec,46,56),(0xce8f2a4f127875f,49,49),(0x9b489818121f3c2b,49,50),(0xa06c7023bb4bfe36,49,52),(0x1194024005de07f0,50,53),(0x3752d0e8f14df82,50,55),(0x1727b1ee18e7dd89,50,57),(0x3a95fcf014ca4bea,52,56),(0x44d7eee0162a0d1c,52,57),(0x22a77d09c62863d0,56,56),(0x73986ece40e2f1b5,57,57),(0x11a1e263f4aed786,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3322 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3322

namespace W113Vega13.C04.N3324
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3324
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3324.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x53ab992f7802e0251ba6,0x11011000021,[.raw 2 0x3d75ffd 25 0x13802283905370f36032b28242822061308120810160f4b15]⟩,⟨2,0x793017d2ef45a58f4c6,0x110201000011,[.raw 2 0x35fdff5 26 0x13a022404012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x9252b3d46803ac338742,0x112001000011,[.raw 2 0x35fdff5 24 0x13a02012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x172c7b878effdc937f9a,0x110012000110,[.raw 2 0x35f7fd7 8 0x13402012f020004]⟩,⟨2,0x1fb18b4c0d03cfd55e0c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1a689e8c760be0a8ab82,0x110012001110,[.raw 2 0x35f7f57 12 0x1340203040137020c020006]⟩,⟨2,0x5afa744c36f7b7d87bdc,0x110101000021,[.raw 2 0x35ddffd 32 0x13a0224041939323619337d2f01962d082b0129022601a01a0a10460f039017]⟩,⟨2,0x597fed3cc3207a3a032,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013602]⟩,⟨2,0x4dc8cf897a853284a3d6,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1320224020b06012802]⟩,⟨2,0x418feba2a4e95e813c32,0x1012010000110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,0x2333051e020bb6a75de0,0x1102100111100,[.raw 2 0x17df55f 29 0x1af3a072b041d021b041a461802164812061102104a0f01be17013802]⟩,⟨2,0x3e46417bd88ae73b88c8,0x111001000021,[.raw 2 0x357dffd 31 0x13a02193932361933192d032b01fa241021281a1a191a181a101e0f01be19]⟩,⟨2,0x20ff1b3614f4e352b6b6,0x1001010110120,[.raw 2 0x1f775df 25 0xd2b0729012602ac230a1a78183c0d02c50f013a0224020306]⟩,⟨2,0xaa6470bb96144182e3e,0x110101001021,[.raw 2 0x35ddf7d 25 0x13a02240203060d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0x6f1dfbaa2a9d7c4ad9a,0x1101210001,[.raw 2 0x3f5ddfd 14 0x13702000401340222020c020308]⟩,⟨2,0x5beea9fb48aa299bcc4,0x1201110001,[.raw 2 0x3f7d5fd 14 0x13702000401320224020b020308]⟩,⟨2,0x2b78612dbb9d6db9d004,0x10110100120,[.raw 2 0x3dd77df 32 0x733819370f340f32032b012a01a02401a022102010180a100e0f018219013902]⟩,⟨2,0x192bf492aa657031cb70,0x1101001011021,[.raw 2 0x177dd7d 32 0x13902733819370f340f32032b012a01a02401a022102010180a100e0f018219]⟩,⟨2,0x2902c7af7a178300d54,0x1001101210001,[.raw 2 0x1f5ddfd 14 0x137020c02000601340222020306]⟩,⟨2,0x2164ef9accade344e45e,0x110011000120,[.raw 2 0x35f5fdf 14 0x13402013901360131022402220a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3324.length) := [(0x269965cf7bc79b2e9b3a,0,41),(0x108dd2b70557505783aa,12,38),(0x43b708432d6487e6a82,12,39),(0x479dbef6f196e3e3a0b0,13,13),(0x6a58577f0e091fcd8514,13,15),(0xa800ce0b2f9eb11dacc,13,32),(0xb5d86794ae4e8c732c6,13,43),(0x8dbe8856ae145928762e,13,51),(0xefb3724a3392eb92d6c,14,43),(0x16b2f741774ad5530f7c,14,50),(0xc9ce929846eaa128a82,14,51),(0x2f7df47ad3b15a7be5fc,15,15),(0x3a49ec0e3c961b9dca80,15,22),(0x60a1c271d177584b5834,15,31),(0x8ed745ef0f4b76a42c4,15,33),(0x1561b8c626afa19b0fb0,15,43),(0x871f57629c0898f527a4,15,46),(0x426d332efd792fd20386,15,48),(0x1c0c8a9df4ecd9aeb044,15,57),(0x10f0773b89338b738574,16,32),(0xbfb0d43fb238103b6a8,16,43),(0x7797039d6af530bb43c,17,43),(0x61969df83a4d05f01854,18,18),(0x45b2cb0c254844b6b65c,18,55),(0xc36e757d93b93b19b3d0,20,36),(0x85ad02db91cbc69058f0,22,36),(0x8d5b93fda7b4dc8cc19e,22,46),(0x46f6959cd330fef54b74,22,48),(0xaa40a27056168a4cfd5c,22,52),(0x17c2ca37ef67b661078,23,43),(0xd9ce7f0207331442d0a6,23,50),(0x876d642050ba36e1d614,24,24),(0x2563c778b74ada5b507c,24,25),(0x41f56c1de9ff40a5ba,24,43),(0x4489b50a4be4aea8dca4,24,51),(0x206f00bbb1441667742c,25,26),(0x5719b495cef68cb2388,25,43),(0x1228e7d07ea1245b80966,25,49),(0x26e8279b2a98251d82f38,26,35),(0x14c881b93be100f3a86,26,43),(0x5800ea92d554c8ddd38,26,51),(0x9ba8131fdd1cfeeb8470,27,58),(0x30a349680b82b9d6c320,28,35),(0x6e15ffb143ee3d982c6e,28,46),(0x6b132ef029df9b28f18a,29,52),(0x2d88bc2c0d23890ce7d6,30,58),(0x3a2bcea292a25d34260,31,43),(0x43d317d9ed74127d9106,31,49),(0x286a3786dfdd7abaaf8,32,41),(0x500796ce183926c1b6e4,32,57),(0x84338831849ab2e7dab8,32,58),(0x2283d1a6ae804f98e918,33,33),(0xa90dd977b571bb39804c,33,35),(0xee440805ffdf53f2f0e4,33,36),(0x5b5a1bd9208f565a7b24,35,38),(0x479dbef6f196e3e3a0b0,35,41),(0x8d6c70d95a224861da60,36,38),(0x69115f6aa2e4044fcc6e,36,41),(0x24f72af2b87441715e24,36,42),(0xe51079a2f01d0441d,38,43),(0x11cdc814df25939e2ab,38,50),(0x3193160297a282b36b6,38,52),(0x4cf7a9e126e71a3c26,38,57),(0xf25c410ed1c4a81a756,38,58),(0x4c8252090ccabf1cf23,39,50),(0x192f0c21e929feb24639,41,58),(0xf79d65e4e50a5d874f,42,43),(0x11ad0a579583ec9da37,42,58),(0x83e8e663f38b3e6943,43,43),(0x4229382f353aa7bb16cb,49,51),(0x1ac15208af0da54a5e177,55,55),(0x19605b7e17560fe3e9a67,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3324 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3324

namespace W113Vega13.C04.N3325
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3325
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3325.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x4c3087a8272034,0x11021000011,[.raw 2 0x3d7dff5 8 0x13802013a020b04]⟩,⟨2,0x7349302852c4ba,0x11012000011,[.raw 2 0x3d77ff5 31 0x13802643a5a340533042b02212820021950120210020f040e01aa0c01c319]⟩,⟨2,0x29289e912fd60,0x111021000011,[.raw 2 0x357dff5 6 0x12c02013a02]⟩,⟨2,0xf4c81532f72c4,0x1100120111100,[.raw 2 0x17df55f 8 0x13a020b04013802]⟩,⟨2,0x36f2b786d425a8,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020136020b04]⟩,⟨2,0x40ef011700c60,0x1012010001111,[.raw 2 0x1df7f55 10 0x1310203040137020b04]⟩,⟨2,0x4177dae94dc2e,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013602]⟩,⟨2,0x147186433b1ff6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2fbcc63c107eb4,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013602]⟩,⟨2,0x1296b2020d393e,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013702]⟩,⟨2,0x28c14dd36d9632,0x1000120111100,[.raw 2 0x1fdf55f 6 0x13a02012c02]⟩,⟨2,0x1ab49224ed51fe,0x1000110121100,[.raw 2 0x1fd775f 6 0x13a02013502]⟩,⟨2,0x1a83ecd52ad680,0x1101210001,[.raw 2 0x3f5ddfd 14 0x13702000401340222020c020308]⟩,⟨2,0x12c93ab73ab560,0x1101001011021,[.raw 2 0x177dd7d 32 0x13902733819370f340f32032b012a01a02401a022102010180a100e0f018219]⟩,⟨2,0x1808b8b3c83e62,0x10110100120,[.raw 2 0x3dd77df 32 0x733819370f340f32032b012a01a02401a022102010180a100e0f018219013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3325.length) := [(0x16c83ab395e8ba4,0,13),(0x156e5448598f498,0,15),(0x18b1fcf57c869b4,0,16),(0x10f53847386f280,0,22),(0x2e203b042c5fa64,0,35),(0x3c839546b1fd78,0,51),(0xe6692338adc130,3,13),(0x2ec26b75031dd24,3,15),(0x589f6df4b5bb20,3,31),(0xe30ed4cc259e8,3,33),(0x527f64fab7cb0,3,44),(0x1f93db375d94f5c,3,57),(0x4cc5671be8620c,4,36),(0x2c3e9690da55c14,4,57),(0xc57446abbd171d0,10,35),(0x6748273fe739000,10,36),(0x6ee1a9a5629e258,11,34),(0x6d697ea6f1960,17,43),(0xd31ddadab5bd40,18,18),(0x1311b1bbf40e5e,18,43),(0x142f4f978a60cfc,18,56),(0x3a94135ad392e,19,43),(0xa151efce61cea,22,43),(0x1613f58479b5d16,23,56),(0xac185463cb5bc,24,24),(0x2462be2fb31750c,24,34),(0x117e4bb9fea80a,24,56),(0x98cb92c377f6a4,25,34),(0x194f3f1dd94f42c,25,36),(0x8fa8c7e653e0,25,43),(0xa6b3ece4da9e,26,43),(0x1a1f42724bfefe,27,56),(0x124abf96debae0,28,35),(0x4b4ba2bf6a374,28,43),(0xc16be311cf15a8,29,36),(0x1eff2fca8e37cc,31,31),(0xb1771ad4d061ec,31,34),(0x4b1b4c1a652f44,31,45),(0x15490f11efd070,31,52),(0x4c8b296324ea3c,31,56),(0x7d4f887c577f0c,32,35),(0x395023949f48c84,32,36),(0x20a0c0476034e08,33,36),(0xd40162adce5564,34,34),(0x9702731722add7c,34,36),(0x78765d44b462256,34,44),(0x14e8e31ba8e1718,34,55),(0x6b47040fe19b080,34,58),(0xb8ecfe8a400e0,35,43),(0x2802da62ad2d0e0,35,48),(0x9a8354d1ae7e2a,35,49),(0x180a7b6156f0258,35,53),(0x935ec85ae9a75e0,36,49),(0x21bd310c1306d7c,36,55),(0x3a4fdfebd7032be,36,58),(0x1a6b6161243e,38,43),(0x137f1ac787cb1,39,43),(0x1cfa8258fccbe5,40,56),(0xa6b5fb288ec99,43,45),(0xbd5b79d46f0a6,43,53),(0x52bad3c888717,43,55),(0x258d23da0c7569,44,56),(0x5ace5c22c3290c,46,46),(0x10cab677b902522,46,49),(0x204623c194d6b84,46,50),(0x2327bbd31d86a41,49,49),(0x2f51b97ed14a472,49,52),(0x1a544570e2882b9,49,57),(0x3b08fdd3d3dc724,49,58),(0x5948f2b1c0c4a7,50,57),(0x20238bff4098e45,50,58),(0x10a97a1d69b1110,53,53),(0x574505cd3f83c3,54,56),(0x184924febf4a026,56,56),(0x4dcd7ac38a091d,56,57),(0x36078ebb7b13b2,57,57),(0x20238bff4098e45,57,58)]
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
theorem conclusion : AffineWireTree.Solves t3325 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3325

namespace W113Vega13.C04.N3328
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3328.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x29cee,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0x1fd8e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2c482,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x2101d,0x1110210000110,[.raw 2 0x15f7fd7 12 0x1380131012d022408012802]⟩,⟨2,49514,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,71186,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013802]⟩,⟨2,0x30cff,0x1010010200110,[.raw 2 0x1df7fd7 14 0x13202240223060138012c012806]⟩,⟨2,58586,0x1002100110100,[.raw 2 0x1fdf5df 12 0x1380137013106012c020304]⟩,⟨2,2513,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380136013106012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3328.length) := [(1988,0,0),(4919,0,1),(4360,0,2),(4721,0,3),(4524,0,4),(4745,0,5),(4773,0,6),(4920,0,7),(4807,0,8),(4758,0,9),(4922,0,10),(4108,0,11),(4824,0,12),(0xdebca,0,24),(0x5a96f5,0,36),(0x12e12a,0,51),(2175,1,1),(4623,1,2),(4683,1,3),(4221,1,4),(5192,1,5),(5154,1,6),(4467,1,7),(5087,1,8),(5318,1,9),(3921,1,10),(3843,1,11),(3903,1,12),(0x15613a,1,34),(2459,2,2),(4673,2,3),(4596,2,4),(4293,2,5),(4196,2,6),(5118,2,7),(4412,2,8),(4580,2,9),(5322,2,10),(4942,2,11),(5884,2,12),(2374,3,3),(4726,3,4),(4724,3,5),(4694,3,6),(4682,3,7),(4752,3,8),(4668,3,9),(4715,3,10),(4737,3,11),(4711,3,12),(0xb83c6,3,13),(0x780b7,3,14),(0xfa336,3,15),(0x3c82d,3,16),(0x2d79f,3,17),(32003,3,21),(0x30a2e,3,22),(0x2e0c1,3,26),(39449,3,38),(0x1fbf9,3,50),(0x5f145,3,53),(1683,4,4),(5589,4,5),(5589,4,6),(4100,4,7),(5356,4,8),(5281,4,9),(3868,4,10),(3514,4,11),(3894,4,12),(0x34396,4,36),(2304,5,5),(4606,5,6),(4968,5,7),(4783,5,8),(4700,5,9),(4509,5,10),(4893,5,11),(3747,5,12),(2327,6,6),(4975,6,7),(4735,6,8),(4727,6,9),(4559,6,10),(4889,6,11),(3750,6,12),(2089,7,7),(4574,7,8),(4490,7,9),(4596,7,10),(4330,7,11),(5504,7,12),(44149,7,53),(2036,8,8),(3971,8,9),(4996,8,10),(5248,8,11),(5482,8,12),(1949,9,9),(4961,9,10),(5203,9,11),(5424,9,12),(2485,10,10),(5190,10,11),(4884,10,12),(0x48f8bc,10,58),(1860,11,11),(5094,11,12),(2477,12,12),(0x1c215,12,43),(0x4cefb,13,34),(0x20815,13,50),(49145,13,56),(6325,14,43),(0x1a6822,15,34),(0x14f1c8,15,36),(4306,15,43),(31687,16,43),(0x25ee4,16,58),(3747,17,43),(1713,18,43),(0x284cb,20,58),(0x2469d,23,34),(0x6f4b0,24,34),(0x81b78,24,36),(19596,24,43),(0x3adf4,24,44),(0x1eaa8,24,57),(88355,25,49),(0x8cf27,25,50),(0x4b660,26,36),(983,26,43),(0x4a563,26,49),(14128,26,50),(0x4e8d8,29,34),(0x1d539,29,35),(0x4c44d,29,36),(0x898dd,29,45),(0x2da33,30,34),(39440,30,58),(0x3a580,31,34),(7578,31,43),(92361,33,34),(8901,33,43),(0x1f9d1,33,45),(0x14a42b,34,49),(0xc3c06,34,51),(0x82fc4,34,58),(0xc171c,36,49),(0x260f28,36,53),(0x58b7b,36,56),(0x33a1cc,36,58),(74689,43,56),(20272,43,57),(0x11f5a1,44,50),(0x22cef2,44,58),(0x17ede9,45,49),(87998,45,58),(0x60037,48,50),(0x2098cc,48,56),(0x211da8,50,58),(0x1b2689,51,56),(0x8dd2e,51,58),(0x75d3c,54,57),(0x21d497,56,57),(0x29cb3,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1208,![2,24,-16,0,25,6,6,-5,-33,-33,8,14,40]),(2006,![6,1,8,0,7,-18,-18,19,0,0,4,40,-8]),(4702,![40,-8,12,0,8,11,11,-25,-5,-5,-21,12,-13]),(464,![2,14,-6,0,40,-16,-16,12,-4,-4,11,7,-7]),(0x1b125,![0,1,-1,0,1,0,0,1,-1,-1,-1,-2,4]),(222,![4,11,-6,0,6,2,2,12,-8,-8,-13,-22,40]),(483,![7,20,-31,0,25,30,30,-21,-4,-4,-29,-31,-40])]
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
theorem conclusion : AffineWireTree.Solves t3328 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3328

namespace W113Vega13.C04.N3331
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3331
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3331.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x24f6097e25b04d3f5341c,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0x25ffec7c563b4988cb54c,0x110002001111,[.raw 2 0x35fff55 41 0x13c02030401af39323802de3702de3401af330729032601fa24321901be1801d2173213460d07b61b]⟩,⟨2,0x6c1bc0c197b9006cfbf1e,0x110101000210,[.raw 2 0x35ddff7 31 0x233c1939283819370f3619330f32142d012b1e240221121f081d551b013b02]⟩,⟨2,0x29c2698663bb1eb91fcfc,0x112101000010,[.raw 2 0x35ddff7 16 0x13c013a0132012d012802240c013b02]⟩,⟨2,0xa94327e85ae49d63a392,0x111201000010,[.raw 2 0x357dff7 18 0x13c013a0132012d012802240c013b022404]⟩,⟨2,0x1ae1fdc1bb69facff7430,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x464923d2fd442071e0354,0x110001001211,[.raw 2 0x35fdf75 17 0x13c0203040539052e021d021906180a0b]⟩,⟨2,0x529899b067a06504ee24,0x1110210000111,[.raw 2 0x15f7fd5 12 0x13a0131012e022408013602]⟩,⟨2,0x12980a7a159fa6bce6ae0,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x5697e0702be2332f2b66,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013702]⟩,⟨2,0x27975ddb3eef190f8cb42,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013802]⟩,⟨2,0xa1fb84d48b7c8c308794,0x100102111100,[.raw 2 0x37df55f 10 0x1380136012e06013002]⟩,⟨2,0xd2a5459ef17f141c7442,0x1001010111201,[.raw 2 0x1f7757d 31 0x13b02233c1939283819370f3619330f32142d012b1e240221121f081d551b]⟩,⟨2,0xf974e7b37dd494274994,0x1010010200110,[.raw 2 0x1df7fd7 14 0x13202240223060138012c012806]⟩,⟨2,0x1b1a7f819e5e21acf68fa,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013602]⟩,⟨2,0x1c084739f22c193854e60,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380136013106012c02]⟩,⟨2,0x21d4e4f4d727700ddce78,0x1112010000111,[.raw 2 0x15f7fd5 10 0x13a0131012e06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3331.length) := [(0x103d5198db5ace18b5438,3,13),(0x22b18629bacb613fc1840,3,33),(0x45141856119f3fd9fc698,3,38),(0x6831f0070fab5ba35744,3,41),(0x44944508ad9bda77de118,13,13),(0x2dd0182410c336ced45e0,13,22),(0x110fa3431bd34abd5eef4,13,26),(0x195954066f725cfeb291c,13,35),(0x1b0521d947b118ce5db8,13,43),(0x7b843a603be8fbcc4de4a,13,53),(0xfb3895878be838a71860,13,58),(0x9653c680da30df1f17a8a,13,60),(0x35f3cdc54e0646a3aeb00,15,22),(0x26a9cf3b47a70d9e0adc8,15,33),(0xd12fc8a20ac095f761a20,15,34),(0x689e6169ffb0c0cc57e,15,43),(0x9e6e2414c8fd303f3cde,16,52),(0x3dda4bb35452c9e42591a,16,53),(0x120061eaa8218f91cc562,16,60),(0xb11e4ac50e39f4abdd19a,17,58),(0xbc100c40dcd2730f56a,18,43),(0x20b627cebffe94e8ada80,18,55),(0xa7376883c1aa21a7e94bc,19,60),(0x2b966541747eead3ab698,21,34),(0x159246b093905b45529c8,21,36),(0x52264a19ff261071124a2,21,51),(0x146c96698a50ee9b52ae0,22,51),(0x7efd1240d5f43483e1c66,22,52),(0x106422009d5c301f2c828,23,29),(0x436a206a8903a53fa3d28,23,36),(0xb8d006630be1e20d13c02,24,45),(0x15b263fa531185a286c678,24,50),(0x10a9ede6ff56e5a8bce2e2,24,58),(0xab22e8294a2ce29dbdc,25,25),(0x3a67c07db572e8b0adc04,25,34),(0x1703ae8cbe5902b12fc9d6,25,51),(0x89363b90be5c6978a2bd8,25,58),(0x296f83092bf700cb8e62b4,26,34),(0x73ccf17402f6e17696bd4,27,34),(0x34e972b030de3a0e51a70,27,45),(0xb0cae1d2ced48e7e2110c,29,44),(0x1df7de229038b63aab0ca,29,45),(0xae9a605469f5aeceee770,29,52),(0x2643023bc0c9c30a7e564,31,34),(0x9ea9344248e5850ce8728,31,50),(0xf7c7f505fff5dbca114c,31,53),(0x7a01ea96d8146da8ba68,32,32),(0xd45288b3405fa405de506,32,51),(0x1cbd0d02fb236473d02e8,32,60),(0xff65cf0be47423f279ff4,33,35),(0x14fb7f2dd4db3ba3c45c24,33,36),(0xc84d33b287ee0c1ed6abe,33,60),(0x2d15916c313689a534cf2,34,38),(0x29541d9e37bb0d5a459f0,34,41),(0x1ed333c63675a54d50235c,34,46),(0x10616ff9e4b2d3a131118,35,43),(0x87a08243e7bf14a846f62,36,38),(0x43b994dc034197189e234,36,41),(0x2539a2c8a252577d518c7,38,45),(0x3d10a5cb06e1b874bc79,38,50),(0x9bf770b34d2151141a19,38,58),(0xb1b679c9e877a6579812,38,60),(0x6be486cc8f4eeabb0cfd,39,51),(0x365d6aae42aed3840c445,39,60),(0x3517aa9353cc9f01da43,41,53),(0xa9ce29f3d40297e2af00,41,60),(0x106629074dd0632e51693,43,51),(0x96971f831513bc9c1ff7,43,52),(0x1cabc654464ab2d3218d7,43,56),(0x10d4470dcb3a30d4b7d6,43,57),(0xc0a4daa5744b8d74802d,43,59),(0x67860c34d20f67ee4ee6,43,60),(0x2d75d59d70a4845fdb7c2,54,54),(0x12b7b1941125ace18b8a47,55,55),(0xdef900f9600c0fedae99d,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3331 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3331

namespace W113Vega13.C04.N3335
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3335
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3335.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x203f86adbb52b8,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013602]⟩,⟨2,0x2cf40692138c84,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x1f6980b993d250,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x86085d579ddc14,0x1001010100120,[.raw 2 0x1f777df 18 0x13f01370131022402230a01350224020306]⟩,⟨2,0x251231f4374808,0x1001010101120,[.raw 2 0x1f7775f 35 0x2933f193c643732363233062b012702ac2402de2314181e175a1603a9190135022404]⟩,⟨2,0xa05e35d6285a0,0x110012000110,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,0x591624bd64a68,0x110021000110,[.raw 2 0x35fdfd7 8 0x13402013c020004]⟩,⟨2,0x4f933187e94dd4,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013c02]⟩,⟨2,0x2ac83e3dde30d4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013802]⟩,⟨2,0x1d609fb967a3b0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380132012806012c02]⟩,⟨2,0x1d731c23c0ec58,0x100102111100,[.raw 2 0x37df55f 10 0x1380136012e06013002]⟩,⟨2,0x1232c2e530cefc,0x1101210001,[.raw 2 0x3f5ddfd 36 0x137020004233f143e23390f340a33012b5a2401be230a1612100a0f140d01960301961b]⟩,⟨2,0x1fe9de6f3eae6c,0x110101010021,[.raw 2 0x35dddfd 35 0x13502240402933f193c643732363233062b012702ac2402de2314181e175a1603a919]⟩,⟨2,0xafffa7d654c0,0x110101011021,[.raw 2 0x35ddd7d 18 0x1350224020306013f01370131022402230a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3335.length) := [(0x11643fccc692930,0,15),(0x1501e7a2d0539c8,0,62),(0xbbfa2fb2713ee4,0,63),(0x17e52a660de228,3,13),(0xc56dd0a7401310,3,26),(0x37e729494cf680,3,33),(0x368ef3493797c0,3,38),(0x1749e5eaecf870,3,43),(0x198cc913a50dad4,3,59),(0x44df0c04590928,13,13),(0xa00ba50aabe7c,14,35),(0x18964e25bf2a30,15,34),(0x161ba2fe740900,15,49),(0x190ac262826db8,15,62),(0x7fb82baa4ee568,17,36),(0x1975340cd3a7b0,18,36),(0x2e8a7bb2da6d4,18,43),(0x2c6d9feddc5f6,18,57),(0x919ca935975f38,21,35),(0xfe9de4da49b220,21,36),(0x12c7a955f38f044,22,35),(0xac824a5cc0058c,22,51),(0x22dcc38a31ccf14,23,35),(0x4cdbd519c94d4,23,43),(0x2d56b0752caa2a,23,57),(0x50233c205d6c728,24,34),(0x134c1518a4761c,24,35),(0x36b12711cd2f858,24,36),(0xfc43dbc71a95e4,24,51),(0x661a6aade800b0,26,36),(0x628f965c3bcec0,28,34),(0x52b94c76c4d690,29,36),(0x530326f7ea0be0,31,34),(0xb30eadf4766bf0,31,35),(0x60c3aa73232944,31,45),(0x78f908b79f5f06,31,57),(0x4c648e0ee8964c0,33,36),(0xb375421fa99018,33,63),(0x1f858927679fa80,34,44),(0x1cc38fddc024c94,34,61),(0x57a16388bd13e,35,42),(0x5d117123c697c6,35,43),(0x7f1e56b416edc6a,35,57),(0x3894b7fb7487eca,35,59),(0x1eed8569030d4a,35,63),(0xf1d66d8771198,36,43),(0x589665c6cee7060,36,49),(0x19b5dada4ef51c2,36,57),(0xe37dba65129c20,36,59),(0x3021983878869a8,36,61),(0x256afc8302efe4,40,63),(0xea52734dbed9a,43,45),(0x11f888ab1fd7c5,43,57),(0x18a9254e14332e,43,63),(0x5faef31e68a540,44,44),(0x1e26cd0d36edb2,44,62),(0x95e4cfd07b66ee,45,55),(0x18750c14c9277a,46,49),(0x4334d8db6585de,46,50),(0x7a4e356f6ee511,46,57),(0x58bc83a04db208,48,48),(0x6522b677a2a0c0,48,49),(0x25d910a135a326,49,52),(0x2465e8b01a68a,50,52),(0x58c9dd435f78a8,50,61),(0x127bc6d3c0d81b0,52,52),(0xa9e90206a18259,52,57),(0x12c3ab86cba55c2,53,53),(0x58ea0a814dfb88,53,62),(0x3317ad25b4ec0,53,63),(0x5d16da30836a7a,55,55),(0xe3103ea429db83,55,57),(0x1164b5d48a7c5e9,56,57),(0x13248df1540c69c,56,63),(0xac9cba2ef892f1,57,57),(0x153dc0618d58032,57,63),(0x1b033ecc39577e4,59,63),(0xa085297612f42e,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C04.N3335

namespace W113Vega13.C04.N3337
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3337
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3337.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0xfa13383d90fa750086ccdbfb0,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13d0224020306012c02]⟩,⟨2,0x63413f7ae85b545cb51985d32,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x101594deb650f7838916f63744,0x1001010100120,[.raw 2 0x1f777df 46 0x13f6400f853d0f853a07b63903db3703db3317d12d01b32b072a07270682190580163c122aca1b01350224020306]⟩,⟨2,0xf3f196dedc49a049b9d9dada,0x1001010101120,[.raw 2 0x1f7775f 32 0x5a403c3a3c335a2d062b01277823161a18180c160c12780301cd190135022404]⟩,⟨2,0x1bd7487845962061a5a43a9b6,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13d022404012c020304]⟩,⟨2,0x5066e9bd1568615863278ff8c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x89dc73b0cf87a0f238aad14ae,0x1001010120100,[.raw 2 0x1f777df 10 0x13d0201350224020306]⟩,⟨2,0x47cdf45ade44396214d4a5846,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1380130012e06013602]⟩,⟨2,0x3db3d7666984fd9fe7e1b311c,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1380131012c06013602]⟩,⟨2,0x58607f9a49c91d5d06730f1f2,0x1000110120100,[.raw 2 0x1fd77df 10 0x13d0224040135020304]⟩,⟨2,0xb624a15a14865ea99c61e622c,0x1020110101100,[.raw 2 0x1fd775f 19 0x140013f013c0139013401320403020f013502]⟩,⟨2,0x371ebe061ab0a175725466892,0x1001010200110,[.raw 2 0x1f77fd7 48 0x13f6400f853d0f853a07b63903db3703db3317d12d01b32b072a07270682190580163c122aca1b013f0138012c020308]⟩,⟨2,0x529ce66241f1a059e7bf58b6c,0x1110210000110,[.raw 2 0x15f7fd7 31 0x2340193e053a19391e382332232d012b5a24061d0218020e120d551b012802]⟩,⟨2,0xc06fea60eedcbbbccdec29c0,0x1110010200111,[.raw 2 0x15f7fd5 33 0x6e40053f463919355a2e032b782301b42204210616081218103e0d01d71b013602]⟩,⟨2,0x43e20202ec50dd63bad882730,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013d0224020306]⟩,⟨2,0x3b9523b80e7d633f11cb14bce,0x1010010200110,[.raw 2 0x1df7fd7 14 0x13202240223060138012c012806]⟩,⟨2,0x2e1130c10c85707945eaea664,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020138012d012806]⟩,⟨2,0xec765354422eb08514a623980,0x121001010011,[.raw 2 0x377ddf5 19 0x135020140013f013c0139013401320403020f]⟩,⟨2,0x308efa23f0c5aa8480f8fb3ce,0x110210001110,[.raw 2 0x35f7f57 25 0x13e020f40143f053914370f320531012b04171012080d2d15]⟩,⟨2,0x6c189985461531e33c8d01a12,0x100102111100,[.raw 2 0x37df55f 10 0x1380134012806013002]⟩,⟨2,0x1c4113d67a10d6020d6332670,0x1101210000,[.raw 2 0x3f5ddff 30 0x137023c401939053823351e2e012b3c23322202160e10160d01a0035a19]⟩,⟨2,0xaa0f9a14b256b670f74a5ca,0x1102111000,[.raw 2 0x3f5f57f 10 0x1360201380130012e06]⟩,⟨2,0x190a8063b277714a11d3ab03c,0x111021001011,[.raw 2 0x357df75 10 0x12c020304013d022404]⟩,⟨2,0x16f5d9b100c627bfd2cab6ea8,0x110101011021,[.raw 2 0x35ddd7d 46 0x135022402030613f6400f853d0f853a07b63903db3703db3317d12d01b32b072a07270682190580163c122aca1b]⟩,⟨2,0x4bd456537aad7e3b59490cac8,0x121001011011,[.raw 2 0x377dd75 19 0x1350203040140013f013c013901340132020d]⟩,⟨2,0x9a40a139ac94cdea6271c17e,0x1011012000011,[.raw 2 0x1d77ff5 10 0x1300201380134012806]⟩,⟨2,0x1ff1265ece37f57e660f98c80,0x1011010001211,[.raw 2 0x1d77f75 12 0x13102030401380137012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3337.length) := [(0x41e1ad680920d4b9216f3d104,3,41),(0xca50c9f3866f5d0522b15c378,13,13),(0x204d72660e2b0b0fa3086ca530,13,56),(0xfd5c5f1bfec8a05ee5ef71590,14,51),(0x40da119c47f58243cf753a1680,14,52),(0x5304821b3b4aec122375c35d4,15,15),(0xb7eb3d451ae864a4c0aef41e,15,43),(0xc59f17bc79690f7641da5a33a,15,57),(0x39377cd1445e356466930b9cd6,15,64),(0x1b07e402ad1b4f3c4420cf0a0,16,43),(0x4030c15f8ce766c010663b2ec,16,63),(0x6f772e5553b55e3508da54bb6,17,58),(0x14b41eb3eef03a80d88672c3d0,18,18),(0x4b2a7cf840a32a8762f45a8c,18,43),(0x42eb42ac1dec8494bfef28448,18,61),(0x5d57db8d2cc17247accb789a4,20,64),(0x420ecb37f260470178194de4c,21,51),(0x1fe5b601509f54eb527269ef68,21,64),(0x26028f468c28ee7ab4682959f8,22,45),(0x12561f5f017b0fe34a1fcb6c12,22,64),(0x57c8786d55d75ebc7aa6ae5aa,24,58),(0x3f1f90572d8a5c5d38e2a4998,25,26),(0x30d3a40ebc857a65fd8bc8d374,25,50),(0x5c805b74ac4de5a8294177b6,25,58),(0xbca6c1146b9198b5f128d437a,25,59),(0x13627bac224f713197cbb6622c,26,35),(0x79827165409ef315e0a029716,26,64),(0x269f9430393342b79fa773b76,27,45),(0x112c1b694d894a28acb632c044,28,62),(0x13895872357d5a27338de241e8,29,29),(0x18ec6ebcb3da373618eb8a509a,29,45),(0x76adf137e93b1f91f7c2579b2,29,55),(0x2177a385f0a57b1fa0dc281c,30,43),(0x900ac0a19cc5e15f16c362b4a,30,64),(0x569bbfb5fb50a820935e01e0,31,43),(0x14f87791c6f8f82f3d6d77ce98,31,57),(0x2195ddeac03f935cdf67dea6,31,62),(0x225296a09939ecd8dcad63604,31,63),(0xd3b5a62e2ad8e3df1ebc47b08,32,62),(0xa378e8de4b6668b58301d18fc,32,64),(0xf0aad1e7002998ddc63f7454,33,33),(0xfc494dad5ac4ae05e15a02436,33,56),(0x7a10b5db853178a297255ffa,33,57),(0x978f20568b2b45f458d8dbfa,34,41),(0x12292545a86e5d732eb53b7682,35,38),(0x6813a06094ac19bc86eb7e986,35,41),(0x9518f45b2574ad0305d213e3c,35,42),(0x1294548aa301b99702e01e96c4,36,38),(0x24b50a03a0b3aaf25f837f79f,38,45),(0x1e025d87ea149af41e3bc2a69,38,58),(0x19722f72433a6efe4f8f95555,38,64),(0x23cde4de118e063d9fe9c236,39,43),(0xe6f3c59135fbf666ab7568dd,39,45),(0x14aaa2606362800779716c4bd,39,50),(0x2cb19a5d75493d346c03e548,41,43),(0x45ebdf09378c2c5a927c8e201,41,64),(0x3789d3dac31b5cd781a1fab0,42,43),(0x10f0ed370818a7684ca39368e,42,63),(0x549c8ecf5a4f7fa303db4fe07,42,64),(0x14ac37f3afad9f8b82073a964,43,45),(0x76d7beb3b2cc8225bbf248ad0,43,56),(0xe3541e73fa881d33653449c,43,62),(0x4dcc1cb9988a12c26431bfa6d,43,64),(0x2f23cb3fa50bfdaa493c12f89,51,51),(0x5b937c70165f9fa164a31503f7,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C04.N3337

namespace W113Vega13.C04.N3339
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3339
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3339.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xade09eb673a1e95306c300,0x110201000110,[.raw 2 0x35fdfd7 12 0x141013e013706013c020004]⟩,⟨2,0x104a8ccae02d6aa298cebc,0x1110210001111,[.raw 2 0x15f7f55 10 0x13e020c020006013702]⟩,⟨2,0x30fa91e7eb608f45a7a286,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x1a6f77d22bb295fc9b09bc,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13d0224020306012c02]⟩,⟨2,0x6ba529d581be18562d69c8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0xea34961f79a0f17e1ce94,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013602]⟩,⟨2,0x1a8e2986a6ff86935cd686,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380132012806012c02]⟩,⟨2,0xc0e00ccdd6b5d9a47b86e,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0x60e11c11241364197c5f0,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013d0224020306]⟩,⟨2,0x48e5cbc8b9547e48295562,0x111001020011,[.raw 2 0x357dff5 10 0x13502013d0224020306]⟩,⟨2,0x1cbffdd339f984172b2d58,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020136020b04]⟩,⟨2,0x3dae607a257dd1709ee5de,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013602]⟩,⟨2,0x4e1dab4aa1d852fa74fe90,0x1001010110200,[.raw 2 0x1f775ff 27 0x13d02194119390536012b14280221161f0a1d021602125a035017]⟩,⟨2,0x1734fd108220c9469391ce,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13202240223060128020b04]⟩,⟨2,0x32c888bc74cc4ad37fc20,0x1010010201110,[.raw 2 0x1df7f57 16 0x132022402230203080137020b020006]⟩,⟨2,0x2a8169b7ae68817ac0c8,0x1110010201111,[.raw 2 0x15f7f55 12 0x13e0223020c020008013702]⟩,⟨2,0x63a0649db2f752d8c55932,0x110101001210,[.raw 2 0x35ddf77 12 0x141013e013606013d020004]⟩,⟨2,0x26307d4b33b6459e1868b0,0x110101001211,[.raw 2 0x35ddf75 27 0x194119390536012b14280221161f0a1d021602125a035017013d02]⟩,⟨2,0x2c3680d97bccbd1bc7d34a,0x110210001110,[.raw 2 0x35f7f57 21 0x13e020541053f0a370a310a240219021806121411]⟩,⟨2,0x10bb8f254dba72f4603e8,0x1102111000,[.raw 2 0x3f5f57f 8 0x13602012e020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3339.length) := [(0x818cbae1afebf23dbbe812,3,38),(0x11c0046ff7616b638d014,3,39),(0x3cb7cbf2f2b98574255784,13,13),(0x162b6035b1c4fc04eb56b28,13,35),(0x7e99af7f06ea87080e5976,13,65),(0x38115ac977e957999e7a90,14,34),(0x1a51f354cfad7298115f38c,15,34),(0x759d5f2fb9a7dbaac76120,16,35),(0x12a12009736831fba6e671c,16,65),(0x25d8c056a0f98ef1cdf1c,18,43),(0x27aca0a66e7915d77bec20,18,57),(0x1c4a6cc6e5696c493128ff8,22,35),(0x7d3689715e5180012de300,24,57),(0x1b5b3b6f406b69da198208,25,63),(0x386dff44bcfe989530255e,25,65),(0x9a1b55c319378d9bb9ead6,26,50),(0x571cfe097ae41fe9c0ca18,27,34),(0x3577af249a93d097ecd850,27,57),(0xe232d7cafeb0e7da78db72,28,45),(0x394bd229abeb7e594e763c,29,35),(0x1c67fc4d8f5e05bdbdd110,31,44),(0x8abd904000c9f44010afa0,31,45),(0xae6d74955cb06c5d6b556,31,57),(0x2463d1cf57e771328ef563c,32,34),(0x566cabeb9e06075cfd6ae90,32,36),(0xde9e95c70fc4a9b07f13fa,32,45),(0xce992b23fcdfe8cf8e4c6,32,58),(0x39a860cec152d6eb997cb9c,33,34),(0xa6a6f8caf29b389a97b66c,33,35),(0x15ea74515f6e1a81427385e,33,65),(0xda27afa2fde6406a8d55c,34,38),(0x410afa5502ec8c8460b65c,34,49),(0x18e881a54e023df3027f43a,34,59),(0x3d60b79b06fb7c14c579178,34,61),(0x2cc9d6851c81d2bf3680e4,35,41),(0x5710095f6794a7f25e2250,35,43),(0xe22b697d4965f30ebb5d6e,35,51),(0x3079c371ff435a7a60bddb0,35,65),(0x3b65b3fba3f97f2c5ac3de,36,38),(0x646babb79288b0524f735a,36,43),(0x2660e20140cfaf984e11d94,36,64),(0x120df2af703a12fe867fb17,40,57),(0xac739379870498a028847,42,57),(0x11a867707729b759043f8,43,43),(0x557b764ea7da799644ee6d,43,45),(0x70f563503e4fb800da6e1,43,51),(0x5dfff2269cf30fd1b89d3,43,54),(0x4172a37879656244f4880,43,55),(0x183b7621e90c443641bf17,43,57),(0xbaefdfd90c08c9eb53ba0,43,58),(0x9f58bf7de6f9489f23ed,43,63),(0x18f32e2207798099e4d1b1,43,65),(0x896c36b607f934130f99d1,44,44),(0xb2be4fd9a8ebf0a5c0687a,44,62),(0x170a659b3566223ecdf40f1,44,63),(0x10dc96abc4f2fd123230763,45,55),(0x6686e9991c588c673732ae,45,63),(0x65340422f9c69ad13a828c6,46,62),(0x340db5a18b90191f967ef85,48,52),(0x2b8a168f70dc6667bf0d45e,48,63),(0xddf7cf90f4d7d9d0febc3c,49,49),(0x42d645fcd9f260869e00994,49,62),(0xb930174ce313f7f8a09765,50,59),(0x27843d5462b8e8c8bd291ef,50,61),(0x759a11c9c49982bf7cc4ba,51,51),(0x1b4e229685a7322ba194716,51,52),(0x377a6fcbf60e76978c03778,52,58),(0x1092bc07321879d634f3f22,56,58),(0x151768b9f566805681b40c0,57,59),(0x16f919dd8f67b0db45ef15d,58,61),(0x202b40a68dfb7e69dc71d01,64,64),(0x17bd83229ff70eb37219c1c,65,65)]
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
theorem conclusion : AffineWireTree.Solves t3339 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3339

namespace W113Vega13.C04.N3340
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3340.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa1f050f,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0xc097d69,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x741a1a4,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0x649e0a9,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13d022404012c020304]⟩,⟨2,0xa1040f,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13d0224020306012c02]⟩,⟨2,0x3e21f5f,0x1000120111101,[.raw 2 0x1fdf55d 8 0x13b022404012d02]⟩,⟨2,0xa55bcff,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013602]⟩,⟨2,0x2a992ba,0x1110012001110,[.raw 2 0x15f7f57 12 0x134020c0203060137020004]⟩,⟨2,0x46008,0x110012000110,[.raw 2 0x35f7fd7 23 0x13402193f19311e2f012b02210c170216161228035513]⟩,⟨2,0x135b4e,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13602012e0222020c06]⟩,⟨2,0x1d9d0d,0x1101211001,[.raw 2 0x3f5dd7d 10 0x1280201340222020c06]⟩,⟨2,0x1f1348e,0x1201111001,[.raw 2 0x3f7d57d 10 0x1280201320224020b06]⟩,⟨2,0x43dc523,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3340.length) := [(0x186d4a,0,0),(0x30daa6,0,1),(0x30da88,0,2),(0x30da68,0,3),(0x30da4b,0,4),(0x30daa1,0,5),(0x30dab2,0,6),(0x30dacd,0,7),(0x30dabf,0,8),(0x30da8a,0,9),(0x30dae1,0,10),(0x30dad2,0,11),(0x30daac,0,12),(0x4f03ee68,0,22),(0xc07b267,0,31),(0x5dfff933,0,51),(0x386b2c02,0,52),(0x1256bb08,0,65),(0x186c6e,1,1),(0x30d9f2,1,2),(0x30db8a,1,3),(0x30dca8,1,4),(0x30dbe6,1,5),(0x30daea,1,6),(0x30d851,1,7),(0x30daaf,1,8),(0x30dad3,1,9),(0x30d845,1,10),(0x30da26,1,11),(0x30db43,1,12),(0x186cda,2,2),(0x30db92,2,3),(0x30db4c,2,4),(0x30d8fa,2,5),(0x30d96e,2,6),(0x30dbf5,2,7),(0x30daa7,2,8),(0x30dbdd,2,9),(0x30dc65,2,10),(0x30dad2,2,11),(0x30d85d,2,12),(0x186d19,3,3),(0x30da08,3,4),(0x30da53,3,5),(0x30da8d,3,6),(0x30da7d,3,7),(0x30da7a,3,8),(0x30da5f,3,9),(0x30da9a,3,10),(0x30da9b,3,11),(0x30da7a,3,12),(0x3e085ce,3,25),(0x16bf5c04,3,26),(0xc91c843,3,28),(0x87aa2929,3,30),(0x2e75f19,3,41),(0x502e17ec,3,45),(0x2411aff1,3,52),(0x82c35975,3,61),(0x15835560,3,65),(0x186cd2,4,4),(0x30db38,4,5),(0x30db32,4,6),(0x30da7b,4,7),(0x30d9cf,4,8),(0x30d8e5,4,9),(0x30d9e5,4,10),(0x30d9dc,4,11),(0x30dba7,4,12),(0x186e16,5,5),(0x30dc9d,5,6),(0x30d904,5,7),(0x30dacc,5,8),(0x30d9ab,5,9),(0x30da4d,5,10),(0x30d790,5,11),(0x30d9ca,5,12),(0x186e0a,6,6),(0x30d860,6,7),(0x30dab9,6,8),(0x30d9d4,6,9),(0x30d975,6,10),(0x30d914,6,11),(0x30dbb0,6,12),(0x186a99,7,7),(0x30dcb9,7,8),(0x30df09,7,9),(0x30db20,7,10),(0x30e25d,7,11),(0x30d5aa,7,12),(0x186d01,8,8),(0x30d989,8,9),(0x30dab4,8,10),(0x30da2f,8,11),(0x30dd5b,8,12),(0x186c9f,9,9),(0x30db18,9,10),(0x30daff,9,11),(0x30de1d,9,12),(0x186ca8,10,10),(0x30dead,10,11),(0x30dd1e,10,12),(0x186ae2,11,11),(0x30dcdb,11,12),(0x1866e4,12,12),(0x10b669e,16,43),(0x2130e64a,18,35),(0x1fc5d3fa,18,63),(0x21b2bf66,23,57),(0x43492b4,24,57),(0x4684f0,31,43),(0x30c61605,31,57),(0x4130fad9,33,34),(0x52726e2d,33,36),(0x1833e518,34,40),(0x142113ed0,34,56),(0x4af1b27d,34,59),(0xbb113119,34,61),(0xc9bb9ea3,34,63),(0x9f54c6c,34,64),(0x25618972,35,40),(0x10addc1bb,35,50),(0x872d55b,35,53),(0x4c3e1b07,35,63),(0x6b7d4bc,36,43),(0x6bff958b,36,53),(0xd249be53,36,56),(0xb5d59d9d,36,59),(0xa0c7aaf6,36,61),(0x12778e36b,36,63),(0xed9e1848,36,65),(0x425fbdc,37,43),(0x2e5df8b2,40,65),(0x364c3d,42,43),(0x1c6b2a3,43,45),(0x2216a4b,43,51),(0x1169806,43,52),(0x5a4f7,43,55),(0x13aeb7,43,57),(0xbe4809,43,62),(0x6366aa,43,63),(0x4d03cfc,43,65),(0x2cd9e3ba,44,63),(0x82ad293d,44,65),(0x13f3ac2e,45,57),(0x6fb23d83,45,63),(0x7ab44eee,46,48),(0x2fd9cdb8,46,49),(0x1cefac58,48,57),(0xd20381ac,48,65),(0xe56b7b0,49,50),(0x17fd51b3,51,57),(0x3ecc9a98,51,59),(0x1856a529,51,61),(0x291b963d,51,63),(0x5738ff0b,52,57),(0x3eb9049,55,57),(0x46bcec19,57,57),(0x7ab4ecf7,57,65),(0x179e4050,58,65),(0xfd9d95b,63,63),(0x200874b5,63,65),(0x5f5e3f39,65,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x10e6aa,![0,3,-8,0,2,-2,-2,-40,11,19,9,27,-40]),(0xce321,![0,7,-16,0,17,24,21,-33,3,-8,-17,-40,1]),(0x282a23b,![0,4,-4,0,4,-1,-1,-1,-1,-1,0,2,1]),(0x4ab338,![0,12,-6,0,-15,-11,-3,40,-9,-9,23,0,7]),(0x604ac6,![0,2,-2,0,4,6,-1,-5,-4,-4,-2,-30,40]),(0xb27f3,![0,7,-14,0,11,-2,8,0,6,6,14,-40,-29])]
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
theorem conclusion : AffineWireTree.Solves t3340 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3340

namespace W113Vega13.C04.N3341
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3341
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3341.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x491de,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x305a6,0x110101001211,[.raw 2 0x35ddf75 25 0xf3e14390530012b0221101f061d021c021246032d15013d02]⟩,⟨2,0x22a9d,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,27553,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013d0224020306]⟩,⟨2,52083,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013602]⟩,⟨2,13045,0x1110012001111,[.raw 2 0x15f7f55 10 0x12e020c020306013702]⟩,⟨2,44102,0x1110210000111,[.raw 2 0x15f7fd5 12 0x13a0131012e022408013602]⟩,⟨2,0x2cb10,0x1001010110200,[.raw 2 0x1f775ff 25 0x13d020f3e14390530012b0221101f061d021c021246032d15]⟩,⟨2,10680,0x1001010111200,[.raw 2 0x1f7757f 24 0x13d02030401963e019639062b012a0a21781f3c1d02c50f]⟩,⟨2,8637,0x1110010200111,[.raw 2 0x15f7fd5 10 0x12e0222020c06013602]⟩,⟨2,21322,0x1112010001111,[.raw 2 0x15f7f55 12 0x13a0131012e020308013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3341.length) := [(18692,0,0),(37728,0,1),(38119,0,2),(38188,0,3),(38662,0,4),(38112,0,5),(38086,0,6),(38383,0,7),(38328,0,8),(38309,0,9),(38088,0,10),(37967,0,11),(37951,0,12),(0x1b5f41,0,44),(0x3d7601,0,45),(18910,1,1),(37991,1,2),(38144,1,3),(38608,1,4),(38125,1,5),(38049,1,6),(38165,1,7),(38252,1,8),(38281,1,9),(38158,1,10),(38121,1,11),(38165,1,12),(19068,2,2),(38096,2,3),(38195,2,4),(38181,2,5),(38169,2,6),(38072,2,7),(38201,2,8),(38250,2,9),(38155,2,10),(38090,2,11),(38118,2,12),(19092,3,3),(38157,3,4),(38158,3,5),(38211,3,6),(38186,3,7),(38165,3,8),(38155,3,9),(38159,3,10),(38172,3,11),(0x1b63a4,3,12),(0x2f5857,3,15),(0xc8bcc,3,16),(0x8dec8,3,17),(0x9a0bc,3,22),(0x11a0bc,3,32),(0x82848,3,35),(0x6c16bf,3,46),(0x1ba75d,3,56),(18947,4,4),(38109,4,5),(38153,4,6),(38003,4,7),(37968,4,8),(37929,4,9),(38182,4,10),(38383,4,11),(38365,4,12),(0x716e6d,4,34),(0x279c49,4,62),(19086,5,5),(38193,5,6),(38212,5,7),(38188,5,8),(38159,5,9),(38133,5,10),(38101,5,11),(38094,5,12),(19071,6,6),(38232,6,7),(38191,6,8),(38194,6,9),(38113,6,10),(38065,6,11),(38120,6,12),(19069,7,7),(38152,7,8),(38145,7,9),(38193,7,10),(38218,7,11),(38168,7,12),(19069,8,8),(38143,8,9),(38140,8,10),(38127,8,11),(38130,8,12),(19056,9,9),(38153,9,10),(38128,9,11),(38103,9,12),(19083,10,10),(38163,10,11),(38145,10,12),(19108,11,11),(38218,11,12),(0x39975,11,34),(19082,12,12),(86114,13,35),(0x5b566,13,52),(0xbde62,15,34),(0x1db767,15,36),(0x7a980,15,62),(0x1129e8,21,36),(0xcf4ba,22,62),(0x7f6e3,23,34),(11406,23,43),(21310,24,57),(70251,25,50),(0xa7c6c,26,50),(1315,27,43),(0xb47ef,29,34),(520,30,43),(23760,31,43),(0x3dce7,31,57),(12103,31,62),(0x145497,32,36),(1697,32,43),(0x1148a5,32,45),(0x4888f,32,57),(0x3cc10,33,36),(0xc8349,33,62),(31129,34,38),(16374,34,41),(0x2790a5,34,59),(0xe1777,34,60),(0x3867a,35,43),(0x1ab048,35,57),(0xd2e35,35,62),(0x23f76,36,43),(0x252daf,36,46),(0x92588,36,53),(0x209b5d,36,57),(0x24d014,36,62),(32704,43,45),(28670,43,52),(17515,43,54),(87029,43,56),(64333,43,57),(0x132812,44,46),(0x1611ab,45,55),(0x1378a5,45,61),(0xa3d37,46,48),(0xf59b0,47,62),(0x7ade9,49,50),(0x2f9a39,49,52),(0x48564,50,50),(0x4fb9f,50,56),(0xaddab,50,58),(0xd7581,50,60),(0x2ff03,51,61),(0x71ff6,51,62),(0x86269,52,53),(0xf3af5,52,57),(0x116678,52,58),(0x2ba81,55,58),(0xa662b,56,57),(0x2f18bd,56,62),(0xaf27d,57,57),(0x173f37,57,59),(40862,58,61),(0xed115,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1143,![5,-23,16,0,-40,16,16,7,18,18,-4,-32,-32]),(1674,![40,22,3,0,-28,3,3,-11,-8,-8,3,9,9])]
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
theorem conclusion : AffineWireTree.Solves t3341 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3341

namespace W113Vega13.C04.N3342
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3342
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3342.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x21135cc0231d7b041ca60fe,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0x5907b5d7398b2e3e2791be0,0x110201000110,[.raw 2 0x35fdfd7 16 0x13d013801370132012e0a013c020004]⟩,⟨2,0x16766c712d67c1f96652370,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x3be6d721ccc43bd82e11a,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013c02]⟩,⟨2,0x2a5d4d696da9992ccd1a624,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013802]⟩,⟨2,0x5d04f4180bc78d019aae96,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1380130012e06013602]⟩,⟨2,0x14c7fdf297332c58bf4ddf6,0x1110210001110,[.raw 2 0x15f7f57 16 0x13d013c01380132012e0a0137020004]⟩,⟨2,0x26b2159a6e01070157afac6,0x110201001011,[.raw 2 0x35fdf75 15 0x13d020539052e021d021906180a0b]⟩,⟨2,0x85a4471372a9812a664792,0x1012010000111,[.raw 2 0x1df7fd5 10 0x13102013a0136012e06]⟩,⟨2,0x162085edfc9ff580940702a,0x1112010000111,[.raw 2 0x15f7fd5 10 0x13a0131012e06013602]⟩,⟨2,0x19f870fb59e9a9aa661aed8,0x110101001021,[.raw 2 0x35ddf7d 21 0x13d020d2b0729012602ac230a1a78183c0d02c50f]⟩,⟨2,0x6586fe65feb9dabdb97638,0x1110010201110,[.raw 2 0x15f7f57 16 0x1380133012e022202030a0137020004]⟩,⟨2,0x9f362855ff461956c1982e,0x1001010111201,[.raw 2 0x1f7757d 14 0x13b02013d013801370132012e0a]⟩,⟨2,0x1fcfbe01c61ed58cc6c190a,0x1001010110120,[.raw 2 0x1f775df 21 0xd2b0729012602ac230a1a78183c0d02c50f013d02]⟩,⟨2,0xe194ecc9a958a6fba5ea2,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201380136013106]⟩,⟨2,0x34210d354e93dd50cdfc2d6,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380136013106012c02]⟩,⟨2,0x1c646c09f79b5cf3a4dd08,0x1001012110100,[.raw 2 0x1f775df 14 0x13b013801370133012e0a013d02]⟩,⟨2,0xa1d0e64cbd6fec71a6d5c0,0x100102111100,[.raw 2 0x37df55f 10 0x1380136012e06013002]⟩,⟨2,0x395b31a43aafce7c9c2210,0x1011010000210,[.raw 2 0x1d77ff7 10 0x132020138012e012806]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3342.length) := [(0x2025168e93ce9130a12132c,13,13),(0xab852a6b14e2a14fccb2b80,13,35),(0x518b4b9b8b15920b8b1964,13,43),(0x589d5e57568de19189b2a7a,13,53),(0x77609bdfdf15a7b4604e958,13,61),(0x3a1c896dbc69b18aaf15c8,14,43),(0x38e30cee247dfca8c62c874,14,57),(0x3322777723c642a18405fb4,15,15),(0x58323ab0c57395a780cb18,15,34),(0x6b26100a88389ae5b7e3158,15,35),(0xb01283eea00405279fb34e8,15,50),(0x344e15bb123d52de44552f4,15,59),(0x309c42ab935b6ab8d240598,16,52),(0xa1d6be4c9a94abcd34125ce,18,56),(0xec8f871cac3d6bf141c0b4,18,58),(0x403913a7d2aaba10ceffa0,20,52),(0x5ec26b82764a539d1fb00c4,21,35),(0x6c82b1980685c3951d68750,21,36),(0x5585e48961d7914372e6a2c,22,35),(0x4bd1939d6628f46e261960c,22,46),(0x150d6690a4e6b64f660b692,22,52),(0x50a07c0bde51a1eefaa920c,23,50),(0x5ad5c41d309e423e3a058c,24,24),(0x1266b1fa9e521340fdb7ba8,25,32),(0x418c4314b72cd006e2c3ac4,25,35),(0x11b80b559046501cd9befd6,25,48),(0x3212813ea387f155b617a48,25,49),(0x78c085a0cb92b397dd7538c,25,51),(0x467a295c51060f6d38a0846,25,53),(0x4c6698f6b8815297fc9f930,25,57),(0x5cd7b7002d1cb72b1f339dc,26,35),(0x2b869c27a6530f3c174f1ec,26,50),(0x2c64abdbb96c006fb0df8f0,26,57),(0x992ab885200eedeb8635814,27,34),(0x1ad92e72c1d7e35859e2612,29,45),(0x5e83be4040c598bf170ffb8,29,52),(0x85786930b485739e894747e,31,50),(0x6c7665b6e3185d39046d2be,31,57),(0x105098db5bfd65841e8874a4,32,34),(0xab62c58ba2862ac3d35e160,32,36),(0x10562f88480da24151f12,32,43),(0x7c7edafb7c8912ce034a054,32,51),(0x16d0ced1aa13042dc47a090,32,61),(0x9c1f203cbedeaef3e4f089c,33,34),(0xbe9832db94852db319feba4,33,35),(0x12aee465cabd233bd8e4ccc4,33,36),(0xd123576e3275611c0665244,33,61),(0xe7022d1dc74d3434b2e1a0,34,38),(0x19deb89e6f11b84b02c3eee,35,41),(0x23d22421c4dd283b6eec0d6,35,43),(0xb1918f2edb9987958c861d,38,61),(0x698a66b2f37a820e0f856e,39,61),(0x8546c984bae838e8ac8422,41,46),(0x1d4baef71ab467bf79c89f,41,53),(0x1c4421d2a5487fd6f0afee,42,50),(0x94b1a1104ecdc6ce76171,43,43),(0xaebb49f531607276b8faa5,43,45),(0xeba186cd9755f9fdd00a3b,43,50),(0x954595c70bf8b686ca689e,43,51),(0x9e8fc62d8987342e2b4bdf,43,52),(0x2ae87c696b82a6e6528540,43,53),(0x2a90a90edd894e7ce6c32bd,43,56),(0xa771ef43f5ce0457cdbd8f,43,57),(0x124c5b4bb7d92f775f1666f,43,61),(0x84a95040db6a3d1f91a0ba2,44,44),(0xf1b6e6eb94cd60d6ca645c,45,45),(0x63d9f0e79681ba7e78f72ad,48,48),(0x920a337605521f66b9c63ae,51,51),(0x84057f5ace232ecc7d124bc,52,58),(0x63665a95181bb78105140b6,52,61),(0xb43729ec72552d4efb470e,53,58),(0xd366aef5c93a2636a61f3ed,55,55),(0xe34b7d7a2abc4002bb83fbb,56,58)]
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
theorem conclusion : AffineWireTree.Solves t3342 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3342

namespace W113Vega13.C04.N3343
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3343.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x1f473d805da02,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0x1ef360a3da472d2,0x110012000110,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,0x79f4bc97c6f222,0x110201000010,[.raw 2 0x35fdff7 29 0x13b021931022a14210a1c0a1b1e1a4a1814170a12140f028e0001eb17]⟩,⟨2,0x1731418bf21c79e,0x110201000011,[.raw 2 0x35fdff5 26 0x13b020004012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x229e00e951dde,0x110012001110,[.raw 2 0x35f7f57 12 0x1340203040137020c020006]⟩,⟨2,0x1ec6763e41b258,0x110012001111,[.raw 2 0x35f7f55 10 0x12e0203040137020c04]⟩,⟨2,0x228b3929d1f3ec,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x3617d54062748c,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013602]⟩,⟨2,0x475a72860e0da06,0x110101000020,[.raw 2 0x35ddfff 25 0x13b02012a0329012703261e210a1f01a61a0a160a1202d413]⟩,⟨2,0xa94e4b206fbcb0,0x2011011000010,[.raw 2 0x3d75ff7 8 0x133020138020004]⟩,⟨2,0xcbc5a484e24de6,0x110101001020,[.raw 2 0x35ddf7f 19 0x13b0203040539052e021d041a021902180a0d]⟩,⟨2,0x2f4d502c9bbed2,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a0229032614210a1f1e1a66180a140a12029813013b020004]⟩,⟨2,0xde1ef20e474a0,0x1001210111101,[.raw 2 0x1f7755d 29 0x1931022a14210a1c0a1b1e1a4a1814170a12140f028e0001eb17013b02]⟩,⟨2,0x201d4793c23fc7c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380132012806012c02]⟩,⟨2,0x61ece8a07110b4,0x210011000110,[.raw 2 0x3df5fd7 8 0x13402013a020004]⟩,⟨2,0x12eba41d6cb10a6,0x110011000210,[.raw 2 0x35f5ff7 10 0x1340201380131012806]⟩,⟨2,0x418f2bb1158596,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201380132012806]⟩,⟨2,0x3a51e3d9b7e98e,0x110011001210,[.raw 2 0x35f5f77 14 0x134020304013801370131020008]⟩,⟨2,0x21b4679c5b66952,0x1001010110120,[.raw 2 0x1f775df 27 0xd2b0129072602ac220a1a3c193c183c0d02c511013b0203020006]⟩,⟨2,0x8c9001f64e9ab8,0x11011000211,[.raw 2 0x3d75ff5 10 0x132012e012806013802]⟩,⟨2,0x21edf121e4e8c1a,0x1012010000110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,0x16e812049136314,0x100102111100,[.raw 2 0x37df55f 10 0x1380136012e06013002]⟩,⟨2,0x31365e00c9f1e8,0x100102111101,[.raw 2 0x37df55d 10 0x138012e012806013302]⟩,⟨2,0x1415f47c03a06a0,0x1011012000011,[.raw 2 0x1d77ff5 10 0x1300201380136012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3343.length) := [(0xb4038689227945c,3,17),(0x19c6517ce4b6e94,3,18),(0x10ce0ec187114834,3,33),(0x36389fe9b3a196,3,39),(0x12725044d95dc6e,3,43),(0x34dfe08ff938350,7,32),(0x2fcfc83cda58aa0,10,25),(0x2c709e498c0cb2c,13,13),(0x12f22b4827e59b8,13,26),(0x24111eca9e9dd6,13,43),(0xf5c7ae9b929980,13,53),(0x330870ba9e043ee,14,57),(0x136708b5ea1e3d4,14,59),(0x487f556a5aad27c,15,15),(0x3e4e4fb3bc6c04,15,22),(0x154f0e332f2de54,15,24),(0xaf4ec48dcace02a,15,40),(0x71896daec1c9d96,15,49),(0x6833ca99107a016,15,50),(0x1a4c893219d5034,18,18),(0x7f0bae4fd592a96,18,56),(0x21ec0e4b57dbb82,18,58),(0x37742f9cfefd4,21,59),(0x69997ac4a8d6f0c,22,52),(0x23d68176cfd6882,23,49),(0x45c2f94dd90068a,23,50),(0x883e1a1431a1678,23,59),(0x984c56b87929f0,24,24),(0x18b4171cc98543e,24,52),(0x803b475ab26b23c,25,35),(0x278d871754de952,25,48),(0x37828ea132e31b8,25,49),(0x2b95e55c3228778,25,53),(0x18565d3ecc1577c4,26,35),(0x288ea9b396ebc76,26,53),(0x1cc954b4956b240,27,59),(0x32316ebb9d34f14,28,34),(0x46b7b544ecd2b2e,29,59),(0x44b947c8ee3f0c,31,32),(0x2ccea15c17f5612,31,46),(0x612981ed34b694e,31,49),(0x200184b3fb766ba,31,59),(0x55a99a700411324,32,34),(0x196c73822c106d8,32,35),(0x9ff2044adb9830c,32,36),(0x8f42db334dc61a,32,52),(0xff49ce309b476b0,33,35),(0xc3559e80dccce92,33,59),(0x24cbf7e616b55cc,35,38),(0x3c934af145462,35,39),(0x173748aab5e4d64,35,41),(0x936b61f0095328,35,43),(0x3e5ab0503d53f9,38,52),(0x157e28fbb04706b,38,59),(0x3bdc6f316663,39,52),(0x8565276e891a4,41,49),(0xc15e77db885400,41,59),(0x11459c94e8f9f6,42,50),(0x141f2f5d2f2873,42,59),(0x53a3cfd458ff22,43,50),(0xd074d706db631c,43,52),(0x10a1e869f007f31,43,56),(0xfbbd824588d417,43,57),(0x9ff2cbff1b2f219,46,57),(0x2ccbf13e8432030,52,57),(0x8ac3302d432f0cd,55,55),(0x109684849da8262,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3343 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3343

namespace W113Vega13.C04.N3345
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3345
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3345.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,50377,0x211011000010,[.raw 2 0x3d75ff7 8 0x12d020138020004]⟩,⟨2,0x33fdd,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0x263fc,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013802]⟩,⟨2,29326,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x198b2,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,34207,0x2100100111101,[.raw 2 0x37df55d 8 0x138020004013302]⟩,⟨2,27537,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020138012d012806]⟩,⟨2,0x2636b,0x1110210001110,[.raw 2 0x15f7f57 16 0x13a02380131012d02240a0137020004]⟩,⟨2,15362,0x1110210001111,[.raw 2 0x15f7f55 14 0x13a02380131012c02240a013702]⟩,⟨2,70416,0x1110010201110,[.raw 2 0x15f7f57 16 0x13a02380133012e02220a0137020004]⟩,⟨2,4393,0x1002100111101,[.raw 2 0x1fdf55d 10 0x1380131012806012d02]⟩,⟨2,3526,0x1102110001,[.raw 2 0x3f5f5fd 14 0x137020004013a02380133012e08]⟩,⟨2,49418,0x1102111001,[.raw 2 0x3f5f57d 10 0x1280201380133012e06]⟩,⟨2,84665,0x1010010201110,[.raw 2 0x1df7f57 20 0x13a01380132022402230a01380137012c020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3345.length) := [(8416,0,0),(16810,0,1),(16834,0,2),(16862,0,3),(16815,0,4),(16839,0,5),(16893,0,6),(16800,0,7),(16833,0,8),(16827,0,9),(16850,0,10),(16833,0,11),(16794,0,12),(9032,1,1),(15840,1,2),(17404,1,3),(18257,1,4),(16476,1,5),(16498,1,6),(17280,1,7),(16075,1,8),(16253,1,9),(16384,1,10),(16639,1,11),(18416,1,12),(8618,2,2),(15828,2,3),(16225,2,4),(16856,2,5),(16752,2,6),(16712,2,7),(17313,2,8),(17449,2,9),(17246,2,10),(17011,2,11),(15170,2,12),(7860,3,3),(17783,3,4),(16756,3,5),(16878,3,6),(16636,3,7),(17066,3,8),(16986,3,9),(16432,3,10),(16571,3,11),(16188,3,12),(0x63d279,3,36),(9522,4,4),(16051,4,5),(16119,4,6),(17459,4,7),(15670,4,8),(15608,4,9),(17341,4,10),(17660,4,11),(18031,4,12),(8763,5,5),(17417,5,6),(16253,5,7),(17183,5,8),(17116,5,9),(16256,5,10),(15755,5,11),(17121,5,12),(8781,6,6),(16391,6,7),(16997,6,8),(16994,6,9),(16401,6,10),(15787,6,11),(17503,6,12),(8595,7,7),(16693,7,8),(16663,7,9),(17110,7,10),(17693,7,11),(16414,7,12),(0x11b8f2,7,50),(8655,8,8),(17226,8,9),(16702,8,10),(16800,8,11),(16595,8,12),(8615,9,9),(16667,9,10),(16760,9,11),(16533,9,12),(9063,10,10),(18085,10,11),(15324,10,12),(0x5683cd,10,35),(9585,11,11),(15147,11,12),(0xb1f2d,11,34),(28028,11,43),(0xb20d8,11,49),(0x4c5b47,11,56),(9269,12,12),(0x30d73,12,43),(0x284355,12,49),(0x29bb93,12,50),(61275,13,34),(0x5c9d9,13,56),(0xa98ae,13,58),(0xf10b7,15,34),(0x280be6,15,36),(7995,15,43),(0x1104fc,15,58),(69489,16,34),(3609,16,43),(4814,17,43),(18173,18,43),(0x5e921,18,57),(4039,21,43),(0x25462,21,58),(0x40b36,23,58),(0x41d46,27,58),(0x41d64,29,46),(29320,29,52),(0x1d3cb,29,57),(16503,30,43),(0x223b6,30,58),(10994,31,43),(2519,32,43),(8284,32,51),(0x3982c,32,58),(3305,33,43),(0x1cbe61,34,34),(0x178dae,34,36),(0x23857a,34,46),(0x5f6941,34,50),(0xf6e64,34,56),(0x3726b8,34,57),(0x3baa54,35,36),(0x21197,35,53),(0x5a9140,36,36),(0x1e44dd,36,46),(0x5162d3,36,50),(0x376f70,36,53),(0x9a60a,36,56),(62090,36,57),(685,42,43),(0x42ce6,45,57),(0x27964,46,53),(0x7ed36,46,58),(0x571cc,49,49),(2845,49,50),(0x254af,49,51),(0xb17cd,49,52),(0xf240f,49,57),(0xab2c1,50,50),(0x2a3d4c,50,52),(0x2609ef,50,57),(0x5f6ed,51,56),(0x1924b5,52,53),(0xe2a75,52,56),(0xf6926,52,58),(0x9b655,56,56),(0x62c79,57,58),(0x770b9,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(52557,![0,1,0,0,4,-2,-2,1,-2,-2,3,4,-2]),(31,![0,6,2,2,40,-21,-21,13,-16,-16,35,37,-24]),(519,![0,40,-35,8,40,-2,-2,2,-13,-13,-23,-17,40]),(655,![0,7,-23,-40,16,2,2,-10,14,14,-11,-11,-36]),(89915,![0,1,0,0,0,-2,-2,2,1,1,0,4,-1]),(664,![0,6,0,2,1,-19,-21,20,6,6,1,40,-15]),(55925,![0,1,0,2,1,-1,0,1,-2,-2,1,1,4]),(1316,![0,10,2,16,9,-10,3,13,-19,-19,7,8,40])]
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
theorem conclusion : AffineWireTree.Solves t3345 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3345

namespace W113Vega13.C04.N3349
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3349
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3349.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x48542b53cd87bb7d935520c,0x1011012000011,[.raw 2 0x1d77ff5 10 0x1300201380136012e06]⟩,⟨2,0x5bee1888aed8a235d95ca0c,0x1001010100120,[.raw 2 0x1f777df 35 0x7d3d193a32371933192d022b022701962332220a191418141001c81901350224020306]⟩,⟨2,0x1952e8274cf41f73877f7d4,0x1012010000111,[.raw 2 0x1df7fd5 10 0x1310201380136012c06]⟩,⟨2,0xa239ac5c3e38da986b4922,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1380131012c06013602]⟩,⟨2,0x660aa62feee142d70ad860e,0x1001020000111,[.raw 2 0x1f7ffd5 21 0x13d0205390a2d14240a230220021c0217040f0f11]⟩,⟨2,0x7b4f7d3e0d05ae70bd44a,0x1002010000111,[.raw 2 0x1ff7fd5 27 0x13d0205381e361e35052f0a2d01260220101c02140a10020f4b17]⟩,⟨2,0x29a8042123cd9d0b856c0b4,0x1001010001211,[.raw 2 0x1f77f75 31 0x13d020304643c01af3a01af3701af3101af2e042a0b29282102a22005d513]⟩,⟨2,0x2b89997ecafeb7e84baf6e0,0x1010010201110,[.raw 2 0x1df7f57 16 0x13202240223020308013a012c012806]⟩,⟨2,0x3fb46970bcce4e672f0526,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13a02012c020304]⟩,⟨2,0x6d186210c37826ce7a4b5c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x4efd6fab02227c4812bced2,0x111001020011,[.raw 2 0x357dff5 10 0x13502013c0224020306]⟩,⟨2,0x49039049c4ee65985a100a4,0x1011021011,[.raw 2 0x3f75f75 8 0x13902013a020a04]⟩,⟨2,0x26ec0cc4998b8e968ed36e6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x31b4b56cd1e5028731cf1a,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1380130012e06013602]⟩,⟨2,0x334c513af359802bcfa3d08,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13c022404012c020304]⟩,⟨2,0x133e3ed1c2b38a68bec414c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0224020306012c02]⟩,⟨2,0x991d52083231ebe18b1d7e,0x111001010021,[.raw 2 0x357ddfd 33 0x13502643d0a39143846360a341433012b01c8246423041806172610500301871b]⟩,⟨2,0x2e3b7767c453612305f4616,0x1010010100120,[.raw 2 0x1df77df 39 0x1320224022306643d01a539019b3837365a2d042b46245a222c1f6a1d54120810028e0302ed1b]⟩,⟨2,0x423ddcb612e8b47695e9178,0x1110210000110,[.raw 2 0x15f7fd7 12 0x1380132012c022408012802]⟩,⟨2,0x167ff42af82429ac91f554e,0x1000110100120,[.raw 2 0x1fd77df 36 0x18c3d143a55370f3614341433012b0298247823081908180217321001b91b0135020304]⟩,⟨2,0xcb63ff5c50d39d46993368,0x1000110101120,[.raw 2 0x1fd775f 33 0x643d0a39143846360a341433012b01c8246423041806172610500301871b013502]⟩,⟨2,0x87e7ba8c758e026ea9ea4a,0x1201111001,[.raw 2 0x3f7d57d 12 0x1280201380132012c022408]⟩,⟨2,0x12b0026c048cbebd8bbc8f8,0x1101210001,[.raw 2 0x3f5ddfd 16 0x13702000401380133012e022202030a]⟩,⟨2,0x54e295bcfa12f7928d35c6,0x100100111120,[.raw 2 0x37df55f 23 0xf391e380a2d012b14241e22021e021d041c1e13013002]⟩,⟨2,0x65cc5ac90300d3e6844202,0x101101010021,[.raw 2 0x375ddfd 38 0x373d553a55391e37322d022b28243222181f381d02132a12021001c31b013202240223020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3349.length) := [(0x2007ff1c86187c396f9752,3,38),(0x7711452d25e413e1caf4e38,13,13),(0x548b06978271701f6915f2,13,43),(0x2016fdc938046d9c1124612,13,51),(0x4fb550ec82fc90bc84d899e,13,57),(0x1cd06f97d393e2d37d815c6,14,51),(0x11e679771a4a0e2bd1d2458,15,15),(0xee01f417bddf86da1ba3dc,15,31),(0x277f34484cfa348c8e1bb98,16,22),(0x307e3d5f3bbb7993e3a90be,16,57),(0x10d5f88a1d8b994c0316feb8,17,51),(0x10c8239025b0eb8e661d0e96,17,58),(0x677331e49c231f420ff9940,18,18),(0x1ec9b3b97281afcd32c49ac,18,32),(0x9ea4dfa64686901a9ff24a,18,43),(0x568bdb226f11427fc799a86,18,58),(0x3e370f0b0c566c3e806b6e4,22,25),(0x11cf45cd39f99e3c5ab83d44,22,34),(0x6ba4b6ed962738a4fea28fc,22,36),(0x1be34c796a93de8e123d19a8,22,52),(0x543e997c8aa9f1f25c9998,23,24),(0x1747dd850bfc62e51cc2c8fa,23,61),(0x304d1c0ef13a22d2e8d1860,24,24),(0xac4156459293833dcc3510,25,61),(0x2a0df44b37d98ad536f6080,26,51),(0x968538659da6c92f48bdd3c,26,61),(0x9f6aa1d905f9217909b133c,27,36),(0x75ff659c2bd47ecd189dbbc,28,36),(0x4ba42958fbef1bb5804bd8,28,45),(0x325bdd7ff4b1dbd77833bea,28,52),(0xe476b5ae2369579f1c8da2c,28,55),(0x24ee1e3824cdbb866a52ed8,29,29),(0x208ba3b9825ced67165820c,29,31),(0x7044e0165c803073bdb0ab0,29,45),(0x5dc9d1206efc10275d4d8b4,29,51),(0x22af7f70cc3db1af59c5b9e,29,52),(0x14acd1f03290c00b8f0e438,31,33),(0x7cf7632712e0811222099c8,31,50),(0x2ad0b354290919035bdaae6,32,58),(0x15ab0e1c293d3af3944891e4,33,36),(0x9278d687a782e3279a6a7a,33,51),(0xc27df02ba95d4da473d4f26,33,52),(0xf6e835c58400e22e1b64a6,34,41),(0x8503a1b2f4a9e78a70dcc9a,35,38),(0x8870eea6f2531b96f7ee92,35,39),(0x3d7da6f1f6f9ab3c0918ddc,35,41),(0x431a95000de8aabeab38a6a,35,42),(0x16fd6de941ddaf40d12d054,35,43),(0xd7cf76c3492c34b1807eb0e,36,38),(0x7553cfd3a347c9a013cf5c4,36,41),(0x3981615e0bcd4d6a13d9940,36,42),(0x4e5d400e2a399d030f5b984,36,43),(0x192d13c59a4709e5f3e7bf6,38,45),(0x13d674d8db9c7c67ca0a53d,39,45),(0x967cf0a381b0d1c0298409,39,57),(0x2e625badab50e30225ae8ee,39,61),(0x9a5cb8ea345a1864e9aa43,41,57),(0x44b0ffa55a1ceb9f95dbecf,41,61),(0x693fdf5cd5809ae2ab1612,42,45),(0x7eeebd70c0b968c22fef7,43,43),(0x11a12d46d4d6c00b5c1dde5,43,48),(0x8557aba046077f56fa48e3,43,51),(0x2058e6f353522fb2356e824,43,52),(0x4f93c829f168eaeb26a86c,43,56),(0x2899f7adc22f30537c61108,43,58),(0x381eb194d30fa49248b5af,43,61),(0x171b04f33fa819268404a8fa,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3349 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3349

namespace W113Vega13.C04.N3353
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3353
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3353.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x49377deef4236b357c13b470,0x1001010200110,[.raw 2 0x1f77fd7 17 0x1940193c012b01273222320b013d020004]⟩,⟨2,0x2c51e1947529c1f76313b0,0x1011010000210,[.raw 2 0x1d77ff7 10 0x132020138012e012806]⟩,⟨2,0x174b88e7c81a357c193496c8,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1310201380134012806]⟩,⟨2,0x20509476b8b0e5c014ade590,0x1021010000111,[.raw 2 0x1f77fd5 6 0x13102013d02]⟩,⟨2,0xef60a8e65003b0cc82f3858,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1380131012c06013602]⟩,⟨2,0x261c59a86a5e015932eb304,0x1112010001111,[.raw 2 0x15f7f55 12 0x1380131012c020308013702]⟩,⟨2,0xfbcd3432634bd955c8579a0,0x1011010001211,[.raw 2 0x1d77f75 12 0x131020304013a0134012806]⟩,⟨2,0x1745bb4a4d3d016a45844c50,0x1010010201110,[.raw 2 0x1df7f57 16 0x13202240223020308013a012c012806]⟩,⟨2,0x109e5efe7e38781ffb1ee064,0x1001010100021,[.raw 2 0x1f777fd 27 0x140022204193d193919381933022b012701261e210a1d0a0f6415]⟩,⟨2,0x8ec65a26feb518c3baca500,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0xedfa8d732e4897aae9e8cc4,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x48e98ed406d87538f4fb560,0x1001010120100,[.raw 2 0x1f777df 10 0x13c0201350224020306]⟩,⟨2,0x65edfcc66c7341f25cae1f0,0x1001010121100,[.raw 2 0x1f7775f 10 0x13c0203040135022404]⟩,⟨2,0x1808439071b4d7848bbdb42c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0224020306012c02]⟩,⟨2,0x5a12c25617bd6b577c9aea4,0x1001010101021,[.raw 2 0x1f7777d 29 0x1400222020306193a193719341933022b012901261e210a1d0a0f6415]⟩,⟨2,0x3f3e52a9efe5576a886f2f4,0x1100010200110,[.raw 2 0x17f7fd7 16 0x14001380134022208013d0131012806]⟩,⟨2,0x3eae27e97f419727834e22c,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013c0224020306]⟩,⟨2,0x9c98a3404dba3eba4c6cba4,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0x2edb0aea9da9487a4847a58,0x2001011000011,[.raw 2 0x3f75ff5 10 0x14002013d0138013106]⟩,⟨2,0x3328b271afb284cb162f5510,0x1001012000011,[.raw 2 0x1f77ff5 24 0x14002012a022903261e2166200a1e141a0a160a12029813]⟩,⟨2,0x32b16770782f178a9cd73c18,0x1001011000021,[.raw 2 0x1f75ffd 23 0x14002193d022b0f220a1d071c071a07100a0f0f033213]⟩,⟨2,0x130876f5b041ed156f98b1d8,0x111001020011,[.raw 2 0x357dff5 10 0x13502013c0224020306]⟩,⟨2,0x59784a68bb74182ab19c54c,0x111001021011,[.raw 2 0x357df75 10 0x135020304013c022404]⟩,⟨2,0x26d9ec7047c25ce332727bec,0x110101020011,[.raw 2 0x35ddff5 10 0x135022404013c020304]⟩,⟨2,0x10099757487170f62eb7cb5c,0x1000110120100,[.raw 2 0x1fd77df 10 0x13c0224040135020304]⟩,⟨2,0x10d22bb034ee0676b2353c64,0x1100100120100,[.raw 2 0x17df7df 10 0x13a02013d0139013106]⟩,⟨2,0x6963a23a6dfd535a73a6294,0x110011000210,[.raw 2 0x35f5ff7 10 0x1340201380131012806]⟩,⟨2,0x125a57fac68f8cc7bba01174,0x1100010101120,[.raw 2 0x17f775f 20 0x14001380134022202030a013501320128022408]⟩,⟨2,0xe46fef0f61e8c84126c7ad8,0x1101001010021,[.raw 2 0x177ddfd 29 0x140013801350605390f360a340f32282428220220041f04160a031915]⟩,⟨2,0x574ebf1a68a0058a24237bc,0x1101211001,[.raw 2 0x3f5dd7d 31 0x128021940193f233a233405311e30192e012b46236e221010140f020d7d1b]⟩,⟨2,0x7d320cbd744c87eef79b5c0,0x1001100110201,[.raw 2 0x1f5f5fd 12 0x13a01310128060134020304]⟩,⟨2,0x166957d4620fddceec92b970,0x1201110001,[.raw 2 0x3f7d5fd 16 0x13702000401380131012d022402030a]⟩,⟨2,0x93d8d2dd5c2f34a47ba2f88,0x110121000011,[.raw 2 0x35ddff5 10 0x12c022404013c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3353.length) := [(0x55649d825d754a6f13d1d98,0,41),(0x1857c03ac29a26e6fa49990c,3,41),(0xb7ff554eda2c30ca63b0b60,13,13),(0x24c0c07f673500d2f7357550,13,29),(0x18c527257deb6e0ea5ee6,13,43),(0x3454e0005a86ed86e3057aec,13,62),(0x375fa733cfba8f40107a6670,15,15),(0x16e28c932d2a331144b36138,15,31),(0xb978db5969007effe3a29c6,16,43),(0x3f7a47933659ea2e3be85148,17,58),(0x396f9fe20bb760c8470e1f4c,17,64),(0xca6d50108aa37de51f7230,18,18),(0x26a1065dec1c7461a396b588,20,57),(0x3a0408a6e4c45926d5d73890,22,22),(0x400289e9fe2a1319972e6b50,22,46),(0x188eec3e2d494f222bbb2850,22,64),(0x2052b30dcaa178cf2c8b0c18,24,24),(0xad285204776a1ed9bac3da0,24,26),(0x7708f1c4eed46883a34aed5c,25,49),(0x6a89b6753ad6c2082160be0,26,26),(0xd2cca4df6110ebbd10d9a7d4,26,56),(0x10f98ea9f886bdd0addd9c078,26,64),(0xa1a25b1344dd727079f243c,27,52),(0x336db7dc777835bb15c3de64,28,52),(0x14f1f608d647cd7714e59bc0,29,33),(0x2252ff4226e354c3baa77ec8,29,36),(0x252c7ca9669ca4a84ddb7f8,29,41),(0x1597038ab603bb15495c1148,29,51),(0x1b7a6de8b4f7dcaf580caaf8,29,64),(0x732e0417b2693b6272ad9b0,31,31),(0x24ed050e1a4b9d3728e20dd8,31,32),(0x2a791c7a4159e5266302d98,31,43),(0x29060271909487ef9bde571c,31,49),(0x32e9db9ef36a886422c8c84c,31,50),(0x64c78a1972cd8ac572969808,32,32),(0x230f86c9a6ce0150517c690c,33,63),(0x44b228e18da9254b3d1c7588,34,38),(0x2ec0157e5f6d14bd127ef224,34,41),(0x29f2a14bb56e65f96af7084,34,42),(0x29ce6032e0e09bcde5e5ebc4,36,38),(0x163075e7148c91d9cc39b198,36,42),(0x20b9135f8d43fb0a5a7e9c8,36,43),(0x53d997cd5d799e9fed65afa,38,56),(0x2c2ce28e26235c7e9b8ce8c4,38,64),(0xb45d0db7f36635b799de30c,39,45),(0x1cfea1a2f09fae7fc8ca0e4,39,57),(0x972d7cfcb37980f0b31f6f,41,43),(0x1217af4ebd13d3efaf00d096,41,49),(0xc46cf1f8b9b1ae99f673ebc,41,57),(0x9c9a281d2f31a8666d7de5c,41,64),(0x553831e1ea7d6b38827c23,43,43),(0x131ce6dd3852fbf7c9992195,43,51),(0x4e930aa781ec145e7dcc596,43,52),(0x13b4757b09811b4bda088985,43,58),(0x5d16ca1002ea39b2563eed6,43,62),(0x69f1017cc4d02804ec01bd,43,63),(0x6933fcb93029f5191a2fa69,43,64),(0x184897c28c8683fcc03a41f2,54,55),(0xba905223cf44f79c84e72a46,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3353 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3353

namespace W113Vega13.C04.N3355
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3355
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3355.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 32 → CachedRows.Data := ![⟨2,0x4ae4d3e55d8747b0745a86,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013602]⟩,⟨2,0x9d991e56f4a96cbc63f084,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013c0224020306]⟩,⟨2,0x2b91e1164f956f6eab2348,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0xad3ac7c030c60b49399f7a,0x110001000211,[.raw 2 0x35fdff5 24 0x14102012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xd8875500cfd64834f3d906,0x110001001211,[.raw 2 0x35fdf75 27 0x141020304193c193a19371931012b01290a1b14180a170a0f6415]⟩,⟨2,0x117aa4a0f1312062b3cb716,0x111001020011,[.raw 2 0x357dff5 10 0x13502013c0224020306]⟩,⟨2,0x22e5ab456e6fb1fcdea8,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1320224020b06012802]⟩,⟨2,0xd481de86c763036a3bf66,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13a02012c020304]⟩,⟨2,0x2304cbf25b1c123454ee16,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0xf1367142f9302b86693d30,0x110101000210,[.raw 2 0x35ddff7 38 0x1e14101e14003f43f01fa3a03db3701fa320b2b012a03f424142002ac1f0a1d088119013b02]⟩,⟨2,0x28627bf0f09fece1358ee4,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x4e476ba81f2b1607a30a92,0x110101021010,[.raw 2 0x35ddf77 14 0x140013f0139022408013c020004]⟩,⟨2,0x129d70bed2d237902caa010,0x110001000121,[.raw 2 0x35fdfdd 25 0x14102373f5039192f01296e246e220a1d0a1a201814106915]⟩,⟨2,0x7c4b0d488ccc8c87d2f834,0x1000110121100,[.raw 2 0x1fd775f 10 0x13c0224020306013502]⟩,⟨2,0x8fee25af7122e9aa166fb2,0x1101001010021,[.raw 2 0x177ddfd 31 0x13f013a01390200080540053914360f340f3232242822041f06160a031e15]⟩,⟨2,0x63c275c7819b28e8bcf9cc,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13202240223060128020b04]⟩,⟨2,0x14a3b7f6c8acac45f00b50,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020136020b04]⟩,⟨2,0x216ea5ee5531b9ef7c9b7e,0x1010010201110,[.raw 2 0x1df7f57 16 0x13202240223020308013a012c012806]⟩,⟨2,0x9ca8ff3aa2962dcbd15f44,0x1110010200110,[.raw 2 0x15f7fd7 10 0x1340222020c06012802]⟩,⟨2,0x22374e28fda97283b02104,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013602]⟩,⟨2,0x4344a454baa540af6d8508,0x1011010000211,[.raw 2 0x1d77ff5 27 0x131020541053c0a3a05390a380f3605340a230220061f02121917]⟩,⟨2,0x886e3d30ebfeee9bd8c08c,0x1102110000,[.raw 2 0x3f5f5ff 8 0x13702013e020704]⟩,⟨2,0xe4cd6b419d5df50a36b1e8,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380132012806012c02]⟩,⟨2,0x3219a98f618b8a5a299612,0x1110110000120,[.raw 2 0x15d7fdf 16 0x1320224020b06013e01390137022208]⟩,⟨2,0x1b730ea60f0b81489ef2be,0x1110110001120,[.raw 2 0x15d7f5f 25 0x1320224020b0203080141013e013a0239023701300422020f]⟩,⟨2,0x3941b4deb12b5f137a368,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13a0139013006014002]⟩,⟨2,0x8f7f0ca13957288d92b9e,0x1110100100120,[.raw 2 0x15df7df 21 0x541053f0a3a05370a24021d041604100f11013902]⟩,⟨2,0x141c84b86b645812068404,0x1201110001,[.raw 2 0x3f7d5fd 14 0x13702000401320224020b020308]⟩,⟨2,0x254c7f6995df9593a27830,0x1110100120100,[.raw 2 0x15df7df 8 0x13a020a04013902]⟩,⟨2,0x1ae2b4d904f2e6784a7626,0x1011011021,[.raw 2 0x3f75d7d 21 0x139020541053f0a3a05370a24021d041604100f11]⟩,⟨2,0x458527a8cff5e05481ac2a,0x1011021011,[.raw 2 0x3f75f75 8 0x13902013a020a04]⟩,⟨2,0x1073872c2b82ac2940bcbe,0x1001010110021,[.raw 2 0x1f775fd 33 0x13a013901300222080f4119402d3f053e14382d361432012b28241c1f1e035a17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3355.length) := [(0x1700db4fa0ef5a8dc161ce,3,41),(0xd8220eb7340d35e68c619c,13,13),(0x3bf45006fc2f1bf9fabdc4,13,22),(0x2f4b98f72d62b526300824,13,62),(0xf5b3ebfd68a673e0a3fe9c,15,15),(0x6dea9d4382d0f962fc3968,15,26),(0x17a4370d6905bc1396ca0c,15,33),(0x7932218f92a27bf291574,15,43),(0x9b8ed9cb2c08a6c6ff475c,16,22),(0xb4a81a742d85f73f95622c,16,33),(0xc71e806da91b7c414caae,16,43),(0x61e285ba6b7b39bc366f1c,18,25),(0xb273cf1beee5de12ea6c68,18,55),(0x326f3bd018393dae6bb70a6,18,58),(0x119ff436b32af5b265e9a08,21,45),(0x2ba98d640d87901513ac20,22,22),(0x2b2214b741fc9a21824904,22,25),(0x36f8ef982b18a8e16f4e80,22,50),(0xb3d9f5cdf245c08cfaa06,23,45),(0xdd3ec08418d4fb6d09860e,23,55),(0x171c972cf53c4173a4754e,23,63),(0x2cc6c9e0353cdb7e76366f0,24,24),(0x72a0a777ba05880a5ac95c,25,49),(0x4d85d9e43ebdb1d171cc326,25,63),(0x6534dca7e8af45617c95f8,26,26),(0xee94825b769f9fac81b532,27,51),(0x3b8cae588ef1254b2e0ae0,28,32),(0x2de295956086392a569868,29,32),(0x10568366a2ad98abfea738,29,52),(0x1b5ec1eda12253fdb0da1a8,29,61),(0x7accfe69b2bd98e2c338f0,31,32),(0x1f913d9034d8daa3723ec3e,33,63),(0x3cffcfbf4e33ab600dca22c,33,65),(0x1992cc53b830f82d6b1dd82,34,38),(0x1b601bd36055572ce29e3a4,34,41),(0x9c3667e933d11622e6c762,34,42),(0x8b3c8a5ab584641dc16e58,34,43),(0x1cdaf2287c2b4573c8ca48a,36,38),(0xc75b716c29129f3c22c4e4,36,41),(0xb2ea3750e380bd0f732bba,36,42),(0x68d05b1708f05b98969f02,38,45),(0xab72fcebe95361faa12152,38,63),(0xc28dab46bd1e0f5127cdd,39,50),(0xe447145f309c0e683b7af,39,54),(0x1fe65126260d001e1a2840,39,57),(0x873f05c2d8c63ce7f43336,39,65),(0x1893d551ac3dae6d4990a2,41,48),(0xbc19df6a715d7bd52205b,41,49),(0xe344d28fcfb30a9479c216,41,57),(0x1c014b09449969239e74f8,41,63),(0x10447b4ec9bade67459b670,41,65),(0x2f6b0184ac29197941d7d0,42,50),(0x18506f51a0c60256ad3ebf,42,55),(0x224e7a0c9ffab78411bb5f,43,44),(0x15f47fa2a1c0ee7a37f197,43,45),(0x514f46caacfca49c107395,43,50),(0x3b1e853e2abc4891a7c57b,43,56),(0x30ef382179c0fc44c12daa,43,58),(0x33167f25dcf1944ebbd74c,43,63),(0x32201706706c59c14577734,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3355 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3355

namespace W113Vega13.C04.N3357
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3357
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3357.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x332a4d34b7079d890f734,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0x41b1df7e01a2098c5f5fc,0x110012000110,[.raw 2 0x35f7fd7 15 0x134020141013e013a01300228020b]⟩,⟨2,0xbe8e2fb28cb27ef024f8,0x110012001110,[.raw 2 0x35f7f57 12 0x134020304013a0130012806]⟩,⟨2,0x6c2b07a87aa711377218,0x1110210001110,[.raw 2 0x15f7f57 14 0x1320224020b0203080137020004]⟩,⟨2,0x2e9f78287408a54af78c,0x2100100110100,[.raw 2 0x37df5df 8 0x13a020130020304]⟩,⟨2,0x81404ce2c99c3622c4a4,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x11e550f23dad415de768,0x11011020010,[.raw 2 0x3d75ff7 12 0x14201410135060138020004]⟩,⟨2,0x57a9bd687f7d7d553754,0x11011021010,[.raw 2 0x3d75f77 12 0x1400139013306013a020004]⟩,⟨2,0x1506fe3e9721971653cf0,0x211011001011,[.raw 2 0x3d75f75 8 0x12c020304013a02]⟩,⟨2,0x1aeb214d7fe4b91ce4490,0x111001020011,[.raw 2 0x357dff5 15 0x1350201420141013b01380224020b]⟩,⟨2,0x37b0f19f73af46fa085b0,0x1101001020010,[.raw 2 0x177dff7 16 0x13f013a013906014201410140040008]⟩,⟨2,0x30850150d65f3d6816d40,0x110101020011,[.raw 2 0x35ddff5 10 0x135022404013c020304]⟩,⟨2,0x1a8052b94a62dcdfa234,0x110101021010,[.raw 2 0x35ddf77 14 0x140013f0139022408013c020004]⟩,⟨2,0x65712d38b1b4d1127d10,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13c022404012c020304]⟩,⟨2,0xabc15bbb9244aac62d88,0x1000120111100,[.raw 2 0x1fdf55f 15 0x1420141013b01380224020b012c02]⟩,⟨2,0x3a26d741e16a5f542c8c,0x1010010200110,[.raw 2 0x1df7fd7 19 0x2420141013e013a01300422020d0128020b04]⟩,⟨2,0x3b62618613420c569477c,0x1012010000110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,0x18b752426084bcac73638,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020136020b04]⟩,⟨2,0x44b18de634f090fb8824,0x1012010001111,[.raw 2 0x1df7f55 10 0x1310203040137020b04]⟩,⟨2,0x511463c5760db7474004,0x1001010121100,[.raw 2 0x1f7775f 10 0x13c0203040135022404]⟩,⟨2,0x7bb6299ad1b4504f852c,0x1102110000,[.raw 2 0x3f5f5ff 8 0x13702013e020704]⟩,⟨2,0x9ece576c8ed9ce38c5a8,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380132012806012c02]⟩,⟨2,0x37de39aa84040ef2d6a00,0x1002100111101,[.raw 2 0x1fdf55d 10 0x1380131012806012d02]⟩,⟨2,0x17034e576849bdc4dd8d0,0x1001100110200,[.raw 2 0x1f5f5ff 12 0x1380137013106012e020304]⟩,⟨2,0x12b69177c766ede7e6e8,0x1001100110201,[.raw 2 0x1f5f5fd 12 0x13a01310128060134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3357.length) := [(0x39efc88fe7d716ba75a3c,0,41),(0x3119f6902ae20a8ce9348,13,34),(0x3308fab0107f4a65fe2b0,13,36),(0xf3c1b42672e02d2255cc,13,62),(0x3edf9329cab6d11587a12,13,66),(0x9f54c1a015ddd41b530,14,43),(0x19b50ca716a6e2134080,14,66),(0x92bcb700e967d51bfbb50,15,62),(0xb0884b5e7bbbd1aef8ff8,15,66),(0x8edf8b169b00296d3e08,16,43),(0x8f80a5d2f098b604af9c,18,18),(0x15ec6a1b5ce5da625691c,18,43),(0xd695951154e0871a643b8,18,54),(0x1eadcf83c294d45edeb94,18,57),(0xb9d9fda7cbf071c20fd64,19,63),(0x12d62d904f31e178b4c8ba,22,66),(0x26f4600736d05f589564,23,43),(0x218fec84580f5825a14e4,24,24),(0x1f0ec009e375d960ad608,24,65),(0xc9720496cbc094df1e258,25,63),(0x5d8f0ad9f9033ae4963d8,26,36),(0x4d3bc4c75f4a1c70744,26,57),(0xe058beb29b29af322d036,27,66),(0x27c9c2566733cb7b0c508,28,57),(0x6d1080000559451f5d6b8,28,63),(0x15b1e8cdaa814cbb943318,29,36),(0xd9ff5f9968887742debe8,29,66),(0x92694ab9796fb16d57258,30,34),(0x55f8aedcbbbb38be82530,31,34),(0x260142b5c75ff82181a348,32,36),(0x750c8b0524bbaca4daf00,32,63),(0x19f2f1a75e3bc6325466d0,33,34),(0xf7984751f0660b0f1bcc0,33,36),(0x8255db5137834eabf8430,33,63),(0x376eb8aa6e87864ce0070,34,38),(0x503fd112cf2fcc3b499c4,34,41),(0x11636c079c3de11eb6e60,34,42),(0x356a80a1d2f1a5ef7ac8,35,43),(0x2f6b46449e0273a091288,36,38),(0x17a0b7c0ba8d793c56d00,36,41),(0x3e7f2ac1cc03fc56c004,38,57),(0x13c50db353ee037cdf628,38,66),(0x307990e1d17b3e800852,39,57),(0x460d1081ffc33fb5bb10,39,63),(0x219ca97d52c6adde8304c,41,57),(0x106cdef8b0813b9def006,41,63),(0x606bfb0014c9b340976,42,66),(0x148e7ae7a0f41d76663e,43,43),(0x9a6af7ae1186633b79e,43,45),(0x3eaa0804ebd2a3bab4d4,43,46),(0xb5ac40647f7482e1940c,43,51),(0x3c67e5655a9c13403ac8,43,52),(0x165be95599315ca3396e,43,58),(0xd4ccead7b6df72369c1a,43,66),(0xd817d5742edbb31cdffc,44,44),(0x5e8d1fb0ada951c0c23c4,44,45),(0x86c491bc3438e4a0ad288,45,45),(0x6772ebde51ffb6837d6c9,45,66),(0x6f14f8ec2e6eec3d1d495,49,49),(0x6e84f8dbf0281af38b3a0,49,50),(0x13e7b44e7c35956e6f46f,50,66),(0xa636b5556b9cc8f5ad17a,53,53),(0xaa0579c1b44b136202958,55,55),(0x59842e8c0528b60880488,57,57),(0x5ad49046a9b47212d050f,58,58),(0xc317b12605d58e636c23f,62,62),(0xe45d55c89a561c25d6555,66,66)]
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
theorem conclusion : AffineWireTree.Solves t3357 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3357

namespace W113Vega13.C04.N3360
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3360
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3360.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x1720a457eb4a096b1090fcd54,0x1001010200110,[.raw 2 0x1f77fd7 45 0x16a24404bf3c08b33a0eec3706d23408b33301e12d172b1c2a0cf22312e022018c1903a4101dbf1b013d020004]⟩,⟨2,0x4fd304cf5b4fa7df697321c4,0x1021010000111,[.raw 2 0x1f77fd5 6 0x13102013d02]⟩,⟨2,0x289b239f0a958bf3c25ba6cc,0x1012010000110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,0x52b81381ee9d7f154bf16ec,0x1012010000111,[.raw 2 0x1df7fd5 8 0x131020136020b04]⟩,⟨2,0x28f5cc7b8dcc77018003b4c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013802]⟩,⟨2,0x80f250bbf568b606e2555fdc,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13a0139013006014002]⟩,⟨2,0x43170605a5a95f0cdddf0d60,0x1001011200011,[.raw 2 0x1f75ff5 29 0x4144053a233723301e2d052c012a0182240182230a190c125a17014002]⟩,⟨2,0x535254ce28c7e86daca127d0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x715a60fe04059aeccb2c8bd4,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x229e248e930bcb396fd8258,0x1110010201110,[.raw 2 0x15f7f57 25 0x544053f053e0539053414230a220610040f19130137020004]⟩,⟨2,0x152b61c3e0422bdc77564a9bc,0x110201000110,[.raw 2 0x35fdfd7 18 0x1440140013f0137012e02240c0141020004]⟩,⟨2,0x832c141524cc7361fca5bd24,0x1010010201110,[.raw 2 0x1df7f57 18 0x14401400133022402230a013a012c012806]⟩,⟨2,0x4d4b931fd49b017a4570db8c,0x1110012000110,[.raw 2 0x15f7fd7 25 0x5440f3e143a23340f33053004170210020f020d2d15012802]⟩,⟨2,0x4af363019f3299e7b432e9fc,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0224020306012c02]⟩,⟨2,0x793acc6a444171298a0c1a80,0x1001010111201,[.raw 2 0x1f7757d 16 0x13b0201440140013f0137012e02240c]⟩,⟨2,0x4818d9204280a168098fdd44,0x1001010100120,[.raw 2 0x1f777df 47 0x16a24404bf3c08b33a0eec3706d23408b33301e12d172b1c2a0cf22312e022018c1903a4101dbf1b01350224020306]⟩,⟨2,0x802b2d9542fe95da906f774,0x1001010111021,[.raw 2 0x1f7757d 22 0x1390138013002220801440140013f0137012e02240c]⟩,⟨2,0x2b701f0efc7fe6287a15dcbc,0x1000110121100,[.raw 2 0x1fd775f 10 0x13c0224020306013502]⟩,⟨2,0x3bab59c8015177d8cc19a898,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02014102]⟩,⟨2,0x96fdf494b1987b8477de4e20,0x110210001110,[.raw 2 0x35f7f57 16 0x1440140012d022408013a0130012806]⟩,⟨2,0x18d92d1048bc09a1356cc744,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0x3bab59c8015177d8cc19a898,0x111001020011,[.raw 2 0x357dff5 10 0x13502013c0224020306]⟩,⟨2,0x1d0e8b447de3f37735720748,0x110101000210,[.raw 2 0x35ddff7 16 0x1440140013f0137012e02240c013b02]⟩,⟨2,0x55cad21468bf995643232528,0x111201000011,[.raw 2 0x357dff5 22 0x1440140013f0137012c022402000e013c0224020306]⟩,⟨2,0x5cef0252f1896092a118df5c,0x1101001010021,[.raw 2 0x177ddfd 33 0x13f013a013902000805440a40053914360f340a32052d3c241e22021f08161e17]⟩,⟨2,0x281febb3b45b193547c3d660,0x1010010101120,[.raw 2 0x1df775f 39 0x14401400133022402230a14440a42283a1e3914370a2d192c012b1e24061f141d02130a12501b]⟩,⟨2,0x61c35698daa6d494790e8184,0x120100111100,[.raw 2 0x37df55f 6 0x14002013002]⟩,⟨2,0x1a8084e95dd5db473c11ae40,0x110100121100,[.raw 2 0x35df75f 10 0x14002013a0139013006]⟩,⟨2,0x17efd6f2e811b5d1d9d6d8b0,0x1102111000,[.raw 2 0x3f5f57f 25 0x1360205440f3e143a053414301e2e04170210020f020d2d15]⟩,⟨2,0x2e4b8953d9f7e1d6b4bee91c,0x2101111000,[.raw 2 0x3fdd57f 28 0x136022844234214400a3f0a3e323a5531692c012b120f0a0e019617]⟩,⟨2,0x5895123387e4e2e077c8e350,0x1101210001,[.raw 2 0x3f5ddfd 25 0x1370200040544053f053e0539053414230a220610040f1913]⟩,⟨2,0x27dd13524c2d41e65304a60,0x1201110001,[.raw 2 0x3f7d5fd 31 0x1370200045a4419411440463f142d012b018224141f0a1d0a10260f018c17]⟩,⟨2,0x1b935666e72c4f7dd5f17008,0x1000110101120,[.raw 2 0x1fd775f 17 0x19441941012b012764243223320d013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3360.length) := [(0x71c9a4d50ebcc16d83864998,3,38),(0x10f14dedb451e6ffc2bc788e4,13,13),(0xfe0141b5996d1244d188040,13,43),(0x371cb93e8daa9751b4548aa0,13,57),(0xfc58a29e32b1b0e17327d280,13,68),(0x18d4551d056af326687772114,15,15),(0x1cbb7c4651947a548a54f572,15,43),(0x91c338413eacb8dc08576474,16,49),(0x6118191c3b01b32b17ba7b34,18,18),(0x269a70b81d6b80d90832fafe4,18,58),(0x7c195847794984f9d76ec884,22,22),(0x2f6a5dc6c8247275778a910c,22,50),(0xf6414cb8564e93d18200dfb0,22,51),(0x121df0e819dd21800e6bfb20,25,26),(0xffa1a14492192d258114c30,25,43),(0x13479b1319d50a6b6b68e34e0,25,50),(0x19fd9e41cd0d038922b97384,26,51),(0x6b7aa19bda726a1b9e34b298,26,58),(0x2360da7e30a2ae8756fb83a1c,26,68),(0x1b148829f4538091e87b2f68,27,51),(0x1486844bec645095860d160,27,63),(0x1eef83ef774f0a2237656bf10,29,52),(0xf6d46acf0c3a74e02f079678,29,63),(0xa222d1f1c1b8e9d8673aab10,30,50),(0x623fa62b02f0a17c0eda928c,31,31),(0x7c446ae3feeb72bd37cd46bc,31,46),(0x42d0e3ec7dd314fa7e8c6a64,31,52),(0x643f06afef30e51e54722988,32,32),(0x1375405a0fbdae856e705494,33,58),(0xb7fd0abf68473eab6105b4f8,33,63),(0x14a3c52aab6959d372bb37204,34,38),(0x79ab92f112feaf707b9f5c30,34,42),(0x1be96cf9b8fa60648f42970e4,34,43),(0x84e585cc29703b38ac2f21ac,35,38),(0x4cb077ff5c069a07e45682b0,35,41),(0x495d30417214bee53800a9ee,35,43),(0x19ca31a80c7e352323793e3f4,36,38),(0x8e8e2dfae2d230593a72d7ec,36,42),(0x235943ddc79aa21f850108e4c,36,43),(0x1518d3f28e499507d23953f6,38,54),(0x54e97cd0bd5d465e4e21a586,38,63),(0x6419c5694bbc91c00ac03c56,38,68),(0x291fa7916f520a708f6d3a56,39,51),(0x5cdd36bab0a17523e93d0d38,39,52),(0x30c6a7cd5f7b485a394381fe,39,57),(0x30a007a383a7e95f32bcfbc,39,63),(0x19b2adabc7796705bdf4ffc0,39,68),(0x1e6450e385cb568ccf3a73b0,41,57),(0x25e53a935b9173c582a48fd6,41,63),(0x510f7a35405a470150ccb26a,41,68),(0xbda1f00e36acae43048fee4,42,68),(0xee6ae1e0158f7afb5b604e,43,43),(0x93074a22502e9d92abc079cd,43,52),(0x2ffa6e805b135d9388259db9,43,56),(0x2c4d6652a8047829d9c1fa43,43,57),(0xc23b2f2ed03928b19bf6817,43,58),(0xfeddb06a6e702463d1863104,43,63),(0xaf2deb8f47c0375ef93e385d,43,68),(0x3aaeb402bb79a4163d71b4837,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3360 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3360

namespace W113Vega13.C04.N3362
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3362
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3362.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x34abc76f79388b6054590938f66,0x1001010200110,[.raw 2 0x1f77fd7 34 0x7d450196434b3f4b3c323a323764334b32062b012a039022281902f719013d020004]⟩,⟨2,0x4c691126001af6b97a95f84d88,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x68d2fe1e3e369dd88e3d2fefb8,0x1021010000111,[.raw 2 0x1f77fd5 6 0x13102013d02]⟩,⟨2,0x1f2db93862a96ea4ac8d29aba2,0x1011010000211,[.raw 2 0x1d77ff5 32 0x1310201874501823a052b3e20021f321c021b041a0218341704130212029819]⟩,⟨2,0x7ec6d0d2c759ddd6abce16475a,0x1011012000010,[.raw 2 0x1d77ff7 10 0x133020138012e012806]⟩,⟨2,0x756c8ae92984c8322c90cc0388,0x111001020011,[.raw 2 0x357dff5 10 0x13502013c0224020306]⟩,⟨2,0x6120fd9b6f55b73b1b5be18626,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x9da58794f444e318098909750,0x1010010201110,[.raw 2 0x1df7f57 16 0x13202240223020308013a012c012806]⟩,⟨2,0x2e13c160a9f1520ee6f28b7ea30,0x110201000110,[.raw 2 0x35fdfd7 20 0x1450140013f01370131022402000e0141020004]⟩,⟨2,0x1c14d36c430635e1422a2bd22e,0x1110012000110,[.raw 2 0x15f7fd7 25 0x5450a3e0f3a0f340f330530021f0219040f020e2315012802]⟩,⟨2,0x2256dc86960857982ed5ef28a6,0x1110210000110,[.raw 2 0x15f7fd7 29 0xa450a42053f0f3a0f3214310f2d3c24021f021d0210040f2819012802]⟩,⟨2,0x3110a916c009890e35667f81ce,0x1001010100120,[.raw 2 0x1f777df 36 0x7d450196434b3f4b3c323a323764334b32062b012a039022281902f71901350224020306]⟩,⟨2,0x3ef343ff842deb3ac32a1fc684,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013c0224020306]⟩,⟨2,0x5af95bcd0106161af7742e0fc4,0x110021000110,[.raw 2 0x35fdfd7 8 0x134020141020004]⟩,⟨2,0xd86be9a0363a94331f17303ee,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02014102]⟩,⟨2,0x336f726eea6e37c551bf451a92,0x110012000110,[.raw 2 0x35f7fd7 21 0x134020142013e013b013a0230022f032802240511]⟩,⟨2,0x82c0aa7f6f0b52d95853df74,0x1001011020010,[.raw 2 0x1f75ff7 12 0x13a01390133060140020004]⟩,⟨2,0x491dcf33a0ecb738135e1f98c2,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13a0139013006014002]⟩,⟨2,0x110aaa1b7336215f246df7d7f2,0x110101000211,[.raw 2 0x35ddff5 20 0x1450140013f01370131022404000e013c020304]⟩,⟨2,0x2a35c5fdcbef09a41db9357204,0x1112001000010,[.raw 2 0x15fdff7 25 0x13f0205450a4005390a370531052c0a22021f081832001415]⟩,⟨2,0x1b2a504e640562168135cae7ee,0x1111002000010,[.raw 2 0x157fff7 27 0x13f0205450f3c0a3b05390f2e142832240420021f021702161e17]⟩,⟨2,0x12550b73df3e1bbd6c90968190,0x1001011200011,[.raw 2 0x1f75ff5 40 0x3a9450196437d3a02933706d230062b012a02ac2402ac2306d2224619781201fa0005ee1b014002]⟩,⟨2,0x76e94dfa302d3e99a9e9bd96bc,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0224020306012c02]⟩,⟨2,0x2de79a55b8f9f7ffd14e2f961a,0x1000110120100,[.raw 2 0x1fd77df 10 0x13c0224040135020304]⟩,⟨2,0x878b0498a1ff910e93def60f28,0x1100100120100,[.raw 2 0x17df7df 10 0x13a0201400139013006]⟩,⟨2,0x26204a218682e4c0c1ff79668a,0x1101001010021,[.raw 2 0x177ddfd 33 0x13f013a013902000805450f400a3923361434053319325a244622081f0c163717]⟩,⟨2,0xaabea6c381aed195feeb367f30,0x120100111100,[.raw 2 0x37df55f 6 0x14002013002]⟩,⟨2,0x269544633d96499bc0276f6734,0x111001021010,[.raw 2 0x357df77 14 0x140013f013906013c0224020006]⟩,⟨2,0xb5ad702a1afe7ffeba899d9c28,0x1201110001,[.raw 2 0x3f7d5fd 31 0x1370200040f4519420f3f053928323c240a220221081f0210080f14033219]⟩,⟨2,0xfeb43326128db24f09c5c8ae6,0x1102111000,[.raw 2 0x3f5f57f 25 0x13602054505430f3e143a1930192e021f0219040f020d2d15]⟩,⟨2,0x7e53f4764093ee4e4ee9519b8c,0x1101210001,[.raw 2 0x3f5ddfd 34 0x1370200045f45323f463e19391433012b01c82301b4221e1646103a0f140d02ed19]⟩,⟨2,0x45705c89676c06ede744edfd8e,0x1001010120100,[.raw 2 0x1f777df 10 0x13c0201350224020306]⟩,⟨2,0x3112f015f989b6c3a0cbd217da,0x1001010110021,[.raw 2 0x1f775fd 22 0x13a0139013002220801450140013f0131012802240c]⟩,⟨2,0x206bec4b625e4b764fde0e9d80,0x1000110101120,[.raw 2 0x1fd775f 33 0x3c4514432841143a2833142f032b01c8245022061718160812061001871b013502]⟩,⟨2,0x1743ba2490ff0f4b95fd0ba33a,0x10110101120,[.raw 2 0x3dd775f 33 0x5450f400a3923361434053319325a244622081f0c163717013f013a0139020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3362.length) := [(0x1730963cb0d58620ec3c6f726c,3,38),(0x1280ac2138b8250401c4ef986b8,13,13),(0x4c23193e17cc9674f158c30278,13,43),(0x2cd805b40cee1b2500ed3aaf27c,13,63),(0xad8a6e397c6a4870ed26d55d84,13,69),(0x1a98bd1818c74648bba6dfb2dfc,15,15),(0x13b3def7ac24d8122cefb3d55e,15,43),(0x4a96a14a32a54c545c240a3e7e,15,62),(0x1496683d42a352c3d96c628012a,16,49),(0xabcbd7d4752c68f3df07191c94,16,62),(0x5f650642d915ee0ef800c8228c,18,18),(0x1f8037c713edf6214291ee92a2,18,58),(0xa05433809bd4fc6ad1375c5934,21,51),(0x16a841adbc47e4579b866175b4,22,22),(0x2ff30f4693d49a92872b07aad8,22,50),(0x12ac49f4cc03ff041c8fb163320,23,60),(0x22d0d3fdd935479cc07f5fe5b8,24,25),(0x6276dc0e65aef438d3dc71f63c,24,26),(0x4e5ec6624176c579573fec6a720,25,50),(0x4705818f68d191c77c471cf8d6,25,63),(0x131649905df75f1ffb0a276ad84,25,66),(0x1138c2e30a672c1ba2dfdde2c8,26,26),(0x81ef84650332cb71da02e1a3ca,26,58),(0x184d94e66a19bf2402120b30c2a,26,60),(0x38bd332b0b47b88d263bec48ec8,28,68),(0xdc0e6c6bd2a7e393f14f6f90,29,29),(0x1888588719c870a46bba4a9b2c0,29,69),(0x1bcfa9591cf6a8136c59f689af2,31,46),(0x3c16c67086b9886d0f83de0c36,31,52),(0x1a9a3325ced3159bb5cc7c474dc,33,63),(0x2a80d96564c4527964771ad86e2,34,38),(0x108c8fe2d706d1ea01e072cad52,34,42),(0x321f6f96c1adb8483f16e7bfa2c,34,43),(0x1e4c5763128b30b7a68c5bb296,35,39),(0x2f596f8285d48c7bf2e60da1dba,36,38),(0xfac4aae03d8afa2e2fca95f426,36,42),(0x357aeae45664881b60851b80a82,36,43),(0x748a873ef6cfa204f68c0fb91d,38,63),(0x1877d24e8a46140ab6ae9751bc,38,66),(0x7937389ab593a248f990bf53b9,38,69),(0x863a5e35e3ab7598a520fb5029,39,50),(0x9bfe227f916e7a82469ae5366a,39,57),(0x69991a04d8b7c5bc3ce44b4597,39,63),(0x2b3b5ed6c03f88cc1ca687222a,39,69),(0x5f18c69e854351fa873df67d7,41,49),(0x471235ba91f541ffb99f78de33,41,57),(0x2c22e16022ca472de74a0fea9b,41,63),(0x29442ae8b4b1c0a9fd71dd53cc,41,69),(0x8129335e61ed1593909841f52,42,51),(0x87ae5867d6b25e2b20905331d,43,43),(0x2a520983f0ed4f0109286cb12d,43,50),(0xd3b4181ae2e648e7f33f8f0d3,43,57),(0xe76e2dffa3bec37cd2ee720a5,43,62),(0x1100a8c245ad1419926186f8c02,43,63),(0x3ac04f23c78eaf457465b6bf6a,43,66),(0xd31ccc8f21b24bdfa924979fcd,43,69),(0x2d55c0168f8abe1805eccb86c1a,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3362 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3362

namespace W113Vega13.C04.N3364
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3364
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3364.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x166c93c79b4e9cbd7a04081ec,0x1001010200110,[.raw 2 0x1f77fd7 37 0x1aa464643019b3c5f3a283728345f33372d092b022a02271e2303a422038b1b013d020004]⟩,⟨2,0xbe60e6c5772bab2b7f896934,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1460140013c022408012c02]⟩,⟨2,0x8c98b90a80a2004493cb7cc4,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x5101b26ff877a349adc59b42,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0xbc419946e01a5b5096bd8c2c,0x1021010000111,[.raw 2 0x1f77fd5 6 0x13102013d02]⟩,⟨2,0x604e2bde58f687c4639f5dbe,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1310201380136012e06]⟩,⟨2,0x4c6203b0ed1d4509b5ed9420,0x1112010001111,[.raw 2 0x15f7f55 12 0x14601400131020b08013702]⟩,⟨2,0x43df59df88e2e82809507fd0,0x1021011000011,[.raw 2 0x1f75ff5 6 0x13002014002]⟩,⟨2,0xd29b6939749ef0a00b35182e,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13a0139013006014002]⟩,⟨2,0x722d039d3295a185118e068,0x1110010201110,[.raw 2 0x15f7f57 25 0x19461e3e1e2d012b3c233222021a0e10160f5a130137020004]⟩,⟨2,0xea8904bf29ae8e5abe82430,0x1001011200011,[.raw 2 0x1f75ff5 25 0x46460a3a19370a300a2e022a1e243c2332220e196915014002]⟩,⟨2,0x1178de9e44afd28b48b909be,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380136013106012c02]⟩,⟨2,0x476349283186526bb20a0692,0x1010010201110,[.raw 2 0x1df7f57 18 0x14601400132022402230a01420137012e06]⟩,⟨2,0x27b583bf4427ce1200938980,0x111021000011,[.raw 2 0x357dff5 12 0x12c0201460140013c022408]⟩,⟨2,0x114b0f49f287ba9a4c103e90,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0x4e21588ed725a5b219ff7bb0,0x1000110121100,[.raw 2 0x1fd775f 12 0x1460140013c022408013502]⟩,⟨2,0x142ec5712236ca44b3bc9ed8,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x1166494310d95be12e5010dc,0x1110012000110,[.raw 2 0x15f7fd7 23 0x5460a3e0f3a14340f33021f0219040f020e2313012802]⟩,⟨2,0x32d70e24921a218bab928fd8,0x1110210001110,[.raw 2 0x15f7f57 16 0x146014001320224020b0a0137020004]⟩,⟨2,0x56977dc17d3b1d24fb516422,0x210011000110,[.raw 2 0x3df5fd7 6 0x13402014202]⟩,⟨2,0x675ad1357855f47a5cfe33f2,0x111001020011,[.raw 2 0x357dff5 12 0x1350201460140013c022408]⟩,⟨2,0x66e6d0c18d3bfa14633f0870,0x1001010101021,[.raw 2 0x1f7777d 26 0x146022204019644132b01290d2602ac2446213c1d3c0d03db11]⟩,⟨2,0x78c1ebaafaa35be83bf08004,0x1201110001,[.raw 2 0x3f7d5fd 16 0x1370200040146014001320224020b0a]⟩,⟨2,0x1d8c16ae984bdad451f14e94,0x1100100121100,[.raw 2 0x17df75f 15 0x138020145014402390132012e020b]⟩,⟨2,0x2a02ae3038b158ad8d0ac700,0x1101001010021,[.raw 2 0x177ddfd 29 0x146013a01350605460a40053914360f340f3232242822041f06161e15]⟩,⟨2,0xf71d00c87c6e330e160a170,0x100102111100,[.raw 2 0x37df55f 10 0x1380136012e06013002]⟩,⟨2,0x1b53e59e2e2021482dec6e22,0x1101210001,[.raw 2 0x3f5ddfd 25 0x13702000419461e3e1e2d012b3c233222021a0e10160f5a13]⟩,⟨2,0x4348cd4d3a99437fb202090,0x110101011021,[.raw 2 0x35ddd7d 41 0x1460140013502240801aa464643019b3c5f3a283728345f33372d092b022a02271e2303a422038b1b]⟩,⟨2,0x62cf3b5d8110efc2c9db5f32,0x110101020011,[.raw 2 0x35ddff5 12 0x13502240401460140013c06]⟩,⟨2,0x376fe3a32ef96b0c114a207a,0x110101021010,[.raw 2 0x35ddf77 14 0x140013f0139022408013c020004]⟩,⟨2,0x1b554374dcc2e1f497d0d67c,0x101101210001,[.raw 2 0x375ddfd 18 0x1420137012e06014601400132022402230a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3364.length) := [(0x1a17b0073a3b6ec34d6e5c3e,0,41),(0x75c8da1e0a3d77a3c3960458,13,13),(0xa4b348968756fc98fb8b208,13,43),(0x23ce6b130512bc752a0f4ba94,13,63),(0x16da3cdb88305c66e7e9e3a84,15,15),(0x3ecc565ef831e760fad737f4,16,43),(0x8e25cb779bd766af6fd484de,16,49),(0x136a0c8a2d1f9706f5d06490a,17,58),(0x154e5a723d56f58d32dd8742c,18,58),(0x8ea448eebcaabe270b7167b4,19,58),(0xa0f7db068f68331f7f2ca4e0,22,22),(0x38c57699254c5b9440334780,24,24),(0xb5903206b5185642d70123ce,24,58),(0x89598a6dbe788e40934718ae,24,65),(0x15f32bc5d77dc3fed36cdfc,25,43),(0xded35bafac5a93b09cc1bed4,25,49),(0x1e79413b9037c4d5569f21540,25,50),(0x5c57ffcd1a50d124c6e62438,25,66),(0x87e2dd8fa891d2125fa98fc0,25,69),(0xcd80b3fe726cc4c1ab77ab48,26,36),(0x27fa732352bb6f5010c545d60,26,58),(0x772739e82ce45e60e4778a100,26,70),(0x889c3f00ba00d370a62df532,28,63),(0xd000ff333238a45a253d9040,28,68),(0x57403eea9c4c7a0e675ac28,29,29),(0x4135a33bafd5458bafc517f4,29,63),(0x1692dd71c5440490725e55d9a,29,70),(0x10f797466a159eb7230e6f1b6,30,49),(0x82faea384eec140ab960b18,31,31),(0x3069c6d9d980247467defbcc,31,46),(0xa2536476aa4dcb84a14d138a,31,52),(0xd136578d28cc116f0c5c6188,32,32),(0x3ecab3d7d00695cb1e5cef5a,32,46),(0x1938897e284d9a7b8051578a8,33,36),(0x608a970fad1461e282caa6ba,33,62),(0x127527e25d7c0208184c56a70,34,38),(0xcc388521565d5060be0af04a,34,41),(0x696f7d90e07ca7cf09b48ec,34,42),(0x426deb10adfa22700b1a6b6,34,43),(0x6cb763e9d9e34ae6327c64,35,42),(0x1299e851c85c3a296bfba1506,36,38),(0x75268968be0ef3d326ba981e,36,41),(0x742eedde5a2c642c36af1696,36,43),(0x208b2c3a0fafb86dcc101481,38,52),(0x5b4c6ffc8987ec39abaa65d,38,63),(0xa1ea2eb625cacae532fe74b6,38,70),(0x1b94ebd52f7c48c7e860fff2,39,45),(0xdb59a28b993e278bedf2f72,39,52),(0x32712a40edec4eb36d3ae938,39,70),(0x30227d743f536ed67c79329,41,43),(0x2faafebc69f7f0c5821f442b,41,49),(0x643fdf55e19c84242b23674f,41,57),(0x3780b2638e156887b80148f1,41,70),(0x1975beadb1e95749ba3edd5,43,43),(0x23242b21de280829a63bb0ce,43,45),(0x29c748b4c381755f92ba0d25,43,50),(0x3a2d1bff75805d2b21a9546c,43,51),(0x611eace827fa70d241f52105,43,58),(0x315daafb4e3dee91f83a9aa,43,65),(0x4528e79a23a83c90dcfbc655,43,70),(0x4f7e15da7d363ba690c03da0a,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3364 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3364

namespace W113Vega13.C04.N3366
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3366
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3366.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 33 → CachedRows.Data := ![⟨2,0x672a084a388aed3e31bb842,0x110201000110,[.raw 2 0x35fdfd7 31 0x14470544283f143a283714320f2e012b28240820121f020e55190141020004]⟩,⟨2,0x31f3b493e0cc36e943fdb0a,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x54d8f2c8436f82ef7904b1e,0x110210001110,[.raw 2 0x35f7f57 29 0x14701410134061945143e283a3c372830052e012b12170a1246006915]⟩,⟨2,0x25e379374331e2baba016e,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0x1e163ac932a90b2a072f5ee,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x1cc3657fb11d4153d06f646,0x110011000211,[.raw 2 0x35f5ff5 30 0x12e021e472845193f1e3e143c0a3b0f382d36022b04202a180a12018719]⟩,⟨2,0x4ae66e25436011692a69f5c,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02014102]⟩,⟨2,0x19ade74fb7c619be3ae41a4,0x1110012000111,[.raw 2 0x15f7fd5 15 0x13e013a0130012e0207020b013602]⟩,⟨2,0x2b072624f2653930cd5edec,0x1021011000011,[.raw 2 0x1f75ff5 6 0x13002014002]⟩,⟨2,0x1df9d3e1e1f6336d6c3c34,0x111201000011,[.raw 2 0x357dff5 31 0x3c4705430a3f23371930142d0f2c012a0a240c1d0a125f17013c0224020306]⟩,⟨2,0xe1945cb5b15f495cb07798,0x111001020010,[.raw 2 0x357dff7 12 0x146013f013906013b022404]⟩,⟨2,0x37e33ed7bef1732d5849748,0x111001020011,[.raw 2 0x357dff5 10 0x13502013c0224020306]⟩,⟨2,0xa66cb49e8a12af90795f52,0x110100001121,[.raw 2 0x35dff5d 27 0x147020390417d3f02933d7d34162b06270b2602fc193c0d07b613]⟩,⟨2,0x1867b0b761b014cf5b85c44,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0224020306012c02]⟩,⟨2,0x5027f2ab01198fdae2dafc,0x1002100111100,[.raw 2 0x1fdf55f 30 0x1e472845193f1e3e143c0a3b0f382d36022b04202a180a12018719012c02]⟩,⟨2,0x65b0939c41fd8f2b084bb2,0x1021010000110,[.raw 2 0x1f77fd7 8 0x13202013d020004]⟩,⟨2,0x4695aa15e64e32b4d809c14,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020138012d012806]⟩,⟨2,0xc98a4960af888bfb4d81dc,0x1112010000111,[.raw 2 0x15f7fd5 15 0x14201380231012e012d020b013602]⟩,⟨2,0x2898dfae7f3bb883127b75c,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13a0139013006014002]⟩,⟨2,0x244c45c0ebfc73a330a3a6a,0x1201110001,[.raw 2 0x3f7d5fd 25 0x13702000402470241013f013e013801340132022404070313]⟩,⟨2,0x85ce934fac1ecb0f08598a,0x1100100121100,[.raw 2 0x17df75f 10 0x1380201440139013106]⟩,⟨2,0x56df1b917a41c68ba208fa,0x1110100001120,[.raw 2 0x15dff5f 31 0x14701380133060f461e391437142e0a2c0a282822041e021b041a14194b17]⟩,⟨2,0xd8fd1915c0be5fc14ecae6,0x1101001010020,[.raw 2 0x177ddff 23 0x13f013a01390605460539053714240a22041f06160f0f]⟩,⟨2,0xa6532959189243667922c0,0x1101001010021,[.raw 2 0x177ddfd 31 0x13f013a013902000802470146024101390436053401320a24042202160615]⟩,⟨2,0x1fbc6f7dbccab6b26626a46,0x120100111100,[.raw 2 0x37df55f 6 0x14002013002]⟩,⟨2,0x35d913ac76ea59cd62d6f4c,0x110100121100,[.raw 2 0x35df75f 10 0x14002013a0139013006]⟩,⟨2,0x10de49addf09d42d6cab526,0x1101210001,[.raw 2 0x3f5ddfd 14 0x1370200040141013e0134022208]⟩,⟨2,0x764191966f01b861980e4e,0x1001010201111,[.raw 2 0x1f77f55 21 0x1470243013f013a02390132022404230211014402]⟩,⟨2,0x394055ca71ed26afef94b42,0x1001010110021,[.raw 2 0x1f775fd 31 0x13a0139013002220814470541193f0f380f360f33052f012b0a20121f4115]⟩,⟨2,0xb022171caf52d8b7e10c7e,0x1001010111021,[.raw 2 0x1f7757d 40 0x141013e013a023901300422020d14470544283f143a283714320f2e012b28240820121f020e5519]⟩,⟨2,0x6ec83f5d59a73c219dd988,0x1010010201110,[.raw 2 0x1df7f57 16 0x13202240223020308013a012c012806]⟩,⟨2,0x14d6a44620c93b7c1543d1e,0x1110010201110,[.raw 2 0x15f7f57 14 0x141013e01340222080137020004]⟩,⟨2,0x7cd19d4742c37f3be837b4,0x110101010020,[.raw 2 0x35dddff 34 0x1470244013f013a023901320224020f01470243013f013a02390132022404230211]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3366.length) := [(0x67e60c13a7c5e75b29ef2bc,13,13),(0x709061992558862b60d174,13,43),(0x4115e1d5d7b0cd1d5e9790c,13,57),(0x520499a7b0ee58d322842a8,15,15),(0x3c2f119150cb8bbda46a1a4,15,71),(0x9c8d8719395f7b79385f5c,16,43),(0x35d4eee14ca838783a4c3c8,16,49),(0x6d047046ec1f8d3f77a0456,17,63),(0x65a7f6bf5492a9d51007064,18,18),(0x701aa4bfd19fd4983d3bb68,18,58),(0xa0e24c8519edd1a3d8f924,19,58),(0xb547f7221addbe3cfe833ca,20,60),(0x50dfbaa98516018e10307d0,21,34),(0x25668069646a027a3c2a4de,21,45),(0x3fec5b11c3456782aa61e14,22,22),(0x3f972f35bba127e2a7a1adc,24,24),(0x2f0c6052b8fa3a8717f8d0c,24,58),(0x5ebc960f6b3abd5cb89fd06,24,67),(0x121c9c673685a6eaee5fe4c,25,29),(0x83500dd80271a03f54dce4,25,43),(0x5535151b27f2db988bc83a,25,63),(0x62f5a88113497cbdff3cfe6,28,68),(0x6ed89dff09d20e970b72fee,30,71),(0xb713b42f52edcdc48d98454,31,71),(0x596a2d15508e0f5156ab108,33,34),(0xd715de0b1d4e4a141057bec,33,35),(0xdbb725b7a6c857891c6ef6e,33,45),(0x8ae16ee97139500b0796c0e,33,63),(0x17d358cc9c6e0438a7555380,33,71),(0x3630a4fcdc70b975015f796,34,38),(0x2e4b9faea10c50addc65072,34,43),(0x2f19824a91d6f3512a63b90,35,38),(0x4e01cda42c8cb1b55f33be4,35,41),(0x14837955bf583fff198702e,35,43),(0x3c6d7179be61ffa0509296e,36,38),(0x1cf3acac8182151f7d0b800,36,41),(0x44884856f2143055efe924,36,42),(0x12761fb767e43d3b35c38da,36,43),(0x577d34e038e0bab5aa5505,38,51),(0x682c2783a98c16a63b83f5,38,63),(0x38afdf45ddb19e2ee17823f,38,71),(0x974bc9a9fe563c7adff1b7,39,51),(0x20b744203d04397d3b462d9,39,52),(0x1567508e4d69f5f61cb1560,39,57),(0xf7b2d7d87de3b01461046e,41,57),(0x21fb2d32fbb45b9e1ba776e,41,71),(0x100bf42739ef8d7a9a6c176,42,50),(0x14eff98d7b8576c95e68391,42,51),(0x2a3209584454d63a9a8c53,42,55),(0x1d89d496585115fe7953b9e,42,71),(0xc2ad7300eaade3aaec144e,43,44),(0x15088d0dc046437770466e2,43,45),(0xd03370f46d857b30ec1839,43,46),(0x3130d6e97b84dc766da5103,43,56),(0x68d4a95a75fe19cb5646be,43,58),(0x1c7053afe8f1b76c92bfaa6,43,63),(0x1e67974e044cc3961418cc0,43,71),(0x1b6389c6a91c4f266be7404e,55,55),(0xfcfc999bf9b1a69021a324f,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3366 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3366

namespace W113Vega13.C04.N3368
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3368.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 35 → CachedRows.Data := ![⟨2,0x145e2e4d62924f0f2e4fa,0x112011000011,[.raw 2 0x35f5ff5 27 0x12c021e480a45054228400f3e053a0f31022b1428261812126e17]⟩,⟨2,0xe651e6924699d3b050c0,0x1002100111100,[.raw 2 0x1fdf55f 27 0x1e480a45054228400f3e053a0f31022b1428261812126e17012c02]⟩,⟨2,0xd008132e487add9cf008,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0224020306012c02]⟩,⟨2,0xd3718c6c44a78cc4c226,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0xab5af0258a4f4f4093de,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13a02012c020304]⟩,⟨2,0x3d9b302fd0bcd1ba4568,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x2197e7c05e70976bf9b0,0x1001011020010,[.raw 2 0x1f75ff7 12 0x13a01390133060140020004]⟩,⟨2,0x5a39cba6e66baa3987ec,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13a0139013006014002]⟩,⟨2,0xfba7ee4239a60dbae60,0x1102111000,[.raw 2 0x3f5f57f 15 0x13602013e013a0130012e0207020b]⟩,⟨2,0x5945ff5bedbcdc6b58a04,0x110201000110,[.raw 2 0x35fdfd7 38 0x2934801e146194401e13f02933a01e1370b2b01270a2002ac1f0a1d0a1b06a0190141020004]⟩,⟨2,0x1b0614f247b90c63e12e,0x110102000111,[.raw 2 0x35dffd5 37 0x3a94802ac4601fa3a7d37322e4b2c0c2b022a02a21f141d461208cc000687190147020304]⟩,⟨2,0x29af944b2b08e24f6366,0x1101210001,[.raw 2 0x3f5ddfd 14 0x1370200040141013e0134022208]⟩,⟨2,0xa3fa9d77ad8e3cc254b6,0x1001100111201,[.raw 2 0x1f5f57d 10 0x1380131012806013402]⟩,⟨2,0x6c855520bf37b3c1cb06,0x1102111001,[.raw 2 0x3f5f57d 15 0x128020141013e013a02340130020b]⟩,⟨2,0x13257b714ee43d53f74aa,0x110011000211,[.raw 2 0x35f5ff5 27 0x12e021e480a45054228400f3e053a0f31022b1428261812126e17]⟩,⟨2,0x5ba20dfb0e069094b2f2,0x1110210001110,[.raw 2 0x15f7f57 16 0x1380131012d022402030a0137020004]⟩,⟨2,0x10c36e4ebb94ca097f0e2,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02014102]⟩,⟨2,0x73a0547b73f426508d08,0x111001020010,[.raw 2 0x357dff7 19 0x1480140013a01390135012d020d013b022404]⟩,⟨2,0x9896907045587a4763da,0x111001020011,[.raw 2 0x357dff5 10 0x13502013c0224020306]⟩,⟨2,0x1c9d6c3e3b0d21ee32f8,0x1001001020011,[.raw 2 0x1f7dff5 31 0x148013a01390200080a46053c0a39052d14220220061f021c0218080f1e15]⟩,⟨2,0x1069e16aec534f6f76fc0,0x1001001010021,[.raw 2 0x1f7ddfd 35 0x148013a013902000850401939502d012b02f222401f361e161d0c1a20184010039017]⟩,⟨2,0x4f57704dece35bc44568,0x1001011021010,[.raw 2 0x1f75f77 12 0x13901380133060146020004]⟩,⟨2,0x141c8ebba30be63367748,0x1201110001,[.raw 2 0x3f7d5fd 16 0x13702000401380131012d022402030a]⟩,⟨2,0xa4db1c973e3e95b46e70,0x1001002010010,[.raw 2 0x1f7fdf7 14 0x148013a0139060143013d012e06]⟩,⟨2,0x164cee1b6b4726ab77fbc,0x1001002010011,[.raw 2 0x1f7fdf5 16 0x148013a01390200080143013d013406]⟩,⟨2,0x7cb8cfb464ae8b1678,0x11211001011,[.raw 2 0x3d75f75 23 0x2480145024101390131012d02280222021f0413013a02]⟩,⟨2,0xbd71328ab0edc5d33cb8,0x1100100111200,[.raw 2 0x17df57f 10 0x1380201340131012806]⟩,⟨2,0xda86de42d51d76848c,0x120110111100,[.raw 2 0x37d755f 27 0xa46053c0a39052d14220220061f021c0218080f1e150148020004]⟩,⟨2,0x217cae577f6b927ba1172,0x1001010200110,[.raw 2 0x1f77fd7 18 0x1480143013a0139013402220c013d020004]⟩,⟨2,0x49c74669143301b37ee4,0x1021010000111,[.raw 2 0x1f77fd5 6 0x13102013d02]⟩,⟨2,0x1f843e5bcf73a9e8c5eda,0x1001010100120,[.raw 2 0x1f777df 20 0x1480143013a0139013402220c01350224020306]⟩,⟨2,0x11d31877b97e001fac0f4,0x1010010200110,[.raw 2 0x1df7fd7 14 0x13202240223060138012c012806]⟩,⟨2,0x81d70f9cafa827b0112a,0x1012010000110,[.raw 2 0x1df7fd7 10 0x132020138012c012806]⟩,⟨2,0x5fa9b8fa500a5d075804,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1310201380134012806]⟩,⟨2,0x2f207734a700c1d540b0,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1380131012c06013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3368.length) := [(0x96f3aa30ce979d9e53ca,0,41),(0xe3c449451f0c4f731d88,3,38),(0x2189f4d21f501d676b330,13,13),(0x7a4f7fb8c9af6184716b8,13,62),(0x2953916605fd767aa2180,13,63),(0x2d143a634738c22eb6acc,15,15),(0xf5cfaafc882fe92d9bb4,15,49),(0x2493b317eefe77d26544,15,62),(0x89636743cd17a7600758,16,43),(0x412b7e71b4403734dcffc,16,62),(0x226b9dd6dd95eaecb270c,18,18),(0x24512bbac3f4802a7169c,18,56),(0x218ea081902f5fd82c1fe,18,58),(0xff0881b2be1b2469aad8,22,22),(0x12de127e6af6862bd8bd2,23,70),(0x23f425453d7b9ffb6b1c8,24,24),(0x1f715bdf5a6abcdfeee,25,43),(0x4da426371f47d68b35896,25,50),(0x220388d00782b3e0c1646,26,50),(0x187403ed52f6237e5a510,26,60),(0x106e7f4a2dddaa413e366,27,52),(0x56ca964c8b3532104394,28,31),(0x15fe0648d332c8e28c19a,28,45),(0x24375ae0bd5ba90f355a8,28,68),(0x44230ba2efff151079afc,29,52),(0x3ad768b11d881d465f2,30,44),(0x1de509ce39033d124b814,30,72),(0x254ff30a51d660253373c,31,31),(0xe7a19831611336e76bc,31,32),(0x4dc4af8d5584c01327fae,31,70),(0x4236adb4baa6da0643ac2,32,45),(0xf9e59358a637d0a46c24,33,63),(0x474b3023936fc3153d1e8,34,38),(0x34f3f85748260b94d0766,34,42),(0x22884d9d0e4294bb6b19c,34,43),(0x3d29810dd5fe27956ef76,36,38),(0x5dc03bad5206a09df48a,36,42),(0x2eef5700f4a2aba2019f0,36,43),(0x1572bfc9cd077248eb0b,38,45),(0x1642b37c085e1483fdb5,38,57),(0xb6760a9e6ae56a21e637,38,66),(0xce104f9391b4ed948f4b,38,72),(0x1aa3b00cfae167f68340,39,45),(0x122b4c5d86efb592f5fea,39,52),(0xc242325dc39c057c816c,39,57),(0x783e1ed96d995a385ea3,39,72),(0x42cbb8678c664e49327f,41,57),(0x81e8898c2f7051c72393,41,72),(0x138f1e94ce70a1feceb5,42,44),(0x4c001e8a190024015a43,42,45),(0x2bd685dbcc23cb20327c,42,57),(0x48efdca6c3df7a172ad,43,43),(0x845575b6446115312f90,43,56),(0x30e7da83f617148c3cbd,43,57),(0x3ece9146dc7d36e3a039,43,58),(0x6a15baeb58c24f44c2ba,43,62),(0x1f72773e2b6a1ef6be8c6,43,63)]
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
theorem conclusion : AffineWireTree.Solves t3368 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3368

namespace W113Vega13.C04.N3370
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3370
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3370.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x4c6177629a805fc5fc7b0c,0x1012010000110,[.raw 2 0x1df7fd7 27 0x1320201964819391937642d192c062b64280127461c781203c215]⟩,⟨2,0x2e5a15f9be674d79b104c2a,0x1001010200110,[.raw 2 0x1f77fd7 29 0x14490a43053f0a371433052d012b1e243223142208182d17013d020004]⟩,⟨2,0xd68a3d61f8dc00fec866,0x1001010200111,[.raw 2 0x1f77fd5 31 0x3c496443143a19370f314130142e042b0a246423018222161901d719013d02]⟩,⟨2,0x1a21132efcd76a984f6772,0x1001010201111,[.raw 2 0x1f77f55 31 0xf490f43053f0a39012b0a241e230a2206170816021202101403321b014402]⟩,⟨2,0x11a18435bf1c7a306d895a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x3c6fa472695c9e55a27446,0x2100100110100,[.raw 2 0x37df5df 8 0x13a020130020304]⟩,⟨2,0x4e8b229387c82169997c3c,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x13184c9d43a08d73766050,0x1110210000110,[.raw 2 0x15f7fd7 25 0xa49053f053a0f32052d2824021f021d0210040f1e15012802]⟩,⟨2,0x3a7f495fbb79ecbe8ecd44,0x1110012000111,[.raw 2 0x15f7fd5 23 0x54905470f3e0f3a1430142e041f0219040f2813013602]⟩,⟨2,0x3b190c6d46d439639cfbb8,0x1110210001110,[.raw 2 0x15f7f57 36 0x2d4932420541373f05395f32282d022b028e24181f0210280f02840301c31b0137020004]⟩,⟨2,0x581c57667cd7a02e76610,0x1010010201110,[.raw 2 0x1df7f57 33 0x1320224022302030805490548053a14370a2e052c0a22021d021c06120a001e17]⟩,⟨2,0xa03e8af0622d39e499dfe8,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0xe00e00227cf76dbdb8ea6e,0x110021000110,[.raw 2 0x35fdfd7 8 0x134020141020004]⟩,⟨2,0x1ba954c62e9220758d338c,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x121039cdf64a24c6c6d3a40,0x111001020011,[.raw 2 0x357dff5 10 0x13502013c0224020306]⟩,⟨2,0x25106ed18c27aca10c7920,0x1001011020011,[.raw 2 0x1f75ff5 10 0x13a0139013006014002]⟩,⟨2,0x3c4f31e5998ed5a77a9e10,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380132012806012c02]⟩,⟨2,0x961e9a2fdbfa235cd7cef2,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0224020306012c02]⟩,⟨2,0x740b9188c7c81f3c9f5622,0x1201110001,[.raw 2 0x3f7d5fd 36 0x1370200042d4932420541373f05395f32282d022b028e24181f0210280f02840301c31b]⟩,⟨2,0x49c95eab6f1569d917b1ca,0x110101010021,[.raw 2 0x35dddfd 31 0x13502240414490a43053f0a361433052d012b1e2432231422081846032d19]⟩,⟨2,0x7ec49cd02f20f1192910fa,0x110101011021,[.raw 2 0x35ddd7d 31 0x135022402030614490a43053f0a371433052d012b1e243223142208182d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3370.length) := [(0x1e18625f74d24c8ac00fce,0,41),(0x9c8fced4ad2cea60c9a0a0,3,43),(0x239305e00cc1b59140861c,13,13),(0x17ed927ce84f7e26d2a2d28,13,57),(0xfa5b6bdd51b196832cd15e,13,62),(0x348dcbf88e44ee5b26a840,15,15),(0x1eef9fe0deea866ad2a7974,15,62),(0x202eb957dc3bcedb2e6f4e6,15,73),(0x3506664675bb5d8ca92be9c,16,50),(0x22275c1ab2565c4aa40191e,16,73),(0x22486ea9fe67842ff558d76,17,63),(0xec26e40f22826ec3d9a5f2,19,57),(0x7bdc5b364eb8577c400df2,20,57),(0x52c4a09f61644cebc097c0,21,34),(0x2cbf7481cfab8cadf1f0774,21,35),(0x1a94d877551089630d446c,22,22),(0x16346b72f0337ae17b671a,22,48),(0x2d33e082b9e8f50e7064be2,22,51),(0xd6fe2d728cadea122b2238,24,36),(0x4670694e7c31008d3402872,24,57),(0xf5f544c8873c8b2f295dc,25,48),(0x2f428d20ca765fadb9c1080,25,49),(0x36ad9212cb46b82184d1576,25,63),(0x29c6741424115192a3b7fe,25,69),(0x3276a67ebdf4764a52021b4,25,73),(0x1be415837582d50139b174c,26,34),(0x424947b49da967841c5676c,26,36),(0x16b53f28efdf58e9d951378,26,57),(0x197c415ec26a7a26be791a,28,44),(0x10194052293718168651aec,28,45),(0x6962317cec63e78ad1f970,29,36),(0x6d3915036ae19a248c19e,29,45),(0x1b73353ddd445621747db22,29,63),(0x9e15dcc833206219f09f92,31,49),(0x857552fbc73f58a079128a,31,62),(0x30947d5873f4122fc61bac,32,52),(0x362e1593bc3fc3c809ef594,33,36),(0x1255dfd2da79285729489b0,33,52),(0xace8a5eec92268fa325ae,33,62),(0x73e169f6e0c403fff9445e,34,42),(0x5517c1fbd4a5b9854f578e,34,43),(0x123194f9c24eacfa73d4192,35,38),(0xc2dcd6584a6c54eb0cdc58,35,43),(0x30dc680b61c21aac8a48244,36,38),(0xbd5ad048e0e308a6200cd8,36,41),(0x29e1e767bfc392d431d3c8,36,42),(0x290f1f6d40de322ccd4481c,36,43),(0x1d4922d549fe530d0c3e61c,36,69),(0x36fe5fbe79d3a5adbef59c,38,63),(0x27098eec1d5cccf2f8b1b7,39,57),(0x23b79813b21a15163b4c35,39,63),(0x3a59389458e2de0e845007,41,57),(0x26deec7e8cd53b43120b6,43,43),(0x73184e2bbcaaed7fe24382,43,51),(0x45d22c4229185eb1867522,43,54),(0x18017ae003dcc7a2abe7e0,43,57),(0x6a2422d1cc7f55486c8ffe,43,63),(0xef9a95b66d5c2a16255239,43,73),(0x46621e46c7eb123cbe3c62c,45,45),(0x359acb188550d065ed04b89,45,50),(0x16c1b66b766d743e53dc6f2,45,63),(0x3b715577747150f94b873a3,46,46),(0x3a8eac8ce43ccdf18565e97,46,62),(0x284d77a7f537f351666ce2c,51,73),(0x7a1bd30ed5e15cd08c9360,55,55),(0x55fee40ebfe095c1b9d5f4a,56,56),(0x275c3e7e41df25458485a34,57,63),(0xe4bfc936757509dc68973,57,73),(0x1fa1e0c6ece6a07c6a92932,61,73),(0x2578f3aaf733a939a5d7a42,62,62),(0x141f42477e03e66267d770,65,73)]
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
theorem conclusion : AffineWireTree.Solves t3370 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3370

namespace W113Vega13.C04.N3371
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3371
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3371.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x8d4a136,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x3cc66fc,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0xa3fd338,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x7be57c9,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0224020306012c02]⟩,⟨2,0xad1d8b2,0x1110012000111,[.raw 2 0x15f7fd5 15 0x141013e013a0130022e020b013602]⟩,⟨2,0x69c8d42,0x1101210000,[.raw 2 0x3f5ddff 12 0x137020141013e012e022208]⟩,⟨2,0x4149c24,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02014102]⟩,⟨2,0x4f98cf7,0x211011001011,[.raw 2 0x3d75f75 8 0x12c020304013a02]⟩,⟨2,0x27f07bd,0x1021010000111,[.raw 2 0x1f77fd5 6 0x13102013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3371.length) := [(0x4336b,0,0),(0x8694a,0,1),(0x86962,0,2),(0x8676e,0,3),(0x866ea,0,4),(0x86768,0,5),(0x8674c,0,6),(0x8675b,0,7),(0x86764,0,8),(0x8673e,0,9),(0x86773,0,10),(0x8674d,0,11),(0x8675b,0,12),(0x16f1eff16,0,52),(0x1597f59e6,0,57),(0x10d6e9c44,0,58),(0x4bed8ff1,0,62),(0x17523f41b,0,63),(0x12dfba39f,0,67),(0x43357,1,1),(0x866a0,1,2),(0x867a2,1,3),(0x868ca,1,4),(0x86790,1,5),(0x867cc,1,6),(0x86725,1,7),(0x867a6,1,8),(0x867c8,1,9),(0x86713,1,10),(0x867f7,1,11),(0x866c7,1,12),(0x43339,2,2),(0x8678e,2,3),(0x869a0,2,4),(0x8674e,2,5),(0x86798,2,6),(0x86767,2,7),(0x8676c,2,8),(0x867b8,2,9),(0x86777,2,10),(0x8671b,2,11),(0x867d5,2,12),(0x433ec,3,3),(0xf485a7f8,3,4),(0x867de,3,5),(0x867e8,3,6),(0x867e1,3,7),(0x867d0,3,8),(0x867d4,3,9),(0x867eb,3,10),(0x867e3,3,11),(0x867ed,3,12),(0x6edd870,3,38),(0x66b257e,3,46),(0x3cf20513,3,49),(0x2f85ff98,3,52),(0x2be47972,3,60),(0x3bcfbbc1,3,62),(0xa722179,3,64),(0x431e7,4,4),(0x867f2,4,5),(0x86806,4,6),(0x867b3,4,7),(0x8685c,4,8),(0x8687c,4,9),(0x8676b,4,10),(0x868c9,4,11),(0x86479,4,12),(0x18ee5fce,4,34),(0x91742a20,4,36),(0x433e5,5,5),(0x867ba,5,6),(0x86809,5,7),(0x8679a,5,8),(0x867a0,5,9),(0x867a1,5,10),(0x8683b,5,11),(0x86895,5,12),(0x433d1,6,6),(0x867fb,6,7),(0x86798,6,8),(0x86778,6,9),(0x86783,6,10),(0x86811,6,11),(0x86885,6,12),(0x433e0,7,7),(0x8680d,7,8),(0x867d3,7,9),(0x86878,7,10),(0x8670c,7,11),(0x86800,7,12),(0x433c2,8,8),(0x8678e,8,9),(0x86839,8,10),(0x86721,8,11),(0x8690f,8,12),(0x433a8,9,9),(0x86833,9,10),(0x866ff,9,11),(0x868ff,9,12),(0x43485,10,10),(0x8662c,10,11),(0x86874,10,12),(0x4351f,11,11),(0x86842,11,12),(0x4327b,12,12),(0x1a0d77,18,43),(0x7122b34,18,73),(0x5e0637,19,43),(0x3bea1a0e,23,34),(0xfa7994,25,34),(0xb0188cd,29,57),(0x5744857,34,40),(0x3103e8e,34,43),(0x7cfaa203,34,56),(0xe45c9bb4,34,57),(0xe15f31e,34,59),(0xa13f3463,34,62),(0xd8f59573,34,69),(0x1277286c7,34,72),(0x58e4a70a,34,73),(0xc613d28a,35,49),(0x116c6e385,35,50),(0x15c2f845,35,64),(0x312635e,35,70),(0x6f7ce99d,35,73),(0xd746826,36,43),(0x1b8eddd94,36,49),(0x64226cb4,36,57),(0x7bcd6f89,36,58),(0x8ee0beef,36,59),(0x48fe8d77,36,62),(0x47ea170f,36,64),(0x1ba7d0c2,36,69),(0x3313983c,36,70),(0xdb317fb9,36,72),(0x215e5652c,36,73),(0x1cf9ec,39,43),(0x9dc36d2,43,45),(0x53eb0b,43,54),(0x6c239e1,43,56),(0x13d1331,43,58),(0x1cf016c,43,63),(0x13a219c,43,66),(0x48953dc,43,67),(0xadc9e6,43,73),(0x8b375c00,45,73),(0x1504738e,46,50),(0xc9fb3b3,46,52),(0x58d290f7,49,50),(0x574c3358,49,57),(0x2ee8a070,50,50),(0x1464f8b,50,60),(0xeadda1,53,57),(0x40408a4,56,73),(0x37c917f6,57,57),(0x2ad17ae8,57,63),(0x118ae96d,57,69),(0x623de012,57,73),(0x4e357b67,58,63),(0x3f1f0f50,58,73),(0x5af43a7,62,62),(0x18d5db09,62,64),(0xc40a7d3,63,70),(0x2ac080a0,63,72),(0x3a134654,63,73),(0x33b8335c,66,73),(0x33b53813,67,73)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xf3215,![0,9,-5,-1,40,-7,-7,-4,-16,-16,-7,-5,37]),(0x15ea9c72,![0,0,0,0,1,1,1,-1,-1,-1,-2,-3,4]),(0x137d75,![0,7,-6,0,14,5,5,-12,-11,-11,-27,40,2]),(0x354b29,![0,4,5,0,-16,-22,-22,40,4,4,-7,20,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3371 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3371

namespace W113Vega13.C04.N3372
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3372
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3372.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 34 → CachedRows.Data := ![⟨2,0x1340889b550898dab9f918c8a,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02014102]⟩,⟨2,0x12454723e0d1a4a5884a977c0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x2bb7b7696d0f94709df2a92c,0x110012001111,[.raw 2 0x35f7f55 15 0x12e020304013a01370130012f0209]⟩,⟨2,0x2e4b2ea10635222bbceb7574,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0x314402c7840479fc546c5074,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013c0224020306]⟩,⟨2,0x4ea6da25855a003f8e528148,0x1001102110000,[.raw 2 0x1f5f5ff 15 0x13a01370130012f0209012e020304]⟩,⟨2,0x14554c92ad7547042b3d39c8c,0x110011000210,[.raw 2 0x35f5ff7 10 0x1340201380131012806]⟩,⟨2,0x1b6e0498d32266e3f5d9cd6a,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e0201380132012806]⟩,⟨2,0xd40a0f8635b44a29bce98ca,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0xa60f49cd45adead00e473ba8,0x1110210001110,[.raw 2 0x15f7f57 14 0x1320224020b0203080137020004]⟩,⟨2,0x22fc64b6e4bab6ae61f3b826,0x1201110001,[.raw 2 0x3f7d5fd 14 0x13702000401320224020b020308]⟩,⟨2,0x13f5aefd1624564b38d9c9448,0x1101210001,[.raw 2 0x3f5ddfd 14 0x1370200040141013e0134022208]⟩,⟨2,0x1796fa43c8e926a75c2b79920,0x110101020010,[.raw 2 0x35ddff7 23 0x5d54304290b27078424282101b41d6e1807e80f013b02]⟩,⟨2,0x74e2dce9337539c7ddc52042,0x110101020011,[.raw 2 0x35ddff5 19 0x1e4301293c240a210c1d3c00550d013c020304]⟩,⟨2,0xbb04e24d3c7d6a8b51e11de2,0x111001020011,[.raw 2 0x357dff5 10 0x13502013c0224020306]⟩,⟨2,0x3a1b8b90c31040fb5795ee34,0x111012000011,[.raw 2 0x3577ff5 12 0x12c02013e013c0136022408]⟩,⟨2,0x217a103b4be61696fbd4fbf4,0x110121000011,[.raw 2 0x35ddff5 10 0x12c022404013c020304]⟩,⟨2,0x240d93208afb694f2a391e6e,0x110001020111,[.raw 2 0x35fdfd5 37 0x1ff43323e693b019b3a373501963101cd2e022b0196282c21142002156400039f1b014102]⟩,⟨2,0x27d7513585dabdccf1527328,0x102101110000,[.raw 2 0x37dd5ff 10 0x137020b040131020304]⟩,⟨2,0x4823f3388b5e83bf38110fec,0x1102100111001,[.raw 2 0x17df57d 10 0x1420201340132012806]⟩,⟨2,0x987fcdaca866b087b08585ec,0x1101001010021,[.raw 2 0x177ddfd 29 0x13f013a013902000805430a360534053214241422041f021804160f13]⟩,⟨2,0x42f54e5c98ccdfdf274f9cf8,0x100101111200,[.raw 2 0x37dd57f 10 0x1380134012806013102]⟩,⟨2,0x1ec34a1d3d604d586e4dabfc,0x1002100111101,[.raw 2 0x1fdf55d 10 0x1380131012806012d02]⟩,⟨2,0x85c8ccc045e13c63dfc82ed6,0x1001100110201,[.raw 2 0x1f5f5fd 12 0x13a01310128060134020304]⟩,⟨2,0x53bdcc35ad9e4d10b8a1c1ae,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1380132012806012e02]⟩,⟨2,0x1d389cced8d7ac69a0f6ecf8,0x1001100111201,[.raw 2 0x1f5f57d 10 0x1380131012806013402]⟩,⟨2,0x8c48295a7e3efaf2876ccec6,0x1021010000111,[.raw 2 0x1f77fd5 6 0x13102013d02]⟩,⟨2,0x5354bde8884b80d645496c36,0x1012010000110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,0xf2a28d88f7b7356075347fa4,0x1012010001110,[.raw 2 0x1df7f57 12 0x132020304013a012c012806]⟩,⟨2,0x30d914946a494e2d3a4f529c,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1310201380134012806]⟩,⟨2,0x3c8001047af46f4ee104324e,0x1110010200110,[.raw 2 0x15f7fd7 17 0x141013e013a023401300422020d012802]⟩,⟨2,0x467002ac7075b89527e43df4,0x112111100,[.raw 2 0x3fd755f 14 0x13b01360134022408013f020004]⟩,⟨2,0x2150dd8c9c5d7483d970b564,0x101101011020,[.raw 2 0x375dd7f 33 0x19432342143f0f390a370a360a2d012b0a240e1f0c180212281901310224022306]⟩,⟨2,0xa1544f4dbfece46ab2c1b240,0x101101011021,[.raw 2 0x375dd7d 42 0x1e14304a6426441643f03c2396436642d1a2b012702841f01b41d5a1801dc1208cc1b01320224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3372.length) := [(0x35f1aa3d5ff6cf8023bb63e54,0,41),(0x474762432d0e02a2c753c24,3,41),(0x3c039709c2989299f9078eac,14,43),(0x269f33049703ff20a8bbaf0e8,14,62),(0x6eaa68ee40a782c4de7d133c,15,15),(0x182c8ead6983336856a65540,15,31),(0x193727c65a6c29d69c8516b6,15,43),(0x60ee6c5259980abff8754438,15,56),(0x3f8b352f7d8b2b216cc9d830,16,22),(0x249133812ca881e952a38004,16,43),(0x285ce812f425026dcf4a22222,16,64),(0x2ed56491be8d39fc40236f204,18,18),(0x3941a27e8733e07c34bcfbca,18,43),(0x3a5fbe6404eb74956f5de1c84,19,67),(0x7e8ed6a339a44fc1c58bebd8,20,22),(0xff47df0695965e059f3bf4dc,20,31),(0x6d2a2014f6db6f882052d46ee,21,45),(0xb77715aa3a928c688a80efb8,21,63),(0x8524591dea5b616070929fe,22,39),(0x7acdd30df870c895ee43bc,22,42),(0x179a0ab28bd6dba89c66869b8,23,51),(0x68dcd75f1f7cf4d376128854,23,65),(0xefdd45d600e71d65b1e46dd4,24,24),(0x2ce84930d315a8026cfcd60c,24,57),(0xe261d4820c1cff61fdefb30,25,43),(0x14781a67cd43ac321a41928e8,25,49),(0x39632a8f1e6e217ab0456c38,25,66),(0x44d97d76bccce1bbb5fd94a9c,26,50),(0x297ef1b6f78ce451cf94cfa52,26,66),(0xdd873c1b6dcbdee76626b7b8,27,51),(0x16f7be7288966bc1373b24736,28,67),(0x9070414ba3332a3b614f954,29,57),(0x2b57c7164d3fdfd7809898eb4,29,67),(0x1c83e7a2b5060df0b100ec730,31,31),(0x1a41498259031098e97539680,31,32),(0x28d6870b0f1a8e776bdabc0a,31,50),(0x2b3383a04ce7c00f82c70b8d0,32,34),(0x859c93aa049c906266f76b4b6,33,67),(0x58aa022bb9fa55d9d1171fe8,34,38),(0x11c2720812e1252459b3bf98a,34,39),(0x48f13053d6f2b3b70487e488,34,41),(0x7e8c15671b110fb2d143fe12,35,43),(0x8d6caff1116c9a05109872d6,36,38),(0x1da569496b6f96270cd0a42a0,36,39),(0x694a00fdda5742e47143b940,36,41),(0x11b09631a5c01415f7d95817,38,63),(0x65f487508355c3ceae975427,39,50),(0x58862be6b61601a53f7a406f,39,63),(0x1420ff1a3dad41ced3c2a8f63,39,67),(0x42f788ca99c4e382ed4dc8658,40,55),(0x9879dc55c7ff46c82b2389c1,41,67),(0x1da7809d2d83d0454293ad7,42,43),(0x52586d6b650eb10d1156574f,42,55),(0xe9c5b96425fdfaee2f84daf,43,44),(0xdd4068a2b6be022d55ae5d8,43,46),(0x5757b04193ca495a9cb726e2,43,58),(0xcf86fa74a8c3a712b5e4817,43,66),(0x4cd5e72f557c7a4c95832c129,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t3372 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3372

namespace W113Vega13.C04.N3373
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3373
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3373.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x654434,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x5c1f5a3,0x2100100110100,[.raw 2 0x37df5df 8 0x13a020130020304]⟩,⟨2,0xd061699,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0xc824848,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013602]⟩,⟨2,0xeba0d1,0x1110210001111,[.raw 2 0x15f7f55 14 0x1380131012c022402030a013702]⟩,⟨2,0x4b1a3f5,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0x7af4052,0x1012010000111,[.raw 2 0x1df7fd5 33 0x131025f3f053901c33801be3602a72d042b0220021e2a1c041802135012039019]⟩,⟨2,0x795017,0x1021010000111,[.raw 2 0x1f77fd5 6 0x13102013d02]⟩,⟨2,0x7ca6418,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13f0138013306012c02]⟩,⟨2,0x1cec86,0x111001021011,[.raw 2 0x357df75 10 0x135020304013c022404]⟩,⟨2,0x18c7d97,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13c022404012c020304]⟩,⟨2,0x12d7493,0x2101111000,[.raw 2 0x3fdd57f 10 0x1360201380131012c06]⟩,⟨2,0x27af39f,0x1102111000,[.raw 2 0x3f5f57f 8 0x13602012e020c04]⟩,⟨2,0xa01cc0,0x1101210000,[.raw 2 0x3f5ddff 10 0x13702013e0222020706]⟩,⟨2,0x6908f4,0x1101211000,[.raw 2 0x3f5dd7f 10 0x13602012e0222020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3373.length) := [(0x23ad6,0,0),(0x47817,0,1),(0x47b46,0,2),(0x47a42,0,3),(0x47bb0,0,4),(0x477ef,0,5),(0x477b5,0,6),(0x47d8b,0,7),(0x47ac2,0,8),(0x47aec,0,9),(0x47adb,0,10),(0x47b73,0,11),(0x47e57,0,12),(0x18f7bd7c4,0,35),(0x24032,1,1),(0x47403,1,2),(0x47a38,1,3),(0x47a15,1,4),(0x47d01,1,5),(0x47d67,1,6),(0x47706,1,7),(0x47999,1,8),(0x47993,1,9),(0x47d4a,1,10),(0x478a0,1,11),(0x47314,1,12),(0x240c6,2,2),(0x47a49,2,3),(0x47b48,2,4),(0x474e1,2,5),(0x47559,2,6),(0x480dd,2,7),(0x47afa,2,8),(0x47aa2,2,9),(0x4777d,2,10),(0x47c55,2,11),(0x4849b,2,12),(0x92b7d3d0,2,36),(0x23d1d,3,3),(0x47a52,3,4),(0x47a4d,3,5),(0x47a3e,3,6),(0x47a63,3,7),(0x47a41,3,8),(0x47a4b,3,9),(0x47a55,3,10),(0x47a4b,3,11),(0x47a67,3,12),(0x3207ff9,3,15),(0x27f19d0d,3,28),(0x176f8ed,3,32),(0x15a909d8,3,33),(0xab4354de,3,58),(0x8db1df3e,3,59),(0xf414880d,3,63),(0x238a6,4,4),(0x47dda,4,5),(0x47dbc,4,6),(0x4774b,4,7),(0x47d31,4,8),(0x47d05,4,9),(0x47d09,4,10),(0x4779f,4,11),(0x47123,4,12),(0x23df5,5,5),(0x47bef,5,6),(0x47b17,5,7),(0x4782e,5,8),(0x4782b,5,9),(0x47a77,5,10),(0x47742,5,11),(0x47e0f,5,12),(0x23dec,6,6),(0x47add,6,7),(0x477f3,6,8),(0x4780a,6,9),(0x47a45,6,10),(0x4770c,6,11),(0x47def,6,12),(0x23bce,7,7),(0x47a2b,7,8),(0x47a6f,7,9),(0x4795c,7,10),(0x47c6e,7,11),(0x47868,7,12),(0x219f6c6b,7,50),(0x23d38,8,8),(0x47a28,8,9),(0x47a09,8,10),(0x47eab,8,11),(0x47ae8,8,12),(0x23d38,9,9),(0x47a1d,9,10),(0x47e75,9,11),(0x47b2c,9,12),(0x23b91,10,10),(0x4789c,10,11),(0x47b78,10,12),(0x23d22,11,11),(0x47908,11,12),(0x16fdfac,11,43),(0x35df313,11,63),(0x23a55,12,12),(0x4737d1,15,43),(0x1ffd75c,18,43),(0x11bc815,18,63),(0xece6927,20,34),(0xad55b84,22,62),(0x21e5d7a5,24,34),(0x4ff773,24,43),(0x7308acb,27,36),(0x6fcf1502,28,36),(0xa58c70c,28,57),(0x1ff23122,29,34),(0x25e7df8,31,43),(0x16350908,31,62),(0x19016868,32,34),(0x1443d0e6,32,36),(0x22ac980,32,45),(0x3a0fc3a,32,51),(0x2215cd75,33,34),(0x7a70af4,34,38),(0x1036ca88,34,40),(0x53cdbcc,34,43),(0x20a15918,34,50),(0x46130026,34,59),(0x1d0e2862,34,60),(0x9439613c,34,63),(0xda4814ab,35,49),(0xc5cd258e,36,49),(0x92db10d7,36,52),(0x379ab059,36,53),(0xff0ffd92,36,56),(0xaa9b1eff,36,58),(0x3715bf67,36,59),(0x1bc7ae276,36,63),(0x16eb341,37,43),(0x9d8b2d,43,49),(0x5f6a680,43,50),(0x58c2409,43,56),(0x108b8b1,43,58),(0x5f244d8b,44,63),(0x95c1036,45,50),(0x10de0915,45,55),(0x2cad9705,45,62),(0x17b6057f,45,63),(0x64a72a4a,46,50),(0x89171b27,48,50),(0x7832eddd,49,63),(0x55a90877,50,51),(0x843357d6,51,62),(0xc41aa3c6,51,63),(0x1665bdf,52,62),(0x295bef,55,57),(0x1d25e8eb,57,61),(0x202d72b4,62,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(62978,![3,7,-16,0,40,-18,-18,25,-13,-13,5,27,14]),(0x4e7a8,![1,7,-3,0,18,-12,-12,0,0,0,-31,9,40]),(0x168c7d,![4,-17,22,0,-3,-27,-27,8,15,15,7,40,-14]),(0xb16b6,![7,39,-40,0,11,-6,-6,-15,9,9,-6,18,-26]),(0x1e352c,![31,16,-16,0,13,-10,-10,8,-11,-11,5,8,40]),(0x2e794,![10,-32,35,0,-21,-5,-5,-14,22,22,-40,1,32]),(59214,![13,7,-7,0,-40,9,9,0,18,18,4,-17,-31]),(0x2c4d69,![7,13,-21,0,14,5,5,8,2,2,-24,-40,17]),(0x1fb578,![15,-25,40,0,5,-16,-16,14,-5,-5,-18,19,40]),(0x1b786aa,![2,0,0,0,-1,1,1,1,0,0,-1,-4,1]),(0x7f2ae,![40,0,25,0,-8,13,13,-34,-6,-6,-15,15,-31])]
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
theorem conclusion : AffineWireTree.Solves t3373 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3373

namespace W113Vega13.C04.N3375
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3375
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3375.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xc886fdbb7019da929df28,0x1001010200110,[.raw 2 0x1f77fd7 31 0x1963f01963e01963a7d331932062b01270a1978163c1202c515013d020004]⟩,⟨2,0x16e1c9392ca70ab30ab3ce,0x1001010200111,[.raw 2 0x1f77fd5 37 0x2c53f02ac3e02933a643101c8300c2b022a32241e19028416018c1204a60005bc19013d02]⟩,⟨2,0x2b2fe933bc865dd1f659c8,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x179f13408a591f94aff308,0x1011010000211,[.raw 2 0x1d77ff5 25 0x13102143f0a3e0538012b1420041f041a04170e12020f3c15]⟩,⟨2,0x13e881cd03dd8a7865014a,0x1011010001211,[.raw 2 0x1d77f75 23 0x1310203040a3f143a0537052e0a280620021b02191e11]⟩,⟨2,0x253510e420e5736f98b3ca,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0x1b162acc52dd3b2f730cb6,0x1110012000110,[.raw 2 0x15f7fd7 8 0x134020c04012802]⟩,⟨2,0x2d69d3b7e12ea41d55e8c,0x1011012000010,[.raw 2 0x1d77ff7 10 0x133020138012e012806]⟩,⟨2,0x20f93e32a01406ca34577e,0x1010010201110,[.raw 2 0x1df7f57 38 0x1320224022302030801af3e7d3a7d37193501af2e642c062b012a3c1c01821201fa0003c217]⟩,⟨2,0x1ac053e41126e442ab3b4c,0x1001010100120,[.raw 2 0x1f777df 33 0x1963f01963e01963a7d331932062b01270a1978163c1202c51501350224020306]⟩,⟨2,0x2f65287eb3ea591af29f8c,0x1001010101120,[.raw 2 0x1f7775f 36 0x7d3f05380a3678330a2d052b01dc22061a321838163412061001dc0302891b0135022404]⟩,⟨2,0xcad20e0588bca9baf05b8,0x110012000110,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,0x224db25e7e49094c075408,0x111021000011,[.raw 2 0x357dff5 10 0x12c02013c0224020306]⟩,⟨2,0x19d3fef147f43ac791f386,0x100102111100,[.raw 2 0x37df55f 25 0x143f0a3e0538012b1420041f041a04170e12020f3c15013002]⟩,⟨2,0x12400e9f3b2ba51f3303a2,0x111001020011,[.raw 2 0x357dff5 10 0x13502013c0224020306]⟩,⟨2,0xee93a1d1a599807f0574c,0x2101111000,[.raw 2 0x3fdd57f 10 0x1360201380131012c06]⟩,⟨2,0x243d5305a5a63a072215a,0x2101111001,[.raw 2 0x3fdd57d 10 0x1280201380132012c06]⟩,⟨2,0x77a8a7a163e8ea9124d72,0x1201110001,[.raw 2 0x3f7d5fd 16 0x13702000401380132012c022402030a]⟩,⟨2,0x265669a198582f20b2fa6,0x1101210001,[.raw 2 0x3f5ddfd 14 0x13702000401340222020c020308]⟩,⟨2,0x33d7a7181cca4b7af9d2dc,0x110101010021,[.raw 2 0x35dddfd 36 0x1350224047d3f05380a3678330a2d052b01dc22061a321838163412061001dc0302891b]⟩,⟨2,0x135cec741780bddf52823a,0x1000110120100,[.raw 2 0x1fd77df 10 0x13c0224040135020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3375.length) := [(0xfd5076b69d890c753bdda,0,41),(0x291ff2f25bae4c7f7c899a,3,38),(0x3edbd90968335ccd1c6bf0,13,13),(0x4d913286be4e047f0ef7e0,13,36),(0x3443987208d6b032d3b870,13,50),(0x27ab9ec0b72d27a82661a,13,57),(0x24c7b20b82e62cf7d69ad4,13,63),(0x502d9c0eabff9851a857e2,14,51),(0x21e0ccc3d6f956d4fbd734,15,36),(0x1f52165cf50a49fa764c9c,15,46),(0x4317a98aff397bfdbd8af8,16,49),(0x4c1cbb14b22fd93734fde8,17,63),(0x650fd18639b9d31f77e840,18,18),(0x7f89ff24fcb65a7fb99a0,18,43),(0x692b528d889a1e1b51a60a,18,51),(0x6ac439f2aac4b2392728e0,18,57),(0x26ca4f27c67f7696f416d0,18,58),(0x4c065755c58efcdf986cac,18,60),(0x32b165bc18117960012d64,18,62),(0x2f249b9332746ca137ba18,22,22),(0xd57eeffe07ae4e90ca49dc,22,35),(0x1e870fe0495a9af984d8e8,22,51),(0x7135e487725bbaf047f23e,22,63),(0x13dc8c1e0582221fdd07490,23,34),(0x2281b4d7aad9cd96104456,23,48),(0xfb0267145ecaa21101de6,23,51),(0xd9298fa88edab1b551afe8,24,34),(0x3d8c7d5ac08c43cbc97aea,24,48),(0x4c1c4cf2de489a877cfa92,24,51),(0x7ce73d11411721a67783a,25,48),(0xe878853ab47a9d560e15f2,25,49),(0x63d3d7e6a2d7ca442179e,25,62),(0x6dafad32b2c97ca3e3a50,26,34),(0xcea1f96107bf8d28c79dc0,26,36),(0x20bb81a113042e822726f0,26,63),(0x30c55f70e37f67694e3cf4,29,29),(0x2a288043c9fb62b5bcd646,29,63),(0x4a83b703ecedab7ff5e220,30,34),(0x594bc9e4c9a72869e572a6,31,49),(0x5a4b8734c47a9e28628e48,31,50),(0xf690f2c7626ffeb49e46c,32,32),(0x2fd66cb054b57a0645918,32,61),(0x2291a9a4a32068c7e43c584,33,36),(0x4741a78f5679dc4156deea,33,63),(0x115119a4fadc7116c9495e,34,38),(0x3938a3fc01a387249b6fd8,34,43),(0x1d00e530459aa22814f4a0,35,38),(0xa67c870bbb52206d6029c,35,39),(0x6ed107c4759fcbb3d461ea,36,38),(0x19173ea0b038424ad7fbe6,36,41),(0x1ec98e861b3a1767d3b8a8,36,43),(0x1150bd3b959db8e1393ba8,38,63),(0xaf4ad16ba9988201bb58,39,50),(0x6731b925886548e0c27d2,41,49),(0x6317147f5ad973a21de22,41,63),(0x6202722b465502e9fe617,42,63),(0x19c76712e1b1ecfa043,43,43),(0x1f202f5c815af9a88df2b9,43,48),(0x9c13c7df1a80b600db313,43,51),(0x1b1912865a21146eb33369,43,56),(0x1128665eb2c7946edf3f6,43,57),(0x23da186733d07916af033,43,58),(0x16eb133588a38121f68122,43,63),(0x17180ea965d06eacc39e47,45,45),(0x5087db10e4874ed95950d,50,57),(0x1302022df1b61d97b05e301,51,54),(0x98689616e794be6ea3c50d,51,55),(0x4720eb0728ed079139a7ac,55,55),(0xd01a8b0d2fb6aed5991be9,56,56),(0x56406319fa090d3307b9c9,57,57),(0xa169b0c5a9fe58e275c8b6,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t3375 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3375

namespace W113Vega13.C04.N3377
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3377
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3377.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1dd928ba3420dfdadbab8,0x1001010100120,[.raw 2 0x1f777df 29 0xa400a3e053c053a0f33052d012b0a2304160412191501350224020306]⟩,⟨2,0xd281f8a498ea69070988,0x1001010101120,[.raw 2 0x1f7775f 35 0x4140373e1438553319321e2d062b6e23041a0c1810161a1201dc0301a01b0135022404]⟩,⟨2,0x10936d36d182ce537804e,0x1001010200110,[.raw 2 0x1f77fd7 27 0xa400a3e053c053a0f33052d012b0a23041604121915013d020004]⟩,⟨2,0x18574c99ca660c44b8a60,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x141a9b38106e05d9fb774,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0224020306012c02]⟩,⟨2,0x110032b45e3d7531a454c,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0x2d89bc07929ca3856c16,0x1100100120100,[.raw 2 0x17df7df 10 0x13a02013d0139013106]⟩,⟨2,0x3f996bb45003060f2e3a,0x2011011001011,[.raw 2 0x3d75f75 8 0x130020304013a02]⟩,⟨2,0xa9e7379a5214658ed06,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0xd87ab45f9c44b030ce4a,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1380130012e06013602]⟩,⟨2,0x2870210eefe566ec035e,0x2101110000,[.raw 2 0x3fdd5ff 12 0x1370201380131012c020308]⟩,⟨2,0x8cd1feb0af94bd9f7156,0x1201110000,[.raw 2 0x3f7d5ff 14 0x1370201380131012c022402030a]⟩,⟨2,0xdcd1b437b99e6f8382d2,0x2101111000,[.raw 2 0x3fdd57f 10 0x1360201380131012c06]⟩,⟨2,0x3907cb8f17b3ca5df2fc,0x1110210001110,[.raw 2 0x15f7f57 16 0x1380131012d022402030a0137020004]⟩,⟨2,0xee947e58215e1d6e61ec,0x110101010021,[.raw 2 0x35dddfd 35 0x1350224044140373e1438553319321e2d062b6e23041a0c1810161a1201dc0301a01b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3377.length) := [(0x220194cec26f6fa181e88,0,13),(0xab5667e29cadf2bdb24d4,3,24),(0xc1980abc137ee502fc0e,3,45),(0xc296e83e4f511871c1a2,3,57),(0x6e5a1b470d5c23f164c4,3,62),(0x9481e277e59c4352d580,13,13),(0xac77f103e56e81263650,13,36),(0x300e9772a766480ec13de,13,49),(0x44e5f7f63fde212d59062,13,56),(0x331932f000c30c5c67b9c,13,57),(0x4ccc8d1d7be8b1c7e82a,14,64),(0x64d2ddaddb4c0c225c58,15,34),(0x6c76fcb9751acb443b20c,15,36),(0xdee154344194ab0e20c0,17,35),(0x4d6742d5baee6d5ad0f0,18,35),(0x1c6172c1bdce22ed22a4,18,43),(0x5fe367f1ee006aa8c71c,18,58),(0x2072fcae46990e9355de2,18,62),(0x147d7cc8888a44137f490,21,64),(0x8aa6c51d45b07989a3158,22,35),(0x3604ffbef817a5b711f1a,22,51),(0x2ae2014d15bdc6bfa2620,22,64),(0x6dc7f907d4b0beda4923c,23,36),(0x22899d8e698f3db447f14,23,51),(0xcb0b33b85271d7c078720,24,34),(0xa89ab85b2adb49fa2c3fc,24,36),(0x9e941272394723b54eaa,29,57),(0x38a7de968ef44ab4f6fb8,32,35),(0x157b5eaac48f68ac2dcc8,32,64),(0x128d912e5db486094d13f8,33,36),(0x866c1b31b92b796221ac,34,43),(0x3e9a69723c31e457039e,34,50),(0x95d788a67a63b99940c36,34,52),(0x42d9c1bce098d9edebec,34,57),(0x38e4d258d8e6444541532,34,60),(0x12a8a1289cc9b2af8b8a06,34,62),(0x1551a1c4c7142261b5a0,35,43),(0xbe28bc108ca6ff73ee746,35,47),(0x2b295656db5a610ba68d0a,35,49),(0x48dbf5247dd6d378757cc,35,59),(0x10fdf0d33bbf99b318fb44,35,64),(0xc78210250cd0c41ca9ca,36,38),(0x5b1bfc6be872882769ae,36,43),(0x2b10930a7a533f727b1094,36,49),(0xbe153158daf40de37b322,36,60),(0x387cd0c8eee8e39afebe7,40,62),(0x4e8f29f70691144af39,43,43),(0x106079f9f3dd2986554fa,43,51),(0x29d9ef9937471abb14ab,43,56),(0x20affc024dff954a5dba,43,58),(0x20f7e52c7d16466c607f,43,62),(0x8226ad90c52b9e3ae9a1,43,64),(0x2e5475ce38c87a301a992,44,50),(0x2196fc16fda74a8727429,44,62),(0x1b8756c6bbfc29ebf4fbe,45,45),(0x24a63a8f99a89c110e405,45,62),(0x9fa5305ec70b3680e057b,46,50),(0x5bb7a373a0563313c1cc,46,52),(0x2fad35f4d4b4e657a5f31,46,64),(0xf4df8bc03bf391b8051,48,50),(0xc0ab7c7652d37245639d8,48,60),(0x56fe94c3b51aa2e709e36,49,57),(0x426c64a402a8424207b02,51,51),(0x298447ec660a445c76938,51,54),(0x5569a3a1550e301199c70,51,59),(0x271a82c67e4fe2c2a5fed,51,60),(0x3e268d26cec3aecb3681f,51,63),(0x3a1fa413a6f79a2997117,52,52),(0x3fd8c67b51410918b2549,55,55),(0x7c12f4256f931f71388f1,56,56),(0x765b9d375899601ea708c,56,57),(0x1acb4ab4fd5b2eb56ef88,57,57),(0xb63fafbd9804e2d0f5e2,57,63),(0x57b711455c17f6295e4d6,58,58),(0x198f797c2fefb2fca213a,59,64),(0x107ccfd6bb1b27c4a9c40,62,62),(0x1507f680b573e7f91b57d,64,64)]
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
theorem conclusion : AffineWireTree.Solves t3377 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3377

namespace W113Vega13.C04.N3379
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3379.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xc5c11b5857a31eb9cbdbd14,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0x5d73d913a5a11dbb839af40,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013802]⟩,⟨2,0xa8f3d15ed94bd96eea1eddc,0x1100100121100,[.raw 2 0x17df75f 31 0x1380219411440053f053e0a3d0a390f2e0a24022104190617020f060d321b]⟩,⟨2,0x5d8ad9af0e86aeb9500523a,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13702012e020c020306]⟩,⟨2,0x90c7498519db49e09a9cc3a,0x1102111000,[.raw 2 0x3f5f57f 8 0x13602012e020c04]⟩,⟨2,0x2fa98016483f9bcfa4cd21a,0x1012010000111,[.raw 2 0x1df7fd5 31 0x13102143e053b053928382336322d012b0a230420061f081c14120a035a1b]⟩,⟨2,0x18ada3ed4ff4f44243b8d6,0x1012010001111,[.raw 2 0x1df7f55 33 0x13102030401af3e7d3a7d371935193401962d642c062b012a3c2001821203c217]⟩,⟨2,0x290d56c8444ff3036fea41c,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013602]⟩,⟨2,0x5acc8596f79158b0a82c208,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x20ef9654501f58634695dd2,0x120100110100,[.raw 2 0x37df5df 12 0x141013d013a060130020304]⟩,⟨2,0x235c31766d798cb0d8bc89e,0x120100111100,[.raw 2 0x37df55f 10 0x141013d013806013002]⟩,⟨2,0x988c15bfdaa8feba25c8b84,0x110210000110,[.raw 2 0x35f7fd7 14 0x1410138012d0224080128020c04]⟩,⟨2,0x380fe4885228a0776173b60,0x1010010200110,[.raw 2 0x1df7fd7 33 0x13202240223060541283e0a3b0f390a2c022b1e230620101f141c2c121e0b7819]⟩,⟨2,0x4a182a025e6a8cb56c20c64,0x1010010201110,[.raw 2 0x1df7f57 43 0x1320224022302030801e14103f43e01fa3a03a937079d2e0b2b012a0390225a1d781c0a1904b0120b9119]⟩,⟨2,0x63cbf0bf84f970bc1ddd268,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13c022404012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3379.length) := [(0x154f112c010e004aeaf35a80,3,13),(0x459e8fbc72ea710b12833990,3,15),(0x17ec494f4fb778fef96edb64,3,33),(0xa4886e6546417f1dc98a428,13,13),(0x3563662e3492f4807cbc2f10,13,56),(0x23b2708c8e08682666a388c0,13,65),(0x467e0dbf5f67327d655ec,14,43),(0x2acfcd2f26d312135f1ee040,15,34),(0x8759c37bf7330a8962255b20,15,36),(0xe0339227bac684eb791ac28,15,65),(0x6e684099548a7dd6528fa8,16,43),(0x3e505bb6dc729d129d5defc,16,52),(0x13535529487882bdab033e3c,16,64),(0x560fd825f12e20237145f28,16,65),(0xde478120dbcc240939fa4c0,18,18),(0x364704a53b27335b8b309a,18,43),(0x10d2662ee5e19190b715d6a0,18,55),(0x10a4521c05d6e5c5d672fc0,18,58),(0x4b4909ff7891d9d3b1543ec,18,62),(0x36a90b801e66de8635ce6550,20,35),(0x46ac5c2ff7f542b2ebad3aac,20,36),(0x260ffa7e038710acaa6680,22,43),(0x3b5fbaaaa32c61342e2935e,22,65),(0x15f34e37a5637ab0e28f80fe,24,65),(0x2e7b6fde1f7d2f84a9648efc,25,36),(0x142f184b6316a4011ce9fc64,25,64),(0x7bb5a77860e4b1e837b5744,26,36),(0x13ad77242633ac8bd582e042,26,65),(0x42a6f207e5aaa4aebe0dfe,28,43),(0x12fa3daefdb50505da097748,29,35),(0xf477272f617768156604a18,29,52),(0x3ab518e7dbdb8e4a38fed68,29,57),(0x6141cb0d4c2a074f4b75ccc,31,64),(0x3464ef1322f85129cc63ae0e,31,65),(0x1191d9d2def7c5df3ce65a98,32,34),(0x5138a26d596d328c2f44eaa0,33,36),(0x19c82043c920d764bf572e7c,34,52),(0xec79a4b3165bd01d634c0884,34,57),(0x1b5e982fb2d4cd56bc32c978,34,60),(0x7e2e6d46457498bc23b71924,34,62),(0x44ee228680501c4025ea5f0,35,38),(0x24daf59ca6e925147135454,35,41),(0x2730d0a06b753b67eff26de,35,43),(0xa40d59cc711a5079cfed0d8,35,50),(0x276cda10b669226b6780a654,35,58),(0xaa1b80ded5181be616abf380,35,63),(0x1f41aa78650e9423939792c,36,38),(0x892cc853be7c60a707a26a4,36,41),(0x668cdda9e8dfe5acdd6e2ae,36,63),(0x67f244461995ed79eb8a8626,36,64),(0x1486c7154fee98909a3546,39,43),(0x1484241b4e2e384c92b88b5,39,65),(0x6234f3446f75ed2bc6b5eb7,41,65),(0x1cb1ae64a61b7f90fbb855,42,43),(0xa7589aca090c72ff74407c,42,65),(0x43a31a5e178d4c7144f1,43,43),(0xefc7bb82d33706b946b20f,43,44),(0x7f08abef3835f3ddc97ef5,43,46),(0x8f052f769c5661de8e5c9e4,43,56),(0x1c938ad75eadeadcc83b845,43,59),(0x3967a89974a695eef368f12,44,52),(0xc0e17dd1cdbea78f24f5e4,44,56),(0x3bf71ff9b60ad012c789af96,45,52),(0x1d738b917d567863c45c091e,45,57),(0x1f7cbfb478369599bfa5d306,48,51),(0x1255477c5023f2d7db8381a6,49,51),(0x32c411ce9f39be31394fc5e4,49,52),(0xec7fda17f7dbeba066b20dc,50,50),(0x335aca396d11c5e5e94e3e0a,51,57),(0x232da05ba4a0a3d3350042ca,51,59),(0xd4d1b5c8d52a936aa61364a,52,53),(0x139df9dfd219021231a1aa8e,55,55),(0xfa0a0e38ddaa93d08dd1a22,57,57),(0x10b204a7e1ccbaac02d2c41e,58,58),(0xb20f9a92461ed19325aa5ae,62,62),(0x20e06e13ffd651e825f908ae,64,64),(0x41ab8828726d427ebd689b,65,65)]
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
theorem conclusion : AffineWireTree.Solves t3379 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3379

namespace W113Vega13.C04.N3382
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3382.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x33e33b371b87622058dde90,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13a02012c020304]⟩,⟨2,0x2a9d1c3b73d08f002c1730c6,0x1001010200110,[.raw 2 0x1f77fd7 42 0x48d4301e14201c84101fa3e01af37019633182b042703f4231e19321701a016141207cf1b013d020004]⟩,⟨2,0x80d7b175c028b03c5189d8,0x1001010200111,[.raw 2 0x1f77fd5 31 0x32432d42193e0a30142c042b3c230a2206190c17101612123c00781b013d02]⟩,⟨2,0x12930c5276693af1047a2a,0x1001010100120,[.raw 2 0x1f777df 44 0x48d4301e14201c84101fa3e01af37019633182b042703f4231e19321701a016141207cf1b01350224020306]⟩,⟨2,0xf45bf7d36ebea2d1f6fa37a,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x60d3799a1f3b7d8fb32d4d0,0x2101111001,[.raw 2 0x3fdd57d 8 0x128020132020b04]⟩,⟨2,0x272134684b11c93d6e27d04,0x1201110001,[.raw 2 0x3f7d5fd 14 0x13702000401320224020b020308]⟩,⟨2,0x4583dd695c1c8f8af3dc24a,0x1002100110101,[.raw 2 0x1fdf5dd 12 0x13a0131012806012d020304]⟩,⟨2,0x33cbcdd464b10bba1fde6a,0x1110010200111,[.raw 2 0x15f7fd5 12 0x1380130012e022208013602]⟩,⟨2,0x3af14e1ab202b3990e78956,0x1110010201110,[.raw 2 0x15f7f57 16 0x13801340130022202030a0137020004]⟩,⟨2,0x23017f39f5a7028bf6a4ccc,0x1110010201111,[.raw 2 0x15f7f55 14 0x1380130012e022202030a013702]⟩,⟨2,0x91bec4f3bad1545e409eed2,0x111001020011,[.raw 2 0x357dff5 10 0x13502013c0224020306]⟩,⟨2,0x1d8f0897de4b5f589dce328,0x1101001020011,[.raw 2 0x177dff5 22 0x1430141014004000801420140013e0138012e04030c]⟩,⟨2,0x1f07e97ee2393db03b21c3e,0x100102111100,[.raw 2 0x37df55f 10 0x1380134012806013002]⟩,⟨2,0x744e6fff30c38ff4517eeee,0x2101001010010,[.raw 2 0x377ddf7 14 0x143014101400200080142020304]⟩,⟨2,0x9b0b4979a1d5bea12d79c84,0x2101001011010,[.raw 2 0x377dd77 14 0x14301410140020302000a014202]⟩,⟨2,0x215fb5d6ef13d964ee1a900,0x101201010010,[.raw 2 0x377ddf7 42 0xcc0430dd6417d4005bc3e03a93902933705bc364b334b2d332b062601dc1f08901d18ce1b0142020304]⟩,⟨2,0x30bcb308fbe0740d3c2cc46,0x110012000110,[.raw 2 0x35f7fd7 31 0x13402144205410f40053f053b0a300a2f012b0a280221081712121e03411b]⟩,⟨2,0x6db1a8ca7c836b0935392ac,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x10d0583d674e76ff18e105e,0x110012001110,[.raw 2 0x35f7f57 32 0x13402030437423240283a28372330022b021d021914172812020e4600018c19]⟩,⟨2,0x766fef8fe61c0df0ae0cb3a,0x1110210000110,[.raw 2 0x15f7fd7 10 0x1320224020b06012802]⟩,⟨2,0x26d5132b78a62207863be48,0x110021000110,[.raw 2 0x35fdfd7 21 0x13402014301420141013f013e0139020302000211]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3382.length) := [(0x132a9d4a65d11bdd10b39ce,0,43),(0x5df99381814c37be5fc17ec,3,38),(0xc41e8747174e8bcfb3f54c,3,39),(0x83057360ad1570112d236f8,3,42),(0xb16c05dcbf08b8e2136e4d2,3,43),(0x5fe6a25b8e422b9ba62b370,13,13),(0x1813c0c5af85c43ba21e18,13,15),(0xd52d72efab63e385cb2c106,13,67),(0x14d2d5a5a973a65b2d86b2f4,14,35),(0x4344f1b7f6934482bd367fa,14,64),(0x68319da4bbb6d5e74d4f330,15,15),(0x898c16d8690b2f6f3bd2f5c,15,36),(0x946fd2e481ff09c2720afde,15,46),(0x779e09b081a5ab763c61b0c,15,57),(0x945cd7b0f17d2ecbd9fea12,16,49),(0x1ce850b53eed67b79753b61c,17,35),(0x23da3f35517c1880c7789c8,18,43),(0x6704ed66b1abfb2bc586330,18,64),(0x260c2790a036cc700ebeb14c,18,65),(0x64e7abc645e0b28a67ee53c,22,22),(0xf23f5c1ffddba93f218a160,22,34),(0x227eb25a6d611fca688754b4,22,51),(0x21982ddf419676e3e917583a,22,62),(0x23400577c5f8412f6b3db45c,22,66),(0x82824e0ae322e4724e0bfaa,23,62),(0x1ad94b7c0d7572a1731039a,23,64),(0x101ea79676714921c4435a5c,24,35),(0x6a49fa6e0466b0e1dd9df3a8,24,36),(0x9cb7f2f06cc41d8106499b8,24,57),(0x2d4f4d30514d44ad9958d184,25,48),(0x1806dce531844b0175ca3f16,25,49),(0x10dc7286764b2a002f972952,25,67),(0x4b35b2638f7feaa6225ca54,26,35),(0x3284d760b0278754432f7160,26,36),(0x1bcca0abbdcbf34e6b3dccc6,26,51),(0x11315a391d407915ddb95e02,26,67),(0x26a3df03f6e260924c13c98,27,35),(0x10ec5f0754104b906739dcb6,30,67),(0x25cc395912858e8bf2f6c10,32,46),(0x2788201cb34bd289ae0f9056,33,52),(0x9b3b5368df437845753eee8,33,67),(0xb39e27ffa778882b69d48ee,34,43),(0xe9fa3af6e18976b2a2719ac,35,38),(0x18bc1a7c8d546524057874e,35,42),(0xdc5e9976455a8fb6211ab38,35,43),(0x1aa7cc14686c9d3bbf529768,36,38),(0x138f59eaab3ac08e778d1ed6,36,42),(0x1ebfb470b020a23e806752e8,36,43),(0x1262cf63067280ba375106d,38,64),(0x1aa4de4a31343dde66c2e66,38,67),(0x3cbd82fa99c7af18040aa7c,39,64),(0x6d83dc8c3f68f8ff1e7afdc,39,67),(0xaa97188ae007be956d196c0,40,62),(0x136e6f232c42b589a3f9a2,41,64),(0x599c41dfff832367ea549d8,41,67),(0x5a7b3df00d368c3b9ef547f,42,64),(0x2fff08214efb51879870b7,43,43),(0x976bc07a61b4861cbb1060a,43,48),(0x1246af87fbbb3635ae741b0,43,66),(0x10008dced84592499f2d850a,43,67),(0x8acd64b3da02cafa0a6b1d5,45,64),(0x4607775ab224da3964463c73,46,52),(0x2171c6e33e5c886e0c3addbc,49,65),(0x1eaa06bb09042b5576cf1a6e,50,57),(0xe8a90091ba1d0d1dd0a23a9,51,57),(0x3f95d867358e7389f5fa2a8c,51,64),(0x5b60ce9f148ac0d9155a244a,55,55),(0xc4ca8abf9973e989051d5bf,62,62),(0x2e04a912ebbd6b5c037a4fa1,65,67),(0x21f04f7437ac0618f6e6bb70,66,66)]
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
theorem conclusion : AffineWireTree.Solves t3382 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3382

namespace W113Vega13.C04.N3383
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3383
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3383.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x27b3d,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,75253,0x1200100110100,[.raw 2 0x1fdf5df 8 0x13a02012c020304]⟩,⟨2,70058,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x1c933,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,16647,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013802]⟩,⟨2,59059,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1370201380130012e020308]⟩,⟨2,45872,0x1000120110100,[.raw 2 0x1fdf5df 10 0x13c022404012c020304]⟩,⟨2,48280,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0224020306012c02]⟩,⟨2,88539,0x1101210001,[.raw 2 0x3f5ddfd 16 0x137020004013801340130022202030a]⟩,⟨2,23065,0x1110012000110,[.raw 2 0x15f7fd7 10 0x1380134013006012802]⟩,⟨2,77323,0x1110012000111,[.raw 2 0x15f7fd5 10 0x1380130012e06013602]⟩,⟨2,89830,0x1112010000111,[.raw 2 0x15f7fd5 8 0x131020b04013602]⟩,⟨2,11223,0x1112010001110,[.raw 2 0x15f7f57 12 0x132020b0203060137020004]⟩,⟨2,53581,0x1112010001111,[.raw 2 0x15f7f55 10 0x131020b020306013702]⟩,⟨2,61606,0x121001011010,[.raw 2 0x377dd77 15 0x14001380135012d0403020b014202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3383.length) := [(3014,0,0),(5958,0,1),(6032,0,2),(6060,0,3),(6051,0,4),(6131,0,5),(6070,0,6),(5936,0,7),(6052,0,8),(6046,0,9),(6141,0,10),(6197,0,11),(5944,0,12),(0x87432,0,13),(0x18f83a,0,51),(3128,1,1),(6332,1,2),(6045,1,3),(5669,1,4),(5762,1,5),(5868,1,6),(6264,1,7),(5890,1,8),(5769,1,9),(6711,1,10),(6869,1,11),(6060,1,12),(3039,2,2),(6022,2,3),(6035,2,4),(5866,2,5),(6108,2,6),(6200,2,7),(5887,2,8),(6116,2,9),(5927,2,10),(5779,2,11),(6250,2,12),(3021,3,3),(6042,3,4),(6049,3,5),(6064,3,6),(6006,3,7),(6041,3,8),(6054,3,9),(6031,3,10),(6028,3,11),(6022,3,12),(86651,3,15),(54225,3,20),(0x98933,3,51),(0x115a1d,3,52),(41451,3,55),(0x2f2c36,3,59),(0xa1f8f,3,67),(3166,4,4),(6568,4,5),(6123,4,6),(5715,4,7),(6150,4,8),(6090,4,9),(5572,4,10),(5522,4,11),(5983,4,12),(3181,5,5),(6055,5,6),(5884,5,7),(6692,5,8),(6302,5,9),(4855,5,10),(5124,5,11),(5745,5,12),(2903,6,6),(6076,6,7),(6855,6,8),(6047,6,9),(5453,6,10),(6013,6,11),(5394,6,12),(2788,7,7),(5622,7,8),(5775,7,9),(7127,7,10),(7645,7,11),(5650,7,12),(2393,8,8),(6457,8,9),(6184,8,10),(4506,8,11),(6853,8,12),(3024,9,9),(5717,9,10),(6078,9,11),(5515,9,12),(3520,10,10),(7374,10,11),(6559,10,12),(2497,11,11),(8709,11,12),(2333,12,12),(0x10b665,12,36),(70265,13,64),(10972,14,43),(4600,15,43),(49681,16,43),(0x14f051,18,35),(0x73c9f,18,36),(22583,18,43),(0x34faf,18,57),(0xbb8fc,23,36),(17157,29,43),(9556,29,57),(2728,31,43),(0x63696,32,34),(0x8ac3d,32,36),(0x11fca2,34,46),(0x20b1f,34,52),(0x5533f0,34,56),(0x2897cf,34,57),(0x152618,34,58),(0x76979,34,59),(0x388a4d,34,62),(0x4aa20d,34,67),(0x2f1f47,35,49),(0x372d63,35,50),(0x60c51,35,58),(0x27715,35,66),(0x18869,36,43),(0x3ed1e8,36,56),(0x1a92fb,36,59),(0x294ee3,36,60),(0x2520d,36,64),(0x41ff6,36,65),(0x539f41,36,67),(54841,43,44),(71459,43,45),(53951,43,50),(28207,43,51),(76301,43,66),(44979,44,46),(0x1adb2d,44,67),(0x2b8f2,45,56),(0x4562a,45,57),(0xd11f7,45,62),(0xc4cff,45,67),(0x36df1,46,48),(21272,46,64),(0x1c9286,48,62),(0xbb29c,48,66),(0x9398f,49,57),(0x917ae,51,56),(0x543ff,51,59),(0xd7d46,51,62),(0x79139,51,66),(0x6695a,51,67),(0x313fd,53,57),(0x29910,56,64),(0xfddce,57,64),(0x19cd6,64,64),(0x157b37,64,65)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(715,![0,5,-6,0,14,5,9,-14,-2,-2,-27,-24,40]),(395,![0,10,-16,0,30,4,9,-40,7,8,-30,26,-34]),(866,![0,20,-5,0,3,-23,-20,20,-15,-15,26,39,40]),(63477,![0,2,-2,0,-2,-1,0,4,0,0,4,-2,-4]),(2285,![0,4,-4,0,0,9,19,-3,-40,9,11,-38,32]),(5959,![1,8,2,0,-24,-22,-7,26,-6,-6,40,27,8]),(842,![7,15,-12,0,6,-23,-11,40,7,7,-18,-38,35])]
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
theorem conclusion : AffineWireTree.Solves t3383 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3383

namespace W113Vega13.C04.N3384
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3384.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x411754ff25d946068d2,0x1102110000,[.raw 2 0x3f5f5ff 12 0x1370201410131012e020308]⟩,⟨2,0x1d625b48f06f0d839b8,0x1101210000,[.raw 2 0x3f5ddff 14 0x1370201410131012e022202030a]⟩,⟨2,0x1f44aee6feaf7bfb96c,0x1101210001,[.raw 2 0x3f5ddfd 16 0x137020004014101340131022202030a]⟩,⟨2,0x55f5e6efb969d6ecfca,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13802012c02]⟩,⟨2,0x24967bd82cab17626f8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013802]⟩,⟨2,0xaafa7fbd7614d23650,0x2101110000,[.raw 2 0x3fdd5ff 10 0x137020131020b020306]⟩,⟨2,0x167dba7d3cc75525b8,0x2101110001,[.raw 2 0x3fdd5fd 12 0x1370200040132020b020306]⟩,⟨2,0x6fc65e3d3f6964438c4,0x1201110000,[.raw 2 0x3f7d5ff 12 0x1370201310224020b020308]⟩,⟨2,0x229476293dd89a7b8d6,0x1201110001,[.raw 2 0x3f7d5fd 14 0x13702000401320224020b020308]⟩,⟨2,0x660433c616cd136e5e8,0x211011000010,[.raw 2 0x3d75ff7 8 0x12d020138020004]⟩,⟨2,0x20c5efaa7e756d88fbc,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0x11c6591c82330bebef86,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x21d51b535b0aba5e8a,0x111001020011,[.raw 2 0x357dff5 10 0x13502013c0224020306]⟩,⟨2,0xee16786b6c139cc328,0x100102111100,[.raw 2 0x37df55f 10 0x1380136012e06013002]⟩,⟨2,0x22fb73312f7e6f49b04,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0224020306012c02]⟩,⟨2,0x4a308b0f1ebcf82c46,0x1110012000110,[.raw 2 0x15f7fd7 10 0x1410134013106012802]⟩,⟨2,0x1c7207756c9dd74c2a0,0x1110210001110,[.raw 2 0x15f7f57 14 0x1320224020b0203080137020004]⟩,⟨2,0x8f7b148634b454d66fc,0x110021000110,[.raw 2 0x35fdfd7 14 0x134020141013e0131020302000a]⟩,⟨2,0x40303c0c2731f8b5f64,0x1012010000111,[.raw 2 0x1df7fd5 24 0x1310232424b3e192d012b01271e200a1f0a163212019613]⟩,⟨2,0x2ee46fff0fae60829c0,0x1021010000110,[.raw 2 0x1f77fd7 8 0x13202013d020004]⟩,⟨2,0x74daa3e7c81d168248e,0x1021010000111,[.raw 2 0x1f77fd5 6 0x13102013d02]⟩,⟨2,0xaba04d3513d1edad12,0x1011010000210,[.raw 2 0x1d77ff7 10 0x132020138012e012806]⟩,⟨2,0x65d53ab3d85d07798e8,0x101001021010,[.raw 2 0x377df77 12 0x14202013f013c012e022408]⟩,⟨2,0x59a51c2dfb8a39b6cf2,0x101001021011,[.raw 2 0x377df75 33 0x1420200040a400a3f0a3e1e3c053a14310f30052e5a240a23082002150a0f371b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3384.length) := [(0x5cc0787f3703ae5aa98,0,41),(0x1676b4ba3fd69ee9bf0a,3,57),(0xb1ef0ba0bdd7019c638,13,34),(0x1e684cc313b1b9ddfe72,13,66),(0x47b0b1d5cb51e4bdaed0,15,34),(0x8b21f60ae56838610538,15,36),(0xa1e25f064c008209e12,15,50),(0x23d02788cc37c045a160,15,66),(0x569553faceee674f620,18,43),(0x10cb73e33fb904b1ceb8,18,62),(0xf5912f08f5b28d34f9a,18,66),(0x240d68bf759b319909d0,20,36),(0x7a7d794ec2b506986e,22,43),(0x315ddb00cda17e7d584,22,49),(0x965498e36da0e2c3dea,22,50),(0x1ea4bd8fb72988b39588,22,62),(0x228c4d5d30844dd53102,23,48),(0xef4b54e99768d5bf046,23,66),(0x1c43c5b79a3ea851b194,24,36),(0x6d33c5cf98024c3cc40,25,34),(0x45af76fa901fc50657d0,26,36),(0x2f4f3c85140179148c54,28,36),(0x1a5b45300235b12a14d4,28,62),(0x55ae95211731f48e63c,28,64),(0xe4a0edd20e6c4919fdc,29,35),(0x3cf9ff54053f06d41ab4,29,36),(0x1017a3a5da1d46edd45c,31,34),(0x2045904c662c16f0f5f6,31,52),(0x14efb458d49c045b9920,31,64),(0x99a5ab267a114753fd2,31,66),(0x2e8dfca9ad4b697f84f0,33,36),(0x5b2fe8f64b8a3fc2e5c,34,38),(0xfd470d2e4fd97b7904a,34,43),(0x2d068e8eb2e4d2c158da,34,46),(0xad40efd1ff9268f90088,34,57),(0x14815f93595f633e815a,34,62),(0x11c1deba69b1bd97f1e46,35,63),(0x67fd4b65923a0814ce,36,38),(0x18c44ca1e4ec7e55c2e,36,43),(0x1cbb8c3cd0b9ea411b9c,36,63),(0x102d49c089c37e0c351,40,62),(0x146019928a1163c608d,41,66),(0x5897d7e0bdd9821888,43,43),(0x73adecbb1c0831eafa5,43,45),(0x55505bbcd87d272d6d7,43,51),(0x187cf4ac7b09df04b33,43,54),(0xc1de013a91fca8498a,43,55),(0xc6a08014510f695361d,44,62),(0x36f0c30e4589f3ab3a09,44,64),(0x49761c4b511de680945,45,64),(0x2497eb3edb8459cf2bc4,48,48),(0x8a838be837521d8c766,48,60),(0x5c7e50298e8ab5de62a,48,63),(0x6b33e24e0ded19c08f7b,48,64),(0x17774326a81f7e8cfd9b,49,57),(0x1a45881d51f0d79d5a1b,49,59),(0xb595202c47b54629cc2,50,50),(0x417f1dc01329cfa6af59,50,59),(0x7463f09855e0731bfdb8,51,60),(0x396dc7ceecb7be3241e1,52,52),(0x31a331ad855ab51e4d00,55,55),(0x1389b6d389ea20a9cb33,57,63),(0x17e54f09429fb3f69ab5,58,58),(0x426bcffdd6537672d55,58,65),(0x1246e845604f1be5507d,61,64),(0x376a9c0e957377910cef,62,62),(0x23e9a5c80dc330bb61b6,62,66),(0x2a5ef77e468225a7c3c0,66,66)]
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
theorem conclusion : AffineWireTree.Solves t3384 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3384

namespace W113Vega13.C04.N3385
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3385
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3385.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xa4ca65753ea94ed69f1c4,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013602]⟩,⟨2,0x181342cba005ccc984e224,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013802]⟩,⟨2,0x21d2e51b12a1d289a93c4,0x111021000010,[.raw 2 0x357dff7 8 0x12d02013b022404]⟩,⟨2,0xb0c9f9d5ec9c1af573da4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013802]⟩,⟨2,0xb0985392bc43e4a50d386,0x2100100111100,[.raw 2 0x37df55f 6 0x13802013002]⟩,⟨2,0x5d0843f3bf36dd29e399a,0x1110210001110,[.raw 2 0x15f7f57 14 0x13c013801320207080137020004]⟩,⟨2,0x12401fa500d05cf435eeba,0x110101000120,[.raw 2 0x35ddfdf 31 0x413c2d3a2837143405332832012b0a20081f021b080e5a1701390222020c06]⟩,⟨2,0x12a0b67296a6272996050a,0x110101001120,[.raw 2 0x35ddf5f 17 0x193c012b01261907013a01390130022208]⟩,⟨2,0x34a60c1230577abfee686,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020138012d012806]⟩,⟨2,0x6d046f30a954a40d9cc1e,0x1112010000111,[.raw 2 0x15f7fd5 10 0x1380131012c06013602]⟩,⟨2,0xffda6be494ceadffff9b2,0x1011010000210,[.raw 2 0x1d77ff7 10 0x132020138012e012806]⟩,⟨2,0x4347ecbfe296c902737a2,0x110101000210,[.raw 2 0x35ddff7 27 0x413c2d3a2837143405332832012b0a20081f021b080e5a17013b02]⟩,⟨2,0x3a659930af1a3d1e468f0,0x1110010201110,[.raw 2 0x15f7f57 16 0x13c01380132022302070a0137020004]⟩,⟨2,0x6aff49e2555a78349c27e,0x110011000211,[.raw 2 0x35f5ff5 10 0x12e0201380132012806]⟩,⟨2,0x12a1a8ea31094f565966c0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380132012806012c02]⟩,⟨2,0x5c897235ae735cb167a,0x1001010110120,[.raw 2 0x1f775df 25 0x193a19371932192d022b012901261e1a0a190a0f6415013c02]⟩,⟨2,0x1c57c0df90b5b5fc43b4c,0x1001012110100,[.raw 2 0x1f775df 29 0x643b323a3237373446330f2e012b0c2002190c170812040e6919013c02]⟩,⟨2,0x4b8d66e2e413409d3fdbe,0x1001010111201,[.raw 2 0x1f7757d 27 0x13b02413c2d3a2837143405332832012b0a20081f021b080e5a17]⟩,⟨2,0x4a58372a682abb74cfef4,0x101101010021,[.raw 2 0x375ddfd 33 0x1e3c323a23390f370f31282c012b0a240a1d08180a123c17013202240223020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3385.length) := [(0x14e61ce4af4e25f9d595ea,0,41),(0x134d6e01d691ff211e8fdc,13,13),(0xa06bab6f7fae896ac36b64,13,35),(0xac4fd8591fae4e92069f0,13,57),(0x2417b6e2ba96b18721660,13,58),(0x16d28000e858bf12589a18,13,60),(0x569f5c4fbf3e58e720b40,14,58),(0x1e39216dfe214397ebcd40,15,15),(0x49acc2fe7ba4ec4e9a979c,15,34),(0x12ff3714902a9eec1cc4a8,15,35),(0x1d3005b2ed571da258112,15,43),(0xed0d480f40733f5f7afcc,15,49),(0x1df3caab687b0aae23e65e,15,57),(0x70effa883a8a78a53b616,17,58),(0x381090a313f9bc84d689d4,17,60),(0x609799ada1b4a2da8ca68,18,18),(0x1ec7a7a16bb7063d5322c,18,43),(0x4f92262df9230b1994a81a,18,56),(0x6824dfc43c4564caa6bbc,18,57),(0x18e9d5de3f5935c044abd4,18,58),(0x3ff03e86783465efd268,19,58),(0x75f7ee7d1c0635542fece,20,52),(0x68aa70e773c6adb869df00,21,36),(0x8fc03ab1d86fb321466f3c,22,35),(0x5bc246f4958f1258c17a,22,43),(0x3a77e1dea00f20bdcc902a,22,57),(0xdd0dc07b82dbe6dda82d8,23,50),(0x1cee48eb61bb4b1b2d3d0,23,58),(0x8ff58f2a74b2bea856e08,24,24),(0x168cfa3c20b65878d88a8e,24,49),(0x33ad9c4574d6c7dfaf7ac,24,58),(0x6b99fd03a2e4fa1301e71c,25,35),(0x18771a07c5560bccc07ce6,25,50),(0x2374b38bf74336f2612ea8,25,51),(0x5297e6140dc2b184a787e,25,53),(0x21ecec86bf76b173135bf0,25,60),(0x16b813fcad191c1d01c9a6,26,50),(0x71dff1973c1a4462df62a4,27,34),(0x6c1041f38aa75477ad160,28,52),(0xeb4b26d51167a4a32cf26,29,45),(0x31fc4bf1232d6eeea9ee9e,29,52),(0x3fc2badb53fd4b220943a2,29,57),(0x3fc8784b7c1fd3f966924,29,58),(0x248f7d4539f695281d7ac2,31,49),(0x3ff1b93823cc1641db2f26,31,50),(0x405afb4729d1ff61964d3c,31,60),(0x4e572c19b08bc25822823c,32,34),(0x363526aed51ea02d969ea0,32,35),(0x894d62e1df065bca936c9c,32,36),(0x68b32b5aab6c2878873c,32,51),(0xd1b405d6239029b13a872,32,52),(0x593633aa8f4d02c1eead78,32,60),(0x41803fd594528ecdd4186c,33,34),(0x99aa4342008e02ce1977b4,33,36),(0x1480e31bf5f1c98b32a48,34,43),(0x56c0c86a8928132c1f82e6,34,46),(0xbe7b4ab1b55b7277c844,35,41),(0x6f14a0c4ad2d38e69a6d8,35,43),(0x253ee03e6980d8b95678,36,41),(0x5059ed3df55aed7ee4772,38,50),(0x5e7c5bf26ebf2e9460372,38,60),(0x3b159134ae1309fb7c8a,39,60),(0x539dcb1c40102a80df42b,42,50),(0x1e461cb2b38fb0b182b85,42,52),(0x301b4f6ea4a462dd6f9c0,43,44),(0x55f430e7ff7b037884263,43,45),(0x9e0d468240422836480c6,43,49),(0x65741628cd20117694786,43,51),(0x1a5dc400a1eb336c1da137,43,56),(0x18be611ef2c2159e994f3,43,60),(0x5580ef12f1be7b30bbb3a2,45,55),(0x3ddd0575505b66ca428363,46,49),(0x74a5938ba47866d4e14a38,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3385 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3385

namespace W113Vega13.C04.N3386
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3386
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3386.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x30da88916ab3a2f97a76,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013602]⟩,⟨2,0x3a366f3525e47e16fb42,0x211011001010,[.raw 2 0x3d75f77 10 0x12d020304013a020004]⟩,⟨2,0x1af9468cd0e1dc30235e,0x2011011000010,[.raw 2 0x3d75ff7 8 0x133020138020004]⟩,⟨2,0xd0e1badcb34643ffadb4,0x11011000211,[.raw 2 0x3d75ff5 10 0x132012e012806013802]⟩,⟨2,0x10f380295bfe811a1ecc2,0x110012000110,[.raw 2 0x35f7fd7 8 0x134020128020c04]⟩,⟨2,0x17602f88a92db801d6290,0x110201000010,[.raw 2 0x35fdff7 19 0x13b02053a0531021f021c021a021802170a0f]⟩,⟨2,0xcef73f65c31611936fd6,0x110201000011,[.raw 2 0x35fdff5 26 0x13b020004012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x4ab9892a4e6c9f020050,0x1011012000011,[.raw 2 0x1d77ff5 10 0x1300201380136012e06]⟩,⟨2,0x537865f9ec1a6c2e276,0x1110210001110,[.raw 2 0x15f7f57 14 0x1320224020b0203080137020004]⟩,⟨2,0x147a3097d26dd518cf0e,0x1110210001111,[.raw 2 0x15f7f55 12 0x1310224020b020308013702]⟩,⟨2,0xfdd7979874926136756,0x110101000121,[.raw 2 0x35ddfdd 42 0x2ac3b01963a02ac3101962e062b012a0196280a213c203c1f3c1202ac0003db19013901380133022208]⟩,⟨2,0x105f58f11b5fbf3dec606,0x110101001120,[.raw 2 0x35ddf5f 31 0x233b1932012b02210a200c1f0216081204113c034115013a01390130022208]⟩,⟨2,0x29e3f2c49d9279b0d3c2,0x110101001121,[.raw 2 0x35ddf5d 31 0x193b1931012b02210a200c1f02160c12280328003715013a01390133022208]⟩,⟨2,0x669b4721a0acbdfffe9e,0x1011010000210,[.raw 2 0x1d77ff7 10 0x132020138012e012806]⟩,⟨2,0x165d5fc51b7b504b09a12,0x1012010000110,[.raw 2 0x1df7fd7 8 0x132020128020b04]⟩,⟨2,0xe34e04be8cc55417f86,0x1001010110120,[.raw 2 0x1f775df 29 0x193a19371932192d022b012901261e1a0a190a0f6415013b0203020006]⟩,⟨2,0x8a83a5cbc4b6d387f6f8,0x1001010111120,[.raw 2 0x1f7755f 24 0x19367d2f7d2d062b0127781a3c0f0a0d02ac11013b020004]⟩,⟨2,0x81a9f0fdde1188b4008c,0x100102111100,[.raw 2 0x37df55f 10 0x1380136012e06013002]⟩,⟨2,0x6839c6f29bc8461a582,0x100102111101,[.raw 2 0x37df55d 10 0x138012e012806013302]⟩,⟨2,0xcb29bfc6dbf87bdb6aac,0x110011000210,[.raw 2 0x35f5ff7 10 0x1340201380131012806]⟩,⟨2,0x67a079d9b925e5f3776e,0x112011000011,[.raw 2 0x35f5ff5 10 0x12c0201380132012806]⟩,⟨2,0x4f7c4e3bafc5119cf19c,0x1002100111100,[.raw 2 0x1fdf55f 10 0x1380132012806012c02]⟩,⟨2,0x778803f62c83ccb4d6d4,0x1002100111101,[.raw 2 0x1fdf55d 10 0x1380131012806012d02]⟩,⟨2,0x5416e944e98822f5402,0x1201110001,[.raw 2 0x3f7d5fd 14 0x13702000401320224020b020308]⟩,⟨2,0x4f67db13fc75478e535e,0x101101210001,[.raw 2 0x375ddfd 16 0x13a012c012806013202240223020308]⟩,⟨2,0x6cb98e2087f46d00aeec,0x1011021011,[.raw 2 0x3f75f75 8 0x13902013a020a04]⟩,⟨2,0x1fc0e0a3f1a09521838a,0x101101010020,[.raw 2 0x375ddff 40 0x19b3b01963a01a0390a3801a02d062b021f421d401806133812041102c519013102240223020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3386.length) := [(0xcf8661237f17db3d9070,0,41),(0x1014ec2e43a4be456e02e,3,43),(0x14548ed625a623bf9de18,13,13),(0x62b8a7836ab62e53264,13,18),(0x1b38a97b4fc5c887211e,13,43),(0x3da48a73a9d176b5f5d2,14,58),(0x181f70b0677b565759fa0,15,15),(0x22af73c1667b83aeae9c0,15,22),(0x97625efb8c5e2553d08,15,24),(0x2982c94694347457fba8,15,31),(0x16bec8807cccc815a4b9c,15,32),(0xc15f3327967545d29e7c,15,33),(0xe23f929e0edd39ff96a,15,43),(0x19cee2e11e3799b6b9774,16,57),(0x3d10973a54aee0cff2332,17,59),(0x176c57076bfa37857e2e4,18,18),(0x56825fc93ba241d4f9ccc,18,56),(0x4753a4e82528db2e8ff28,19,35),(0x1baaa383926b8fcd79548,20,52),(0x1f77ab78d6004c8f28ad8,21,35),(0x12def84342a75b2034c94,22,32),(0x1afbcc8d01103d5249622,22,57),(0x314147909350ad7206ec,23,50),(0x983b07279cd85e692262,23,58),(0x34ee90d1a3c6bf8ea27ae,23,59),(0x16b93550fc5a9a7b5d4f8,24,24),(0x4db301ef663505732f16,24,45),(0x183f5abe5baa5c70091ee,24,50),(0x2088e67c7290340fdfb04,25,50),(0x1d4181073c1dafeaffc14,25,51),(0x2f29046da0d192861bdbe,25,53),(0x4bda1fc4016b0da43566,26,50),(0xae77b8c949747117988c,27,34),(0x824b96237477da8b6156,27,58),(0x1325e8cf75f8338c85f4c,27,59),(0x205bda2c970c77c13d7c,28,34),(0x20d49c4dd34e464b642d4,28,35),(0x17f3b752c4dd5e501d748,28,52),(0x3e95ed14b16f1c96af268,28,57),(0x19f6a17c0484d45d6f7dc,28,59),(0xb2b4d383c3130989887c,29,46),(0x3d24a603b12b8fb770a2e,31,49),(0x983988d377854cf2b50,32,32),(0x3fb8dcb6b2da3782fb6e4,32,36),(0x706548219471ace96c9e0,33,59),(0x88c46893ee22646bf634,34,38),(0x2650a56c770437b5f15e,35,39),(0xc1fed7473a8e31a52c8c,35,41),(0x1155e037d15a4feb365bc,35,43),(0x198737b0688adcc4003c,38,50),(0x30f0f5358fb06c4fe410,38,59),(0x13313276831cb4c3041a,39,57),(0xd0415df04e99d4d1c7b,39,58),(0x59020842d84695d40394,39,59),(0x2d3b2d89c97f16563768,41,57),(0x86ef6bbe9bce488d3226,41,59),(0x8e1d398ac8ea87221cf7,42,49),(0x61df55d35baf71cf985,42,57),(0x2d8e1a42558aed587673,42,59),(0x535e9f3ad045f94eaead,43,46),(0x39765648b357f66cdba4,43,49),(0x243a24600211eccc7627,43,50),(0xc3f6f1366c59e582cfc2,43,56),(0x8a3b52deed97f9a1dafe,43,59),(0x30a9468ace3f14c126a1e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3386 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3386

namespace W113Vega13.C04.N3388
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3388
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3388.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x5af3d,0x12011000011,[.raw 2 0x3df5ff5 13 0x135021934012b0126320b1909]⟩,⟨2,0x34e60,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021934012b01261907]⟩,⟨2,0x25a9a,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907012c02]⟩,⟨2,90473,0x1102100111100,[.raw 2 0x17df55f 13 0x1934012b0126320b1909013502]⟩,⟨2,69466,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,68914,0x1110010200110,[.raw 2 0x15f7fd7 12 0x13202240223020b08012802]⟩,⟨2,27667,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3388.length) := [(1145,0,0),(2065,0,1),(3626,0,2),(2837,0,3),(2369,0,4),(2918,0,5),(1901,0,6),(3397,0,7),(2945,0,8),(2899,0,9),(2802,0,10),(0x2f6fb4,0,11),(2279,0,12),(112,1,1),(4059,1,2),(3209,1,3),(2832,1,4),(3036,1,5),(1584,1,6),(4030,1,7),(3293,1,8),(3476,1,9),(2515,1,10),(3115,1,11),(2690,1,12),(120,2,2),(0x298260,2,3),(3346,2,4),(2773,2,5),(4555,2,6),(1327,2,7),(2363,2,8),(2614,2,9),(2840,2,10),(2782,2,11),(3255,2,12),(1324,3,3),(2816,3,4),(2638,3,5),(3154,3,6),(2376,3,7),(2609,3,8),(2602,3,9),(2578,3,10),(0x18b358,3,11),(0x558f30,3,12),(0x27c772,3,15),(71839,3,17),(39955,3,19),(0x211fd,3,28),(0x6cd16,3,29),(0x7691e,3,32),(0x7012f,3,34),(0x1ca7e,3,43),(0x73e5ed,3,52),(1403,4,4),(2574,4,5),(2742,4,6),(2702,4,7),(2698,4,8),(2660,4,9),(2362,4,10),(0x16cad2,4,11),(2966,4,12),(0x3b943e,4,36),(0x893e3,4,45),(1282,5,5),(2733,5,6),(2846,5,7),(2698,5,8),(2645,5,9),(2936,5,10),(2437,5,11),(2788,5,12),(680,6,6),(3812,6,7),(2925,6,8),(2859,6,9),(2661,6,10),(2999,6,11),(2586,6,12),(821,7,7),(2575,7,8),(2478,7,9),(2779,7,10),(2727,7,11),(2594,7,12),(1302,8,8),(2591,8,9),(2918,8,10),(2616,8,11),(2715,8,12),(1261,9,9),(2866,9,10),(2593,9,11),(2638,9,12),(1331,10,10),(2648,10,11),(2403,10,12),(1230,11,11),(3185,11,12),(1372,12,12),(0x3ff74,12,18),(0x44c6a,12,40),(27167,12,43),(0x3c9241,12,46),(87096,13,35),(85144,13,45),(58380,13,53),(0x16e271,15,36),(32905,15,43),(0x2f29c,15,53),(7131,16,43),(36517,17,43),(0x1b75d,17,52),(79671,18,18),(0x5975a,18,32),(53548,18,43),(0x13e9ac,18,52),(0x24370,20,35),(0x466a4,20,36),(41441,21,35),(0x5aa2c,22,35),(22953,22,36),(0x60f08,24,35),(0xc189a,24,36),(43961,24,43),(0x1b0d23,24,52),(87637,25,32),(58806,25,33),(0x11c169,25,34),(0x9554b,25,50),(0xca3f9,25,52),(0x64e73,28,35),(0x1a587c,28,36),(37025,31,43),(0xb6524,32,36),(10411,32,43),(0x4499f,32,46),(0x20ab8,32,52),(0xf9eba,33,35),(0x47691,33,36),(0x38c83,33,45),(0x73825,33,46),(0x24241,33,51),(0xe86d0,33,53),(0x4f6687,34,46),(35992,35,38),(0xcb0aa,35,50),(0x1fe336,35,51),(0x1a4436,35,53),(0x1e1a7,36,43),(0x2356d5,36,49),(0x57ce2,36,50),(0x2aec7d,36,52),(29487,36,53),(3514,43,43),(63901,43,52),(0xec629,45,52),(0x61af7,46,50),(0x24eb00,46,52),(0xf2fb6,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(28,![7,38,-40,0,9,4,13,-20,-10,-10,12,-6,-4]),(1808,![7,3,-3,2,-9,-15,-7,26,0,0,24,-40,11]),(2002,![1,-9,15,8,0,-6,40,-26,-6,-6,-17,-3,20]),(1512,![40,27,-31,-13,8,-10,18,-12,-10,-10,27,-10,1]),(2021,![9,4,1,2,14,-4,-8,2,-3,-3,-3,40,17]),(35970,![0,3,-3,-1,4,-1,-3,3,-1,-1,1,0,2]),(1607,![18,33,-33,-11,-3,-5,40,-30,-5,-5,-7,-3,10]),(829,![18,1,-12,-11,-23,3,-7,13,3,3,25,-40,-20])]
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
theorem conclusion : AffineWireTree.Solves t3388 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3388

namespace W113Vega13.C04.N3390
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3390
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3390.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,74252,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013502]⟩,⟨2,0x20477,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502012c02]⟩,⟨2,0x1bd39,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907012c02]⟩,⟨2,0x208e0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013502]⟩,⟨2,0x3d8f2,0x10110201100,[.raw 2 0x3dd7f5f 27 0x13602072b02de230420021e041a02164c134812020e4a0d02ed15]⟩,⟨2,73922,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,10309,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1350133012e022208012802]⟩,⟨2,0x1ba2b,0x1112010000110,[.raw 2 0x15f7fd7 10 0x1350131012d06012802]⟩,⟨2,34747,0x110211000110,[.raw 2 0x35f5fd7 25 0x1962e02ac2d112b05291126078424321f3c1b05d511013402]⟩,⟨2,3192,0x1100100111200,[.raw 2 0x17df57f 10 0x135020132012e012806]⟩,⟨2,22507,0x1101001210011,[.raw 2 0x177ddf5 27 0x72b02de230420021e041a02164c134812020e4a0d02ed15013602]⟩,⟨2,22676,0x100102111101,[.raw 2 0x37df55d 10 0x135012e012806013302]⟩,⟨2,10526,0x1001102111000,[.raw 2 0x1f5f57f 6 0x12f02012e02]⟩,⟨2,2992,0x1001200111001,[.raw 2 0x1f7f57d 25 0x1340201962e02ac2d112b05291126078424321f3c1b05d511]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3390.length) := [(20552,0,0),(41003,0,1),(41334,0,2),(40996,0,3),(40743,0,4),(41353,0,5),(40769,0,6),(41289,0,7),(40858,0,8),(41186,0,9),(41296,0,10),(40548,0,11),(40633,0,12),(21117,1,1),(40331,1,2),(41085,1,3),(41518,1,4),(40644,1,5),(41904,1,6),(40938,1,7),(41041,1,8),(40637,1,9),(40501,1,10),(41099,1,11),(41610,1,12),(21029,2,2),(0xe2cc2,2,3),(40915,2,4),(41114,2,5),(40271,2,6),(41267,2,7),(41313,2,8),(41200,2,9),(41590,2,10),(41534,2,11),(40951,2,12),(20559,3,3),(0x1a956f,3,4),(41087,3,5),(41040,3,6),(41001,3,7),(41077,3,8),(41058,3,9),(41049,3,10),(41056,3,11),(41038,3,12),(0xdc499,3,15),(0x24ae1,3,17),(0xe0fd4,3,21),(57748,3,26),(0x58fd8,3,28),(0xd3bc1,3,33),(1499,3,42),(0x2f940,3,49),(0xa24ed,3,53),(20872,4,4),(40344,4,5),(41486,4,6),(40556,4,7),(41291,4,8),(40689,4,9),(40587,4,10),(41895,4,11),(42090,4,12),(0x10d7b0,4,35),(0x319612,4,36),(0x3e57db,4,44),(0x7369a,4,45),(20946,5,5),(40718,5,6),(41658,5,7),(40780,5,8),(41551,5,9),(41602,5,10),(40060,5,11),(39978,5,12),(20956,6,6),(40586,6,7),(41138,6,8),(40784,6,9),(40343,6,10),(41385,6,11),(41508,6,12),(20937,7,7),(40590,7,8),(41260,7,9),(41693,7,10),(39809,7,11),(40444,7,12),(0x4356a,7,52),(20657,8,8),(40977,8,9),(40824,8,10),(41752,8,11),(41380,8,12),(20672,9,9),(41383,9,10),(40689,9,11),(40478,9,12),(20879,10,10),(40276,10,11),(40485,10,12),(21549,11,11),(42297,11,12),(0x15190e,11,46),(21322,12,12),(51972,12,43),(1567,13,43),(8224,14,43),(12126,15,43),(7322,16,43),(34686,16,46),(16145,17,43),(0x2019f,18,18),(29759,18,43),(35923,19,43),(0x102d62,23,35),(4416,23,43),(0x5aeeb,23,45),(0x134471,23,52),(0xa17a6,24,35),(0x99615,24,36),(8165,24,43),(82363,24,52),(43052,25,33),(80727,25,35),(0x1b128,25,46),(83328,25,48),(0x29e3c,25,52),(12749,26,43),(0x23553,26,50),(13056,31,43),(0x1e673,31,46),(0x24270d,32,36),(0x446b8,32,45),(3637,32,52),(5739,33,43),(0x288d4,33,45),(0x5939b,33,52),(0x9fc91,33,54),(0x18e928,34,46),(0xbb067,34,54),(0xa3518,35,36),(0x4f2fb,35,46),(66135,35,51),(0x34e75c,35,53),(0x9fdf7,35,54),(0x3913c,36,40),(0x17fed8,36,46),(0xdb439,36,49),(0x487a89,36,52),(0xa8746,36,54),(0x7c143,40,51),(0xad532,40,52),(35789,44,46),(0x1668d4,45,52),(0x105840,46,48),(0x9efb9,49,53),(0x210c53,50,54),(0x25e833,52,53),(0xc7f03,53,53),(74352,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68465,![0,2,-2,0,2,0,-4,2,0,0,-1,3,-2]),(1735,![1,4,5,0,18,-14,-18,28,-11,-14,20,-19,40]),(864,![0,34,-40,0,1,5,28,8,-12,-4,-12,-31,-3]),(838,![12,-17,8,0,-26,28,-20,26,-12,15,24,-40,-36])]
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
theorem conclusion : AffineWireTree.Solves t3390 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3390

namespace W113Vega13.C04.N3393
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3393.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x20f9d7d70e3adba47cd020,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020135012d012806]⟩,⟨2,0x6ecb58e8676196892b304,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013502]⟩,⟨2,0x308376ced217f512ffe430,0x1011010000210,[.raw 2 0x1d77ff7 10 0x132020135012e012806]⟩,⟨2,0xbcd7a1b9585fd8d6b51d8,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1350133012e022208012802]⟩,⟨2,0x722f7e1047794eb96338c,0x1001010121001,[.raw 2 0x1f7777d 23 0x138020d2b0129072602ac240a213c203c1d3c0d02c511]⟩,⟨2,0x1115b8f2501a7f271e77dc,0x1001200111001,[.raw 2 0x1f7f57d 25 0x1340201962e02ac2d112b05291126078424321f3c1b05d511]⟩,⟨2,0x4c8ee3bdd257fe32ec108,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013502]⟩,⟨2,0x2312c2a0136fc2ae0e33dc,0x111021000011,[.raw 2 0x357dff5 13 0x12c021938012b012632241909]⟩,⟨2,0xe69417fe4b94ba8823e74,0x1100100111200,[.raw 2 0x17df57f 10 0x135020132012e012806]⟩,⟨2,0x232652ac1ba7b2a276bdc,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13202240223060128020b04]⟩,⟨2,0x15790b41afa56d177fadc8,0x1000120111100,[.raw 2 0x1fdf55f 13 0x1938012b012632241909012c02]⟩,⟨2,0x486e7c2b8aee5562ba358,0x1102111001,[.raw 2 0x3f5f57d 10 0x1280201350133012e06]⟩,⟨2,0xe36c75b69d937f1338b18,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,0x401cb66a2e87f6278b780,0x1201111001,[.raw 2 0x3f7d57d 12 0x1280201350131012d022408]⟩,⟨2,0x62e7b6f72be8b9a273384,0x100101111201,[.raw 2 0x37dd57d 10 0x135012e012806013202]⟩,⟨2,0x1a1c12b699350241da7e40,0x1001010211001,[.raw 2 0x1f77d7d 35 0x138027d337d2d122b0d2a03f42401fa236422018220141d3c1c0a1328121e10048d1b]⟩,⟨2,0x13d149a36de538526e1478,0x110101020110,[.raw 2 0x35ddfd7 23 0xd2b0129072602ac240a213c203c1d3c0d02c511013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3393.length) := [(0x3db7da082c613e6859c48,3,41),(0x31991c57b7a16546e6f788,13,33),(0xe2905af6d9ee339de7794,13,46),(0x942f524ca000d976156c8,14,14),(0xb750d805ffe8688cde724,14,46),(0x11d23358353ce3a321b868,15,16),(0xedbc8d78b0286bc278cf0,15,33),(0x6af37b362f47867214ab4,15,43),(0x2480b9d0e1b4d4165b0e90,16,32),(0x1c989a76d2465fd5e10f50,16,33),(0x469304db2a5fab614eb6a,16,43),(0x185b746f2e03e73e32c7ac,16,53),(0xaae9a9e7610e76d394fe8c,16,56),(0x7013b361a5ed6f8890e00,17,43),(0x20010cc0847262a9f7c772,17,45),(0x30e3e1b3789dcc4dc754b4,17,51),(0x44f2784cedc071a0252df0,18,18),(0xb19b646b8c9356aa6848,18,43),(0x1664690d9d75442a88c31e,18,45),(0x2625222174add6aa9c8600,18,53),(0x3836aa0dabac300f2fefa,19,43),(0x18900007135143a3d5a138,19,45),(0x8ee46af600c9f8aca2ab18,20,36),(0x530efd1c850d29600ab2e,20,43),(0x19c68447f8b2e54524bee,22,43),(0x48c47d7697bf2eb6218bc0,22,46),(0xaca96ac8925d4fe48c6d58,24,52),(0x18b9f986d8d05277ef039c,25,51),(0x7606c513d73be786313270,25,52),(0x5992069ae81be14cc01714,26,51),(0x2b2ed1b8cee373c2432520,27,36),(0x26f98a2b30aa1cbd34f1a4,27,50),(0x22c31d5c32a11520aa178,28,32),(0xc620eacf88ed5369c5ef20,28,36),(0x23c181d388679c488f4670,28,45),(0x2c12c7fea3ec8dd6d07b64,28,51),(0xa01616e87521bb1316790,29,29),(0x59ef5f38900ce272c3be0,29,31),(0xce9e9629e98b876236678,29,32),(0x38a750ed5a48a31a2aa80,29,43),(0x22ef943d1e5d5e18b806c0,29,45),(0x12719862028e78d46181c,29,46),(0x205bc8b735897ba09e0134,30,51),(0x6b97e1b5ac7a0169cc5c,31,41),(0x1cd10661fba4b502a92088,32,32),(0x1e1e4b1e5cd35e6678a82,32,43),(0x326ca98742cc984ecc9780,32,51),(0x13f11537889a11844a71b98,33,35),(0x204d2204df2c02b8d36e0e0,33,36),(0x10f5e4ad45b9f230f783e,33,43),(0x4ce47b835d651bb16a008,33,45),(0x13b22219e55cf6b3856824,34,38),(0x614736c68efdfb7f11014,34,41),(0xca2f0ff2dd755e6c7703c,35,39),(0x159edd4986e0fa87bc027c,35,41),(0x21390ba9f00c11773f101c,36,38),(0x1cb9ea4fe6f55933ac032c,36,39),(0x111c5bd2252679c02fa748,36,41),(0x11fa33b4751ff8808c80f0,36,42),(0x36470eb73e3d44c97c769,38,45),(0x343026ebcd4b751b7c0e0,38,51),(0x2e906133b42031b9e70fa,38,52),(0x63abc8d824cc4e32c6cba,38,56),(0x44ddcecae25cb831c726,39,43),(0x1429dfa2db1308311fda1e,39,45),(0x532fa94a21b15fe8170ca,39,51),(0x300ceb75b5fb315ffa4f8,39,54),(0x60bf843fc72432a9b9e46,39,56),(0xecdaf4a1466ea1b4c67a,41,52),(0x97730598e15fe9f402d46,41,56),(0x9b393ba7410efc7847fb4,42,45),(0x7d2df1d62da49c8899f06,42,50),(0x5152322c9bea8a73051f0,42,55),(0x2210443615ef95b38a1ab,43,51),(0x7a29471874241aa1315126,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3393 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3393

namespace W113Vega13.C04.N3394
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3394
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3394.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,34410,0x2100100111100,[.raw 2 0x37df55f 6 0x13502013002]⟩,⟨2,0x3317b,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502012c02]⟩,⟨2,67423,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013502]⟩,⟨2,0x1fa01,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013502]⟩,⟨2,38546,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021934012b01261907]⟩,⟨2,22808,0x1012010000111,[.raw 2 0x1df7fd5 10 0x131020135012d012806]⟩,⟨2,7745,0x1110010200110,[.raw 2 0x15f7fd7 12 0x1350133012e022208012802]⟩,⟨2,37990,0x1001010110201,[.raw 2 0x1f775fd 8 0x137020138020304]⟩,⟨2,0x20421,0x1001010111201,[.raw 2 0x1f7757d 8 0x137020304013802]⟩,⟨2,0x2add6,0x110201000110,[.raw 2 0x35fdfd7 8 0x138020134020704]⟩,⟨2,18307,0x110101000210,[.raw 2 0x35ddff7 8 0x138020137020304]⟩,⟨2,62767,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1934012b01261907012e02]⟩,⟨2,43262,0x110201001110,[.raw 2 0x35fdf57 14 0x13802030401370134012d022408]⟩,⟨2,10011,0x1100100111200,[.raw 2 0x17df57f 10 0x135020132012e012806]⟩,⟨2,10216,0x110101001210,[.raw 2 0x35ddf77 8 0x138020304013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3394.length) := [(10897,0,0),(23463,0,1),(23671,0,2),(23233,0,3),(22869,0,4),(23543,0,5),(23199,0,6),(23100,0,7),(23545,0,8),(23052,0,9),(22676,0,10),(23643,0,11),(23400,0,12),(0x6249a,0,24),(11377,1,1),(23356,1,2),(23276,1,3),(23014,1,4),(23358,1,5),(23613,1,6),(23243,1,7),(23333,1,8),(23801,1,9),(22657,1,10),(22710,1,11),(23047,1,12),(11359,2,2),(23259,2,3),(24102,2,4),(23147,2,5),(23365,2,6),(23045,2,7),(23145,2,8),(22682,2,9),(23543,2,10),(23518,2,11),(23541,2,12),(11653,3,3),(23260,3,4),(23301,3,5),(23326,3,6),(23300,3,7),(23312,3,8),(23289,3,9),(23322,3,10),(23334,3,11),(0x396320,3,12),(0x7f79f,3,15),(0x277af,3,21),(0x3ec7a,3,32),(0x7f81c,3,33),(0x354fcd,3,36),(76075,3,43),(0x1cc59,3,53),(0xa2722,3,56),(10751,4,4),(23977,4,5),(23500,4,6),(23887,4,7),(23990,4,8),(23496,4,9),(22535,4,10),(22498,4,11),(22253,4,12),(0x16223a,4,44),(0xcb949,4,45),(0xa9a9f,4,51),(0x22dc29,4,52),(11389,5,5),(23141,5,6),(22952,5,7),(22783,5,8),(23744,5,9),(23520,5,10),(23447,5,11),(23728,5,12),(10854,6,6),(23757,6,7),(23150,6,8),(23598,6,9),(23870,6,10),(23839,6,11),(23747,6,12),(11352,7,7),(22945,7,8),(23385,7,9),(23224,7,10),(23489,7,11),(23684,7,12),(11395,8,8),(23736,8,9),(23516,8,10),(23455,8,11),(23713,8,12),(10727,9,9),(23955,9,10),(23948,9,11),(23215,9,12),(11233,10,10),(22891,10,11),(23056,10,12),(11287,11,11),(22743,11,12),(11271,12,12),(0x504054,12,35),(0xd83c2,13,35),(0x6e589,16,35),(0x35cb1,23,34),(0x41313,23,50),(0x1725b6,24,34),(0x59ae6,24,52),(74598,25,35),(0xe2965,25,52),(69710,25,56),(32953,26,46),(0x22d685,32,35),(0x22ed23,32,36),(4027,32,43),(0x9b1e6,32,45),(0x41d7e,32,51),(0x13aa6b,32,52),(0x80f4e,33,35),(0xac769,33,36),(0x24c19,33,45),(0x2b799,33,51),(0x23144,33,54),(8248,34,43),(0x85259,34,45),(0x2f8381,34,46),(0xc519d,34,53),(0x1eccb9,35,36),(0x388c2,35,43),(0x5b210,35,47),(0x30c446,35,51),(0x17f7ba,35,52),(0x6969b,35,53),(0x24969,35,54),(0x11aef8,36,50),(0x18f27d,36,51),(0x7dc88,36,54),(0x30a8b4,36,56),(2493,37,43),(76,39,43),(0x18e548,40,45),(41983,43,45),(16163,43,50),(21767,43,51),(30605,43,52),(45148,43,53),(89424,43,56),(0xde8f0,45,45),(0xa7cb2,45,46),(0xb1e98,46,50),(0x96948,50,51),(0x353b1,50,53),(0xa1dcd,51,51),(0x44272,52,53),(0x40d9c,52,54),(0x65446,52,55),(0x4ba0f,53,53),(87023,54,54),(0x270ba,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(849,![6,17,-15,0,40,-15,-15,-11,-15,-15,23,23,23]),(3420,![40,3,-2,0,-3,-2,-1,12,-2,-2,19,-13,-13]),(1115,![7,-7,-9,0,10,-5,40,-19,-5,-5,-6,-7,-2]),(806,![8,-7,9,0,8,-17,-8,-8,-17,40,-8,-9,9])]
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
theorem conclusion : AffineWireTree.Solves t3394 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3394

namespace W113Vega13.C04.N3395
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3395.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,59896,0x211011000011,[.raw 2 0x3d75ff5 6 0x12c02013502]⟩,⟨2,0x1c85e,0x110011000211,[.raw 2 0x35f5ff5 11 0x12e021934012b01261907]⟩,⟨2,0x1f021,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02012f02]⟩,⟨2,61444,0x110211000110,[.raw 2 0x35f5fd7 25 0x1962e02ac2d112b05291126078424321f3c1b05d511013402]⟩,⟨2,88545,0x2011011000011,[.raw 2 0x3d75ff5 6 0x13002013502]⟩,⟨2,0x301a0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502012c02]⟩,⟨2,92394,0x1011012000010,[.raw 2 0x1d77ff7 10 0x133020135012e012806]⟩,⟨2,34086,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907012c02]⟩,⟨2,36986,0x2100100111100,[.raw 2 0x37df55f 6 0x13502013002]⟩,⟨2,0x28978,0x1001010110120,[.raw 2 0x1f775df 25 0xd2b0729012602ac230a1a78183c0d02c50f01370134012e06]⟩,⟨2,18379,0x1001010110121,[.raw 2 0x1f775dd 36 0x2de3502de3102de2e062b012a02de220a20501d3c1c5a1a01d219018c1805d519013702]⟩,⟨2,1143,0x110101001020,[.raw 2 0x35ddf7f 36 0x1370202de3502de3102de2e062b012a02de220a20501d3c1c5a1a01d219018c1805d519]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3395.length) := [(20608,0,0),(40112,0,1),(39948,0,2),(40533,0,3),(40231,0,4),(39879,0,5),(39817,0,6),(39578,0,7),(39876,0,8),(39821,0,9),(39727,0,10),(39988,0,11),(40020,0,12),(0x18665e,0,44),(0x23f00,0,45),(20828,1,1),(40882,1,2),(40443,1,3),(39493,1,4),(39611,1,5),(39805,1,6),(39904,1,7),(39626,1,8),(39839,1,9),(40013,1,10),(39956,1,11),(39896,1,12),(20467,2,2),(40167,2,3),(38615,2,4),(39954,2,5),(40148,2,6),(39718,2,7),(39972,2,8),(40157,2,9),(39851,2,10),(40268,2,11),(40194,2,12),(20203,3,3),(40286,3,4),(39830,3,5),(39792,3,6),(40061,3,7),(39825,3,8),(39776,3,9),(39766,3,10),(39475,3,11),(39501,3,12),(0xfbdf3,3,34),(0x202134,3,36),(0x4e545e,3,49),(0x31149,3,50),(0x26628,3,54),(0x25c701,3,55),(20849,4,4),(39888,4,5),(39833,4,6),(40519,4,7),(39888,4,8),(39826,4,9),(40594,4,10),(40033,4,11),(40055,4,12),(0x477fa,4,25),(0x6cc5b4,4,35),(0x409f6c,4,36),(0x4c7b7a,4,45),(0xa0d10,4,51),(20059,5,5),(40065,5,6),(40023,5,7),(40105,5,8),(40060,5,9),(39871,5,10),(39868,5,11),(39898,5,12),(19996,6,6),(39960,6,7),(40066,6,8),(40015,6,9),(39804,6,10),(39811,6,11),(39860,6,12),(20350,7,7),(40001,7,8),(39933,7,9),(40111,7,10),(39378,7,11),(39356,7,12),(0xc02eb,7,49),(0x33854e,7,50),(20055,8,8),(40050,8,9),(39864,8,10),(39877,8,11),(39902,8,12),(19996,9,9),(39834,9,10),(39809,9,11),(39807,9,12),(20052,10,10),(39875,10,11),(39911,10,12),(20186,11,11),(40394,11,12),(87912,11,43),(8350,11,55),(20177,12,12),(0xb7d697,12,35),(723,13,43),(214,14,43),(89531,14,55),(0xb549f,15,52),(2380,16,43),(17385,17,43),(0xb94c1,18,55),(0x2b292,23,52),(0x24d5ad,24,34),(0x5226d,24,35),(0x7d094,24,52),(0x7e08b,24,55),(0x307c3,25,35),(0xa5ac5,25,52),(0x21cef,26,52),(0x1baa3,28,55),(16023,29,29),(4908,29,43),(91745,29,45),(0x2457b,29,52),(0x367d2,31,46),(0x181e5a,32,35),(0x57dbe,32,36),(0xc3997,32,52),(65564,32,54),(0x3718d,32,55),(0x14e4fa,33,36),(0x3620db,34,34),(0x1b6886,34,40),(0x86ae1,34,44),(0x4038a0,34,46),(0x1dd1c,35,35),(0x4a1818,35,36),(0x1d014,35,43),(0x1017d9,35,48),(0x9818e,35,49),(0xf5ab5,35,51),(0x5775f1,36,36),(0x173c64,36,40),(0xa544c,36,49),(0x664acd,36,50),(13443,37,43),(775,39,43),(0x88a3d,40,44),(70342,40,45),(23843,43,50),(8760,43,54),(18472,43,55),(0x8f3e6,44,46),(0xb7515,44,55),(0x24e04,49,53),(0x49868,50,50),(0x932c8,50,51),(6456,50,53),(0x7be0d,50,54),(0x234ccd,52,54),(0x10f0fd,53,53),(29477,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(569,![0,19,-16,16,40,-9,-9,24,-9,-9,12,-18,-18]),(599,![0,5,-12,-25,38,-15,-15,-29,-15,-15,17,40,40]),(346,![40,38,29,17,-7,-12,-12,-24,-12,-12,-16,-4,-4])]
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
theorem conclusion : AffineWireTree.Solves t3395 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N3395

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve3395 : AffineWireTree.Solves t3395 goal := N3395.conclusion
theorem solve3394 : AffineWireTree.Solves t3394 goal := N3394.conclusion
theorem solve3393 : AffineWireTree.Solves t3393 goal := N3393.conclusion
theorem solve3392 : AffineWireTree.Solves t3392 goal := AffineWireTree.combine t3392 l3392 goal solve3393 solve3394
theorem solve3391 : AffineWireTree.Solves t3391 goal := AffineWireTree.combine t3391 l3391 goal solve3392 solve3395
theorem solve3390 : AffineWireTree.Solves t3390 goal := N3390.conclusion
theorem solve3389 : AffineWireTree.Solves t3389 goal := AffineWireTree.combine t3389 l3389 goal solve3390 solve3391
theorem solve3388 : AffineWireTree.Solves t3388 goal := N3388.conclusion
theorem solve3387 : AffineWireTree.Solves t3387 goal := AffineWireTree.combine t3387 l3387 goal solve3388 solve3389
theorem solve3386 : AffineWireTree.Solves t3386 goal := N3386.conclusion
theorem solve3385 : AffineWireTree.Solves t3385 goal := N3385.conclusion
theorem solve3384 : AffineWireTree.Solves t3384 goal := N3384.conclusion
theorem solve3383 : AffineWireTree.Solves t3383 goal := N3383.conclusion
theorem solve3382 : AffineWireTree.Solves t3382 goal := N3382.conclusion
theorem solve3381 : AffineWireTree.Solves t3381 goal := AffineWireTree.combine t3381 l3381 goal solve3382 solve3383
theorem solve3380 : AffineWireTree.Solves t3380 goal := AffineWireTree.combine t3380 l3380 goal solve3381 solve3384
theorem solve3379 : AffineWireTree.Solves t3379 goal := N3379.conclusion
theorem solve3378 : AffineWireTree.Solves t3378 goal := AffineWireTree.combine t3378 l3378 goal solve3379 solve3380
theorem solve3377 : AffineWireTree.Solves t3377 goal := N3377.conclusion
theorem solve3376 : AffineWireTree.Solves t3376 goal := AffineWireTree.combine t3376 l3376 goal solve3377 solve3378
theorem solve3375 : AffineWireTree.Solves t3375 goal := N3375.conclusion
theorem solve3374 : AffineWireTree.Solves t3374 goal := AffineWireTree.combine t3374 l3374 goal solve3375 solve3376
theorem solve3373 : AffineWireTree.Solves t3373 goal := N3373.conclusion
theorem solve3372 : AffineWireTree.Solves t3372 goal := N3372.conclusion
theorem solve3371 : AffineWireTree.Solves t3371 goal := N3371.conclusion
theorem solve3370 : AffineWireTree.Solves t3370 goal := N3370.conclusion
theorem solve3369 : AffineWireTree.Solves t3369 goal := AffineWireTree.combine t3369 l3369 goal solve3370 solve3371
theorem solve3368 : AffineWireTree.Solves t3368 goal := N3368.conclusion
theorem solve3367 : AffineWireTree.Solves t3367 goal := AffineWireTree.combine t3367 l3367 goal solve3368 solve3369
theorem solve3366 : AffineWireTree.Solves t3366 goal := N3366.conclusion
theorem solve3365 : AffineWireTree.Solves t3365 goal := AffineWireTree.combine t3365 l3365 goal solve3366 solve3367
theorem solve3364 : AffineWireTree.Solves t3364 goal := N3364.conclusion
theorem solve3363 : AffineWireTree.Solves t3363 goal := AffineWireTree.combine t3363 l3363 goal solve3364 solve3365
theorem solve3362 : AffineWireTree.Solves t3362 goal := N3362.conclusion
theorem solve3361 : AffineWireTree.Solves t3361 goal := AffineWireTree.combine t3361 l3361 goal solve3362 solve3363
theorem solve3360 : AffineWireTree.Solves t3360 goal := N3360.conclusion
theorem solve3359 : AffineWireTree.Solves t3359 goal := AffineWireTree.combine t3359 l3359 goal solve3360 solve3361
theorem solve3358 : AffineWireTree.Solves t3358 goal := AffineWireTree.combine t3358 l3358 goal solve3359 solve3372
theorem solve3357 : AffineWireTree.Solves t3357 goal := N3357.conclusion
theorem solve3356 : AffineWireTree.Solves t3356 goal := AffineWireTree.combine t3356 l3356 goal solve3357 solve3358
theorem solve3355 : AffineWireTree.Solves t3355 goal := N3355.conclusion
theorem solve3354 : AffineWireTree.Solves t3354 goal := AffineWireTree.combine t3354 l3354 goal solve3355 solve3356
theorem solve3353 : AffineWireTree.Solves t3353 goal := N3353.conclusion
theorem solve3352 : AffineWireTree.Solves t3352 goal := AffineWireTree.combine t3352 l3352 goal solve3353 solve3354
theorem solve3351 : AffineWireTree.Solves t3351 goal := AffineWireTree.combine t3351 l3351 goal solve3352 solve3373
theorem solve3350 : AffineWireTree.Solves t3350 goal := AffineWireTree.combine t3350 l3350 goal solve3351 solve3374
theorem solve3349 : AffineWireTree.Solves t3349 goal := N3349.conclusion
theorem solve3348 : AffineWireTree.Solves t3348 goal := AffineWireTree.combine t3348 l3348 goal solve3349 solve3350
theorem solve3347 : AffineWireTree.Solves t3347 goal := AffineWireTree.combine t3347 l3347 goal solve3348 solve3385
theorem solve3346 : AffineWireTree.Solves t3346 goal := AffineWireTree.combine t3346 l3346 goal solve3347 solve3386
theorem solve3345 : AffineWireTree.Solves t3345 goal := N3345.conclusion
theorem solve3344 : AffineWireTree.Solves t3344 goal := AffineWireTree.combine t3344 l3344 goal solve3345 solve3346
theorem solve3343 : AffineWireTree.Solves t3343 goal := N3343.conclusion
theorem solve3342 : AffineWireTree.Solves t3342 goal := N3342.conclusion
theorem solve3341 : AffineWireTree.Solves t3341 goal := N3341.conclusion
theorem solve3340 : AffineWireTree.Solves t3340 goal := N3340.conclusion
theorem solve3339 : AffineWireTree.Solves t3339 goal := N3339.conclusion
theorem solve3338 : AffineWireTree.Solves t3338 goal := AffineWireTree.combine t3338 l3338 goal solve3339 solve3340
theorem solve3337 : AffineWireTree.Solves t3337 goal := N3337.conclusion
theorem solve3336 : AffineWireTree.Solves t3336 goal := AffineWireTree.combine t3336 l3336 goal solve3337 solve3338
theorem solve3335 : AffineWireTree.Solves t3335 goal := N3335.conclusion
theorem solve3334 : AffineWireTree.Solves t3334 goal := AffineWireTree.combine t3334 l3334 goal solve3335 solve3336
theorem solve3333 : AffineWireTree.Solves t3333 goal := AffineWireTree.combine t3333 l3333 goal solve3334 solve3341
theorem solve3332 : AffineWireTree.Solves t3332 goal := AffineWireTree.combine t3332 l3332 goal solve3333 solve3342
theorem solve3331 : AffineWireTree.Solves t3331 goal := N3331.conclusion
theorem solve3330 : AffineWireTree.Solves t3330 goal := AffineWireTree.combine t3330 l3330 goal solve3331 solve3332
theorem solve3329 : AffineWireTree.Solves t3329 goal := AffineWireTree.combine t3329 l3329 goal solve3330 solve3343
theorem solve3328 : AffineWireTree.Solves t3328 goal := N3328.conclusion
theorem solve3327 : AffineWireTree.Solves t3327 goal := AffineWireTree.combine t3327 l3327 goal solve3328 solve3329
theorem solve3326 : AffineWireTree.Solves t3326 goal := AffineWireTree.combine t3326 l3326 goal solve3327 solve3344
theorem solve3325 : AffineWireTree.Solves t3325 goal := N3325.conclusion
theorem solve3324 : AffineWireTree.Solves t3324 goal := N3324.conclusion
theorem solve3323 : AffineWireTree.Solves t3323 goal := AffineWireTree.combine t3323 l3323 goal solve3324 solve3325
theorem solve3322 : AffineWireTree.Solves t3322 goal := N3322.conclusion
theorem solve3321 : AffineWireTree.Solves t3321 goal := N3321.conclusion
theorem solve3320 : AffineWireTree.Solves t3320 goal := AffineWireTree.combine t3320 l3320 goal solve3321 solve3322
theorem solve3319 : AffineWireTree.Solves t3319 goal := N3319.conclusion
theorem solve3318 : AffineWireTree.Solves t3318 goal := AffineWireTree.combine t3318 l3318 goal solve3319 solve3320
theorem solve3317 : AffineWireTree.Solves t3317 goal := AffineWireTree.combine t3317 l3317 goal solve3318 solve3323
theorem solve3316 : AffineWireTree.Solves t3316 goal := AffineWireTree.combine t3316 l3316 goal solve3317 solve3326
theorem solve3315 : AffineWireTree.Solves t3315 goal := N3315.conclusion
theorem solve3314 : AffineWireTree.Solves t3314 goal := AffineWireTree.combine t3314 l3314 goal solve3315 solve3316
theorem solve3313 : AffineWireTree.Solves t3313 goal := N3313.conclusion
theorem solve3312 : AffineWireTree.Solves t3312 goal := AffineWireTree.combine t3312 l3312 goal solve3313 solve3314
theorem solve3311 : AffineWireTree.Solves t3311 goal := N3311.conclusion
theorem solve3310 : AffineWireTree.Solves t3310 goal := AffineWireTree.combine t3310 l3310 goal solve3311 solve3312
theorem solve3309 : AffineWireTree.Solves t3309 goal := AffineWireTree.combine t3309 l3309 goal solve3310 solve3387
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
    have v2808 : Valid t2808 x := by
      refine push_valid 38 t1792 ⟨negLinear l1792, true⟩ x v1792 ?_
      change 0 < evalLinear (negLinear l1792) x
      rw [evalLinear_neg, e1792]
      exact neg_pos.mpr (hneg 4413 (by decide))
    have e2808 : evalLinear l2808 x = signedMass w 3271 := eval_mask w 3271 l2808 (by decide +kernel)
    have v2809 : Valid t2809 x := by
      refine push_valid 38 t2808 ⟨l2808, false⟩ x v2808 ?_
      change 0 ≤ evalLinear l2808 x
      rw [e2808]
      exact hpos 3271 (by decide)
    have e2809 : evalLinear l2809 x = signedMass w 3207 := eval_mask w 3207 l2809 (by decide +kernel)
    have v2887 : Valid t2887 x := by
      refine push_valid 38 t2809 ⟨negLinear l2809, true⟩ x v2809 ?_
      change 0 < evalLinear (negLinear l2809) x
      rw [evalLinear_neg, e2809]
      exact neg_pos.mpr (hneg 3207 (by decide))
    have e2887 : evalLinear l2887 x = signedMass w 2364 := eval_mask w 2364 l2887 (by decide +kernel)
    have v3261 : Valid t3261 x := by
      refine push_valid 38 t2887 ⟨negLinear l2887, true⟩ x v2887 ?_
      change 0 < evalLinear (negLinear l2887) x
      rw [evalLinear_neg, e2887]
      exact neg_pos.mpr (hneg 2364 (by decide))
    have e3261 : evalLinear l3261 x = signedMass w 5767 := eval_mask w 5767 l3261 (by decide +kernel)
    have v3262 : Valid t3262 x := by
      refine push_valid 38 t3261 ⟨l3261, false⟩ x v3261 ?_
      change 0 ≤ evalLinear l3261 x
      rw [e3261]
      exact hpos 5767 (by decide)
    have e3262 : evalLinear l3262 x = signedMass w 5766 := eval_mask w 5766 l3262 (by decide +kernel)
    have v3263 : Valid t3263 x := by
      refine push_valid 38 t3262 ⟨l3262, false⟩ x v3262 ?_
      change 0 ≤ evalLinear l3262 x
      rw [e3262]
      exact hpos 5766 (by decide)
    have e3263 : evalLinear l3263 x = signedMass w 2365 := eval_mask w 2365 l3263 (by decide +kernel)
    have v3309 : Valid t3309 x := by
      refine push_valid 38 t3263 ⟨negLinear l3263, true⟩ x v3263 ?_
      change 0 < evalLinear (negLinear l3263) x
      rw [evalLinear_neg, e3263]
      exact neg_pos.mpr (hneg 2365 (by decide))
    exact solve3309 x (fun j => hw.nonneg _) (weights_mass w hw) v3309
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
