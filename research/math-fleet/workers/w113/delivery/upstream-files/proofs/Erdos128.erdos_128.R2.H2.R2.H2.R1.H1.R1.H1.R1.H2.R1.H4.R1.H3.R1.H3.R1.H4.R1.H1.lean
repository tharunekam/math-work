import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1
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
def t2476 := AffineClosure.negative t2282 l2282
def l2476 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2510 := AffineClosure.negative t2476 l2476
def l2510 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t2511 := AffineClosure.positive t2510 l2510
def l2511 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t2512 := AffineClosure.positive t2511 l2511
def l2512 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t2513 := AffineClosure.positive t2512 l2512
def l2513 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2514 := AffineClosure.positive t2513 l2513
def t2515 := AffineClosure.negative t2513 l2513
def t2516 := AffineClosure.negative t2512 l2512
def l2516 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2517 := AffineClosure.positive t2516 l2516
def l2517 : Linear 13 := ![-1,1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t2518 := AffineClosure.positive t2517 l2517
def l2518 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t2519 := AffineClosure.positive t2518 l2518
def t2520 := AffineClosure.negative t2518 l2518
def t2521 := AffineClosure.negative t2517 l2517
def l2521 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2522 := AffineClosure.positive t2521 l2521
def t2523 := AffineClosure.negative t2521 l2521
def t2524 := AffineClosure.negative t2516 l2516
def t2525 := AffineClosure.negative t2511 l2511
def l2525 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t2526 := AffineClosure.positive t2525 l2525
def l2526 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2527 := AffineClosure.positive t2526 l2526
def t2528 := AffineClosure.negative t2526 l2526
def t2529 := AffineClosure.negative t2525 l2525
def l2529 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t2530 := AffineClosure.positive t2529 l2529
def l2530 : Linear 13 := ![1,-1,1,-1,-1,-1,1,1,1,-1,1,1,-1]
def t2531 := AffineClosure.positive t2530 l2530
def l2531 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t2532 := AffineClosure.positive t2531 l2531
def l2532 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,1]
def t2533 := AffineClosure.positive t2532 l2532
def t2534 := AffineClosure.negative t2532 l2532
def t2535 := AffineClosure.negative t2531 l2531
def t2536 := AffineClosure.negative t2530 l2530
def l2536 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,1,1,1,-1]
def t2537 := AffineClosure.positive t2536 l2536
def l2537 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,-1,-1,1,1,-1]
def t2538 := AffineClosure.positive t2537 l2537
def t2539 := AffineClosure.negative t2537 l2537
def t2540 := AffineClosure.negative t2536 l2536
def t2541 := AffineClosure.negative t2529 l2529
def l2541 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t2542 := AffineClosure.positive t2541 l2541
def l2542 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t2543 := AffineClosure.positive t2542 l2542
def t2544 := AffineClosure.negative t2542 l2542
def l2544 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t2545 := AffineClosure.positive t2544 l2544
def t2546 := AffineClosure.negative t2544 l2544
def t2547 := AffineClosure.negative t2541 l2541
end W113Vega13.C04

namespace W113Vega13.C04.N2514
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2514
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2514.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2770ef4,0x1000100111120,[.raw 2 0x1fdf55f 12 0x1350131012f022408012c02]⟩,⟨2,0x8a1cb86,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x89789d9,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0xe5e1380,0x110101011021,[.raw 2 0x35ddd7d 12 0x135012f012c022408013102]⟩,⟨2,0x675377f,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012f012e012d022c08]⟩,⟨2,0x1a631ae,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x25ca79f,0x1011010200110,[.raw 2 0x1d77fd7 14 0x131012f012c06012e012d012c06]⟩,⟨2,0x8e678c2,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13402012e020904]⟩,⟨2,0x14b6cea,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0xcefaa5,0x1110010200110,[.raw 2 0x15f7fd7 14 0x13301310130012f012c0a012802]⟩,⟨2,0x20a4baf,0x101001011021,[.raw 2 0x377dd7d 12 0x135020131012f012c022408]⟩,⟨2,0x513903,0x100101211001,[.raw 2 0x37ddd7d 14 0x12e012d012c060131012f012c06]⟩,⟨2,0x1b7dc5f,0x110101211001,[.raw 2 0x35ddd7d 12 0x12f012e012d022c08013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2514.length) := [(0x95052,0,0),(0x12a0e9,0,1),(0x129bab,0,2),(0x1299de,0,3),(0x129c93,0,4),(0x12999e,0,5),(0x1297b7,0,6),(0x129d1b,0,7),(0x129b89,0,8),(0x1296b4,0,9),(0x12972e,0,10),(0x129a58,0,11),(0x129bd1,0,12),(0x94da8,1,1),(0x129a9f,1,2),(0x129a9e,1,3),(0x129d67,1,4),(0x129baa,1,5),(0x12993f,1,6),(0x129bc2,1,7),(0x1298ad,1,8),(0x1298af,1,9),(0x12997c,1,10),(0x129c76,1,11),(0x129cc6,1,12),(0x94d2c,2,2),(0x129a2f,2,3),(0x129dcb,2,4),(0x1299b5,2,5),(0x129ce9,2,6),(0x129b53,2,7),(0x129c89,2,8),(0x129dcf,2,9),(0x129dc1,2,10),(0x129a28,2,11),(0x1299e1,2,12),(0x94de0,3,3),(0x34078d7b,3,4),(0x129bfb,3,5),(0x129ea8,3,6),(0x129975,3,7),(0x129e33,3,8),(0x12a03a,3,9),(0x129dda,3,10),(0x129785,3,11),(0x129a45,3,12),(0x4c15909b,3,24),(0x229f9a9f,3,29),(0x68dda63,3,33),(0x55778085,3,47),(0x94ea9,4,4),(0x129ed6,4,5),(0x12983c,4,6),(0x12972b,4,7),(0x12974a,4,8),(0x129ba1,4,9),(0x12971e,4,10),(0x129937,4,11),(0x129dd7,4,12),(0x3809608f,4,50),(0x94d9a,5,5),(0x129c3e,5,6),(0x129a3e,5,7),(0x129dc0,5,8),(0x12a01c,5,9),(0x129b12,5,10),(0x129753,5,11),(0x129b76,5,12),(0x94ee2,6,6),(0x129ba7,6,7),(0x129b8c,6,8),(0x129d17,6,9),(0x129d4c,6,10),(0x129ee5,6,11),(0x129a29,6,12),(0xc514058c,6,52),(0x95113,7,7),(0x129be3,7,8),(0x12947f,7,9),(0x129a5e,7,10),(0x12a108,7,11),(0x129efc,7,12),(0x8a052a72,7,50),(0x94d58,8,8),(0x1298e1,8,9),(0x129eec,8,10),(0x12a159,8,11),(0x1299a5,8,12),(0x9515e,9,9),(0x129d1c,9,10),(0x129988,9,11),(0x1299f9,9,12),(0x952c9,10,10),(0x129f43,10,11),(0x129316,10,12),(0x3032b22a,10,31),(0x94e03,11,11),(0x129ac6,11,12),(0x951e7,12,12),(0x16fece0,13,31),(0x11fd7eb2,13,36),(0xad52272,13,40),(0x1161e8a,13,43),(0x14c74051,13,45),(0x188a342e,14,48),(0x3efcbe8,15,50),(0x437e2cc,16,32),(0x418f73,17,43),(0x528813,18,43),(0x1263fb54,18,47),(0x5ef8e08,18,48),(0xd3081,19,43),(0x2222def,20,32),(0x9aac38,23,35),(0x309d27,23,43),(0x625857a,23,49),(0xc3ccc37,23,52),(0xcc9a614,24,25),(0x10474494,24,35),(0x33528404,24,36),(0x48e7c2,24,39),(0xfb9539,24,43),(0x1d11a9f9,24,46),(0xc38683b,24,47),(0x252f2a5,24,49),(0x15f48390,24,50),(0x10dfa01,25,48),(0x14c4072b,29,46),(0x1240dc0c,31,47),(0x397846f,31,52),(0x4b3df855,32,36),(0x16a63e9a,32,48),(0x2193606,32,49),(0x7411ad2,32,52),(0x15b0471,33,46),(0x24d73201,34,50),(0x19c696,35,45),(0x1db84ad,35,48),(0x4647566b,35,49),(0x71b8c2,36,38),(0x305e839,36,43),(0x2694ae,39,43),(0x409d8712,40,44),(0x486568d3,40,46),(0x4d10182a,40,48),(0x271674c,43,46),(0xcb33eb,43,48),(0x30445f8,43,49),(0x4ed14a9,43,52),(0x2209fed,43,53),(0x18e876e4,44,50),(0x183820c6,45,46),(0x54cb7861,45,47),(0x2ced0b,45,48),(0x3b75bbe4,46,47),(0x220dfa51,46,50),(0x2eb2fd3d,46,53),(0x48eb852,47,53),(0xcacd58c,48,53),(0x66d47dfe,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2e156a,![1,1,-1,1,3,-1,-4,2,1,-1,1,1,-4]),(0x151b6b,![28,6,-11,-12,20,9,-25,7,-19,-23,-39,-5,40]),(0x30b5cd7,![1,0,0,-3,-1,1,2,0,-1,-1,0,-2,4]),(0x1ba3ba,![8,-3,3,-34,-7,13,24,-1,-9,-9,-4,-22,40]),(0xe6079,![2,-20,17,18,-17,32,-18,-13,-40,-19,-6,36,16]),(0xc9d06,![11,5,-3,-17,-23,-19,1,39,15,-40,11,30,-1]),(0x3dcc3,![21,6,-7,8,10,-3,-18,-13,14,-1,24,-4,-40]),(0x6bf0d,![39,24,-22,-1,11,-19,11,16,14,-5,-40,-25,5])]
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
theorem conclusion : AffineWireTree.Solves t2514 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2514

namespace W113Vega13.C04.N2515
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2515
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2515.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,88164,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13402012802]⟩,⟨2,0x23474,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13402012e020904]⟩,⟨2,86063,0x1110010200110,[.raw 2 0x15f7fd7 14 0x13301310130012f012c0a012802]⟩,⟨2,0x4262f,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x3b12f,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012f012e012d022c08]⟩,⟨2,31386,0x1001010201110,[.raw 2 0x1f77f57 14 0x1310203040130012f012d022c08]⟩,⟨2,51052,0x110101211001,[.raw 2 0x35ddd7d 12 0x12f012e012d022c08013102]⟩,⟨2,37925,0x1010110200100,[.raw 2 0x1dd7fdf 27 0x13502192e142c012b1e23061d021c081a02160812020d1e032817]⟩,⟨2,47025,0x101001211011,[.raw 2 0x377dd75 27 0x192e142c012b1e23061d021c081a02160812020d1e032817013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2515.length) := [(410,0,0),(3167,0,1),(2749,0,2),(2651,0,3),(3492,0,4),(1273,0,5),(2521,0,6),(3388,0,7),(2981,0,8),(3406,0,9),(2993,0,10),(3363,0,11),(2441,0,12),(0x163bdf,0,53),(927,1,1),(1792,1,2),(2900,1,3),(2937,1,4),(3218,1,5),(2882,1,6),(2673,1,7),(2674,1,8),(2881,1,9),(2742,1,10),(3212,1,11),(2962,1,12),(957,2,2),(2894,2,3),(2892,2,4),(2782,2,5),(3099,2,6),(3037,2,7),(3051,2,8),(3009,2,9),(3140,2,10),(2849,2,11),(2882,2,12),(1316,3,3),(2629,3,4),(2632,3,5),(2631,3,6),(2641,3,7),(2645,3,8),(2615,3,9),(2610,3,10),(2615,3,11),(2624,3,12),(0x2c03c,3,13),(0xaa241,3,14),(0x4b2bd4,3,24),(0x7f3c4,3,28),(0x1bcf9b,3,35),(0x30681a,3,44),(0x324c29,3,52),(1196,4,4),(3461,4,5),(2351,4,6),(2012,4,7),(2200,4,8),(2236,4,9),(2142,4,10),(2834,4,11),(0x24b795,4,12),(21289,4,49),(679,5,5),(2495,5,6),(3235,5,7),(3043,5,8),(3429,5,9),(2716,5,10),(3000,5,11),(2616,5,12),(1314,6,6),(2775,6,7),(2972,6,8),(2569,6,9),(3079,6,10),(2439,6,11),(2154,6,12),(0x5579f,6,52),(1228,7,7),(2587,7,8),(2158,7,9),(2825,7,10),(2205,7,11),(2507,7,12),(0x3fcd5,7,44),(0xe2344,7,53),(1252,8,8),(2197,8,9),(2793,8,10),(2146,8,11),(2792,8,12),(1067,9,9),(2347,9,10),(2631,9,11),(2649,9,12),(1294,10,10),(1747,10,11),(2912,10,12),(0xdca1e,10,51),(1129,11,11),(3460,11,12),(828,12,12),(0x1a407,12,43),(0xae3db,12,45),(24204,13,51),(0x33670,14,46),(24478,14,51),(13480,15,43),(0x42119,15,50),(46453,16,43),(16662,17,43),(39939,22,25),(58171,22,45),(0x285a1,22,46),(31372,22,48),(0x22418,23,50),(0x81294,24,25),(0x248d7a,24,34),(0x51b4a,24,36),(57917,24,43),(0x4a57e,24,44),(0xe80c1,24,46),(0xf0679,24,50),(0x1c7622,24,53),(44153,25,25),(31096,25,43),(0x222ad,25,45),(0x28d9d,25,52),(0x65982,26,50),(0x7a281,28,46),(9326,31,43),(0x516c9,31,44),(0x26793,31,50),(7037,31,52),(0x4a2ef,32,46),(44650,32,48),(0x66bea,32,53),(39969,33,44),(0x106f1b,34,35),(0x19d8dc,35,36),(0x1810bc,35,46),(0x102bd4,35,49),(0x209a69,35,50),(0x128e8c,35,51),(0x2177d5,35,53),(0x237e85,36,44),(0x534ad,40,46),(1181,43,43),(15595,43,45),(72886,43,46),(1208,43,48),(68022,43,51),(42596,43,53),(0x50b26,44,45),(0x57a60,44,51),(0xdf2f9,44,53),(0x5eb8f,45,46),(0x4e013,45,48),(0x12695b,45,50),(0x269716,46,50),(0xf092f,50,51),(0x36b9e,50,52),(0x1bbb43,50,53),(0xfd0b9,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1b483,![0,1,0,0,0,0,2,1,-1,-1,-2,-3,4]),(914,![24,-8,4,0,-19,40,1,-18,-23,-27,7,4,-1]),(971,![3,13,-13,0,27,7,-15,-16,-28,9,-40,27,26]),(317,![1,8,0,0,16,-10,-2,6,0,14,10,-40,34]),(63,![40,-4,2,0,-17,24,1,-14,-2,-12,-12,-19,4]),(1775,![3,5,-3,0,11,3,10,-2,-21,0,-31,-8,40])]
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
theorem conclusion : AffineWireTree.Solves t2515 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2515

namespace W113Vega13.C04.N2519
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2519
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2519.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,44823,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x37359,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,95896,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x1b470,0x110101010021,[.raw 2 0x35dddfd 18 0x1370136012d022c02240a01340133013106]⟩,⟨2,30837,0x110101011021,[.raw 2 0x35ddd7d 12 0x135012f012c022408013102]⟩,⟨2,0x2bdc6,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13302013402]⟩,⟨2,89870,0x1210010001111,[.raw 2 0x1df7f55 8 0x133020130020904]⟩,⟨2,33820,0x1110010001121,[.raw 2 0x15f7f5d 11 0x133021934012b01291907]⟩,⟨2,45487,0x110101011201,[.raw 2 0x35ddd7d 10 0x137012d012c06013102]⟩,⟨2,20596,0x110101211001,[.raw 2 0x35ddd7d 14 0x1330130012f012c01280a013102]⟩,⟨2,23273,0x111001010021,[.raw 2 0x357ddfd 18 0x1370136012d022c08013401330131022408]⟩,⟨2,62229,0x1011010200111,[.raw 2 0x1d77fd5 12 0x131012f012d022c08012e02]⟩,⟨2,35651,0x1211010001111,[.raw 2 0x1d77f55 8 0x133020904013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2519.length) := [(6142,0,0),(13610,0,1),(10621,0,2),(10837,0,3),(13553,0,4),(10182,0,5),(10998,0,6),(12703,0,7),(13033,0,8),(11198,0,9),(11919,0,10),(10814,0,11),(11947,0,12),(0xe465cd,0,36),(0x39f767,0,50),(0xb3fc3,0,51),(0x8b59e,0,54),(6367,1,1),(10181,1,2),(11083,1,3),(13337,1,4),(11328,1,5),(10482,1,6),(12597,1,7),(13376,1,8),(11453,1,9),(13031,1,10),(10990,1,11),(11557,1,12),(6656,2,2),(13186,2,3),(10455,2,4),(12896,2,5),(13500,2,6),(11542,2,7),(10785,2,8),(12666,2,9),(11194,2,10),(13120,2,11),(12986,2,12),(6275,3,3),(10909,3,4),(12387,3,5),(13138,3,6),(11620,3,7),(10955,3,8),(12425,3,9),(11262,3,10),(12444,3,11),(12532,3,12),(0x3c0e7e,3,47),(6692,4,4),(11274,4,5),(10298,4,6),(12193,4,7),(13205,4,8),(11409,4,9),(12964,4,10),(10870,4,11),(10791,4,12),(6202,5,5),(13029,5,6),(11694,5,7),(10687,5,8),(11642,5,9),(10103,5,10),(12875,5,11),(13466,5,12),(6628,6,6),(11256,6,7),(10635,6,8),(13078,6,9),(11651,6,10),(12824,6,11),(12138,6,12),(5942,7,7),(12710,7,8),(11641,7,9),(12880,7,10),(11788,7,11),(10434,7,12),(0x1fe3f6,7,36),(0x18e959,7,50),(6736,8,8),(11472,8,9),(12993,8,10),(10557,8,11),(10992,8,12),(6073,9,9),(11684,9,10),(12576,9,11),(11963,9,12),(6098,10,10),(10831,10,11),(11954,10,12),(6053,11,11),(13414,11,12),(5200,12,12),(0x202328,12,51),(0x2eff5,13,36),(0x2c75c,13,45),(0x19958,14,22),(0x7d195,14,35),(0xcc0e7,14,36),(3822,14,43),(0x35f53,14,45),(0x3c24a,14,51),(0xf1d4f,14,52),(0x2f3ba,14,54),(60007,22,24),(27016,22,48),(0x89fa5,22,51),(0x52513,23,51),(0x68485,24,35),(0x1877cd,24,36),(24666,24,43),(0x199f3,24,45),(58860,24,47),(0x317e6,24,50),(23024,24,51),(0xf36a8,24,52),(0x3ebb6,25,45),(0x449a4,25,54),(60501,26,51),(8099,29,43),(0x71a59,29,44),(0x43c38,31,47),(0x46634,34,44),(0x38e4e9,34,48),(0x25d055,34,55),(0x379e4d,35,36),(0x118bd7,35,47),(35809,35,54),(36551,36,43),(0x2a546b,36,44),(0x4c9d0a,36,47),(0x19d936,36,55),(64548,37,43),(49337,38,45),(5886,38,47),(17257,39,48),(4772,39,55),(1999,42,43),(22192,43,47),(0x26f04,43,48),(52419,43,50),(0x217fa,43,51),(31943,43,55),(0x1049ab,45,48),(0x21a40,45,50),(0x185594,45,51),(0x2f693b,45,54),(0x2b72c,46,47),(0xdd0e6,47,49),(0x1557dc,47,52),(0x3374c7,48,50),(0x226272,48,52),(0x61792,48,54),(11733,50,53),(0x193732,50,55),(0xcc8a1,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(899,![7,8,-10,21,-5,15,-28,-18,4,10,11,18,-40]),(60416,![4,-1,1,-3,-2,3,0,1,1,-1,2,-2,-1]),(176,![9,5,-13,-11,8,40,-30,-10,-21,-16,-29,3,27]),(3183,![17,-40,-29,23,13,5,6,9,11,-2,16,18,19]),(524,![34,37,-40,-27,39,-29,-38,17,38,-16,24,-30,-20]),(890,![24,-5,7,3,-12,24,-7,-20,0,2,24,13,-40]),(577,![32,7,-10,6,24,-30,18,-40,-34,35,4,1,12]),(864,![22,-12,-4,-3,-6,40,-29,9,-13,23,4,-34,33])]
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
theorem conclusion : AffineWireTree.Solves t2519 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2519

namespace W113Vega13.C04.N2520
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2520
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2520.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1cdf2,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x23e10,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x2c819,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x46caa,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13302013402]⟩,⟨2,71210,0x110101011021,[.raw 2 0x35ddd7d 12 0x135012f012c022408013102]⟩,⟨2,13640,0x110101211001,[.raw 2 0x35ddd7d 14 0x1330130012f012c01280a013102]⟩,⟨2,62728,0x1001010200110,[.raw 2 0x1f77fd7 14 0x1310201330130012f012c01280a]⟩,⟨2,95513,0x1001010200111,[.raw 2 0x1f77fd5 31 0x2ac3701962d062b012a02ac233c1b0a1a3c183c0e03db13012f012e012c06]⟩,⟨2,19432,0x1011010200111,[.raw 2 0x1d77fd5 29 0x1937322f192d462c012b3c22021b0a1802160c150a0e020d5519012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2520.length) := [(4626,0,0),(9133,0,1),(9370,0,2),(9259,0,3),(8979,0,4),(9462,0,5),(9482,0,6),(9311,0,7),(9320,0,8),(9195,0,9),(9065,0,10),(9458,0,11),(9579,0,12),(0x483123,0,51),(4516,1,1),(9372,1,2),(9603,1,3),(8969,1,4),(9726,1,5),(9597,1,6),(8683,1,7),(9054,1,8),(9301,1,9),(9052,1,10),(9629,1,11),(9337,1,12),(4552,2,2),(9129,2,3),(9810,2,4),(9200,2,5),(8978,2,6),(9492,2,7),(9536,2,8),(9104,2,9),(9372,2,10),(9135,2,11),(8994,2,12),(4794,3,3),(9687,3,4),(9041,3,5),(8957,3,6),(9287,3,7),(9216,3,8),(9618,3,9),(9529,3,10),(9160,3,11),(9035,3,12),(0xc851a,3,14),(0x113ac7,3,24),(0x11f57b,3,47),(3942,4,4),(9791,4,5),(10329,4,6),(8658,4,7),(8815,4,8),(9664,4,9),(8921,4,10),(9650,4,11),(10174,4,12),(4162,5,5),(8998,5,6),(10286,5,7),(10251,5,8),(9505,5,9),(9710,5,10),(8315,5,11),(9250,5,12),(4285,6,6),(9741,6,7),(9293,6,8),(9110,6,9),(9547,6,10),(9140,6,11),(8881,6,12),(4329,7,7),(8796,7,8),(8784,7,9),(8933,7,10),(10226,7,11),(9406,7,12),(0x2c0de3,7,47),(0x19e6ce,7,54),(0x77063,7,55),(4483,8,8),(8549,8,9),(8953,8,10),(10258,8,11),(8912,8,12),(4739,9,9),(9220,9,10),(9751,9,11),(9190,9,12),(4444,10,10),(9833,10,11),(9611,10,12),(0x10041e,10,51),(4114,11,11),(9326,11,12),(82344,11,43),(4525,12,12),(0x33f1a,12,43),(0x25f3bd,12,45),(0x1def5,13,36),(13265,13,43),(0x87567,13,50),(0xe0d87,13,55),(0x5fc62,14,35),(77651,14,36),(23355,14,43),(0x2957c,14,50),(0xc88a3,14,52),(0x51f5f,14,55),(24635,15,43),(25314,16,43),(71226,22,48),(0x2515b,22,51),(79359,23,24),(0x9ae8d,23,51),(0x1916e0,24,35),(0x22850c,24,36),(0x41174,24,47),(0x55505,24,50),(0xbe887,24,52),(3029,25,43),(0x213ac,27,51),(42364,29,31),(51347,29,35),(7050,29,50),(0x67a5e,31,47),(76185,31,48),(95479,31,51),(0x2f995,31,54),(0xf17a7,32,36),(2641,32,39),(0xf141a,32,50),(0xaef49,35,36),(22848,35,42),(51840,35,43),(0x2eebe1,35,47),(0xa470a,35,50),(0x8d914,35,54),(0x9d354,35,55),(26357,36,43),(0x7101ca,36,44),(0x701acf,36,45),(0xf5c5a,36,47),(0x1de566,36,51),(27709,38,47),(19830,39,45),(17874,42,48),(2326,43,43),(23862,43,48),(20578,43,49),(35811,43,51),(83699,44,44),(0x776cc,44,51),(0x922a9,45,50),(0x1e9ed1,45,54),(0xb68c8,45,55),(0x13554d,46,47),(0x90e31,47,49),(0xc58e4,48,50),(0x167d02,48,52),(0x10a2a5,50,51),(0x4c02b,50,53),(0xf6b2b,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(297,![9,13,-15,-10,40,-15,-29,17,4,-4,13,-10,-21]),(423,![7,-11,14,-40,9,-9,18,26,2,-12,0,-28,40]),(431,![34,-9,11,-22,-25,24,11,-4,13,-17,40,-8,-37]),(66489,![1,2,-2,1,2,-1,-4,0,1,1,2,1,-4]),(0x1b673,![0,1,0,-1,0,-3,0,3,3,2,1,-4,1]),(854,![3,9,1,-6,3,-34,5,29,31,17,13,-40,13]),(123,![21,-11,9,-26,-25,19,3,18,38,-40,5,5,-25])]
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
theorem conclusion : AffineWireTree.Solves t2520 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2520

namespace W113Vega13.C04.N2522
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2522
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2522.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,17832,0x1010110121100,[.raw 2 0x1dd775f 8 0x12f020704013702]⟩,⟨2,51994,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x21505,0x101001020011,[.raw 2 0x377dff5 8 0x13702012f020704]⟩,⟨2,54873,0x101001010021,[.raw 2 0x377ddfd 16 0x13702013401330131012f012c02240c]⟩,⟨2,70903,0x1210010001111,[.raw 2 0x1df7f55 8 0x133020130020904]⟩,⟨2,0x37e0a,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13302013402]⟩,⟨2,0x29f77,0x110101011201,[.raw 2 0x35ddd7d 10 0x1370136012f06013102]⟩,⟨2,0x25527,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,26776,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,87022,0x1001010101120,[.raw 2 0x1f7775f 16 0x13401330131060137012f012c022408]⟩,⟨2,505,0x1011010201110,[.raw 2 0x1d77f57 18 0x13401330131012f012c0a0130012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2522.length) := [(10981,0,0),(22392,0,1),(22446,0,2),(21941,0,3),(21155,0,4),(23394,0,5),(22488,0,6),(22185,0,7),(22799,0,8),(22583,0,9),(22870,0,10),(22639,0,11),(22571,0,12),(11658,1,1),(22684,1,2),(21979,1,3),(21833,1,4),(22112,1,5),(22300,1,6),(22031,1,7),(22079,1,8),(22057,1,9),(22214,1,10),(22213,1,11),(21987,1,12),(11353,2,2),(22317,2,3),(22952,2,4),(21604,2,5),(22113,2,6),(22111,2,7),(21770,2,8),(21931,2,9),(21866,2,10),(22016,2,11),(21971,2,12),(11313,3,3),(22837,3,4),(21806,3,5),(22292,3,6),(22878,3,7),(22286,3,8),(22284,3,9),(22033,3,10),(22149,3,11),(22460,3,12),(8242,3,39),(0x1935c5,3,48),(0x5f382,3,54),(11121,4,4),(22501,4,5),(22396,4,6),(22145,4,7),(22444,4,8),(22686,4,9),(22653,4,10),(22579,4,11),(22257,4,12),(0x180611,4,50),(11334,5,5),(22072,5,6),(22599,5,7),(22465,5,8),(22051,5,9),(22204,5,10),(22046,5,11),(22587,5,12),(11255,6,6),(22326,6,7),(22217,6,8),(22404,6,9),(22186,6,10),(22345,6,11),(22312,6,12),(10970,7,7),(22339,7,8),(22600,7,9),(22589,7,10),(22599,7,11),(22256,7,12),(0x1a78ff,7,50),(11199,8,8),(22339,8,9),(22379,8,10),(22313,8,11),(22383,8,12),(11143,9,9),(22179,9,10),(22305,9,11),(22390,9,12),(11094,10,10),(22169,10,11),(22371,10,12),(0x3c0252,10,54),(11111,11,11),(22351,11,12),(80316,11,43),(11280,12,12),(60457,12,43),(0xcb9bb,13,45),(28086,14,25),(0x418c3,14,35),(0x166682,14,36),(5393,14,43),(0xada1e,14,52),(0x30356,16,48),(0x39da4,16,51),(37645,17,51),(0x1b960,18,47),(11364,18,48),(55207,21,51),(0x451a1,22,24),(0x700f7,22,51),(0x1ad98,24,35),(0x112da9,24,36),(16264,24,43),(78378,24,46),(69840,24,48),(59586,24,50),(0xe3af6,24,52),(0x3a915,25,51),(0x33a44,29,35),(0xac5e9,29,36),(19951,29,43),(0xca11c,29,44),(15412,30,48),(66821,30,51),(0x2cedb,31,51),(0x28494,32,48),(0x59ec6,33,48),(0x58f1e,34,34),(0xc568b,34,35),(65719,34,43),(65011,34,47),(0xcfe0c,34,48),(0xc42d2,34,52),(38607,35,42),(0xc504b,35,50),(0xac502,36,44),(0x169263,36,45),(0x2c228,36,54),(60352,36,55),(76,38,39),(1364,39,43),(34168,39,47),(9478,39,51),(5600,39,54),(1223,42,43),(3709,42,52),(909,43,43),(27126,43,48),(12564,43,50),(40832,43,51),(0x3f24b,44,44),(0x119df1,45,47),(0x1c69e5,45,48),(0x6ecb4,45,50),(0x1b9dc3,45,51),(0x2592c,46,48),(0x5f6cb,46,54),(0x185297,47,52),(0x5146f,47,54),(0x13987b,48,52),(0x48ad1,49,49),(143,50,54),(0x16e828,50,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(551,![13,-3,-5,-25,33,-26,-2,40,1,-19,-24,-19,11]),(713,![1,-4,8,-9,-20,6,32,-5,-14,4,-22,0,40]),(1162,![40,12,-16,-26,-11,19,-6,-11,3,-7,4,-3,-2]),(46104,![0,2,-1,1,4,1,-3,-4,-4,0,-3,1,2]),(729,![3,29,-2,-16,-2,-40,31,-12,-14,14,0,15,-28])]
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
theorem conclusion : AffineWireTree.Solves t2522 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2522

namespace W113Vega13.C04.N2523
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2523
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2523.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,40678,0x1210010001111,[.raw 2 0x1df7f55 8 0x133020130020904]⟩,⟨2,0x24d0a,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13302013402]⟩,⟨2,0x3d83e,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,26203,0x110101011021,[.raw 2 0x35ddd7d 12 0x135012f012c022408013102]⟩,⟨2,0x37e2c,0x1001010200110,[.raw 2 0x1f77fd7 14 0x1310201330130012f012c01280a]⟩,⟨2,0x1cada,0x1010110201100,[.raw 2 0x1dd7f5f 23 0x1370219353230192c012b012a6423141d141a0a126413]⟩,⟨2,29391,0x1110010001121,[.raw 2 0x15f7f5d 11 0x133021934012b01291907]⟩,⟨2,81089,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,73505,0x110101211001,[.raw 2 0x35ddd7d 14 0x1330130012f012c01280a013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2523.length) := [(5315,0,0),(9223,0,1),(7721,0,2),(7676,0,3),(8869,0,4),(7628,0,5),(8654,0,6),(8532,0,7),(9415,0,8),(8854,0,9),(9225,0,10),(7775,0,11),(7885,0,12),(4547,1,1),(8298,1,2),(8475,1,3),(8890,1,4),(8066,1,5),(8339,1,6),(8289,1,7),(8643,1,8),(8825,1,9),(8774,1,10),(8310,1,11),(8250,1,12),(4644,2,2),(8654,2,3),(8207,2,4),(8998,2,5),(8284,2,6),(8776,2,7),(8395,2,8),(8156,2,9),(8303,2,10),(8495,2,11),(8919,2,12),(4552,3,3),(8493,3,4),(8456,3,5),(9025,3,6),(8539,3,7),(8095,3,8),(8691,3,9),(8188,3,10),(9120,3,11),(8624,3,12),(0x82bc1,3,13),(0x81f51,3,14),(0x1a0e26,3,24),(4740,4,4),(8594,4,5),(7788,4,6),(8469,4,7),(8768,4,8),(8576,4,9),(8683,4,10),(8063,4,11),(9004,4,12),(4748,5,5),(8381,5,6),(8588,5,7),(7935,5,8),(8221,5,9),(7823,5,10),(8768,5,11),(9980,5,12),(5160,6,6),(7733,6,7),(7274,6,8),(9343,6,9),(8021,6,10),(10397,6,11),(7916,6,12),(4736,7,7),(10000,7,8),(8045,7,9),(9446,7,10),(7530,7,11),(7745,7,12),(5595,8,8),(7885,8,9),(10134,8,10),(6351,8,11),(7504,8,12),(4502,9,9),(8266,9,10),(9224,9,11),(8444,9,12),(0x139247,9,48),(4740,10,10),(7220,10,11),(7931,10,12),(5336,11,11),(9215,11,12),(4962,12,12),(90834,12,24),(0x91f12,12,35),(0x2a9e3d,12,45),(0x51ea0,12,51),(0x33629,13,36),(0x53e94,13,45),(0xa7717,13,55),(0x871f4,14,36),(20708,14,43),(0xa2f85,14,52),(0x4ffc7,14,53),(3431,15,43),(29057,16,43),(16115,17,43),(0x85ac1,18,35),(880,19,43),(0x1fefe,22,24),(0x729b9,22,51),(0x27967,23,51),(0x3c8fb,24,25),(0x11ff9d,24,34),(0xf6173,24,36),(30157,24,43),(0x4b7ca,24,46),(0xa5054,24,50),(0xb4be7,24,52),(0x3fa74,24,55),(21978,25,43),(95714,25,51),(0x3a746,28,48),(0x8880e,29,36),(1685,29,44),(0x1e06f,29,48),(0x28f08,29,51),(0x3db4d,29,53),(14333,31,43),(0x526e2,32,48),(0x1f8d4,32,50),(0x1197d7,32,55),(0xe8faf,34,45),(0x40cb2,34,50),(0x1151d6,34,53),(0x163ecf,34,54),(0x2d19d2,35,36),(0x11836c,35,45),(0x11bb47,35,50),(8538,36,43),(0x13df82,36,47),(251,43,43),(43813,43,45),(40582,43,48),(52620,43,51),(74952,44,44),(0x5bb79,44,45),(0xe193f,44,54),(0x1f2893,45,48),(0xd0835,45,50),(0x67882,45,51),(0x15e0f3,45,55),(0x24c79,46,47),(0x60233,47,52),(0x110d5b,47,53),(0x19e5d,48,48),(0x5d799,48,50),(0x15c4f6,48,53),(0x267fc,50,51),(0x12fcd1,50,53),(0x19e2cb,50,54),(0x2abf3,51,51),(0x56cc9,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(98796,![0,0,0,2,-1,0,-2,-1,2,1,2,1,-4]),(631,![3,-3,5,16,-8,5,-16,-9,18,5,24,9,-40]),(670,![40,-3,2,-35,-17,6,2,9,19,-14,10,-24,-2]),(7,![39,31,-26,-7,11,-40,25,-21,-14,30,-4,17,-18]),(398,![9,5,-4,3,-2,-27,-3,27,34,0,22,-21,-40]),(2899,![2,7,-6,-13,27,7,-10,1,-20,-1,-20,-8,40]),(244,![19,10,-7,-9,20,-6,-39,11,40,-8,26,-39,-4]),(732,![16,24,-19,-4,15,-40,11,-1,-3,27,-6,10,-10])]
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
theorem conclusion : AffineWireTree.Solves t2523 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2523

namespace W113Vega13.C04.N2524
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2524
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2524.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4abb3,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012f012e012d022c08]⟩,⟨2,6339,0x1110010200110,[.raw 2 0x15f7fd7 14 0x13301310130012f012c0a012802]⟩,⟨2,9987,0x1110010001121,[.raw 2 0x15f7f5d 11 0x133021934012b01291907]⟩,⟨2,22840,0x1210010001111,[.raw 2 0x1df7f55 8 0x133020130020904]⟩,⟨2,0x34d88,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13302013402]⟩,⟨2,0x47bbd,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,65849,0x110101211001,[.raw 2 0x35ddd7d 12 0x12f012e012d022c08013102]⟩,⟨2,78610,0x1010110201100,[.raw 2 0x1dd7f5f 27 0x1350203042d302d2c022b50230e1d041c121a02131012020d5a15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2524.length) := [(1313,0,0),(2626,0,1),(2547,0,2),(2629,0,3),(2733,0,4),(2484,0,5),(2786,0,6),(2719,0,7),(2676,0,8),(2647,0,9),(2739,0,10),(2585,0,11),(2626,0,12),(0x1f9f05,0,44),(0x21d7df,0,53),(1178,1,1),(3104,1,2),(1962,1,3),(1755,1,4),(3010,1,5),(2890,1,6),(2857,1,7),(3098,1,8),(2221,1,9),(3205,1,10),(2617,1,11),(2950,1,12),(1508,2,2),(2549,2,3),(2444,2,4),(2474,2,5),(2382,2,6),(2779,2,7),(2828,2,8),(2893,2,9),(2533,2,10),(3000,2,11),(2571,2,12),(959,3,3),(2239,3,4),(2640,3,5),(3194,3,6),(3116,3,7),(3128,3,8),(2286,3,9),(3237,3,10),(2042,3,11),(3344,3,12),(0x103fd3,3,13),(0x134e8a,3,14),(0x38bcb1,3,24),(1105,4,4),(3060,4,5),(3134,4,6),(2836,4,7),(3065,4,8),(2190,4,9),(3346,4,10),(2334,4,11),(2953,4,12),(0x10e744,4,53),(889,5,5),(2445,5,6),(3036,5,7),(2978,5,8),(3173,5,9),(2523,5,10),(2601,5,11),(2503,5,12),(1109,6,6),(2476,6,7),(2646,6,8),(3075,6,9),(2543,6,10),(3025,6,11),(1999,6,12),(1068,7,7),(2166,7,8),(2529,7,9),(2392,7,10),(2768,7,11),(2337,7,12),(0xfaac8,7,50),(0xa5fd3,7,53),(879,8,8),(2583,8,9),(1920,8,10),(2672,8,11),(2825,8,12),(983,9,9),(2953,9,10),(2225,9,11),(2988,9,12),(0xa4b4a,9,48),(906,10,10),(2792,10,11),(2761,10,12),(1003,11,11),(3199,11,12),(684,12,12),(0x39c34,12,43),(0x162b75,12,45),(0xe6ee7,12,48),(47969,13,18),(0x47161,13,36),(0x40f7e,13,46),(66615,13,51),(5890,14,25),(31198,14,36),(0x76652,14,46),(0x5614d,14,52),(32151,15,43),(0x32e19,18,35),(3626,18,48),(4105,21,43),(0x9a554,21,51),(73142,22,48),(0x3e6b3,22,51),(0x74d74,24,25),(0x22237f,24,34),(0x29ad1,24,36),(47513,24,43),(0x62e3c,24,44),(0xc524b,24,46),(0x6df26,24,49),(0x1a2192,24,50),(0xd310e,24,52),(0x1d2236,24,53),(9440,25,43),(13437,25,45),(97092,26,51),(2115,29,44),(7485,30,43),(5238,31,43),(15062,31,50),(0xad183,32,36),(0x30b8d,32,50),(0xd4a5c,32,52),(0x43006,32,53),(0x72f0c,33,51),(0x239326,34,45),(49556,34,50),(0x25c00a,35,46),(0x90d9c,35,48),(0xffd99,35,49),(0x265556,35,50),(0x30f25e,35,53),(0x229a3,36,43),(0x330c23,36,44),(0x765b9,40,53),(43,42,43),(44500,43,45),(35117,43,48),(0x1e37a,43,49),(16706,43,53),(0xc0236,44,45),(0x110973,44,53),(0x16de02,45,46),(0x12f56b,45,48),(0x1e028d,45,50),(0xa80dc,45,51),(0x1092a5,46,50),(0x2590e,47,48),(0x93b7b,47,51),(0x5fa48,48,50),(0x4bd59,50,51),(0x1682c6,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(314,![5,1,-1,9,-3,-3,-26,-7,21,11,21,14,-40]),(316,![0,7,-6,-23,3,-40,-3,27,28,14,-1,-11,9]),(690,![3,-1,1,-2,6,9,8,-8,-21,1,-21,-11,40]),(543,![3,23,-16,40,37,-10,-21,-10,-20,30,-33,28,-19]),(5339,![16,8,-4,-10,18,2,-4,4,-16,9,-18,-27,40]),(462,![14,-10,6,9,-8,40,1,-24,-19,-24,-7,3,0]),(467,![18,-11,6,-40,-31,2,24,9,20,-24,38,-37,5])]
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
theorem conclusion : AffineWireTree.Solves t2524 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2524

namespace W113Vega13.C04.N2527
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2527.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x21937,0x110101010021,[.raw 2 0x35dddfd 14 0x134012f012c0224080131020304]⟩,⟨2,47578,0x110101011021,[.raw 2 0x35ddd7d 14 0x134012f012c022402030a013102]⟩,⟨2,15345,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x329db,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,59148,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,51985,0x1110012000111,[.raw 2 0x15f7fd5 12 0x13501320131060133020304]⟩,⟨2,58777,0x1110012001111,[.raw 2 0x15f7f55 12 0x13501320131020308013302]⟩,⟨2,60046,0x110012000111,[.raw 2 0x35f7fd5 12 0x13502013301320131020308]⟩,⟨2,80456,0x1102111000,[.raw 2 0x3f5f57f 12 0x13302030401350132013106]⟩,⟨2,20793,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13301320131020308013502]⟩,⟨2,76679,0x101001020011,[.raw 2 0x377dff5 8 0x13402012f020704]⟩,⟨2,65646,0x101001010021,[.raw 2 0x377ddfd 14 0x134020131012f012c022402030a]⟩,⟨2,2528,0x100101211001,[.raw 2 0x37ddd7d 14 0x12e012d012c060131012f012c06]⟩,⟨2,33399,0x1110010201111,[.raw 2 0x15f7f55 14 0x13501320131022202030a013302]⟩,⟨2,11887,0x1011010200110,[.raw 2 0x1d77fd7 14 0x131012f012c06012e012d012c06]⟩,⟨2,70884,0x1011010201110,[.raw 2 0x1d77f57 16 0x131012f012c0203080130012d012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2527.length) := [(2032,0,0),(2434,0,1),(2333,0,2),(2553,0,3),(3247,0,4),(2119,0,5),(2887,0,6),(4176,0,7),(2938,0,8),(2746,0,9),(2245,0,10),(2951,0,11),(3354,0,12),(708,1,1),(3045,1,2),(3209,1,3),(3405,1,4),(2348,1,5),(3295,1,6),(4464,1,7),(3209,1,8),(2608,1,9),(2127,1,10),(3497,1,11),(3056,1,12),(1328,2,2),(3048,2,3),(2326,2,4),(3943,2,5),(2598,2,6),(1635,2,7),(2993,2,8),(3198,2,9),(4106,2,10),(2212,2,11),(3177,2,12),(1502,3,3),(2368,3,4),(2994,3,5),(3026,3,6),(2533,3,7),(2703,3,8),(2675,3,9),(2784,3,10),(2370,3,11),(3297,3,12),(0x6216c0,3,34),(10809,3,42),(58079,3,43),(0x457d6e,3,50),(0x65681,3,51),(1206,4,4),(3276,4,5),(3546,4,6),(1839,4,7),(2937,4,8),(3023,4,9),(2318,4,10),(1910,4,11),(3201,4,12),(1320,5,5),(2140,5,6),(3222,5,7),(2335,5,8),(2363,5,9),(2863,5,10),(3980,5,11),(2375,5,12),(1292,6,6),(2871,6,7),(2935,6,8),(3197,6,9),(2352,6,10),(2924,6,11),(2049,6,12),(869,7,7),(3166,7,8),(3477,7,9),(3741,7,10),(1009,7,11),(3384,7,12),(31182,7,43),(0x131074,7,50),(1343,8,8),(2708,8,9),(2179,8,10),(2886,8,11),(2809,8,12),(1235,9,9),(1896,9,10),(3138,9,11),(2883,9,12),(1912,10,10),(4286,10,11),(2721,10,12),(1224,11,11),(2333,11,12),(0x7499c,11,35),(60622,11,43),(0x50eb7,11,53),(1680,12,12),(3515,13,43),(0x70c13,13,45),(0x44b1f,14,36),(43260,14,43),(0x28894,14,44),(38373,14,50),(0x58c37,15,36),(0x68a5a,15,50),(20388,16,43),(0x3b684,16,45),(0x1b8fa,17,50),(0x9b357,18,35),(0x393b1,18,47),(0x2df9c,18,48),(92619,18,50),(0x1b794,22,48),(0x16c7b6,24,35),(0xf6b5a,24,36),(11575,24,47),(15021,24,48),(69267,24,50),(89158,26,50),(0xa2194,29,36),(0x6810d,29,48),(83377,29,51),(2098,30,43),(0xddd7a,32,36),(0x22f862,34,35),(0x41d8c,34,46),(65466,34,47),(0x15ec1c,34,53),(20690,35,42),(83451,35,43),(0xb80e8,35,50),(12508,36,38),(0x17ac65,36,45),(0x109f80,36,47),(0xcfa8a,36,48),(0xf76de,36,52),(0x1f99e,36,53),(153,38,43),(5058,39,45),(10372,43,44),(17524,43,46),(3710,43,53),(0x74ac7,44,44),(0x29874,44,50),(0x4b619,45,47),(0x58f2e,45,48),(0x1ee8f,45,49),(0x29d76,49,50),(0x158e37,50,52),(0xd8acb,50,53),(1207,51,51),(0x37f6c,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(376,![9,14,-16,-15,10,-6,0,2,-14,2,-25,-9,40]),(278,![8,29,-31,8,12,7,-17,-40,6,30,17,-22,-16]),(1172,![6,8,-10,-4,20,-22,-10,6,27,14,3,-6,-40]),(859,![36,-1,9,-18,-6,-14,-14,40,-3,-15,7,7,12]),(42405,![2,1,-1,-2,3,0,-1,-2,-1,1,-4,-1,2]),(1496,![23,6,-13,-24,32,0,-8,-19,-9,10,-40,-11,21]),(184,![7,17,-21,-10,-30,28,20,-40,8,8,17,-33,12]),(373,![20,20,-20,3,13,-27,12,16,12,12,-40,-31,12]),(2639,![0,4,-15,-12,7,-4,10,-11,9,9,-4,12,-40]),(2234,![22,22,-5,-11,-34,-28,7,36,0,0,40,7,-6])]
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
theorem conclusion : AffineWireTree.Solves t2527 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2527

namespace W113Vega13.C04.N2528
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2528.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2f690b605e368750b2,0x1002100111100,[.raw 2 0x1fdf55f 28 0x2933501962d0b2b06260a1d321c3c180a160a11320e03c215012c02]⟩,⟨2,0x8a4d6ef528f82ec04,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x38cc2a580c3887430,0x110101010021,[.raw 2 0x35dddfd 14 0x134012f012c0224080131020304]⟩,⟨2,0x1dc2b3ffd65d7f183c,0x112011000111,[.raw 2 0x35f5fd5 21 0x192d502c012b0c20021b021a0a180c0e3c11013502]⟩,⟨2,0x8d4d68261ccc3402e,0x110101011021,[.raw 2 0x35ddd7d 14 0x134012f012c022402030a013102]⟩,⟨2,0x9d525a86eabc89ce2,0x110211000110,[.raw 2 0x35f5fd7 17 0x192c012b0126322419090135012d012c06]⟩,⟨2,0xf0db7ff5b0fc936da,0x1001200111001,[.raw 2 0x1f7f57d 17 0x135012d012c06192c012b012632241909]⟩,⟨2,0x313e96bcc5b76564,0x1002100111000,[.raw 2 0x1fdf57f 21 0x13502192d502c012b0c20021b021a0a180c0e3c11]⟩,⟨2,0x1530e89d544ea3f656,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012f012e012d022c08]⟩,⟨2,0x268dc54aed67cc4e8,0x110101211001,[.raw 2 0x35ddd7d 12 0x12f012e012d022c08013102]⟩,⟨2,0x5e626b52dd4c0a9da,0x100101210000,[.raw 2 0x37dddff 25 0x13002012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x68ee4a2cdf93a85c0,0x100101210001,[.raw 2 0x37dddfd 16 0x130012d012c060131012f012c020308]⟩,⟨2,0xf07a451ee0b9ff6e,0x1001010200111,[.raw 2 0x1f77fd5 14 0x131012d012c06012f012e012c06]⟩,⟨2,0x2a0ff049c722076586,0x101001020011,[.raw 2 0x377dff5 8 0x13402012f020704]⟩,⟨2,0x5c561e5a4456795c0,0x1011010201111,[.raw 2 0x1d77f55 25 0x12a0329012703261e210a1f1e1a0192160a1202d413013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2528.length) := [(0x50e37cc7998c324940,3,13),(0xefea827bea2e91860,3,15),(0x603f165fcf68ae87e,3,38),(0x173f1ceeecdfe38e0,3,39),(0x9315ebeed29ed3c4e,3,43),(0x5289d342262fb2f466,3,53),(0x1a86606114cbc1e0fc,7,7),(0x2153a75890546af0dc,7,15),(0x76581e51caa340c48,7,26),(0x177af98cd96f241ce0,12,43),(0x75414186ec0a1c1798,13,35),(0x348d60a46001aca13e,13,50),(0x76c9802be0696db24,13,52),(0xc66f611a6dedcc72f4,14,35),(0x3e67d4c63901c7e9c,14,43),(0x237ffe647aff4f6bd8,14,48),(0x10f97ea89a2bdb56ea,14,50),(0xb6c65d6e602dd16c4,15,31),(0x27c4c2892839044c5c,15,45),(0x6a942a833ba2eb0d18,16,35),(0x2868f0bff12dd4212,16,43),(0x10d7eb78f7517113ea,16,50),(0x2b3bcbc80c2a6d7af0,17,35),(0xb880c745f0559e6c7c,18,35),(0x5b99874a1d4d8c228,18,43),(0x96a0718092781b0b6e,18,50),(0x1b079d70b681d2411a,22,45),(0x1623aca428b432fc6e,22,47),(0x2cc9e55d024cb3ecfa,22,51),(0xd0e9453929a4c26f8,23,34),(0x17e6823adac3010c6c,23,36),(0xdd7f10cf9f57e25570,23,53),(0x2b4411c3dda3960300,24,35),(0x6b5b4e6156217b3624,24,36),(0x11a362ed077d935236,24,47),(0x1450a129ed4621800,25,25),(0x85e8877eaaeb6a0a8,25,35),(0x6fe6710d3f6f37dd62,25,44),(0x27f2da55d7603fe7d8,25,52),(0x6fe8bda33d4320472c,26,36),(0x5a6a814b70f8e1e164,27,36),(0x475f87b2d3f523078,27,48),(0x515ae2f78db9a319ac,29,44),(0x18819d2d4085abb254,31,32),(0x7a37f499b669dbb824,31,36),(0x2846b6a8355e5ec3c,31,43),(0x24a55a369bfa9ad206,31,47),(0x271e1c5a7aac022d20,31,48),(0x810852002f51c5e48,32,32),(0x671c08ab7ecd58b514,32,36),(0x338bc51cfc59b8e6fa,32,48),(0x2375f3fd2b32b162cc,34,51),(0x68c2029fe016e4d4,35,38),(0x299e631186d06cf0,35,39),(0x1272e1346c1e13a432,36,38),(0x2b66cad8912f3bfa2c2,36,52),(0x61266df835bd9a3e,38,46),(0x4922daef183c6ff01,38,47),(0x454f15527af9b8aa9,38,53),(0xbc2b6300b7652ac7,39,50),(0x1614c1db5de926fa2,42,51),(0xa59c9600728fde2b,43,43),(0xb5bbf3b3391abcae5,43,44),(0xbd243cf5f91636cd0,43,46),(0x370c60fd586ad450d,43,49),(0x18ef22aa5a46d2efc7,43,53),(0x519a325668300965d9,45,45),(0x2df0ccb94c0dc8ef44,45,47),(0x1902bb9b0741620db7,46,50),(0xbc26c51edcdd52f8bf,46,53),(0x63575dcbc3542a4314,48,48),(0xc199b91eb4f220cd5,48,51),(0x3756efc5abbac8984,50,52),(0x1a1db472ac2ad2cc1c,51,51),(0x7e7ddfef84a9c4781e,51,53),(0x4929c81c27dba8e8be,52,52),(0xa00f35714f3f8fe14f,52,53)]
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
theorem conclusion : AffineWireTree.Solves t2528 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2528

namespace W113Vega13.C04.N2533
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2533
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2533.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1066bd3f,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x19cb7ea,0x110101011021,[.raw 2 0x35ddd7d 10 0x1350224020a06013102]⟩,⟨2,0x62a5387,0x1110210001111,[.raw 2 0x15f7f55 10 0x137012d012c06013302]⟩,⟨2,0x6111da2,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x9324f6,0x1010110201100,[.raw 2 0x1dd7f5f 23 0x1340219353230192c012b012a6423141d141a0a126413]⟩,⟨2,0x877e599,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360135012f06013102]⟩,⟨2,0xcd097ec,0x1112010001111,[.raw 2 0x15f7f55 6 0x13802013302]⟩,⟨2,0x17ccc4d,0x1101210000,[.raw 2 0x3f5ddff 12 0x133020137012d012c022308]⟩,⟨2,0x60374e6,0x101001210011,[.raw 2 0x377ddf5 23 0x19353230192c012b012a6423141d141a0a126413013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2533.length) := [(0xd8ec5,0,0),(0x1b1ba6,0,1),(0x1b1e57,0,2),(0x1b1bd5,0,3),(0x1b23d1,0,4),(0x1b1cf3,0,5),(0x1b1f61,0,6),(0x1b18e7,0,7),(0x1b1c47,0,8),(0x1b1bdd,0,9),(0x1b15fb,0,10),(0x1b15f8,0,11),(0x1b270d,0,12),(0xd8f82,1,1),(0x1b1d5d,1,2),(0x1b2029,1,3),(0x1b1ccf,1,4),(0x1b1aa4,1,5),(0x1b1bcf,1,6),(0x1b1ea9,1,7),(0x1b1dc2,1,8),(0x1b1bf3,1,9),(0x1b202d,1,10),(0x1b1dc8,1,11),(0x1b1bf9,1,12),(0xd8e19,2,2),(0x1b1860,2,3),(0x1b1c12,2,4),(0x1b1f77,2,5),(0x1b1e0c,2,6),(0x1b1c90,2,7),(0x1b1c46,2,8),(0x1b1cff,2,9),(0x1b1b08,2,10),(0x1b1f75,2,11),(0x1b1d76,2,12),(0xd8b9b,3,3),(0x1b1a78,3,4),(0x1b1ded,3,5),(0x1b1a67,3,6),(0x1b2302,3,7),(0x1b1ff1,3,8),(0x1b1ae5,3,9),(0x1b1f8a,3,10),(0x151a37a5,3,11),(0x1b1262,3,12),(0x7d421776,3,24),(0x1f28b074d,3,34),(0x121f7780f,3,50),(0xd1e68b6c,3,54),(0xcdedce9,3,56),(0xd8f5d,4,4),(0x1b1f89,4,5),(0x1b1aff,4,6),(0x1b1bf0,4,7),(0x1b1d34,4,8),(0x1b1efe,4,9),(0x1b1c78,4,10),(0x1b17e1,4,11),(0x1b1d36,4,12),(0xd8f47,5,5),(0x1b1f66,5,6),(0x1b18ed,5,7),(0x1b1b9f,5,8),(0x1b1cca,5,9),(0x1b18eb,5,10),(0x1b1afc,5,11),(0x1b23e6,5,12),(0xd8f3f,6,6),(0x1b1b3a,6,7),(0x1b1bca,6,8),(0x1b1f81,6,9),(0x1b1bce,6,10),(0x1b1c18,6,11),(0x1b1dde,6,12),(0xd90c6,7,7),(0x1b204e,7,8),(0x1b1ad9,7,9),(0x1b233c,7,10),(0x1b2079,7,11),(0x1b1552,7,12),(0xd8e6e,8,8),(0x1b1e40,8,9),(0x1b1efd,8,10),(0x1b1beb,8,11),(0x1b1bc9,8,12),(0xd8e1a,9,9),(0x1b1a76,9,10),(0x1b1c83,9,11),(0x1b1f77,9,12),(0xd9012,10,10),(0x1b22f3,10,11),(0x1b1808,10,12),(0xd92e6,11,11),(0x1b19ff,11,12),(0xee692c8,11,43),(0xd90fb,12,12),(0x255343e2,13,36),(0x3fcbe05a,13,45),(0x2b66face,13,52),(0x24cdfd44,13,53),(0xf0dc22,14,43),(0x5d6404f,15,34),(0x210936,15,43),(0xfdc1f7f,15,50),(0xfc1b3fa,15,52),(0x222deb19,15,53),(0xdf0997,16,43),(0x91a169,17,43),(0x579b0ed,18,35),(0x10e7663,18,43),(0x4af1411,18,48),(0x116731e,18,53),(0x9ef4012,19,53),(0x19cb6a6,20,48),(0x18c034cf,22,34),(0x7397d0c,22,48),(0x69e8281,24,34),(0xa5bd902,24,35),(0x767e55,24,43),(0x20008e0,24,46),(0xe14e583,24,50),(0x3ce2b444,24,52),(0x28561e5,26,34),(0x3495f33b,29,36),(0xce18c80,29,44),(0x54519e1,29,48),(0x1e0c6d7e,29,53),(0x1e31e9a,31,43),(0x5498bd12,34,34),(0x11506864a,34,35),(0x3d9921b2,34,45),(0x10185f75,34,46),(0x587bfc18,34,52),(0xb0d17054,34,54),(0x7e921d3f,34,56),(0x6befff0,35,43),(0x1575152f8,35,50),(0x605425fb,35,55),(0x123c377af,36,47),(0x185afb54,36,53),(0x2a60cb95,36,54),(0x1342b91,43,45),(0x56f21c9,43,52),(0x72cf8f,43,54),(0x3925954,43,56),(0x26fe89e3,44,44),(0x7ce5f7b6,44,54),(0x1734e0c0,44,56),(0x96a360a,45,45),(0x9a716e30,45,48),(0x29b4e50f,45,49),(0x390cb995,45,50),(0x3b483202,46,50),(0x56952d2d,48,51),(0x5ad3d6d,48,53),(0x1a615d8d,50,53),(0x94dda091,50,54),(0x264402e9,50,55),(0x745263d5,50,56),(0x2f823260,52,54),(0x9c7a9af,53,55),(0x754e5b6,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(70606,![16,6,-6,-29,8,5,4,-16,-8,11,-16,-15,40]),(0x1c98f,![12,9,-15,-13,35,-10,-10,10,10,-7,-15,-40,6]),(15465,![31,16,-18,-40,-18,22,-21,17,-12,16,2,13,-16]),(0xe6b3d40,![2,0,-1,-2,2,-1,0,0,1,1,-2,-4,2]),(0x48a7d2c,![1,1,-1,-2,-1,-2,-1,2,3,1,2,0,-4]),(0x3654d,![16,-15,16,10,-34,8,9,-18,9,13,29,5,-40]),(0x4f8c6,![26,-24,19,-18,3,22,23,-40,-8,11,-30,-33,25]),(0xf0e94,![10,7,-4,-10,23,15,-16,-2,-16,-10,-26,2,40]),(0x2a80c5,![1,5,-16,-40,8,3,3,-1,19,-16,-10,15,-21])]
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
theorem conclusion : AffineWireTree.Solves t2533 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2533

namespace W113Vega13.C04.N2534
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2534
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2534.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x13811a9c30f190bb4d08,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x9bae276273467f7c94,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x32c592b2aaae70d78e6,0x111012000011,[.raw 2 0x3577ff5 32 0x12c0201af38323501af3401fa32122b032601fa23141850173211140e02f717]⟩,⟨2,0x24f45e0014f803bb53a,0x1101210000,[.raw 2 0x3f5ddff 12 0x133020137012d012c022308]⟩,⟨2,0xac41d3ad1dd892d8d36,0x110101010021,[.raw 2 0x35dddfd 31 0x19638019632062b012902ac220a213c1f3c1d3c0d02c51301350134013106]⟩,⟨2,0x196defebef211f4c65c,0x1010110201100,[.raw 2 0x1dd7f5f 23 0x1340219353230192c012b012a6423141d141a0a126413]⟩,⟨2,0x5ff7cb8dc09a541fa26,0x1101210001,[.raw 2 0x3f5ddfd 12 0x133012d012c060137022304]⟩,⟨2,0x18347353c24e867f9ae,0x110101011201,[.raw 2 0x35ddd7d 10 0x1360135012f06013102]⟩,⟨2,0x199739c55d602e502a8,0x1001010101120,[.raw 2 0x1f7775f 31 0x1350134013106019638019632062b012902ac220a213c1f3c1d3c0d02c513]⟩,⟨2,0x6193fa727a173bb69c,0x101001021011,[.raw 2 0x377df75 32 0x135020196380196367d3401962f062b012901fa223c180a160a0f6e0d02ac17]⟩,⟨2,0x358943d18eead27b4ec,0x101001012011,[.raw 2 0x377ddf5 6 0x13502013402]⟩,⟨2,0x1d89a52cb423e9bd0f8,0x101001210011,[.raw 2 0x377ddf5 23 0x19353230192c012b012a6423141d141a0a126413013402]⟩,⟨2,0x5626ea92be3d7e6eb6c,0x1111012000111,[.raw 2 0x1577fd5 31 0x12a0329012703261e210a1f1e1a0a160a1201880e02d41501380135013406]⟩,⟨2,0x678987b1c91f6c82b70,0x1111010201111,[.raw 2 0x1577f55 15 0x1935012a0c160a0f0a0b1e0b013802]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2534.length) := [(0xf6efcebf4846cb704c,13,13),(0xc727b3841d32731790,13,36),(0x3a7de880caebfeb23d70,13,45),(0xa3b7959bb42d2cc8696,13,50),(0x7c282f763f684b4893a,13,55),(0x1c93eecebc636d50424,14,14),(0x28f08e0e159d1c833c20,14,49),(0x172e3fd559fa51a6938e,14,50),(0x426e9f1e051156ce7914,15,34),(0xbca8d99d6a6732cdb2,15,43),(0x469c4d449e937402b64,15,45),(0xba9a1e1365b892ea768,15,50),(0x1371cf6f2f054063e42a,15,55),(0x1f99a2bc8650f16a9010,16,34),(0x191ed41ab6c07a94bd6,16,43),(0x3b31128a4cbd6644efc,17,50),(0x261f2c7f3bf1e5b8f20,17,53),(0xcb485e5b874347b8a94,17,56),(0x2fbc436e212d7e313c0,18,24),(0x4801930eec7025524ba4,18,35),(0x9e1d6af58afbb39e32,18,38),(0x28724a08aa09f6e5e00,18,43),(0x1b16275646064bbece0e,18,45),(0x13d90ceac716dfbc0c18,18,47),(0x22a478ba865d5433719c,18,53),(0x2759fcece9799b937ba,19,45),(0x53aa47370d2aa084f6,21,43),(0x3e6ce47b5e2ca454ad0,22,24),(0x199be3ebcb9880bacd4,23,24),(0xbc1e162418f9362cd14,24,25),(0x4991e32f864e9ca8444,24,29),(0x94d7469ffb0de86e674,24,36),(0x6d558f4a0f04b723638,24,44),(0x5b66b426b4ae7e86cb2,24,49),(0x180db60fb0900b1c214,24,55),(0x1f4171e3d82533e8f530,24,56),(0x295418a427f0bfae1c,25,43),(0x8639f2b658e0bc164b8,25,45),(0x3ee9d436471f016909c,26,34),(0x1c7fdb77d3d5cbeacd92,26,50),(0x2679e4ec36108e3343c,27,53),(0x103d94d53ae029f5496a,28,52),(0x7fa36a4dd4d216bf732,28,54),(0x50ac33a8fc4c46ca2ffc,29,36),(0x338ad1d327a47e884642,29,44),(0x24a21c61188b9ef4b04c,29,53),(0x1219830cc5d903ec4930,29,54),(0x38b1715c758fd41a6b2,29,55),(0x2640b12bfb651d124c6c,29,56),(0x16621cf7e007c712a3e,31,53),(0x140319223bd6d6d73832,31,54),(0x6f32b6f3a581b67563c,32,52),(0x8830c5c633503f3fe78,32,55),(0x51bfcb2778e4d07a8b4,33,53),(0x3b964e6b5a132acfe86,35,43),(0x113415589a50d5eafd3,38,50),(0x82d621edc5660600b5,38,53),(0x33484168a30fe2a44c4,38,55),(0x4fff4de265d536230d7,38,56),(0x2b119215219a997457,39,53),(0x2d436df5eeaee71e862,41,53),(0x1ec805bc3c0f988c0eb,41,56),(0x241917b14d2bb1a536,43,43),(0x5c2eb82fcfcc383bbe,43,45),(0x860df4030815540bca,43,47),(0x14aeabe915eee7185ee,43,48),(0x11434e3db54b5c7327,43,50),(0x231d4c7a28f4d1f2f8,45,45),(0x64918e0ca8204664b884,45,47),(0x551f33cfed26f358b928,45,48),(0x3f403235a9b726d66f91,47,55),(0x24ffd40ced8f770b27ec,47,56),(0x409ba93d9e295db4df7e,48,50),(0x137cdb5f8e7f542740f7,48,56),(0x237ef95e08903c532ef,49,49),(0xd9519929032e6282952,51,56),(0x23ad4b4ae02212b70d88,53,55),(0xdb48243b1cdf0480065,54,55)]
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
theorem conclusion : AffineWireTree.Solves t2534 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2534

namespace W113Vega13.C04.N2535
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2535
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2535.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x25852,0x1010110201100,[.raw 2 0x1dd7f5f 30 0x134026e370284354b30062b062a06290196234622101c101a1e0f02cf17]⟩,⟨2,0x19945,0x110101011021,[.raw 2 0x35ddd7d 12 0x135012f012c022408013102]⟩,⟨2,2718,0x101001012011,[.raw 2 0x377ddf5 6 0x13502013402]⟩,⟨2,99777,0x101001010211,[.raw 2 0x377ddf5 32 0x6437323673350f30082b1a1d061a14181412240f2a0e040d140b01be1b013402]⟩,⟨2,34654,0x1000102111100,[.raw 2 0x1fdf55f 25 0x32374b3464321931322e072b02260a1914170a117d15012c02]⟩,⟨2,67320,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x27ac5,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x20196,0x111012000011,[.raw 2 0x3577ff5 25 0x12c0232374b3464321931322e072b02260a1914170a117d15]⟩,⟨2,16560,0x110101211001,[.raw 2 0x35ddd7d 32 0x553723345532552e232c0229782218210a20141f0a1c14160a0f01c31b013102]⟩,⟨2,9603,0x1001010100120,[.raw 2 0x1f777df 12 0x131020135012f012c022408]⟩,⟨2,2387,0x100101210001,[.raw 2 0x37dddfd 18 0x130012d012c06013501340131012f012c0a]⟩,⟨2,57504,0x100101210000,[.raw 2 0x37dddff 25 0x13002012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x1b0c1,0x1111010201110,[.raw 2 0x1577f57 18 0x13501340131012f012c020b0c0137022404]⟩,⟨2,7976,0x110112000110,[.raw 2 0x35d7fd7 21 0x192c012b012632241909013701350134013201310a]⟩,⟨2,38282,0x1110112001110,[.raw 2 0x15d7f57 23 0x193432321931192e022b0227141f0a18140d4b13013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2535.length) := [(7097,0,0),(14343,0,1),(14340,0,2),(14362,0,3),(14296,0,4),(14211,0,5),(14474,0,6),(14285,0,7),(14601,0,8),(14652,0,9),(14390,0,10),(14147,0,11),(14287,0,12),(85249,0,43),(7025,1,1),(14185,1,2),(14513,1,3),(14405,1,4),(14328,1,5),(14467,1,6),(14280,1,7),(14598,1,8),(14287,1,9),(14455,1,10),(14568,1,11),(14294,1,12),(7163,2,2),(14460,2,3),(14380,2,4),(14317,2,5),(14444,2,6),(14225,2,7),(14495,2,8),(14242,2,9),(14388,2,10),(14499,2,11),(14301,2,12),(7140,3,3),(14312,3,4),(14414,3,5),(14269,3,6),(14371,3,7),(14219,3,8),(14218,3,9),(14334,3,10),(14317,3,11),(14227,3,12),(0x28d992,3,24),(0x5f1f2,3,29),(0x6163c9,3,34),(0x13ca9c,3,44),(0x599b00,3,50),(7159,4,4),(14305,4,5),(14380,4,6),(14343,4,7),(14365,4,8),(14514,4,9),(14312,4,10),(14237,4,11),(14435,4,12),(7116,5,5),(14443,5,6),(14349,5,7),(14638,5,8),(14613,5,9),(14431,5,10),(14130,5,11),(14212,5,12),(70952,5,43),(7105,6,6),(14426,6,7),(14073,6,8),(14192,6,9),(14238,6,10),(14377,6,11),(14463,6,12),(7161,7,7),(14492,7,8),(14535,7,9),(14409,7,10),(14264,7,11),(14284,7,12),(0x21e3dd,7,34),(0x44252,7,50),(6877,8,8),(13822,8,9),(14193,8,10),(14573,8,11),(14390,8,12),(7057,9,9),(14140,9,10),(14590,9,11),(14841,9,12),(0x10f2cfd,9,36),(0x4014f,9,52),(0x197fa2,9,53),(7192,10,10),(14405,10,11),(14203,10,12),(7029,11,11),(14130,11,12),(0x3e5f77,11,36),(0x16db06,11,52),(0x165e75,11,53),(7466,12,12),(0x215ac7,12,53),(0x5ee47,12,54),(0xf5f72,12,55),(0x520d1,13,45),(0x367d4,13,53),(25789,13,54),(0x72e61,14,53),(23438,15,18),(0x2be4a,15,50),(0x2a9c2,17,53),(35649,18,43),(0x39889,18,48),(0x1946e,18,53),(0x11437b,18,55),(33526,20,54),(8433,21,43),(42771,22,44),(9968,23,43),(0xb61fa,24,36),(0xb5190,24,44),(0x179800,24,55),(1558,25,43),(9388,26,43),(0x9cef5,29,53),(0x3f498,29,54),(45488,29,55),(23053,31,43),(13533,32,43),(0xa8c37,34,45),(0x1b60d4,34,46),(0x2599ac,34,49),(0x1899d7,34,50),(0x18377f,34,54),(73518,35,43),(0xf5c85,35,45),(0x3135a9,35,50),(8893,36,38),(82900,36,47),(0x4a55a5,36,50),(0x2c9377,36,55),(87601,43,48),(52000,43,54),(0x22f278,44,44),(0xca464,44,52),(0x37e1d4,44,55),(50165,45,50),(0x1d929e,46,50),(0x2e0ff,47,53),(0x6bbeb,48,48),(12254,50,53),(0x228a7d,50,54),(0x65fbf,50,55),(0x39e7d,51,54),(83346,51,55),(0x4fd85,52,54),(0x7340e,53,53),(0x4fa37,54,55),(0xd5bf7,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(750,![23,0,-1,-5,8,23,-16,12,-40,-37,-10,25,14]),(59763,![3,1,-1,-1,4,-4,-3,4,1,0,1,-4,-1]),(5993,![0,1,4,-9,5,-7,2,-4,-7,18,-13,-6,40])]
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
theorem conclusion : AffineWireTree.Solves t2535 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2535

namespace W113Vega13.C04.N2538
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2538
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2538.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x55d6ffef27246a2d88,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0xbf8fdb6e97de921c0,0x1000100111120,[.raw 2 0x1fdf55f 30 0x37362332232f232e232d072b02290a2406210e181417141001a019012c02]⟩,⟨2,0x192349457b9c837010,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x3f040630d7cfb4dec8,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x392b5681c81ace86b8,0x111012000011,[.raw 2 0x3577ff5 31 0x12c025a38053632342d335f322d3132300a2d032b012612191e1808176e1b]⟩,⟨2,0x2f3bd5c8d5375c28d8,0x1110012001111,[.raw 2 0x15f7f55 12 0x13801320131020708013302]⟩,⟨2,0x89b6b2f4bd6b49168,0x110101011021,[.raw 2 0x35ddd7d 10 0x1350224020a06013102]⟩,⟨2,0x9b64bc690a9663c60,0x110012001111,[.raw 2 0x35f7f55 12 0x13802070401330132013106]⟩,⟨2,0x338608de5850e43588,0x110101000121,[.raw 2 0x35ddfdd 10 0x1370224040136020704]⟩,⟨2,0x2ae8d8165d8b7f4bb8,0x101001210011,[.raw 2 0x377ddf5 28 0x3c3755355530012b012a0229322346220a1c141a0e1901aa17013402]⟩,⟨2,0x9b3d4886d58b89dd8,0x101001012011,[.raw 2 0x377ddf5 6 0x13502013402]⟩,⟨2,0x348fa4e1446d798f0,0x1102110000,[.raw 2 0x3f5f5ff 12 0x13302013801320131020708]⟩,⟨2,0x427cdf3bf563428a0,0x110101211001,[.raw 2 0x35ddd7d 12 0x12e012d012c020a08013102]⟩,⟨2,0x13ddc25c49e3f9e6c8,0x1110010201111,[.raw 2 0x15f7f55 14 0x13801320131022202070a013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2538.length) := [(0x1c530c46c3f8c08c138,11,56),(0x1c31f278bb95abbd410,12,14),(0xdd14c220760aee4bc0,13,36),(0x4370dfa51f68414e,13,43),(0x104b947c35fb5cc1080,13,45),(0x8dd5f8378470b9f608,13,50),(0x70e88096f70c8bff0,13,54),(0x7a031bf61d5ccbe04,14,43),(0x6a3b60b9b197bdbdf8,14,45),(0x32f417fff12605b238,14,50),(0x102b187f421e43ba38,14,53),(0xae322f5bc52e3de8e8,14,54),(0x75cbe8794c0e942ae8,14,56),(0x1176b5a4f5dd9c2bc80,15,34),(0xd0f202e150c9bce8c0,15,36),(0x64d43079d6dd61e878,15,50),(0x288e0a6dd4d1045ec8,15,52),(0x1c113896aae4adb160,15,54),(0x442ca10ef2dafee0f0,15,56),(0x4edb79ee2533ad2b0,16,43),(0xdc893c948551af20b8,16,45),(0xbda9c7453629b05e40,16,56),(0x1ee426b3bbe8912388,17,54),(0x9cd24b63394030f6,18,43),(0xb0bfd37c98a2667f00,18,45),(0xa0361f879f5f3568b8,18,48),(0xf65a0b25d42e7f34e0,18,51),(0x2b6346ef1880a28840,18,55),(0xd4dd065dc18d3943a0,18,56),(0x378639cf84c4a8eca,19,43),(0xe4234561f40e2a290,22,44),(0x6da416dcdd46bda578,22,45),(0x26cccbb2f8c0efbcf0,22,53),(0x5e0546620d674ea310,24,31),(0x67fb59619a9367c8d8,24,52),(0x55e5489f766ab7ed60,24,56),(0xf7feb94807eb6f0220,25,34),(0xd67eaa67af0328ab8,25,50),(0x59acafd8b7f50cfaf8,25,54),(0x443fffa4c729df0cf0,26,34),(0x11c2411c7aefbaac70,26,45),(0xfd53b6f87d6342ce80,26,54),(0x7cd3acdbe1347dc5a,28,43),(0x4a8ac2d11512dd9880,29,31),(0xf90670c2a7eacc1620,29,36),(0x7ce588994a3efa6d8,29,40),(0x90c1cab609c6420060,29,51),(0x1bd38ec804d9aa3bf0,29,53),(0x281763088174eadad0,29,56),(0x11bf9f36f57189720,32,34),(0xf8887ca79363a12650,32,52),(0x91ca23673f132ae070,33,34),(0x2edba8e3094b8957408,34,46),(0x1ba3e1c5f0a9af50428,34,48),(0x1580ea22a32504a400,35,43),(0x481182df7e6c789bdd8,35,50),(0x5a8018c28f142248a0,35,54),(0x2bd693058283320a0a0,36,47),(0x11f73b979ab7b963d70,36,55),(0x19d78c1c3980b297d0,38,54),(0x9b58dcf8a38c20ec,39,43),(0xaac9770e53299e02c,41,45),(0x32b15c6694b979b7,42,43),(0x2202ec7715d023e178,43,48),(0x117a7a0d0c1ddf48f0,43,53),(0x1b6041ba1e5087c4f,43,55),(0x1410a232b671c5e13c,43,56),(0x56de9fa3ceb8057a97c,44,44),(0x34f57b75d0745f2efe4,46,50),(0xf78075fb48d93ee8cc,46,55),(0xe8d73b83f0c4090508,48,48),(0x1dc2dff66829834274,48,50),(0x16cf7db9fa104707714,48,54),(0xdf3abf63ffe5ba98ac,48,55),(0x21b37aaccccdfe86c78,50,53),(0xaa5075a08b99104538,50,56),(0xd10c34387037cb1bcc,51,51),(0x1da7a15fe3db7abfcc,55,56)]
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
theorem conclusion : AffineWireTree.Solves t2538 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2538

namespace W113Vega13.C04.N2539
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2539
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2539.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x8a7b7a27bf65e6dd7da,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0xafa1c3d791c1e78a07a,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x28a1f9796e2268abf424,0x110201000111,[.raw 2 0x35fdfd5 12 0x13702240401380135013406]⟩,⟨2,0x254d905224b5976ab6cc,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x7a3d146de1a50c2f4e6,0x1010210101100,[.raw 2 0x1df775f 12 0x13402013801370135022408]⟩,⟨2,0x468682d633eb18b7b8a,0x1010110201100,[.raw 2 0x1dd7f5f 28 0x134023c3755355530012b012a0229322346220a1c141a0e1901aa17]⟩,⟨2,0xdf379f760538301e0ec,0x1001210111000,[.raw 2 0x1f7757f 12 0x13801350134060137022404]⟩,⟨2,0x18ce64780d5d1aa07b64,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012e012d012c020a08]⟩,⟨2,0x7012e68a37b6e850ae4,0x110101211001,[.raw 2 0x35ddd7d 12 0x12e012d012c020a08013102]⟩,⟨2,0x6261d086888dd4eb7ac,0x100101210000,[.raw 2 0x37dddff 25 0x13002012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x43005d80e957602ba8,0x100101211000,[.raw 2 0x37ddd7f 27 0x12e021938192d192c012b3222021d0c160c15020f0a0e280a5017]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2539.length) := [(0x3cd18dc11d43fa2973a0,0,22),(0x16d03519985060461fa58,7,34),(0x18876a970171fcf58c30,7,54),(0xe9e4f904d5e95b1607c8,12,35),(0x89596995850a1b2dba4,14,49),(0x10431887e07eecdd2626,14,50),(0x4b538474c09715be7cd8,14,54),(0x66f5e41a145f70f0f2,15,43),(0xf788571d2546a743348,15,50),(0x3003ec86b1ae18d4773a,15,52),(0x38eca021d1946db03b4,16,43),(0x42ec48ff4eb7f01eeaf6,16,50),(0x6f0cd2357d370b4697c0,18,35),(0x40ab631ad2ab624af228,18,48),(0x221a6d690bc085262eb0,18,50),(0x84cdce48b1f793d85d0,18,53),(0x2cf3dc702e680eb277a,19,43),(0x2c5e1a6d92af68e3652c,22,44),(0x574ee06931175209c056,23,54),(0xa5ba113eef2331d7cc8,24,24),(0x103fe805c1f43f12d468,24,46),(0x2ce2d4d9caa3737e5302,24,48),(0x655ec2bd8a8a47ab4d5c,24,52),(0x2c85f70a0cc604cebd70,24,54),(0xda7e85f7c7e6263aa56,24,56),(0x214341417a0682784030,25,34),(0x4dd39f832197b81a684,25,49),(0x21259431b6db40df78be,25,50),(0x3003ec86b1ae18d4773a,25,52),(0x4e9a9f7f527c27cd98a,25,54),(0x2238a7225b388ce9e0,26,43),(0x795dccccf9eaa43aa30,26,52),(0x51f22fca37444aeee54,28,48),(0x7f7f7d79ed32f5d3570,29,31),(0x1249cc223ff4a062b2ee,29,45),(0x1bbe6acf0609840be72e,29,53),(0x2766927bf1e9387be148,31,34),(0x5149bbb39a104d19cec,31,50),(0x352466006a1da32569cc,31,52),(0x1416202e9aff552ff39c,31,55),(0x38cc0e928fda0ded3358,32,34),(0x5505a1916313a4bc5720,32,36),(0x1595c1ce3abbd063c520,32,48),(0x25297eb39220a9a353f4,32,52),(0x1340e993f775f29403a0,32,54),(0x20c2ee9f00da083a68e,33,43),(0x5d82a90845f09ad30b00,33,50),(0x2c36cd0737d0a606e3918,34,35),(0xbd1ee5ac8660a024bda,34,43),(0x3ad6014ab690dca45fe4,34,45),(0x1ba2fbe6992dec44d17c,35,43),(0x247f6f1fa16019f44cde6,35,50),(0x116f00f4c4e2a276a6,35,54),(0x568fe006cfd314560994,36,45),(0x7abc96be2c6cfd72f790,36,51),(0x1d4481724ab745f3fcce8,36,55),(0x7a47d0e74168824f57d,38,54),(0x3f2d1fdda70a8bf149,39,53),(0x49714eca00c1623eef66,40,55),(0x529baaec56f8ef6d6,41,43),(0x3ab3fc7fb73057d431,42,45),(0x94cfecc429e36d62ee,42,50),(0x6793ec238edda9cede,43,43),(0x1f0407c3827f2bc9b15,43,45),(0x147de2bccf15cb53a43,43,48),(0x223e2f44496cef13447,43,53),(0x6e6d611f01277755a27,43,54),(0x15b7e738070fe23afa35,44,45),(0xda8553304a7f8c708b2e,44,51),(0x70692fc16e54cfe93a60,44,55),(0x31da663b1156ef2323be,45,48),(0x62a3715164599cc629d8,45,50),(0x216cbea84433fa8ede94,45,52),(0xa5ad012e0fc0392326d,46,55),(0x2a9a260ea6e0d2216968,47,48),(0x2e6599f687d5ab0a15cc,48,50),(0x497743e84f714da20ad,48,52),(0x1b9f05968cc46c458c01,48,55),(0x29941191d8882316503c,51,51),(0x2d447fbc5f6b86da09e5,53,55),(0x219f096bda0949034564,53,56)]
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
theorem conclusion : AffineWireTree.Solves t2539 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2539

namespace W113Vega13.C04.N2540
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2540
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2540.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2ad1f9c4c3ef67851fc6,0x1000100111102,[.raw 2 0x1fdf55f 6 0x12d02012c02]⟩,⟨2,0x3d760b28acc4c02a04e96,0x1000120111100,[.raw 2 0x1fdf55f 25 0x3237192d012b0a20021f02190c18020f0a0e28075015012c02]⟩,⟨2,0x2936b7cbaa71b1c9e8808,0x1001010200110,[.raw 2 0x1f77fd7 25 0x131020537053405320a30052d0a2c0a230421041c02161415]⟩,⟨2,0xcd34fe1adc77b14f47c0,0x1001010101120,[.raw 2 0x1f7775f 33 0x1350134013106193719321930192f192d4b2c022b282414230421121d040d5019]⟩,⟨2,0x2922808692952e4d4504c,0x111021000011,[.raw 2 0x357dff5 25 0x12c023237192d012b0a20021f02190c18020f0a0e28075015]⟩,⟨2,0x4d5bfc7afb5eee72d792,0x1110012001111,[.raw 2 0x15f7f55 31 0x1963764354b34019632192e062b012601fa233c1f14166e0e029317013302]⟩,⟨2,0x9d69e3967ff223cba298,0x100101211001,[.raw 2 0x37ddd7d 14 0x12e012d012c060131012f012c06]⟩,⟨2,0x4737aaa65fc89fa4cdf0,0x110101211001,[.raw 2 0x35ddd7d 25 0x537053405320a30052d0a2c0a230421041c02161415013102]⟩,⟨2,0x7917d6084d5942a9f058,0x1102110000,[.raw 2 0x3f5f5ff 31 0x1330201963764354b34019632192e062b012601fa233c1f14166e0e029317]⟩,⟨2,0x3a89e423f76cfb68181c,0x1101210001,[.raw 2 0x3f5ddfd 33 0x133012d012c06193719360f354b341932322c032b50230210060f060e780b5019]⟩,⟨2,0x36c512f690804f28a9f0,0x100101210000,[.raw 2 0x37dddff 25 0x13002012a0329012703261e210a1f1e1a0192160a1202d413]⟩,⟨2,0x862a569d9057523c8ffa,0x100101210001,[.raw 2 0x37dddfd 32 0x130012d012c0602933601963401962c0b2b1026321e01d2163214320d06a013]⟩,⟨2,0xca89a2ede6624de94848,0x1010110102100,[.raw 2 0x1dd77df 6 0x13402013502]⟩,⟨2,0x331afeac3d28fc2bd3f0,0x1010010201111,[.raw 2 0x1df7f55 29 0x193719341932192d282c022b14244623041f1216040d46170130020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2540.length) := [(0x4149d78c7084bf105c90,0,42),(0xc34a59fd4937a8517d2a,13,50),(0x5018ecd9177331568e760,13,54),(0xc9b61f261ee68e7bfa58,14,14),(0xb84caf0d4c8ee71a750,14,22),(0x1b3fdb0586f1395fd3378,14,25),(0x18adc63d5ca9d5b742e20,14,44),(0x53d09500c26c7bcf346c8,14,53),(0x75ed27c25cc02a750064,15,31),(0x1f8974f756b6f24e80f94,15,50),(0x4c28b5b10dcabd6eecc7c,15,55),(0x40c0883c0ce9cad6a5c0,16,43),(0x1200adec64ac3d092a8b0,18,32),(0x1ae84751070ac8f2c6404,18,35),(0x236a9a256c225995c7f4,18,38),(0x1e112dcebfff835fcadd2,18,48),(0x33364257c3c23491b07c6,18,53),(0x75b7c87115f71b14f16a,19,45),(0x479a6bdfe05d788f1df6,20,43),(0x112b8fd1da3da83164b74,22,22),(0x147c1e7d082173a989450,22,24),(0x5c412bd5ecc48570de6c,22,31),(0x6315df9789532e0efe2,22,44),(0x6316272e0fcc7b20992dc,22,55),(0x4be6a39e67464f5e8410,23,29),(0xd7604657d4e4fc92d6a,23,45),(0x3e8a983d7faf678dfb78,24,28),(0x7cad016eec6ed1848add6,24,40),(0x1dfb95553ceecda52e16,24,42),(0x8d6020d06b260f7634f8,24,43),(0x49731810ee895d9db9dfe,24,48),(0x78e03e5d9007ccd795c,24,51),(0x5c321b356cd027a06278a,24,52),(0x87a80849a1f47151c5f46,24,54),(0x8854f39fe8be1ba518618,24,55),(0xc45067aa06406afa6130,25,54),(0x29b815a6cfbc2d5f6151a,26,50),(0x51c508654735492aef1e0,26,55),(0x3023d987aa4bd940ace8,28,31),(0x6832efb1e0669e2a610c,28,52),(0xdea2ff8b1a0ef3a7f55c,29,31),(0xf5cf99c3a2532d3e4aa4,29,32),(0x23253e57062c24ee4da8,29,43),(0x698c442b158a1bcfbf0,29,48),(0x44aa9762d2c811ca32022,29,51),(0xb1820bbe5965cc71db592,29,55),(0x203e8b016df8c2c0b34,31,43),(0x20b7a81fca0a56334e982,31,45),(0x4dbee65f016943b86535c,33,45),(0xc8817560f0cd0854b078,33,50),(0xb794515929d43fd0bfcc,34,38),(0x19080b02ec81376754fc,35,39),(0x917eafeef387083f70be,35,42),(0xdefe9783bb975c697e88,36,38),(0x855564ef338c33080aa,38,43),(0xb5aee68e9983750119dd,38,44),(0xcad6c8b1deb80bfe3837,38,50),(0x119efab69d63ff3ae5929,38,52),(0x23f58d635e625a12983,38,54),(0x5fd97173d996eb791aa1,38,55),(0x2f45a9cb80b02794108,39,43),(0xcd35d80e0ac56c59f66b,39,44),(0x2298de92c39e92e132bb,39,51),(0x35901cfbfff50d12339d,39,53),(0x4c6857a2b5e4a522b34,41,43),(0x7a327799ff7a756928ca,41,45),(0x377f41857549223e1de1,42,45),(0xe840f553a97e8d51716,42,51),(0x255b624056fd8622ef9a,42,53),(0x8690715e1057d2905df,43,43),(0x7e8d5cd8bd4dfe14d610,43,50),(0x22bc4d2fa0c3a2e79449,43,52),(0x4901b35ac31ed96b5dd2,43,55),(0x13081473da63cf97309b0,45,45),(0xed13c43c1075a49691a1,47,55),(0x2dbbba3c194d246952d5e,51,51),(0x2c5e5889f3476badce28c,54,54)]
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
theorem conclusion : AffineWireTree.Solves t2540 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2540

namespace W113Vega13.C04.N2543
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2543
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2543.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3c150,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x3c716,0x110101011201,[.raw 2 0x35ddd7d 8 0x137020404013102]⟩,⟨2,81273,0x1110012000111,[.raw 2 0x15f7fd5 16 0x13601320131012d012c0a0133020304]⟩,⟨2,89355,0x1110012001111,[.raw 2 0x15f7f55 16 0x13601320131012d012c02030c013302]⟩,⟨2,0x204fd,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,5729,0x110012000111,[.raw 2 0x35f7fd5 16 0x136012d012c06013301320131020308]⟩,⟨2,55174,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012f012e012d022c08]⟩,⟨2,12225,0x1010110201100,[.raw 2 0x1dd7f5f 25 0x134022d302d2c022b50230e1d041c121a02131012020d5a15]⟩,⟨2,68801,0x1110010201111,[.raw 2 0x15f7f55 18 0x13601320131012d012c022202030e013302]⟩,⟨2,61425,0x101001210011,[.raw 2 0x377ddf5 25 0x2d302d2c022b50230e1d041c121a02131012020d5a15013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2543.length) := [(5420,0,0),(11243,0,1),(11277,0,2),(11521,0,3),(10985,0,4),(11273,0,5),(11319,0,6),(11235,0,7),(11296,0,8),(11399,0,9),(11429,0,10),(11429,0,11),(11605,0,12),(72409,0,44),(5717,1,1),(11406,1,2),(11150,1,3),(11206,1,4),(11244,1,5),(11232,1,6),(11026,1,7),(11125,1,8),(11322,1,9),(11176,1,10),(11318,1,11),(11296,1,12),(5655,2,2),(11233,2,3),(11275,2,4),(11232,2,5),(11173,2,6),(11252,2,7),(11225,2,8),(11205,2,9),(11304,2,10),(11297,2,11),(11262,2,12),(5569,3,3),(11434,3,4),(11365,3,5),(11353,3,6),(11173,3,7),(11270,3,8),(11330,3,9),(11140,3,10),(0x56f545,3,11),(11183,3,12),(0xc1808,3,15),(0x2b0ff,3,24),(0x91a0e,3,29),(50457,3,38),(0xd3664,3,47),(0x8e6a0,3,48),(5547,4,4),(11327,4,5),(11323,4,6),(11195,4,7),(11290,4,8),(11380,4,9),(11346,4,10),(11371,4,11),(11523,4,12),(0xf41e1,4,44),(5629,5,5),(11235,5,6),(11483,5,7),(11373,5,8),(11199,5,9),(11350,5,10),(11239,5,11),(11240,5,12),(5640,6,6),(11508,6,7),(11358,6,8),(11219,6,9),(11364,6,10),(11282,6,11),(11223,6,12),(5350,7,7),(11180,7,8),(11610,7,9),(11080,7,10),(11369,7,11),(11548,7,12),(0x5f3f51,7,34),(10276,7,43),(5632,8,8),(11371,8,9),(11239,8,10),(11302,8,11),(11332,8,12),(5557,9,9),(11370,9,10),(11215,9,11),(11120,9,12),(5560,10,10),(11228,10,11),(11222,10,12),(0x29c7a9,10,55),(5602,11,11),(11119,11,12),(0xb3dc8,11,34),(0x3bb4c,11,43),(0x3aeaca,11,50),(5521,12,12),(0x4f7d2,12,49),(0x13b78d,12,54),(0x16d445,13,36),(0x313c4,13,45),(13009,14,43),(0x44edb,14,50),(25332,15,36),(14288,16,43),(0x1b1d7,18,48),(0x24667,18,54),(0x2fb97,22,24),(5430,23,43),(0x72e53,24,36),(9036,24,43),(0x73f14,24,46),(83216,24,50),(0x37fe8,24,52),(0x41566,26,34),(10440,26,43),(0x12bdef,26,50),(0x1c67b,29,29),(0x65383,29,36),(0x726eb,29,44),(0x34682,29,45),(0xbe194,29,46),(6466,29,55),(11958,30,43),(0x2ef2a,31,34),(0x21799a,34,34),(0x475176,34,35),(0x123d91,34,46),(0x4b0f0d,34,49),(0x266c6b,34,55),(61006,35,43),(0x8057e,35,48),(0x3d2b46,35,50),(0x356c56,36,47),(0x16b042,36,54),(0xd6822,36,55),(36570,43,45),(18346,43,46),(83477,43,49),(57301,43,55),(0xb0cbf,44,44),(0x2bfd69,44,55),(0x14e321,45,48),(0x296ff3,45,50),(0x9056b,46,47),(0x92408,46,48),(0x3af27,46,50),(0x631cd,46,55),(0x3971f,47,52),(0x93af0,48,50),(0xd587f,48,51),(0xdf4f5,48,55),(0x1c3f8,49,50),(2945,49,53),(0x6f6a6,50,54),(0xbfdbb,50,55),(0xe91bc,52,55),(73904,53,53),(0x55bff,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(86900,![3,1,-1,0,2,-1,-1,4,1,-2,0,-1,-3]),(44,![29,9,-5,-4,23,-11,-11,40,9,-24,5,-13,-31]),(57771,![1,-1,2,-1,0,1,1,2,-4,-3,-1,3,2]),(575,![40,-12,2,-32,22,13,13,-37,-10,11,-31,-9,-16])]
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
theorem conclusion : AffineWireTree.Solves t2543 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2543

namespace W113Vega13.C04.N2545
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2545
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2545.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x258d6,0x1110012000111,[.raw 2 0x15f7fd5 16 0x13601320131012d012c0a0133020304]⟩,⟨2,27832,0x1110012001111,[.raw 2 0x15f7f55 16 0x13601320131012d012c02030c013302]⟩,⟨2,93156,0x110012000111,[.raw 2 0x35f7fd5 16 0x136012d012c06013301320131020308]⟩,⟨2,41836,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012e012d012c020a08]⟩,⟨2,94273,0x1001010201110,[.raw 2 0x1f77f57 14 0x1310203040130012d012c020a08]⟩,⟨2,10125,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x48960,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,16163,0x1110010200111,[.raw 2 0x15f7fd5 18 0x13601320131012d012c02220c0133020304]⟩,⟨2,2404,0x1102111000,[.raw 2 0x3f5f57f 16 0x133020304013601320131012d012c0a]⟩,⟨2,7368,0x1101210000,[.raw 2 0x3f5ddff 18 0x13302013601320131012d012c022202030e]⟩,⟨2,63896,0x110101210001,[.raw 2 0x35dddfd 14 0x130012d012c020a080131020304]⟩,⟨2,15633,0x110101211001,[.raw 2 0x35ddd7d 12 0x12e012d012c020a08013102]⟩,⟨2,0x2a0a9,0x101201010011,[.raw 2 0x377ddf5 31 0x28380f3719300f2d2d2c022b05280a241422041f0e1d06180217411b013402]⟩,⟨2,3986,0x1010210101100,[.raw 2 0x1df775f 31 0x1340228380f3719300f2d2d2c022b05280a241422041f0e1d06180217411b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2545.length) := [(2338,0,0),(7513,0,1),(7167,0,2),(7991,0,3),(9466,0,4),(9305,0,5),(9187,0,6),(5503,0,7),(7098,0,8),(7664,0,9),(7395,0,10),(8244,0,11),(9056,0,12),(29228,0,43),(0x392e57,0,44),(0x45a07,0,46),(0x47f1f,0,48),(0x30315b,0,50),(4389,1,1),(8584,1,2),(7928,1,3),(7919,1,4),(7920,1,5),(7960,1,6),(7072,1,7),(8273,1,8),(7623,1,9),(7716,1,10),(8049,1,11),(7199,1,12),(4481,2,2),(7954,2,3),(7934,2,4),(7987,2,5),(8014,2,6),(7694,2,7),(7361,2,8),(7436,2,9),(7832,2,10),(7760,2,11),(8253,2,12),(4008,3,3),(8068,3,4),(8065,3,5),(8066,3,6),(8030,3,7),(7997,3,8),(8058,3,9),(8040,3,10),(8040,3,11),(8111,3,12),(3765,4,4),(7629,4,5),(7647,4,6),(8842,4,7),(8655,4,8),(8412,4,9),(8387,4,10),(8091,4,11),(7497,4,12),(0x119e1e,4,36),(0x80b8c,4,53),(3823,5,5),(7717,5,6),(9130,5,7),(8274,5,8),(8357,5,9),(8303,5,10),(7947,5,11),(7939,5,12),(3833,6,6),(9083,6,7),(8198,6,8),(8408,6,9),(8247,6,10),(7894,6,11),(8028,6,12),(2889,7,7),(7761,7,8),(7012,7,9),(8036,7,10),(8944,7,11),(8193,7,12),(3496,8,8),(8790,8,9),(7567,8,10),(7251,8,11),(9388,8,12),(3885,9,9),(7935,9,10),(8667,9,11),(7259,9,12),(3945,10,10),(7955,10,11),(8679,10,12),(3677,11,11),(9161,11,12),(0x2ef7b,11,43),(0xc766e,11,50),(3260,12,12),(0x3a6c85,12,45),(10759,13,34),(37026,14,43),(0x42d67,14,50),(5122,16,43),(0x1f99f,17,50),(22690,18,43),(1425,19,43),(69984,21,34),(89631,22,24),(0x3f775,22,46),(82514,22,48),(0x1e95c,22,55),(58722,24,35),(0x1755ef,24,36),(0x3ba86,24,50),(0x4d1ad,25,34),(9520,25,43),(0x4804f,26,34),(18683,26,43),(38661,26,53),(16004,27,50),(0x46295,28,46),(0x3681b,29,44),(0x4ddd5,29,46),(0x259ca,29,48),(22506,31,43),(0x6dbbc,31,50),(0x603b7,32,34),(52451,32,50),(0x94d5c,34,35),(45243,34,38),(0x214a0d,34,45),(0x71673,34,47),(0x2760b,34,51),(0xf7760,34,54),(0x1e96eb,35,36),(11720,35,43),(0xd5db3,35,45),(0xd4492,35,52),(0x90021,35,53),(0x2f63f2,35,56),(30362,36,43),(0x2531c1,36,54),(0x6ce14,36,56),(19962,38,50),(0x6736b,40,48),(118,43,43),(41951,43,49),(0xc32ce,44,44),(0x8ee87,44,56),(0xa6402,45,46),(0x4b5ed,45,48),(0x1bf46a,45,50),(0xa229b,45,52),(0x16ceab,45,55),(0x27413,46,53),(0x350ca,46,56),(47145,48,53),(0x346c3,48,56),(0x82b7a,50,56),(0x1b8737,52,54),(0xc6276,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(99584,![0,0,1,0,0,1,-1,4,-3,-3,0,3,3]),(231,![40,2,8,1,-12,-14,-12,30,23,-4,2,5,-24]),(1062,![10,32,-39,0,16,-7,-7,-33,28,40,-26,-18,-25]),(1904,![36,-7,13,0,-26,-8,-8,0,31,-7,22,20,-40]),(2300,![35,12,1,0,-12,-15,-15,40,-13,26,3,-23,19])]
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
theorem conclusion : AffineWireTree.Solves t2545 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2545

namespace W113Vega13.C04.N2546
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2546
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2546.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x233c1,0x1110012000111,[.raw 2 0x15f7fd5 16 0x13601320131012d012c0a0133020304]⟩,⟨2,16430,0x1110012001111,[.raw 2 0x15f7f55 16 0x13601320131012d012c02030c013302]⟩,⟨2,0x198b0,0x110012000111,[.raw 2 0x35f7fd5 16 0x136012d012c06013301320131020308]⟩,⟨2,46761,0x111012000011,[.raw 2 0x3577ff5 16 0x12c020136013301320131012d02030c]⟩,⟨2,0x21771,0x121011000011,[.raw 2 0x3775ff5 6 0x12c02012f02]⟩,⟨2,0x23fdc,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,6684,0x110101011021,[.raw 2 0x35ddd7d 29 0x1938193737321e2e142d142c012b0c1f161d021a02165a035019013102]⟩,⟨2,0x27e35,0x110101010021,[.raw 2 0x35dddfd 31 0x1938143732321930142d0f2c012b0a220c1f161d0219020d50190131020304]⟩,⟨2,29561,0x1102111000,[.raw 2 0x3f5f57f 16 0x133020304013601320131012d012c0a]⟩,⟨2,51262,0x1110010201111,[.raw 2 0x15f7f55 18 0x13801320131012d012c020b02030e013302]⟩,⟨2,62831,0x1001010101120,[.raw 2 0x1f7775f 31 0x1310203041938143732321930142d0f2c012b0a220c1f161d0219020d5019]⟩,⟨2,89652,0x101101211001,[.raw 2 0x375dd7d 29 0x530142e142d2d2c012b021f0c1c021a0a180c12371501380132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2546.length) := [(14703,0,0),(29634,0,1),(29279,0,2),(29336,0,3),(29690,0,4),(29222,0,5),(29344,0,6),(29523,0,7),(29323,0,8),(29337,0,9),(29508,0,10),(29003,0,11),(29512,0,12),(0x12b65f,0,50),(14707,1,1),(29511,1,2),(29086,1,3),(29442,1,4),(29295,1,5),(29159,1,6),(29837,1,7),(29367,1,8),(29485,1,9),(29170,1,10),(29669,1,11),(29668,1,12),(14446,2,2),(29411,2,3),(28967,2,4),(29912,2,5),(29674,2,6),(28604,2,7),(29732,2,8),(29702,2,9),(29809,2,10),(28546,2,11),(29236,2,12),(14785,3,3),(29328,3,4),(29587,3,5),(29614,3,6),(29343,3,7),(29214,3,8),(29477,3,9),(29318,3,10),(29827,3,11),(29769,3,12),(0x348c96,3,34),(0x17853b,3,35),(0x10038f,3,47),(15049,4,4),(28974,4,5),(29188,4,6),(29985,4,7),(29653,4,8),(29267,4,9),(29594,4,10),(28949,4,11),(29332,4,12),(14828,5,5),(29597,5,6),(29085,5,7),(29200,5,8),(29407,5,9),(29202,5,10),(29999,5,11),(29421,5,12),(14765,6,6),(29255,6,7),(29450,6,8),(29439,6,9),(29326,6,10),(29947,6,11),(29210,6,12),(14754,7,7),(29802,7,8),(29342,7,9),(29997,7,10),(28008,7,11),(28975,7,12),(14321,8,8),(29326,8,9),(28881,8,10),(30054,8,11),(30628,8,12),(14690,9,9),(29289,9,10),(29588,9,11),(29295,9,12),(14432,10,10),(30425,10,11),(30188,10,12),(13914,11,11),(28481,11,12),(0x2d1c4,11,43),(0x1f9769,11,45),(0xf430a,11,50),(0x150908,11,56),(13617,12,12),(0xa87d3,12,13),(0x7ef5f,12,45),(0x8f011,13,45),(34920,13,50),(0x1cf6d,13,53),(14912,14,43),(24426,15,43),(0x97bbb,15,50),(81195,15,53),(84364,18,35),(56150,18,56),(9260,21,43),(0x25d7c,22,34),(9853,23,34),(0x103274,24,36),(0x1cc219,24,44),(0x1bca9,24,45),(0x1b331,24,53),(0x10472e,24,56),(17891,25,43),(93301,26,34),(0x5f178,26,50),(5081,27,43),(0x6c125,27,50),(97095,28,46),(0x45660,28,48),(95503,29,29),(0x7372c,29,36),(0x2059d,29,46),(0x7cec6,29,48),(0x1de0e,29,55),(63975,29,56),(40090,30,34),(0x7b5a6,31,34),(28150,31,43),(0xec120,31,50),(69359,31,56),(0x1884e,32,36),(7208,32,43),(0x1e162,33,34),(0x3c6ab2,34,35),(0xf98f1,34,45),(0x23c257,34,54),(0x43e3f,34,56),(0xadb84,35,36),(14196,35,43),(0x45f8c,35,49),(0x1755b0,35,50),(0x1807eb,36,47),(0x162ace,36,56),(193,42,43),(75357,43,44),(57407,43,54),(21459,43,56),(0x68ec30,44,44),(0x1e437f,44,45),(0x246c74,44,50),(0xcd755,44,53),(0x34342b,44,56),(0x5b31e,45,45),(0x136ea5,45,53),(0x14e5ba,45,55),(0xe19f9,48,50),(0x2ae18,48,51),(0x7404a,50,54),(0xb7dee,52,56),(0xbe63b,53,54),(0x38cef,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(964,![16,14,-14,-15,37,-30,-21,40,4,-9,3,-26,4]),(1018,![12,-11,17,6,0,-5,-13,16,21,-4,-4,28,-40]),(475,![2,-8,19,-7,4,-6,-3,21,-25,-2,-25,40,37])]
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
theorem conclusion : AffineWireTree.Solves t2546 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2546

namespace W113Vega13.C04.N2547
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2547
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2547.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x18c927ca,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1936012b01261907012c02]⟩,⟨2,0x6abb042,0x1020100111100,[.raw 2 0x1fdf55f 6 0x12f02012c02]⟩,⟨2,0x19c91a9,0x112011000011,[.raw 2 0x35f5ff5 11 0x12c021936012b01261907]⟩,⟨2,0x83e3260,0x1001010200110,[.raw 2 0x1f77fd7 12 0x13102012e012d012c020a08]⟩,⟨2,0x395dc29,0x110101210001,[.raw 2 0x35dddfd 14 0x130012d012c020a080131020304]⟩,⟨2,0x574cb5a,0x101201010011,[.raw 2 0x377ddf5 25 0x19360f321930282c022b041f041d0a180412040d2315013402]⟩,⟨2,0x143cee3,0x101201011011,[.raw 2 0x377dd75 27 0x19360f32192e282c022b041f041d0a180412040d14032317013502]⟩,⟨2,0x50df493,0x110211000110,[.raw 2 0x35f5fd7 13 0x192c012b012632241909013602]⟩,⟨2,0x2eec2f3,0x112011000110,[.raw 2 0x35f5fd7 11 0x192c012b01261907013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2547.length) := [(0x7a7f6,0,0),(0xf4b62,0,1),(0xf4e7c,0,2),(0xf4f0f,0,3),(0xf54a0,0,4),(0xf4fe7,0,5),(0xf4edb,0,6),(0xf484d,0,7),(0xf4abe,0,8),(0xf50be,0,9),(0xf4c51,0,10),(0xf4e3d,0,11),(0xf5685,0,12),(0x7a929,1,1),(0xf4fca,1,2),(0xf4de3,1,3),(0xf4f80,1,4),(0xf4a8c,1,5),(0xf4d9a,1,6),(0xf4fab,1,7),(0xf51a4,1,8),(0xf4c90,1,9),(0xf4e59,1,10),(0xf4bf7,1,11),(0xf4f79,1,12),(0x7a960,2,2),(0xf4dd2,2,3),(0xf49d4,2,4),(0xf51f9,2,5),(0xf4e8e,2,6),(0xf4ca3,2,7),(0xf4a96,2,8),(0xf507f,2,9),(0xf4d55,2,10),(0xf4faf,2,11),(0xf4bbb,2,12),(0x7a754,3,3),(0xf4ee6,3,4),(0xf4eba,3,5),(0xf4e91,3,6),(0xf4ea4,3,7),(0xf4eb6,3,8),(0xf4e8d,3,9),(0xf4eb6,3,10),(0xf4ead,3,11),(0xf4ea3,3,12),(0x34ae8435,3,17),(0xaef2e5,3,41),(0x453b357a,3,45),(0x65fc480c,3,47),(0x7a625,4,4),(0xf4d76,4,5),(0xf4f1f,4,6),(0xf4d4f,4,7),(0xf535e,4,8),(0xf5155,4,9),(0xf4e07,4,10),(0xf4b87,4,11),(0xf4799,4,12),(0x4bef52fa,4,49),(0x70ad337,4,52),(0x7a9f3,5,5),(0xf4e54,5,6),(0xf4a65,5,7),(0xf49c4,5,8),(0xf4e89,5,9),(0xf4ef5,5,10),(0xf5013,5,11),(0xf516d,5,12),(0x7a776,6,6),(0xf4e38,6,7),(0xf4e30,6,8),(0xf4ecc,6,9),(0xf4e2b,6,10),(0xf4f27,6,11),(0xf4fa4,6,12),(0x7ac4a,7,7),(0xf5402,7,8),(0xf48eb,7,9),(0xf52ee,7,10),(0xf4fba,7,11),(0xf4caa,7,12),(0x426ecf0c,7,54),(0x7a856,8,8),(0xf4dc2,8,9),(0xf4e2a,8,10),(0xf4e86,8,11),(0xf4f64,8,12),(0x7a70c,9,9),(0xf4dda,9,10),(0xf4d58,9,11),(0xf53b7,9,12),(0x7a7ae,10,10),(0xf5068,10,11),(0xf4d44,10,12),(0x7a80f,11,11),(0xf4de2,11,12),(0x38a4f962,11,35),(0x173b2756,11,50),(0x7a184,12,12),(0x22b437272,12,35),(0x1ae40eb7,12,45),(0x18f3b8bd,13,46),(0xe6cf83a,14,46),(0x1e053f4,14,48),(0xa37910,16,35),(0x9b7faf,16,43),(0x1ba90b7,16,45),(0x3296bdd,17,43),(0x5f61c4d,17,46),(0x33f8260,21,46),(0xb4da6b5,23,34),(0xc83805b,24,35),(0x2b9de65,24,43),(0x483b3079,24,46),(0x269e536,24,49),(0x147680e6,24,50),(0x5dc722bb,24,52),(0x1da95332,24,53),(0x924fba8e,24,54),(0x5b67c2,27,48),(0x2a84506e,28,48),(0x685a8f5,29,46),(0xfa13f2,31,43),(0x7bbe612,31,48),(0x2d74fcbf,32,36),(0x1de4b7e1,32,46),(0x7e60d59,32,49),(0x5f8da0d,32,50),(0x35b29c6e,32,52),(0xcdc2824,32,53),(0x24f09da7,32,54),(0xf690a9e,33,46),(0x326df10,33,48),(0x8903701e,34,45),(0x2c7b55b,35,39),(0x49e64694,35,50),(0x1afa4c83,35,52),(0xb184bbad,35,54),(0x3a0dd33,36,43),(0x4518c56,38,50),(0x662e4,39,43),(0x746ba,39,45),(0x2ea589e9,40,54),(0x1978fa,43,43),(0x456559f,43,45),(0x1abfab3,43,46),(0x37dfe47,43,47),(0x2be49bd,43,50),(0x5e0b9bc,43,52),(0xab15765,43,54),(0x1343a6c3,44,45),(0xebdd8ce4,44,47),(0x7fef2a82,44,54),(0x2bf88b55,45,46),(0x6785b39e,45,50),(0x3728a326,45,52),(0xe90bb34,46,47),(0x173f3b9,46,50),(0x93c1d02,49,51),(0x330d8b89,50,50),(0x5ba39894,50,52),(0x10ac2fda6,50,54),(0x3ab15f96,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(19145,![24,-34,35,0,-40,17,20,-36,-8,12,0,14,1]),(0x87435,![40,-21,20,0,-32,16,-6,-6,16,-13,-1,5,-20]),(0xf00fb,![10,26,-27,0,-6,-5,-1,19,-5,12,-2,15,-40]),(0x12e7055,![2,-4,4,0,-3,1,-1,-4,1,0,2,2,0]),(0x99391,![19,10,-13,0,-20,4,5,7,4,8,3,2,-40]),(0xc6ea4,![29,7,-9,0,19,-3,1,-40,-3,28,-24,-19,4]),(0x55bf6,![24,-27,23,0,-40,18,8,-30,10,-7,16,-5,-9]),(0x6b7f1,![15,14,-19,0,-14,-4,2,3,10,31,-17,-8,-40]),(0x4cd1a,![18,-29,28,0,-18,40,-2,-36,-27,-5,8,5,14])]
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
theorem conclusion : AffineWireTree.Solves t2547 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C04.N2547

namespace W113Vega13.C04
open QuadraticCertificate FlatCases
theorem solve2547 : AffineWireTree.Solves t2547 goal := N2547.conclusion
theorem solve2546 : AffineWireTree.Solves t2546 goal := N2546.conclusion
theorem solve2545 : AffineWireTree.Solves t2545 goal := N2545.conclusion
theorem solve2544 : AffineWireTree.Solves t2544 goal := AffineWireTree.combine t2544 l2544 goal solve2545 solve2546
theorem solve2543 : AffineWireTree.Solves t2543 goal := N2543.conclusion
theorem solve2542 : AffineWireTree.Solves t2542 goal := AffineWireTree.combine t2542 l2542 goal solve2543 solve2544
theorem solve2541 : AffineWireTree.Solves t2541 goal := AffineWireTree.combine t2541 l2541 goal solve2542 solve2547
theorem solve2540 : AffineWireTree.Solves t2540 goal := N2540.conclusion
theorem solve2539 : AffineWireTree.Solves t2539 goal := N2539.conclusion
theorem solve2538 : AffineWireTree.Solves t2538 goal := N2538.conclusion
theorem solve2537 : AffineWireTree.Solves t2537 goal := AffineWireTree.combine t2537 l2537 goal solve2538 solve2539
theorem solve2536 : AffineWireTree.Solves t2536 goal := AffineWireTree.combine t2536 l2536 goal solve2537 solve2540
theorem solve2535 : AffineWireTree.Solves t2535 goal := N2535.conclusion
theorem solve2534 : AffineWireTree.Solves t2534 goal := N2534.conclusion
theorem solve2533 : AffineWireTree.Solves t2533 goal := N2533.conclusion
theorem solve2532 : AffineWireTree.Solves t2532 goal := AffineWireTree.combine t2532 l2532 goal solve2533 solve2534
theorem solve2531 : AffineWireTree.Solves t2531 goal := AffineWireTree.combine t2531 l2531 goal solve2532 solve2535
theorem solve2530 : AffineWireTree.Solves t2530 goal := AffineWireTree.combine t2530 l2530 goal solve2531 solve2536
theorem solve2529 : AffineWireTree.Solves t2529 goal := AffineWireTree.combine t2529 l2529 goal solve2530 solve2541
theorem solve2528 : AffineWireTree.Solves t2528 goal := N2528.conclusion
theorem solve2527 : AffineWireTree.Solves t2527 goal := N2527.conclusion
theorem solve2526 : AffineWireTree.Solves t2526 goal := AffineWireTree.combine t2526 l2526 goal solve2527 solve2528
theorem solve2525 : AffineWireTree.Solves t2525 goal := AffineWireTree.combine t2525 l2525 goal solve2526 solve2529
theorem solve2524 : AffineWireTree.Solves t2524 goal := N2524.conclusion
theorem solve2523 : AffineWireTree.Solves t2523 goal := N2523.conclusion
theorem solve2522 : AffineWireTree.Solves t2522 goal := N2522.conclusion
theorem solve2521 : AffineWireTree.Solves t2521 goal := AffineWireTree.combine t2521 l2521 goal solve2522 solve2523
theorem solve2520 : AffineWireTree.Solves t2520 goal := N2520.conclusion
theorem solve2519 : AffineWireTree.Solves t2519 goal := N2519.conclusion
theorem solve2518 : AffineWireTree.Solves t2518 goal := AffineWireTree.combine t2518 l2518 goal solve2519 solve2520
theorem solve2517 : AffineWireTree.Solves t2517 goal := AffineWireTree.combine t2517 l2517 goal solve2518 solve2521
theorem solve2516 : AffineWireTree.Solves t2516 goal := AffineWireTree.combine t2516 l2516 goal solve2517 solve2524
theorem solve2515 : AffineWireTree.Solves t2515 goal := N2515.conclusion
theorem solve2514 : AffineWireTree.Solves t2514 goal := N2514.conclusion
theorem solve2513 : AffineWireTree.Solves t2513 goal := AffineWireTree.combine t2513 l2513 goal solve2514 solve2515
theorem solve2512 : AffineWireTree.Solves t2512 goal := AffineWireTree.combine t2512 l2512 goal solve2513 solve2516
theorem solve2511 : AffineWireTree.Solves t2511 goal := AffineWireTree.combine t2511 l2511 goal solve2512 solve2525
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
    have v2476 : Valid t2476 x := by
      refine push_valid 38 t2282 ⟨negLinear l2282, true⟩ x v2282 ?_
      change 0 < evalLinear (negLinear l2282) x
      rw [evalLinear_neg, e2282]
      exact neg_pos.mpr (hneg 5775 (by decide))
    have e2476 : evalLinear l2476 x = signedMass w 3417 := eval_mask w 3417 l2476 (by decide +kernel)
    have v2510 : Valid t2510 x := by
      refine push_valid 38 t2476 ⟨negLinear l2476, true⟩ x v2476 ?_
      change 0 < evalLinear (negLinear l2476) x
      rw [evalLinear_neg, e2476]
      exact neg_pos.mpr (hneg 3417 (by decide))
    have e2510 : evalLinear l2510 x = signedMass w 7513 := eval_mask w 7513 l2510 (by decide +kernel)
    have v2511 : Valid t2511 x := by
      refine push_valid 38 t2510 ⟨l2510, false⟩ x v2510 ?_
      change 0 ≤ evalLinear l2510 x
      rw [e2510]
      exact hpos 7513 (by decide)
    exact solve2511 x (fun j => hw.nonneg _) (weights_mass w hw) v2511
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
