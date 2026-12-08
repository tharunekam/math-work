import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
def t2384 := AffineClosure.positive t2383 l2383
def l2384 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t2408 := AffineClosure.negative t2384 l2384
def l2408 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t2409 := AffineClosure.positive t2408 l2408
def l2409 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t2410 := AffineClosure.positive t2409 l2409
def l2410 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,-1,1,-1,-1,1]
def t2411 := AffineClosure.positive t2410 l2410
def l2411 : Linear 13 := ![1,-1,1,-1,1,-1,-1,1,-1,-1,1,1,-1]
def t2412 := AffineClosure.positive t2411 l2411
def l2412 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2413 := AffineClosure.positive t2412 l2412
def l2413 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,-1,-1,1]
def t2414 := AffineClosure.positive t2413 l2413
def l2414 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t2415 := AffineClosure.positive t2414 l2414
def l2415 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2416 := AffineClosure.positive t2415 l2415
def t2417 := AffineClosure.negative t2415 l2415
def t2418 := AffineClosure.negative t2414 l2414
def l2418 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2419 := AffineClosure.positive t2418 l2418
def t2420 := AffineClosure.negative t2418 l2418
def t2421 := AffineClosure.negative t2413 l2413
def l2421 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t2422 := AffineClosure.positive t2421 l2421
def l2422 : Linear 13 := ![-1,1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t2423 := AffineClosure.positive t2422 l2422
def l2423 : Linear 13 := ![1,1,1,1,-1,-1,-1,-1,1,1,1,1,-1]
def t2424 := AffineClosure.positive t2423 l2423
def l2424 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,-1]
def t2425 := AffineClosure.positive t2424 l2424
def l2425 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t2426 := AffineClosure.positive t2425 l2425
def l2426 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2427 := AffineClosure.positive t2426 l2426
def t2428 := AffineClosure.negative t2426 l2426
def t2429 := AffineClosure.negative t2425 l2425
def l2429 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2430 := AffineClosure.positive t2429 l2429
def t2431 := AffineClosure.negative t2429 l2429
def l2431 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2432 := AffineClosure.positive t2431 l2431
def t2433 := AffineClosure.negative t2431 l2431
def t2434 := AffineClosure.negative t2424 l2424
def l2434 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2435 := AffineClosure.positive t2434 l2434
def l2435 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2436 := AffineClosure.positive t2435 l2435
def t2437 := AffineClosure.negative t2435 l2435
def t2438 := AffineClosure.negative t2434 l2434
def t2439 := AffineClosure.negative t2423 l2423
def t2440 := AffineClosure.negative t2422 l2422
def l2440 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t2441 := AffineClosure.positive t2440 l2440
def t2442 := AffineClosure.negative t2440 l2440
def l2442 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t2443 := AffineClosure.positive t2442 l2442
def l2443 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t2444 := AffineClosure.positive t2443 l2443
def l2444 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2445 := AffineClosure.positive t2444 l2444
def t2446 := AffineClosure.negative t2444 l2444
def t2447 := AffineClosure.negative t2443 l2443
def l2447 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2448 := AffineClosure.positive t2447 l2447
def t2449 := AffineClosure.negative t2447 l2447
def t2450 := AffineClosure.negative t2442 l2442
def l2450 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2451 := AffineClosure.positive t2450 l2450
def t2452 := AffineClosure.negative t2450 l2450
def t2453 := AffineClosure.negative t2421 l2421
def l2453 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,-1]
def t2454 := AffineClosure.positive t2453 l2453
def l2454 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2455 := AffineClosure.positive t2454 l2454
def t2456 := AffineClosure.negative t2454 l2454
def l2456 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2457 := AffineClosure.positive t2456 l2456
def t2458 := AffineClosure.negative t2456 l2456
def t2459 := AffineClosure.negative t2453 l2453
def l2459 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2460 := AffineClosure.positive t2459 l2459
def t2461 := AffineClosure.negative t2459 l2459
def l2461 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t2462 := AffineClosure.positive t2461 l2461
def t2463 := AffineClosure.negative t2461 l2461
def t2464 := AffineClosure.negative t2412 l2412
def l2464 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,1,1,1,-1]
def t2465 := AffineClosure.positive t2464 l2464
def l2465 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t2466 := AffineClosure.positive t2465 l2465
def t2467 := AffineClosure.negative t2465 l2465
def l2467 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t2468 := AffineClosure.positive t2467 l2467
def l2468 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,1,-1,1,-1,1,1]
def t2469 := AffineClosure.positive t2468 l2468
def l2469 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2470 := AffineClosure.positive t2469 l2469
def t2471 := AffineClosure.negative t2469 l2469
def l2471 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2472 := AffineClosure.positive t2471 l2471
def t2473 := AffineClosure.negative t2471 l2471
def t2474 := AffineClosure.negative t2468 l2468
def t2475 := AffineClosure.negative t2467 l2467
def t2476 := AffineClosure.negative t2464 l2464
def t2477 := AffineClosure.negative t2411 l2411
def l2477 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t2478 := AffineClosure.positive t2477 l2477
def l2478 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t2479 := AffineClosure.positive t2478 l2478
def t2480 := AffineClosure.negative t2478 l2478
def l2480 : Linear 13 := ![1,-1,1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t2481 := AffineClosure.positive t2480 l2480
def l2481 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2482 := AffineClosure.positive t2481 l2481
def t2483 := AffineClosure.negative t2481 l2481
def t2484 := AffineClosure.negative t2480 l2480
def t2485 := AffineClosure.negative t2477 l2477
def l2485 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t2486 := AffineClosure.positive t2485 l2485
def t2487 := AffineClosure.negative t2485 l2485
def t2488 := AffineClosure.negative t2410 l2410
def l2488 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t2489 := AffineClosure.positive t2488 l2488
def l2489 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,1,1,1,-1]
def t2490 := AffineClosure.positive t2489 l2489
def l2490 : Linear 13 := ![-1,1,1,1,-1,1,1,1,-1,1,-1,-1,1]
def t2491 := AffineClosure.positive t2490 l2490
def l2491 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2492 := AffineClosure.positive t2491 l2491
def t2493 := AffineClosure.negative t2491 l2491
def t2494 := AffineClosure.negative t2490 l2490
def l2494 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2495 := AffineClosure.positive t2494 l2494
def t2496 := AffineClosure.negative t2494 l2494
def t2497 := AffineClosure.negative t2489 l2489
def t2498 := AffineClosure.negative t2488 l2488
def l2498 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,-1,-1,1]
def t2499 := AffineClosure.positive t2498 l2498
def l2499 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t2500 := AffineClosure.positive t2499 l2499
def l2500 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2501 := AffineClosure.positive t2500 l2500
def t2502 := AffineClosure.negative t2500 l2500
def l2502 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2503 := AffineClosure.positive t2502 l2502
def t2504 := AffineClosure.negative t2502 l2502
def t2505 := AffineClosure.negative t2499 l2499
def l2505 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t2506 := AffineClosure.positive t2505 l2505
def t2507 := AffineClosure.negative t2505 l2505
def t2508 := AffineClosure.negative t2498 l2498
def l2508 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2509 := AffineClosure.positive t2508 l2508
def t2510 := AffineClosure.negative t2508 l2508
def t2511 := AffineClosure.negative t2409 l2409
def l2511 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t2512 := AffineClosure.positive t2511 l2511
def t2513 := AffineClosure.negative t2511 l2511
end W113Vega13.C08

namespace W113Vega13.C08.N2416
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2416.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,48177,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x62e2f,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,19179,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,28689,0x111011000021,[.raw 2 0x3575ffd 6 0x12f02013002]⟩,⟨2,0x4802d,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,48489,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13602013102]⟩,⟨2,39935,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0x1c350,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2416.length) := [(10201,0,0),(16949,0,1),(14702,0,2),(18020,0,3),(16936,0,4),(17553,0,5),(17102,0,6),(17518,0,7),(16663,0,8),(16253,0,9),(15576,0,10),(17149,0,11),(16211,0,12),(8537,1,1),(17253,1,2),(17061,1,3),(16899,1,4),(17090,1,5),(17111,1,6),(17065,1,7),(17002,1,8),(16978,1,9),(16975,1,10),(17050,1,11),(16886,1,12),(9269,2,2),(16224,2,3),(16898,2,4),(16730,2,5),(17186,2,6),(16587,2,7),(17057,2,8),(17837,2,9),(18458,2,10),(16856,2,11),(17255,2,12),(9225,3,3),(15804,3,4),(17942,3,5),(17346,3,6),(17901,3,7),(16953,3,8),(16355,3,9),(15720,3,10),(17620,3,11),(16577,3,12),(36184,3,25),(17398,3,32),(0x164d40,3,35),(0x2a51ca,3,36),(9013,4,4),(16229,4,5),(16749,4,6),(16359,4,7),(16911,4,8),(17607,4,9),(17896,4,10),(16602,4,11),(17663,4,12),(8702,5,5),(17154,5,6),(17542,5,7),(17112,5,8),(16567,5,9),(16504,5,10),(17208,5,11),(16636,5,12),(8553,6,6),(17177,6,7),(17004,6,8),(16775,6,9),(16957,6,10),(17030,6,11),(16654,6,12),(8725,7,7),(17136,7,8),(16780,7,9),(16342,7,10),(17190,7,11),(16702,7,12),(8586,8,8),(16988,8,9),(16657,8,10),(17391,8,11),(17432,8,12),(8430,9,9),(17405,9,10),(17057,9,11),(17370,9,12),(0x4bfedf,9,46),(9093,10,10),(16877,10,11),(17011,10,12),(65173,10,43),(8351,11,11),(16805,11,12),(8897,12,12),(19707,17,24),(93962,17,45),(0x5b39b,17,48),(69762,17,54),(63459,24,24),(71781,24,48),(0x50f60,24,52),(32911,24,55),(0x39d11,24,57),(0x2ba4d,25,34),(0x836bb,25,44),(71614,25,50),(44013,25,55),(107,28,43),(591,29,42),(0xbcbae,29,55),(22731,29,56),(25994,29,57),(18368,32,43),(0x7a7a1,32,47),(27285,32,50),(0x212c4,32,53),(0x18f59,32,57),(0x2fdf09,34,36),(4006,34,43),(0xdf98a,34,46),(0x105fed,34,48),(0xa30bb,34,54),(0x1d0c3,35,39),(49223,35,43),(0xc221d,35,47),(0x2fff2,36,47),(0x40820,36,50),(0x28ffc,36,51),(0x11f9bb,36,53),(0x11d125,36,57),(36356,37,43),(2275,38,43),(43177,38,55),(74881,39,42),(0x74742,39,51),(0x9b35a,39,52),(0x101047,39,56),(3655,40,43),(0x28b11,43,50),(2470,43,52),(46117,43,56),(0x2041d,43,57),(0x5c845,44,44),(48277,44,46),(0x13158e,44,56),(7633,45,51),(0x66fe5,45,55),(0x2bd64a,45,57),(0x446b1,46,50),(0x2d067,46,51),(0xbfda3,46,55),(0x30e35,47,47),(80402,47,55),(0xbc97c,47,56),(54339,48,49),(0x99b97,48,52),(0x1006d0,48,56),(0x2869e,48,57),(0x5238d,50,55),(0x1c119,52,54),(0x7e7c6,53,55),(0x445b2,53,56),(15587,54,55),(0x90a7b,54,56),(0xa8637,55,55),(0x2a9a3,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(539,![38,3,-31,40,-33,23,8,23,3,-16,-33,11,-13]),(1135,![7,-1,-11,16,-6,-4,-3,-6,21,25,15,-40,-8]),(40059,![1,1,2,0,-1,1,1,0,-2,-1,2,0,-4]),(378,![6,5,19,2,-8,6,12,-1,-23,-6,22,-3,-40]),(58,![11,2,20,12,-12,-28,-20,15,15,-40,19,-7,12])]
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
theorem conclusion : AffineWireTree.Solves t2416 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2416

namespace W113Vega13.C08.N2417
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2417
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2417.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x440c78cc20c49bee3c0be,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x309944e044ee2b37b6420,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x6d5bae34d157adb63226,0x111021000011,[.raw 2 0x357dff5 38 0x12f02058a394b3805bc37193005d52d1f2b012a0af8240a20281e141904ec1802ac0f11e31b]⟩,⟨2,0x4cfd347ee1bb76f18091e,0x1000120111100,[.raw 2 0x1fdf55f 38 0x58a394b3805bc37193005d52d1f2b012a0af8240a20281e141904ec1802ac0f11e31b012f02]⟩,⟨2,0x115e6d4c2ab3243275a0a,0x100102111100,[.raw 2 0x37df55f 8 0x139020204012e02]⟩,⟨2,0x669b28f1aa4fb0a59698,0x100101210001,[.raw 2 0x37dddfd 13 0x1939012b012a1907012d020904]⟩,⟨2,0x6f9c867d228ea89254aa,0x1011010200111,[.raw 2 0x1d77fd5 21 0x19351932012b012a32220a16141514146411013902]⟩,⟨2,0x27dadcf633188db6135dc,0x1011012000111,[.raw 2 0x1d77fd5 26 0x1963701962e062b01260a2132200a153c143c0e02c513013902]⟩,⟨2,0x4f9937869297fed4d846,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13602013102]⟩,⟨2,0x1ca3d9608317694d71796,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1039244a238de10be0a1a,0x110101211000,[.raw 2 0x35ddd7f 10 0x139020a040137022204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2417.length) := [(0x1c89722e46a5d008e906,3,42),(0xd8ff4c1126af367693b8,12,43),(0x1605ba313bd073a064de4,13,50),(0x2c8703cca09210d7f8d6a,13,56),(0x4318f2f9949c1016740,14,31),(0x152b4827196beee5d1b9c,14,45),(0x341e4feca5f42220fa9e,14,47),(0x11783e0668cd8d4301dae,14,53),(0x475a83418f9029fa14f82,14,55),(0x6ab5771892a55faee52e,15,43),(0xf64223b2e6a47e7abf48,15,45),(0x72648830b9ff46cc5da0,16,16),(0x125f1cc62f29c799d158,16,43),(0x25222db36ac8f6c1a1f4a,16,45),(0x5071aa5d3bc77d319344c,16,48),(0x16bda8466881ebabb854e,16,53),(0x289cf4216f00910b83900,16,56),(0x717e241bdc1aab07cec24,17,36),(0x28180b36aa6aee7f9f9a2,17,48),(0x3ba2d8927edf0cfeac6cc,17,57),(0x1183deb836751941f4434,18,39),(0x632a31d7b571a4f93532a,18,55),(0x6728e753198cbada070b6,18,57),(0x2c9a72bf1bacde174102,19,43),(0x18ba3ba810688ca268c8c,20,20),(0x2deb7f0baed0d1668d72,20,43),(0x5f4ee40dd618bcd060c18,20,45),(0x6603d66acf601903b1aac,20,48),(0x1507a57aef22324ff65fc,21,29),(0xf2cfcf663d0bcc4e5ecc,22,22),(0x676fb6a50c8e2b341ab8,22,43),(0x6b298d9d1e3c16ebd430c,22,46),(0x5cc30ee9bf1ad66db9c5e,22,47),(0x161fa755f92ace31e28dc,22,55),(0x21e1164afe02862eda70,23,29),(0x1ce5b965e66f6a29a71d8,24,24),(0x8f8de405786e05216360,24,25),(0x2eef6f1f206ada9ed476,24,38),(0x1ffe24d13fd4bed9712,24,41),(0xf9543c5b574e8fae65e,24,42),(0x734c3ae7b17de128aae2c,24,46),(0x8c4941a3ab0d1a08fba0a,24,48),(0x6e9e54ec07af813c0cc20,24,52),(0x511db572b1c5653b63282,25,50),(0x1133aa322711fb061ebda,26,46),(0x5d8c48c3698197bb469cc,26,56),(0x1a1e086a87d76a50dc9d2,27,55),(0x51bd24ee6ed8ba230ef46,27,57),(0xa4847fec5722f9dc683d6,28,57),(0x25636903bf3eae2b0ce00,29,32),(0x444c985db3a93beab34ac,29,36),(0x398ad589ba6fdfec0d2e,29,43),(0x3f2bd0e85d4aa4decfa36,29,45),(0x69f1fbbd1dfc080a8fa16,29,46),(0x65bc20ba8f8ea36e44372,29,55),(0x7ff71472c96874e1e68f8,29,56),(0x64bc96b761ba9a1c3a920,29,57),(0x15edeb91fd61d76a35332,30,56),(0x16c54d2e6a564e2ebf60,31,32),(0x34bf2339751dd44bbe,31,42),(0x45f78713f65de1cc9774a,31,49),(0x6312d1f5b622e922fdf8,31,51),(0x879d94cc67ec26878998,31,53),(0x30c31362478a10c4f4b4,33,56),(0xfedb41a5526fb4088dff,39,42),(0x9c091340bf09fc4c7a1,40,43),(0x4aca06d1b8d7141408b6,40,47),(0x13a2c53d7129b41f5bd,41,43),(0x1c6bb04097ed0f94308d,41,53),(0x3597576a620a7af0f62,42,48),(0x4daef123db4ea90d8c95,42,53),(0x3a842fec4f73574a3748,42,55),(0xe74badb4ef98b1fc5772,43,48),(0x9911eda5ca7b47d8cdc4,43,50),(0x31b8ea98521176afc1ba,43,52),(0x2759b681eb65c5bed8700,46,53),(0x48f87bae3e0d861ba2,47,47),(0x63c22635d914b99132784,47,52),(0x548ed30d13d37286f5755,48,56),(0xe118a3d2630a59f12219,50,56),(0xc49dd9dd1c6cd48286557,53,56)]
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
theorem conclusion : AffineWireTree.Solves t2417 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2417

namespace W113Vega13.C08.N2419
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2419.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x550ce,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x4c559,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,60078,0x1101001211001,[.raw 2 0x177dd7d 12 0x13401320131060138022404]⟩,⟨2,7009,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x1e501,0x111011000021,[.raw 2 0x3575ffd 6 0x12f02013002]⟩,⟨2,18379,0x1001001211001,[.raw 2 0x1f7dd7d 12 0x13402013801320131022408]⟩,⟨2,89307,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,14042,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13602013102]⟩,⟨2,147,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,2180,0x210110101100,[.raw 2 0x3dd775f 6 0x13102013202]⟩,⟨2,23666,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2419.length) := [(13215,0,0),(26760,0,1),(26368,0,2),(25426,0,3),(26278,0,4),(25236,0,5),(25683,0,6),(25510,0,7),(25675,0,8),(25764,0,9),(25769,0,10),(25600,0,11),(25652,0,12),(12726,1,1),(25734,1,2),(25693,1,3),(26992,1,4),(25624,1,5),(25773,1,6),(25798,1,7),(25741,1,8),(25794,1,9),(25837,1,10),(25732,1,11),(25850,1,12),(0x9a3e6,1,52),(12772,2,2),(26133,2,3),(26087,2,4),(26263,2,5),(25945,2,6),(25988,2,7),(25939,2,8),(25885,2,9),(25753,2,10),(26000,2,11),(25893,2,12),(13067,3,3),(25837,3,4),(26043,3,5),(26061,3,6),(26165,3,7),(26083,3,8),(26071,3,9),(26226,3,10),(26082,3,11),(26161,3,12),(0xb6193,3,18),(57721,3,42),(12595,3,43),(0x27505,3,55),(12691,4,4),(26064,4,5),(25820,4,6),(25724,4,7),(25774,4,8),(25787,4,9),(25526,4,10),(25823,4,11),(25635,4,12),(12861,5,5),(26074,5,6),(26086,5,7),(26160,5,8),(26137,5,9),(26416,5,10),(26053,5,11),(26241,5,12),(13012,6,6),(26127,6,7),(26102,6,8),(26080,6,9),(26130,6,10),(26105,6,11),(26136,6,12),(13060,7,7),(26113,7,8),(26092,7,9),(26151,7,10),(26146,7,11),(26140,7,12),(13066,8,8),(26082,8,9),(26118,8,10),(26094,8,11),(26084,8,12),(13032,9,9),(26080,9,10),(26080,9,11),(26068,9,12),(0x88080,9,46),(12979,10,10),(26159,10,11),(26064,10,12),(13073,11,11),(26129,11,12),(0x56de3b,11,36),(0x476bf,11,46),(13027,12,12),(0x1e1d9,12,43),(0x1fdcb8,12,56),(22967,14,43),(0x1c8b8,14,56),(5365,15,43),(10325,17,43),(0x202e1,17,48),(3927,18,39),(73089,18,45),(0x52a70,18,48),(0x82350,18,54),(52017,18,56),(16243,24,24),(0x750b9,24,46),(0x1e272,24,50),(0x2b839,24,52),(0x6f1b4,24,55),(0x1c728,25,50),(0x1b71c,27,46),(0x20a0a,29,35),(5143,29,42),(17865,29,43),(0x3ce19,29,47),(0x22ef3,29,49),(0xcbae4,29,55),(50355,31,32),(14107,32,43),(0x57a53,32,47),(20612,32,55),(0x1c5ab,32,56),(8576,33,43),(0x30db1a,34,36),(0x804c0,34,46),(0x18e6b9,36,44),(0x11309c,36,49),(0x11c039,36,51),(0x55efe,36,52),(0x3fd40a,36,57),(1674,38,43),(37247,38,55),(5090,40,43),(4575,42,56),(74189,43,50),(17566,43,53),(72912,43,57),(0x8e380,45,49),(0x8423f,45,51),(0xa8e15,45,53),(0xa26a4,45,55),(0x271091,45,57),(0x3f7fa,46,50),(0x186a23,46,51),(72759,46,55),(0x6efc5,46,56),(0x2dbe4,46,57),(0x7d1d1,47,47),(84007,47,51),(0x7f601,47,52),(39545,48,53),(0x6fc95,50,52),(0x33118,50,54),(0x1f54e,50,55),(0x8cab4,52,56),(27042,54,57),(0x104059,55,57),(0xab500,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(412,![29,12,-30,14,-28,40,2,3,-2,-5,-27,5,-10]),(0x26aed,![0,1,2,1,0,-1,1,0,-2,-2,-1,4,-1]),(273,![1,8,16,9,2,-11,6,5,-23,-23,-10,40,-6]),(0x24f31,![1,-1,-4,2,-1,3,1,2,0,1,-2,-1,-1]),(1485,![7,0,13,-8,-10,6,29,-2,-11,-21,3,22,-40]),(60298,![1,1,-2,4,1,0,0,-3,1,-3,0,3,2])]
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
theorem conclusion : AffineWireTree.Solves t2419 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2419

namespace W113Vega13.C08.N2420
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2420
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2420.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2d1b29e9ec628ec283bc,0x111021000011,[.raw 2 0x357dff5 27 0x12f0246394b370530462d032b018c24021e3a180217200f01e115]⟩,⟨2,0x3db9a3f98814cb660894,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3f8da913c6fb96873290,0x1000120111100,[.raw 2 0x1fdf55f 27 0x46394b370530462d032b018c24021e3a180217200f01e115012f02]⟩,⟨2,0x40a3dcfba98ad3a1051c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x56033adb6a5c647b710,0x1011012000011,[.raw 2 0x1d77ff5 27 0x12e025039143828371435143314311430012b0820021e12116917]⟩,⟨2,0x97fdf176146ef7b1e40,0x1100101010021,[.raw 2 0x17dddfd 10 0x1320224040138020304]⟩,⟨2,0x206aa7a30c8a2bc01b14,0x1100101210001,[.raw 2 0x17dddfd 15 0x1939012b012a320c19090138020304]⟩,⟨2,0x14ca572f632f6b5f1e88,0x100102111100,[.raw 2 0x37df55f 27 0x5039143828371435143314311430012b0820021e12116917012e02]⟩,⟨2,0x41c0fadc4e20ea4398,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x131882c57563f2bc0b8,0x100102111000,[.raw 2 0x37df57f 26 0x1390201963701962e062b01260a2132200a153c143c0e02c513]⟩,⟨2,0x24f26980a63df9bb1be0,0x1011012000111,[.raw 2 0x1d77fd5 26 0x1963701962e062b01260a2132200a153c143c0e02c513013902]⟩,⟨2,0x263d05a9a35108f6aef0,0x1011010200111,[.raw 2 0x1d77fd5 26 0x4b3819323230192d072b092a032650160a14140d02ac15013902]⟩,⟨2,0x11572430a5e501b8a7b0,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x83479ac524ab4569efc,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x64967c5494957bd129c,0x1001001211001,[.raw 2 0x1f7dd7d 12 0x13402013801320131022408]⟩,⟨2,0x741d4b1615e386adf94,0x1000101211001,[.raw 2 0x1fddd7d 12 0x13402240401380132013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2420.length) := [(0x3bf52072ed0f0ff9234,3,40),(0xe008d11ddad5685120e8,12,16),(0xc946864a5969f52c80,12,43),(0x5df07ed9978d6ed4b310,13,50),(0x86e2a1fb1391287f2c8,14,16),(0x2c9fd333a54db5745ce0,14,31),(0xf64100a603497ad6600,14,43),(0x23d31a196d8a7d1026c,14,46),(0xa6a913b1f9013560bd9c,14,50),(0x73c89b19ce4edbf7567c,14,55),(0x62450b1323ce5607a4a,15,43),(0x1e2a8b470e67383ca708,16,16),(0x2257feffbb8c71c16600,16,20),(0x6bc9cab2f8a64bcca9a,16,43),(0x2b1638bcd0dbb2c0700c,16,45),(0x2e7bd1e722fbbb8e1114,16,51),(0x3fba29813743f4e85d0,17,31),(0x59729c0054d7bafee148,17,36),(0x4483dd168ab5408fd90,17,55),(0x709338f8f1aef42fccfc,17,57),(0x925ec1d8ee82b462244,18,43),(0x18bed2300873fb4eff9c,18,50),(0x245c640b1ab82f0f0a4,18,54),(0x7d8cbf4d30192d3f7680,18,55),(0x22f88da0ec45f5ec4304,18,56),(0x16759565c2a69b02d25b8,18,57),(0x1050b8f6120ccb3d05f0,20,24),(0xaa9553ceceaf73f727c8,20,48),(0x442ea7afe04b6fa0f72,22,43),(0xf5eeb4c9d90ec839f328,22,46),(0x36bcd0b10a947251898,22,50),(0x16d072b1e5d846f3473c,22,55),(0x2e970ba3ae8c512dd268,24,24),(0x323dd126945e5ef01550,24,45),(0xed32869b8625cae14e08,24,46),(0x969582f5b2402de2a7ec,24,48),(0x673162a9bc9b8f763540,24,52),(0x2092fedd22bdad227f8c,27,55),(0xc8ca67e0df4a49fa7e28,27,57),(0x150d2810e4f14b5f0678,28,31),(0x1b09e377d5702b6399a8,28,55),(0x6d8915baac3daddfaa8,28,57),(0x2c64183d4190505be598,29,32),(0xec77899dee4219ba8850,29,36),(0x4785ade512fcbb52802,29,43),(0x3d1ce3f9511800448130,29,45),(0xc79a7294354d68c3b370,29,46),(0x29ce13bccc9d9ec0008c,29,48),(0x99f8560bfa65f312bb8,29,52),(0xc869f63a82d76874b258,29,55),(0xee93919b4d63584b3f08,29,57),(0x1f6f06da6e6eb6b15d0c,30,51),(0x14df54f1c91051b4130,31,42),(0x18c10406edfd616c506c,31,49),(0x95e40f84d71c79edc30,31,51),(0x1357f696ab38ee34d6c0,32,36),(0x17dca5ee2053c014c6e,32,43),(0x31ce167ae77e45e796cc,32,49),(0x218952e4bb9f64cd7d4,33,43),(0xf0095adb2bcc744878c,36,38),(0x22128048b87627248a490,36,53),(0x2ed744d98338e61a4cf0,36,56),(0x1dab72f1a38a13e4146,40,43),(0xf740943c8f8398a56ae,40,47),(0xc504966e4605fb30aa,40,50),(0x181cd5046bb63120240,40,55),(0x4ae74bc02e81623b632,40,56),(0x25ec3d53c0da0b6ebe2,41,51),(0x119d86b13cf2c0df0d0,42,53),(0x4f8191abc2c4b3a56b0,42,55),(0x4b1d5cefbb99984c5a2,42,56),(0x3399bb5a3bcf99a176,43,43),(0x20c569e967e7adc07525,43,48),(0x18cf792b570fc2197651,43,50),(0x133d72b0c4d69587c09a,46,53),(0xb6d7d409fd5f55adc36,47,52)]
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
theorem conclusion : AffineWireTree.Solves t2420 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2420

namespace W113Vega13.C08.N2427
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2427
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2427.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x377a5ec63cafc39f47cdad08,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13d020204012f02]⟩,⟨2,0x495f072bc4bb7b7fb3ca576a,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13d021939022b022a141f0a1e0a180a0e4b0f]⟩,⟨2,0x4ff12b92cd29666d9fde3bd6,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1a808d267f88b04583fe2d7c,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0x2e42d25ed3df3de14e1d6bf0,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13d02492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0x2c829813867d0787551dae2e,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13602013102]⟩,⟨2,0x3caed9bd1cc4005332b022da,0x110211000111,[.raw 2 0x35f5fd5 19 0x1939022b022a141f0a1e0a180a0e4b0f013d02]⟩,⟨2,0x7b2abfa159f8c97f9823b00,0x112011000111,[.raw 2 0x35f5fd5 8 0x12f020204013d02]⟩,⟨2,0x2baa77c57a650509bd7cf754,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x13c020131020104]⟩,⟨2,0x51b89ae0a27ea68bf4c62f0,0x1101001210001,[.raw 2 0x177ddfd 10 0x13c0132013106012702]⟩,⟨2,0x2420ddfbc5201cb78542ea84,0x112011000011,[.raw 2 0x35f5ff5 8 0x12f02013d020204]⟩,⟨2,0x3fd1d3caea0375d160a12116,0x120100111100,[.raw 2 0x37df55f 21 0x53a0a370a3505300a220620021402111e11012e02]⟩,⟨2,0x18d8759a4fbf757c33d0b1c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x29b78edf0b6a2e6637462efa,0x1001010120101,[.raw 2 0x1f777dd 23 0x193c1935022b022a32230a1a1e180a0e64110139020304]⟩,⟨2,0x349f36bce4196dcd5ce771e,0x110101021010,[.raw 2 0x35ddf77 23 0x139020304193c1935022b022a32230a1a1e180a0e6411]⟩,⟨2,0x2363647be3155cfdad5a23fc,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2427.length) := [(0x2554955f9b1681aebc86eb9e,3,40),(0x8d6d8dc8268c3de29b91b76,13,43),(0xc130959f6304f714bf3cfd20,13,50),(0x1438f4c93da800928f6fed08,14,22),(0xa1d4f8bd3be60ac60fc07e,14,43),(0x59e780b4f360d95dab9ae8b0,14,47),(0x217556d63084ca95432cdc80,15,58),(0x244f56dccfbf40ff50f6e91c,16,16),(0xaa508abf819b367638ddda0,16,43),(0xb92841a90d1b65670b62f77e,16,45),(0x2c90efc39798643248627404,16,48),(0x30a0dfcb77ed4bd919a14bd4,16,50),(0x4e13ebecda201d000a2ad954,16,53),(0x392368325ac0bdad53bc2cbe,16,58),(0x1494a0532cd6ec278b745d58,17,35),(0x633af9957cd2eb28e1fced2a,17,48),(0x59909bde121903fff3418378,17,60),(0x587aa59a498f9d04c871d3a,18,43),(0x46fda85c6e4f9e6917a77148,18,48),(0x19771bf00f2b586fd55379a0,18,57),(0x33ef714abe83f2fb169d7bc,19,32),(0x1385bc8e1f50c0a1520ff55c,19,50),(0x4f79770d280f818396cb8fde,22,46),(0x22efcb2070eaba0fd1502d7e,22,48),(0x46947324cb7fef7371c1344a,22,54),(0x5ce43155d3504a98609b65c,22,56),(0x90bf433e9121ebfac2e765c,22,57),(0x6d1c67c82f06a3716256066,23,43),(0x3fda2b2132bfc6222781424c,24,24),(0x9fd886cea0c107f9c18f6fe,24,42),(0x14f2e3d6cb07673d410f0a30,25,32),(0x4417f1ebf69cceeec3f430,25,43),(0x1631d562dd58c6edcf72a076,25,58),(0x8156366e9bed5d35ec40853c,25,59),(0x6952a35b97624c1b45bb006,26,43),(0xad94d41fac48fd8629b1692a,26,45),(0x1f8237f327c9fd87b61e20b8,26,48),(0x8dc8be50f2f3ed3b11e8a068,26,60),(0xa4a819109f57c5cb5045890,27,30),(0x8bf72e9f1a66b400d0bc52a8,28,57),(0x879e98fac7f56588e746cf42,29,60),(0x360f47b264b6d9be64b20fc8,30,30),(0x4f577de9c970364f476ded08,30,31),(0x3cdbb6e0f278fae3927229a,30,43),(0x1402c857bb5b30ed7ff81480,31,39),(0x2edbd69c1fd94026e03198,31,40),(0xf8809812a0a78e37d4c91ec,31,43),(0x23face3162d81c93ad25e8e0,31,47),(0x3d48cf5b9b2d44a650911694,31,55),(0x4c18cbedb06ebdcca9433a20,32,44),(0x45e10b1ff073130679c0e124,32,50),(0x32e08fc6866fa3600012c150,32,59),(0x233a91c2eb015bc3fc9c53a0,33,35),(0xbd4bc03be7b2bb779b6ebe,33,43),(0x27d78ab96ee516fde8f4af4e,35,38),(0x9596f66ce6eb9301dc60c56,35,41),(0x183848f8ba199e29a73573a0,35,42),(0xa725b32b3e8335904f44a8,38,43),(0x7296ebe55626471b90f01a5,38,47),(0x258df361627a9a5b85314a60,38,61),(0x22b347e0e1e9cc7eb6c52819,39,42),(0xd2b654bc301c4106782c33,40,43),(0xc60e524fc99de8539a12651,40,45),(0xa980301ea3b59c99d9e798,41,43),(0x28f7e5bf0665be1f43a1b2e,41,45),(0xea6bd1f43f64d2c244da954,41,47),(0x126d665c100c7a6b2fafabc7,42,47),(0x70c57c83bdba5778fdcc359,42,53),(0x43f2e593d400578adb900f,42,58),(0xabf47173a978a965b05fac5,42,59),(0x128308018ff359f2cec6c10a3,45,58),(0x109885e2039c46ea29e39a99a,46,46),(0x1b19057da09b07f24156729f,50,50),(0x484aa7d73c9e1002be2d07fe,52,52),(0xab3d4b4eae1b9c60460c0d0c,53,53),(0x116907cc552c95a67a5c215f6,56,58)]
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
theorem conclusion : AffineWireTree.Solves t2427 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2427

namespace W113Vega13.C08.N2428
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2428.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x153a2f4437dd2531e96f0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2cd710def1bbd9ea5e00,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0x8f24d7a999afa480b254,0x111021000011,[.raw 2 0x357dff5 33 0x12f02373d193941380a350530412d012b01be246e230220021e0419641801e61b]⟩,⟨2,0xb290cca4e148e0e57c4c,0x1000120111100,[.raw 2 0x1fdf55f 33 0x373d193941380a350530412d012b01be246e230220021e0419641801e61b012f02]⟩,⟨2,0x2241ca16f8e20a17fff0,0x1101001210001,[.raw 2 0x177ddfd 10 0x13c0132013106012702]⟩,⟨2,0xc2e2300b4b7b8e92f8c,0x101101011002,[.raw 2 0x375dd7f 11 0x13b02192d012b012a1907]⟩,⟨2,0x21ac68e0b639120b5450,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x69b888a7ec93a54b1c98,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x13c020131020104]⟩,⟨2,0x69152fb21cef0d663f4,0x1001010120101,[.raw 2 0x1f777dd 23 0x193c1935022b022a32230a1a1e180a0e64110139020304]⟩,⟨2,0x2d018877b85e6e8dd5ac,0x1001010121101,[.raw 2 0x1f7775d 28 0x1e13401fa310b2b01266e1a5a180a170a160a11640e048d15013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2428.length) := [(0x29e0706b380e0d7060fc8,2,60),(0x25e7f4e9000c570dd38e0,6,58),(0x9b59d425b3ce4f67883d8,9,60),(0x783f2c66c26fc7f0dac2,12,43),(0x250aaeec2b6709bbbb04,14,39),(0x23dd8d89c808eaac261c,14,43),(0x1c9100c047d06be21d1d0,14,45),(0xfbf2acdd6784eab9488,14,48),(0x8af032bfe5b7bed1050,14,57),(0x1b27056157b16c278944,16,43),(0x138585d006092f733f6d8,16,45),(0x20999094ec2af595f588,17,39),(0xc481d55484d11d9ed48,17,57),(0xc9c8cbd8f4415a47b018,20,24),(0x46a11b8742cfc5cebe88,24,24),(0x28bd416975276061766a,24,43),(0x1c22170d8b7f67a141de0,24,46),(0x235d616628b80cedd2e4c,24,48),(0x4a40b053749d64b99a10,24,52),(0x1e5842fa567a7c513607c,24,56),(0x36e95d24909845e144b0,24,58),(0x6662cc709a4432327014,24,59),(0x465e7b83a75b5779040c,24,60),(0x772d2a01344a8c6ba500,25,35),(0xfcdd7576158f953e0390,26,60),(0x87f9a6af97b2b908718c,27,60),(0x16423afcb1ba9c6ca1a18,29,60),(0x1a4be6c4fc081ac4d0c38,30,35),(0xe4c054e4eb28399e14e4,31,58),(0x1881ad9003af8f4e60f0,32,57),(0x153dcc3be21f00e78c46c,32,59),(0x190a00dd306807b479c98,32,60),(0x883dfe6d1191ee4f662c,33,60),(0x4d3d075a4e95c997a6c58,34,56),(0xd4b52b7efd2ba605d4b8,35,47),(0x4fa0ca23d787cd2d4e830,35,56),(0x42d2e26d6279bc6df0cb0,36,58),(0x6144f3716d5a9b1ad92,37,43),(0x121c1d9c9b8395785748,39,42),(0x115de8476dffcf2cffe6c,39,60),(0x13a862bb0488772fb93e,40,45),(0x5a29c6206bdb3f8d9dc,42,48),(0x14ae3abdf3f68798658e,43,45),(0xf8f67000b27e51a1544,43,46),(0x31fc606b004c0910dea3,43,50),(0x14e3b07bb9d5a09ae3fa,43,53),(0x3d4620d351682f316243,43,55),(0x4e3486a0b0d9c418e383,43,56),(0x478875176140af54d401,43,60),(0x105f1cb4fbd356a5126a4,44,44),(0x2485898ff74d31ee43724,44,61),(0x3e533ed8bc6a10dd9c82,45,46),(0x412a4520b073428801c24,45,50),(0x1bde5c3f3f9077ef44742,45,55),(0xcc7af1c82aa50d911ec6,45,56),(0xc1322b16409eddd8fde6,45,58),(0x1f546b510f758ab7ce03a,46,46),(0x1d822eefc96bbab18912a,46,48),(0x350bb678b18b1185bd310,46,52),(0x643e22189c464c54b846,46,54),(0x3a3c0d204dab57f2343e6,46,58),(0xed01310dac6cf60b44a0,47,56),(0x1fd8667978276b4c9b2ec,47,61),(0x1f16eca538f27a555cd74,48,55),(0x3a81762a04ffde796a9ba,48,58),(0x175261857c4a78a4dfb54,50,50),(0x117a2290d53ea8fc51f2,50,55),(0x8aca421caa68c365605a,50,56),(0x1bdddf0e7f73dd61023e6,50,57),(0x66583afaf378c7028a28,52,59),(0x85b878c8722bb52c6d2a,54,58),(0x3094db6339626624894ac,54,59),(0x44a388b070e6aaab7a34a,54,60),(0x8dc2d48c9fbec4042412,55,55),(0x7594222acfec6fcfa76a,55,56),(0x10f35a63d78574db02bf6,55,57),(0x41b9bd397105053545a86,56,57),(0xbaac641b35814a5c7abe,56,58),(0x3484490b1ad0f0762bed0,59,59),(0x4608d026f113b42a71d58,59,61),(0x1db595086b2393edbcd24,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2428 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2428

namespace W113Vega13.C08.N2430
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2430
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2430.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x4d90b872ed2312a77936bdc8,0x210010000111,[.raw 2 0x3df7fd5 8 0x13d02012c020c04]⟩,⟨2,0x103c0117ac40d3d9e3d9b376,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13d020c04012c02]⟩,⟨2,0x5d8e23de918c8765cba2c82a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x400091a9c6360dad70cd8c2,0x110010000112,[.raw 2 0x35f7fd7 32 0x13d027d3b323803c2343230022b072a02ac241420321d1e182817461404a619]⟩,⟨2,0x3a6b81e4b73d7de83ac75762,0x110010000121,[.raw 2 0x35f7fdd 10 0x13d020130012e012c06]⟩,⟨2,0x1cbe5965e4a689eb260f7fc4,0x110001020011,[.raw 2 0x35fdff5 28 0x13d0139013406012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x34938365937b17897cb388fa,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x2f41fc9f78bab4e4a1825fa2,0x1000120111100,[.raw 2 0x1fdf55f 19 0x53d0538052d0a240220021906180f0f012f02]⟩,⟨2,0x2d208c056a745f524e64948a,0x120100111100,[.raw 2 0x37df55f 33 0x48d3d193a04a637152b012a01f0200a1d141a01d21401d211140f08fe17012e02]⟩,⟨2,0x1dad90245dea7e4dfbc01630,0x101101012001,[.raw 2 0x375ddfd 6 0x13b02012d02]⟩,⟨2,0x1621e1eed5b1235df93e2b3c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x93b57efe21936eb7fcee98c,0x1011021000011,[.raw 2 0x1d7dff5 33 0x12e0201c33d19394b380a3705306e2c012b3c246e2306201c1e0819561801b91b]⟩,⟨2,0x1cd6ec0e4530b283c99292a4,0x100120111100,[.raw 2 0x37df55f 33 0x1c33d19394b380a3705306e2c012b3c246e2306201c1e0819561801b91b012e02]⟩,⟨2,0x4ecad3758fcd6d95408de0c,0x100100111120,[.raw 2 0x37df55f 10 0x13d0130012c06012e02]⟩,⟨2,0x2a3d4bcbcc46a884f081b78,0x1001011020011,[.raw 2 0x1f75ff5 33 0x13602048d3d193a04a637152b012a01f0200a1d141a01d21401d211140f08fe17]⟩,⟨2,0xa81fff50627d556a31f77fe,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13602013102]⟩,⟨2,0x60a1a8dff243310245b273a,0x1010010102110,[.raw 2 0x1df77d7 6 0x12d02013b02]⟩,⟨2,0x176647d7851797fa8b69a59e,0x1001001121001,[.raw 2 0x1f7d77d 19 0x13402053d0f390535021b021a041802100f0f]⟩,⟨2,0x9c678dd52f73f8b8447e64e,0x1001010121101,[.raw 2 0x1f7775d 28 0x1e13401fa310b2b01266e1a5a180a170a160a11640e048d15013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2430.length) := [(0x1096796ed36697228551394,13,43),(0x40c3991ec1b8520706a1bd6,13,51),(0x1edf97a9895234a3ef659752,13,61),(0x428b1bc656badb48f0ec388c,14,57),(0x26fb1d7eaceac39735eb9ac,15,43),(0x9af65e9a178c26b00b9441f6,15,48),(0x6309e74981567843ee73dc94,15,61),(0x62b9993431f5a5df16d6310,16,16),(0x5d34819de7823beec41d754,16,43),(0x36bcf25996400269c11672ca,16,48),(0x8376b39f76d3d63edc70cc3e,16,55),(0x339784139785c8e4ff320d0c,16,56),(0x154119588743274e10897034,16,60),(0x2b1d5b223b79f4948c7f5680,17,17),(0x5414683912e86f3bb0581e1a,17,44),(0x4ffb5a406ca6c79dfda496fe,17,57),(0x3a00cd3b76d26dd5c0724d64,19,48),(0x3cbc0ae3d77136b58c698c98,21,24),(0xd51e9351cdd335253f57f8e6,21,47),(0xa65d5749b23af0b068433488,22,45),(0x883a0d02a299c63d0f46366c,22,46),(0x1d061fccc716741dcc01a8b0,22,57),(0x185db7f081e33ada5fc0f7e0,23,24),(0xf0ac0c6cb8a343d2f946802,23,39),(0x2a785b4d55df6130277d9414,24,24),(0x19fd659775a2005f66f5b6d4,24,32),(0x287ddb6409292ef38bfe3056,24,52),(0xb17cf251eecc8b2d4e47e20,25,27),(0x4f294fa7bb059671a3182d2,25,43),(0x18496071c4031dde187acbc8,25,58),(0x3fda311ff720e8481376197c,25,59),(0x56e0527be52d34081fd4fcf6,26,48),(0x40d010a1f60fc30a8259b50,26,52),(0x68a6e5ba2f3a428f823d8c32,26,56),(0x804b3d386fad195312891b6,26,57),(0x5155e731ef4ac7f18d40ca4,27,46),(0x693d2f4b74edbb20bba6250,29,32),(0xb2fb73a4be0ecc6660931288,29,52),(0x1e22b4c09a4a045ee03f1b68,30,39),(0x3738005771640acbcda2ebe,30,43),(0x143a1fa4763d69ebe8b13768,31,31),(0x6f37390857b43481cd06b770,31,47),(0x6d5c5b71131b0d214eab0f4,31,61),(0x11603085328cd944108af21e0,32,44),(0x145bffbfa14cc06fa433c682,33,55),(0x62218c62c7b2e7915c05b820,33,57),(0x453a8831e04b99276a50c20c,33,60),(0xe1a2b24951f377243e0437c,33,61),(0x7f2d28d12b3fbbabb246980,36,40),(0x5eb98f1369cb4e99aea038,36,42),(0xdcfc2b9773e7e5f2fabab,38,43),(0x45e76c10faf74c5d51c3928,38,61),(0x3989a19c4ab4f5a59c9cde6,39,40),(0x14c9378721463a947e4b5158,39,42),(0x1daf120c73fa64992562734,40,43),(0x3287a2940e0f061157fab28,40,46),(0x274698682910858816deb9,40,52),(0x947b26df3087867141a6e94,40,59),(0x575b67e83d7787d802a6d4b,40,61),(0x28c1f47cbe1e0b18c56d34,41,43),(0x52eb8adee5cbd5f6bd3fb31,41,48),(0x499d1b1f163d0fc6463c718,41,51),(0x51262bc4ee8172a1bffa9b4,41,52),(0x347cec1e8e9dde889c370f5,41,56),(0x1f93dfa89286001b08073a1,42,44),(0x9729dd9b1739ba20a1732e7,42,57),(0x4f2e25beb261dca48f7af68,43,44),(0x1e6d0a0117145354cabf484b,43,50),(0xc9c74c4d98a6cfceef5fc91,43,55),(0x5982341f5bab99fe2d5f67b,43,57),(0x3a35006e0c767fb54825c262,50,50),(0x75e3fcfc11b34ed5b7913707,56,58),(0x29f580d44ce928a919e65e7,57,58)]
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
theorem conclusion : AffineWireTree.Solves t2430 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2430

namespace W113Vega13.C08.N2432
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2432.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x2c60fa1cd71e864666d06ca,0x1001200111000,[.raw 2 0x1f7f57f 19 0x13e021939022b022a141f0a1e0a180a0e4b0f]⟩,⟨2,0xc7de6611688f090bec7a8ca,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13e02492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x643de36fb608174395e0292,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13e02012f020204]⟩,⟨2,0xa60548c622959883c21e1f8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13e020204012f02]⟩,⟨2,0xf3c273ef72dcec3a92ce2ca,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x6ab80076fde2455318f1d62,0x110211000111,[.raw 2 0x35f5fd5 19 0x1939022b022a141f0a1e0a180a0e4b0f013e02]⟩,⟨2,0x311a64e672bf601a26db60,0x112011000111,[.raw 2 0x35f5fd5 8 0x12f020204013e02]⟩,⟨2,0x412271c419fc1e59b688a58,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0xe87e04b9af6d76137ab9c1c,0x120100111100,[.raw 2 0x37df55f 21 0x53a0a370a3505300a220620021402111e11012e02]⟩,⟨2,0xb7786bdacc0439cecda566e,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13602013102]⟩,⟨2,0x5f0bfcf126f8510205e9f4a,0x1001200110001,[.raw 2 0x1f7f5fd 13 0x193e012b012a1907013c020604]⟩,⟨2,0x28d2678fa321ed2d03e5ea0,0x112011000011,[.raw 2 0x35f5ff5 8 0x12f02013e020204]⟩,⟨2,0x1c9a72f0bdb205cc5093f24,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x43fbc28ea0d9ad2bd9237b8,0x120100111000,[.raw 2 0x37df57f 8 0x13702012e020204]⟩,⟨2,0x75be3fc1840e700593cff6e,0x110210000111,[.raw 2 0x35f7fd5 11 0x193c012b012a1907013d02]⟩,⟨2,0x407861ddb4ec8bce4ed4962,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12e02053a0a370a3505300a220620021402111e11]⟩,⟨2,0xc7a901ace250ffd5c9809c,0x110110002110,[.raw 2 0x35d7fd7 6 0x13c02013402]⟩,⟨2,0x6a3ec1d50baa60cecd77e82,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x16354655cd637cb57ada3e4,0x1001010120101,[.raw 2 0x1f777dd 25 0xd2b072a012602ac230a1a78183c0e02c50f013c0139013406]⟩,⟨2,0xfda20564cb3bad3435616c,0x1010010020111,[.raw 2 0x1df7fd5 35 0x3a9391930192e04f12d332b012a02de240a1f01aa1850140a0f02ca0e06d219012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2432.length) := [(0x257f63b890a965b6a7bf48c,13,14),(0x1e0a2e926e7aa57a391a44e,13,43),(0x20c19cf044276b2308bc429e,13,50),(0xbde40b2a32d2db1b769cc6c,14,14),(0x8f043eb3b47a1cfd92e3bb4,14,47),(0x189052e0e11bc0648b0af30,15,43),(0x8d7d71ad44926355bb6235c,15,60),(0x67ab808f4e82e52995e2868,16,16),(0x2e537a1ca63cb4b5fd6de92,16,43),(0x959c0cb6d32a906c554cb40,16,45),(0x1e5fae985b1dab3bfc44a298,16,60),(0x225b93fea1ac86bc2357958,17,17),(0x10f91cb59a0d30182c22040,17,32),(0x14244b202690629a88e44fd2,17,48),(0x89986764b45c7db4edc2fa,18,43),(0x1964605c37a077e944d47206,18,48),(0x65c4f9d080ed9bac927ec46,18,50),(0x10441f26c0fe90f7613a8fc,19,32),(0x1ccbe102c593e0af66ea6250,19,35),(0x115d8bfffd377a0c42d397e,19,43),(0x12b6b3b0e2a45df85b30d02,19,50),(0xc0d446e5114a1f5c5e5045a,21,62),(0x28cf3d2944e08205bb28224e,22,45),(0x39d5be349b84bea5399bcac,22,46),(0x1330ca3664a0c84613b54030,22,56),(0xded9d3786ea55bff81f9182,23,62),(0x24ee44cb401ed3d46ad4294,24,24),(0x2e3710a0e1b9be3ca42285c,24,32),(0x14affeec135b05618fe7d54,24,42),(0x5a80b4803715a3beb9cdd5c,25,27),(0x70ae1dff15ae3500623cebe,25,58),(0x15cfc22d36f5acb2bd5d9314,25,59),(0x24523cad0cfb9632e4a8a0,26,32),(0x1f25ccafda51daa76f5ce02,26,43),(0x1ab2685a7aa7957ad7d2c262,26,45),(0x35507d4dfc7bd9356d2a5b8,26,48),(0x27343aa0951ad9ae06d1a28,26,56),(0x17aeecdca48e612d45d17e0,27,43),(0x25763e53fb5738d4c66cb7a,27,46),(0x1078c919eac8c150d27ef30,28,43),(0x4b2d516f04c5bbb1aea2db8,29,32),(0x6342e5f80144e9e00d9c24c,29,46),(0xbcb5db7112a3febb89c3564,30,30),(0x10119cdef0108e5054ef9464,30,31),(0x11efa8de299b78d0f636134,30,43),(0x5fa9ce80f6132acbd0a9f3c,30,60),(0x1cd5787edf109b8cac1e402,31,43),(0xb6faf887bea3aa4ab29c2a2,31,55),(0x8a125f302e9729db737e74c,31,57),(0x29e75f44a15c324ce83d121e,32,44),(0x19b009a2f29c7d4b618e6b4,32,50),(0x87e103b9fa06cb876587c28,33,35),(0x623e9426a479cd1ca7960,33,43),(0x40aa0927aabbe8cc16e73ea,33,55),(0x89c277378f1f6fd7eec779c,35,38),(0x6e386667479c25320e615fe,35,41),(0x3bb9dcd37ac4581d89b0dea,35,42),(0xc3e7f8136b035789255407,38,47),(0x60ad3e332ba54232570b89e,38,62),(0x6416168ca683f8b9b73a80c,39,42),(0x3fa5b8a4b24a1d1a0a064c,40,43),(0xf41ead6f67aab226d83680,40,46),(0x27003077fb7f69cca004c6f,40,60),(0x4c327ca25bb5d59282b547,41,59),(0x32e4bf9a20305df4ae7a4ff,42,47),(0x2d36f3b0e7c736c77b05ff1,42,58),(0x171b268009264002a825529,42,60),(0x23b2187a2ac44771f8ea412a,45,58),(0x16677c7ad99a5852058351ce,46,46),(0x1ea9094923f091c9e91a21a6,46,47),(0x1f94397f78c22eb0b0aafa32,55,56),(0x1c2d47ba60e580a332f63780,56,58)]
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
theorem conclusion : AffineWireTree.Solves t2432 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2432

namespace W113Vega13.C08.N2433
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2433
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2433.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x2a3472984934fbb20f8608bf8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2afcd3caf0562fb811d72dc48,0x110012000111,[.raw 2 0x35f7fd5 6 0x13e02013d02]⟩,⟨2,0x8242a1e3c83497c0e5bd7d8,0x110210000111,[.raw 2 0x35f7fd5 11 0x193c012b012a1907013d02]⟩,⟨2,0x1fe2b988eccc970f84b3b99c4,0x120100111100,[.raw 2 0x37df55f 21 0x53a0a370a3505300a220620021402111e11012e02]⟩,⟨2,0x1c496dcd7bf2ee1e80d67e090,0x1000120111100,[.raw 2 0x1fdf55f 33 0x373e193941380a350530412d012b01be246e230220021e0419641801e61b012f02]⟩,⟨2,0x1b5c0a39598d24ff00c5410d8,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x50976b0c2f7befda2ab4d710,0x111021000011,[.raw 2 0x357dff5 33 0x12f02373e193941380a350530412d012b01be246e230220021e0419641801e61b]⟩,⟨2,0xfd03d49d218bbda285a1402c,0x1001201110001,[.raw 2 0x1f7d5fd 11 0x193d012b012a1907013c02]⟩,⟨2,0x5a21f85d03cb3a16485b3a54,0x101101012001,[.raw 2 0x375ddfd 6 0x13b02012d02]⟩,⟨2,0x15097db5f070b87cb9c5f573c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x60acac4ee8719f8b93adf68,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12e02053a0a370a3505300a220620021402111e11]⟩,⟨2,0x3d1be4fca38b3e0b6ae5430,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xac0fc1b40bf5bf97b17e66d4,0x110210001110,[.raw 2 0x35f7f57 11 0x13c02193d012b012a1907]⟩,⟨2,0x150c13b1272048a0d0b3b44c,0x1001010121101,[.raw 2 0x1f7775d 28 0x1e13401fa310b2b01266e1a5a180a170a160a11640e048d15013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2433.length) := [(0x6ddf3a132e01b717e3357c40,13,43),(0x205e704a99afde68a24509fcc,13,45),(0x5962d8ef207cdcb48cd0606c,14,50),(0xe7c84b80637b3f9d357c3f4,14,57),(0x30323ba43aa2fc940685d890,15,43),(0x4883e3363ffefeb5a61ebb4c,15,48),(0x61470da2da68f28aefda0350,15,60),(0x51515f32ec16da95870749f8,16,43),(0x44cfe1d914b37ff84f91b54c8,16,45),(0x6933c15d55068e8c01a3a1c1c,16,48),(0xfe281e4f53ccd581e96a497e,16,60),(0x12050cc15eeb9c59fa5734860,17,35),(0x3a0fe9bf7fe9c975e0f0dc934,17,50),(0xfac72fa8c47d44325f17ede8,17,57),(0x4bfbcbad73b143baa7628fb4,18,43),(0x13bc57d23516de83d7d6c3cc,19,43),(0x53f50e19e33e6d41f541c8a0,21,34),(0x40a566e5b73c2821cf3c03e0,21,55),(0x2306dc2f66ad17626488212aa,21,58),(0x21c48f8f4802ba10eacfeaa4,22,43),(0x607423fd5641bbec907d14ac0,22,46),(0x17ec1228678dedbcb06a4eb58,23,59),(0x5960ec26bce85345754cc518,24,24),(0xcf61d58db050795b10745c00,24,32),(0x1575f1c6f8a99901bf5b584d0,24,39),(0x4136489c41278414395682b80,24,45),(0x206bbc0530e04c5561fcde34c,24,48),(0xcda54e7857a24ed770ee974,25,43),(0x9119c5748fa31dc227633e62,25,58),(0x1aa9c98b2ca7d53a6c21311c0,25,59),(0xed244a33007ebc3ee65157d0,26,35),(0xb7346860d900a4d2e28b3d08,29,32),(0x143f81aec42f6df7d2d56b8ac,29,48),(0x70974b94719b563e6ba63d2c,29,52),(0x2fca74677f59c0ccbee53768c,29,56),(0x7bad98eab3a84f53249b9a4a,30,60),(0x106672b43cd285e305686dff0,31,44),(0x1837a44b18f324a72f7d38d88,31,47),(0x18d349c63e1d0cfaa4b6fe4f2,31,60),(0x51090e1461c073ffde92d47a0,32,34),(0x102a13fbb2a648f0a609c02c,32,42),(0x705f01961e9f096366de19fd8,32,44),(0x8f31b1c966f0d41f7bd993f8,32,50),(0xe9c13d8e8a51fb84bc7471c0,32,53),(0x9d77cb27890eff547a8b6456,32,60),(0x1157c41ba7f7f277c9e38b38,34,38),(0x9302b12dd3af923e17fb074,34,42),(0x26604427a8a625dce51edfd8,35,42),(0x773016286db18278ae9edb4,36,40),(0x30e6ece94b5b2c1d8782ef00,36,42),(0x19ab83c401deb34cdec241ad,38,58),(0xcb3a7550be5324d68ab57fd,38,60),(0x27b33527da784566f9881c62,39,42),(0x1a81eee89b8f61cb65cf06,40,43),(0x94abe43eb1dded887d62c28,41,45),(0x1f8fda18b08be7af9f4f77ce,41,48),(0x36e5422984c8e21b5e3e64e,42,57),(0x114ec42ff4697383c585a07a,42,60),(0x8c881ea20da3b0cd453bf98,42,62),(0x298ed59709fe0e348dddb3a,43,43),(0x25234d47038f4c277b9d6cec,43,48),(0x3d942c6e9fec130e56bdd6a,43,56),(0x3e19d968d3adfe7bce5010cca,45,55),(0x6bb1befff37a125271cf2ff45,45,58),(0x5c2c1d958d3b1f852f1377a98,46,46),(0x142f51f4c2ef08dc6fffcab85,46,58),(0x1fe148cfa722fe193b715ded8,48,50),(0x203a13f7196eb3b93ef68f4b4,48,53),(0x3493381165a0a68e4bf3c6166,48,55),(0x321a30e2846505d2df559210c,50,50),(0x22c60013c5d9dfc4d15e7a74a,52,59),(0x4326d9c7c61e368bf5cd18450,53,62),(0x70cc548d5305429b64f5d5944,55,56),(0x12c7f43af1348533e5c8a3c41,56,58),(0x4f608f0d49d4aa440088763cc,56,59),(0xda558a2ff5323e20950f9b63,57,58),(0x123fc712a87815fe5fb2b1ec4e,60,62),(0xb3d0f9a3a1cce8f635ec9e056,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2433 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2433

namespace W113Vega13.C08.N2436
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2436
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2436.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xe31ea13721986eea87454b9a,0x210010000111,[.raw 2 0x3df7fd5 27 0x13d02053b0f38053705340f32052d192c0a250218041404112d17]⟩,⟨2,0x3cef191c3b52e1d41e74d6dc,0x110010000112,[.raw 2 0x35f7fd7 29 0x13d02053a05386e340f33052c012a5a24101d10180817081404127d19]⟩,⟨2,0x43d631928e328b63094342a2,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xb7b0437c5c9485666f8ab9ce,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x15b77aaaea7fcd0f63546860,0x110010000121,[.raw 2 0x35f7fdd 10 0x13d020130012e012c06]⟩,⟨2,0x411cf8a03877534be185c8bc,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13c02012c02]⟩,⟨2,0x5e288649ba88dcb9de6c0f8e,0x110001020011,[.raw 2 0x35fdff5 28 0x13d0139013406012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xfc460e01722ef646a27b00c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2cebabae5ef8a037089094d6,0x100101211001,[.raw 2 0x37ddd7d 16 0x13d0134012c022408013c013b012c06]⟩,⟨2,0x30fdbf93619124a250297eea,0x2100101011001,[.raw 2 0x37ddd7d 10 0x13802013c013b012c06]⟩,⟨2,0x6e584e50a79aa6241a6cd1a8,0x1000120111100,[.raw 2 0x1fdf55f 26 0x5f3b64380530042b021f281e021952180215040f01d215012f02]⟩,⟨2,0x5355a0de063de356e5fdfd0,0x100100111120,[.raw 2 0x37df55f 10 0x13d0130012c06012e02]⟩,⟨2,0x686e331c9e6e347907ba3ac8,0x120100111100,[.raw 2 0x37df55f 35 0x1af3d01af3b01e13a039037072b022a01c820141d281a46184611280f078419012e02]⟩,⟨2,0x40d68050d03ddd75b744ac2c,0x1011021000011,[.raw 2 0x1d7dff5 30 0x12e02018c3d3c3b413801872c032b1e1e0219381802110210020f019117]⟩,⟨2,0xd329d05039c268b5529f9d6,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13602013102]⟩,⟨2,0x4ab4a78a50bb5a08480733a6,0x1001001211001,[.raw 2 0x1f7dd7d 28 0x134025a3d143b4139232c032a0f2714246e22121e1a180210019617]⟩,⟨2,0x46e327c6391076d42c02ed0,0x1001011020011,[.raw 2 0x1f75ff5 35 0x1360201af3d01af3b01e13a039037072b022a01c820141d281a46184611280f078419]⟩,⟨2,0x88b10dcfb76d5202f39569e,0x110110200110,[.raw 2 0x35d7fd7 28 0x5a3d143b4139232c032a0f2714246e22121e1a180210019617013402]⟩,⟨2,0x4991fcfda8d0e65c202f85c,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x59d89fabbd301fba3046ae4,0x1021010101101,[.raw 2 0x1f7775d 10 0x13c0134013106013902]⟩,⟨2,0x27e58fb34a43f39a3e4def36,0x1000100121110,[.raw 2 0x1fdf757 11 0x13002192f012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2436.length) := [(0x97f04fa44f28e43b28c6c64,3,40),(0xda1d8f965db4e7422479986,3,41),(0x115a8a1bfaa275bb4a870eae,13,43),(0x3f4038a3cef781984ea43c12,13,45),(0x55543fef61f771e7d2260206,13,51),(0x63c9e6720708a33906b79652,13,61),(0x5fbeddfb766c32801322435e,15,48),(0x17ee558237eff22dd5b526dda,15,61),(0x63048428068e3b134182950,16,16),(0xe4fa6392a5d52825ee4fdac,16,43),(0x14d90c17bff7b55f90a8d7f84,16,48),(0x2f87e5ea7d6c7bc9c084591e,16,50),(0x118a0068d67e54f0513c1ccba,16,55),(0xb7a073af9b87397347ce5742,16,58),(0xacdb9f0a9bdbdbcda8e8714,16,61),(0x2130f8e7ca5e900faec915b8,17,17),(0x10f52a4034931e22d75440106,17,48),(0x5b31370a9b5cc08850c34d94,17,57),(0x11b3f8fc794ecd4aad7fce14,18,43),(0x14032ea33451ead23442b8946,18,44),(0x1b0d27360a847dbe7d94792e,18,50),(0x239fa2974cba35b68d495624,18,56),(0x294ecf479420ffc835a2bca,19,44),(0x5ee9c38615fd8c67c4fd80,19,48),(0xe9b4fbf3a2685d0eb781b3e,19,50),(0x22cb1513300ae732b19fd032,19,56),(0x81f14bb0b5d53c3e514ab4c6,21,47),(0x149ede07be10fd1d0ccdd1d38,22,45),(0xd83ac301eea3629ca6881e08,22,46),(0x6fb52f3cdfb84bcd79f6110,23,23),(0x2d7a58f5006bbf89fd657496,23,44),(0x7b5416ad1436ae125990e5dc,24,24),(0x3c4094aab3898fecaeef140,24,32),(0x3a4d36dc7f181339a3127ec,24,42),(0xac9d01b38e42f7ffb483884,25,43),(0x547463a74fe76e561c50017c,25,58),(0x21e3f6584846d44294f5d65e,26,45),(0x8596aa6bfc23809f4a39a6a4,26,48),(0x8e0f4aafb5a2923e413a3066,26,56),(0x22be5067be6dabf4f3f95534,26,57),(0x705742a959ac9a12402ff7a0,27,46),(0x88e5c320c1a5830f8d16c4f0,27,59),(0xa24a1489fec81dc30e7c7acc,29,52),(0xa349396559f0e6c3bf4c2bc,29,56),(0x3226019cd4d3ae5cea500e08,30,31),(0x3d454b8fd3cfd282845a4da,30,43),(0x1ef8bcc6435a1ce124fb65d0,31,31),(0x13ce6675392a2e1ad77a9be5e,31,47),(0x7dd9ebeb9fb7a15df615fdc,32,32),(0x2c10125d06420ac0c9870d6,32,43),(0x1925e9be89fa68fbc1d9f44aa,32,44),(0x457673c633c9f6d1fc1c99a,33,43),(0x10d95056f36a498a185cc12be,33,57),(0x159068d49fdcf8491cfe49e,38,61),(0x11cc0acd69021e3696ab3fa4,39,40),(0x2a5d734aed2abb564bc575b9,39,42),(0x2d8988cf31d882b96c14d7a,40,43),(0x2c190f6f391b87604b60667,40,52),(0x162f1b35235616e86752f6eb,40,56),(0xe9ad14517bb6d7d1d7029f,41,43),(0x166612b9d080ab76eb4446dc,41,52),(0x163ad837fb5f14116ad1d814,42,44),(0xeb10eeceb1ac106b3e0bbd1,42,46),(0xc89409fdf04a30e3fab9010,42,57),(0x54a11f6c48fbd14befdda7c,43,45),(0x1070417a3cd069c564ea24a0,43,48),(0x3c4a8796533df842e8b3b8d,43,57),(0xa2eae20f634f2ea1d7a6d2c,45,58),(0x174e0cc4bc3a0fb1dbf3caa22,50,50),(0x112f32a28941ff60288334eea,56,58),(0x1055fff931812bb1c5a946e2,57,58)]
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
theorem conclusion : AffineWireTree.Solves t2436 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2436

namespace W113Vega13.C08.N2437
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2437
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2437.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1c44f,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013c02]⟩,⟨2,0x41b05,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2d8e3,0x1000120111100,[.raw 2 0x1fdf55f 26 0x5f3b64380530042b021f281e021952180215040f01d215012f02]⟩,⟨2,21954,0x111021000011,[.raw 2 0x357dff5 26 0x12f025f3b64380530042b021f281e021952180215040f01d215]⟩,⟨2,8671,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13602013102]⟩,⟨2,0x1db96,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0x1b48a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13c02012c02]⟩,⟨2,45576,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,2566,0x110101021010,[.raw 2 0x35ddf77 23 0x1390203040d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,36854,0x1001010121101,[.raw 2 0x1f7775d 28 0x1e13401fa310b2b01266e1a5a180a170a160a11640e048d15013902]⟩,⟨2,79428,0x110010020111,[.raw 2 0x35f7fd5 8 0x135020104013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2437.length) := [(6451,0,0),(13852,0,1),(13930,0,2),(12822,0,3),(12616,0,4),(12880,0,5),(13236,0,6),(13090,0,7),(13313,0,8),(13227,0,9),(13134,0,10),(12975,0,11),(12884,0,12),(6677,1,1),(12304,1,2),(13404,1,3),(13466,1,4),(12744,1,5),(12584,1,6),(12578,1,7),(13045,1,8),(13577,1,9),(13558,1,10),(12383,1,11),(13574,1,12),(6775,2,2),(12034,2,3),(13603,2,4),(13798,2,5),(13963,2,6),(14203,2,7),(13439,2,8),(12296,2,9),(12511,2,10),(13672,2,11),(11441,2,12),(7793,3,3),(13301,3,4),(13318,3,5),(11013,3,6),(11663,3,7),(12881,3,8),(12972,3,9),(14097,3,10),(12246,3,11),(15229,3,12),(0x101e14,3,34),(54042,3,42),(0x771c8,3,56),(6623,4,4),(13326,4,5),(13033,4,6),(12920,4,7),(13031,4,8),(12759,4,9),(12711,4,10),(13428,4,11),(13090,4,12),(6618,5,5),(13293,5,6),(13115,5,7),(12790,5,8),(13055,5,9),(13107,5,10),(13334,5,11),(13766,5,12),(7737,6,6),(14691,6,7),(13334,6,8),(13384,6,9),(12260,6,10),(14351,6,11),(11471,6,12),(7544,7,7),(13196,7,8),(12879,7,9),(12525,7,10),(14542,7,11),(11636,7,12),(7022,8,8),(13470,8,9),(13236,8,10),(12727,8,11),(12905,8,12),(6934,9,9),(13508,9,10),(12851,9,11),(13319,9,12),(6992,10,10),(12331,10,11),(14053,10,12),(59048,10,43),(7319,11,11),(12226,11,12),(7414,12,12),(0x29cb4,12,43),(11660,13,43),(1122,14,43),(0x2832e,14,59),(6027,15,43),(15662,17,43),(33578,17,54),(49279,17,57),(16880,18,43),(695,21,43),(36083,24,24),(23295,24,25),(19147,24,34),(0x5284c,24,36),(0x3d3a3,24,39),(0x1f9ef,24,44),(0xdf4fc,24,52),(72411,24,56),(0x82f82,24,59),(0x24e1e,24,61),(0x30c02,25,58),(81497,31,35),(3337,31,44),(0x4b281,31,47),(0x70249,31,49),(0x4d752,31,58),(0x109163,34,48),(0x94dce,34,61),(0x1d8f42,35,36),(0xde047,35,39),(0x54a2f,35,44),(0x132204,35,47),(0x10a300,35,57),(0x2076a,35,61),(0x4b094,36,44),(13244,39,42),(77906,39,49),(0x10157a,39,56),(1467,40,43),(441,42,43),(19788,42,45),(7083,42,48),(97,42,54),(16746,42,57),(21131,43,53),(30978,43,56),(18597,43,60),(27518,44,48),(0x1542de,44,56),(0x2ac80,47,48),(0x1d983f,47,52),(62564,47,56),(1557,47,59),(0x38b70,48,49),(0xe286a,48,56),(73004,48,58),(0xdc7bb,50,52),(0x1fc23,50,54),(0x3cecc,50,61),(0x4bb9d,52,59),(0x1ac0c,52,60),(0x6925c,54,56),(53372,54,58),(0x9ec50,54,60),(0x6708b,56,57),(0x94379,58,59),(0x4faf0,58,61),(0x167a2b,59,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(336,![12,4,8,-27,-12,16,25,-21,30,20,3,-40,-14]),(145,![3,24,-32,34,-6,-16,-38,-38,1,22,27,-36,40]),(90242,![0,0,3,0,1,-4,0,-1,-1,2,0,-1,3]),(483,![3,-3,-27,-1,-7,40,4,5,12,-17,-4,5,-30]),(1510,![7,5,-7,2,-6,12,4,-11,5,35,4,-40,-4]),(1552,![10,8,4,-40,-8,-21,30,24,7,18,-5,9,-27]),(99,![13,-2,30,13,-13,-17,-29,16,40,-21,15,-22,-24]),(1785,![18,14,8,-5,-18,10,-4,14,-40,-12,22,-9,-1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2437 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2437

namespace W113Vega13.C08.N2438
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2438
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2438.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x81b41a1ff152a8cf63fe8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x7136b34d9a619b5aea818,0x1000120111100,[.raw 2 0x1fdf55f 28 0x643b5f380530042b041f261e0219501802170211040f01d217012f02]⟩,⟨2,0x2325436b273277b413b60,0x111021000011,[.raw 2 0x357dff5 28 0x12f02643b5f380530042b041f261e0219501802170211040f01d217]⟩,⟨2,0x12a3392d397a4289a3b60,0x121101011001,[.raw 2 0x375dd7d 15 0x193c193a192e012b0126190b013b02]⟩,⟨2,0x7b62bd44e3390205fc40,0x2100101011001,[.raw 2 0x37ddd7d 8 0x13802013b020904]⟩,⟨2,0x20a0014351fd3a93b5ff0,0x100101121000,[.raw 2 0x37dd77f 21 0x13c026439062b01260a1a1e181e161414320e7d11]⟩,⟨2,0xe1f39dfeda8019d951e8,0x100102111100,[.raw 2 0x37df55f 8 0x13c020204012e02]⟩,⟨2,0x1feaedfaa664b0d8dadb8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xb9eaaaad56839f606258,0x120100111100,[.raw 2 0x37df55f 33 0x413b693a01913750350f30022b50225e200a1d0a1a1a181a11141003a41b012e02]⟩,⟨2,0x8af3cf2c1a5c5351c220,0x100101210001,[.raw 2 0x37dddfd 13 0x193c012b012a1907012d020904]⟩,⟨2,0x155e24926feaf2b1c9d0,0x111011000021,[.raw 2 0x3575ffd 6 0x12f02013002]⟩,⟨2,0x31399d5a004c7fded270,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0x1e65f5a0737515fc5f310,0x1011010020111,[.raw 2 0x1d77fd5 21 0x6439062b01260a1a1e181e161414320e7d11013c02]⟩,⟨2,0x1a65a8bdf5d6fd280c908,0x1011010200111,[.raw 2 0x1d77fd5 29 0x2c53b0d2b182a0926642301821d5a1a2818028416140e07cf15013c02]⟩,⟨2,0x11749c549168a4e0fa7d0,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12e020204013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2438.length) := [(0x1e896ebd0673b7f6ad420,2,42),(0x6e61f9666280b24477f6,13,43),(0x51e13edf5b9ee0895400,13,50),(0xf2cb60724696dc77e200,14,46),(0x1fc19807fb2dc7a7c3618,14,47),(0x7513a53283f48eecddbb8,14,54),(0xd19348078bb491561428,15,43),(0x12f0552839e064973a9260,16,45),(0x224bf0f0d3d0a04d3f2a0,16,50),(0xee8ea90e5eb03cd01f58,16,56),(0x5315893ad171065a1fa20,17,36),(0x150bf60b77ba01e490490,17,39),(0x7550275ac6a61b74f890,17,43),(0x640639a5ceb8c68adda78,17,48),(0x9633aaf92d79f4228058,18,43),(0x38f4d2f5f8e5c7bfdae38,18,48),(0x9dbef508a11e93760e5f0,18,60),(0x276939527249743d6b6,19,43),(0x6ff5f6afbba70af52bba0,20,24),(0x5b08b4808900ac8b3ac0,20,43),(0x735544da0ad13ab4c7f30,20,48),(0xac27fc5e2bb6d2b9cee8,20,52),(0x67cd55c6f251bf495b0b0,20,59),(0xa812e386f4347ebb4280,21,27),(0x1849b6979fcf748d718d8,21,46),(0x144071d4933e83e8ed480,21,58),(0x21003e71887bcae0adc20,22,22),(0x774a71fca7a5174e3470,22,43),(0xb24122290cf73e03cf7b8,22,46),(0x3195151d45343f844ea80,23,24),(0x34286e16842b79e214630,23,58),(0x56c02a64c4038f5b340,24,43),(0x3c8e2af7fb5dfea93fa90,24,46),(0xb9bb434b4a0734b6248c0,24,48),(0x71ceb59b642fe54944238,24,52),(0x3ff61c753f67c1c07e310,24,56),(0x228cfd1476df202164cc8,24,57),(0x3af1031d47da5314d6a30,25,47),(0x5d3abaa121c013bf6e020,25,52),(0x2aa6128c383c9d39646a8,25,58),(0x4e32d26c9836ba84aa398,26,46),(0x490123eac5b1d97f9d250,26,50),(0xbba1402c996f509c75610,26,56),(0xcde4af7378ff9eefb68,27,42),(0x1a97073b9ac0140a18de0,27,52),(0xaaead36c332305d3caf30,27,60),(0x5e001661285c5f7f9d6c8,28,60),(0x999140917ba8dbf214e70,29,46),(0x947bf9ad180f2feed9178,29,48),(0x6d41b8eb532b6e190c5e0,29,52),(0x22206a3dc1005c2f66c60,31,34),(0x5d78f95cc372612c1a28,31,42),(0x7be9761a6de18a39d620,31,44),(0x199e89c15e7c5345e9a18,31,47),(0x2e40f8fca248829725e90,31,53),(0x3023acb1c505afe2c39d8,31,55),(0xab87fb9e1e47e422647a0,31,58),(0x566c8ee0644987218f60,32,58),(0x2b01e41fe3fa191980c0,38,46),(0x280c98fab9f90a6803a0,38,54),(0x11d9384ae47d3045fe5e8,39,42),(0x1adc6e86c8d7b62883c,40,54),(0x46c3ea35ee9bafa00ab4,40,60),(0xb2420515c989bfcefc9,41,43),(0x1c663afe189dfbb3834c,42,54),(0x352e17dae96e80acdcd4,42,57),(0x572c6c03fe89d17a7590,42,59),(0x35099d9cbb162a8451c,43,43),(0xe0be4a742a10fec5d040,43,48),(0x5f8e7d67b4385b36b4e5,43,50),(0xf54f53ffcfc524b93690,43,59),(0xbea55dcd3f3d09940ea70,45,58),(0x84bfec2682c381a89bce0,47,52),(0x754fa3f8020a6eb28e54c,48,55),(0x625bce39cc651352fb10,52,58),(0x119d5fe19f3c7fe001d1ec,53,56),(0x1f349221bb02a1b1e546fc,56,57)]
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
theorem conclusion : AffineWireTree.Solves t2438 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2438

namespace W113Vega13.C08.N2439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3b76a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,54445,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x1ba99,0x111021000011,[.raw 2 0x357dff5 28 0x12f02643a32383230192d062b012a1420281f78180a15321002de17]⟩,⟨2,0x2e3ee,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x39223,0x1000120111100,[.raw 2 0x1fdf55f 28 0x643a32383230192d062b012a1420281f78180a15321002de17012f02]⟩,⟨2,0x203dc,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,865,0x110102001111,[.raw 2 0x35dff55 8 0x13302013a020904]⟩,⟨2,32322,0x1001010121101,[.raw 2 0x1f7775d 28 0x1e13401fa310b2b01266e1a5a180a170a160a11640e048d15013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2439.length) := [(1047,0,0),(1877,0,1),(1941,0,2),(1581,0,3),(1945,0,4),(1749,0,5),(2522,0,6),(2011,0,7),(1592,0,8),(2646,0,9),(1907,0,10),(1347,0,11),(1932,0,12),(1192,1,1),(1552,1,2),(1564,1,3),(2422,1,4),(1690,1,5),(1587,1,6),(1418,1,7),(1693,1,8),(1643,1,9),(2088,1,10),(1988,1,11),(2501,1,12),(0x3118e,1,14),(1187,2,2),(1046,2,3),(2095,2,4),(2335,2,5),(3124,2,6),(1838,2,7),(2345,2,8),(2767,2,9),(650,2,10),(1625,2,11),(1637,2,12),(0xa4168,2,36),(0x1d4e82,2,56),(1320,3,3),(2013,3,4),(1348,3,5),(2144,3,6),(2182,3,7),(1468,3,8),(2135,3,9),(2186,3,10),(2059,3,11),(2461,3,12),(44626,3,42),(737,4,4),(1926,4,5),(1320,4,6),(2243,4,7),(2004,4,8),(1372,4,9),(2298,4,10),(2323,4,11),(1844,4,12),(1137,5,5),(2684,5,6),(1649,5,7),(2344,5,8),(2425,5,9),(1562,5,10),(1679,5,11),(1461,5,12),(887,6,6),(2310,6,7),(2489,6,8),(1745,6,9),(1407,6,10),(1825,6,11),(693,6,12),(869,7,7),(1843,7,8),(2465,7,9),(2246,7,10),(1145,7,11),(1697,7,12),(1296,8,8),(2167,8,9),(1029,8,10),(1776,8,11),(1793,8,12),(948,9,9),(1383,9,10),(1766,9,11),(1196,9,12),(0x233e79,9,58),(685,10,10),(2992,10,11),(3213,10,12),(825,11,11),(2066,11,12),(0x1a7db,11,51),(0x18bf70,11,58),(1145,12,12),(0x298df,12,43),(0x19110a,12,48),(31967,13,43),(29006,14,39),(554,14,43),(1542,14,48),(2828,15,43),(2702,16,43),(0x1c965,17,39),(2853,17,43),(0x3f863,17,44),(28965,17,47),(39900,17,58),(33181,18,43),(10156,20,24),(0x38d91,20,45),(0x5015e,20,48),(22007,22,24),(2858,22,43),(0x3eef0,22,46),(0x1fb82,24,34),(0x1a07f,24,46),(0x713c7,24,48),(0x7b163,24,52),(0x26bd3,27,35),(36351,27,50),(55528,27,58),(0x76cb5,29,35),(34553,29,48),(0x39584,29,58),(50711,30,56),(11181,31,42),(23455,31,49),(0x4f4cb,31,56),(552,32,48),(0x1b89c7,34,51),(0x1e9bb1,34,58),(1667,35,43),(0x72a49,35,46),(41509,35,47),(0x51363,35,56),(0x77648,36,53),(10647,39,42),(0x42ea1,39,56),(3957,42,48),(6312,42,57),(27330,43,48),(6521,43,50),(12898,43,56),(1872,43,58),(0xf6f48,44,51),(0xc3d67,44,56),(0x8c39c,44,58),(0x8684a,45,46),(45455,46,48),(0x20455,46,50),(0xb2410,47,51),(0xacc20,47,52),(0x8f402,48,55),(0xd89fe,50,51),(0x84088,50,52),(47856,51,51),(0x44a4c,51,57),(0x33dba,52,53),(0x1ab2d,53,56),(0x312c0,55,58),(0xe70e3,56,57),(0x3621c,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(341,![11,0,-5,2,-10,11,-10,20,-5,-17,-29,40,-2]),(27,![12,-18,28,-21,-7,19,38,3,19,27,-30,-8,-40]),(493,![12,-30,-14,40,-10,-14,9,27,-19,19,6,-8,-7]),(1132,![29,29,11,-18,-21,-9,12,-5,-40,18,16,12,1]),(1791,![18,5,29,18,-16,6,-32,0,16,-21,31,-2,-40]),(2184,![2,5,14,-2,1,-7,1,-2,10,16,4,-40,11]),(2348,![3,-12,-1,-20,0,-1,40,-4,7,32,-10,7,-25]),(382,![13,15,-17,-5,-13,2,4,6,-40,18,10,-3,12])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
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
end W113Vega13.C08.N2439

namespace W113Vega13.C08.N2441
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2441
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2441.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3d2e8e59ac3c4720390,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0xc8a527ee8460f6c51d8,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xc7304596ab45746ce60,0x1000120111100,[.raw 2 0x1fdf55f 19 0x53a05350a2d1424021906180211140f012f02]⟩,⟨2,0x967d2637e05908d0fd0,0x111021000011,[.raw 2 0x357dff5 19 0x12f02053a05350a2d1424021906180211140f]⟩,⟨2,0x8adc42b05a0ccf5aee8,0x120100111100,[.raw 2 0x37df55f 8 0x137020204012e02]⟩,⟨2,0x2b92e07549055113d68,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13602013102]⟩,⟨2,0x6042aa7b3ad03803d70,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xbab7dc60f155d419368,0x100101012001,[.raw 2 0x37dddfd 8 0x13a02012d020904]⟩,⟨2,0x144565abcbdb01fe8e0,0x1001010101102,[.raw 2 0x1f7775f 25 0x1390214320f2f052e0f2d012b46240820021e101d02103c15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2441.length) := [(0x1413bf5aa9157c7f6300,2,21),(0x50a7be96f1ade31aec0,2,42),(0x6b9d2c54c0a1e80c4de,12,43),(0x111d98d8516278cc56c0,13,50),(0x2840d9d6cc07cd07610,14,35),(0x10d29bb8b61765617898,14,47),(0xc78d0f7311d000c0f8,14,50),(0x565423e0baf814b4142,14,58),(0x99e7d02e90caf65398,15,43),(0xd954f741d0d80fa69f8,15,48),(0x2e93f5f40a08adc1e6e0,16,45),(0x651ce22d1ca29f22818,16,50),(0xcdd63cf5bb312229e92,16,58),(0x212f59c19aeff595e70,17,25),(0x1165a8a0271fff592d0,17,39),(0xe1bb830774287a71b8,17,43),(0x6a9a7762f660d5722c0,17,48),(0xed620f09ee1f057b518,18,48),(0x4d71446b7327416fbe0,19,48),(0x12588ea638534d201228,20,48),(0x7b558e18cf9b200ed0,21,27),(0x193d1c23a83f9b372a80,22,45),(0xcd3e0d8c62d8ad49d70,24,24),(0x284ff5308f9bca6e3a0,24,29),(0x12ce259722621c452110,24,46),(0x17bb6a43eac2cf211c38,24,48),(0x728293acd6191e406d0,24,52),(0x21b961ec94218a92a338,24,55),(0x510b6c030dcf0ba9ed0,25,29),(0x910ff86f584292ca40,25,43),(0xfec6957a7893fe4fd68,25,44),(0x15836a9f969b85a8660,25,53),(0xb43ad2b87d1f8eec018,25,55),(0xb6323cc823231206ae0,26,35),(0x18f2cf854555c9de352c,26,58),(0x621b185126cf3bf4188,27,57),(0x2cbd2cf1850c157fb4e,27,58),(0x1589eb551948fedcb1d6,28,58),(0x3c1fc5670b506706d10,29,32),(0x29a41d9995f888197990,29,36),(0x13587bbf231f358ba380,29,45),(0xab341c26bd5458a58c0,29,46),(0x8ff333b09d9948da4a8,29,48),(0x6e620ef86407a181c60,29,56),(0x43033de42165eba283e,29,58),(0xb658a283c928276aa60,30,35),(0x28ac1ebd7cb794b23634,30,58),(0xb3ab06f34fe9233970,31,35),(0xc926ee4900c032cbe10,32,34),(0x1d3ae8ea6e96a2d74808,32,44),(0x17a416fef308ef7b6a8,32,47),(0x2439a1d2ea895d70528,32,50),(0x10d7aafa6c9d2df6b570,32,58),(0x514f420010caa054e8,33,50),(0x3fcf98f5c9dac61ef10,35,42),(0x47b5d27f127f099c4e8,36,53),(0x705e9b90ad1d51404,38,43),(0x440735ef26c3dfe9b8,38,48),(0x4646f5f18a2133aa494,39,42),(0x10dde0c77bb276410614,39,57),(0x59379aafcceda91e4,41,43),(0x51e0379c9bc5d0b080,41,58),(0x877491aac4e7d9db0,42,43),(0xf1445fbb426c244078,42,44),(0x236f6599d4607c1db8,42,48),(0x2560fdbefe349fcde00,42,53),(0x1a3a0cfb8bbde51b75c,42,58),(0x24e7a7c77786750928,43,43),(0x2def861d091a14623d4,43,45),(0x13af9543ef31df52cdc,43,50),(0x10d4a56b0fd7585f228,43,52),(0x9b05f46c1e08f7e1a8,43,55),(0x285afa84ce8cf403cad,43,56),(0x2fecffaab5ba75475958,45,53),(0x2275009b671ee822d2b4,45,55),(0x13e89696ba450c5b03a8,47,52),(0xa3f80bc2631a03b76d4,47,56),(0x1e8a232d0610587384,50,50),(0xeb4a70cfa6a9746913c,50,56),(0x3f1340e1797452268f18,53,55),(0x39c3cc89cb07c79251bf,53,58),(0x35ba793d6da9680d453c,54,57),(0x27d380feaad106820a8,55,55)]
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
theorem conclusion : AffineWireTree.Solves t2441 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2441

namespace W113Vega13.C08.N2445
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2445
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2445.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x8311d1bc621b9927f7b0dc,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x12ba2e770e1e7266e0bb28,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0xf9acc59a601d2ee4078f4,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13d0224020206012f02]⟩,⟨2,0x34d6b9af9119b897e0616c,0x120100111100,[.raw 2 0x37df55f 27 0xf3c053b0f3a0a3914370533012b0a220a20021d06112d17012e02]⟩,⟨2,0x50df44410800beed1a5e18,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x5eb8749d86b9b671f3d964,0x1001010121100,[.raw 2 0x1f7775f 38 0x13d020204323b4b37193302ac327d2f7d2e01af2d102b012a06d2245a20461e01d21d06d21b]⟩,⟨2,0x312af278c9a8276a0d52a8,0x1001020110001,[.raw 2 0x1f7f5fd 13 0x193d012b012a1907013c020604]⟩,⟨2,0x1a8094744c3ca0be33b6e4,0x2100101011001,[.raw 2 0x37ddd7d 6 0x13802013a02]⟩,⟨2,0x13fe47d1029adb44755bd8,0x1001010121000,[.raw 2 0x1f7777f 36 0x13d0202c53b02ac30192b0e2a0126028e2101fa2001821d781b0a1a018219780e09fb19]⟩,⟨2,0x332c52b7a7b35e387bcf68,0x1001020111000,[.raw 2 0x1f7f57f 19 0x13d02193b012b012a0a20141f0a1b0a194b0f]⟩,⟨2,0x8e230382ac631eb864640,0x110121000111,[.raw 2 0x35ddfd5 19 0x193b012b012a0a20141f0a1b0a194b0f013d02]⟩,⟨2,0x306d8dcb7c49fd79b9440,0x110101001112,[.raw 2 0x35ddf57 11 0x13302193d012b012a1907]⟩,⟨2,0x3ef0200d22cee04663ebf0,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12e020f3c053b0f3a0a3914370533012b0a220a20021d06112d17]⟩,⟨2,0x66e1a2756ab3f3486d0a0,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x1387c196d3311135c912b8,0x210110101100,[.raw 2 0x3dd775f 6 0x13102013202]⟩,⟨2,0x122ce1e64dfb3c7f9ff680,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xdef16748aced3e1bb7a24,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x11d7b591aa8854f3b25e48,0x110120001110,[.raw 2 0x35dff57 13 0x13c02193d012b012a32061909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2445.length) := [(0x9bc8d4b01466f6b075304,14,43),(0x10e529b0dc1d6a2da45f68,17,24),(0x1da11cde127757e4f01b10,17,25),(0x35cb6c96085828e93fb148,17,36),(0xa2e11b02621b0c1a36118,17,43),(0x1b0803c782a20605cd36d8,17,48),(0x14fb517d3ba6ff8883801c,17,50),(0x8e7d84329b0d4654cb7cd4,17,61),(0x5a709d600fa4ade7ca6c0c,18,56),(0x263e40a25a1b93b90a45d8,20,46),(0x2abe8125538cf28dd6f354,20,48),(0x260a7327176a925b073fd4,20,59),(0xca6be42549c3a21138b4da,21,57),(0x314e137b30880f0df4280,22,43),(0xe0934fe4e599e6a30a9850,22,45),(0xaf78759593249104e351b8,22,46),(0x10e930b457a5bab0e8d7a0c,22,59),(0x337bbbe70a47fbdc21c4ac,23,57),(0x42ee8e4808d8fc1b3af3c,24,42),(0xce78101ede9e395eb48dc4,24,61),(0x1193f75d7673329b2f19f4c,25,50),(0xc140909ea436f2330c8938,25,55),(0x15823656b35cc027b14de2c,25,57),(0x1901d14b663bee4802ed78,28,36),(0x12f3c8214f1955069fe3898,29,36),(0x19922810fe851e019da2eac,29,46),(0x20f9c9a683691aa0665418,29,59),(0x653c23b6d49324e24b98e0,30,35),(0x1aeadeee54a7cf96474aac,30,57),(0x113810caa57aee2b5a471b8,31,35),(0x401ccea414112f39b248ac,31,55),(0x13c0b5dd139db09b355de0a,31,57),(0x112ddac9340c6f293790220,32,35),(0x1827cfa4c5017850e812c,32,42),(0x1757e2a3ffbef665d686a88,32,44),(0x6c91fb36057d0288e1d216c,35,60),(0xa832b4afcd1e0358d304b0,36,44),(0x28b800b5ec15369f62cd5e8,36,51),(0xe7d9b66a329f06668a3ca4,36,55),(0xb2597956223f2914980cfe,36,57),(0x1958940ce737d80b60b28c,38,57),(0x167403f92ccf081ded002e9,39,57),(0xdb509822ed72bf0cb68ec,42,44),(0xb05a367379beca85db924,42,48),(0x317a831b37c42a942d000,42,60),(0x1261e8feb180459e6cd3c6,42,61),(0xed84a2762bc22bcd83e8,43,43),(0xd23ad082fb4caae24cee2,43,45),(0x22f5e82a36b96a6d1364cc,43,50),(0x180f8f8d92244f0cc41278,43,52),(0x452b45f009a25fefe186dc,43,55),(0x2d0fa9a24923b4c126290e,43,56),(0x19ace7280990767da962d6,43,57),(0x35344c3a484d3ccc20d67a,43,58),(0xff98cd5d7b146f6e4a50c,43,61),(0x1d29642c8999ab94f3e41a,44,56),(0x3ba31abc1af2d32286ba60,45,51),(0xe739c17dcae20b95f806f2,45,55),(0x18477169cae5f3024dcc96,45,60),(0xf5e9c4c7c044609e5cd760,46,46),(0x101eaa3c2974c8efa5a8c12,46,57),(0x370f7f7f60cd35e98eebb6,48,50),(0x867c05453ad1d52ce92b12,48,52),(0x23eb1670f787b6de99de6fe,48,56),(0x2d065871f5d65b2c21c534c,48,58),(0x97d5180794f86d9e4cdc6a,49,60),(0x8f423702ab03a4291b734e,50,50),(0xb881ded9f225016c5e1e42,50,52),(0x67d767d4076e38bbd8c2f2,54,55),(0x1f4fb7cdadf9904740c144,56,56),(0x510c67558ebc56ff17a6ab8,56,60),(0xca5ff72c0f2453628a7b95,57,59),(0x19c42522e2062ede50400b8,59,60),(0x203ab092b89db285ccf39e6,61,61)]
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
theorem conclusion : AffineWireTree.Solves t2445 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2445

namespace W113Vega13.C08.N2446
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2446
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2446.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1d84ed934eb9137380e5a38,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1bb69314fc58e44a2c24c0,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x4939300b80298796dab0d0,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0xb3087f426611b7155cd7a0,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x10a1281396e1f08978ffcc8,0x120100111100,[.raw 2 0x37df55f 25 0x143d283c283a05393c370f31032b1020061616117315012e02]⟩,⟨2,0x7626aa5c151853a78bd410,0x110101000112,[.raw 2 0x35ddfd7 10 0x13d0201390137013606]⟩,⟨2,0xc7dc1ade80b906d407b7e8,0x1001010111002,[.raw 2 0x1f7757f 10 0x1390137013606013d02]⟩,⟨2,0x2e551f6304d497a75fe0b0,0x1010010020111,[.raw 2 0x1df7fd5 25 0xa3b053a0536052e0a2d012b022102200218020e1415012c02]⟩,⟨2,0x1e69f85b02cffc76268470,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x7eec7bee851770a31e0a60,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12e02143d283c283a05393c370f31032b1020061616117315]⟩,⟨2,0x412638ff17bbb6a845700,0x1001010101102,[.raw 2 0x1f7775f 32 0x139020f3d0f3b053819372d32232e0f2d032b5a240a20141e201d0219018c1b]⟩,⟨2,0x3921231c86be274463f340,0x110110002110,[.raw 2 0x35d7fd7 6 0x13c02013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2446.length) := [(0x30634a56a4bbf487ef7af2,14,43),(0x18fe589f8a753de773df00,17,24),(0x6c81c90ee3e36b1ab24090,17,50),(0x2b2fad687a13efda4b5b360,20,46),(0x9f5f6312dfbf42d6ced3a,22,43),(0x15ad708dd4938177bfdb060,22,45),(0x236e5f6b5d02a86bd1e7df0,23,57),(0x16ff680e018e818f7f515c0,24,29),(0x38ea2624d902f04e65dc80,24,50),(0xe44c67534188e1fc82f520,24,55),(0x264d7c16f34720e0d234d40,24,57),(0x71515db920b863f9a4d110,24,61),(0x26a8cde734b715b3d3da090,25,44),(0x2d6c7565e0a5a75458c8c90,25,55),(0x23fa593ddc0abb94e7fb7b0,25,57),(0x2afb2f3a571518fbd894b68,27,61),(0x6bc3d92964cb19b351e80,29,32),(0x19aff8eff5906a9a597ec,29,43),(0x10efe9720e9450191020b20,29,45),(0x1f7a670bfc1e7045003cc08,29,46),(0x15973a5ebe6257c86146068,29,56),(0x119b8f8646cc2cc38a85f48,29,59),(0x2ca7214aac471bddc424360,30,35),(0x17e4f3b44142343f3f4cfd8,31,47),(0x595a6f66a3cd5bd4eda910,31,55),(0xed2ef8f946c4988403e300,32,34),(0x284f099aec47978d4ca666,32,43),(0x4fe989912519f9deaeaecd0,32,44),(0x39a0cd1c5ca6b1f58ce420,32,61),(0xb235c9a7e8f1343a577a40,33,61),(0x2f76877a797362623833860,34,45),(0x265d7a2e3f03f437954de38,34,56),(0xd2e6540390850c339b5a6e8,35,60),(0x2676816862921d5855ad660,36,56),(0x4235fa5a61c6558d727b508,36,57),(0x556b5fbed86faa2222e6,38,43),(0xf2c2794cd756f8c1a2ad0,38,57),(0x2faf6e2000fa7198e3880a8,39,56),(0xcecbfecb8e0f0eb04b767c,39,57),(0x1eff1f398886c1df3fc1398,39,61),(0x21016cda1ba5a83263d2b,40,43),(0x58f09bdfdf1b72e3d7276,42,43),(0x3105b1afbd43b8dc32bfd0,42,60),(0x2ea7faa585da3726ba1dc,43,43),(0x518a8590d7f708b7136470,43,45),(0xb08623dc5b191a00189983,43,50),(0x34472cdfb28a72fe930077,43,52),(0x89335ae4b621533617193b,43,55),(0x2d5cbf14f026897bf8de72,43,56),(0x7b399d731b805838d30418,44,56),(0x251f49e80214d947fc9e7a0,45,50),(0x3cb4ad359ef6a8a7ea2ad60,45,55),(0x728ad0dcc3b1d6da39c6538,45,57),(0x5b08f4c226220ff9d828c2c,45,60),(0x45324804732baaff0348d40,46,46),(0x55aba5952473431c2224d4c,46,57),(0x6bc39673f2bb6e70244458,46,60),(0x1d8035f89cad3e64ecb0838,46,61),(0x44430c0ab90624f41561b8,47,47),(0x2255b8180b0b4615f61ceac,47,60),(0x4a065351658133cfe94588,48,48),(0x30ae55a067918b61038ef68,48,52),(0x16da0a618222256b8b628,48,55),(0x37653b02abccbae7a291ec8,48,57),(0x15893a67ddbbb8261a04218,48,58),(0x77ea8386efed94e7983ecb0,48,59),(0x1a8d4434ecf9530bac8310,49,60),(0x35826feeaac2b3e9e3683f8,50,52),(0x8cf9519f29be18f3a2e1e20,50,54),(0x35baa604bc1cb8077acd7c8,53,60),(0xa4d1462c7d0755e65782b8,54,55),(0x31b2a58cebc4895a4f879c0,54,57),(0x233149ddfe630c248cb3930,55,56),(0x315a138e02de75c2c7dd488,55,57),(0x602b0fc3a8256610cd3e60,55,60),(0xac9b1ae8e3da6ff8de4ca58,56,60),(0x1c9fb1d29ba3e114c953388,58,58),(0x62ce1979ce2990bbba75e50,58,61),(0x3f6759ff85b3587b540d64,60,61),(0x6de0587ad34633d130c290,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2446 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2446

namespace W113Vega13.C08.N2448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xb26b10b5ca42a99c71488e9e,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xa20d9fcdcee7ef127a00320a,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0x7295f291855d293780944030,0x1001020111000,[.raw 2 0x1f7f57f 19 0x13d02193b012b012a0a20141f0a1b0a194b0f]⟩,⟨2,0xb7f64eb6d97f9a99cde2ff04,0x1001010121100,[.raw 2 0x1f7775f 38 0x13d020204323b4b37193302ac327d2f7d2e01af2d102b012a06d2245a20461e01d21d06d21b]⟩,⟨2,0x30d1e0dcf423e4b19e679e6,0x1001010121000,[.raw 2 0x1f7777f 36 0x13d0202c53b02ac30192b0e2a0126028e2101fa2001821d781b0a1a018219780e09fb19]⟩,⟨2,0x3f31e9a8e8b24c2d4c55b11c,0x1001010112000,[.raw 2 0x1f775ff 6 0x13d02013302]⟩,⟨2,0x316d0fe9ea01d21e42d56176,0x1001010110002,[.raw 2 0x1f775ff 11 0x193d012b012a1907013302]⟩,⟨2,0x53e5f9ef22741936ceab37cc,0x111021000011,[.raw 2 0x357dff5 10 0x12f02013d0224020206]⟩,⟨2,0xbd51a849eed3c718fe3b6184,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13d0224020206012f02]⟩,⟨2,0x864ab9b79cf5796d282bafa,0x1001010101102,[.raw 2 0x1f7775f 36 0x13902323b4b37193302ac327d2f7d2e01af2d102b012a06d2245a20461e01d21d06d21b]⟩,⟨2,0x25cadac1e042395e7a3676be,0x1010010020111,[.raw 2 0x1df7fd5 25 0xa3b053a0536052e0a2d012b022102200218020e1415012c02]⟩,⟨2,0x18d923d9f6ebd160ac5026c4,0x110121000111,[.raw 2 0x35ddfd5 19 0x193b012b012a0a20141f0a1b0a194b0f013d02]⟩,⟨2,0x3055aeb5a1541c4516eea672,0x110101001112,[.raw 2 0x35ddf57 11 0x13302193d012b012a1907]⟩,⟨2,0x1406a347a95fa0b8a87059f8,0x110101020011,[.raw 2 0x35ddff5 38 0x323b4b37193302ac327d2f7d2e01af2d102b012a06d2245a20461e01d21d06d21b013d020204]⟩,⟨2,0x12d90b7a7bf6f5b9a350f9ce,0x2100101011001,[.raw 2 0x37ddd7d 6 0x13802013a02]⟩,⟨2,0x6f28d1e7e2568f6bf9213dea,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xe5c5b33ca822fbb0855756aa,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xe128bf2d8a87fedf2892da,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12e020137020204]⟩,⟨2,0x8303c41c18607ab1ced01c24,0x120100111100,[.raw 2 0x37df55f 8 0x137020204012e02]⟩,⟨2,0xb70accd848f40f351ed2984c,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x13c020131020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2448.length) := [(0x84b0a0f2be8a511f5347d170,13,50),(0x477ed1731b398906f853958,14,43),(0x1e8ec45f4b5c86c0e8c9d461c,16,50),(0xbfabf1c801f7863ea2a941fc,16,55),(0x14666d4e8966750d89340c3a8,16,59),(0x10d30097f8803bb4bf934028,17,25),(0x17fb7ef4496a72a8608cbea4,17,36),(0x172b30499c6632f17eec0a14,17,43),(0x1b3a3f014caa3333d350d946a,17,48),(0x41d5c98a50cba0a4da9aab08,17,60),(0x1223850e70c63ac57e17ebca4,17,61),(0x7a928476afac058471c187a2,18,56),(0x48045d834b201caece721c30,18,59),(0x132648b916a71def352b8ec36,18,61),(0x12f811285ccdfd10e841f23e,19,56),(0x30553235e213aaa5c7ab8420,20,24),(0x1bb0795a92ca6a1e74ea1cae,20,43),(0x2a1b4e58a291c0962a5e4e872,20,48),(0x136e5bdbafedf82cb28dd06b8,20,59),(0x12f5128b0e2e662c156cafc76,21,57),(0x2fd705ba06f8d6afa6874f2c,22,43),(0x45bd9fa7d72ab94ff87bb4e96,22,45),(0x1c326a45198b8d6015e399b5e,22,46),(0x20428d34bdd71868da55b1e3a,22,59),(0x55c5b307feae1ab7798b107c,24,24),(0xbda1e76b35e4c1dbaf9fe5e2,24,55),(0x18f22862503d95dd85e727a70,24,60),(0x6254f5e5a78fdb4cd31acd8e,24,61),(0x2c90f8e4ddeb9a6d5319c58e,25,44),(0x209272d7a158850fde6c47be,25,50),(0x34110740f28c51ca3aa1d9b76,25,57),(0xdd74baf4226527fea96abe3c,25,60),(0xbd2ee2a9a159751ceb68e778,26,56),(0xc2c5543f6d4d1029b51ffb88,26,59),(0x1cefa62978f8774a6743062de,26,60),(0x4d4704a4c072fe1548434a3c,27,60),(0x4747542afce7c28f10ddd28c,29,36),(0x127554028bef6ada26b728d08,29,45),(0x32dd4c1e0d8cd9cf72fba08b2,29,46),(0x7d17fd7b317351177b29d024,29,56),(0x14fad06c4c3d9ae82fe1d7a4,29,59),(0x51b727c7277092af722031ba0,29,60),(0x27ba5af2286cb4c05f1e24598,30,55),(0xf8c279425c09ab22caaf51ca,31,51),(0x22ca100ac68d62768b6f2ab0,31,56),(0x1ac73d6d9553e56b413041c70,31,57),(0x1f99d273349b2948217860d4,32,32),(0x6fc3f134a1fbf223aab67c8,32,42),(0x206c37b3667a64bf91dc5dbde,32,44),(0x15be4c6ca84ec523d99f5a1d2,33,56),(0x69f0f1c81805257ebbfa85c,38,44),(0xc5d2509b0b041eeb628016f,38,48),(0x2c01ffdd9b2aa2914465c1bc,38,57),(0x4922b7199a9d8d97d2881dc,38,60),(0x12281d7f1b46636649255526,40,61),(0x12313909273f2f71c06664ab,42,44),(0x23515700580b7320f9ad27c3,42,51),(0x13b937b4d457abc5ae2e689,43,43),(0x3e72aa1a2f2aa9b175939771,43,45),(0x469587e8e8d6090c69ed4baf,43,50),(0x9c6077ca3961efb31a308cb,43,51),(0xb727ad565f536080da8667f2,43,55),(0x5b48bfefb0405faaf5b4d5e5,43,56),(0x3e5527175a967bccbd27d67a,43,59),(0x43c83589fe607073583b082e,43,60),(0x10b7f8f6b3dcf670936fa640c,46,51),(0x212e8674733181e746e147795,48,55),(0x1647b5afe85b46204144be6ed,48,59),(0x2311182ce58278019babd8ae4,50,50),(0x7517db3f59d87e59ba72c074,50,56),(0x1b7343c73bd00c06152f48606,55,59),(0x1420dd1a560e072688e2fb26,56,56)]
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
theorem conclusion : AffineWireTree.Solves t2448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2448

namespace W113Vega13.C08.N2449
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2449
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2449.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x334b7c8b14bcafafc4d02,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1839bf58cbb8119adebd0,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0x4d4743a39e7ab07ca3fa,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0xbb0b1cf5c670f0dbea92,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x10e1e3fbe0b7fdd751b9c,0x1000100111102,[.raw 2 0x1fdf55f 32 0x503d2d3c053b4b392d3828373230192d032b1e24042016180814018c1b012f02]⟩,⟨2,0x10e565cfc38c56446cf38,0x110101000112,[.raw 2 0x35ddfd7 10 0x13d0201390137013606]⟩,⟨2,0x24210722a155dfeeb1278,0x1001010111002,[.raw 2 0x1f7757f 10 0x1390137013606013d02]⟩,⟨2,0x4ba9349e38e000d7ac82,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xec9bbae1a3c87ff4110a,0x1001010101102,[.raw 2 0x1f7775f 32 0x139020f3d0f3b053819372d32232e0f2d032b5a240a20141e201d0219018c1b]⟩,⟨2,0xa4d07a23aa406f7f1744,0x111011000021,[.raw 2 0x3575ffd 6 0x12f02013002]⟩,⟨2,0x89ffd95de029b6ca3c3e,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12e020137020204]⟩,⟨2,0xad3b9f314a4bcedd5f86,0x120100111100,[.raw 2 0x37df55f 8 0x137020204012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2449.length) := [(0x219125d65a2fcd93da5a4,3,25),(0xaf49996d82a1330e3f880,3,56),(0x165529b583c04757bc0958,3,60),(0x1f09ecb470379c3d084030,9,60),(0x72f3d4860bfb7ac1c512,14,43),(0x150226ff65a6ceeb7d0,16,43),(0x1225c793739b16eb3be70,17,24),(0x26927665142e81f4320c,17,43),(0x3fd1b0352dc424cab7e62,17,48),(0x8c1032a2cc2a7df4ad4,20,43),(0x5f4858178fc73b8588408,20,46),(0x1594ad8cc9e8ed8357550,20,48),(0x2ce1771116d482a60dad4,20,59),(0x445743fb1d36a56a4c9a8,22,45),(0x10b1d9d44091414cecf52,22,46),(0x325e023bdbb2196c7c3b0,24,29),(0x10efcb2f03ca65e4c7e80,24,48),(0x5285b4d47a320d66c48c,24,50),(0x20bcdfcf58e0b2a0216ec,24,52),(0x5b033dc84fa70cc16f472,24,55),(0x3234605e23f745ab344,24,56),(0xa7f3014cfe6880abfe390,24,57),(0x4b0510f6f2f4d11dd874c,24,60),(0x68b496f72323e9a53892e,24,61),(0x59b4bf9c260ec19c9d56,25,44),(0x30c892b490e4eb627ed8e,25,55),(0x4b1db13157cefc6a83742,25,57),(0x431a00d03d8b39be7a99c,26,56),(0x961331129368e4316a00,26,60),(0x4940f4229036c2b945e6e,29,46),(0xee2d3504ccfc404c6300,29,59),(0x66016722ac087be69f904,29,60),(0x22e45f6629a001f2e828a,30,44),(0x1fbede1d2d3aa64602264,30,47),(0x373eef9ffa808ed8f257a,30,55),(0x2f8ee6da7e43f9c32b1b6,30,57),(0xa9517d106779080d077a,31,57),(0x2c9fb27527f1e1220178,32,32),(0x1a84cad485afdfd2ea526,32,44),(0xb532ae2d14d61a2c524,33,61),(0x994d0aa594678dc913d50,35,35),(0x13f0e685e95da06f2ca548,35,44),(0x4d12f11d51cfef3ff9f38,36,47),(0xae9e5ea067b9ded5ea2b4,36,57),(0x4638318d29ceb00085139,39,56),(0x430cd034f8342174e512f,39,57),(0x2d3c0f4e97fcf7b6766,42,43),(0x1c6610073795ecf457b0,43,45),(0x5ac730b6358a6f7b2fdb,43,46),(0xfd33a552a8ef107600d0,43,50),(0x1b819f31b170e1712442c,43,55),(0x8bcbbecb2a4fb23070d8,43,56),(0x8cb963d5e7dc0e4452b7,43,57),(0x26098ff9d19e855d21fa,43,59),(0x7ca7e378a44ad3313d58,43,60),(0x18db16f6615dd18b06811,44,44),(0x45bc5a5ea8af745061b07,44,56),(0x168ebe259c0fbc83ddac1,45,48),(0xb24429dfe6c8a92cac0eb,45,50),(0x143cb025c32063599b4a8f,45,55),(0x844310077a58ada6b238,45,56),(0x1c3b7d413d31ea63754248,45,57),(0x38a05f7b22ae893e3f74,46,46),(0xc66e0b2d5406d13277413,46,50),(0x105934d500048cbdc5564,48,48),(0x5f2623c602038fe5907d8,48,58),(0x3c3114cea1603f8f89e0b,48,59),(0x6f7e59486d9cee0730dd8,50,50),(0x35b20228c3c3e97a95b7f,50,59),(0x1c91aa04b9b189900c5a3,51,59),(0x3098f87ade9a58e0a6a51,52,54),(0x6491777cb2d15a19dfb6,52,60),(0x250f2bc80cd02fa15e72e,53,55),(0x50e942598173f8d78b231,53,61),(0x4b972b3c6e09d0964a965,54,57),(0xd512bca70bc82a3df781e,55,56),(0xd35999b0652d4f906790,55,59),(0x5ea6ad97e8537ebd4c825,58,60),(0xd449375fb26f0c5af9aa,59,59),(0xdf9846b6ac6db6dba3085,61,61)]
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
theorem conclusion : AffineWireTree.Solves t2449 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2449

namespace W113Vega13.C08.N2451
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2451
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2451.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x8aa2b58c7e3ad6fe60a6,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x225ae25870ae25774ede,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0x5b2eeb5679558bb13368,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13c0224020206012f02]⟩,⟨2,0x377072d9ae6b96542b0e,0x1001010121000,[.raw 2 0x1f7777f 31 0x13c024b364b3501af30062b062a64243c214620141e461d141b3c0e03a919]⟩,⟨2,0x200b4121ac50d3ae20,0x1001020111000,[.raw 2 0x1f7f57f 27 0x13c0219361935022b022a0196240a210a1f1e1e1e1b140e01c815]⟩,⟨2,0x1f225a81fd2ee0e5685a,0x111021000011,[.raw 2 0x357dff5 10 0x12f02013c0224020206]⟩,⟨2,0x52c9933c38c1a70c656a,0x1001010121100,[.raw 2 0x1f7775f 29 0x13c020204053714320a2f052e0f2d012b46240620041e101d020e3c17]⟩,⟨2,0x3f99c1c2f0cbcd819f92,0x2100101011001,[.raw 2 0x37ddd7d 6 0x13802013a02]⟩,⟨2,0x2ea44b0d4439760862ee,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12e020137020204]⟩,⟨2,0x12a4936794b445331770,0x210110101100,[.raw 2 0x3dd775f 6 0x13102013202]⟩,⟨2,0x535c3088b39f88937e4,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x367e2c9d68967e3cb8c8,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x21843c1a3ec21cae506,0x110110201100,[.raw 2 0x35d7f5f 12 0x13102013b013a0132022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2451.length) := [(0x5491eedb237c7bb7b9e,3,42),(0x4bbbeafdcf905061c88a,6,55),(0x46600f765657bc5f965c8,12,48),(0x2d11d28167153d3e0976,14,55),(0x7a9f1ac35e19d870c6da,16,45),(0x3709f12ec4c2dc81f7e4,17,24),(0x67456df51ef22d189fa4,17,44),(0x38232e7a9272dbb550ba,17,48),(0xbe7839b194aa1c6dafba,17,59),(0x1b29f0b86a9bd6200ea2,17,60),(0x3c61554ebb9af4eb2422,19,50),(0x81623c02d766ed88fee8,20,36),(0x14de23ec3fb549884bf2c,20,46),(0x2005b5285a4ce51c23c0c,24,36),(0x32c503b27ec32a17fac,24,42),(0xdf245a9cb9a4302893f6,24,57),(0x9e7334e814262844039a,24,60),(0x17863c52620157480620,25,55),(0x9c6061b7b50b99f30ab4,25,57),(0x3b120e3475297583eb38,25,59),(0x5a2d10d0f51d0aa1556,27,56),(0x1553c3b033958a6634404,29,36),(0x28eda27db0f47e6870cc,29,46),(0x76ceaeb0d0257cff44ae,29,56),(0xb2de339578c93d7d0b16,29,59),(0x15c71359c47f0f8acb44,30,57),(0x2151c9d925748decc40fc,31,35),(0xbd30c2d77a6683697e,31,42),(0x7534ee3a7815c2a553c,31,51),(0x2dc0a81b974c7aa48f3e,31,56),(0xab5156b9d0539eee2a08,31,57),(0x9ff2bf2011475e10c42,32,44),(0xd10d7c9825f332cb158,32,50),(0x61c04dd5f591e47b1324,32,59),(0xc1077eb24f5c15ec6bc4,35,44),(0x49d003f6ad2747f212a66,35,47),(0x59ea4cb0a5f508c21a9da,35,49),(0x5cd5210634a5d97422a3e,36,44),(0x661b505704947da869928,36,51),(0x5c4c02a3612f29492660a,36,55),(0x46fd01df2dc4938ec4d86,36,57),(0x52074e3ba4dd34eeb17,38,59),(0x37784de28237a68c3ff8f,39,56),(0x1275e6982af9ef63b5e4a,39,57),(0x657418d72dccd7d0c0a,42,48),(0xac706e1aad035c78a84,42,50),(0x7c5586d758ab390ad99,42,57),(0xd565943ccaf1e745ac8,42,59),(0xaccb9413d4b67881fa,42,60),(0x5224d72da9379afecc,43,43),(0x46a4f1f9fa1afb9c12,43,46),(0x1317169710c469f1539a,43,50),(0x238d40656976811f38a5,43,52),(0x1d629cec06c53cc540c5,43,55),(0x3e1d64acdf0fbbc28a37,43,56),(0x77af4bb2ac22d8e73bc9,43,58),(0x1c472827a2c0819a3a165,45,50),(0x163b67bac7cac1981e79d,45,51),(0x21448a232cce7e586b58c,45,55),(0x2e56ef034a51dbce03701,45,57),(0x6d73d0dc4ce6b86b6695,46,46),(0x167c8187d83048c060f56,46,50),(0x11a446a7ac704c06ada0d,46,57),(0xfd5e2ef8595c95fb508f,46,58),(0x6c78b6e3ec6f8b3a2ba1,48,48),(0x2d537d2d733b96fbe783,48,55),(0x1a03f7cc31254370ad9ad,48,58),(0x5cf22638a4df96250b16,50,50),(0x1f10996f824efc8c471d9,50,52),(0x33e5bac0daec8c5211694,50,56),(0x2c0a5185e5393c177fc5e,53,56),(0xfbe36bf7bc6577f9c423,53,57),(0xbd61b3f9b71dee233012,54,55),(0xe478c246c76ee41dd4d7,54,57),(0x1304991c98b3bc579659b,56,60),(0x285f445a59f33c536e084,58,58),(0xa0341ed398b4d8e76728,58,59),(0x371d9adba322b8bb1fd1,59,59),(0x192a1f97b6751058162bd,60,60)]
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
theorem conclusion : AffineWireTree.Solves t2451 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2451

namespace W113Vega13.C08.N2452
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2452.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x5b1c0,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,92165,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,39506,0x110101000112,[.raw 2 0x35ddfd7 10 0x13c0201390137013606]⟩,⟨2,0x39228,0x1001010111002,[.raw 2 0x1f7757f 10 0x1390137013606013c02]⟩,⟨2,57103,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,32783,0x2100101011001,[.raw 2 0x37ddd7d 6 0x13802013a02]⟩,⟨2,54711,0x111011000021,[.raw 2 0x3575ffd 6 0x12f02013002]⟩,⟨2,20553,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12e020137020204]⟩,⟨2,95969,0x120100111100,[.raw 2 0x37df55f 8 0x137020204012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2452.length) := [(11371,0,0),(23392,0,1),(22968,0,2),(22461,0,3),(23052,0,4),(22696,0,5),(23212,0,6),(21891,0,7),(22807,0,8),(23139,0,9),(22350,0,10),(22619,0,11),(22416,0,12),(10800,1,1),(21952,1,2),(22911,1,3),(23890,1,4),(22890,1,5),(22250,1,6),(23131,1,7),(21901,1,8),(23207,1,9),(22206,1,10),(22275,1,11),(22818,1,12),(10800,2,2),(23596,2,3),(23678,2,4),(23098,2,5),(22215,2,6),(23056,2,7),(21687,2,8),(23255,2,9),(22110,2,10),(22146,2,11),(23624,2,12),(11009,3,3),(22214,3,4),(22622,3,5),(23207,3,6),(22697,3,7),(23487,3,8),(22675,3,9),(23157,3,10),(23326,3,11),(22046,3,12),(51277,3,17),(0x521a82,3,35),(7477,3,42),(0x165cd4,3,56),(10517,4,4),(22670,4,5),(23029,4,6),(23020,4,7),(23075,4,8),(22483,4,9),(23746,4,10),(22216,4,11),(21616,4,12),(11057,5,5),(22507,5,6),(22612,5,7),(23695,5,8),(21483,5,9),(23048,5,10),(23712,5,11),(22936,5,12),(11017,6,6),(23194,6,7),(22658,6,8),(21816,6,9),(22748,6,10),(22993,6,11),(23207,6,12),(0x1405f9,6,55),(10999,7,7),(23437,7,8),(22667,7,9),(22503,7,10),(23517,7,11),(23226,7,12),(10567,8,8),(24289,8,9),(22231,8,10),(21619,8,11),(23083,8,12),(10067,9,9),(23627,9,10),(23731,9,11),(23253,9,12),(0x109524,9,35),(0x5133d1,9,36),(6002,9,42),(0x323eaa,9,46),(11004,10,10),(22579,10,11),(23522,10,12),(11149,11,11),(22594,11,12),(10983,12,12),(20315,14,43),(3058,14,48),(0x2a02b,17,24),(71694,17,39),(41477,17,43),(0x58b9c,17,44),(92819,17,48),(45238,17,53),(1971,24,42),(0x40a07,24,46),(0xac233,24,50),(0x12f0b2,24,55),(0xa235a,24,57),(19003,24,58),(0x6260a,24,59),(0x47707,24,60),(72558,25,55),(0x2818c,25,59),(0x81c98,29,35),(0x884f1,29,46),(0x4ebff,29,56),(0x97582,32,50),(16480,32,53),(6816,32,57),(30730,35,43),(0xf727e,35,47),(31587,35,53),(0x218d8f,35,55),(82648,36,47),(0x37b1f,36,50),(0xadce7,36,55),(0x1efa7f,36,57),(7812,36,59),(17873,37,48),(326,38,43),(35589,39,42),(0xf8f01,39,56),(1775,42,43),(14181,42,48),(28410,43,46),(0x210a6,43,50),(0x1e89b,43,55),(35795,43,56),(36247,43,57),(0x38c40,44,56),(0x726b6,44,59),(0xb743b,44,60),(0x17413b,45,55),(0x1d52db,45,57),(0xc5335,46,48),(0xd1cf4,46,50),(0x791af,46,57),(0xdc770,47,56),(87385,47,59),(0x29752,47,60),(0x8ea6e,48,50),(0x5a090,48,57),(0x5f1b4,49,59),(0x817ab,50,50),(0x118e9a,50,58),(0xb0d3b,53,59),(0x13484d,53,60),(0x1c78b9,54,57),(0xecd88,57,58),(0x2f4a4,57,59),(0x40044,57,60),(29339,58,58),(0x20242,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2248,![7,7,12,-19,12,-18,-14,-9,9,15,16,-40,18]),(840,![9,-40,12,-29,21,-10,-6,14,10,11,-5,14,-28]),(2025,![15,-8,-17,13,32,-21,-26,-8,9,-40,-10,15,25]),(1119,![6,-24,-32,19,26,19,-5,8,-40,34,-24,-23,11]),(942,![30,-10,-7,8,-30,0,-24,40,-15,-23,25,-20,-14])]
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
theorem conclusion : AffineWireTree.Solves t2452 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2452

namespace W113Vega13.C08.N2455
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2455.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2b7d038e0a4a31d1f94e404,0x110010000112,[.raw 2 0x35f7fd7 30 0x13a02053978341433052e052c012a6e24121d1418061708140a12018c19]⟩,⟨2,0x211a2f3f7ff4a9f72d8cb9e,0x210010000111,[.raw 2 0x3df7fd5 8 0x13a02012c020c04]⟩,⟨2,0x111f4ca35c0f6f2a44340bc,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xa3a3c210fb315f35233b5c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13a020c04012c02]⟩,⟨2,0x1d5772c539c33f3504aa92,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x33d1f7a0825e6dbd72ef242,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xb61c301ed8bb8ff30993d4,0x1101001211001,[.raw 2 0x177dd7d 10 0x134020b040138022404]⟩,⟨2,0x1e33f7629a352aeef2f2cc4,0x120100111100,[.raw 2 0x37df55f 32 0x4b3a05390538553705350531042b2620041d021620142611081001be1b012e02]⟩,⟨2,0x17a3602b0c6769df089e1a,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x77662aff03c79ed0093a98,0x1011011000021,[.raw 2 0x1d75ffd 10 0x12e02013a0130012c06]⟩,⟨2,0xe99b0c68faeb36b0acceda,0x100100111120,[.raw 2 0x37df55f 10 0x13a0130012c06012e02]⟩,⟨2,0x22282e9b96cc6f30b31f52,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xb7a7671880b6c50532158c,0x1001001211001,[.raw 2 0x1f7dd7d 36 0x1340203c23a03db3832374b3201fa2c032a0529022607e8240a190a183c115a1005bc1b]⟩,⟨2,0x3b9fc52ae3cf1b2283c,0x1001011020011,[.raw 2 0x1f75ff5 32 0x136024b3a05390538553705350531042b2620041d021620142611081001be1b]⟩,⟨2,0x2d4f938dc23f007bc5d26,0x1100101010021,[.raw 2 0x17dddfd 15 0x13202240401390138012d012c0209]⟩,⟨2,0x35f1383a8246bc9efe0764,0x1000100121110,[.raw 2 0x1fdf757 11 0x13002192f012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2455.length) := [(0x199d93df3f96e911bbcc5e,3,40),(0x150ae27c262a239b7a9b67e,13,57),(0xbd1c64859b17eea44e36e4,14,55),(0xe410bc051a3f9c4b758832,15,55),(0x2a2769a090395bfd124467a,15,58),(0x57e5ff050124461c656de6,16,43),(0x7ef9a3c9b8545bfe8d287a0,16,48),(0xfbdad6c65bc7cfd609d10,16,55),(0x7e8f0ebb1f506708cff240,17,24),(0x1314ec1466271c43f985d68,17,29),(0x1cd1d9ae00e2f8c71f46922,17,48),(0x1d32991bb23e9125f956392,17,50),(0x6d537522c4c376a4e0bc9ee,17,54),(0x428eed690978674207ad7a0,17,55),(0x3993433c7ee1c79e0a55ec,18,18),(0x1692e91383bbd2e209f5fac,18,52),(0x776da98e1804c387b4ad46a,18,55),(0x16c38603db1771fe61327a8,20,20),(0xbd337892b1e301db45527c,21,56),(0x1c0a20387e13d22a6f320f6,21,57),(0x3c078e59066168fbd71b778,22,36),(0x1de909c0deef84d0c09fafa,23,44),(0x10d3120bb54f83f6802bac4,24,32),(0x129319324f5deab54305a0,24,38),(0x13ef40d0165557c397663c,24,43),(0x339af4e173e107eb2c751c,24,45),(0x3155f6608969c076268f48,25,43),(0x1d88994a75a49c02b92398c,25,44),(0x185b96c1159af3ad9a17cde,25,57),(0x286a06124c6934318f1fedc,26,48),(0x5a5950eddf84888f840e68,27,48),(0x62a846a39b14fd52e5726c,27,54),(0x587b56290f1f7a7b07bb1b0,28,36),(0x87c649f07f5a884328458c,28,48),(0x1528eb4af367c334f5c078,29,32),(0x25e9348f6082e8039c96cf6,29,54),(0x9ab6ca976a92e6e8f56704,30,31),(0x7a13f020b8be6277408acc,31,31),(0x105c3ca2cc7c9da44bd94,31,47),(0x264219844abdc6485b16b34,31,57),(0x12b5595c093cbc9e126905c,32,32),(0xed3b60c34d10c742c42b0,32,38),(0xcb9b8e86f56a8992043d228,32,44),(0x24984dce6d21e34fa260eb8,32,56),(0x442899ea6427a53bd367dfa,32,58),(0xaf84be1ccab671f29a7000,33,44),(0x5717d78f49dcceac06bd7cc,33,50),(0x1de647a1b28016ebf043efa,33,55),(0x68be90c2b42001c0272d9dc,33,58),(0xb1c3791fd5530b3a0878e4,36,40),(0x631b933890adf60d52a396,36,41),(0x766f6f5669a6e3db037dea,36,42),(0x30335bffc744fb22afd28f,38,48),(0x1cc41dcbc7b71dd3bad0fd,38,57),(0x9c60cc6d03475a71a2a565,38,58),(0xa188e4d72db26697b2fd7,40,43),(0xb0e5d92fe30a70182b8f1b,40,46),(0x5ff16663641bb5fee791b4,40,48),(0x61c67129db7851e9d87802,40,57),(0x574649cd6a89541273379b,41,57),(0x2cd61e292f2a2f5b873bcd,42,44),(0x39e873cf3dd2f0b4cd490,42,46),(0x60f2d185b8e95ae32079e9,42,54),(0x1e2f58bb6d21effbe695ca,42,55),(0x3c75240bd277d42affab52,42,56),(0x47616f704875adecbd8a,43,43),(0x1348cade910fa27991d4dc,43,44),(0x241432db4de7a7be3b75b3,43,45),(0xa0e0ef47ea32258982aa94,43,50),(0xe676533c61cc66e51d4572,43,54),(0xc75ca03c4ec04fcf184096,43,55),(0x5d0fbfa4da717238595e8,43,58),(0x5e0fe9fff2750d13ace90b1,44,52),(0x2ba90df4f6da1fe028c7d14,45,57),(0x4979b7afe6d167a07b1c433,45,58),(0x145fd723313dacb7723b953,46,57)]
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
theorem conclusion : AffineWireTree.Solves t2455 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2455

namespace W113Vega13.C08.N2457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x9b0c7f61d48ecfdc1757bc,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x9d3519b057705f6dafc3b0,0x110010002111,[.raw 2 0x35f7fd5 6 0x13b02013a02]⟩,⟨2,0x70a7d9fbd6bcc203a5a2c,0x110010001121,[.raw 2 0x35f7f5d 12 0x13b02013a01380132022408]⟩,⟨2,0x34a5d56ce56c823a673fba,0x110010001112,[.raw 2 0x35f7f57 11 0x13b02193a012b012a1907]⟩,⟨2,0x30fd11b0e7be42442cb7ae,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12e020137020204]⟩,⟨2,0xd2cc14c2f6fe7a433bc2,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x78776748f727710345604,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xcd21d660fc02478847424,0x1100101211001,[.raw 2 0x17ddd7d 10 0x1340224020b06013802]⟩,⟨2,0xe1d6ee216c3bc8560a2c8,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x2cdabca4689175d3bd2878,0x120100111100,[.raw 2 0x37df55f 8 0x137020204012e02]⟩,⟨2,0x228e5dcc0a46b6ff9b79d6,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2457.length) := [(0x28d2ea6206e78a7894d188,12,20),(0x3d53a3983216e1324812004,12,55),(0xd9e3d368f352246fe35c0,14,29),(0x98f077d0a5b1591cf2233c,14,46),(0x2efc6518b3310dab1442ea,14,50),(0x1debeff330bb36f7ecb1aa,14,55),(0xdc87b138236a1459ec1780,14,57),(0x986a58816a1229e26407c,16,43),(0x1216ccb94800fe7cd2a4d9a,16,48),(0xe5dedfe754242b0a84ccc4,16,57),(0xa5c4840c3c823f2bed9594,16,59),(0x27acf424e2087a0206fa0,17,32),(0x1bd82b88398a71e44a5328,17,48),(0x56a2f6eb1a024738a047d2,17,54),(0x75e1dc4940f074ded2ecde,17,56),(0x1066653f456f91db1d07300,18,36),(0x11f602fb1e4acf87bd0bda,18,56),(0x1ddfc897b4e23729ad3aea,22,59),(0x12468488bddc5e5efc3fac,24,24),(0x8ce8aa01915938dacabd8,24,32),(0xdf562df64c01bce4bf13c,24,43),(0x9dc0c6a01b4462f7efdb0,24,45),(0x14674ccc4629c38920595ee,24,46),(0x209afbe3345dc6a8ee94d6,24,51),(0xf3057f367aea834fb95b4,24,52),(0x2049d1ee5b3841517be666,24,57),(0x157cd7d7b0f460088e95d5c,24,58),(0x95916af15566b34d3baac,25,42),(0x8dba8c0840b02a30cb642,25,43),(0x54eef66df6185f72a19f0e,25,56),(0x72a3444922626d55527a70,25,57),(0x5b273e9c4d0d0242735040,28,36),(0x5fb34d77899432f359876c,29,36),(0x46097a73d6afd066a19f5a,29,46),(0x1bebbb1d319373d2d69490,29,50),(0x8c452bed7970d55da62d60,30,51),(0x550f083ab9b2ea92adf3a,30,59),(0x9ee6335214e2afdc48bb4,31,32),(0x51b8ba58973fc7f1690610,31,44),(0x84c89d29bae278ec4e62c4,31,56),(0x35fb55b9741637dff8a48,32,32),(0x1a130f746a9e3ba5c8dc452,32,44),(0xbf39002e50e21c4434e260,32,50),(0xa2f6e6576b135992328ad8,32,53),(0x1f0383a250fb227550a6a,32,59),(0x311e30fa07e956be9c49e4,33,53),(0x2c357b4e5cd9ca671dfa4,34,42),(0x17a2f1047f8906522a538,36,40),(0x5872950d1f6a88144920b2,36,42),(0x248225c45a70a57505b696,36,43),(0x51d064d363a03cbcd1e73,38,57),(0xf0b500659b40d426c75c,40,43),(0xb4c1da2f20f9354ea972c,40,46),(0xebb0199a458e3085d0aa,40,57),(0x1cf629760b3b612f2e868,42,45),(0x26a862537e7c66e55e08a,42,46),(0x17b532693f5af91f31c9d,42,48),(0x18bc0fbf44376ff33dbf58,42,50),(0x188eb1c138ffbf0d96a478,42,55),(0x1ab48b5930e1a7564277cd,42,56),(0x18828e9b17524b2143c598,42,59),(0x6840c16eb7c6b719ad63,43,43),(0x345beba135b2e9945cf2b9,43,47),(0x33d8ca17ab107210be6703,43,50),(0x754d1bd3b66e005dba624,43,53),(0x16e85f6196eade54194046,43,55),(0x2dd922998604770a5f63f0,43,59),(0x6e9e02c38287d4128fc88e,45,55),(0xaec83fb487ce36952ec74f,46,46),(0x8013ff1a0d4e0e845dc0f5,46,57),(0x15ad1e501d3cc02098880dc,47,51),(0x54ae61e7de7c2a9ca24b80,47,57),(0xf9a76dc743ed6145f3ec8e,48,50),(0x2a5f26341374fc7ebccd435,48,53),(0x1ddda0896c08e9f8f61a239,50,50),(0x1d463313550c5ec76e8f1c,51,53),(0x13f6e4d8bb74f36a5f7e8,51,55),(0x176741a6ed5184dcefa4cf3,51,59),(0x17bb573f3516b5c4cd4b01c,52,55),(0x139b2d476c0ebfb2673f99f,53,58),(0x6834be96f34382f047ec7a,59,59)]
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
theorem conclusion : AffineWireTree.Solves t2457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2457

namespace W113Vega13.C08.N2458
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2458.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,63572,0x1001201110000,[.raw 2 0x1f7d5ff 10 0x13b0201390224020b06]⟩,⟨2,0x26924,0x110210001111,[.raw 2 0x35f7f55 10 0x1390224020b06013b02]⟩,⟨2,0x4669a,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,34388,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,16397,0x1101001211001,[.raw 2 0x177dd7d 10 0x134020b040138022404]⟩,⟨2,47179,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12e020137020204]⟩,⟨2,64883,0x1001001211001,[.raw 2 0x1f7dd7d 10 0x1340201380224020b06]⟩,⟨2,32583,0x120100111100,[.raw 2 0x37df55f 8 0x137020204012e02]⟩,⟨2,0x1a006,0x111011000021,[.raw 2 0x3575ffd 6 0x12f02013002]⟩,⟨2,15836,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x26c2b,0x112010001111,[.raw 2 0x35f7f55 8 0x139020b04013b02]⟩,⟨2,13499,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2458.length) := [(10753,0,0),(21291,0,1),(21205,0,2),(20903,0,3),(20542,0,4),(21250,0,5),(21677,0,6),(21547,0,7),(21530,0,8),(21604,0,9),(21468,0,10),(20863,0,11),(21231,0,12),(10206,1,1),(21812,1,2),(23342,1,3),(23015,1,4),(20743,1,5),(20514,1,6),(20456,1,7),(20355,1,8),(21149,1,9),(21675,1,10),(23204,1,11),(21388,1,12),(10795,2,2),(22950,2,3),(22879,2,4),(21071,2,5),(20370,2,6),(20486,2,7),(20353,2,8),(20191,2,9),(21551,2,10),(23214,2,11),(20922,2,12),(10949,3,3),(21953,3,4),(21255,3,5),(19714,3,6),(20732,3,7),(21691,3,8),(19763,3,9),(20671,3,10),(21986,3,11),(22488,3,12),(0x7a8ab,3,51),(53307,3,53),(10895,4,4),(21236,4,5),(20357,4,6),(20675,4,7),(20862,4,8),(20220,4,9),(20890,4,10),(22083,4,11),(21347,4,12),(10707,5,5),(21313,5,6),(21529,5,7),(21273,5,8),(21973,5,9),(21534,5,10),(21001,5,11),(21915,5,12),(11546,6,6),(22508,6,7),(22262,6,8),(22426,6,9),(21247,6,10),(19418,6,11),(20986,6,12),(10992,7,7),(21511,7,8),(22123,7,9),(21655,7,10),(20972,7,11),(20574,7,12),(10725,8,8),(21960,8,9),(21908,8,10),(21653,8,11),(20707,8,12),(11098,9,9),(21328,9,10),(19599,9,11),(21097,9,12),(10550,10,10),(20733,10,11),(21905,10,12),(11062,11,11),(23184,11,12),(0x2492b,11,43),(0x1d21d7,11,45),(10258,12,12),(18566,13,43),(0x861da,14,36),(12241,14,43),(0x26387,14,44),(13505,14,47),(0x49410,14,50),(0x2ef90,14,54),(0x7b652,14,55),(0x5d60c,14,56),(0x86e49,14,57),(67763,16,57),(0x2ac13,17,55),(535,18,43),(0x4b47b,18,56),(0x6ed9b,21,50),(17403,24,43),(42583,24,45),(0x58efd,24,46),(0x1a60d,24,51),(0x4a51b,24,57),(0x3b9bf,24,59),(0x9ccaa,25,57),(10176,29,43),(42368,29,50),(0x7ebc3,31,51),(0x7c8d3,31,53),(0x5692c,31,55),(0x1c875,32,44),(30473,32,50),(0x7b99c9,34,36),(27486,34,43),(0x31e94,34,45),(97342,34,56),(0x34700,35,50),(0xcdb82,35,53),(0x1f8f12,35,55),(0x20c5c,35,57),(88673,36,42),(0xa5513,36,57),(3433,37,43),(4229,40,43),(54219,42,45),(8521,42,47),(55827,42,50),(38513,42,56),(7878,42,57),(3359,43,47),(80844,43,50),(12722,43,53),(19447,43,56),(0x44565,44,51),(0x9f19f,45,49),(0x642c5,45,53),(0x192c44,45,57),(0x808a0,46,57),(0x14f250,47,51),(0x33632,48,50),(0x8ccf2,48,53),(0x168253,49,57),(0x606c1,50,51),(0x3766e,50,56),(0x27c72,50,59),(0x8fb3b,51,53),(64327,51,55),(16693,52,55),(0x3b438,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(278,![27,6,-40,4,-25,14,-38,-9,10,-9,24,2,40]),(26071,![1,3,0,-2,-2,4,-1,-1,0,-1,-1,3,-4]),(29846,![2,-2,-4,-4,-3,1,4,3,1,2,1,-3,-2]),(552,![20,-23,-38,-40,-31,6,40,25,13,23,7,-32,-23]),(41,![0,27,26,-31,-2,0,-10,6,21,-7,-25,-40,27]),(326,![20,16,-1,18,-10,-29,21,-5,40,-25,-3,11,-11]),(2033,![4,7,-18,3,-3,-5,-22,6,6,-10,12,-12,40]),(172,![22,40,-39,-32,-32,23,10,6,12,-27,6,-4,-32]),(2212,![3,6,3,14,3,-6,-11,2,-9,-24,9,40,-4])]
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
theorem conclusion : AffineWireTree.Solves t2458 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2458

namespace W113Vega13.C08.N2460
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2460
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2460.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x30e0fe9c2fc7c3e787b564,0x210010001111,[.raw 2 0x3df7f55 8 0x13a020139020904]⟩,⟨2,0x743595e88bd700572258c,0x110020001111,[.raw 2 0x35fff55 33 0x13a0202f73901c838193602c52e01962c062b0126461f0a1d018c181417039017]⟩,⟨2,0x237354b5c6e1e7f55416c8,0x1000120111100,[.raw 2 0x1fdf55f 31 0x1c3390a3001c32d082b541f041901a218021702150211080f03a417012f02]⟩,⟨2,0x29fca95c65f424dec9eb48,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x9d8fffcb84a8370a1c43c,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1338a80f5aa3027566fe4,0x100120111100,[.raw 2 0x37df55f 23 0x2d3a28390f38142c012b041f041e021b12182d13012e02]⟩,⟨2,0xeeba383d0a40661e366e4,0x120100111100,[.raw 2 0x37df55f 8 0x137020204012e02]⟩,⟨2,0xa227d1633410b76eff708,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x2274fd373fb6856bf0764,0x1100101011021,[.raw 2 0x17ddd7d 10 0x1320224020306013802]⟩,⟨2,0xb4570e6a95d2df835a5c8,0x1100101211001,[.raw 2 0x17ddd7d 29 0x1af3901af2d072b0421481f041902150194120210040f02ed15013802]⟩,⟨2,0xe13ecc7c6fea60b4bd2d0,0x1011021000011,[.raw 2 0x1d7dff5 23 0x12e022d3a28390f38142c012b041f041e021b12182d13]⟩,⟨2,0xb706f177316bfe7b6433c,0x1001001211001,[.raw 2 0x1f7dd7d 28 0x13402413a55396938142c012b64241e22061d161b06181810018c17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2460.length) := [(0x48c6b5ac4e07b16b189898,3,24),(0x2080a8d40788dedf32523c,3,38),(0x61ee912a8fb16713f3440,13,43),(0x4e1fc0738a96d7346ea04,13,58),(0x2ce179dc636c4a45efadf8,14,48),(0x84fc10087673cb142d45c,14,56),(0x3f04e0f41ced6211327d0,15,48),(0x491d0716139d602e7ba8a,16,43),(0x986b7d33cf83fab100f78,16,45),(0x2625654b057d8ff50af718,16,55),(0x78d879dadb1ffe68a2b89c,16,58),(0x59427a4b7868794762c70,17,29),(0x28bffd2ab60ce15d46368,17,32),(0xdd32943431b5b6256b2d8,17,50),(0x338f5866ecd356d9468288,17,57),(0x6352e37cb37e000dec900,18,43),(0x175f51fc4af301511f5fe0,18,56),(0x1ddfb166242850bda2fcb4,19,57),(0xf93d9cfd2eb7ebfa94f90,20,24),(0x2eef4331fa7e9d4d0d218,20,46),(0x504ac66d6535f4d962ceb4,20,48),(0x157e3ea3c51ac9d2a4d98,21,29),(0x665a2329611d9ebb372fa4,22,46),(0x648859e4f308b983ab338,22,56),(0x405310575f171e4c637f8c,22,57),(0x42effcde398e7f536b46,23,43),(0x33efcfd4ba895aab53a18,24,24),(0xe45a738235a03a6e49648,24,32),(0x7388839240f8283ca4eebc,24,48),(0x81d78793d25762ac5113c,24,52),(0x244dd28f62566699dff660,24,55),(0xa5cc3e3314545e17d040,25,43),(0x3ad605357c5861ae3e9c4,25,51),(0x1357e42ddf3eee05c536c,25,55),(0x462f5802f5434cc982e8c,26,55),(0x1d035a1f1d21e2a952a774,27,46),(0x83b9d0ee25310b7f5770,27,51),(0x11b28a532f69e8f0106990,29,32),(0x1d7bcdd3b16889a57f74ec,29,48),(0x1ce5f668ec16dd0005c0ac,29,51),(0x1e30e0203dc4e57211f324,29,52),(0x1ad16d9f6c5c4b1026b87c,29,57),(0x13cfcbe5be3fceaa6c7968,31,31),(0x18acae1b09461d2beb7aa,31,43),(0x36115a0c5221009b3d4020,31,44),(0x1665993fdea80659682690,31,47),(0x3dcabbe919b82eb3051674,32,44),(0x3e9d00ce8d101571b2ee8,32,50),(0xb33a82db7f84b7adae32,33,43),(0x259570a216128109e43664,33,56),(0x8eab952fbb901792be9ac,36,42),(0x2a6fcaf553e1b89d794f6,39,42),(0x451df1e83ea5c17f5ea5,40,43),(0x20bef6410516e46ed7ae,41,43),(0x703dbc6ed319dd21e0ae6,42,44),(0x32d05fb7412d5e478e64c,42,46),(0x4e414155a18f56bfe8e5a,42,48),(0x82879d1bab27c4d27b48,42,55),(0x8b2d61f2806fcc3c03132,42,56),(0x337c3d9b032354130494,43,43),(0xf4330c34e44a167c8cb2,43,44),(0x72bb61b0f76c3b9bf1015,43,48),(0x539d764e068eed1bf89aa,43,57),(0x38c518f61c5b9b6b5d48ec,44,52),(0x2dcf43fd3cb20beab5f59a,45,55),(0x1d3b598a3fdeaa87c4414,46,56),(0x6b98e1453af38c535a4e0,47,51),(0x158ff82e02f010ecb1e0de,47,52),(0x4405ade9f814f31c1d6d0e,48,50),(0x62d1879f18916004bb6994,48,55),(0x2017783e8c839c9fab137a,48,56),(0x8b2efe2819fdf9e7727aca,48,57),(0x406a46632c4060c5751a3e,50,50),(0x299e53b542e6dca1034260,50,57),(0x14a84cea91a7e83671c4aa,51,56),(0xf85720d2ae69a3c150bbd8,51,57),(0x1589fcf394d6faffa9c324,52,56),(0x1e4faa987b72bdd419f8da,53,58),(0x77b52e16ad574489415840,55,57),(0x10e700f02bae0e90f78f26,57,58)]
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
theorem conclusion : AffineWireTree.Solves t2460 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2460

namespace W113Vega13.C08.N2462
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2462
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2462.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xd344359,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x55f4a50,0x111021000011,[.raw 2 0x357dff5 31 0x12f0201c3390a3001c32d082b541f041901a218021702150211080f03a417]⟩,⟨2,0xc6ec937,0x1001001211001,[.raw 2 0x1f7dd7d 10 0x1340201380224020b06]⟩,⟨2,0xcde07f6,0x1000120111100,[.raw 2 0x1fdf55f 31 0x1c3390a3001c32d082b541f041901a218021702150211080f03a417012f02]⟩,⟨2,0x554ea38,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x6642541,0x2011010001111,[.raw 2 0x3d77f55 6 0x13b02013902]⟩,⟨2,0x38d17e9,0x110010021111,[.raw 2 0x35f7f55 36 0x53b7d380196370f3601963501ff327d2d042b06216a1f0c1a301801fa03029d1b013a02]⟩,⟨2,0x7443c7,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2462.length) := [(0xa6d2a,0,0),(0x14dc66,0,1),(0x14dbaf,0,2),(0x14dac1,0,3),(0x14d993,0,4),(0x14da49,0,5),(0x14db5c,0,6),(0x14dbaa,0,7),(0x14d9de,0,8),(0x14d88e,0,9),(0x14dd1c,0,10),(0x14df32,0,11),(0x14da87,0,12),(0xa6f38,1,1),(0x14d9b1,1,2),(0x14d5f5,1,3),(0x14da69,1,4),(0x14d98f,1,5),(0x14dd22,1,6),(0x14dac6,1,7),(0x14d7dc,1,8),(0x14da90,1,9),(0x14db8c,1,10),(0x14e046,1,11),(0x14dac9,1,12),(0xa6d70,2,2),(0x14dbb4,2,3),(0x14dc1d,2,4),(0x14dbb9,2,5),(0x14da21,2,6),(0x14dbaf,2,7),(0x14daa3,2,8),(0x14db7a,2,9),(0x14da83,2,10),(0x14d9ab,2,11),(0x14db0b,2,12),(0xb25508b,2,47),(0x2b7eaede,2,50),(0xa7173,3,3),(0x14dcf0,3,4),(0x14dcb8,3,5),(0x14da87,3,6),(0x14d94d,3,7),(0x14e14c,3,8),(0x14daac,3,9),(0x14da03,3,10),(0x14d5d3,3,11),(0x14d9ef,3,12),(0x1a1b3f01,3,14),(0x9395adff,3,53),(0x487a6f34,3,57),(0x4fd07f51,3,58),(0xa6d0c,4,4),(0x14dbb7,4,5),(0x14daed,4,6),(0x14dbdc,4,7),(0x14dc3f,4,8),(0x14dccb,4,9),(0x14db05,4,10),(0x14d8a1,4,11),(0x14dc07,4,12),(0xa6e3f,5,5),(0x14d96d,5,6),(0x14dbc6,5,7),(0x14dc55,5,8),(0x14dc6e,5,9),(0x14da1f,5,10),(0x14d785,5,11),(0x14dbae,5,12),(0xa6f28,6,6),(0x14d820,6,7),(0x14daf2,6,8),(0x14d8d2,6,9),(0x14dbf4,6,10),(0x14e07e,6,11),(0x14d983,6,12),(0x4b8e4e1f,6,50),(0xa6e95,7,7),(0x14d998,7,8),(0x14db47,7,9),(0x14dad8,7,10),(0x14d92e,7,11),(0x14db6e,7,12),(0xa6ef9,8,8),(0x14d994,8,9),(0x14dac2,8,10),(0x14daa4,8,11),(0x14dad1,8,12),(0xa6c08,9,9),(0x14daa4,9,10),(0x14df8e,9,11),(0x14db06,9,12),(0x56a9768e,9,45),(0xa6dcb,10,10),(0x14db5e,10,11),(0x14da4f,10,12),(0xa6cd6,11,11),(0x14db6b,11,12),(0xa6e4b,12,12),(0x6d8d402,12,43),(0x1651820,13,43),(0x121b86a,14,43),(0x67ec241,14,44),(0x11c7e8e,14,47),(0xa6a8563,14,50),(0x12f28412,14,56),(0xa636c3,15,43),(0x2f06c60e,17,36),(0xed59b4,17,50),(0x19eb74a,17,58),(0x27c6e3b,18,43),(0x2c1868,18,45),(0x9d51215,18,54),(0xe407f07,18,56),(0x86882d9,18,58),(0xd8baf,19,43),(0x2e4feb0,22,46),(0x241555c,24,36),(0x35ca45,24,43),(0xb44af7e,24,46),(0x1b0d8090,24,48),(0x26fef47,24,51),(0x46f3fb4,24,55),(0x20054c8,24,56),(0x119e20fd,24,58),(0x10b4a01,29,31),(0xe8c923c,29,35),(0x18d04f,29,43),(0x3bf35a6,29,52),(0xd7fdc60,31,50),(0x126aaa43,31,55),(0x345d823,32,50),(0x8f1a09,33,43),(0x1447c029,34,45),(0x5557359,34,46),(0x40178c6,34,53),(0x3a6f9fee,34,57),(0x3832cde9,34,58),(0x33b1884a,36,51),(0xd0a500f,36,53),(0xae03c84,36,55),(0x329886be,36,56),(0x327c6968,36,59),(0x51787a,42,56),(0x122d67,43,43),(0x750e95,43,46),(76775,43,57),(0x340f76e,43,58),(0x34610536,44,57),(0x3068e254,45,55),(0x5b5356e6,45,59),(0xbe80d67,47,51),(0x337c7786,47,52),(0x25b09913,48,55),(0x3406806,50,51),(0x2360e38b,50,52),(0xf5d39fa,50,56),(0x2ea4bbe4,50,58),(0x69c0739,51,54),(0xa1c63a5,51,57),(0x26f7d6e,52,58),(0x3346839,55,57),(0x2472f9a4,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x196ab22,![0,3,1,0,0,0,-2,-3,2,-1,0,-3,4]),(0x190ab,![12,-16,-24,40,-6,-5,0,19,-22,30,6,-30,23]),(0x932d6,![17,21,8,-40,-22,-14,-13,34,-24,5,19,-10,-2]),(0x1d5e52,![12,-24,4,13,-9,-5,40,-6,-4,21,4,-16,-14]),(0x114533,![8,17,8,-16,-7,-7,-12,8,1,26,-1,-40,18]),(0xa0730,![5,12,6,-40,-8,-10,15,-2,25,-3,-2,10,-22]),(0xdd5cd,![3,-5,-1,-12,-7,9,34,1,-2,17,-7,-6,-40]),(0x15d23f,![14,28,1,-40,-17,-10,-5,14,-27,0,15,11,3]),(0x903fe,![17,-7,-5,-6,-14,0,40,0,8,38,-7,-34,-17]),(0x166032,![9,21,-11,-20,-6,-17,33,-19,-5,-7,4,40,-9]),(0x1ea0d,![6,-19,-4,40,-3,-1,12,-10,22,-22,11,4,-20])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t2462 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2462

namespace W113Vega13.C08.N2463
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2463
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2463.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x6ef8b178a10482487b0,0x111021000011,[.raw 2 0x357dff5 31 0x12f0201c3390a3001c32d082b541f041901a218021702150211080f03a417]⟩,⟨2,0x58a3565913bc888cb0,0x1001001211001,[.raw 2 0x1f7dd7d 22 0x13402463b4b38032b021e1e1b02133a10020f019611]⟩,⟨2,0x6ef5f516a7fafad5c10,0x1000120111100,[.raw 2 0x1fdf55f 31 0x1c3390a3001c32d082b541f041901a218021702150211080f03a417012f02]⟩,⟨2,0x86e6dba0d6444850170,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x718c2479220df4ad790,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3497e6963bcf3aaa8f0,0x1100101210001,[.raw 2 0x17dddfd 25 0x2ac394b2d0c2b072a281f0a1550120a100390110138020304]⟩,⟨2,0x33d8ef7a6547f267a50,0x1100101211001,[.raw 2 0x17ddd7d 29 0x1af3901af2d072b0421481f041902150194120210040f02ed15013802]⟩,⟨2,0x1f5293e6a1b9a8206d0,0x100102111000,[.raw 2 0x37df57f 10 0x13b020304012e020204]⟩,⟨2,0x1f246b1e6f47f2d80b0,0x100102111100,[.raw 2 0x37df55f 10 0x13b0203020206012e02]⟩,⟨2,0x518290fbe1ecebc15a0,0x1011012000111,[.raw 2 0x1d77fd5 10 0x12e020204013b020304]⟩,⟨2,0x2e103869bffc7d11340,0x1011010201111,[.raw 2 0x1d77f55 29 0x22a0129022801261e210a1e1e1a0184160a140a110a0d02ca17013b02]⟩,⟨2,0xf31c202155a65e0900,0x1011012001111,[.raw 2 0x1d77f55 10 0x12e0203020206013b02]⟩,⟨2,0x12370fd1c14c1172120,0x110010021111,[.raw 2 0x35f7f55 29 0x37383c373c356e32372d022b02212e1f041a1618020d6e037819013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2463.length) := [(0x2e171f2b1f11bbcba540,3,18),(0x292a3d1c07a11827f20,3,19),(0x258571613789085cd960,3,29),(0xf88d65d2ca991f80420,3,33),(0x38410e63fcde798bf70,3,40),(0x199fb00cd283042272,13,43),(0x1dfe71625a509f47920,13,50),(0x82059f1f23a9d8b7f20,14,31),(0x809e3f11d417dafbc8,14,43),(0x3679fcdcfc18ac3b7e0,14,46),(0x21e921851daebed91b60,14,50),(0x10f828c9a06cd2dadb0,15,43),(0x1578d54b194c1cdb80,16,16),(0x1cf244b82390c21ba7b0,16,45),(0xa402fed59fdda825f70,16,50),(0x897082073157f6ae8a,17,43),(0x169b5f9c496b95ae720,17,59),(0x7045a6ae6a86e9f100,18,26),(0x98a5c4b2521da652aa0,18,31),(0x1182115025be0b439a20,18,50),(0x2140df7b645a10faa60,18,52),(0x37a3983ec33d9f44c80,18,54),(0x50879d678302107d1f0,18,56),(0x2d11240f541385380460,18,59),(0x4c62a947c80cf3180c0,20,24),(0xb87e14ecfe091a84e90,20,48),(0x596732efc5a94148290,20,50),(0x5476029bed3900bc180,22,24),(0x13b2d5f664726eb53ba0,22,36),(0x1fdb09c36316d07fe38,22,43),(0x1b3369b27f87f4433530,22,46),(0x2eea1def3456f529760,22,50),(0x1f0f2b0746554c56110,23,50),(0x2e7c6189f1bb0df6220,24,24),(0x18b8d2ba8eb1b9fcba90,24,46),(0x19fa49738972012cd6c0,24,48),(0x6fd57bb4acaf16cf110,24,54),(0xe775eee3e64f4086a0,26,51),(0x86ce2fd617c9b438fe0,27,31),(0xddaebea14cccb4abe90,27,46),(0x38bbd7881205b0a2b40,27,52),(0x1396c88a3b003abd6d80,27,59),(0xe3e95fe180e8a04010,28,59),(0x602315a509ab23e5fe0,29,31),(0x7251848ef9777af998,29,43),(0x14b26896ecd537b1c640,29,45),(0x927136633ac21dc01e0,29,46),(0x8758a36727ac8b20630,29,48),(0x384911424bee7bf2460,29,52),(0xd595109f4a9dc5adfc0,29,54),(0x2ad0f0ceac9b43de1f70,29,59),(0x60a5c112827ccc28fa0,30,51),(0x294d7d0d07f533a58d0,31,47),(0x7cc508874ab87edfc20,31,50),(0xec11fd8ef2f641192c0,31,53),(0xf3bce4f6e56288d0220,31,55),(0x1dac4c6429d8cfdf88,32,43),(0x4dbca64d7337ea2c5e0,33,36),(0x34cb9d987965cc39490,33,50),(0x4fc3889576c0164122a0,36,53),(0xaccf17005643da277,38,43),(0x27b0ac02ac1d17decc,40,43),(0x3454bb8fbcd75853c8,42,47),(0x144dfaf384f4cb44f8,42,56),(0x405eb0bd396139f18,43,43),(0x117549373cdf8ac7c9c,43,48),(0x6779b30e49d3cbcdb23,43,50),(0x2035b9f1c1156add238,43,57),(0xed59413366b22638130,44,59),(0x104605cefe2e603b3230,45,55),(0x2f2320cf2033375f3f8,46,46),(0x13ea84a2ebe7e8d7ed30,46,50),(0xe561eeeaa9b96e6a278,46,56),(0x1f053fb4de911c5b7260,47,52),(0x156241a2d4ed0242d4a0,48,51),(0x1a5d43ce35c20128c58,48,55),(0xca3fc79146ba91fd98,50,54),(0x6507d1e6e88a8d531f8,51,59),(0xdb9475521565808ec0,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2463 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2463

namespace W113Vega13.C08.N2466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 28 → CachedRows.Data := ![⟨2,0x925b5698fb85aef86a8,0x112011000011,[.raw 2 0x35f5ff5 21 0x12f021438143614341432012b10180a1402112d11]⟩,⟨2,0x434921395d83269b620,0x110112000110,[.raw 2 0x35d7fd7 8 0x138020704013402]⟩,⟨2,0x119f4a0fb67a0d24a1ce,0x110102000110,[.raw 2 0x35dffd7 8 0x138020134020704]⟩,⟨2,0xbf06c14f6181e886a86,0x120101000110,[.raw 2 0x37ddfd7 31 0x138027d367d347d2f01962d192c0d2b07280126321814163c143c0d02c519]⟩,⟨2,0xbc02cace40e6bf97a1a,0x121011000011,[.raw 2 0x3775ff5 15 0x12f0219361930192e012b0126190b]⟩,⟨2,0x2f581893435d2a259ce,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0x200dcd83b250d19cfce,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x1c6d9a19c2c78f32dbae,0x1101001010012,[.raw 2 0x177ddf7 35 0x1320206eb36323103a92e152b012a322701b41f01961901aa181e170a16141504a619]⟩,⟨2,0x6f0a0f7f810247bcf3e,0x1001001211001,[.raw 2 0x1f7dd7d 35 0x1340201fa3802ac3702c536193501c8310c2b012a01291e1e01dc190a18781004d819]⟩,⟨2,0xea1dd45a44070e0ac4,0x110110200110,[.raw 2 0x35d7fd7 35 0x1fa3802ac3702c536193501c8310c2b012a01291e1e01dc190a18781004d819013402]⟩,⟨2,0x21461c77199e946d46a,0x110211001011,[.raw 2 0x35f5f75 38 0x12f022402030604a638088136193404a63203db2e162b022901be1903b81814150a1404bf17]⟩,⟨2,0x94feaa45450365b9222,0x110201001110,[.raw 2 0x35fdf57 37 0x13802030401fa367d3201962f01962e072b012a012902ac24322232190182180a1201c819]⟩,⟨2,0x9eb1a9b274c8d2f313a,0x110200101100,[.raw 2 0x35ff75f 19 0x136020532052e0a24021f021d021904180a0f]⟩,⟨2,0x5125ae79ee5c947247e,0x110100201100,[.raw 2 0x35dff5f 23 0x1360201290521051e0a1a2019051705150511050d6913]⟩,⟨2,0x6d3643ff92ab5e0a18a,0x110100200110,[.raw 2 0x35dffd7 10 0x1380222040134020704]⟩,⟨2,0x9a161651cf1af67a370,0x1001010111201,[.raw 2 0x1f7757d 28 0x1e13401fa310b2b01266e1a5a180a170a160a11640e048d15013802]⟩,⟨2,0x2cf54f5b947c09733d4,0x102100111100,[.raw 2 0x37df55f 25 0x143805372d361432142f192c012b0a1a101802113215012e02]⟩,⟨2,0xc8594c122f4a6bc6178,0x120100111100,[.raw 2 0x37df55f 30 0x19376e361930192d192c032b012618200e1d0e1a0e0f0a0d01aa19012e02]⟩,⟨2,0xd84645e0fc0af229b0,0x1020100110100,[.raw 2 0x1fdf5df 36 0x1fa3801fa36193464327d2e7d2d0b2b02290328012628196418320c01961b012f020304]⟩,⟨2,0x8f85a9dd17d3a9e7c58,0x1001210110001,[.raw 2 0x1f775fd 37 0x1fa367d3201962f01962e072b012a012902ac24322232190182180a1201c8190138020304]⟩,⟨2,0xc11d5f33529e381fd8e,0x120101010001,[.raw 2 0x37dddfd 15 0x1938012b0128190701370134012d06]⟩,⟨2,0x3ca83b4c86abef79bf6,0x1001010110201,[.raw 2 0x1f775fd 23 0xd2b072a012602ac230a1a78183c0e02c50f0138020304]⟩,⟨2,0x424adf54d2610394708,0x1021010110001,[.raw 2 0x1f775fd 15 0x192e012b0126322219090138020304]⟩,⟨2,0x33f871cb10ca58f0504,0x121101010001,[.raw 2 0x375ddfd 28 0x7d380196367d2f01962e0c2b0726461d0a1b32183c1202c515012d02]⟩,⟨2,0x4dc9d07d1152329aeac,0x1000101211001,[.raw 2 0x1fddd7d 10 0x1340224040137022304]⟩,⟨2,0x10c93f3cb476c95fd9e,0x2110111100,[.raw 2 0x3fd755f 35 0x14380a360534192f0a2c012b0a270a23021f021a021916180a03231b01360132012e06]⟩,⟨2,0x15bc8f25048921becb4,0x1010010020111,[.raw 2 0x1df7fd5 34 0x1b9381930502e01b92d142b0a1f4a180a150a1420100a0f2a0e340d02bb1b012c02]⟩,⟨2,0x84c9a58a1051c72f6,0x1001010120110,[.raw 2 0x1f777d7 46 0x5bc38068737193505d5324b3005bc2d1c2b03260baa23141a02b61904b0180a150bf51b1938012b012832031909]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2466.length) := [(0xb9ded77988fe6cb187c,3,40),(0x2c3d0963e5002d322b0,13,14),(0x33146d466933c038858,13,31),(0x1d4e4081b40d195fe62,13,43),(0x20a868250601b0b55b2c,14,16),(0xaf3c70f89628a2ae428,14,20),(0x1a053b3f357425fba528,14,22),(0x16974ea817d1b1e46850,14,29),(0x591de3e947665504352,14,43),(0x156d75df2eaf09d34208,14,46),(0x3cd9f11b2bbed3bfb22,15,43),(0x24d64f951da67a43ca42,15,54),(0x1faff41eec2e38f5519c,16,16),(0x27a67fe2fa2e74d7dd4,16,43),(0x8563bd01320a5664110,17,18),(0xaa6b616d976b8d42200,18,32),(0x5790667e4dd6d2bdaba,18,43),(0x1c1951993ccd85e80648,20,52),(0xb54a53f286b781c7140,21,24),(0x22368c35a917a25e98e0,22,24),(0x1c94893401121662ca04,24,24),(0x3ca6cd1d123aad90908,24,25),(0x58ac53f630e2bf8b64c,24,40),(0x60feea47e302b2a4158,24,42),(0x58d13a764ab1936f378,24,43),(0x7fc5fe192a1884b44be,24,52),(0x86ccbeebe457fd495c4,25,25),(0x1971428ca6cc58644e00,25,28),(0x7732f470c68d3fa2de4,25,29),(0x1fec3f1c9eea88f05e,25,42),(0xa6663200b055ed338a,27,43),(0x74fbf42e86f74982630,29,31),(0x19f1b4522f3b2e1fd42,29,38),(0x1e999988212cb0a75da,29,43),(0xdbae913e0e4d39f5ca,29,53),(0xbab8fdcca2e7d396b1c,30,44),(0x2564e0401f2ed0bd2482,30,54),(0x3dbe7bd44a653db444,31,40),(0x67dd5d82106678dd4,31,43),(0x1d9a14ca5f6240d9a380,31,47),(0x857aacfaf6af5f07cc6,31,54),(0x23f27a6556c9425389c,33,43),(0x54bdb78ca1ba86b0ba60,33,54),(0x26f1083fe4c6947400,35,41),(0x17b6bbaa2c6817b62ff8,36,38),(0x6f5765a9fb0f6a9500b,38,44),(0x1d11023ab3779c6b62a,38,46),(0x34e10362076ac37dbd0,38,50),(0x76de815642a7713b613,38,54),(0x659f015f9dbcdf7c471,38,55),(0x66199479088877ad2f,40,43),(0xc1c925ee8e05ddc6618,40,46),(0x11e2de944f2d11544ad,40,47),(0x5bf28841843ea37eeae,41,52),(0x80c05ca23dd9ad6c354,41,54),(0x59eec09e055845920,41,56),(0x3b76bdca8687aec180,42,43),(0x477ee6175bbe2580a18,42,46),(0x5e69effe492a3d2bef5,42,47),(0x1a8996bbc7421c0d644,42,50),(0x5cd021c2e55f7fdcf8e,42,56),(0x1f6fad3f0547dc47ce,43,43)]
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
theorem conclusion : AffineWireTree.Solves t2466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2466

namespace W113Vega13.C08.N2470
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2470
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2470.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5d77ff6414b067769e95e,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13b0219300d2b022a012604a624141f781e781b6e0e0a0d04f115]⟩,⟨2,0x1a54a6a1c244dad17ca5a,0x1002100111000,[.raw 2 0x1fdf57f 8 0x13b02012f020204]⟩,⟨2,0x8af83aad51f454a1cd210,0x110211000111,[.raw 2 0x35f5fd5 27 0x19300d2b022a012604a624141f781e781b6e0e0a0d04f115013b02]⟩,⟨2,0x3008ee07c41e25a65b5fe,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13b020204012f02]⟩,⟨2,0x28cca79ff0c21fca05b8e,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2e91e514824f5153db648,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13b02492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115]⟩,⟨2,0x3146b86df72b888d5f0ba,0x112011000011,[.raw 2 0x35f5ff5 8 0x12f02013b020204]⟩,⟨2,0x98c5446d24352db7149ee,0x1001010210011,[.raw 2 0x1f77df5 31 0xf3b0a3a0f370a32052d012b0a241422041f10190616021032190136020604]⟩,⟨2,0x545c29292c04620b1daec,0x120100111100,[.raw 2 0x37df55f 24 0x193b193919375036012b20200c1d161a160f01a013012e02]⟩,⟨2,0x17914c324e2225bc77ea6,0x1001001211001,[.raw 2 0x1f7dd7d 29 0x13402053a05391937233605350530052d1e24021f021e0e19020e2319]⟩,⟨2,0x35a8b4b79ae3a2701172a,0x1101001010012,[.raw 2 0x177ddf7 35 0x1320206eb36323103a92e152b012a322701b41f01961901aa181e170a16141504a619]⟩,⟨2,0x1daaee2a131f18b3e180a,0x100100111102,[.raw 2 0x37df55f 25 0x53a7d363232032b1c1f041a16191618041304114b15012e02]⟩,⟨2,0x2b50191bc5ee0b73ee88,0x10110201110,[.raw 2 0x3dd7f57 19 0x12702193a193619341932012b012a3206320f]⟩,⟨2,0x3a605e7321146615f1f0,0x1021010010011,[.raw 2 0x1f77df5 21 0xa3b0a370a2e0a2d012b0214060d190f0136020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2470.length) := [(0x2b90005a93f536d0deaca,3,40),(0x42191d23409c8fa30a0e,6,40),(0x557eca549acfc26d92148,13,14),(0x41b94ff1ae6fe04afbe52,13,50),(0x96709fe483dec82dee960,13,57),(0x19109a06f59d9d9ff428c,14,14),(0x2f546063c788adb0940fc,14,22),(0x5949192e70b759f4d65c,15,43),(0xa884cc7d291767906069e,15,54),(0x9440181e60066453f35ec,16,26),(0x8320cd3c2a85a7b9c19d0,16,31),(0x872f92125109fb93998e,16,43),(0x3bd6af547f157e87ad1a,16,48),(0x4167566052f3b3e271c64,17,32),(0x872f1c6ec1668561d8fd6,17,57),(0x10d840587f2f2d252b16b4,17,59),(0x769387927bad1e3be474,18,43),(0xd820c28d1e6da8256c168,18,48),(0x2affb88af6b0f6e71f254,18,50),(0x91216549b0a84bcae80a,18,57),(0x77b3d73d2de7785d782c,19,43),(0x441de0870eafa4145cefa,19,50),(0x41f57e48f9bba679c30e0,21,24),(0x32ae4f81a26caae208d60,21,58),(0x14926bbf2bce23c13c298,22,24),(0x1bb9d634f8ebf17fb1414,22,25),(0x165d9d9f4f1c48368c600,22,31),(0x4d60fa4dc6007077b76ac,22,45),(0x200c077ed68b7a04d688e,22,46),(0x8abfc83f586d37adb4abc,22,48),(0x9c53438451a57701c6a80,22,50),(0x3242091756903b6623b3c,24,24),(0xa4f27cd91cff3a1e7a9e,24,40),(0x5dc40fc9651dbf73b1be,24,42),(0x418760b3cad3a1141cd3c,25,27),(0x60a56e3a1ad51c99498b4,25,28),(0x9d99fa04822860e0b96,26,42),(0xfa2ebfd071468646c1a4,26,43),(0x2893eb994d322b8c2af4e,26,45),(0xf3d2ad3c32be4631448a,27,43),(0x77ad5ea8fe2afd0f5a34,28,36),(0x60bd8bd1768918b84720,28,43),(0x94f33a9642f4cf01e1da0,30,31),(0x85040581f63378215af6,30,43),(0x4354a4819ae113c24bfe0,30,54),(0x5c422927f1c4c2c8b744,30,55),(0x125ad88c2d61172854048,31,31),(0xdc20127a9673415aa486,31,39),(0x4e3bb9731142cf017cb4,31,41),(0xcdf4eaf6316bab6b2264,31,43),(0x662fb10184d2d715f1ac2,31,47),(0x1975bc9e24498044d2e6c,31,49),(0xb2ed22cc03a56172c00ba,32,44),(0xa40a89ac22c37a5ef6038,33,54),(0x100861a69c70cdf039f9e,33,57),(0x401a6e7bd488154f5162a,33,58),(0x5a8ec34a1cc8e379c4f2,35,42),(0x574d747245a9d3e14f71,38,44),(0xc17d6527bb554a4696bf,38,52),(0x4e206ddc4834db0ed4fcf,38,54),(0x2dc4953727995a46792eb,38,59),(0x1b853953e20a7eb4779f5,39,42),(0x18f94c9afecf0e83aa38,40,43),(0x5d4952c7859260887a5a,40,45),(0x22d489d9dfd1029a32ff7,40,46),(0x2857948cbe07f9339fd65,40,57),(0xb45c499c55197c74bcdd,41,45),(0x179128a8ac2158b7e64ae,41,54),(0x1c79e6c740e1fa92840ff,42,44),(0x9bf885b14aa30ef87470,42,45),(0x22d4467df0a9bb07ac239,42,47),(0xd9813691aa2652ad6024,42,55),(0x625c56f3d103ae3ac618,42,58),(0xbc30d47dc8e09a82569,43,43),(0x981a66f165511024e2ef,43,55),(0x1d6342022f81f87b32a7,43,58),(0x1f15a2ce2c4e536018aaf,48,54)]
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
theorem conclusion : AffineWireTree.Solves t2470 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2470

namespace W113Vega13.C08.N2472
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2472.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x21e948b1d9e4b78812c03f8,0x110020000111,[.raw 2 0x35fffd5 25 0x13c02053a05390f2e052d0f2c14240818021714060a031915]⟩,⟨2,0x2a989a7f587e5ae86a6ad18,0x210010000111,[.raw 2 0x3df7fd5 8 0x13c02012c020c04]⟩,⟨2,0x1dd7fb5db6a0d56e37cede4,0x110010000112,[.raw 2 0x35f7fd7 23 0x13c0205360f340533052e0a24021d0418021702131413]⟩,⟨2,0x27640174e1a14feb81a5820,0x120010000111,[.raw 2 0x37f7fd5 37 0x13c0201e13902de3601af3401fa3004d82e01af2c0328072664241e20321d018c1803a919]⟩,⟨2,0xd6ac8b2538e7f28e4f9d88,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2224140d299a238c7d4c10,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13c020c04012c02]⟩,⟨2,0x275fd4c6c2c56976e809ec,0x1001121111000,[.raw 2 0x1f5d57f 25 0x53a05390f2e052d0f2c14240818021714060a031915013c02]⟩,⟨2,0x27323c7ccf9e8fcd9672208,0x1101001010012,[.raw 2 0x177ddf7 25 0x13202053c2d36142e012b0527081f06190818041702151e15]⟩,⟨2,0xd37bb9d84124ffb449d260,0x1020100111100,[.raw 2 0x1fdf55f 15 0x19361930192e012b0126190b012f02]⟩,⟨2,0x2c5917594238e54df713eac,0x110001020011,[.raw 2 0x35fdff5 26 0x13902012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x1339997ee55d70e6a7ab83c,0x1101001210001,[.raw 2 0x177ddfd 19 0x193a193619341932012b012a3206320f012702]⟩,⟨2,0x202697ac1fd5c508b316ac,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x18c0a633371f2f6b6a8ddfc,0x100100111102,[.raw 2 0x37df55f 33 0x643c02f7367d323230322c0b2b012a501f0a1a461946181e12141102ac1b012e02]⟩,⟨2,0x2791eabfcea309f733108ec,0x120100111100,[.raw 2 0x37df55f 23 0x193a1e36012b0a210c20021d021a0a14020f3c13012e02]⟩,⟨2,0x34d3e8a4aae4d1c5a035928,0x120001010011,[.raw 2 0x37fddf5 26 0x1390241361933412e012b012a0128022624180a161414018c15]⟩,⟨2,0x24a9c75ca5a23a2b65af00,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x29c57caa1a2a362891d4554,0x1001001211001,[.raw 2 0x1f7dd7d 37 0x13402643c01963a4b3901af370196364b30022b072a01962701c8241420281e321903c21b]⟩,⟨2,0xa2d4311450b54b69e40b5c,0x1001211010011,[.raw 2 0x1f75df5 19 0x532052e0a24021f021d021904180a0f013602]⟩,⟨2,0x19142c7e27de5fb55a04b94,0x10110201110,[.raw 2 0x3dd7f57 19 0x12702193a193619341932012b012a3206320f]⟩,⟨2,0x70f3f9a14cc16dd906e4ec,0x210101001111,[.raw 2 0x3dddf55 6 0x13302013a02]⟩,⟨2,0xb8ef07b93f265ee2156a34,0x1201010110000,[.raw 2 0x1f775ff 6 0x13a02013302]⟩,⟨2,0x9d506d9c942f7b446c5f4,0x1000100121110,[.raw 2 0x1fdf757 11 0x13002192f012b01261907]⟩,⟨2,0x2335340d9215b26b92e438,0x1021010010011,[.raw 2 0x1f77df5 33 0xf3a0f390f370f360a320530372e142d022b081d0e1804101e03321b0136020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2472.length) := [(0x2a313920232fef90666a854,3,40),(0x13434f48ba1c21b800223a,3,43),(0x67c6d33f79bd4aaa8fb65b0,14,57),(0x3be52bc2d97676667c9d7c,15,48),(0x42c1e312ef1598fc6f2b184,15,54),(0x9c6737396a6a4b493993370,16,48),(0x76f484e3421fc806ecb6db4,16,50),(0xcde244050db90943fc90344,16,54),(0x3c48f3c8009db5814cfd84c,16,60),(0x198af9dac2c0ad9dc1cd740,17,17),(0x2eb01c0b2fc189c6a4e5484,17,58),(0xb9890262a8c6739664ce60,18,18),(0x19eb802716024a1158e1168,18,29),(0x61a91c1b789c559a5c131c,18,43),(0x109643e10e9d412d0e4a328,18,44),(0x3cc867558fcc5097770f898,18,50),(0x13add55395270a2d5d3bd40,19,50),(0x519a9c9ce5fddf819c7e98,20,36),(0xac13447d8f77d1e7f5fb8,22,31),(0x44591c5f216a9c98bf5c118,22,36),(0x670860c4b4db8f9e4723d8,22,46),(0x44a9e21efce48096799b0a8,23,24),(0xab818553919fa0f9198e68,23,44),(0x1a5b0e22a942ae08d39a3a0,24,32),(0x34ec025354832d155255b8,24,38),(0x717b4b8c5415f7d39d6a58,24,42),(0x171de0f727e4cbdc42ad468,25,25),(0x55d1e20b5fbf6582a4dc8,25,27),(0x9e066279d5cda8d4ea4d8,25,29),(0x3134d8eb861793d12f68644,25,39),(0x29037c17c8b50ee0b61ca14,25,44),(0xea45d535d46abdbe839ff4,26,45),(0x8c4bd5b1e05f9eca9fa020,26,48),(0x1e9f53604d7e7975c345a84,27,46),(0x5791d70076138880e2eb074,27,57),(0x77eb0e6ef0a9102a7256d48,28,36),(0x176e12666e516f9629f8218,28,48),(0x34bf34dc32c83d7807e6854,28,52),(0xe4afcf42bada4ff429e570,29,31),(0x1f7770ec521609dbd6ed9b4,29,50),(0xc237aafb2d6eddd104af24,29,52),(0xac90d396ac82a892902178,30,30),(0x5c4af3d18ea3fbfad32388,30,43),(0x153818ae31a711d57440ba,31,43),(0x4ecbf7d54daadd3ccc155c4,31,47),(0x12ae585c511ea7d5cc7de90,32,32),(0x35c2a8b25243178643a974,32,43),(0x140808ca77ae9ab6e4aaaca8,32,44),(0x1645d9df14761ede406110c,33,54),(0x636c0b4e24945366205303c,33,57),(0x5364c773d21d68f642addc,36,38),(0x872a02688420440152f5c,36,42),(0x2a1d0540a7f38eb239f806e,36,43),(0x11710be182891d9c4a0c236,38,60),(0x135c3ce661b938d31ef4a3,40,43),(0x18aaa1e03d754cb0898d378,40,46),(0xb82900d4690d44678d4ab8,40,48),(0x58cfcb411c73f616e2ae6,40,50),(0x10c80c0151cf70735ea7c8a,41,46),(0x14c7ceeafe91a687a24878c,41,54),(0x13fb4d92fcbc4ad741c53b2,42,44),(0x905c54b391821b3bfdb40c,42,46),(0x2e72f5995f817e5c01cd18,42,55),(0x34e12fff7325f075c6f41e,43,44),(0x63668e5cee3dd973aee1a5,43,48),(0x10cd4075bb219f134caf572,43,50),(0x6f4e48ea08c9aa8d3c4538,43,52),(0x997447a761225575890706,43,57),(0x20d65989e5bf00b3923ae6a,43,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2472 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2472

namespace W113Vega13.C08.N2473
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2473
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2473.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5f6737c3889762dddd3f9f8,0x110012000111,[.raw 2 0x35f7fd5 6 0x13b02013c02]⟩,⟨2,0x500eb71599250cc4c6a7194,0x1101001010012,[.raw 2 0x177ddf7 35 0x1320206eb36323103a92e152b012a322701b41f01961901aa181e170a16141504a619]⟩,⟨2,0x325b52a1e6996e583e66f88,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x360cc9b62f1a72f4bf5f1e4,0x1101001210001,[.raw 2 0x177ddfd 21 0x193c193b193a193619341932012b012a3211012702]⟩,⟨2,0x5195afefbe3712a76f53804,0x1020100111100,[.raw 2 0x1fdf55f 15 0x19361930192e012b0126190b012f02]⟩,⟨2,0x32f39b8e398c0e94d8d908,0x100100111102,[.raw 2 0x37df55f 25 0x53a7d363232032b1c1f041a16191618041304114b15012e02]⟩,⟨2,0x2be42b004adb8cf9d3ef658,0x120100111100,[.raw 2 0x37df55f 23 0x193a1e36012b0a210c20021d021a0a14020f3c13012e02]⟩,⟨2,0x658bc77d54251e218c1b208,0x110001020011,[.raw 2 0x35fdff5 26 0x13902012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x2cc073b12cdc1fe8c919428,0x110010200111,[.raw 2 0x35f7fd5 8 0x13b022204013c02]⟩,⟨2,0x2b6956dcd18f690e6eaa384,0x1001001211001,[.raw 2 0x1f7dd7d 36 0x1340201963b01fa3a7d3902933702ac367d30042b092a01fa2702ac24281e4619058a19]⟩,⟨2,0x8ce9df48f755c17a841714,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3670c599746426b4c642c68,0x120011000111,[.raw 2 0x37f5fd5 31 0x13b02193c0f3a0f39373605320a30322e0a2d012b0a1d101802101e03281b]⟩,⟨2,0xeccce76d09fcd0c061700,0x1000201111001,[.raw 2 0x1ffd57d 8 0x134022404013702]⟩,⟨2,0x11b8fa7c6ca4bcb5a197ac0,0x10110201110,[.raw 2 0x3dd7f57 21 0x12702193c193b193a193619341932012b012a3211]⟩,⟨2,0x274f5bb4e12710e3a2186c,0x120001010011,[.raw 2 0x37fddf5 26 0x1390241361933412e012b012a0128022624180a161414018c15]⟩,⟨2,0xdf314ca390bd405761902c,0x1201010110000,[.raw 2 0x1f775ff 6 0x13a02013302]⟩,⟨2,0x5f116701387341d768aedc,0x210101001111,[.raw 2 0x3dddf55 6 0x13302013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2473.length) := [(0x2107da31f28c96ec3ec7e0,1,42),(0x1d917e3d7a83dfaae94a8d0,3,40),(0x13909080709bb36ff1fa282,13,43),(0x1d146b7f879801c3ea42c20,13,54),(0x9a4f78b333694b3194e4b6,14,43),(0x11435607043ca2663639b710,14,45),(0x418985990ca8748359656cc,14,50),(0x6bcbb25fdf7fd014f6c1078,14,58),(0xd59e606b6c0b5ed0bb0242,15,43),(0x12d5a7bae250a10323a0b3d4,15,54),(0xe98b628a49ad894cec3d92,16,43),(0xc8065f3aadb3bf44861b978,16,45),(0xe8a2715213589fb0ff73680,16,48),(0x2605137d9a104c6d55dd70,17,43),(0xdf2d5f64f4a142414db832,18,43),(0x501cd03344f5cc349f689d4,18,50),(0xb6357d9664084bee8e3748,18,52),(0x41bd309c694d63aac15fa44,18,60),(0x2ab0b5847c40b29bbfc64a0,19,50),(0xb4742b481e142dcc7e4ed1c,19,54),(0x163a301f83ef62091ead128,20,36),(0xffe74457e66a4fa8fdc4390,20,46),(0x183120b43065ec50d126094,22,46),(0x13f195523e0e9464b241110,22,48),(0xa9b71ae8abe108e732e3ee,23,43),(0x46a42742bf540d803df1d3c,23,60),(0x6e6e5da7787c91416590718,24,24),(0xf45f1d939ab33811e4588,24,38),(0x6652fbef077c98a93a90ac,24,42),(0x35ba0868556486c39eeb98,25,25),(0x13ffd07a76502655fec0d60,25,29),(0x7ffb9f380d282e63c0f5c,25,42),(0xcafc22c803c19f0b372608,25,43),(0x71d2ec80a8b40c46967df58,25,44),(0x1eb6b7a3acb1b0b441c2198,25,52),(0x1db688e119b2295ecc3d6b8,25,60),(0xdc26d45f3130627ac4a0ef8,26,36),(0xf077637258f1ec41d283c,26,43),(0x49c0d5da6116f851084147c,26,45),(0x668c2b23cd8b83112f5554c,26,54),(0xa117dcd89bff7de7d71490,28,36),(0xb2d93cc13af85f137e677ec,29,46),(0x23922a696f9289de5b1d060,29,57),(0xb0a1f0c828874a721575c0,31,31),(0x139cda1b389ee03e3000340,31,32),(0x7562623b15b2412e0cbabe,31,43),(0x1a3fc5072811f2364eb6e974,31,47),(0x68701059600d492757caaf4,31,55),(0xcd2f6d830b4ed6c0280aa94,32,44),(0x6438ffea819c40fefbc860,32,50),(0x877a9e7f6fb5e252d6c764,32,55),(0xcba69603be5db3a1b11a778,33,50),(0x1413bc604b478c10bb088d7c,33,54),(0x58bf15da98ae328f1cd852c,33,57),(0x465b0b84283c8607d48348,36,38),(0x83e6b7327a0971ff8eb658,36,40),(0x35a518e30badd58724e77a,38,54),(0x412d3f6b27b7d4785d4856,38,58),(0xd7e1effcf363db2cff5b,40,43),(0x14fc73beb8718ad963a53cc,40,46),(0x9ab8df7069ef73d23a23be,40,48),(0x80020811eba4618f5866ba,41,48),(0x151670f63c4f66b00c78fb4,41,54),(0x74989bdea657b83dbad6,42,43),(0x6c983b628078474a48251a,42,44),(0x93b29c9f0a41f653f3166,42,45),(0x10c33a3a9a6259d19bbbb3c,42,47),(0x3a59bd5c93f7d9777b2a8e,42,50),(0x5b784ca282e49d27f62c5c,42,55),(0x22025724e6d5649ead895a,42,58),(0x6397859751bff4f85ee6e9,43,58),(0x883dc2ba4b93105a7324eb4,44,60),(0x25b1139d59c1b6315cc2286,45,55),(0x5ce47407452267d05a7b172,48,58),(0x15807fa0ffb62aaaf51e2d5a,55,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2473 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2473

namespace W113Vega13.C08.N2474
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2474
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2474.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x294135b3060ed20a6c40,0x112011000011,[.raw 2 0x35f5ff5 19 0x12f02053a05390f360a32052e021908180a0f]⟩,⟨2,0x1058e8869b17be5ebe80,0x121011000011,[.raw 2 0x3775ff5 15 0x12f0219361930192e012b0126190b]⟩,⟨2,0x167af0f49bcbd25dc040,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0x3440bba85bf0aa5ada00,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x3a96d9cf5b0fc975b6c0,0x1002100111100,[.raw 2 0x1fdf55f 19 0x53a05390f360a32052e021908180a0f012f02]⟩,⟨2,0xcb0f9b097f4ff0eda00,0x1020100111100,[.raw 2 0x1fdf55f 15 0x19361930192e012b0126190b012f02]⟩,⟨2,0x1997f8aa51ff130dfe40,0x1101001010012,[.raw 2 0x177ddf7 35 0x1320206eb36323103a92e152b012a322701b41f01961901aa181e170a16141504a619]⟩,⟨2,0x1c70a434ef7c7b9fd880,0x110211000011,[.raw 2 0x35f5ff5 21 0x12f022404053a05390f360a32052e021908180a0f]⟩,⟨2,0xe9ad74a72806c798680,0x110110201100,[.raw 2 0x35d7f5f 19 0x13102053a05390f360a32052e061904180a0f]⟩,⟨2,0x1448afec0938fb8d9740,0x1001001211001,[.raw 2 0x1f7dd7d 21 0x134020f37143605350532052d1424021e08191411]⟩,⟨2,0x53542385148aecac40,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xcab1c5718258f0047c0,0x120100111100,[.raw 2 0x37df55f 31 0x193919370182361930192d192c032b02261620161d161a160f01d219012e02]⟩,⟨2,0x19487c5d034d4deafc80,0x110110200110,[.raw 2 0x35d7fd7 21 0xf37143605350532052d1424021e08191411013402]⟩,⟨2,0x386adfc5bfa1260bfc0,0x110110020110,[.raw 2 0x35d7fd7 21 0x14390f3705350532052d1424021e08181411013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2474.length) := [(0x1e5fd87c3e6f8db1400,14,20),(0x144b14eb5098c1c56e80,14,22),(0x73b25251b3bfa8ad9ec,14,43),(0x637bca3a0642dad280,14,46),(0x34e46b077ed8346d65c0,14,48),(0x6e7888dd36120f55ec0,14,58),(0x175a3774502d0f8bd84,15,43),(0x20e4936c387d5156afc0,15,54),(0xf989c362cec074eff80,16,16),(0x713c505a6724b8b0e94,16,43),(0xa326465293f5c98bcf80,16,45),(0x2170801362160c5a3440,16,50),(0x119e6a8e388d2f287b00,17,25),(0x173337cb9ff02b80862,17,43),(0x32f96dd022728cf35800,17,48),(0x47ff2d4bc800cbb3bc40,17,50),(0xbfc6233e41b43e662a80,17,54),(0x80b5091ce831d3b0bdc0,17,58),(0x5c23fdb671dc38033d2,18,43),(0x4dcd414d2c41831a3c0,18,48),(0xec4bab8f59c9a1ddd280,20,36),(0x3a568082b997be9c5ec0,22,46),(0x3c52c83e99c4a7749a00,23,24),(0x20057f7af2483d21c400,23,58),(0x2fa45e06a7b0f93a3d80,24,24),(0x337021f20d919dda500,24,38),(0x203e2a1f639e9167a00,24,40),(0x25773b088bb07bd1d40,24,42),(0x173a039bcdc84b31ac00,24,46),(0xb643eebd8de53e14a980,24,52),(0x6c9f56c337fd043046c0,24,54),(0x8145096ef960d0631000,24,58),(0x290824098fa9ce16c680,25,27),(0x29435615226e6fdecd80,25,35),(0x24215e3bebd3868f726,25,43),(0x49086990757a871e9840,25,44),(0x391bf3f0397866a48ac0,25,47),(0x58134e30080e8289e540,25,52),(0xdb7be6e68d9aef644280,26,36),(0x1eafc6f9be554fb23440,26,46),(0x11986fe6329c673169c0,26,52),(0x36ac132aee3c8d9f2580,28,36),(0x580aa98ce68b7d781d00,29,36),(0xc591f34ed1472471440,29,53),(0x50adaf27654c808bae00,30,47),(0x9938699e158fefba43c0,30,54),(0x4f9ea525ffa81c4ab640,31,39),(0x16c34f205372c4b9b26,31,43),(0x2793df97d64afa050c0,31,45),(0xe94b907e9ea8dde6dd40,31,54),(0xa593dcb3a50c917ed940,31,57),(0x487a0ae5a4cc1873a780,31,58),(0x30202eb7e32a367bbec,32,43),(0x553d5ce152eebfce8340,32,44),(0x3f1affcf1ece0b8d7180,32,50),(0x14139d59c3be5aab9140,33,50),(0xc745077a7a2e1a2cf00,35,42),(0x5e93aba55547a91dcc0,36,38),(0x1047a864a4b0547aa644,36,43),(0xc96d6c6c4f8578f2e60,38,46),(0xa52dce2504848dbd6a0,38,54),(0x98731eba8666fab5e4,40,43),(0x18b5d12d218d05712de0,40,57),(0x49ec7877464a0e07c00,41,47),(0xa5e39f2328f5e3cfa00,41,54),(0x3405ae066be26f44b00,42,44),(0x5b6ea3a1f0097d754a0,42,54),(0x1b326a88913e4af6900,42,55),(0xf89ba6d72d1c5a81c20,42,58),(0x6851b4267a002e39d22,43,45),(0x29ee52137643f545da3,43,53),(0x57af5b9aa48bb8c7b1,43,57),(0x96a2040bbb789d4a1220,45,56),(0x13a4bd192e932a6c67a20,46,47),(0xa5c18fc1deb01fae5bc0,46,55),(0x24067776bd6fa82bc1c0,47,47),(0x52dd984723565e736ee0,52,52),(0x16316e121d7584b5999a0,52,58)]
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
theorem conclusion : AffineWireTree.Solves t2474 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2474

namespace W113Vega13.C08.N2475
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2475
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2475.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x40661,0x2101001010011,[.raw 2 0x377ddf5 19 0x1320219391936192e192d012b01263224320f]⟩,⟨2,0x20436,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2f7f2,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,70883,0x121011000011,[.raw 2 0x3775ff5 15 0x12f0219361930192e012b0126190b]⟩,⟨2,19810,0x1021011000011,[.raw 2 0x1f75ff5 30 0x12e0219376e361930192d192c032b012618200e1d0e1a0e0f0a0d01aa19]⟩,⟨2,32,0x1201011010011,[.raw 2 0x1f75df5 8 0x132020704013602]⟩,⟨2,34492,0x100100111102,[.raw 2 0x37df55f 25 0x1439193614320531022b021f081e021a021302111e15012e02]⟩,⟨2,73153,0x120100111100,[.raw 2 0x37df55f 30 0x19376e361930192d192c032b012618200e1d0e1a0e0f0a0d01aa19012e02]⟩,⟨2,14005,0x1101001010012,[.raw 2 0x177ddf7 25 0x132020a390f3605310a2e012b0527021f021e021702151415]⟩,⟨2,39259,0x1000100111102,[.raw 2 0x1fdf55f 31 0x7d394b364b3432334b30322d0c2b022a01962414110a0e640c01fa19012f02]⟩,⟨2,34059,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,33084,0x110201010011,[.raw 2 0x35fddf5 25 0x14320f2f052e0f2d012b46240820021e101d02103c15013902]⟩,⟨2,90749,0x1001001211001,[.raw 2 0x1f7dd7d 21 0x134020f37143605350532052d1424021e08191411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2475.length) := [(13754,0,0),(28479,0,1),(29922,0,2),(29458,0,3),(28546,0,4),(29394,0,5),(29720,0,6),(29211,0,7),(29459,0,8),(29888,0,9),(29945,0,10),(29243,0,11),(29715,0,12),(61234,0,43),(14291,1,1),(29343,1,2),(29569,1,3),(29051,1,4),(28589,1,5),(29499,1,6),(28628,1,7),(29066,1,8),(29953,1,9),(30100,1,10),(28668,1,11),(29594,1,12),(0xeef18,1,36),(0x19e230,1,50),(14396,2,2),(28904,2,3),(29530,2,4),(29072,2,5),(0x25a252,2,6),(29111,2,7),(28973,2,8),(28762,2,9),(28679,2,10),(29133,2,11),(28825,2,12),(0x1a445,2,46),(0xf6a5a,2,52),(14510,3,3),(29008,3,4),(29255,3,5),(28976,3,6),(29303,3,7),(29123,3,8),(28827,3,9),(28771,3,10),(29321,3,11),(28929,3,12),(0x669b4,3,25),(0x80dd5,3,35),(0x396f6f,3,36),(0x72a27,3,45),(0xbb75d,3,50),(0x156211,3,54),(0xe6e89,3,57),(14446,4,4),(29739,4,5),(29226,4,6),(29571,4,7),(29408,4,8),(29002,4,9),(28947,4,10),(29547,4,11),(29145,4,12),(14277,5,5),(29160,5,6),(28613,5,7),(28879,5,8),(29536,5,9),(29629,5,10),(28587,5,11),(29274,5,12),(14462,6,6),(29245,6,7),(29073,6,8),(0x2b7e72,6,9),(28715,6,10),(29209,6,11),(28883,6,12),(0x6cf4ca,6,44),(0x289e9c,6,47),(0x67a26,6,51),(0x1e70a5,6,55),(14320,7,7),(28946,7,8),(29521,7,9),(29630,7,10),(28690,7,11),(29304,7,12),(14491,8,8),(29201,8,9),(29204,8,10),(28948,8,11),(29129,8,12),(67445,8,43),(14112,9,9),(28221,9,10),(29607,9,11),(28565,9,12),(0x3932ba,9,46),(13998,10,10),(29674,10,11),(28582,10,12),(14315,11,11),(29360,11,12),(14364,12,12),(0x2395b,12,43),(58959,16,50),(37327,17,44),(19913,18,43),(12998,20,43),(16712,21,43),(0x22d0a,24,24),(0x1a5f1,24,52),(0x4589c,24,54),(28946,25,52),(73520,29,52),(0x3d52c,30,54),(76076,31,31),(0x33225,31,35),(23074,31,43),(0x26c17,31,45),(50060,31,47),(57342,31,50),(55264,31,51),(14776,32,43),(0x2c692,32,57),(0x44510,33,50),(0x18f79f,35,36),(0xc6a44,35,48),(0x4c1e5,36,39),(0x2bb8b,36,45),(0x34aea7,36,48),(0x16a55d,36,54),(0x24a7ee,36,55),(5002,38,43),(0x60999,39,54),(3127,40,43),(140,42,43),(1302,43,51),(38399,43,57),(0xfacfe,44,54),(0x146ec6,44,57),(99651,45,45),(0x12b23d,45,54),(0xa8ef6,45,57),(0x27c9d7,46,46),(0x2e7e89,46,48),(0x1b12c2,46,54),(0x32187,46,55),(0x32e530,46,57),(0x368c9,47,48),(0x1471e7,48,50),(0x138be1,48,52),(0xc1fbd,48,53),(0x25dcad,48,54),(0x3460e4,48,57),(0x9be9b,50,50),(0x46f53,50,55),(91824,52,55),(0x101a3b,54,55),(0x189be0,55,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(95427,![2,1,4,-1,-1,2,2,-2,0,2,-1,-2,-2]),(239,![16,37,-10,-13,-17,26,-12,25,7,-34,-40,26,-19])]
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
theorem conclusion : AffineWireTree.Solves t2475 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2475

namespace W113Vega13.C08.N2476
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2476
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2476.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x27ebfb85760092ec110,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xe972e55dcc26931240,0x2101001010011,[.raw 2 0x377ddf5 35 0x132027d3703a9364b3503a92e01af2d022a032603f424141f01aa180a100a0f04d819]⟩,⟨2,0x2cf1452c39e136dc330,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0x1c5d39d6673dd218870,0x1200100111100,[.raw 2 0x1fdf55f 21 0x537143605351932052d1424021e08181411012f02]⟩,⟨2,0x2f1cc6d861f990bf6e0,0x1000120111100,[.raw 2 0x1fdf55f 19 0x53705350532052d1424021e0818140f012f02]⟩,⟨2,0x5d43b58f2065e2d130,0x121011000011,[.raw 2 0x3775ff5 15 0x12f0219361930192e012b0126190b]⟩,⟨2,0x6f44700573517dca60,0x111021000011,[.raw 2 0x357dff5 19 0x12f02053705350532052d1424021e0818140f]⟩,⟨2,0x264ea86146581b1a800,0x211011000011,[.raw 2 0x3d75ff5 21 0x12f020537143605351932052d1424021e08181411]⟩,⟨2,0xba6b3598f3182706f0,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xdcf9ac761c34889fb0,0x1010010020111,[.raw 2 0x1df7fd5 10 0x1350130012e06012c02]⟩,⟨2,0x313952da54dee00810,0x110010020101,[.raw 2 0x35f7fdd 10 0x135020130012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2476.length) := [(0x22c0a43272979810e80,3,24),(0x510e532c7753c21240,14,50),(0x362c8883123d8ea9960,14,54),(0x91c10e54c460c216ca,15,43),(0x581a33bd272ec1d4560,16,36),(0x74f00a2e8720e3f096,16,43),(0xe349dc4b66a81b84b00,16,45),(0x26f66f58d4cd9d9efa0,16,50),(0xb324c39e2e5e2ffa0,16,54),(0xbf8193218d8ad37d0,17,43),(0x851238b595ee33ef00,17,50),(0xb5783cfb84e9d98ca,18,43),(0x6ca4483a6ab0f485360,18,48),(0x1aebb2e5080231a90e0,20,24),(0x157b17728801ccf80,20,31),(0x2d01c4adcbdc6575da,20,43),(0x10a2a2f7024f041cc80,20,46),(0x903c83a44d42f684f0,21,46),(0x290a457ca24fc3c710,21,55),(0x67cc0a0559c287dd40,22,22),(0x85d06d51c746c9c20,22,26),(0x4f910fcf3d9d183a590,22,46),(0x497de72af75d8b04b0,23,44),(0xcf8e8f6381117fd30,23,47),(0xadc3dcf1d39d9a5e0,24,24),(0x1073ad3630052500480,24,25),(0x6d8e754fdac36271e0,24,26),(0x1310eb12a70ec19fe00,24,29),(0xc2def53885f3e394700,24,39),(0x2064e2d6ccd74de76,24,43),(0x6103f0ae1c175c3dc00,24,48),(0x13a7602b18d7b0f280,25,27),(0x1325224caffa2a152e0,25,44),(0xa08491a211570537ac0,25,47),(0xc479155ad2789d4ba0,25,54),(0x1ecdc7f1dbd09d49bc0,26,27),(0x552aa0bac0fbfec580,26,31),(0x6e9ee04df7829c58aa0,26,46),(0x1f36f0b95acf90c6240,26,50),(0xe7290a240bdccac5fc0,26,55),(0x25e656764bb79a19ac0,27,27),(0x1e5744744ab258c4da0,27,39),(0x4ada6f315152338a7e0,27,47),(0x5c4406f29245fdea780,27,52),(0x147e26fd22aeac44730,28,55),(0x2a748f51a65092c6e40,29,46),(0x727e56f6575bf3903a0,29,55),(0x256a332b80e5c5f9820,30,36),(0x1762b4b0d586311cd6a0,30,54),(0x20c1a047d41226e980,31,34),(0x5957a750de2a4193ce0,31,39),(0x1b558a5ea4feb3cf8e0,31,44),(0xed9e5e604db519b7ae0,31,47),(0x17298b5cd5b32273040,31,54),(0x599aa9850c6fd82a680,32,36),(0x4fe56f20b97ace59e80,32,46),(0x4a747bc1488e08a01b0,32,55),(0x8306811f50489ba600,33,36),(0xa83a3c523118c5296,33,43),(0xbe03b866261de8dc70,33,46),(0x1ba8cc665aee95b3850,33,50),(0x34690072ece9d7dc0,35,42),(0x19e25d0ebe346ea6662,36,43),(0x1030cde08bfab25982b0,36,44),(0xf49e4feeda3c93c2660,36,45),(0x65521f0dbeb4b6c6f8,38,55),(0x5a80f6321027bc7948,39,42),(0xc7b68693d79c782b310,39,46),(0x81b9c814aa39da31e,40,43),(0xf8cbf9ea2361d5e98,41,55),(0x2636e259cf901aa77,42,43),(0x1006c9e67b5b55513b8,42,48),(0x22204c8d283ba872b0,42,54),(0x30d01eb0f84f097217,43,48),(0x1798f829f039725de8,43,51),(0xe5d54cbf2ac51c64e0,43,54),(0x9494d9b5d8cbcba0068,44,44),(0xac040cc467542a39258,45,50),(0x36a2cd4f16317b00e98,48,50),(0x110218b2e8bb43581630,48,51),(0x3f84730db6076d56260,48,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t2476 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2476

namespace W113Vega13.C08.N2479
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2479.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x199f49530f45dbea2ce,0x111021000011,[.raw 2 0x357dff5 10 0x12f0201370224020206]⟩,⟨2,0x6091dc66b2afcd7131c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x4ce1fadccc709af5df6,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1370224020206012f02]⟩,⟨2,0x579e8a04d9c822acde8,0x112010000111,[.raw 2 0x35f7fd5 11 0x136021935012b01261907]⟩,⟨2,0x96e35b2c9116893c4a,0x1002101111000,[.raw 2 0x1fdd57f 11 0x1935012b01261907013602]⟩,⟨2,0x171bfe6fc1f7907c494,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1370219300d2b022a012604a624141f781e781b6e0e0a0d04f115]⟩,⟨2,0x15d5164550df4e46b6c,0x1001010121000,[.raw 2 0x1f7777f 30 0x1370202c530122b032901fa241e21018220321e641d501b01b40e058a15]⟩,⟨2,0x1d3cccc3f663e367e6c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3c3b3cb28052af3622,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1fe2653edf8c18803c,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2479.length) := [(0x5e4155cc2be3f1953180,12,45),(0x1ac9b25a80e7910fc9aa,12,48),(0xcaf5c90059783b943e,13,43),(0x96768ab81666012a58,14,29),(0x112c9c7ecec00bf38d4,14,32),(0x194fd3bfe3eb81a21f0,14,39),(0x3e040e049060cd1684,14,43),(0x1220016f50570114fd48,14,47),(0x86dc0deb4dec9699d40,14,54),(0x1be75ace7319b257f24,14,55),(0x4bd806dcd48f64368e,15,43),(0x1fa93842c83b0fd12a8,16,16),(0x6816029854e5be846a,16,43),(0x12d954d083a70615940,16,50),(0x4791bf4cdd58f4c04a8,16,51),(0x18d121205c946fbb356,16,54),(0x198a7593eee9593500,17,29),(0x142aeb677bcd9a9ba30,17,32),(0x525edf8263f60a7738,17,43),(0x3c5c60885cc5989a6be,17,48),(0xb86162f4261a296a10,18,32),(0xa6385ef6b541d6897c,18,43),(0x18647d0c36b1eecaf8a,18,45),(0x1453ce5260356dbca0,20,43),(0x49da6a33e7cbe6579b6,20,45),(0x8234289a38a5d88766,21,55),(0x25b443dafa1eba6f3bc,22,45),(0xb3315de741eb30d51b0,23,53),(0x4bd9a05aa62f48750b0,24,24),(0x209b1b6df6758996138,24,32),(0x373e9ec0c6c560e8a6,24,42),(0xb21fb3847194ca4a44,24,43),(0xf5fecf0bdee757cebf6,24,46),(0xa3dca8de83bf09fb118,24,53),(0xf4b8de4a3446b070c4,25,52),(0x8ba398850a90fa3e11a,25,53),(0x57335b0042f6c86a4c,26,43),(0x7cb70763515a4526e,27,42),(0x6125229ab9c87a7f900,28,35),(0x14e9fb54f1128ff95f60,28,36),(0x4c3bc21bfce2fe68120,29,35),(0x192e1cc7bd5406ed45c,29,36),(0x54cb7c161f2cecdaa,29,43),(0x31f4d56632bdba1acf4,29,45),(0x10d230add0c2a34270,29,51),(0x224fd502c53aa4f0ad0,29,52),(0x5accb52d300f4e9ec4a,29,53),(0xd1fcbf584420e6d4fbc,30,49),(0xba70ffedf798372c70,30,51),(0x3e70359c650b47b2cae,30,52),(0x2895755e2cde2c9a8f8,31,32),(0x485451d414279df3dae,31,47),(0x6d150a69a1983bb0ad4,31,53),(0x4033a483ef73bf139c,32,42),(0xc5180ee135010865ec6,32,50),(0x5e8f7d5748674c0adfc,32,54),(0x3fc8861d39ac75dfec,33,43),(0x174d5daa1d01b5aaf6,33,53),(0x810f0283c3a9d1f5d84,34,45),(0x19522d9046d8c4022576,34,50),(0x5685bd61cc5a224f80,35,40),(0x10e48c3904f32d631142,35,54),(0x17d99c4fff76c6374ae6,36,54),(0x3090f81a4066e547a3,38,53),(0x876d87f38fdf4b57ff,38,55),(0x1ce76579f85ef50a7a,39,42),(0x99939020479a8f4183f,39,52),(0x138f4a0196079f14a3,40,43),(0x408ce58db081496642,40,45),(0x2620506847bf590b4,41,53),(0x3c34157e876f53fac5,42,47),(0x1016d59341cb6e12079,42,54),(0x2819bfa53d490d1696,43,54),(0x152bccf69e5ad558db58,45,54),(0x405c922872528edf368,45,55),(0x40b9a393acbb15adc1,47,51),(0x2c4242a77e26563dfd4e,47,52),(0xdb85ab8f6eb8e9a3919,50,50),(0x43f77d98a2376511b21,50,51),(0x7ddae876e0acd880f6b,51,54),(0x556acd961863b81eec6,52,55)]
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
theorem conclusion : AffineWireTree.Solves t2479 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2479

namespace W113Vega13.C08.N2482
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2482
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2482.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x614da,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,41860,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0x2be78,0x111011000021,[.raw 2 0x3575ffd 6 0x12f02013002]⟩,⟨2,0x2ce8a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,85984,0x1002101111000,[.raw 2 0x1fdd57f 11 0x1935012b01261907013602]⟩,⟨2,66379,0x110210000111,[.raw 2 0x35f7fd5 13 0x1360224041935012b01261907]⟩,⟨2,43445,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2482.length) := [(1109,0,0),(2592,0,1),(1633,0,2),(1308,0,3),(1153,0,4),(1517,0,5),(1398,0,6),(1634,0,7),(1843,0,8),(1351,0,9),(2052,0,10),(1766,0,11),(660,0,12),(927,1,1),(1153,1,2),(1556,1,3),(1527,1,4),(1987,1,5),(1834,1,6),(1568,1,7),(1685,1,8),(1727,1,9),(1838,1,10),(1626,1,11),(526,1,12),(745,2,2),(2379,2,3),(2762,2,4),(1422,2,5),(1639,2,6),(1755,2,7),(1346,2,8),(1442,2,9),(1227,2,10),(2087,2,11),(2653,2,12),(340,3,3),(1525,3,4),(1833,3,5),(1348,3,6),(1562,3,7),(2287,3,8),(2145,3,9),(1792,3,10),(948,3,11),(2380,3,12),(0x1ee9fe,3,35),(0x299608,3,36),(1032,4,4),(1107,4,5),(1972,4,6),(1764,4,7),(1267,4,8),(1779,4,9),(1608,4,10),(1402,4,11),(2331,4,12),(1033,5,5),(1612,5,6),(1764,5,7),(2073,5,8),(1728,5,9),(1900,5,10),(1948,5,11),(1560,5,12),(278,6,6),(1630,6,7),(2449,6,8),(1358,6,9),(1622,6,10),(1826,6,11),(2957,6,12),(855,7,7),(1839,7,8),(1828,7,9),(1656,7,10),(1584,7,11),(1989,7,12),(699,8,8),(1927,8,9),(1841,8,10),(1945,8,11),(834,8,12),(0x205da,8,43),(731,9,9),(1656,9,10),(2190,9,11),(2404,9,12),(864,10,10),(1864,10,11),(1339,10,12),(521,11,11),(1453,11,12),(0xb0072,11,50),(1405,12,12),(0x11dca7,12,48),(48817,13,43),(80845,13,53),(0x2d1ea,14,24),(0x2c572,14,29),(0xd7632,14,39),(0x267b9,14,47),(3553,16,16),(0x972f0,16,36),(26929,16,43),(984,17,43),(68356,17,47),(0x3d85f,18,39),(34864,18,43),(0x6647f,18,45),(0x292d0,18,48),(5605,19,43),(17256,20,43),(0x450dd,20,53),(0x39ff8,23,53),(5924,24,24),(0x303d2,24,35),(9056,24,43),(75829,24,49),(48629,24,52),(0xdc336,24,53),(0x4bf13,24,56),(0x2650e,24,57),(0x3696d,25,49),(3701,25,52),(9871,27,43),(32091,29,31),(15352,29,36),(7360,29,43),(0x90bc0,29,53),(0x8e344,29,56),(24251,31,32),(49308,31,50),(0x34fe1,31,53),(0xda67e,32,36),(0x1a9dc,32,55),(6038,33,43),(0x9f654,34,36),(0x7e5fb,34,45),(61174,35,44),(0x12eb57,35,47),(0x185036,35,50),(50560,35,54),(0x1b2f9e,36,49),(0x1fbf4e,36,53),(0x389659,36,54),(0x8a9c1,36,57),(0x166986,39,49),(0x77fe0,39,52),(0x23660,39,53),(2378,40,43),(10692,40,53),(38439,43,56),(0x50a1f,45,49),(0x5a634,45,54),(0x9e542,45,55),(0x2b3dcc,45,57),(55513,46,53),(0xb5177,46,54),(0x4e19c,46,57),(0x6c086,47,49),(0xcbfb6,47,53),(0x146ddf,47,55),(31778,50,50),(0x1921a,50,51),(0x35f0c,50,55),(0x609ed,53,53),(0x6a1c1,54,56),(92866,56,56),(0x879cf,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(423,![2,-10,31,-39,-10,5,17,-6,0,27,6,-40,-16]),(28889,![0,1,0,-3,0,0,-4,-1,3,-1,0,-1,3]),(297,![4,-12,-3,28,1,3,40,6,-29,9,-2,6,-27]),(80006,![0,3,3,-1,1,1,1,-4,-2,-2,-1,2,0]),(1224,![20,23,-21,-7,-26,12,-8,-3,13,-5,12,5,-40])]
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
theorem conclusion : AffineWireTree.Solves t2482 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2482

namespace W113Vega13.C08.N2483
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2483.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x103958297b5fe18c64d14c,0x111021000011,[.raw 2 0x357dff5 29 0x12f0246394b380530462d032b018c24021e3a1802171e10020f01e117]⟩,⟨2,0x3939027f8884e635386d6,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12e020139020204]⟩,⟨2,0x9ec07e88d0585ff3e122,0x1011021000011,[.raw 2 0x1d7dff5 23 0x12e024b39143837360f2d012b1e24021e10180a103c13]⟩,⟨2,0x173e5ca25376b05068bbee,0x100102111100,[.raw 2 0x37df55f 8 0x139020204012e02]⟩,⟨2,0x2b531e25757bb83acccd24,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x21f04b35d53fb767f0bf1a,0x1000120111100,[.raw 2 0x1fdf55f 29 0x46394b380530462d032b018c24021e3a1802171e10020f01e117012f02]⟩,⟨2,0x13ee49fcb3be8b98bf125e,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xce23972a38b0fcf70b4dc,0x211010000111,[.raw 2 0x3d77fd5 8 0x136020139020c04]⟩,⟨2,0x7b454b57da4fadf564588,0x1200101111000,[.raw 2 0x1fdd57f 8 0x139020c04013602]⟩,⟨2,0xed7184a4276d9a72c18ca,0x1011010200111,[.raw 2 0x1d77fd5 25 0x19361932192d032b022a012632220a16141514147d15013902]⟩,⟨2,0xd24555712f237f846b24e,0x1011012000111,[.raw 2 0x1d77fd5 27 0x14380a37053605350f2e0a2d0220021d02160214020e2317013902]⟩,⟨2,0x32bd8fffc072a52c23e40,0x100100111120,[.raw 2 0x37df55f 10 0x1390136013006012e02]⟩,⟨2,0x1150c5caed29f749be48d6,0x110210000111,[.raw 2 0x35f7fd5 13 0x1360224041935012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2483.length) := [(0x1ca605484c4f400eeac938,3,26),(0xcb9ae2a8be85806fc3e8,13,14),(0x4ea141ed6c65a5be77bc8,13,43),(0xc6e7036f750363e05c4c6,13,45),(0x83afa8d8f078edcd927a0,13,46),(0x1b565e668835d8a69608b6,13,50),(0x2bcfce31a1f719c7711cc0,14,47),(0x250858e88c50c3931a6a6,14,54),(0x1cb8e067d5f92b6025b3e,15,43),(0x217408f9e72dcb0fd0a0e8,15,48),(0x195442a22a24ae349948b8,16,16),(0x2044a1904fac988ea573f0,16,33),(0x52d5d6938db097a6198fc,16,43),(0x117a344aa0294a78aef8c6,16,48),(0x4a35b492b6e9add7baa80,16,50),(0xf4a1d045cfe9afef8ceb4,17,48),(0x3f096a8640b66d12297e4e,17,57),(0x51ed70354cdcdf7666116,18,43),(0x19c6e66a1afac1ee48a8cc,18,48),(0x15e7863a5d624b2e1d05b4,20,24),(0x5bee3c04450fa7cd59ff2,20,43),(0x6d5e1346202a978062404e,20,45),(0x2c1a7ecfc539e229aaf8da,20,53),(0x54da6324433d6cbd7ab50,21,24),(0xc3c66c5c67eaf06b1ef58,21,54),(0x5bd600021d483388e3fa8,22,24),(0xd5fd880c989e551d5a48,22,25),(0x84c42ad2f60e477327078,22,50),(0x237eaaae9d959ff57ab00c,22,54),(0xa14522ba6d0ec0f379b0,23,24),(0x1430fa531d31305020db2,23,43),(0x168b1e72309a54732189f4,23,53),(0x110d4706c490e5e90fba14,24,24),(0x24bb5b4a6bb58869bc8c0,24,32),(0x88e73f1da781f9cbfa58,24,38),(0x1889812f05a51222a790,24,43),(0xf181480c0eaaed7d3a9bc,24,52),(0x6ee99cee7ab039e81e0f6,25,51),(0x46879bc927659f102b6abe,25,54),(0x193f907386a372af7cb84,26,43),(0x28d6e0874ca13977f654c2,26,53),(0x8975f34333cc38c2bdfc,27,31),(0x2889765c7c389ae0805994,27,53),(0x19d7b882b5496a73d20ec,28,31),(0x14719b5dad3e7c62bd67a,28,53),(0xa017ae41d4584a709ea0cc,28,57),(0x45b5a5ff2a9d5751ba994,29,31),(0xb501d114ac293a21beb86,29,45),(0x302e592db650c65597916,29,52),(0x2fe2d6c8d5b9c54b9ba238,29,53),(0x2f71aa8692f655c17a2ef8,29,56),(0x179bfc37c03946e55810e4,30,51),(0xf960697c83c3d07e2d3c6,30,55),(0x2c5d71f8fde01729a59fc,31,31),(0xd7adddb6dbe75095692bc,31,39),(0x2524df6f17165766ffdfce,31,44),(0x12854d844c33189a3ec06,31,47),(0x8f1a6ef91d2a8d775b758,31,49),(0x93624c175a759c12c1b68c,31,54),(0xfe92c315dfad307798464,32,55),(0x844ccf697dd0b20763c10,32,57),(0x43c6208e8d965782ca2b8,33,43),(0xaa8f9037ba54f54bbbef2,36,38),(0x1751fa4fdf5d4017e03b6,38,53),(0x3c3adcb298bb405929a01,39,40),(0x9ad41e6e6ca9a30a1a9a9,39,42),(0x3e0e5aea3c09a07f2816,40,43),(0x3ce75e91d9fc71d00b518,40,45),(0x8a8715a808dfa58b933d0,40,46),(0x20d1c41fa80278bad364,40,53),(0x864e851a67229777b1410,40,54),(0x68ad57f947c35ae25019,40,56),(0x56899b6653d9d11a7ab5,41,43),(0x1808da56868ec13dd9165,41,46),(0xd3d344b4c4736ad745fe,41,53),(0xd035fe8cef4b62f20bd,42,43),(0x8c011255238a5e5b9c3e,42,57),(0x29c5670990029a619a6c,43,43),(0x185f38a909db215a9c581a,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2483 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2483

namespace W113Vega13.C08.N2484
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2484
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2484.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1be501b1d19a70f06d368,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12e0214380536012b0a20061802140211020f060e1e13]⟩,⟨2,0x342f08e5b9cfb13f53dc4,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x22b8326d914293c4d12d0,0x1002101111000,[.raw 2 0x1fdd57f 11 0x1935012b01261907013602]⟩,⟨2,0x15ea80d25aff886f70080,0x112010000111,[.raw 2 0x35f7fd5 11 0x136021935012b01261907]⟩,⟨2,0x3ce6faae68373787cd70,0x120100111100,[.raw 2 0x37df55f 23 0x14380536012b0a20061802140211020f060e1e13012e02]⟩,⟨2,0x519e75728a019f17f8ce,0x1001201111000,[.raw 2 0x1f7d57f 13 0x1935012b012619070136022404]⟩,⟨2,0x118442379b7833abd97e,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0x1fefa2f7b3f9dfb0bf670,0x110210000111,[.raw 2 0x35f7fd5 13 0x1360224041935012b01261907]⟩,⟨2,0x1b61cf4c5378ba92bb902,0x1000100111120,[.raw 2 0x1fdf55f 6 0x13002012f02]⟩,⟨2,0xbb67f1b6dc7a9079e6a,0x1001001111002,[.raw 2 0x1f7d57f 8 0x134020136022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2484.length) := [(0x21c0b94507beac72a6a20,3,45),(0xc324eaf153493ce70ac28,11,48),(0x72840ca78a5c527e60c4,13,43),(0xb3d3ed9fb12961eb3d742,14,45),(0x6684ab9df802b867b0e10,14,46),(0x11ffa83c53b54bac720fb4,14,54),(0x3ee46fbeef5dafc5beb7c,14,56),(0x1e96552598d2767c64e0,15,50),(0x2d2936b60c1a9a6b4b1a8,16,24),(0x10335fd91daaf14829b5c,16,43),(0x8a3d019da4b35cd0cace2,16,45),(0xc326d2c56629f4b1750e,16,50),(0x4305e0e059fc1d00d069c,16,56),(0x89a3e1a4e7b099307808,17,29),(0x28de3d96ceadad3686c8c,17,48),(0x3df4af1a40346a002777e,17,50),(0x715e96f9434e0cac506e,17,56),(0x7a939deb04ae6860420a,18,43),(0x32ef04197d299b78620b2,18,45),(0x76d4357802d1d9f4f3ac,18,48),(0x78f847c56c5cb9751e458,18,56),(0x23b7f3d1546c08b1e56d0,21,24),(0x2411da6c143af3538a22,21,43),(0x44f2aefed269685f490,22,24),(0x37ac0c84bb204e94fefdc,22,36),(0x2e441bff99c2ab4f4d1e,22,43),(0x1bd1fe7fe1bf03aa25200,22,45),(0x28ed8c8810ae546c94480,23,24),(0x5ca0f077232ba143fa80,24,31),(0x1147c05b48316ee8441c0,24,33),(0x1067471002abf5ffc90,24,40),(0x5bd1ed00c715b10de3e5c,24,45),(0x20fbcc5f27a85f65fcac6,24,52),(0x5be68f3b3d17d8d4ff6ea,24,53),(0x16d5086619c6c43b4274,25,32),(0x1f06a4d8a0c3f34ef49e,25,43),(0x3131592c039cd3dcbda0,25,49),(0x629f52ad0db460ff897f0,25,54),(0x1acac7dcc0d172a30632e,25,55),(0x594722ce0c23c2e36dd0,25,56),(0x172dfb165f9d805048fc0,26,56),(0x6262b2580739a7b97b40,29,35),(0x744609774465f27678fc,30,31),(0x29ddc730293e71be668dc,30,35),(0x7a5bc6b9055af9b68f82,30,44),(0xa1a5dcc6b0da83b2ba962,30,55),(0x2a825f44819f18f9f4b4,31,32),(0x3fdcfd139ebc630d1f420,31,36),(0x18c077295960ffae3660,31,39),(0x4af83f38006640aca25e,31,55),(0x3ac4b43cb15c67844c006,31,56),(0x176f498d81c843aa85fe4,32,44),(0x65f92b4963e15e283f8a,32,47),(0x4a40c92d3740572eddbc,33,43),(0x297cde81f3acfc5917a00,35,39),(0x137ec6f9be86e63a3aa288,35,54),(0x4795080ce4d91d8329554,36,53),(0x2b33108143780d013f606a,36,54),(0x1e14b9c8857afd518f30,38,53),(0x9812b0b5284caaa55d9,38,54),(0x639e73df5597da8df1423,39,49),(0x180e9fbed3aff4dfaafff,39,53),(0xb7b79dab8d1f7a2461,40,43),(0x2314fd83294cd8eed075,40,45),(0x4fc3170d6d3854c347f,40,53),(0x180727b22abea35954e,41,43),(0x6453c1f81b04799ee1fb,42,56),(0x4689a4b2e5a2cb57d58,43,43),(0x8ce7392c0435a9b19588,43,46),(0x51685cb176d554ba4736,43,53),(0x122a9b95b5a7c03daaaf,43,56),(0x7c06152996dec4a5f6158,44,55),(0x9d9643cb4500404e49e0a,45,50),(0x151d67dfa860f597b82779,45,56),(0x1f435c53b003b9213386f,46,46),(0x1550f143c8a6cc2927a632,46,53),(0x2999dc9978fd7034851ac,47,55),(0x10a63527c97896e5ca306,48,49),(0x1d37bfb5f903f9b04bf9d,50,50),(0x3f9b4f801332519113515,53,53),(0x3d5805ec0865e248f358c,53,56)]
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
theorem conclusion : AffineWireTree.Solves t2484 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2484

namespace W113Vega13.C08.N2486
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2486
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2486.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x3a0a7,0x1000102111100,[.raw 2 0x1fdf55f 8 0x136020204012f02]⟩,⟨2,0x1aaef,0x111012000011,[.raw 2 0x3577ff5 8 0x12f020136020204]⟩,⟨2,0x4daa4,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x2c2c9,0x1101201010001,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,1759,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,62782,0x111012000111,[.raw 2 0x3577fd5 8 0x12f020204013602]⟩,⟨2,21183,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,68193,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2486.length) := [(6743,0,0),(13767,0,1),(15111,0,2),(14747,0,3),(15284,0,4),(14678,0,5),(15587,0,6),(14326,0,7),(14638,0,8),(15446,0,9),(13867,0,10),(15026,0,11),(15767,0,12),(6849,1,1),(15544,1,2),(14868,1,3),(15737,1,4),(14489,1,5),(15878,1,6),(13563,1,7),(14749,1,8),(14995,1,9),(13350,1,10),(15471,1,11),(16046,1,12),(6826,2,2),(0x1fe7f,2,3),(14241,2,4),(14676,2,5),(13538,2,6),(15419,2,7),(14234,2,8),(14551,2,9),(15520,2,10),(0x418a25,2,11),(14581,2,12),(0xb6909,2,34),(0x1039f8,2,49),(7485,3,3),(14832,3,4),(14232,3,5),(15127,3,6),(14328,3,7),(15455,3,8),(15596,3,9),(13718,3,10),(13857,3,11),(15196,3,12),(47146,3,42),(15823,3,43),(0x20f49e,3,54),(6853,4,4),(14907,4,5),(13459,4,6),(15402,4,7),(15086,4,8),(13967,4,9),(15573,4,10),(14062,4,11),(13732,4,12),(7282,5,5),(14501,5,6),(14718,5,7),(14383,5,8),(14939,5,9),(14654,5,10),(14803,5,11),(15022,5,12),(7118,6,6),(15330,6,7),(15806,6,8),(15317,6,9),(14880,6,10),(12985,6,11),(13588,6,12),(7366,7,7),(13669,7,8),(14186,7,9),(14817,7,10),(16094,7,11),(14181,7,12),(7902,8,8),(15095,8,9),(13294,8,10),(14181,8,11),(14853,8,12),(7228,9,9),(14979,9,10),(13566,9,11),(13359,9,12),(0x171dca,9,14),(0x13fcf0,9,24),(40010,9,43),(0x6198f5,9,54),(7398,10,10),(15835,10,11),(15681,10,12),(7860,11,11),(13804,11,12),(30032,11,32),(7216,12,12),(0x16de04,12,45),(59759,13,43),(0x3a279,14,24),(0x1f38c,14,29),(27350,14,43),(0x2c2b1,14,45),(0x4fc18,14,48),(0xa0ac3,14,53),(12975,15,43),(22362,17,43),(28265,17,48),(40030,18,43),(23317,20,43),(0x22098,22,24),(14616,22,43),(0x27ebb,22,45),(628,24,29),(55145,24,32),(0x28485,24,35),(22903,24,43),(90787,24,50),(937,24,51),(0x100284,24,53),(63169,25,29),(0x603da,27,47),(7018,29,31),(0x188e9,29,47),(0x509bd,29,53),(2492,29,54),(0x2bf6d,31,32),(0x217b4,31,34),(22677,31,49),(0x3a862,32,36),(0x2ee21,32,44),(0x52b45,32,50),(0x2e692,32,53),(0x56db0,32,54),(0x1c66b,33,35),(1840,33,43),(0x99a0d,34,45),(0x3992d3,34,54),(0x3eb84,35,36),(0x3229e,35,48),(0x70507,35,51),(74105,43,50),(50482,43,55),(0x35718,44,54),(0x28597,45,50),(0x8f1ea,45,53),(0x6c457,45,55),(0x16838a,47,47),(0xe5740,48,49),(0x2d51e,48,51),(0x504f4,48,52),(55806,48,55),(0x117c04,50,53),(0x5b4f9,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(325,![7,22,14,3,-2,15,-17,-27,-2,-28,-20,40,19]),(885,![21,-4,40,0,-12,0,-5,-8,10,16,-5,-16,3]),(446,![28,40,-18,15,-33,8,-24,8,16,-28,25,-21,-37]),(81633,![0,1,1,2,0,-1,-1,0,-1,-1,0,-1,4]),(1729,![1,-6,-6,-15,-4,13,14,2,13,10,-4,9,-40]),(57564,![1,1,3,1,-1,4,-1,-4,0,-4,0,1,0]),(913,![9,18,-16,32,-5,-3,23,-32,40,11,-29,-37,4]),(0x24c19,![0,1,-2,1,0,-1,1,2,2,-1,-1,2,-4]),(180,![0,5,-16,9,0,-10,11,21,19,-6,-14,18,-40]),(50093,![0,2,0,0,0,0,-3,0,1,-4,0,3,1]),(186,![4,-24,3,3,-3,-3,27,5,-8,40,-2,-26,-14]),(259,![7,21,-32,-24,-12,-11,-40,40,4,28,9,-21,9]),(39,![25,37,14,24,-20,-4,3,-18,27,-6,-17,-40,-1]),(575,![11,-14,40,-2,-9,-3,-20,19,1,-9,16,-3,-18])]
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
theorem conclusion : AffineWireTree.Solves t2486 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2486

namespace W113Vega13.C08.N2487
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2487.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x5e587118acda8c5d8,0x111021000011,[.raw 2 0x357dff5 25 0x12f020f3714360f320f31012b1e24021e10180210080e2815]⟩,⟨2,0x33f7ab2c0c1a5ee88,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1a6d90c6e05e70a4e,0x1000102111100,[.raw 2 0x1fdf55f 8 0x136020204012f02]⟩,⟨2,0x8f0ef3a18946049ae,0x1000120111100,[.raw 2 0x1fdf55f 25 0xf3714360f320f31012b1e24021e10180210080e2815012f02]⟩,⟨2,0xb4c19ff4d06df6e2,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x1c64c5a69c6e849de,0x1101101010021,[.raw 2 0x175ddfd 28 0x19357d32012b012a64240a1f1e1d1e180a120a100a0e019617013702]⟩,⟨2,0x275cceecc82a1492e,0x111012000111,[.raw 2 0x3577fd5 21 0x19371e2f012b02200c1b021a0a110c0e3c11013602]⟩,⟨2,0x2ce3be73a067271f6,0x1000101211000,[.raw 2 0x1fddd7f 23 0x1360219371e2f012b782202200c1b021a0a110c0e3c13]⟩,⟨2,0x1797f2bd4441e5896,0x11010200111,[.raw 2 0x3d77fd5 17 0x1937012b012a3209190901360132013106]⟩,⟨2,0x14ea2759fa9f45d98,0x111010200111,[.raw 2 0x3577fd5 23 0x19371e2f012b782202200c1b021a0a110c0e3c13013602]⟩,⟨2,0x456d51657a2687726,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3c7a85746fe141ad0,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2487.length) := [(0xe67090dc5ee4c0014,9,31),(0x170b41afa316e0002,9,42),(0x7a30926575d0e3c18,11,32),(0x32954e2981fad41f0,12,16),(0x40a6073876b154e946,12,45),(0x26ecc832c777bd784,13,14),(0xc9f1abeae15e4000,13,43),(0x43d05f17b3a3f7cc4,14,16),(0x3988e8cebcbfc8154,14,20),(0x17484f42c284eda5c,14,29),(0x42b031ed82c581ec,14,43),(0xc4abbcf4134cd76e6,14,47),(0x6551dda08da45ecc4,14,50),(0x1528e3f89afdecddd2,14,55),(0xdcf89d0895668cba,15,43),(0x6dbbe9bd9549b6170,16,16),(0x18949b7e2282506d4,16,43),(0x49295aec73fdf15c4,16,45),(0x73c3c9354f3ea42ae,16,48),(0x106bd1058f5ec3e20,17,17),(0x190d2e86a80bbd45c8,17,36),(0x684f6c6ec408eb276,17,50),(0x2d293a1b0a7bffa2e,17,54),(0x1a853317e89c8a60,18,43),(0x31e395a4c30f67d78,18,44),(0xa974f47942308308c,18,47),(0x5fbd91be82e3fb6d4,18,50),(0x4d188bba5134668f6,18,55),(0x381ad2ef4c186224,19,43),(0x8bf21056bb8fd8d94,20,24),(0x165c34b2f2648608c,20,43),(0x85e433457517dbaaa,20,45),(0x54a9e0edfc15203e4,20,48),(0x1a0d3b94956cbf3b66,20,55),(0x8075037fabe994b70,22,36),(0x765295077e79f0ff2,22,46),(0x73712448022228a62,22,50),(0x4bbfe30ece0d13c08,24,24),(0x4bbfe30ece0d13c08,24,29),(0x30898113b008b64c,24,38),(0xa4ad22489e3e4a756,24,53),(0x1137688b80696e6c22,24,54),(0x36afb4aa11e7d9a2e,25,53),(0x124b03ebfe1149564,26,43),(0xa7b6c703a16549d42,26,53),(0x3ec72068e2c8e21dc,27,27),(0xb7b58b22f079efa8,27,43),(0x5197087e03ce2a882,27,53),(0x4791ac72f29af444a,28,54),(0x30bed1da9e253fe1c,29,31),(0x251aa158d2d285f4c4,29,36),(0x4dfe1c90fd086636,29,42),(0x162b5d023486b08,29,43),(0xf5dc39a184430e87e,29,50),(0x1baeb39ea563717cba,29,54),(0x136b9e7eeaeeeb2b50,29,55),(0xcd4cf81039c9d7f20,30,49),(0x572f89078c20353fe,31,49),(0x36afb4aa11e7d9a2e,31,53),(0x1183e5554abf30a758,32,36),(0x41608aa60a3ac28dc,32,50),(0x381ad2ef4c186224,33,43),(0xa0dbe4dea64cd2d1,38,53),(0x507f548b56ec8474,38,54),(0x1ac008b6c3b389ad,40,43),(0x124d22e2ffc19863b,40,55),(0x8b7f41a5ad005533,42,49),(0x5df29d993c924d98,42,55),(0xe40dc5075a770fd,43,43),(0xe3b7b753348c37c87,47,47),(0x11f80a60ad6e5922da,47,53),(0x92cb163f6ea4993d8,51,55)]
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
theorem conclusion : AffineWireTree.Solves t2487 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2487

namespace W113Vega13.C08.N2492
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2492
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2492.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x86b70315a1b27edc6f1476,0x210010000111,[.raw 2 0x3df7fd5 8 0x13802012c020c04]⟩,⟨2,0x99f9ade319e830735e2f52,0x1210010000111,[.raw 2 0x1df7fd5 8 0x138020c04012c02]⟩,⟨2,0xc2c81ce9516cd077ce2f6a,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x3ea6ed99216cedd24321e,0x110020000111,[.raw 2 0x35fffd5 23 0x13802053505340a2e052d0a2c02200219041802170f13]⟩,⟨2,0x7f40707d50de81ced35d4c,0x110010000121,[.raw 2 0x35f7fdd 10 0x138020130012e012c06]⟩,⟨2,0x139a16cf90d6c8bd825095c,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xc12c5240cb86c31965f69e,0x1000120111100,[.raw 2 0x1fdf55f 19 0x5380535052d0a240220021906180f0f012f02]⟩,⟨2,0xaf8499e13b262b28046c8,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0xd6f96e1013203735f5b510,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x9f0ba439abdd6afe6eaac,0x100120111100,[.raw 2 0x37df55f 30 0x503841353c344b2c032b78231e1e0219381802110210020f019119012e02]⟩,⟨2,0x66c81bf1548be93f938b46,0x100100111120,[.raw 2 0x37df55f 10 0x1380130012c06012e02]⟩,⟨2,0x9ffb250aacdc00967a8cb8,0x1011021000011,[.raw 2 0x1d7dff5 30 0x12e02503841353c344b2c032b78231e1e0219381802110210020f019119]⟩,⟨2,0x16c36adb51f517f0ead57a,0x1200101011001,[.raw 2 0x1fddd7d 10 0x1350201340223020906]⟩,⟨2,0xe11baf935e8baf1366d68,0x1001021111001,[.raw 2 0x1f7d57d 11 0x1937012b01281907013402]⟩,⟨2,0x27ec06184eabbd2e7051d0,0x1201001111001,[.raw 2 0x1f7d57d 10 0x1350223020906013402]⟩,⟨2,0x1125eddb577f8742d12d6,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2492.length) := [(0x1ca41c626e46a9a196a232,3,40),(0x3826df08fea8a122f94e06,13,43),(0x5fa83c3d6040a70f54f9d8,13,48),(0x24a8cbf5017cca62a3cfa8,13,56),(0x2fdf381fd8f7900348d6c,14,25),(0x2841d8a8240766f3378c76,14,52),(0x6f6d0ddf876e8fee71e416,14,55),(0x392f309fe6bc55f45e10c,15,43),(0x78bbfba46f0f92e49278d4,15,48),(0xcea366a81c4f1797e6d156,15,52),(0x23486fab2726f1dc096f3a,16,43),(0x953a4b61525ace3b557ef8,16,45),(0x1e11f9a0dcec0948a6cbfd0,16,48),(0x1b7dc6aae05f53d82e9ff02,16,52),(0x1f0a3c4684466d25cddd0b4,16,53),(0xa918a882a7c9baeda15ef8,16,56),(0x1e056278e85d6c88168828,17,25),(0xea2ce7640adcfde2b60cbc,17,44),(0x3bbeb23e3434f3e78982c4,17,48),(0x22e09924e478b667849dec,18,43),(0x1c65e16e2837d9f55403278,18,44),(0xdb4a28d54cf36587ae173e,19,48),(0xba76a4c85fa23da437569a,19,53),(0x27a784abc80647758e6130,20,32),(0x181447a55d4fd83ca151122,20,45),(0x64db7185496d30dd837c04,21,52),(0x107eb72ae4956c4b8880694,22,25),(0x34046115059e234b4bcb28,22,39),(0x2a1afe6958ef4c2538ce07e,22,45),(0x5c1dd50b0e09512d991a5c,24,24),(0xa68589c4c69b577d02f60,24,32),(0x2741ff59c7aef5fd528af60,24,48),(0xd419aed12681564c2ba62,25,51),(0xe0cb2551cd5e063cbdbf46,25,55),(0x599376520f774a07634024,26,45),(0x249362f177e93e578ddfe4,26,48),(0x14cb82c476d2c7b66e18e9a,26,53),(0x132ab4b7584b411d5ecfe54,27,45),(0x1de91b249c6ea233c9034bc,27,46),(0xe1628d3a15cf69f47c96f2,28,39),(0xb5a9e25dd76b530486d7bc,29,32),(0x200e04373e00c309389022,29,43),(0x7140883be5233689d1ca7a,29,51),(0x4c0924aa41f756e658db86,29,53),(0x36dc0a986775040a16a439c,29,55),(0xc2c5e4251f5d5c0011cb62,30,51),(0xee9a55821a5865e323b708,30,56),(0xb9848356f7f97fba0bde7c,31,44),(0xbdd197a2f21eb5e703afd4,31,47),(0xd1fbeb1258651e8e55de4,32,32),(0xb3a705b28d1011cc5bab6,32,43),(0x3d169929652619ab1ba11cc,32,44),(0x12fa21ef0f9579fc49e8346,32,52),(0x48bcf8039821807008b19a,32,54),(0xa48ec957dbaf36ce396ae,33,43),(0xccbca9342178c2fbf41888,33,52),(0x27f1a6577d3543ce9869cc,35,42),(0x2132e18f6546eb4a5fbbe8,36,42),(0x2274318ddfdbf737542b4,38,39),(0x1e6d39b2ad434ffe48141,38,43),(0x2c0c5ab174dbfd8925c7f6,38,55),(0x1146937f6cf97559f2b85f,39,40),(0xacfeaeac52eae18084c41,39,42),(0x18b97a846ed124bd26657,40,43),(0x1d598c52d2bc485fb0d399,40,56),(0x2e3f2edae6e312b19d0c3,41,43),(0x1b0fb831283ab2898e1ea,42,43),(0x6768a8162bb286ee40394f,42,44),(0x10ef2d5e80d5410c0fc10,42,45),(0x41634c3e14d1509209ac52,42,46),(0x43a6025199e91503593e3a,42,52),(0x116abeb2c2025bb256a161,43,53),(0x2eaeafe6218e1aaa4107cf,48,48),(0x1a261fd0c127c829d5643a8,50,50),(0xdaf6f12d6bc1a0f9fbcfd0,53,56),(0x20f8a6b1c4955d5f5182535,54,55)]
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
theorem conclusion : AffineWireTree.Solves t2492 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2492

namespace W113Vega13.C08.N2493
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2493
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2493.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x457fd88fd4b14faeab2,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,0x199d4d7c9c849359ee16,0x110210000111,[.raw 2 0x35f7fd5 23 0x2ac34092b042a281f0a1b281628120a1002c511013802]⟩,⟨2,0xa71cacd8c3d06a7bfd6,0x1000120111100,[.raw 2 0x1fdf55f 37 0x64370196357d34193101962d092b012a032602de240196231420141901961803db1b012f02]⟩,⟨2,0x18bb36817ef9ace6a876,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xeeb3ab1c9c99b9c2a52,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x6fe0829b767da9db3b2,0x100120111100,[.raw 2 0x37df55f 31 0x32372335503432312d2c042b3c2302190e1802110210020f0a0b5a1b012e02]⟩,⟨2,0xb9c4fd39c86fab8b7ba,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xae439079d9045ad55ec,0x1011021000011,[.raw 2 0x1d7dff5 31 0x12e0232372335503432312d2c042b3c2302190e1802110210020f0a0b5a1b]⟩,⟨2,0x7bf4b294b8295b13f7c,0x1201001111001,[.raw 2 0x1f7d57d 10 0x1350223020906013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2493.length) := [(0x3330a21a47010e60243c,2,29),(0x557134315f3db2a3ae50,2,44),(0x45b638462ebf11e813d0,2,56),(0xad128d6ec73fdc17ff44,3,36),(0x4364583adbdee5cc32bc,3,45),(0xb87f60e2d9fbc89f224c,3,53),(0x6735ec9d375f01019afa,9,55),(0x433b8a0467f5a31e64e,13,43),(0x259aa25c4ed73267aac,14,43),(0x19686a7a1cef942aa506,14,44),(0x12a5440e94a858289d36,14,47),(0xbde2237f201eee98c36,14,50),(0x349054030263c64ea71c,14,52),(0x24a3a236ef7ba6b4cf0a,14,55),(0x9be69c40006b43ea7ce,16,43),(0x72495b032e79f191b168,16,52),(0x36f799c53fd93f0c5c,17,17),(0x2d9be016ab2275684838,17,48),(0x4ea8e0b29404b2cbfae,17,50),(0x1f4cf808740c12e73c96,17,53),(0x86c392dbec0fa25a2ba0,18,35),(0x5767b38fdf2931b72a,18,43),(0x417cc013fb667ca82c42,18,52),(0xba032c33e86896e4156,18,55),(0x2e6c47b94e5dbf53dfde,20,45),(0x12fc81e2b3aff3cfeebc,21,47),(0x21f8f551f8dace0158c,21,54),(0x1c1df12979dcc6e708bc,22,35),(0x51c91c29439a1f933200,22,45),(0x1b86e275decc3e756,22,46),(0x12639c81578b76716910,22,50),(0x15f2171af4983048f32c,22,55),(0x1a1f739e0c82286dc54,24,32),(0xdbbc0acc527c5db595a,24,56),(0x48c310d8506198e553a,25,51),(0x36499c946da2c1219ecc,26,35),(0x18e318643d3b7239fec,26,43),(0x21981d73425323fe1a2a,26,52),(0x44b34c2f1f040346818,27,43),(0x30733c8ed5b329eecc,28,43),(0x5e0686e621ca691af460,29,35),(0x7a3f02d0e4346b7360,29,43),(0x55cf0f387c9e2dcf088c,30,52),(0x1147af483477d89af928,31,35),(0x1373eb14fb7f30ffd40,31,43),(0x1b96a2c31888c0ac343c,31,47),(0xdac54766b9808d61c4,32,32),(0x2264d70722b4fea71030,32,44),(0x4a0b88cfaf0f5d7962,32,49),(0x7b6049417931acfea48,32,51),(0x12054a1be7b760897da4,32,54),(0x7cd9f1516717075390,33,43),(0x1eafaca02d32d2e3aa1a,33,52),(0x47065961e51e40f681a4,34,45),(0x120241772d4c042d42924,34,53),(0x7fe369227d17033f860e,35,44),(0x4051942b072c7af4a9a8,35,47),(0xf94ec05eac911c4274a,37,51),(0x142cfaaca43528055,42,44),(0x1dea172d83578c714b2,42,47),(0x12bdd41a0cc9e49d011,42,51),(0x6879688983c02705e6,43,43),(0xb640af70c06561d480,43,44),(0x3f033b60d39423ac417,43,47),(0x67cc5be0d26beee0f6ad,44,53),(0x4d2af806a877f73f667b,45,48),(0x2fa4e459f135ab18c74a,45,52),(0xbef5e2b245869899cdd,46,46),(0x22bc07d2bc337f9641eb,46,51),(0x8748c120adb3636d4739,47,51),(0x3f4fcf44083c4ae0315d,47,55),(0xde698392978ce2fb28d,48,50),(0x47e7e26caf2ac94188,48,53),(0x1299c13540810cd4c329,49,55),(0x1ae53ccc150439474bd,50,50),(0x24a1f5ccad4c6ec30aa5,50,52),(0x55c2b258a6a3ab58ab06,50,53),(0x3fdbb9e8b00090f22e99,51,52),(0x674e7c7aed0705e13a38,51,53),(0x3780d19531eaa4f71d01,52,55),(0x1a597bf7bd44ccd84eaa,53,53),(0x3018d1eab6cf802470b9,54,55),(0x362d19bf9ff4209a3990,54,56)]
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
theorem conclusion : AffineWireTree.Solves t2493 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2493

namespace W113Vega13.C08.N2495
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2495
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2495.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xff4427f6c37ccac7542e2a,0x210010000111,[.raw 2 0x3df7fd5 8 0x13802012c020c04]⟩,⟨2,0x3f69a59dc1739bc18c890c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x138020c04012c02]⟩,⟨2,0xb1011852d5c41d6ababf14,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x13687a563330ee982679bdc,0x120101010001,[.raw 2 0x37dddfd 10 0x137020604012d020904]⟩,⟨2,0x86e618176e0f108cad2788,0x110010000121,[.raw 2 0x35f7fdd 10 0x138020130012e012c06]⟩,⟨2,0xd70065e123f6817c222a90,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1029ef15b49259964850844,0x120100111100,[.raw 2 0x37df55f 21 0x5380a37052d052c0420021a021402110f11012e02]⟩,⟨2,0x480f73b7abbb23ff1a8ef4,0x1001021111001,[.raw 2 0x1f7d57d 33 0x7d357d2f7d2e062b012604a6230a19641846170a0e01fa0602de0303c219013402]⟩,⟨2,0x21bff9a75778b78de1c156,0x1010010020111,[.raw 2 0x1df7fd5 35 0x79d3408813006eb2e079d2d772b2726281f28152814140f03860e3c0d0fd019012c02]⟩,⟨2,0x3121e61311b9958fb1e9aa,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x246f60381454f5c723c75e,0x1020010101110,[.raw 2 0x1ff7757 29 0x12d0202933702ac3602932e7d2c062b01280a1d3c1c3c1b3c1205ee15]⟩,⟨2,0x1c565c8f4d53124c129dc,0x1021010101110,[.raw 2 0x1f77757 10 0x12d0209040137020604]⟩,⟨2,0x64fd1967a725c92e8fd9d0,0x1000120111100,[.raw 2 0x1fdf55f 19 0x5380535052d0a240220021906180f0f012f02]⟩,⟨2,0x98966f103bc4eb7fe22ec,0x1010010201110,[.raw 2 0x1df7f57 11 0x12d02192c012b012a1907]⟩,⟨2,0x16350d12be1182437f9cf2,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0x135205bf55c32fffbd3fe0,0x1000100121110,[.raw 2 0x1fdf757 11 0x13002192f012b01261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2495.length) := [(0x4c7df3e9b68028b23c673e,3,40),(0x3a40148161c0dc9b182f40,3,41),(0x647de1f0b15458598a6f08,13,31),(0xeb95ec2aa64f8b629869e,13,43),(0xadd1cc57831244edee9e02,13,51),(0x1769c5854ce79a45bcd1136,13,53),(0x8af47489652f6e4cd3e902,15,56),(0x208bf2113095b889191178,16,43),(0x2bdf4688215e90bc1e5adf6,16,48),(0xba61d886222b219474d5a,16,55),(0x8917f69876242d5f4fc570,16,56),(0x6c522503e4331eb596bab8,17,17),(0x869d45233c5a62433c7fe4,17,25),(0x7b0ddc6c7643002dea9cd8,17,29),(0x8d4b5134fec543d14803b8,17,32),(0x35d0722cfb2700368db7ee,17,44),(0x1667509676964614d2390a0,17,48),(0x193427eed5c224b2a8933c,17,53),(0x4c3c465c0203b5f0d0b214,19,48),(0x8314561eec3265e04d960,21,25),(0x5b950d43afe51b7d6520ec,21,44),(0xf543d13041c56723d808c,21,46),(0x2225a62a918c1023eb9310c,22,45),(0x188b8bea47c6bd7f2d5c8f4,22,46),(0x34897b87d6f28375b0b7d2,22,55),(0x5aab5c88be5c863bba21c0,23,24),(0x24cb4f64442d2fd8d02efc,23,46),(0x40f9b5dc0a99f9dca69810,24,25),(0x12355ef4e703624a1321a8,24,29),(0x64ef0f6fef5c1c83972084,24,32),(0x2b2ca376ac7569cc88210,24,41),(0x38a2bc3303df53becfc28,24,42),(0x8fcb847b8f2506e795a346,24,48),(0x1864ffced5a4b186b073b0,25,27),(0x308bdc246dbcae3f058e7e,25,43),(0x5b4199ffde79833ac82b1a,25,54),(0x10c7fc9ceec5aa0ea2ffe2,26,46),(0x10d455281817351b0684764,26,53),(0x22e87e7c42595fe77f029a0,27,46),(0x33a5c87e5ecf39652a7564,29,31),(0x825a800de86118936c7e,29,48),(0xca34f0d4db15d2fde0af66,29,53),(0x1b0901f4bd71941a548254,30,30),(0x78fb99752f35f998d2cdbc,30,31),(0x31b5eaf310bd41beb80ea0,30,32),(0x25bf8ead57de4ced4bd782,30,43),(0x22b15e2c3575bec8202f91c,31,45),(0x75c15dd9aab01cdcd07844,31,47),(0x2264bf5c3919e1f6f244fa,31,52),(0x1d57100902fdb31cba4ca,32,42),(0x208ba97a6a3e141986c3c4,32,43),(0x3fc40f86dc0b642a9812248,32,44),(0x277580cc679b9532577164,32,56),(0xfb794cae3cc3949f1a132e,33,52),(0x2423a61da6878814797d42,33,53),(0x1787ebe48cfce1e840c0a4,35,40),(0x2eed1d6415ddc7ce63dcb6,35,42),(0x1ae156e413a3c20daf6532,36,38),(0x4a8c6063ddfddff59be05,38,51),(0x3896ad5b6693ee57746833,38,52),(0x3558c2f63b11cb9184462,40,43),(0x4e0660bbeecca210b1f0b,40,45),(0x249037ba18aaf69eca81a,40,48),(0x840c4925ae2e787d700d6,40,51),(0x21423d8fd1b66abb225fa,41,43),(0x1591bffcfd25b20565f903,41,48),(0x856f30822ac7c87cd53dc2,42,44),(0x7c23de046c129c91c59610,42,45),(0x5d2182a650ec5402928d90,42,46),(0x7938b4b48cdaf910cba14c,42,52),(0x620118c14724f6e6a5506,42,55),(0x33848d54ff4abc18e220d,43,44),(0x48728f108c2ad530d30df8,43,50),(0xe66c8b601ee37f3cdb90f,43,52),(0x4d26d81155e8406c74c843,43,55),(0x1502ff0041db97a8dc4b789,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2495 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2495

namespace W113Vega13.C08.N2496
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2496.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xa01dd6ba3a02194d8538,0x110210000111,[.raw 2 0x35f7fd5 23 0x2ac34092b042a281f0a1b281628120a1002c511013802]⟩,⟨2,0x3f6fef7c3e2c7f881850,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xe4c20c44a6334246974,0x1001201111000,[.raw 2 0x1f7d57f 23 0x1380202ac34092b042a281f0a1b281628120a1002c511]⟩,⟨2,0x806680fb3e92ae9da796,0x120101010001,[.raw 2 0x37dddfd 10 0x137020604012d020904]⟩,⟨2,0xe70f467d7b3366d5ed8,0x111021000011,[.raw 2 0x357dff5 29 0x12f0223351e341e2d012b322432230420021f0419241802151e065a19]⟩,⟨2,0x4c23f27c203eed62c124,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x4dbfe8dd78f7dd4ac14a,0x1000120111100,[.raw 2 0x1fdf55f 29 0x23351e341e2d012b322432230420021f0419241802151e065a19012f02]⟩,⟨2,0x32f0867c741319e5358c,0x1001021111001,[.raw 2 0x1f7d57d 33 0x7d357d2f7d2e062b012604a6230a19641846170a0e01fa0602de0303c219013402]⟩,⟨2,0x51b7e2c48d5095f1fd6e,0x120100111100,[.raw 2 0x37df55f 21 0xa370534052d052c0420021a021602110f11012e02]⟩,⟨2,0x4403860f285eaa40d950,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2496.length) := [(0x147fe5e8d418d2a3333e0,2,25),(0xc58539e817f07e191e84,3,31),(0x46138982ca8acf53e4ec,3,42),(0xda325799cb5a22e6d2,9,42),(0x1139867c59d1669e703e,13,43),(0x85d1d89e65ba56dcbadc,13,51),(0x140c9dc82b4b4993bc82,13,53),(0x474469eca178753408ca,14,44),(0x85f7ba994e96743dd828,14,47),(0x493d1f8bd2a01ea16798,14,50),(0x5ade16a2e646b0692e16,14,51),(0xbb7261b4518191bd53c,15,43),(0x6035c14fb095d0941566,15,53),(0x36b2f61eb222953672e4,16,35),(0xe5b7f10e11c0633bbaa,16,43),(0x727fd69366512b5d91cc,16,45),(0x45bb865cd263cf7bb60c,16,48),(0x1d21118da94b32d12e1aa,16,52),(0x492b77d796cd3755d20,17,25),(0x87182739858640dee8,17,29),(0x260e631e4f329e2a9e5c,17,32),(0x265aa80b964ece8e710,17,43),(0x5fdb983d3acbe6958f28,17,44),(0xb29916db5764976f36d2,17,48),(0x301f533d631dbaa9be54,17,50),(0x270590f7405a63b7d506,17,52),(0xe3c018b78b85641d32f8,17,56),(0x15d50145eecc481576e18,18,35),(0x8760dc1662a8a920b1e,18,43),(0x1504bba6520c3bf4425d6,18,45),(0x90f41494ba7f31635904,18,50),(0x121a519d64a88e613f15c,18,52),(0x18d0ace5e08f3f96e4e64,19,35),(0x7a12d6f8f5bfa5384c2,19,43),(0x112d14397fbe894de600,19,52),(0x1e0671c773b60436b74,21,24),(0xd35e786c5053ab98d5ee,21,52),(0x1d0eeac780ded6d3188de,22,45),(0x220e43bc8dbf926d3976,22,50),(0x1888e7b054499ebf52a0,24,32),(0x21990d1f8280307807e8,24,46),(0xfdbf78357220cfb960ea,24,56),(0x24080bf76a229f0f1c10,26,31),(0x19c0d2dd2eeb3fc911028,26,35),(0x63410a3fcf52c8fa42c,26,43),(0x29b0719f180acf1ae5dc,26,50),(0x28a79881da53bb5bcd3a,26,51),(0x150cf06b142705b892740,26,52),(0x99a6d7d33e2cfa286f6c,26,53),(0x70265ca5dd0a09faddd4,27,35),(0x5146bb5518dc19fce4,27,43),(0xa7c96904f5bd8a3171b8,28,35),(0x7039e36b5de15bacf588,29,35),(0x5a4849372cf7320a7a34,29,53),(0x12ae0283b15e672b07e0,30,43),(0x1868eb0bcea0c10f18ae4,30,52),(0x1b8c2c812f63e3eccfcc,31,31),(0x17d4294a5c67f6ddce6d8,31,35),(0xb93dd8f72130c332456a,31,47),(0x3c995b20de613fc9100,31,50),(0x28cbf17dded1834a7184,32,32),(0x1334396f06df7bd61e136,32,44),(0x20c5b1c2b686d875a812,32,52),(0x9ffbc64f9e9bb6ad0604,32,56),(0xabfb94220bcfc8e68fbe,33,52),(0xaedc867ad109cdfe2e16,33,53),(0xa2ceecefdad5184ec2,38,53),(0x113421e20e28f61af3f3,42,47),(0xd8799957a93ad0064f3,42,52),(0x117263cd4dd4567dfa6e,42,54),(0x2561dae45914d05e403,43,43),(0x83f78f19d2dbe9b291e,43,44),(0x25f8a5c2817f32fb54d7,43,47),(0xcfbcb93d8031256463b,43,52),(0x1db661495d6d0ff773799,44,53),(0xa972b983f98528d6f037,45,51),(0xa633bb67b2ead42c523f,47,51),(0x108eef42430bed39b2a02,48,52),(0x16733c1606cb87a54841f,48,55),(0xd0f3f4ba5f6b37818c8a,50,53),(0x1337f3d418846a41c2451,53,55)]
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
theorem conclusion : AffineWireTree.Solves t2496 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2496

namespace W113Vega13.C08.N2497
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2497.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x68cbaadacfc4aed190,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x1ad591973d1d1d4930,0x111021000011,[.raw 2 0x357dff5 32 0x12f027d3602ac3502933401c82d072b022a78200a1f461901fa18281504f117]⟩,⟨2,0x589775e075d0cbecb0,0x1011021000011,[.raw 2 0x1d7dff5 36 0x12e0201e13603a9341931192f01c82c132b092602de23461f141e0a1a5018641103c21b]⟩,⟨2,0x1817d87e2acf1fcfe0,0x100120111100,[.raw 2 0x37df55f 36 0x1e13603a9341931192f01c82c132b092602de23461f141e0a1a5018641103c21b012e02]⟩,⟨2,0x42cb2f8e6fb8cb2390,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x32f44d1619855db690,0x1000120111100,[.raw 2 0x1fdf55f 32 0x7d3602ac3502933401c82d072b022a78200a1f461901fa18281504f117012f02]⟩,⟨2,0x2c35aeea1df1dc8c0,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x3573874e14ba072590,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0xa26bfef565b9b690,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0x63652942346022880,0x1201001111001,[.raw 2 0x1f7d57d 10 0x1350223020906013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2497.length) := [(0x13d154e108180191a00,2,22),(0x245c188e372dda0f8a0,2,29),(0x22370a531c8da04fa0,2,40),(0x105ec117c372e55c90,2,42),(0x4581bed8da7a33370,3,42),(0x26d0aa4b8d512439720,6,22),(0x2ddd379efb2ab84a320,6,29),(0x6fe02c5ef60887850,6,42),(0x10167c0ff5cd5e298a0,12,48),(0x62ab7120d5e452af6,13,43),(0x1cead8a3bfc6375050,13,52),(0x364f62e857a4657c74,13,54),(0x76edcababe23dcc0,14,26),(0x45ded008919f5e4100,14,33),(0xca5195ea2f9efadc40,14,35),(0x1a4f226e1d8ddb110,14,44),(0x1588ad3994354008f0,14,47),(0x1fcacdcd8a0f8afba0,14,50),(0x283cee042798c51900,14,54),(0x3f9c4ec66d2950960,15,17),(0x127c754d9693d00c6a,15,43),(0x984ec1c84acfd61600,15,52),(0x9838f31c8204712e80,15,54),(0xa499493047f2ecc66,16,43),(0x17db768e2a72ec6d2a0,16,52),(0x1ff7596453aafa5dc0,17,17),(0x8dbcc2eece90754d00,17,24),(0x2e89195da7ade08a0,17,38),(0x1a2f13f16ec03625e,17,43),(0x4d047b34c8cad961d0,17,44),(0xf7ecad59024d1e0e70,17,50),(0x9c013e48e8432afb70,17,52),(0x12c7dc6fa592b636f0,17,53),(0x51b9520595ea88a364,17,54),(0x838913e69ab217dc0,18,43),(0xc400e6bfcbc31f0090,18,52),(0x146b8d22d73d6513840,18,54),(0x1294ce80f46fbd970,19,43),(0x329acc683b433b06c0,20,24),(0xebb27e08fb46c69f8,20,43),(0x4fda47f73f665b9780,20,45),(0x5e214db8bd94760f70,20,48),(0x77813e12efb134e0,21,29),(0x1d665d2e3120fdc630,21,46),(0x27ffd17237effff400,22,24),(0x154b46b41f5d6a3d0,22,43),(0xafe1e87e14298c1910,22,45),(0x5f747cb61f2f502e90,22,46),(0xa2cf250116cbc2db00,22,52),(0x1091a760a56f17a5a70,22,54),(0x12ad83eff2db90bee0,24,34),(0xde0ea984942c5f3d0,24,50),(0xf1d593c90f6db7b8,26,43),(0x4f73c6144d003ca880,26,53),(0x36d02f47da79050880,27,35),(0x8485b61d07a99ee510,27,46),(0x32381853fcbd57e460,28,32),(0x7f5cc1bedee8d6b48,29,43),(0xe50c963fa2cc911310,29,54),(0xfe243717a3903af20,32,32),(0x81404c0b96827500,32,40),(0x137e47fffd8d0a0960,32,49),(0x3fcab0d1f964ac2250,32,51),(0x3185bb30590a699a0,32,53),(0x43309fc5397e313ae0,33,52),(0x2f8716b5ed97a6b000,33,53),(0x18b235f9866d56ca0,35,38),(0x1a66131648a5d09188,38,44),(0xba54e261384c39346,38,54),(0x8457c6e3bb4a85430,42,44),(0x3c2d2bca73cb0d928,42,48),(0x294a781d0ee8bde48,42,51),(0xdf7f28823a71e7ff,43,43),(0x95d07bc2d363031c,43,48),(0x1537f0c38a3cb0c369,43,50),(0x10cadf01b81051b2e50,44,53),(0xdb7d61f4e53605d6d0,45,48),(0x453c3b239e8be32ee8,48,48),(0x30f238ad6fdd155a30,48,52),(0x8f9212df80381672be,50,54),(0x31f07f5a1543893e20,52,53),(0x2b518a5b20cc9097b0,53,54)]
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
theorem conclusion : AffineWireTree.Solves t2497 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2497

namespace W113Vega13.C08.N2501
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2501
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2501.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1ab45de51c2466a6,0x1010010001112,[.raw 2 0x1df7f57 11 0x13802192c012b012a1907]⟩,⟨2,0xde8165d551187d46,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x571a72ddf2be05d2,0x1010010001121,[.raw 2 0x1df7f5d 12 0x1380201350132012c022408]⟩,⟨2,0xcee6925e6c3cfb14,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x9ca27617743a944,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x12e460ed5203fa74,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0x2da2167d6a904fc,0x1001021000111,[.raw 2 0x1f7dfd5 15 0x136021934192d192c012b0128190b]⟩,⟨2,0x1ca09ccc9b55203c,0x210110101100,[.raw 2 0x3dd775f 6 0x13102013202]⟩,⟨2,0x1886d0ce5ac8f472,0x111011000021,[.raw 2 0x3575ffd 6 0x12f02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2501.length) := [(0x1135eb381d24d26bc,9,32),(0x18f93a4c8ccb4801c,12,26),(0x576ffd72129d1414,12,54),(0x6056b4efbdd4673a2,12,55),(0x2bb1ef8a75351b26,13,43),(0x99834da46b02130c,13,52),(0x5a7709d20658f1fc,14,32),(0x855f403eed6d5c08,14,36),(0x1acfd5b463388e30e,14,45),(0x8480a107ddd02fd8,14,48),(0xa0e8c002968d73f8,14,52),(0xe42a707314d18ec,15,52),(0x2c5714e4ea9c134,16,43),(0xca47bd861d3354c,17,43),(0x10f94584fdfb2dd84,17,45),(0x54c767f64683fa66,17,48),(0x5057c3b24a46e3ae,17,52),(0x963e9849acdb79ce,17,53),(0x8a1b780bb098d968,17,55),(0x2e84e57b5ae5dc8e4,18,36),(0x46334adca423577c,20,46),(0x233509a57296a6b2,20,53),(0x991ddd2bff1e9d2a,20,56),(0x7c9ff808ddbaddd0,22,36),(0x61b696f1c804f6e,22,43),(0x2275c46abf8b9e130,22,46),(0x9cec22bf145d5bb8,23,56),(0x220d4d1c61190c54,24,24),(0x5a8fe79daa78c91c,24,45),(0x9f441a13cb75d6e,24,46),(0xc82d8a0554b453f0,24,56),(0x4483cdc51b76bab2,26,46),(0x110f2b7888863df4,26,52),(0xf2218ff9b4bbe84,27,32),(0x284a72947d9e02388,27,46),(0x8e9afbfc91d23de,28,43),(0x50c2ffe19195b920,28,46),(0x440a0a37a3b29368,29,32),(0x11d4a8174650d2726,29,54),(0x2048e6148ba368000,30,35),(0x43c49a8b5d0530e,30,43),(0x12aabdf840cb6ae58,30,52),(0x20ea21c5d2663c908,30,56),(0x12ca03f03600c89e0,31,35),(0x4019ca5e2993986e,31,56),(0xe1b5205c349a4dc,32,32),(0xa6bf62b5f10f906,32,38),(0x53ca5a215bb6b6,32,43),(0x17ad777321e4d30a8,32,44),(0x78c99411b2fb678e,32,47),(0x30557684bd2c964,32,51),(0x19c1e4e196d68bb0,32,53),(0x8397d545afacdba,32,54),(0x138de1abc81f5d3d4,33,52),(0x201022a926704230,35,40),(0x3b6bbd8543bf12f6,35,42),(0x9e8f8ba5086af7e,35,43),(0x19de517616ef54694,35,47),(0x8f358aecdfd9835e,36,42),(0x85a32197f3a31724,36,47),(0x208937176082c5794,37,44),(0x89e85838cf5cbc,38,43),(0x90865c67103dbff4,38,44),(0xce422848741702a,38,52),(0x4a045388549f7ca1,38,54),(0x9207a4c828e68fa,39,42),(0xd95332b3db3bce7,40,47),(0x196bd11772e36de2,40,52),(0x12df18401869caf0,40,56),(0xe4693bf2d624c7,41,43),(0x2461bf20bdd0b9c,41,54),(0x3682912783044922,42,44),(0x16f26c0705545c1e,42,52),(0x1d1a0a8eddaa80ea,42,53),(0x5141daed4e8114c,42,54),(0x2cf1e765321acb68,42,55),(0xddf8470e5ab6bc6,43,44),(0x12971fdb22d32e69,43,45),(0x4889faa94beba165a,44,46),(0x6501ac9d9be06bb2,48,53),(0x9104860c36cb85e1,50,50),(0x3da71015c360995d3,50,54),(0xa7d33d6995b1f744,53,53)]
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
theorem conclusion : AffineWireTree.Solves t2501 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2501

namespace W113Vega13.C08.N2503
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2503.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1d653b2bdee060904170,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13902012c02]⟩,⟨2,0x4facd59fb056235df70,0x1012010001111,[.raw 2 0x1df7f55 8 0x139020304013802]⟩,⟨2,0x1ce23662e8dfab89538,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013802]⟩,⟨2,0x523132e7f17faad9fa8,0x1010210000111,[.raw 2 0x1df7fd5 8 0x139022404012c02]⟩,⟨2,0x2d5adb07b96cc310578,0x102101110000,[.raw 2 0x37dd5ff 8 0x138020139020304]⟩,⟨2,0x105ca3fc354682062380,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x609e1ceb1538ba0cf6c,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0xccf778909a6c9ac3ae0,0x1001021110001,[.raw 2 0x1f7d5fd 17 0x19381936192d012b0128190b0134020304]⟩,⟨2,0x4e78e117845d4479fdc,0x101101010021,[.raw 2 0x375ddfd 10 0x1380137013306012d02]⟩,⟨2,0x29fc70cf5dc353d504,0x210110101100,[.raw 2 0x3dd775f 6 0x13102013202]⟩,⟨2,0x302c21b74fe0f2dcac0,0x111011000021,[.raw 2 0x3575ffd 6 0x12f02013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2503.length) := [(0x4bca469e05b45798e5c,3,40),(0x468bdf72bb5172bca68,3,42),(0xc241d1c849084362a60,12,24),(0x2eb65c8bf6f5032eff0,13,43),(0x471885924fa23496ba2,13,54),(0xc3f59740d1cc7e46218,14,32),(0x1f2f2c4032497371a08,14,33),(0x1fc1d30827e07959d88,14,43),(0x4a69176aa72be14ed240,14,45),(0xd1ee340cd4d0a32914,14,48),(0x1749a9b7bcff948d41f0,14,52),(0x3acdcedb7405b71bf00,15,43),(0x103f37085a199e4de34c,15,52),(0xd10ba06d90e12aeb0c8,16,16),(0x1898a637a393c8282ec,16,52),(0x4ec057b86fd1f1873c8,17,17),(0xb81c16648dfd23444c8,17,48),(0x9c17879f33b26a11078,17,50),(0x1d535f1208f65a575e,17,54),(0x33addd29cadac2bfb7b0,17,55),(0x64324bf7843a2799880,18,25),(0x1b8686b21747571d4cd8,18,36),(0x163bfd85b6b313dbf860,18,55),(0x9511f8bbaeec368544,20,43),(0x2e45eade4fd22982bf8,20,54),(0xe39d56469863b7a7f0,21,43),(0xd9ac3303d4be6d80634,21,46),(0xb16bf70f078ca1aa4e8,22,36),(0xc60969c0356fca2d2c,22,43),(0x353903473ae4e59b09ac,22,45),(0x57b226aaac76d019f2e8,22,46),(0x1a06a5404e7c92bb914,22,48),(0x18f662687bde5042e8c8,22,52),(0x1d95662fcf64fe8bd118,24,45),(0x1b3a3a4db179a6e16ec4,25,50),(0x1d9cb68ee49da7020cc8,25,56),(0x5b36b69baa4e55b02c0,26,36),(0x8b513814e25870c50b0,26,45),(0xb5d76b4f3bc78de0514,26,46),(0x4ca3267cfbeca980f0,27,32),(0x1111db3baa5fe8c8ef48,27,45),(0x518f4cecd2e259b61f10,27,46),(0x6725cb0416ae3b6900,29,43),(0x505ed70dfe575ec6618,29,46),(0x1bde0e0eb08222ce5174,29,54),(0xb85a09d8032a7f1c60,31,31),(0x99597e82a2f45d66a4c,31,47),(0xec2578c5d293c829ad4,31,50),(0x570b6db39ca2e3029e4,31,51),(0xb259f391367411f53c8,32,32),(0x734c38031e2ad4ccf0,32,38),(0x289c62c746ae09d0f9c,32,49),(0xd3553f1b1f28e2822dc,32,52),(0x1f1be6df108c8bed8be4,32,53),(0xe1519e9e56be56f568,33,43),(0x5c76aac764db1178000,33,52),(0x3ed82663f04310bd558,35,40),(0x578d5cd4456aaa29408,36,40),(0x26dc8bbd39ae115d4,38,43),(0x3f88525953d498eea0,38,45),(0x28f81f8b6d89a0012c6,38,46),(0x95e116f2575cc6afae1,38,54),(0x371fead901f8f611eb6,38,57),(0x18d0c0012606afdee2,40,43),(0x79a79a21150193bdf52,40,44),(0x26b5d62ff89eb1783e,40,45),(0x27926605198a67d6b0c,40,52),(0x3b11beedab394bfff4,42,45),(0x14ceca88f4e0c024ae6,42,48),(0x6a2a3e778eb6049da88,42,52),(0x31482bdc7e2a26713c2,42,55),(0x7e4c5f2401c58621674,43,46),(0x1c362c1086c8494b34e,43,48),(0x3cbafcb9348dbbd185a,43,57),(0x7f5cb6fc9955175a376,46,53),(0x24d0f8fc585c3eda0c2c,48,54),(0x438489c2b63aac7e6d44,48,57),(0x20cd38220140997e6b2,50,50),(0x1716a75955328f4c7cf1,50,54),(0x193a892f92038eacd106,56,56),(0xafd57b8af71e50e4998,57,57)]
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
theorem conclusion : AffineWireTree.Solves t2503 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2503

namespace W113Vega13.C08.N2504
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2504.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0x284ae9e10905eb94346206,0x1011010200111,[.raw 2 0x1d77fd5 26 0x4b3519323230192d072b092a032650160a14140d02ac15013902]⟩,⟨2,0x353c5c62ce7987748de86,0x1011012000111,[.raw 2 0x1d77fd5 26 0x1963601962e062b01260a2132200a153c143c0e02c513013902]⟩,⟨2,0x110b9a19fcd2bf97eccfe2,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013802]⟩,⟨2,0xe9d125ad48dbb138f0b1c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x926b33b3a2476fce4ecd4,0x111021000011,[.raw 2 0x357dff5 27 0x12f0246394b360530462d032b018c24021e3a180217200f01e115]⟩,⟨2,0x14f8598f6390575bfe8caa,0x11010200111,[.raw 2 0x3d77fd5 25 0x2ac35642c0d2b082a1e1f0a1e0a1b5a1603a9110139020c04]⟩,⟨2,0x255ef45fd96f2f2df9c8ce,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xfa84c52c521aded791304,0x100101210001,[.raw 2 0x37dddfd 13 0x1939012b012a1907012d020904]⟩,⟨2,0x161283a71fbba7c12d92e4,0x1100101210001,[.raw 2 0x17dddfd 15 0x1939012b012a320c19090135020304]⟩,⟨2,0x15054601dc6cab534fd0cc,0x100102111000,[.raw 2 0x37df57f 26 0x1390201963601962e062b01260a2132200a153c143c0e02c513]⟩,⟨2,0xbc7a7198a56fb5bfb13ac,0x101101010021,[.raw 2 0x375ddfd 10 0x1380137013306012d02]⟩,⟨2,0x27a3805532a6b275785cb6,0x1011012000011,[.raw 2 0x1d77ff5 29 0x12e0232391e3605350f340a330f310530012b0a230c20041a0c114b19]⟩,⟨2,0x147b6473e6d7fb85da10f4,0x100102111100,[.raw 2 0x37df55f 29 0x32391e3605350f340a330f310530012b0a230c20041a0c114b19012e02]⟩,⟨2,0x8614d7159cfc81bbcedf2,0x1010010101120,[.raw 2 0x1df775f 10 0x12d0201380137013306]⟩,⟨2,0x5abb36814e650adc8623c,0x100101011021,[.raw 2 0x37ddd7d 12 0x13901370133060135020c04]⟩,⟨2,0x2b46eeb446f9650788baa,0x1001010200111,[.raw 2 0x1f77fd5 10 0x1360222040139020a04]⟩,⟨2,0x1604ee8375e10b914d4baa,0x1100101010021,[.raw 2 0x17dddfd 10 0x1320224040135020304]⟩,⟨2,0xe2fa77956c1addfbcce52,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x5474bd7bf8ebf75c6ffa,0x11010020111,[.raw 2 0x3d77fd5 35 0x4b3701af351934192e082b032628210a1f141d1e180a161e0e640301e11b0139020c04]⟩,⟨2,0x128b4cb7b93309d4ed51ae,0x1000120111100,[.raw 2 0x1fdf55f 27 0x46394b360530462d032b018c24021e3a180217200f01e115012f02]⟩,⟨2,0xb95c051f7cd74922a3a1c,0x100120110100,[.raw 2 0x37df5df 31 0x1c83901e1341931092b042a01c8230a1950180a11280e01e115012e020304]⟩,⟨2,0x9f2722efd96f8776a95d6,0x110101001121,[.raw 2 0x35ddf5d 10 0x1330201380137012d06]⟩,⟨2,0x1001545bc14c0f860c6188,0x110120000110,[.raw 2 0x35dffd7 26 0x1340202ac3919370196367d2e062b05280626281a4616029313]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2504.length) := [(0xdd34f8444a8b1ab5db14c,3,40),(0x18abe1824eb07b6eaf030,13,14),(0x33cd04f601f7f860c22c4,13,43),(0x53b4f49508cfd31eb9e306,13,55),(0xa5c36ea0a47ea3b278950,14,14),(0x36903b53657d2bf9f1cbe4,14,31),(0x528da6269519a6f1fe42e8,14,50),(0x51b3a209c01cb4b14e2ac,14,55),(0x12e421a507fd699fc67fc0,16,16),(0x44508d6fddfc68941386c,16,43),(0x54b75fa8546e6d473e7458,16,52),(0x13fdf1d62a6973db1e33c4,17,17),(0x9bb340d4a45870ea4d668,17,19),(0x435b364c52dac7c0a2f68,17,24),(0x1647e7cdebf0084724d56c,17,48),(0x7752a8cd7d9f269b95b43c,17,55),(0xbeb7356957ab2b995f0ce4,17,57),(0xe08ba3418909a28d62458,18,24),(0x2bffb9305699b24cf509c0,18,52),(0x2f5ccadfafbdb548868c1e,18,55),(0x214737f21bd67b340b582c,20,20),(0x88eedd29f8f39fe23ba18,21,29),(0x601b39fb5179f2262567c,21,46),(0x188fb844cc899d1970d8aa,21,53),(0x5634ba3d559077f74006,22,40),(0x730a7d5d8b1f3f695cd54,22,43),(0xdabdec7b4739e65adcb118,22,45),(0x734d5049e7304da8b99d5e,22,46),(0xde72e9421ccb1a682710e,24,48),(0xa4ae17ea5e9e4bbcdbbdc,25,29),(0x1bed95ac31907a04c7a408,27,32),(0x2f3a541c93f9880f703f60,27,45),(0x1027ee33314b1de0d891ee,27,46),(0x2c866e4429bb69f4f005ac,28,31),(0xd8d383ff668f44bcc31bcc,28,57),(0x16c55a8c7cdd5a1230dfc,29,43),(0x22107afdc8039cbb3ec1b8,29,46),(0x3f7f35aacc712d17895fc8,29,54),(0x67d710b830039640a1178,31,32),(0x32f0c5a2cd2f2d6dc93538,31,50),(0x1e214abaea2bafb5d081c0,32,32),(0x34a675f640df2fee92c04,32,43),(0x128e04a51771fdf70e822e,32,52),(0x7043bb5c30545d38d4266,33,43),(0xde72e9421ccb1a682710e,33,51),(0xce28d819712de64ad32ddc,33,52),(0x17729fc5b8ce4320743162,36,38),(0x2b62598052d9738d75c80,38,46),(0x62e1b39185320c537da9b,38,55),(0xb755c32047002ccbbe926,38,57),(0x1c4344f2edcd44db82a51,40,43),(0x481eb50290ffea7c79d63,40,46),(0x766a981a0cb089a27ab67,40,47),(0x55d1071457efc7b1d8678,40,52),(0x3c031b5586b5ed7e36701,40,53),(0x7ffcb4c7ae47c63078a7,41,43),(0x590849d880dafcc36b4f0,41,46),(0xcba8526f18a6f014fe3c7,41,52),(0xdf5267c9b50d255f2b87c,41,54),(0xaabf759f80402c2b989e,42,43),(0x1e7f7ec926e382f222609,42,52),(0xdd25c19757a3c0601563,42,53),(0x3193c5aa6de5f58a1127a,42,56),(0x7b91dc2934e6556d4c608,42,57),(0x3b7df8d01b3884f59896,43,43),(0x9f239b950602de62e5a41,43,45),(0xb2d99bc4fad9755ed0f1c,43,48),(0x1980c7203f63b0182c91f0,43,50)]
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
theorem conclusion : AffineWireTree.Solves t2504 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2504

namespace W113Vega13.C08.N2506
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2506
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2506.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x15628234c317f1180fedc2,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13802012c02]⟩,⟨2,0x625e54adc9f21e5a26bfe,0x1010010001112,[.raw 2 0x1df7f57 11 0x13802192c012b012a1907]⟩,⟨2,0xf098db0d27b8b9332cb2,0x1010010001121,[.raw 2 0x1df7f5d 12 0x1380201350132012c022408]⟩,⟨2,0x4f9a01b5fd943a0fb492,0x10110101120,[.raw 2 0x3dd775f 6 0x12702013202]⟩,⟨2,0x9f8e1fb5200ccb3224fea,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x1b96c1f75230c4da5ca16,0x210110101100,[.raw 2 0x3dd775f 6 0x13102013202]⟩,⟨2,0xb473a4b9a339c2fa638b4,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13202013102]⟩,⟨2,0x266b9c510928ed61855e8,0x110120000110,[.raw 2 0x35dffd7 15 0x134021936192d192c012b0128190b]⟩,⟨2,0x4a6d98cb9e546f8f15f96,0x111011000021,[.raw 2 0x3575ffd 6 0x12f02013002]⟩,⟨2,0x50819b00a5e8a9f4f25fe,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x3ea99ae3c2c455d4923c,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907013202]⟩,⟨2,0x5a6e591c098a38b49646,0x1001021111001,[.raw 2 0x1f7d57d 15 0x1936192d192c012b0128190b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2506.length) := [(0x7d84e2f8421c49ca6e35c,3,38),(0x16e58c5578709bb54151a,13,43),(0x111218af8f0612d4062e46,13,54),(0x1f9f2cab988c703acaec0,14,25),(0xb3a8640299b419ef914a,14,43),(0x1949b4114e5d2ff3064298,14,48),(0x8909b323820fe481778ec,14,50),(0x597a4361b089c9d89d9d6,14,54),(0x2117daa8826cdbeced15c,15,43),(0x17e27957c8cb92e658ff74,15,52),(0xe452af7d696d185aa0a8e,15,56),(0x1975fb07c232f0aa17ecc,17,43),(0xe02383508f931acf71784,17,48),(0x12a42999b6447d12271786,17,50),(0xabd4b87ff4f78eca643b2,17,52),(0x573de7d27b20ce6ec13f2c,18,36),(0xaaf48924f6c33591d916,18,43),(0x102ab17a4ae17bdff9949c,18,45),(0x1362519c8cbfbb65b88f50,20,54),(0xd0a6959496033e726fe,21,53),(0xc56ed805f315c43aab7d8,22,36),(0x17c1c25c978eed054d426e,22,45),(0x5d7287a42171f24e568b8,22,48),(0x58ec39e2152a55dfaacf0,24,24),(0x137d6bc296f73704d6d70,24,32),(0x16f89d9fece20064ee612a,24,45),(0x170b4782741cd0a1b56366,24,46),(0x4375721f3d981cdecc176,24,48),(0x14396181d37e2b38b0c51c,25,34),(0xfcaeb4684ddae8c96e778,25,35),(0xb0d297583e034621ebd4,25,42),(0x31844daea1b8c66f762ae,25,47),(0x2336f2b5a7b89237768a0a,26,46),(0x2dadb8e99a2a23b1eb3ae,26,50),(0x5db0590c3314b6acf8fe8,26,56),(0x136e1c50978979a54f456,27,43),(0xe452af7d696d185aa0a8e,27,45),(0x34e9f30dfd49781599c9bc,27,46),(0x16e148d2438bea0d10e12,28,43),(0x334d39236efe0c9aa438f0,28,46),(0xad95034ebb7fcd2311ec0,29,54),(0x1c3852826b124df798710,30,43),(0x2c289f1ca288f2b8cd1f0e,30,52),(0x188de8b2f88a8e57443cd4,30,55),(0x23a43948f208b0584e41b4,30,56),(0x232baa7569f238cd61931c,31,35),(0x42b08c466867d651ce50,31,43),(0x513172dd49ee59e1c9766,31,46),(0xe5bcf6512dc7b99d8690c,31,55),(0x19ae7ae86079d733d64b0,32,38),(0x602ad09c567548715a32,32,43),(0x81b1c8117f3151d4486aa,32,52),(0x2b97918cc78658a17868b4,32,53),(0x11e784396389714136f3ac,33,52),(0xb35c90c46ea9846d7b6b4,33,56),(0x5450b38e7bbfa2be9a654,35,40),(0x14c26aaf8af08753b9b76,35,42),(0x7aa3e5e2425c22621522,36,40),(0x83cb5c8d64c14bbfa518,36,42),(0xcc7ee1293481da1f1c7c2,38,44),(0x6a36e05cf3a0dd0afa14,38,52),(0x4d1ebeeed328ccbdb62c5,38,54),(0x1484129326ef06f288fa,40,43),(0xe66249ceb099a05aecb7,40,44),(0x469828af25354cb0d8d2,40,47),(0x37151b71c07c264dced18,40,52),(0x3e7e3a54b1aed1fb64cc,40,55),(0x97a4df64d37144465ff,41,52),(0x33776a661bf45a2dd4419,42,44),(0x1035d4f77478bcb37545d,42,45),(0x11690f05dc0fc36bdda00,42,48),(0x531dbff44f0e7587e8943,42,52),(0x3489b33149e0987e4ac,43,43),(0x197b9ae6b0bf42cc8f6c5,43,44),(0x2b45e6ae87d40720fcce,44,46),(0x7d83f9271e4baaa35fee37,44,55),(0x2b8cc0eeb4fbfd2d8c8613,47,55),(0x6b22d1e893eaf2eaaccc,50,50),(0x99526e0e211d26e8c6e48,50,54),(0x1c76fbadd386857c64d,53,54)]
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
theorem conclusion : AffineWireTree.Solves t2506 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2506

namespace W113Vega13.C08.N2507
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2507
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2507.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x6c8903c,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0xe48c111,0x1010010201111,[.raw 2 0x1df7f55 23 0x2932d082b032a281f28160a1528120a1002ac11013802]⟩,⟨2,0xfe1525,0x1101001020011,[.raw 2 0x177dff5 11 0x13202012b192701261907]⟩,⟨2,0x16ab6ff6,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x4146c01,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x9fcda76,0x111011000021,[.raw 2 0x3575ffd 6 0x12f02013002]⟩,⟨2,0xcead21,0x1001021111001,[.raw 2 0x1f7d57d 15 0x1936192d192c012b0128190b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2507.length) := [(0x31453,0,0),(0x629a9,0,1),(0x6286f,0,2),(0x62927,0,3),(0x62667,0,4),(0x62ae7,0,5),(0x62746,0,6),(0x626a9,0,7),(0x628bf,0,8),(0x6284f,0,9),(0x62828,0,10),(0x628c0,0,11),(0x628a0,0,12),(0x3143e,1,1),(0x62636,1,2),(0x62864,1,3),(0x6268e,1,4),(0x62e0a,1,5),(0x629a3,1,6),(0x62582,1,7),(0x626c8,1,8),(0x6299a,1,9),(0x6263d,1,10),(0x627ff,1,11),(0x62b55,1,12),(0x31367,2,2),(0x6283d,2,3),(0x628e8,2,4),(0x62bce,2,5),(0x62a4b,2,6),(0x62784,2,7),(0x6273a,2,8),(0x6292e,2,9),(0x62697,2,10),(0x626f1,2,11),(0x62b0d,2,12),(0x31416,3,3),(0x6291b,3,4),(0x6281d,3,5),(0x62859,3,6),(0x6283c,3,7),(0x6281b,3,8),(0x62857,3,9),(0x62847,3,10),(0x6282c,3,11),(0x1d10159a8,3,12),(0x30b4493,3,17),(0x237083c8,3,18),(0x20160b6b,3,21),(0x16b75161,3,22),(0x46e6db70,3,24),(0x2b4f790,3,42),(0xcc1b4744,3,46),(0x4dd77df,3,48),(0x15940eeab,3,55),(0x2990f124,3,56),(0x3151c,4,4),(0x625c8,4,5),(0x6293b,4,6),(0x62a0e,4,7),(0x62a0e,4,8),(0x6281a,4,9),(0x62891,4,10),(0x6291f,4,11),(0x627ab,4,12),(0x314f0,5,5),(0x62249,5,6),(0x62840,5,7),(0x623f2,5,8),(0x62328,5,9),(0x62bcf,5,10),(0x628cf,5,11),(0x62717,5,12),(0x313e7,6,6),(0x62b73,6,7),(0x62a2d,6,8),(0x627ef,6,9),(0x62a8c,6,10),(0x62a28,6,11),(0x62592,6,12),(0x3140a,7,7),(0x62900,7,8),(0x62c52,7,9),(0x6279d,7,10),(0x6274b,7,11),(0x628d7,7,12),(0x316d4,8,8),(0x62b68,8,9),(0x62783,8,10),(0x62819,8,11),(0x62661,8,12),(0x31302,9,9),(0x62977,9,10),(0x629f9,9,11),(0x626db,9,12),(0x72c01a51,9,45),(0xb7355258,9,54),(0x31380,10,10),(0x6273e,10,11),(0x62b1c,10,12),(0x198d880,10,43),(0x314ac,11,11),(0x628c2,11,12),(0x3137a,12,12),(0x58e7d3b,12,43),(0xafa3e615,12,44),(0xfcbf5fce,12,48),(0x915c2d6b,12,53),(0x4c0fc84,13,43),(0x2ea4736,14,32),(0xa1c3bff2,14,36),(0x7d9988,14,43),(0x1a652830,14,45),(0xeccb095,14,46),(0x122104d,14,50),(0x150e52b7,14,56),(0x11d97f3a,15,54),(0x10f8f31,16,43),(0x12e0ce98,16,46),(0x614804,17,43),(0x67cd68c,17,54),(0x342d159,18,43),(0x3eda9fdf,18,45),(0x3512205c,18,52),(0xc32490,19,43),(0x3a00cd2,20,54),(0x562178,21,43),(0x2c00e4ac,22,36),(0x1d31023,22,43),(0x3f56f9fb,22,45),(0x5c87fe36,22,46),(0x622bad7,24,54),(0xe94f9a,26,55),(0x4ddebc,29,40),(0x1d24a9b,29,46),(0x20e5dd32,29,54),(0x604ff4c,30,55),(0xf94343a,31,46),(0x8c2d10b,33,46),(0xff661a1,33,55),(0x958aafbc,34,52),(0x14af9aa0,34,54),(0x1e8ee5d9,35,52),(0x70be5be6,35,55),(0x961abd9,36,49),(0x3f65d8b4,36,52),(0x1379c41,38,54),(0x2166c9a7,39,55),(0xd2a8a6,40,56),(0x2f0ac3a,43,45),(0x1619ae7,43,46),(0x406ba99,43,51),(0x16161397,45,46),(0x2a3aa0c0,45,50),(0x9bfd6730,45,52),(0x1b1f2208,46,46),(0x3a8e5bb7,46,50),(0x17e48930,46,51),(0xa69e3973,46,52),(0x3282ab21,47,55),(0x2e733cb,48,49),(0x2e75c2ad,48,52),(0x17737d17,49,50),(0x77f50853,50,54),(0x33ac6409,50,55),(0x6ced7f10,52,55),(0x60d9c22d,53,54),(0x1e08a943,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1884f,![40,33,-22,0,-40,27,-16,-12,25,-30,-22,11,8]),(0x28dfbc,![3,-16,8,0,-9,18,-18,12,9,-1,8,-40,-3]),(0xdc2b1,![28,13,-24,0,-27,12,-2,10,33,-40,-24,8,19]),(0x33f635,![5,37,32,0,-8,-36,-40,22,-8,-37,32,14,-27]),(0xb5fc8,![19,3,-3,0,-18,10,-15,-9,40,-22,-3,-27,28]),(0xe7b37,![5,17,13,0,-9,29,-22,-10,-40,-19,13,-2,7])]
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
theorem conclusion : AffineWireTree.Solves t2507 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2507

namespace W113Vega13.C08.N2509
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2509
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2509.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x11a7d2083e85a1b2528e8c,0x210010000111,[.raw 2 0x3df7fd5 8 0x13702012c020c04]⟩,⟨2,0x49dd9a5797c58d43732c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x137020c04012c02]⟩,⟨2,0x39591e39b7100f2d0dbb8,0x110010000121,[.raw 2 0x35f7fdd 10 0x137020130012e012c06]⟩,⟨2,0x52d970645f530e35c609c,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x797a24d88cac196ba58bc,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0xbf50b0e3d61e977ccb90,0x100100111120,[.raw 2 0x37df55f 10 0x1370130012c06012e02]⟩,⟨2,0x921a658d8b5594dccee7c,0x120100111100,[.raw 2 0x37df55f 28 0x4b3605354134032b02211c20021b1c161e110210020f019617012e02]⟩,⟨2,0x3b7511a7acded762691e8,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x12645b894079673c21f44,0x1101001021011,[.raw 2 0x177df75 15 0x1320203041935012b012632241909]⟩,⟨2,0x26e0834827383f4f8116c,0x1011011000021,[.raw 2 0x1d75ffd 10 0x12e0201370130012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2509.length) := [(0x20f12bb80be3d6dac530f0,3,33),(0x13ab677014efe02f1570c,3,38),(0x653cd87ba02bda8f3ce98,3,40),(0x39beeb7f272071227e23c,3,41),(0xbccc92ade94f7e5c3632,13,43),(0x444aa39a228abad4b6720,13,51),(0x8b0c1f9285c4aca4faa70,14,46),(0x1514006d08b5aad739f194,14,52),(0x5b8928406e401d8800a54,15,48),(0xd9b8dae6fd507eec332d0,15,52),(0x1afe20fe9f88f639fb9b0,16,39),(0xea1aae87861ba5d8e564,16,43),(0x1b9606a111645b216d240,16,45),(0x12c784ec9e4ebd31e2c65c,16,48),(0x656578d3d4b65710a2990,16,54),(0x1a959d837b3e311943790,17,29),(0x76333c2c9cfe124b40398,17,32),(0xab8697467076bb3640d9c,17,44),(0xa2b465be8564acca354f8,17,48),(0xf4ace0bfa0a7ee6ba29ec,17,50),(0x38bdb6088478fc5106658,18,46),(0x16e2a2fbb37f0b8c71fa4,18,48),(0x182f825a7079b7dea5498,19,48),(0x2ab4e577be2fc94b35a90,21,24),(0x918323d1aeff0ca5d58f8,21,44),(0xcaee547336d9f5e174478,21,52),(0x2767080af967038f5c320,22,36),(0x20d4f152663fcee786854,22,39),(0xb780e8593bcebf8be4ac8,22,45),(0x119401264bd444cda79140,22,46),(0x794695faf64540d7e90bc,23,53),(0x2bbe3d4961132e8a20768,24,25),(0x3d12a1e8873acb408ec68,24,46),(0x68a57ab9df62d628608,25,27),(0x41a6eb99227e21560fac,25,42),(0x1be78b6095591f3456d2a,25,43),(0x13b838c6eaf65818608584,25,51),(0x3c22bfa7339a4e7a4403c,25,53),(0x742fff479b2ce01b617e8,25,55),(0x1dd1241259733341846,26,43),(0xd69856b291362bfa45cc,26,46),(0xa73433ded1e17069bb154,26,48),(0xcf8bd4ef12461b2df19e4,27,45),(0x79766ff17a2633f3b3dd0,27,46),(0x6164de784387027087d48,28,48),(0x2f24ad33de9cc5919e618,29,31),(0x5b918a08af5572040cbe8,29,48),(0xbc86beb956c7035862914,29,50),(0xad93a030d6d3366be5e8,30,31),(0x4166b52e43ec8b044632,30,43),(0x38732cc28a8971f8caeb8,30,52),(0xf24534d685c3ea5fea37c,30,53),(0x8281c759dfdfb1f6a1cc4,30,55),(0x3a23d242ac715fea5dce8,31,31),(0x7b3bafcc9a3f9de5f68c,31,39),(0x6cb9c340ba6490e7fe710,31,47),(0xefddf0e07adb1fb862200,31,52),(0x23ccd7457a51318b87268,32,32),(0x1569104af8dafa0ea67628,32,44),(0xf65425a3bb2eeff16b3c,32,55),(0x9301c92216b38e4ceb08,33,44),(0x2b1d8d2527c38e81fec68,33,50),(0x1498dde4fad503251b34c,36,40),(0x427e9b9e37c29d6ad6bf8,36,42),(0x11cc2022fd345ba48e55,38,43),(0x1006d5e1c58df74d662b8,38,52),(0x229f5dfe8fee28f1ec930,38,53),(0x27cada3fcdfe5a4e18cf,40,43),(0x1063d7084af90f673db22,40,51),(0xec2af2d6300bd79ef23,41,43),(0x2c8212b45ebd8d76847ca,42,44),(0x334cdfb3cbe2e275c3590,42,46),(0x3439112e4549e335e3fe,42,53),(0x24b6c78ea55ea0339a4bc,42,54),(0x116dd1f02848bb7f5919a,43,44),(0x17b812954db6d9474ff8c,43,47),(0x1adee17706590b92cdbc8,43,52),(0x2fd632a5530d8c96470e8,43,54),(0x154550b7c0a203d6b1789,43,55),(0x73f2d407dbb5dee50e40,45,49),(0x123a39e97db4a6b47bd476,51,54)]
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
theorem conclusion : AffineWireTree.Solves t2509 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2509

namespace W113Vega13.C08.N2510
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2510.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x3060e,0x110210000111,[.raw 2 0x35f7fd5 23 0x2ac34092b042a281f0a1b281628120a1002c511013702]⟩,⟨2,0x32a2f,0x1001201111000,[.raw 2 0x1f7d57f 23 0x1370202ac34092b042a281f0a1b281628120a1002c511]⟩,⟨2,40940,0x1001101211000,[.raw 2 0x1f5dd7f 32 0x137024634053314321931052f032b022a01be232822101f021a08160210781b]⟩,⟨2,0x1ed16,0x101101211000,[.raw 2 0x375dd7f 11 0x12c02192d012b012a1907]⟩,⟨2,18339,0x110010200111,[.raw 2 0x35f7fd5 32 0x4634053314321931052f032b022a01be232822101f021a08160210781b013702]⟩,⟨2,62522,0x1001201110001,[.raw 2 0x1f7d5fd 13 0x1937012b012a19070134020304]⟩,⟨2,32720,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x20235,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x18f1a,0x120100111100,[.raw 2 0x37df55f 28 0x4b3605354134032b02211c20021b1c161e110210020f019617012e02]⟩,⟨2,7721,0x110010020111,[.raw 2 0x35f7fd5 32 0x3db3401af32193102ac2f01af2d1a2b01267820781a320f3c0e04f117013702]⟩,⟨2,40459,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,31697,0x1021011000011,[.raw 2 0x1f75ff5 28 0x12e024b3605354134032b02211c20021b1c161e110210020f019617]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2510.length) := [(24341,0,0),(47893,0,1),(48035,0,2),(48370,0,3),(47748,0,4),(47884,0,5),(48499,0,6),(48182,0,7),(47934,0,8),(47936,0,9),(47354,0,10),(48546,0,11),(47272,0,12),(23955,1,1),(47870,1,2),(47987,1,3),(47879,1,4),(47829,1,5),(47944,1,6),(47897,1,7),(48033,1,8),(47895,1,9),(48127,1,10),(47773,1,11),(48071,1,12),(24010,2,2),(47814,2,3),(47540,2,4),(48224,2,5),(47973,2,6),(48308,2,7),(47942,2,8),(48064,2,9),(47774,2,10),(47842,2,11),(47636,2,12),(24431,3,3),(47695,3,4),(47179,3,5),(48640,3,6),(47745,3,7),(48292,3,8),(47565,3,9),(48072,3,10),(48506,3,11),(0x3297d7,3,12),(0x9e156,3,14),(68476,3,17),(0x6559b2,3,35),(0x9847d2,3,36),(0x1f2134,3,45),(0xbf47a,3,49),(24167,4,4),(47581,4,5),(47754,4,6),(47541,4,7),(48046,4,8),(47917,4,9),(48494,4,10),(47572,4,11),(48463,4,12),(24439,5,5),(47563,5,6),(48617,5,7),(47608,5,8),(48331,5,9),(47378,5,10),(47631,5,11),(47421,5,12),(24267,6,6),(47930,6,7),(48079,6,8),(47690,6,9),(47673,6,10),(48527,6,11),(47532,6,12),(0x1a08f2,6,53),(24263,7,7),(47681,7,8),(48194,7,9),(47171,7,10),(48141,7,11),(47270,7,12),(23987,8,8),(47721,8,9),(47980,8,10),(48205,8,11),(48041,8,12),(24036,9,9),(47635,9,10),(47753,9,11),(47734,9,12),(0x8b33ec,9,35),(24298,10,10),(47804,10,11),(48759,10,12),(24095,11,11),(47497,11,12),(24436,12,12),(30243,13,43),(0x44214,13,52),(41327,14,25),(0x1c87a,14,44),(15348,14,47),(0x94612,14,50),(0x44ea8,14,53),(0x9e83a,14,55),(6674,15,43),(27964,15,52),(39509,16,43),(0x7369a,16,52),(92886,17,50),(0x302a8,17,54),(0xbf77b,17,55),(0x5125e,18,45),(0x78df5,18,52),(15766,19,43),(0xbc480,21,52),(45609,22,35),(35861,22,43),(0xc6a41,22,45),(0x74dc2,22,46),(0x317d7,22,50),(53926,22,52),(27457,24,32),(0x588b2,24,45),(0x2e8ec,24,50),(0x371a2,24,53),(61566,24,54),(27900,25,43),(3721,26,43),(0x45890,26,52),(18991,28,43),(0xa55aa,30,52),(52679,31,43),(0x28726,31,47),(0xd103c,31,52),(7681,32,43),(0x2d139,32,44),(58306,32,50),(5898,33,43),(0xc514e,33,52),(0x7b738,34,35),(87370,34,43),(0x2d96b5,34,45),(4356,35,43),(0x2d3d92,35,51),(0x19ae73,35,52),(0xae1e7,35,54),(0x15ae96,36,53),(13646,38,53),(4608,42,53),(56902,45,48),(0x78fe1,45,50),(95324,45,51),(0x11f359,45,52),(0x321ad,46,46),(0xad3ba,46,51),(0x80c79,46,53),(0x4c289,48,54),(32503,49,50),(0x2211f,49,53),(66428,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(8857,![3,2,-4,0,-3,3,-4,-1,2,-2,-1,3,3]),(604,![30,15,-35,0,-27,29,-40,-8,18,-18,-11,28,34]),(4989,![3,-1,1,0,-2,2,1,3,-1,1,-4,1,-4]),(120,![27,-5,13,0,-23,24,13,31,-6,9,-36,14,-40]),(628,![22,-20,-26,-9,-27,-7,10,21,25,5,30,-40,-4]),(2050,![21,3,-5,40,-6,-33,31,-10,14,-15,5,26,-3])]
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
theorem conclusion : AffineWireTree.Solves t2510 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2510

namespace W113Vega13.C08.N2512
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2512.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x42e8a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13402012c02]⟩,⟨2,0x279a9,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013402]⟩,⟨2,0x1985c,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x25634,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,49372,0x1001010121100,[.raw 2 0x1f7775f 29 0x133020302020614320f2f052e0f2d012b46240820021e101d02103c15]⟩,⟨2,25251,0x1000120111100,[.raw 2 0x1fdf55f 23 0x2d33322d022b6424141f021916181411020f6913012f02]⟩,⟨2,0x2dab4,0x1001020111000,[.raw 2 0x1f7f57f 29 0x13302030419300d2b012a0129012604a624141f781e781b780e04f115]⟩,⟨2,29432,0x110101021111,[.raw 2 0x35ddf55 20 0x12902264c210a1f0a1a0a160a1301a50f013302]⟩,⟨2,14931,0x110121001111,[.raw 2 0x35ddf55 20 0x12902260a214c1f0a1a0a160a1301a50f013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2512.length) := [(10682,0,0),(20288,0,1),(20107,0,2),(21263,0,3),(21258,0,4),(21347,0,5),(21118,0,6),(21238,0,7),(21235,0,8),(21053,0,9),(21111,0,10),(21206,0,11),(21172,0,12),(10726,1,1),(21267,1,2),(0x75cc5,1,3),(20224,1,4),(21241,1,5),(21142,1,6),(21122,1,7),(21224,1,8),(21136,1,9),(21137,1,10),(21178,1,11),(21130,1,12),(10915,2,2),(21065,2,3),(20466,2,4),(20872,2,5),(21186,2,6),(21106,2,7),(20961,2,8),(21205,2,9),(21242,2,10),(21099,2,11),(21179,2,12),(0x2f3be9,3,3),(21168,3,4),(20896,3,5),(20907,3,6),(20890,3,7),(20904,3,8),(20890,3,9),(20885,3,10),(20886,3,11),(20888,3,12),(0x6fb90c,3,35),(0x6b4183,3,36),(79135,3,43),(0x5de52f,3,44),(0x270c1,3,47),(0xb75b8,3,50),(0x109408,3,51),(10649,4,4),(21075,4,5),(21220,4,6),(21258,4,7),(21044,4,8),(21186,4,9),(21213,4,10),(21175,4,11),(21238,4,12),(10525,5,5),(20847,5,6),(20905,5,7),(21005,5,8),(20863,5,9),(20829,5,10),(20925,5,11),(20857,5,12),(10458,6,6),(20852,6,7),(20906,6,8),(20913,6,9),(20917,6,10),(20906,6,11),(20865,6,12),(0xeb587,6,34),(0x6564a,6,47),(0xd126b,6,50),(0x274e32,6,52),(10426,7,7),(20893,7,8),(20894,7,9),(20868,7,10),(20855,7,11),(20868,7,12),(10494,8,8),(20899,8,9),(20873,8,10),(20951,8,11),(20882,8,12),(10468,9,9),(20917,9,10),(20894,9,11),(20921,9,12),(0xc517a,9,46),(10462,10,10),(20893,10,11),(20887,10,12),(15563,10,43),(10450,11,11),(20855,11,12),(0x2a53f,11,31),(10449,12,12),(0x17d908,12,31),(0x3bffd,12,43),(0x3d28c9,12,48),(4179,14,31),(9639,16,48),(0x31695,17,50),(0xc3f89,17,51),(81916,18,31),(0xa7913,18,36),(20178,18,39),(16122,18,44),(0x51c84,18,47),(0x3c467,18,51),(72318,21,51),(0x9b141,22,51),(0x194d1,23,51),(33468,24,32),(0x23970,24,45),(0x32d52,24,50),(27677,25,29),(0x1ca15,25,49),(31988,25,51),(19893,26,32),(697,27,32),(0x51ebc,27,46),(11921,28,43),(0xe628c,29,35),(3793,29,43),(74736,29,46),(44828,31,32),(0x1a7a4,31,35),(0x27be8,31,49),(54378,32,48),(0x5ffa9,32,52),(0xe9815,34,35),(9511,34,43),(0x5e66e,34,45),(0x2f498,34,48),(0x83764,35,36),(64560,35,47),(0x66e9e7,36,44),(0x18a35,39,45),(80,40,43),(10897,42,46),(35693,43,47),(1638,43,49),(51803,43,50),(59213,43,51),(20809,43,52),(0xa4e0e,44,44),(0x1d4a8c,44,50),(0xba7f2,44,51),(0x29550,45,48),(0x188e9f,45,52),(89282,46,47),(0x49f95,46,50),(0x9e667,46,51),(0xbe378,46,52),(92259,48,51),(0xb2c86,48,52),(0x5f4db,50,50),(0xa6f8a,51,51),(0x259de,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(810,![19,13,-40,5,-16,26,-6,3,17,-7,-9,4,-4]),(79624,![1,1,1,-2,-1,2,1,-2,1,4,1,-4,-1]),(65063,![4,0,-1,2,3,-1,-4,-2,-2,-1,2,-3,-1])]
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
theorem conclusion : AffineWireTree.Solves t2512 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2512

namespace W113Vega13.C08.N2513
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t2513
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t2513.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3884d18225354fac5c,0x100102111000,[.raw 2 0x37df57f 8 0x13402012e020204]⟩,⟨2,0x6e03d636c8768ec34a,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12e020204013402]⟩,⟨2,0x52def251389e79cdc6,0x1101001010021,[.raw 2 0x177ddfd 6 0x13202012702]⟩,⟨2,0x213125a921458d0cde,0x111021000011,[.raw 2 0x357dff5 25 0x12f022d34322d022b6424021f021928180211020f120e6915]⟩,⟨2,0x7ecdac4cbd6a3aa198,0x1011010200111,[.raw 2 0x1d77fd5 29 0x1e330530142d022b032a05270a200a1d081a181608140c0e6919013402]⟩,⟨2,0x96dd81dc73b7a11122,0x1000120111100,[.raw 2 0x1fdf55f 25 0x2d34322d022b6424021f021928180211020f120e6915012f02]⟩,⟨2,0x5255a900d4e12e7fc2,0x1001010121100,[.raw 2 0x1f7775f 31 0x13302030202060f340532052e0f2d012b28240220021e101d0210060e2d17]⟩,⟨2,0xa51edd3fc94e8377c,0x100101211000,[.raw 2 0x37ddd7f 29 0x134021e330530142d022b032a05270a200a1d081a181608140c0e6919]⟩,⟨2,0x2592796eda23b9e2d4,0x110101020011,[.raw 2 0x35ddff5 31 0xf340532052e0f2d012b28240220021e101d0210060e2d1701330203020206]⟩,⟨2,0x8093c9bb485c4697b6,0x101101210001,[.raw 2 0x375ddfd 11 0x192c012b012a1907012d02]⟩,⟨2,0x11bd7d5751c1792e74,0x100102111100,[.raw 2 0x37df55f 8 0x134020204012e02]⟩,⟨2,0x750de9abf75f6d9830,0x100101210001,[.raw 2 0x37dddfd 13 0x1934012b012a1907012d020904]⟩,⟨2,0x73645d442ed9deea,0x1010010200111,[.raw 2 0x1df7fd5 11 0x192d012b012a1907012c02]⟩,⟨2,0x19a446e0c06e3a8f4,0x1001020110000,[.raw 2 0x1f7f5ff 20 0x13302012902260a214c1f0a1a0a160a1301a50f]⟩,⟨2,0x231703efcb2e21ea72,0x1001020111000,[.raw 2 0x1f7f57f 29 0x13302030419300d2b012a0129012604a624141f781e781b780e04f115]⟩,⟨2,0x99784775b81c0bace,0x110121000111,[.raw 2 0x35ddfd5 29 0x19300d2b012a0129012604a624141f781e781b780e04f1150133020304]⟩,⟨2,0x78631be76a4f1dc2,0x110101021111,[.raw 2 0x35ddf55 20 0x12902264c210a1f0a1a0a160a1301a50f013302]⟩,⟨2,0x37876ba85ef8a0c128,0x110121001111,[.raw 2 0x35ddf55 20 0x12902260a214c1f0a1a0a160a1301a50f013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t2513.length) := [(0xf15431370a9d76c720,3,24),(0x112078c54252119b54a,3,50),(0x3e57b9631a29280a8c,9,25),(0x2b8489bcdb6396b1ba4,12,24),(0x131ecfe10a02007e524,12,26),(0x265c0e8182a8a9e4034,12,31),(0x6d2051c59019edfdc50,12,48),(0x5d8204ed0f65f44174,14,14),(0x26e0abe274dc3acb4,14,16),(0x4bff303a6af2b0ec7c,14,31),(0x3536f167fe21017ed34,14,36),(0x36be2838e523a3e86,14,46),(0x2a0566e51fbf9193206,14,50),(0x28d53fa7a923c71f58,16,33),(0xeffd7e963441c0058,16,43),(0x170ffa361addf758240,16,45),(0x1e4ae355b80b952828,17,24),(0x3a82e26cdfe7c115514,17,36),(0xda3720cbd5aa17bafa,17,51),(0xf88e8268bc1a08e69a,17,52),(0x4433353a0b8931f350,18,31),(0x3ff188dced739ca02,18,43),(0x22c018a3e7021e06008,18,47),(0x10c9dd10fa1da9f57e2,18,50),(0x285f2e5bd941d6323b8,18,52),(0x173438aa6e893aee6,19,43),(0x1e17acda1fa8a4277c6,20,45),(0xab0ba0503cef50831c,20,48),(0x13124342843eeb7b76,20,50),(0x7b76afae0f40a8d578,22,36),(0x4ea14cf9bf732a9b8,22,43),(0x170ffa361addf758240,22,46),(0x57b011501914b46a68,22,50),(0x1e8b85852687b7821bc,22,51),(0x31225e3352bea45420,23,51),(0x4bb524bae792ba78cc,24,24),(0x39c15692c059b1c2ba,24,46),(0xc8442808f22bfe6dec,24,48),(0x6ecd2e83eeb18ffdb6,24,50),(0xfbd1b6e7e72a8be90c,24,51),(0x15c9e7f076db4f708a6,27,46),(0x502fdc85f45a58b03e,27,52),(0x2bf889115f3d5392a0,29,29),(0xb1bb40021780dccc,29,32),(0x15cfe6ef60fae66e8f4,29,36),(0x5cac11d6ec6f09130,29,42),(0x773e39f2bd523bf32,29,43),(0x160abaceed44e55971a,29,45),(0x19e00da86ee4ea1f7a0,29,46),(0x12cf64e81d9bfd0914c,29,48),(0x27db98be72f209e1d48,29,52),(0x199070df201fed7bc9c,31,49),(0x212331145e196b1722,31,51),(0xff1307f8769cfb8684,32,36),(0x2a73857d3f02ef13c,32,49),(0x91f456b67ea620c16,33,43),(0x290e95655bb78e6044,36,38),(0x1730ed9e33a77e528,38,51),(0x3e737b077c26f6823,40,43),(0xeb36c85270d4e81c,40,50),(0x21eec9cf397217a5,42,42),(0xda8dfa15828ef31f,42,43),(0x381bb1da2ac64b5c,42,47),(0x5f91cd55f6f72076c,42,49),(0x1440cba23d6b0149a,43,43),(0x45c906fa28cb46c8f1,43,45),(0x55529b5195825bb6,43,46),(0xb44f1120d2a0a6bd7,43,48),(0x49a69bbe38a682012b,43,50),(0x9063586ee0e03c66d1,46,47),(0x1f9f203aeb10fabd2f3,46,51),(0x6a20cdb91d8755b16,48,49),(0x16f859900d04caaabc,50,50)]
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
theorem conclusion : AffineWireTree.Solves t2513 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N2513

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve2513 : AffineWireTree.Solves t2513 goal := N2513.conclusion
theorem solve2512 : AffineWireTree.Solves t2512 goal := N2512.conclusion
theorem solve2511 : AffineWireTree.Solves t2511 goal := AffineWireTree.combine t2511 l2511 goal solve2512 solve2513
theorem solve2510 : AffineWireTree.Solves t2510 goal := N2510.conclusion
theorem solve2509 : AffineWireTree.Solves t2509 goal := N2509.conclusion
theorem solve2508 : AffineWireTree.Solves t2508 goal := AffineWireTree.combine t2508 l2508 goal solve2509 solve2510
theorem solve2507 : AffineWireTree.Solves t2507 goal := N2507.conclusion
theorem solve2506 : AffineWireTree.Solves t2506 goal := N2506.conclusion
theorem solve2505 : AffineWireTree.Solves t2505 goal := AffineWireTree.combine t2505 l2505 goal solve2506 solve2507
theorem solve2504 : AffineWireTree.Solves t2504 goal := N2504.conclusion
theorem solve2503 : AffineWireTree.Solves t2503 goal := N2503.conclusion
theorem solve2502 : AffineWireTree.Solves t2502 goal := AffineWireTree.combine t2502 l2502 goal solve2503 solve2504
theorem solve2501 : AffineWireTree.Solves t2501 goal := N2501.conclusion
theorem solve2500 : AffineWireTree.Solves t2500 goal := AffineWireTree.combine t2500 l2500 goal solve2501 solve2502
theorem solve2499 : AffineWireTree.Solves t2499 goal := AffineWireTree.combine t2499 l2499 goal solve2500 solve2505
theorem solve2498 : AffineWireTree.Solves t2498 goal := AffineWireTree.combine t2498 l2498 goal solve2499 solve2508
theorem solve2497 : AffineWireTree.Solves t2497 goal := N2497.conclusion
theorem solve2496 : AffineWireTree.Solves t2496 goal := N2496.conclusion
theorem solve2495 : AffineWireTree.Solves t2495 goal := N2495.conclusion
theorem solve2494 : AffineWireTree.Solves t2494 goal := AffineWireTree.combine t2494 l2494 goal solve2495 solve2496
theorem solve2493 : AffineWireTree.Solves t2493 goal := N2493.conclusion
theorem solve2492 : AffineWireTree.Solves t2492 goal := N2492.conclusion
theorem solve2491 : AffineWireTree.Solves t2491 goal := AffineWireTree.combine t2491 l2491 goal solve2492 solve2493
theorem solve2490 : AffineWireTree.Solves t2490 goal := AffineWireTree.combine t2490 l2490 goal solve2491 solve2494
theorem solve2489 : AffineWireTree.Solves t2489 goal := AffineWireTree.combine t2489 l2489 goal solve2490 solve2497
theorem solve2488 : AffineWireTree.Solves t2488 goal := AffineWireTree.combine t2488 l2488 goal solve2489 solve2498
theorem solve2487 : AffineWireTree.Solves t2487 goal := N2487.conclusion
theorem solve2486 : AffineWireTree.Solves t2486 goal := N2486.conclusion
theorem solve2485 : AffineWireTree.Solves t2485 goal := AffineWireTree.combine t2485 l2485 goal solve2486 solve2487
theorem solve2484 : AffineWireTree.Solves t2484 goal := N2484.conclusion
theorem solve2483 : AffineWireTree.Solves t2483 goal := N2483.conclusion
theorem solve2482 : AffineWireTree.Solves t2482 goal := N2482.conclusion
theorem solve2481 : AffineWireTree.Solves t2481 goal := AffineWireTree.combine t2481 l2481 goal solve2482 solve2483
theorem solve2480 : AffineWireTree.Solves t2480 goal := AffineWireTree.combine t2480 l2480 goal solve2481 solve2484
theorem solve2479 : AffineWireTree.Solves t2479 goal := N2479.conclusion
theorem solve2478 : AffineWireTree.Solves t2478 goal := AffineWireTree.combine t2478 l2478 goal solve2479 solve2480
theorem solve2477 : AffineWireTree.Solves t2477 goal := AffineWireTree.combine t2477 l2477 goal solve2478 solve2485
theorem solve2476 : AffineWireTree.Solves t2476 goal := N2476.conclusion
theorem solve2475 : AffineWireTree.Solves t2475 goal := N2475.conclusion
theorem solve2474 : AffineWireTree.Solves t2474 goal := N2474.conclusion
theorem solve2473 : AffineWireTree.Solves t2473 goal := N2473.conclusion
theorem solve2472 : AffineWireTree.Solves t2472 goal := N2472.conclusion
theorem solve2471 : AffineWireTree.Solves t2471 goal := AffineWireTree.combine t2471 l2471 goal solve2472 solve2473
theorem solve2470 : AffineWireTree.Solves t2470 goal := N2470.conclusion
theorem solve2469 : AffineWireTree.Solves t2469 goal := AffineWireTree.combine t2469 l2469 goal solve2470 solve2471
theorem solve2468 : AffineWireTree.Solves t2468 goal := AffineWireTree.combine t2468 l2468 goal solve2469 solve2474
theorem solve2467 : AffineWireTree.Solves t2467 goal := AffineWireTree.combine t2467 l2467 goal solve2468 solve2475
theorem solve2466 : AffineWireTree.Solves t2466 goal := N2466.conclusion
theorem solve2465 : AffineWireTree.Solves t2465 goal := AffineWireTree.combine t2465 l2465 goal solve2466 solve2467
theorem solve2464 : AffineWireTree.Solves t2464 goal := AffineWireTree.combine t2464 l2464 goal solve2465 solve2476
theorem solve2463 : AffineWireTree.Solves t2463 goal := N2463.conclusion
theorem solve2462 : AffineWireTree.Solves t2462 goal := N2462.conclusion
theorem solve2461 : AffineWireTree.Solves t2461 goal := AffineWireTree.combine t2461 l2461 goal solve2462 solve2463
theorem solve2460 : AffineWireTree.Solves t2460 goal := N2460.conclusion
theorem solve2459 : AffineWireTree.Solves t2459 goal := AffineWireTree.combine t2459 l2459 goal solve2460 solve2461
theorem solve2458 : AffineWireTree.Solves t2458 goal := N2458.conclusion
theorem solve2457 : AffineWireTree.Solves t2457 goal := N2457.conclusion
theorem solve2456 : AffineWireTree.Solves t2456 goal := AffineWireTree.combine t2456 l2456 goal solve2457 solve2458
theorem solve2455 : AffineWireTree.Solves t2455 goal := N2455.conclusion
theorem solve2454 : AffineWireTree.Solves t2454 goal := AffineWireTree.combine t2454 l2454 goal solve2455 solve2456
theorem solve2453 : AffineWireTree.Solves t2453 goal := AffineWireTree.combine t2453 l2453 goal solve2454 solve2459
theorem solve2452 : AffineWireTree.Solves t2452 goal := N2452.conclusion
theorem solve2451 : AffineWireTree.Solves t2451 goal := N2451.conclusion
theorem solve2450 : AffineWireTree.Solves t2450 goal := AffineWireTree.combine t2450 l2450 goal solve2451 solve2452
theorem solve2449 : AffineWireTree.Solves t2449 goal := N2449.conclusion
theorem solve2448 : AffineWireTree.Solves t2448 goal := N2448.conclusion
theorem solve2447 : AffineWireTree.Solves t2447 goal := AffineWireTree.combine t2447 l2447 goal solve2448 solve2449
theorem solve2446 : AffineWireTree.Solves t2446 goal := N2446.conclusion
theorem solve2445 : AffineWireTree.Solves t2445 goal := N2445.conclusion
theorem solve2444 : AffineWireTree.Solves t2444 goal := AffineWireTree.combine t2444 l2444 goal solve2445 solve2446
theorem solve2443 : AffineWireTree.Solves t2443 goal := AffineWireTree.combine t2443 l2443 goal solve2444 solve2447
theorem solve2442 : AffineWireTree.Solves t2442 goal := AffineWireTree.combine t2442 l2442 goal solve2443 solve2450
theorem solve2441 : AffineWireTree.Solves t2441 goal := N2441.conclusion
theorem solve2440 : AffineWireTree.Solves t2440 goal := AffineWireTree.combine t2440 l2440 goal solve2441 solve2442
theorem solve2439 : AffineWireTree.Solves t2439 goal := N2439.conclusion
theorem solve2438 : AffineWireTree.Solves t2438 goal := N2438.conclusion
theorem solve2437 : AffineWireTree.Solves t2437 goal := N2437.conclusion
theorem solve2436 : AffineWireTree.Solves t2436 goal := N2436.conclusion
theorem solve2435 : AffineWireTree.Solves t2435 goal := AffineWireTree.combine t2435 l2435 goal solve2436 solve2437
theorem solve2434 : AffineWireTree.Solves t2434 goal := AffineWireTree.combine t2434 l2434 goal solve2435 solve2438
theorem solve2433 : AffineWireTree.Solves t2433 goal := N2433.conclusion
theorem solve2432 : AffineWireTree.Solves t2432 goal := N2432.conclusion
theorem solve2431 : AffineWireTree.Solves t2431 goal := AffineWireTree.combine t2431 l2431 goal solve2432 solve2433
theorem solve2430 : AffineWireTree.Solves t2430 goal := N2430.conclusion
theorem solve2429 : AffineWireTree.Solves t2429 goal := AffineWireTree.combine t2429 l2429 goal solve2430 solve2431
theorem solve2428 : AffineWireTree.Solves t2428 goal := N2428.conclusion
theorem solve2427 : AffineWireTree.Solves t2427 goal := N2427.conclusion
theorem solve2426 : AffineWireTree.Solves t2426 goal := AffineWireTree.combine t2426 l2426 goal solve2427 solve2428
theorem solve2425 : AffineWireTree.Solves t2425 goal := AffineWireTree.combine t2425 l2425 goal solve2426 solve2429
theorem solve2424 : AffineWireTree.Solves t2424 goal := AffineWireTree.combine t2424 l2424 goal solve2425 solve2434
theorem solve2423 : AffineWireTree.Solves t2423 goal := AffineWireTree.combine t2423 l2423 goal solve2424 solve2439
theorem solve2422 : AffineWireTree.Solves t2422 goal := AffineWireTree.combine t2422 l2422 goal solve2423 solve2440
theorem solve2421 : AffineWireTree.Solves t2421 goal := AffineWireTree.combine t2421 l2421 goal solve2422 solve2453
theorem solve2420 : AffineWireTree.Solves t2420 goal := N2420.conclusion
theorem solve2419 : AffineWireTree.Solves t2419 goal := N2419.conclusion
theorem solve2418 : AffineWireTree.Solves t2418 goal := AffineWireTree.combine t2418 l2418 goal solve2419 solve2420
theorem solve2417 : AffineWireTree.Solves t2417 goal := N2417.conclusion
theorem solve2416 : AffineWireTree.Solves t2416 goal := N2416.conclusion
theorem solve2415 : AffineWireTree.Solves t2415 goal := AffineWireTree.combine t2415 l2415 goal solve2416 solve2417
theorem solve2414 : AffineWireTree.Solves t2414 goal := AffineWireTree.combine t2414 l2414 goal solve2415 solve2418
theorem solve2413 : AffineWireTree.Solves t2413 goal := AffineWireTree.combine t2413 l2413 goal solve2414 solve2421
theorem solve2412 : AffineWireTree.Solves t2412 goal := AffineWireTree.combine t2412 l2412 goal solve2413 solve2464
theorem solve2411 : AffineWireTree.Solves t2411 goal := AffineWireTree.combine t2411 l2411 goal solve2412 solve2477
theorem solve2410 : AffineWireTree.Solves t2410 goal := AffineWireTree.combine t2410 l2410 goal solve2411 solve2488
theorem solve2409 : AffineWireTree.Solves t2409 goal := AffineWireTree.combine t2409 l2409 goal solve2410 solve2511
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
    have v2384 : Valid t2384 x := by
      refine push_valid 38 t2383 ⟨l2383, false⟩ x v2383 ?_
      change 0 ≤ evalLinear l2383 x
      rw [e2383]
      exact hpos 4414 (by decide)
    have e2384 : evalLinear l2384 x = signedMass w 4691 := eval_mask w 4691 l2384 (by decide +kernel)
    have v2408 : Valid t2408 x := by
      refine push_valid 38 t2384 ⟨negLinear l2384, true⟩ x v2384 ?_
      change 0 < evalLinear (negLinear l2384) x
      rw [evalLinear_neg, e2384]
      exact neg_pos.mpr (hneg 4691 (by decide))
    have e2408 : evalLinear l2408 x = signedMass w 6739 := eval_mask w 6739 l2408 (by decide +kernel)
    have v2409 : Valid t2409 x := by
      refine push_valid 38 t2408 ⟨l2408, false⟩ x v2408 ?_
      change 0 ≤ evalLinear l2408 x
      rw [e2408]
      exact hpos 6739 (by decide)
    exact solve2409 x (fun j => hw.nonneg _) (weights_mass w hw) v2409
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := W113Vega13.PhysicalCase.solution
