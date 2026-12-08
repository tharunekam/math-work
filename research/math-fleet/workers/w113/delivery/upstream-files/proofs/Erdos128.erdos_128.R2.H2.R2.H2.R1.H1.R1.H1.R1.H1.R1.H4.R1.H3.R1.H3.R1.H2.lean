import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
def t10833 := AffineClosure.negative t8833 l8833
def l10833 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t10834 := AffineClosure.positive t10833 l10833
def l10834 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1]
def t10835 := AffineClosure.positive t10834 l10834
def l10835 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t11003 := AffineClosure.negative t10835 l10835
def l11003 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t11004 := AffineClosure.positive t11003 l11003
def l11004 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t11005 := AffineClosure.positive t11004 l11004
def l11005 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,-1,-1,1,1,-1]
def t11006 := AffineClosure.positive t11005 l11005
def l11006 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t11007 := AffineClosure.positive t11006 l11006
def t11008 := AffineClosure.negative t11006 l11006
def l11008 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t11009 := AffineClosure.positive t11008 l11008
def t11010 := AffineClosure.negative t11008 l11008
def t11011 := AffineClosure.negative t11005 l11005
def l11011 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t11012 := AffineClosure.positive t11011 l11011
def t11013 := AffineClosure.negative t11011 l11011
def l11013 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t11014 := AffineClosure.positive t11013 l11013
def t11015 := AffineClosure.negative t11013 l11013
def l11015 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,-1,1,1,-1]
def t11016 := AffineClosure.positive t11015 l11015
def t11017 := AffineClosure.negative t11015 l11015
def l11017 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11018 := AffineClosure.positive t11017 l11017
def t11019 := AffineClosure.negative t11017 l11017
def t11020 := AffineClosure.negative t11004 l11004
def l11020 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11021 := AffineClosure.positive t11020 l11020
def t11022 := AffineClosure.negative t11020 l11020
def t11023 := AffineClosure.negative t11003 l11003
def l11023 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t11024 := AffineClosure.positive t11023 l11023
def l11024 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t11025 := AffineClosure.positive t11024 l11024
def l11025 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11026 := AffineClosure.positive t11025 l11025
def t11027 := AffineClosure.negative t11025 l11025
def t11028 := AffineClosure.negative t11024 l11024
def t11029 := AffineClosure.negative t11023 l11023
def l11029 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t11030 := AffineClosure.positive t11029 l11029
def l11030 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11031 := AffineClosure.positive t11030 l11030
def l11031 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t11032 := AffineClosure.positive t11031 l11031
def l11032 : Linear 13 := ![-1,-1,1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t11033 := AffineClosure.positive t11032 l11032
def l11033 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t11034 := AffineClosure.positive t11033 l11033
def t11035 := AffineClosure.negative t11033 l11033
def t11036 := AffineClosure.negative t11032 l11032
def t11037 := AffineClosure.negative t11031 l11031
def l11037 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t11038 := AffineClosure.positive t11037 l11037
def l11038 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11039 := AffineClosure.positive t11038 l11038
def t11040 := AffineClosure.negative t11038 l11038
def t11041 := AffineClosure.negative t11037 l11037
def t11042 := AffineClosure.negative t11030 l11030
def l11042 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t11043 := AffineClosure.positive t11042 l11042
def l11043 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t11044 := AffineClosure.positive t11043 l11043
def l11044 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t11045 := AffineClosure.positive t11044 l11044
def l11045 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11046 := AffineClosure.positive t11045 l11045
def t11047 := AffineClosure.negative t11045 l11045
def t11048 := AffineClosure.negative t11044 l11044
def l11048 : Linear 13 := ![-1,1,-1,1,1,-1,-1,1,1,-1,1,1,-1]
def t11049 := AffineClosure.positive t11048 l11048
def t11050 := AffineClosure.negative t11048 l11048
def t11051 := AffineClosure.negative t11043 l11043
def l11051 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t11052 := AffineClosure.positive t11051 l11051
def t11053 := AffineClosure.negative t11051 l11051
def t11054 := AffineClosure.negative t11042 l11042
def t11055 := AffineClosure.negative t11029 l11029
def l11055 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t11056 := AffineClosure.positive t11055 l11055
def l11056 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t11057 := AffineClosure.positive t11056 l11056
def l11057 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t11058 := AffineClosure.positive t11057 l11057
def l11058 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11059 := AffineClosure.positive t11058 l11058
def t11060 := AffineClosure.negative t11058 l11058
def t11061 := AffineClosure.negative t11057 l11057
def t11062 := AffineClosure.negative t11056 l11056
def t11063 := AffineClosure.negative t11055 l11055
def l11063 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t11064 := AffineClosure.positive t11063 l11063
def l11064 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11065 := AffineClosure.positive t11064 l11064
def t11066 := AffineClosure.negative t11064 l11064
def t11067 := AffineClosure.negative t11063 l11063
end W113Vega13.C00

namespace W113Vega13.C00.N11007
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11007
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11007.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xf16980432b2c9e4,0x10101000120,[.raw 2 0x3dddfdf 12 0x12f02013102220207020308]⟩,⟨2,0xe0aac9348e89ff4,0x110001000211,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x164cf19a10f73b0,0x2101001010011,[.raw 2 0x377ddf5 38 0x1310202c53402f733323001c82f022a1328042701c824322304d822141f01aa183c1703db1b]⟩,⟨2,0x35de87d0c88b83c,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x2ebc27d61eb05e8,0x1020010001110,[.raw 2 0x1ff7f57 25 0x134026433012a0229022832220a20141d1e1c0a1928187d15]⟩,⟨2,0x400b08f2bcdb274,0x2010010001110,[.raw 2 0x3df7f57 27 0x1340264333231322d012a0428322464220a1d141932181e127d17]⟩,⟨2,0xb1d627a896d734,0x1101010111021,[.raw 2 0x177757d 12 0x13102220207020308012f02]⟩,⟨2,0x308451f31940afc,0x1101010110021,[.raw 2 0x17775fd 12 0x1310222020706012f020304]⟩,⟨2,0xe9df37737d57d4,0x1101000111021,[.raw 2 0x177f57d 12 0x1310222020306012f020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11007.length) := [(0x48da3448e16fbae,3,40),(0x85f749c7950e280,3,50),(0xff9a000bb2c8a98,7,28),(0x185820bea451614,7,39),(0x98a3d106228bcf0,11,24),(0x209722bdbe182620,11,25),(0x20570394e4c5afc8,11,26),(0x517af95d06e789d8,11,32),(0xf7552a3091713c0,13,35),(0x6856f99e1e96094,13,52),(0x6359ac16071d598,14,29),(0x7f024e3b02c9b64,14,52),(0x19d8c12082812d0,15,29),(0x6fd4f6f2e9d1818,15,34),(0xbec508726212cbc,15,52),(0x2692f921fc62fcc,16,51),(0x9a82a98dde78f7c,17,52),(0x13745a8ed8f7c80,19,29),(0x4e5c99bfbdb588,21,29),(0x1f5f39a935015798,21,34),(0x3faf927eb358648,22,29),(0x29d3a34b7798a18,22,34),(0x175c6c1b5965230,22,52),(0x29d261e34570f4,23,40),(0x6f00c7dc38d0790,24,24),(0x63f32e25900c7c0,24,29),(0x777cd318a34aa640,24,34),(0x48a0216f6c5ea2,24,40),(0xd676d187f71e8b8,24,44),(0x141275bc3e352604,24,45),(0xe0c95f97ae705f8,24,50),(0x5b12533e2eb5860,25,25),(0x2d8a25011bd55b30,25,35),(0x27375080ede3c98,25,36),(0xfb3a6d748f7b82,25,40),(0x855c8c5533c2f78,25,44),(0xd29745416e2f4cc,25,45),(0x60e0c26b05a24a8,25,51),(0xa917f1dbbd20de0,26,29),(0xe3cad6c0b601570,26,35),(0x350c2fbb327f0144,26,52),(0x1cfbd75e7167c2c,27,47),(0x2bb0bcf846c468c8,28,35),(0x2b02409eff0d988,29,29),(0x6758bfc9a1666f8,29,33),(0xc47c319633d024,29,38),(0x9cf6d796d6569e,29,40),(0x230c1a9dbabae8,29,41),(0x35f4d9bd030920,29,42),(0x3ae64b1cb3e1370,30,35),(0x110b2879db88880,31,40),(0x7b2299d9f7324c0,31,47),(0xc8e2c159f08fc70,31,50),(0x2a89fc1a48026940,31,51),(0x286c5a18f6050f70,32,34),(0x698381ddde5912,32,40),(0xd81086e6fed868,32,44),(0x141e2bbb7f63f798,33,34),(0x3970b74e420612,33,40),(0x46604fcbe7edb850,34,46),(0x12e886fe85278570,34,47),(0x3a93c821d605597c,34,50),(0x7f26c90dd5ed5934,34,51),(0x51e54b5ce1b49c0c,35,44),(0x27a43b8690198e6c,35,49),(0xe6d950871aea30,36,40),(0x1ccedd12cdbf9714,36,47),(0x2c2840475ef28264,36,51),(0xea25d86b1504ce,38,52),(0x7ed8f7ffe96fe8,39,47),(0x11c10a04c5194c8,39,52),(0x1f8cdd69e9e7b94,40,44),(0x32eac014fe9f4cf,40,47),(0x25186a3377ab809,40,52),(0x3bfa7431de20c,41,51),(0x466d4d5355e174,42,52),(0x799735fccc0ca20,44,46),(0x28be20d5f629ff94,44,47),(0x21c2951417d1d04,44,50),(0x35d56f8c087d71b6,44,51),(0x572e454bca9d5856,47,47),(0x37f0ae76b60ffc0e,49,51)]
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
theorem conclusion : AffineWireTree.Solves t11007 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11007

namespace W113Vega13.C00.N11009
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11009
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11009.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4c0cb46c0bc4bc4867f4,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d02013502220207020308]⟩,⟨2,0x12e2713efaaaee4e91a0,0x1001001010021,[.raw 2 0x1f7ddfd 12 0x13502012d02220207020308]⟩,⟨2,0x1159155580f8d4cd34d0,0x1001010111021,[.raw 2 0x1f7757d 12 0x13502220207020308012d02]⟩,⟨2,0x31599fefa9e262648760,0x1001010110021,[.raw 2 0x1f775fd 12 0x1350222020706012d020304]⟩,⟨2,0x2db0b6bf0c742f72dc7a,0x110001000211,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x22f5f178d12b24e31f9a,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x7ca71af4625b16432e,0x110110101120,[.raw 2 0x35d775f 12 0x12d02220207020308013502]⟩,⟨2,0x135e8e4361d2f2c581e4,0x1100200111100,[.raw 2 0x17ff55f 12 0x130020134012f012c020708]⟩,⟨2,0x19426659a88a5bf1bfd6,0x1100210111100,[.raw 2 0x17f755f 12 0x1300207040134012f012c06]⟩,⟨2,0x26214232e03c8cef5e06,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0x6c15dd72f8fd26af6ec,0x1010010201110,[.raw 2 0x1df7f57 12 0x13202240223020308013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11009.length) := [(0x13bc9ff52afa77d4fdbc,3,39),(0x53af12613e5fe2a4532,3,40),(0x2bbd3aaccc34a918f658,4,15),(0x2bbd3be21a2cf8272fe5a,4,53),(0xd7b333b5e9cfddd5438,7,39),(0x3679c9d6173cbc6edccc,7,40),(0x845f380b77c6eb6baea8,11,17),(0x9fae6be0298bf74fe808,11,24),(0x13e6cd128831b234d7404,11,31),(0x31d7d1660183e2ac5fa,11,38),(0xa4909af0530e3537198,11,39),(0xb654a069bb8972f9a1b0,13,34),(0x84fa9f952622c112104c,13,44),(0xf57cf66a591dd8ebab4,13,53),(0x1425550539a9898beb36c,15,34),(0x453bff7c2818408d7570,15,48),(0xbc2ba1aaa6fdbcf377e,15,51),(0xa26c44265a274b547ee6,15,53),(0x715e1776364fbb6180c,16,24),(0x61f1ff64e39610dd0a8,16,50),(0x632ad31e3e9c84c8aefe,16,51),(0x144563cf6f2f4bb6a168,18,29),(0x5e85d77db60f4ac45010,21,34),(0xaafe4b523fd8dd118180,22,44),(0x3d0a61ce31a60c5eb0a4,22,51),(0x642c96ffe0fcba4dea8,24,24),(0x21e57bd9ecd74c513ffc0,24,34),(0x562ca678337f82b98e2,24,39),(0x32f840442e8bc7e4a54,24,41),(0x2a5c39dc618cb31c43a,24,42),(0xe2562c114ada1c26b62,24,45),(0xdfa7d60808a1aebecd0,24,50),(0x15bf6fe16fc7b41f80bc,25,29),(0x17c0c8c431e1e96e820c,25,32),(0x3374fd15e3d221647d824,25,35),(0x44b13b66a7250e2e6c6,25,40),(0xe8192d6a34c599e5879c,25,44),(0x5cab67112c5a23a830c0,25,47),(0x45d55c0167a43d40e2c,26,34),(0x1db844f42ccdfbdb7e1e,26,44),(0x5d7d8689ebbca3c126b8,27,47),(0xcb6c485e5f42d1db216,27,52),(0x13318ad18b3b9ad2a47c,28,29),(0x5c39700318f42ac796ac,28,35),(0x26d42780e089427cb27c,29,35),(0x25251aa9d189acca00,29,38),(0x137e3a544266f3648ac,29,39),(0x19dbf5eaae191fbb42,29,40),(0xe2268376552b194a60,29,42),(0x792d94565f8dd86fac82,29,51),(0x5d36280349b118da85e6,29,52),(0x18059c88cd01b9d39184,30,44),(0x589b1af843b751b3e54a,30,47),(0x3489b177b95b741de028,31,44),(0x6d493fec7c147095c34,31,46),(0x2966f4a97820415a4b3e,31,50),(0x5f25ccd4c1aea89a37ee,31,51),(0x78d22e67309729f6ebb4,32,34),(0x5887e073933763bd2b28,32,35),(0x75710715f75ac2f49f8,32,36),(0xe34d3a3fcb599cb638a,32,40),(0x10d5d5cda5e92b2ee1510,32,44),(0x223d49e0c2e840307b2,32,53),(0x407e5aaa6b68d6ca3500,33,34),(0xb816efee1c66c55a8c,33,35),(0xd53f48f60d199fe57bc,34,38),(0xdb2f18f1363c2bf007b4,34,46),(0x1e94f79578d65d360c0a8,35,47),(0xb1a0dd7451f8ca9e2f0,36,40),(0x34fbe4b59460ded00ae,38,44),(0x5c17a6167ad7777fcc,39,50),(0xa1640b66b08be5a587c,40,44),(0xbf8938bde23d4bedab2,40,46),(0x16a8ed0afe33ed2cfb1f,40,47),(0xb63c9e240b07fdc41ab,40,53),(0x740c4e1da15f721356,41,51),(0x5f032310c787a5ba083,42,46),(0x25d625d9b266b294c9d,42,51),(0x515ba9934e785541eb2c,44,46),(0x19520588806bf260dd2c4,47,47),(0xe10a804d5369a90d7120,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11009 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11009

namespace W113Vega13.C00.N11010
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11010
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11010.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1e479,0x10201000110,[.raw 2 0x3dfdfd7 12 0x12f0201340130012c020708]⟩,⟨2,0x41e3e,0x10101000120,[.raw 2 0x3dddfdf 12 0x12f02013102220207020308]⟩,⟨2,54614,0x210110101100,[.raw 2 0x3dd775f 6 0x13502013102]⟩,⟨2,0x23c97,0x110110201100,[.raw 2 0x35d7f5f 27 0x135020a330a310a300f2f0a2c0a230a22041c0a19041802121917]⟩,⟨2,99989,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13102013502]⟩,⟨2,0x1e372,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0x2c396,0x110001000211,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11010.length) := [(3058,0,0),(5754,0,1),(6689,0,2),(5233,0,3),(6421,0,4),(4563,0,5),(4250,0,6),(5146,0,7),(6181,0,8),(5422,0,9),(5284,0,10),(5727,0,11),(6720,0,12),(0xe2a38,0,51),(2823,1,1),(5726,1,2),(5608,1,3),(5605,1,4),(5574,1,5),(5554,1,6),(5545,1,7),(5749,1,8),(5674,1,9),(5614,1,10),(5661,1,11),(5781,1,12),(2834,2,2),(5744,2,3),(5433,2,4),(5520,2,5),(5331,2,6),(4497,2,7),(6290,2,8),(5258,2,9),(4873,2,10),(5323,2,11),(6383,2,12),(0x4e2a1,3,3),(5841,3,4),(5613,3,5),(5733,3,6),(6195,3,7),(5445,3,8),(5840,3,9),(6083,3,10),(0x1c64b,3,11),(5371,3,12),(0x73d58,3,32),(0x4f8707,3,35),(0x238e6d,3,49),(0x1f8af1,3,50),(2588,4,4),(5850,4,5),(5728,4,6),(4827,4,7),(6066,4,8),(5423,4,9),(5062,4,10),(5325,4,11),(6081,4,12),(0xf92af,4,24),(44325,4,35),(0x2fd4f,4,46),(0xaa4ae,4,50),(0x20a00b,4,51),(2959,5,5),(6193,5,6),(6956,5,7),(5003,5,8),(6128,5,9),(6593,5,10),(6087,5,11),(4739,5,12),(3248,6,6),(7267,6,7),(4801,6,8),(6267,6,9),(6788,6,10),(6115,6,11),(4416,6,12),(0x294e5,6,29),(3163,7,7),(5032,7,8),(6002,7,9),(6100,7,10),(5568,7,11),(4502,7,12),(0xaa59c,7,32),(0x180c37,7,44),(0x1bb6ab,7,47),(0xe48eb,7,51),(3063,8,8),(5356,8,9),(5254,8,10),(5597,8,11),(6430,8,12),(2921,9,9),(5865,9,10),(5620,9,11),(5228,9,12),(2973,10,10),(5581,10,11),(4832,10,12),(0x62260,10,44),(2754,11,11),(5454,11,12),(84988,11,24),(0x328af8,11,51),(3484,12,12),(0x22b06,13,34),(0x22b6b,15,34),(0x4d6e0,15,44),(35706,15,51),(0x2508e,18,29),(0x18b35,21,29),(0x3969f,21,44),(96535,23,29),(0x41ed9,23,44),(0x2e478d,24,34),(0x7b418,24,36),(0x5e394,24,45),(0x670ec,24,48),(0x255d7,24,53),(47047,25,29),(68325,25,32),(0xb4fde,25,35),(89307,25,47),(54548,26,29),(0x42f37,27,44),(44305,27,47),(59104,28,36),(0x3a3fa,29,32),(0x2d3eb,29,35),(10285,29,38),(6599,29,40),(0x30430,29,48),(0x63a1b,29,51),(0x36720,30,44),(0x2aaca,31,32),(0xb95cd,31,34),(0x34b1c,31,47),(0x876ea,31,51),(0xb0aa3,32,36),(0x2394a,32,44),(84814,32,49),(0xc051a,32,53),(0x6d401,33,44),(0x1bd9e8,34,36),(0x31b06,34,44),(0x1d0ec6,34,45),(60744,34,48),(0xf71c3,34,50),(0x5376e7,34,51),(0x346725,35,35),(0x37c012,35,36),(0x1bea5,36,40),(0x1886d6,36,47),(0x9340c,36,48),(0x1d6bf,36,50),(0xf16da,36,51),(13434,41,44),(37287,41,51),(0x97ef5,44,46),(0xe3732,44,47),(0x48665,45,47),(0x1eb8b0,47,47),(0x1434f3,47,49),(0x101788,47,52),(0xebc4c,48,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(376,![28,-7,-30,15,-40,28,26,-31,12,-6,-22,-16,2]),(285,![32,3,24,-9,12,-29,-40,-37,25,-15,-26,-6,40]),(1448,![10,-8,-10,-13,0,13,13,40,2,-11,13,-8,-21]),(418,![26,21,-33,30,-13,37,40,-31,-5,-16,-29,-31,-7])]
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
theorem conclusion : AffineWireTree.Solves t11010 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11010

namespace W113Vega13.C00.N11012
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11012
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11012.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2e6aa2032f05f504,0x110201000110,[.raw 2 0x35fdfd7 8 0x12d020133020004]⟩,⟨2,0x20fdb0c485a39598,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013302]⟩,⟨2,0x2ac2a0e88a4e86c,0x110012000110,[.raw 2 0x35f7fd7 19 0x13402052f052c02200219021804120a000a0f]⟩,⟨2,0x9db78aea5b40138,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0xdee9e31627eda72,0x1001210111001,[.raw 2 0x1f7757d 8 0x133020004012d02]⟩,⟨2,0x3fb1d5381d66b42,0x1001210111000,[.raw 2 0x1f7757f 8 0x13302012d020004]⟩,⟨2,0x165d493fa228e33a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0x25af67badea587c,0x1101010111020,[.raw 2 0x177757f 16 0x13401330131022202030a012f020004]⟩,⟨2,0xc161416ec6b5806,0x10110101120,[.raw 2 0x3dd775f 23 0x5340f330f2f052c0a231e220220061f021a1413013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11012.length) := [(0x112d93e87f66f8fc,0,40),(0x192a6a3dbc0edc0d6,0,51),(0xe696d43966ae4cf4,3,32),(0x2a5da8a1fea559f30,3,45),(0x13a151f179851efae,3,47),(0x25a245dd90a5282,4,40),(0x8f075b4788fa1d80,4,50),(0x5bfb6195245a17d0,11,33),(0x9f4f99179c23058,14,29),(0x3407d80f25f47700,14,34),(0x482c1f2e8e6fb8,14,36),(0x27baff5c1d5053a6,16,52),(0xa2f0a4aee4cf7f0,17,29),(0x4d898db1824bc358,17,34),(0x5ba6886b86b70da0,18,35),(0x19a20d9b8ca6d844,18,36),(0x280df448f0653bf6,21,44),(0x3f00b7aa8dcec050,22,34),(0xd10c44a49bb8ec2,22,44),(0x57a36cf2425422ce,22,52),(0x50fda9207b92814,23,29),(0x43363cc99bfc4e,23,40),(0x4c2f0697d095139a,23,44),(0x1591f011214e50e8,24,24),(0x1ba540c2387780d8,24,29),(0x6d91dda409c59a24,24,34),(0x1cffc003cdaed01e,24,48),(0x2b19a8e57f093ec,24,50),(0x43b2eb3edb15fa0,25,29),(0x21b40aca4fbecaf4,25,32),(0xbb14efccbec8c5f8,25,35),(0x262b23ae4e1ad3a,25,40),(0x57779cc4ac3a4cce,25,44),(0x443246d2cd526e,25,46),(0x38514e52a2e32d4,25,47),(0x892992ead8bf3c4,26,29),(0x17a346187af9bd3c,26,34),(0x256c27ff7d08f620,26,44),(0x172afd5e98f66360,26,48),(0x55849e5f5c8c50d0,27,34),(0x18739acdc2a96dc8,28,29),(0x7facfa665847b7c0,28,36),(0x12d1728a6aa9bce4,29,32),(0x7c714ace86eab748,29,35),(0x5ff8062b8411a0f4,29,46),(0x8a29aa02aebd23c4,29,47),(0x1da2823ea25b156c,29,49),(0x792c1a2374c23718,30,35),(0x198c6df3c5670b48,31,35),(0xef493697ae7cf46,31,49),(0xbb857256f5c1890,32,36),(0x254bcb21c816414,32,40),(0x2370252de9cd56ac,32,44),(0xd7fa829f9fab1be,32,51),(0x5c213eb44d59f8e,32,52),(0xc7794db212643dec,33,34),(0x864653ecbf7716,33,40),(0x6d6cd4c75c498860,33,44),(0x2246598e495d144,33,45),(0x186ff442c29fe274,33,46),(0x4adaa1bcdb0753fa,33,48),(0x1c288e6a0d0b22a6,33,49),(0x414ec2e0ac9d0ece,33,52),(0x1bd5a555dd2c0f0be,34,48),(0xf162b3be400fdb0e,34,50),(0xb7ac568d4a93e8,35,40),(0x1ef10a6f6b7b3498e,35,47),(0x914772fb0fccc7d8,35,52),(0x60e47e17c9b8f714,36,46),(0x1fa83ae1831a42762,36,47),(0x6284a2264f10fc8,38,44),(0xbbdb7afbc195d6,39,52),(0xd6d6ecadff24f,40,40),(0x48392f7ca80c5af,40,44),(0x5caad57f001a2505,44,44),(0xa0919575a6242f50,45,52),(0xa485e7bcc1be7892,47,47),(0xaf434ddb4fc3e5bd,47,49),(0x9efbee698f172163,47,51),(0x2fad95c7160e3224,47,52),(0x6c5b179edb6b78e,48,48),(0xb54589d8112bbd5d,49,49),(0x753fbd149f919576,49,52)]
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
theorem conclusion : AffineWireTree.Solves t11012 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11012

namespace W113Vega13.C00.N11014
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11014
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11014.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x63f9b,0x110201000110,[.raw 2 0x35fdfd7 8 0x12d020134020704]⟩,⟨2,91488,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013302]⟩,⟨2,51853,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013402]⟩,⟨2,0x2c42d,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0x28f0b,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,65780,0x1001210111001,[.raw 2 0x1f7757d 8 0x134020704012d02]⟩,⟨2,32396,0x10110101120,[.raw 2 0x3dd775f 23 0x53505330a2f052c1e220220041f021902180f13013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11014.length) := [(4555,0,0),(9197,0,1),(8834,0,2),(9146,0,3),(8937,0,4),(9166,0,5),(9287,0,6),(8772,0,7),(8825,0,8),(8935,0,9),(8839,0,10),(9024,0,11),(9160,0,12),(29873,0,40),(4221,1,1),(8581,1,2),(9117,1,3),(9220,1,4),(9252,1,5),(9954,1,6),(9151,1,7),(8695,1,8),(8768,1,9),(9236,1,10),(8437,1,11),(9255,1,12),(0xa9c21,1,47),(4737,2,2),(8889,2,3),(9281,2,4),(8814,2,5),(8440,2,6),(9717,2,7),(9492,2,8),(9253,2,9),(9458,2,10),(9059,2,11),(8821,2,12),(0xb2111d,2,34),(4475,3,3),(8991,3,4),(9067,3,5),(9399,3,6),(8864,3,7),(8907,3,8),(8965,3,9),(9038,3,10),(8895,3,11),(9070,3,12),(0x116d75,3,47),(0x5cd98,3,50),(4540,4,4),(8840,4,5),(8455,4,6),(9071,4,7),(9324,4,8),(9250,4,9),(9048,4,10),(9387,4,11),(8837,4,12),(4620,5,5),(9595,5,6),(8663,5,7),(8689,5,8),(8829,5,9),(8824,5,10),(8839,5,11),(9220,5,12),(4953,6,6),(7809,6,7),(8213,6,8),(8601,6,9),(8144,6,10),(9113,6,11),(9499,6,12),(4751,7,7),(9695,7,8),(9437,7,9),(9206,7,10),(9612,7,11),(8692,7,12),(0x16948f,7,46),(4796,8,8),(9351,8,9),(9438,8,10),(9202,8,11),(8728,8,12),(4607,9,9),(9290,9,10),(9114,9,11),(8875,9,12),(4494,10,10),(9509,10,11),(8854,10,12),(4388,11,11),(8914,11,12),(0xbd532,11,26),(0x143ef3,11,33),(4597,12,12),(0x1f3aa,12,53),(0x1ab59,13,44),(53679,14,29),(86142,14,53),(59552,16,29),(41624,18,29),(0x3c0d3,18,35),(65451,22,53),(0x29c28,23,44),(57097,24,34),(0x5e1a2,24,44),(0x36d3c,25,29),(0x31eba,25,32),(0x19584d,25,35),(14662,25,40),(0xe35cf,25,44),(95900,25,46),(0x649bf,25,47),(70701,26,50),(5126,28,40),(70198,28,53),(0x5816f,29,32),(0x43d35,29,35),(420,29,40),(4369,29,42),(0x473d0,29,46),(0x66f78,29,47),(62402,29,48),(83617,29,49),(0x22e34,29,53),(38574,30,47),(0x24620,31,32),(0x2d650,31,34),(2952,31,40),(77049,31,50),(0xe5816,32,36),(0x11d910,32,44),(21560,32,47),(0x314c5,32,51),(75941,32,52),(0x248ca,32,53),(0x31ede,33,34),(0x4734e,33,44),(0x267e5,33,45),(0x8e616,34,46),(0x2d8ca6,34,48),(0xee371,34,49),(0x1d87a3,34,50),(0x2715b9,35,35),(0x2ee807,35,36),(0x1e240,35,40),(0x5042f7,35,47),(0x7f60f,35,49),(0x2aefa,35,52),(0x3c9a58,35,53),(31186,36,40),(0x22f17,36,46),(0x175e2f,36,47),(48994,40,52),(0x123f75,43,44),(0xf8b5b,44,44),(0x20b118,44,46),(0xa1c17,44,47),(0x4c3f9,44,53),(0x195b6a,45,53),(92429,46,51),(0x10c333,47,47),(0x119da3,47,49),(0x83f94,47,53),(0x14b246,48,53),(0xe7fe2,49,49),(0xb9dd8,49,53),(43990,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(651,![5,-40,-12,-7,19,-3,32,25,-2,-4,26,-30,0]),(147,![10,14,-23,8,-12,17,40,-30,-27,-15,-18,-11,15]),(78791,![2,0,1,-2,2,-3,0,0,1,-1,-3,-1,4])]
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
theorem conclusion : AffineWireTree.Solves t11014 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11014

namespace W113Vega13.C00.N11016
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11016
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11016.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4b8a5a590fb0979c,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d0205360535052c0a22021f0418021702120f11]⟩,⟨2,0x30bd6c6aecf784dc,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013302]⟩,⟨2,0xcf6dfa708594ed0,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013402]⟩,⟨2,0x171867c4d5805938,0x1001210111001,[.raw 2 0x1f7757d 21 0x5360535052c0a22021f0418021702120f11012d02]⟩,⟨2,0x47889847bb4462c,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x3834be2126194830,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0x260e43540d4e439c,0x1101010110021,[.raw 2 0x17775fd 14 0x1330131012e022208012f020304]⟩,⟨2,0x7647dcb53fa0a04,0x10110101120,[.raw 2 0x3dd775f 25 0x53605330f2f052c0a231e22041f021e04180a031415013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11016.length) := [(0x40258e644aee4d58,3,32),(0x27d1fe3988ae17bc,3,48),(0xb6a707a5b4930318,11,26),(0xc6e6902cf7471898,11,33),(0x2adc038c9b6eec72,13,44),(0x1d14e50760353a94,13,54),(0x301ba4a022647a50,14,34),(0x13be88ee7f435a8a,14,44),(0x42cd7893e3115f44,14,54),(0x126e337a0f4e646a,15,44),(0x26f6bd02c4676fc8,17,34),(0x1baf42872c2c51c0,18,29),(0x4b111deda2365948,18,35),(0xb1edb9d8c4e1de8,21,29),(0x4083571695cdb272,21,44),(0x7cc57dda9aca118,21,54),(0x4c233406d1c03e08,22,54),(0x4d775e7cd30ffa2,23,40),(0x875691a238d1aec6,23,44),(0x3b2425b36eb3424,23,53),(0xbf9003e0a618168,24,24),(0xb137dc3bc22537d0,24,34),(0x22c7bc30813e7b34,24,50),(0x250a1d2a8f255688,24,51),(0x125696785cfbbb830,24,53),(0x11c94077c57c50cc,25,29),(0x195a38437aedd1ae0,25,35),(0x2745c578ecc8716,25,40),(0x4b8d38aac930246c,25,44),(0x4c7766633718b3c4,25,47),(0x11fea8b9b4d7f77c,25,53),(0x4492e98bde866048,26,34),(0x9a02e861e8f830c0,26,50),(0xf92067fbf1bb20,27,34),(0xbcba610ada2cfa,28,40),(0x3e074997f0b84c0c,28,47),(0x71d40c12b4c88a84,28,51),(0x18e5c7a2ad2f90d0,29,32),(0x887f2a3b258a3f6c,29,35),(0x21d6b94c1571ede,29,42),(0x71d40c12b4c88a84,29,46),(0x2205708f80d01e6e,29,47),(0x3765e001617e7018,29,49),(0x868605b73cb39b0,29,53),(0x1c835bb958a51eac,31,44),(0x3a64c2ab1fbf102c,31,50),(0x7ec6e2cc39e43cb0,32,34),(0x48ca1eee0884ad0,32,35),(0xb411619c60b0b0c,32,47),(0x1fcd57cf7f32209c,32,49),(0x86510dbc2ea5853c,32,54),(0xad373382851c8de0,33,34),(0x5a586aa03eb4e7b2,33,44),(0x2fb0c9b616f7f94c,33,49),(0x1a163bfb733da254,33,54),(0x25f681d9bd0f69188,34,46),(0x236006070f847e454,34,48),(0x26a791cb3f556d3e8,34,50),(0x18affa2334a05088,35,39),(0x148e701962e098ba,35,40),(0x90d34d45696a458,35,41),(0x3ea78bb5bf940b4c,35,47),(0xec6a9a26249b870,35,51),(0x89aa3b80eae223f,38,44),(0x9254d7b649f586,38,47),(0x13c9c3f1da8540f6,39,47),(0x10129c32dc28cf66,40,44),(0xf6c0f080b76857a,40,46),(0xb324b50a44590a6,40,47),(0x103c6444fde8cb3a,40,53),(0x738d5cf32265ba,42,44),(0x11f81f08c95a37f4b,44,47),(0xc775f033621cca3c,46,51),(0x97ec416cab19414,46,53),(0x11c4b4f65e0a7bfea,47,47),(0xf336539385324da8,47,49),(0xcb2fbbeb76d70faa,47,54),(0x2ff8e2862557cd1a,48,49),(0xbad66635f4a8515c,49,49),(0x21c770c2e4ee255e,50,50),(0x7ee10bfbd68bda6,50,54),(0x5b55f020e5202446,53,53),(0x13ca674c6346eaea8,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t11016 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11016

namespace W113Vega13.C00.N11018
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11018
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11018.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xbbe23cea742588797628,0x110101000210,[.raw 2 0x35ddff7 10 0x12d0201370134012e06]⟩,⟨2,0x945be621835477038cce,0x110211000110,[.raw 2 0x35f5fd7 10 0x133012e012d06013402]⟩,⟨2,0xe0e8ad28ca9f37e105c8,0x1001010111200,[.raw 2 0x1f7757f 25 0x1370205360f35052f192e142d052c0a220421021f04122315]⟩,⟨2,0x1ca1ddb94ac0fc30374a,0x110101000211,[.raw 2 0x35ddff5 25 0x5360f35052f192e142d052c0a220421021f04122315013702]⟩,⟨2,0x8fbda4359e16807ba2b2,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x49a08f3464780e160eac,0x1001010111201,[.raw 2 0x1f7757d 10 0x1370134012e06012d02]⟩,⟨2,0x253ea6f12a0694560f8e,0x110011000211,[.raw 2 0x35f5ff5 27 0x12e020a360f340a3205310530052f0620021d041a061802112817]⟩,⟨2,0x50007b8f0b1e2bc2e232,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013302]⟩,⟨2,0x5408ae69713dc3c8071c,0x10110101120,[.raw 2 0x3dd775f 14 0x133012f012e022202030a013102]⟩,⟨2,0xcbced6bc145a2eb814c2,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0x42c469253a434f2573aa,0x1101010110021,[.raw 2 0x17775fd 14 0x1330131012e022208012f020304]⟩,⟨2,0x1cc27154586e62f36db2,0x1101001010021,[.raw 2 0x177ddfd 14 0x131020133012f012e022202030a]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11018.length) := [(0xd39eebce0a776f32b2c,3,30),(0x54375c5e9c051e4e0d8,4,13),(0x6ef227a623f23a6d007c,11,26),(0x5f28e92c21a7f92de58c,13,29),(0x1e90f6c9b2061547cd80,13,35),(0x979ea23e704ef1b0fa50,14,34),(0x2b01ab147d2b7ce8d81a4,15,44),(0x37403e0e18b36460510,16,31),(0x1152b41d816982f045e0a,16,46),(0x1137af1ae82f906657dd4,17,51),(0xa5432b6b6934fceaf49c,18,36),(0xb78f24d3b730b26c6c2,20,46),(0xf02f3dfd38db5addcf1a,21,44),(0xa05739ef49dc9f0a3f70,23,44),(0x1b93bd088f90e2e4509e,23,51),(0x16801f0a8fd3ac4e1914,24,24),(0xcf6c091abbda119f79724,24,34),(0x9fbff317608669edad4,24,40),(0x1db6fd5483e3c872e68c,25,29),(0x506d6fce7091f27fe03d8,25,35),(0xcaa5c959381da403492,25,40),(0x39659ac0d3cb3bea5280e,25,44),(0x224f7095fd95e3ed95e70,25,47),(0x507ad2c234c3a8101eb2,25,49),(0xc47e5c2d01a271064dac,25,50),(0x121e1b04b5cd2b330b0,26,40),(0x5aec08f5926a64221b44,26,44),(0x126a2a1a57155f5099a52,26,50),(0x83d82e2faf01c145ceb0,27,34),(0x398f083921dcf621a60c,27,46),(0x13c15acccf6aa499caf0c,28,35),(0x12e15ad09a881fb819a68,28,36),(0x128c19eb836185aaffe6,28,40),(0x645baba2e7a44f3c804a,28,51),(0x84f7833e5249e404e200,29,32),(0x6658b3a48889b92ba6b4,29,35),(0x28e91665024fbd43f1358,29,36),(0x5866d733a06f2c1fba8,29,40),(0x15f2df7c7af607fa8a66a,29,49),(0x275ee5793e75ecaea23f8,29,55),(0x2144dbbfc6eea312f228,30,31),(0x3160ce0c2979eab8f7280,30,35),(0x347fb7112346de9fe56a,30,47),(0x2b48e11eaa31e0bfdf5d0,31,34),(0x397b8dbed54411bf779fc,31,36),(0x126b43dcc2d31433b520,31,40),(0x72dc361df9107db04e36,31,44),(0x26fefe005b5f60c3c862e,31,45),(0x612b95cee681ee051f0c,31,54),(0xeb574fd08591462e6b0,32,32),(0x3afcf09c9aa2208bb8a08,32,35),(0x2cb6f7178ff23145023c4,32,36),(0x28d1c48f65defb07be9f2,32,44),(0x193f8b0bb0c7c8322b9f0,32,49),(0x50d775a41b254e9a7eafc,33,35),(0x170f46df474402d229bc4,33,36),(0x126e159678c2771502f32,33,44),(0x911e0573de205a4e4a4,34,40),(0x4bb552c79b0d2550edc36,34,46),(0x3dd19bdb06106448e9b76,34,48),(0x253867fd1fbb1b4868,35,38),(0x187cc9bfe34e7070d508,35,39),(0xa8320df4017f354cc510,35,41),(0x342dd67eb3cca19a267,38,44),(0x21aa755d2dcab5dd5634,38,51),(0x46ebbacecb42d1483e1a,39,47),(0x1e7d9f66550374c034a1,40,44),(0x1887b81d4812d8326af6,40,46),(0x842c21b537f726531290,40,47),(0x2c19c7bc74aa9893cf93,40,53),(0x1155abf4c1022c734af0,42,46),(0x34e8aeb7ec49ae0cb12cd,44,44),(0x33d861842cc62000ce3e7,44,46),(0x1f5c17ca0fd5f0c94cda9,46,54),(0x50194b25525b48aeee227,47,47),(0x4abd0d83040dd43b0d930,48,48),(0x1a3f56fcffd2f7b712145,49,49),(0x9ca31ca495c2a5f6337c,50,55),(0x3c9ba7269573ebbb3b8ed,51,55),(0x27790f5cb793b0da17849,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11018 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11018

namespace W113Vega13.C00.N11019
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11019
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11019.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xeab1fb823b60c7d46,0x110201000110,[.raw 2 0x35fdfd7 10 0x12d0201340133012e06]⟩,⟨2,0x5a23e4e711b9ac936,0x110211000110,[.raw 2 0x35f5fd7 10 0x133012e012d06013402]⟩,⟨2,0x31041316bf754353e,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x15d5aa94f76df08edc,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0xd21cc563b6768be,0x10101000120,[.raw 2 0x3dddfdf 14 0x12f0201330131012e022202030a]⟩,⟨2,0xb94981615fc08a09e,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x4a98567fc833cfe86,0x1101001010021,[.raw 2 0x177ddfd 14 0x131020133012f012e022202030a]⟩,⟨2,0x1c15651d44e31f7f4,0x110201010011,[.raw 2 0x35fddf5 12 0x13702040401360133012e06]⟩,⟨2,0x4fcb94e622134fac2,0x110211010011,[.raw 2 0x35f5df5 12 0x1370133012e020408013602]⟩,⟨2,0x1ae75d3b9e14f5cd1c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0xc8078020eaad04a30,0x10101001120,[.raw 2 0x3dddf5f 14 0x12f02030401330131012e022208]⟩,⟨2,0xabf1b7037b3780dc,0x110011000211,[.raw 2 0x35f5ff5 27 0x12e020a360f340a3205310530052f0620021d041a061802112817]⟩,⟨2,0xbefd37853331ea5e4,0x110021000111,[.raw 2 0x35fdfd5 6 0x12e02013302]⟩,⟨2,0x1fdedd210a80c3cdc,0x10110101120,[.raw 2 0x3dd775f 14 0x133012f012e022202030a013102]⟩,⟨2,0x4849a2a86fc3b6b14,0x1101010110021,[.raw 2 0x17775fd 14 0x1330131012e022208012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11019.length) := [(0x6fad7f8368d7cc14b4,3,32),(0x29f042fd51539d6904,11,24),(0x2f3999ffb4cb737c10,13,35),(0x108c7ebf59cd73d424,13,49),(0x2e3924904e1f1368,14,35),(0x262b6ea8cb863ccfc,14,51),(0x159ffdf3dcaf4abe3c,15,24),(0x24bec39927b3ace994,15,44),(0x4ff8ddcf8269e953e,16,44),(0x2cc4e81fd03502822c,16,46),(0x7d2d5b63ec8960e34,16,50),(0xd0a1517f928eadcc8,19,35),(0x667458ba6e57b9718,20,46),(0x18a5453fe4f483fda8,21,35),(0x144296e40ee6ce9278,22,46),(0x2f3172cf7a106f7084,23,35),(0x669bf72e5ca53636,23,40),(0x162d6a1e12eebce162,23,47),(0x339cf56ff8b1e505c,24,24),(0x4477dd98519cd089c,24,40),(0x19f710a6cac0f9021a,24,50),(0x1b73e12841474dd170,25,29),(0x915e16874bf61af24,25,32),(0x5b53f37dc5a83e315c,25,35),(0x38e893f820bcc2808,25,40),(0x44e1beedec4134e562,25,44),(0x2ee6410eea18e28f44,25,47),(0x47ccb8af11efd5390,25,49),(0x10182971f1d861b8ee,26,48),(0x278947cf1223e442cc,26,50),(0x85dfb785a4bf536b8,27,35),(0x7b12d09ff8a64af2c,27,50),(0x77bafafff93b96caa,27,51),(0x1784bbce35dac9dfb6,27,55),(0xa8489d0a2c0693dc,28,40),(0x1375adffaea75b73d6,28,46),(0x8f367a5feb8eb03d2,28,51),(0x10b32438f3a3279630,28,55),(0x2879098ecdf8e2f04,29,35),(0x3037155c674d979c70,29,36),(0x25c4088adcac45b88,29,38),(0x1090c0023d8ad5cf84,29,47),(0x16e7db3c45bff08e1a,29,49),(0xe2b7f2b5009ed00d4,30,46),(0xb1f4b4c6d3fd9a62a,30,50),(0x2c52c335968df43c24,31,44),(0x2fc3fc54cb257d400,32,32),(0x2db02828742d4af5c,32,33),(0x23fe3a262ec2293d4,32,40),(0x2db103712a06d1b612,32,44),(0x3108efd769d0f7ac2,32,51),(0x52ef649c65997a166e,32,55),(0x6fd5cda02e12cf102c,33,35),(0x16b540dca8171199c,33,36),(0x2be5dd173128af2026,33,44),(0x110ec56d4630f882d4,33,48),(0x6e826ae7226b182344,33,55),(0x1f68aa3c2bc1b2010,34,38),(0x6416c642977f11591e,34,46),(0x7a1678a9b0a7860d16,34,48),(0x97dfd7c18a34539bc,35,39),(0xb6f25144464129dec,35,41),(0x10d8a05df876e734e,39,44),(0x5563b4c0bb3a9a66e,39,47),(0xc7969d356532327,40,40),(0x9eb44e28361e51024,40,44),(0x504f9d85411ca1f44,40,46),(0x5cc1baa7189ee09c9,40,47),(0x3d9002d1c82415bb0,40,53),(0x3d9514d3fa27e8fc0,41,46),(0x81175f9119aa9f0752,43,44),(0x43938a2baffddb8cda,44,47),(0x5095f95a2b91cdf9af,47,47),(0x3c44dab38120fd838c,48,48),(0x25117e88873e570bfe,49,49),(0xaa85b743f68cfb640a,51,54),(0x745651e24e354a7e5,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11019 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11019

namespace W113Vega13.C00.N11021
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11021
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11021.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x67ea50087cdd82e88,0x2000100111100,[.raw 2 0x3fdf55f 13 0x133020131012e012c01250209]⟩,⟨2,0x4f4ff309195dbc8b0,0x110201000110,[.raw 2 0x35fdfd7 32 0x12d027d32193101962c02290328642464220a1d0a1b1419781801fa0002c519]⟩,⟨2,0xc150a08ca21dd800,0x10102000110,[.raw 2 0x3ddffd7 25 0x12f0246324631462e2d2c0228012701265a23021a24185f15]⟩,⟨2,0x1886f4e736a20d5bc,0x1001210111001,[.raw 2 0x1f7757d 32 0x7d32193101962c02290328642464220a1d0a1b1419781801fa0002c519012d02]⟩,⟨2,0x26f3b95a8f32a00b0,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020133020904]⟩,⟨2,0x45774c5c8acc48d70,0x2111011000011,[.raw 2 0x3575ff5 13 0x131012e012c01250209013302]⟩,⟨2,0x225636b027fae78c,0x1101001010021,[.raw 2 0x177ddfd 12 0x13102012f02220207020308]⟩,⟨2,0x308981cae82b44ec,0x10101001120,[.raw 2 0x3dddf5f 12 0x12f02030401310222020706]⟩,⟨2,0x32f1ff561899568c,0x1101010111021,[.raw 2 0x177757d 12 0x13102220207020308012f02]⟩,⟨2,0xab3b16b781c368fc,0x10110101120,[.raw 2 0x3dd775f 12 0x12f02220207020308013102]⟩,⟨2,0xe1c8c997393fb714,0x1101010110021,[.raw 2 0x17775fd 12 0x1310222020706012f020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11021.length) := [(0x15c6ce326552f8f4,3,39),(0x3fa6b0c7deffc1d1c0,3,45),(0x1649a70e12b8160280,7,32),(0x651e8295fee435eb0,7,33),(0x1cd83f044d6196c350,7,51),(0xd466d9e66df577830,11,32),(0x1872fdb7ef0b39cdb8,11,33),(0xca44ea0b0ed968cf8,11,47),(0x1a0916b885f8895b0,13,13),(0x21ba7653e21821f2,13,29),(0x2397e6d09eb5702f58,13,35),(0x1dec522f5eae20628,13,44),(0xe6f08c46d21a52e8,14,29),(0x54a876bb0b2e601b8,14,35),(0x450e874332f4a4b88,14,44),(0x8772193cbb7a32f98,15,34),(0xfe96b118758312cc,15,44),(0x1b44ddcf5ac4d1534,16,47),(0x1214a16da8f02a688,18,24),(0x1e07dfb81e591ea2,18,29),(0x11af4b8de1f706ec8,21,44),(0x299c4c764af1b29c0,21,50),(0xccd1808fe2113b590,22,34),(0x67fa9b844c6a56750,24,24),(0x1af9cd42a1822c3970,24,34),(0x22232db85274c7fc,24,39),(0x72e92ed902e9719c,24,40),(0x680e5839cc9289e0,24,42),(0xe004097dcbdc64cbc,24,47),(0x5307cee533c3bbf98,25,29),(0x3c11acaa572d167a0,25,32),(0x5fb9def41363e3f40,25,35),(0xf33627fd3b2a1f4,25,40),(0x10f918b6f9e40d845c,25,44),(0x3e08c4e4d20fb85e8,25,46),(0x152523c05c2ffc16c,25,50),(0x19337fcd86f5e6954,26,44),(0x91c6d955be231a734,26,50),(0xff40ce138dea3030,27,27),(0x3df8c0ba616253794,28,46),(0x2ad6b2e93347803dc,28,50),(0x5c89508f4c9de100,29,31),(0x2ce561aaafc419d88,29,32),(0x1199c511f4708408,29,33),(0x2ac740c6d30e5c98,29,38),(0x2350626f6ec10c0c,29,39),(0x5e64a07a8119fd3b,29,40),(0x6e07bad9be1a36758,29,47),(0x1351841ae3f7c6ee7,29,49),(0x27e220330e2c97878,29,51),(0x63fef758d93f56240,30,47),(0x2f7d7d3778a84879c,30,49),(0x488e67eec959edbc0,31,35),(0xe4159695de58b7fa4,31,44),(0x3f008cb539ea8005c,31,47),(0x55309208085a5eb50,32,36),(0x13e3ebc13348b9cb14,32,45),(0x9cc9f152ccad7a3bc,32,50),(0x1610f8fa1ec56e4580,33,34),(0x10c7c75d321a908fa0,33,44),(0x2a34b4156fa126438,33,45),(0x975c52e67e2e27964,34,46),(0x4f61aec059bcbbb30,35,39),(0x54c0c5d4df28de78,35,40),(0x8abb616b25c67360,35,41),(0x35cd650b90b0c79a2,38,44),(0xf67dcebe952fb31c,38,50),(0x2b24b5ba7902c93c,39,47),(0x2cb39d6eebfbc6a6,39,49),(0x702c53d10f1f9f2,40,40),(0x32d9830ea41b5d40,40,44),(0xe7d8282351a59daa,40,46),(0xc7964a1949094de4,40,50),(0x5b544fa168919aca,40,51),(0xb2b302a58619ad4,41,46),(0x1435708952bb4454c,42,46),(0x93857492dbd5e8bd0,44,46),(0xdb9b96b420a120e0c,45,45),(0x14b5713ea3fde37310,45,49),(0x58d36962e7628ed9a,46,46),(0xa0f2f74a8ddf619e8,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t11021 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11021

namespace W113Vega13.C00.N11022
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11022
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11022.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x6469892ccfa848,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013002]⟩,⟨2,0x1c0fa1791d8ab4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0x4ddc8711edfb8c,0x110201000110,[.raw 2 0x35fdfd7 38 0x12d02323302f732323103a92c012a0829062801fa2401c8221e1d281902e81806a000079d1b]⟩,⟨2,0x147432dc70be68,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13002013302]⟩,⟨2,0x1b1fe47ca5e780,0x1001210111001,[.raw 2 0x1f7757d 38 0x323302f732323103a92c012a0829062801fa2401c8221e1d281902e81806a000079d1b012d02]⟩,⟨2,0x1c1db075d8ce18,0x10110101120,[.raw 2 0x3dd775f 12 0x12f02220207020308013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11022.length) := [(0x2fc01d17fa7da18,0,0),(0x26d21142f5cb1c8,0,24),(0x13f5d3ee487ba70,0,25),(0x72852b5f653858,0,36),(0x2669035a4e44bc,0,40),(0xa8b16b6e727408,0,46),(0x222c7d58c944000,3,3),(0x119529d96ffd084,3,45),(0x55e1fc45b1d86b4,3,51),(0x4a4237db20fb30,4,15),(0xab32efaae1de80,4,32),(0x12b9c08bc327c,4,40),(0x8264a199ed7930,7,29),(0x65a06244d21840,9,24),(0xd3cfec96b28000,9,26),(0x3ca7cba28a17124,9,50),(0x308f65b46ff3a4,11,47),(0x83aba67506354,13,13),(0x3882886991bde0,13,35),(0x4513a04d5fe218,13,47),(0xf749f25a69580,14,26),(0x4ae49ece28a0a4,14,44),(0x24741b81d9f348,14,46),(0x54c7cf8091eb34,14,50),(0x1788b2fe688fc,15,15),(0xcb9fb7efd5490,15,34),(0x30b1094f7a3bd8,15,35),(0xd1606f6f072be4,15,44),(0x49aa053fee89b8,16,34),(0xc0d4d631ecdc70,16,35),(0x334b687aeb9554,16,47),(0x23008ec949edc,16,49),(0x323fe88794b3bc,17,47),(0x749a9aa4a10934,23,44),(0x3deccfaf47f380,24,24),(0x10921b071b33f38,24,34),(0xa1ddd083c70ac8,24,35),(0x23aae86b95d1cd8,24,51),(0x318b8b77401c30,25,32),(0x48da61604e2520,25,34),(0x2ce2eb589c9138,25,35),(0xbb2c16a2f23154,25,44),(0x33b7e39d73c294,26,45),(0x54e630998f0070,26,47),(0xb15a5f3914628,26,51),(0x13303e3efd0a4c,28,50),(0xa5412c807eea8,29,36),(0x109ad8e7e6c1a28,29,46),(0x7a97f620d758c4,29,47),(0x5168cd2da8af0c,29,49),(0x4a35d65eb039d4,29,51),(0x953b6495a161f0,30,35),(0x11f41362518724,30,47),(0x11ce0c099258930,31,34),(0x5e7545f223312c,31,44),(0x10e50c184e14880,32,35),(0x21ad54898b38e68,32,36),(0x93870c45fbcc20,32,44),(0x2fd1bf86407b5c,32,47),(0x992c938c5c1760,32,50),(0x4216a24a1502f8,33,35),(0x7c2f8aaafda080,33,44),(0x8812fb400b96b4,33,47),(0xacd36720259858,33,48),(0x400e70eec8930,34,41),(0x345c4d03cba7920,34,46),(0x582b83b3a3ce0,35,39),(0x36ef7c83a36f418,35,49),(0x5d0c9d40aa630,36,40),(0xbaa53553424b34,36,48),(0x2dcd262808f64,38,47),(0x12d3c89f70a3ba,39,47),(0x352cd7082e944,39,49),(0x2d8ef3c04f4e,40,40),(0x2976643e30008,41,49),(0x20fb2de0c0281a,43,44),(0x1a1d8d25bd7790,44,44),(0x1be9d70ce2700f0,44,46),(0xe0d4ce6a9f0ea4,44,48),(0xa1cdc7c396b720,45,50),(0x1bb9cb482ffc7fc,46,46),(0x165b7f420bd5e92,46,48),(0xfda470e09d7e4a,47,51),(0x1dd2a2d55d03555,48,48),(0xbd3cc0a56e3a97,49,49),(0x2f6880016242a42,51,51)]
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
theorem conclusion : AffineWireTree.Solves t11022 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11022

namespace W113Vega13.C00.N11026
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11026
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11026.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x6941b,0x110201000110,[.raw 2 0x35fdfd7 31 0x12d027d3201962c01290428642432220a1d0a1b1e1946181e170a1302ac19]⟩,⟨2,33183,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13402012e020904]⟩,⟨2,0x43c57,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x1d682,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013402]⟩,⟨2,30913,0x1001210111001,[.raw 2 0x1f7757d 31 0x7d3201962c01290428642432220a1d0a1b1e1946181e170a1302ac19012d02]⟩,⟨2,0x1a0ed,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020134020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11026.length) := [(580,0,0),(2666,0,1),(2658,0,2),(1838,0,3),(2067,0,4),(1994,0,5),(973,0,6),(1852,0,7),(2149,0,8),(2673,0,9),(2278,0,10),(2412,0,11),(1973,0,12),(1014,1,1),(2171,1,2),(1641,1,3),(1895,1,4),(1885,1,5),(1619,1,6),(2087,1,7),(2289,1,8),(1695,1,9),(2230,1,10),(2448,1,11),(2062,1,12),(0x3fba88,1,47),(1008,2,2),(1682,2,3),(2136,2,4),(1918,2,5),(1734,2,6),(2110,2,7),(2176,2,8),(1320,2,9),(2169,2,10),(2327,2,11),(2134,2,12),(1288,3,3),(2087,3,4),(2249,3,5),(2710,3,6),(2061,3,7),(2029,3,8),(2600,3,9),(1994,3,10),(1804,3,11),(2005,3,12),(0x1d30ec,3,29),(0x1a8e7,3,32),(0x7c176a,3,35),(0xa6591,3,44),(0x20428a,3,45),(0x142e8d,3,47),(0x22ae3c,3,48),(969,4,4),(2151,4,5),(2214,4,6),(2085,4,7),(2071,4,8),(2270,4,9),(1932,4,10),(1966,4,11),(2034,4,12),(0x81ed9,4,47),(1074,5,5),(2352,5,6),(2116,5,7),(2013,5,8),(2061,5,9),(2033,5,10),(1953,5,11),(2114,5,12),(1177,6,6),(1988,6,7),(2159,6,8),(3458,6,9),(2224,6,10),(2048,6,11),(1995,6,12),(1026,7,7),(2056,7,8),(2253,7,9),(2062,7,10),(2046,7,11),(2060,7,12),(961,8,8),(1767,8,9),(1942,8,10),(1902,8,11),(2045,8,12),(552,9,9),(1924,9,10),(1531,9,11),(2216,9,12),(0x1cc408,9,34),(944,10,10),(1878,10,11),(2025,10,12),(962,11,11),(2061,11,12),(0x18faa7,11,13),(0x3e4f6,11,14),(0x18d332,11,17),(0x35600,11,26),(0x2b7e3f,11,33),(0xcdac0f,11,35),(0x1b14dd,11,45),(0xd6307,11,46),(0x3341c0,11,47),(1026,12,12),(0x1e686,13,18),(3385,13,25),(0x35441,13,29),(0x53f61,13,34),(0x7f2ce,13,35),(0x3052a,13,36),(0x2af56,13,44),(42734,13,49),(0x62c87,14,34),(0x80b91,14,44),(0x8130d,14,49),(0x62703,15,44),(90254,17,34),(17075,18,29),(0x98064,18,35),(92058,18,46),(0x2a8d0,18,50),(0x3a107,23,44),(0x1c5f25,24,34),(0x4b007,24,36),(9921,24,40),(71021,25,29),(0x52419,25,32),(0x18ad61,25,35),(5460,25,38),(14015,25,40),(0x5a042,25,44),(0x96557,25,46),(41237,25,51),(0x3c2a2,26,44),(0x49b8c,27,50),(0xedd4b,29,35),(25407,29,36),(19230,29,40),(0x25dc7,29,45),(0x44bae,29,46),(0xaebbb,29,47),(0x3fc87,29,52),(0x91603,31,44),(0x97476,32,34),(0x136209,32,36),(0x8c7f7,32,44),(0xc3ce9,32,49),(0x1716f3,34,46),(0x142974,34,50),(0x37da99,35,35),(0x1e3620,35,36),(0x3d1a9c,35,44),(0x67ad48,35,45),(41031,35,46),(0x13a809,35,51),(24201,38,44),(1551,40,40),(35821,40,46),(41084,40,50),(0x10c586,44,46),(0xaea9c,45,45),(0x115232,45,46),(0x1979a,46,46),(0x1bafe,46,49),(0xd8e96,49,50),(38719,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(234,![38,-29,18,-17,-40,6,6,3,11,32,-17,-1,-11]),(561,![33,-4,-11,1,0,-4,27,6,-7,-40,-6,-11,4]),(0x194ed,![2,3,3,-3,-1,-1,-4,0,0,-3,0,1,0]),(368,![16,31,30,-34,-7,-10,-40,-2,-1,-28,-3,10,0])]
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
theorem conclusion : AffineWireTree.Solves t11026 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11026

namespace W113Vega13.C00.N11027
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11027
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11027.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x2adcfa4f28d75695e,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013002]⟩,⟨2,0x6df844add48157cc,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0x2d16fa4e3019292e,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13002013402]⟩,⟨2,0xced193518fd612b6,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x3427d754aad631c50,0x110201000110,[.raw 2 0x35fdfd7 36 0x12d02193401fa3202932c012a042905280196243222141d281901821846170a1304a61b]⟩,⟨2,0x18bd488733e5fed8,0x1001210111001,[.raw 2 0x1f7757d 36 0x193401fa3202932c012a042905280196243222141d281901821846170a1304a61b012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11027.length) := [(0x7a0ec329750d43268,3,29),(0xc9e5884d4ab9484fc,3,45),(0xff1bd3ba66168a40,4,29),(0x1c7083a63a4d166,4,40),(0x357a5ab88084e9a8,13,32),(0xc8e43b1c7c4b2f388,13,36),(0x1b770cc0db8b61848,14,25),(0x1695c875932c9b420,14,36),(0x23b05f9edc2f836b6,14,44),(0x1c29ac1be4bc7b990,14,48),(0x5f5e37b2c822e9b0,14,50),(0x518e619702cd908a,15,51),(0x6a74ade02d5044c4c,16,35),(0x27d0e13978d6cc8fa,16,47),(0x29bd29fbf6c5f67c,17,25),(0x1a7f3b65938f46c6e,17,48),(0x3f600009ad05a1030,17,52),(0xbf38bb5624198740,18,18),(0x27766e26f3444c6ac,18,35),(0xcdcfa78e0f91eaf0,18,47),(0x4150132ab79be95ee,23,44),(0x657fb000cd4504710,23,47),(0x4ae29a0dcef984dee,23,50),(0x177242b1fa8bc4ab4,24,24),(0x7fb04f6b4ea46a30,24,25),(0xa2ce778f0e9f4210,24,29),(0x4bd697383722f654,24,34),(0x343bb7a1d650badc,24,40),(0x2ec375bdd343f1680,24,47),(0x251c459b43ed55e3a,24,49),(0x8da7420dc2fc76a4a,24,50),(0x7afe72ba2fcb34c0,24,51),(0xec88a2733e0c58608,24,52),(0x7c0a7e29f0e4e69c,25,28),(0x16dbee49df4e5d2fc,25,29),(0xae6f31321452f67b0,25,35),(0x39c4a56b0a58aec4,25,38),(0xfb2b17c49932970,25,40),(0x532eefe7742427488,25,44),(0x1238fb9a9bacf6c6a,26,44),(0x1c2c39e4c33f25eea,26,45),(0x16c947b14587a1c7a,26,47),(0xe8a1bc71c0a69ec8,26,51),(0x143a6f4e837a53a5c,27,50),(0xfd2d4e640bb73458,29,33),(0x73b116e9565aa8798,29,46),(0x108dd41377f309d94,29,47),(0x436a1cbbc0f7d618,29,48),(0x10ecebda049115e4c,30,47),(0x3189ee739373cf408,31,35),(0x4f179f25ad362b926,31,44),(0x2005cacf14bcb91b4,31,50),(0x8810934852b968f8,32,32),(0x441add1f69b2d24c0,32,35),(0xc024ef64a7a09ed78,32,36),(0x4bca8319d7357c0,32,40),(0x31c3239592792b084,32,44),(0xe1e1ab6345f88e678,33,35),(0x36958514297aaf4ca,33,44),(0x375ac21aab5091dec,33,45),(0x70f3e6e3b1abab536,33,48),(0x4fc96090a6e0e0e7a,33,52),(0x1152eb229b1a6dd040,34,46),(0x26fb59404a95cdd2,35,39),(0xfc549cbeda7c9d4,35,40),(0xdc209a516b4dbc92,38,44),(0x6c0affad3d42a43,40,40),(0x1a2f61ad7b7e71c3,40,46),(0x4f931ea8497234e8,40,47),(0x881061bef6cb084f,40,50),(0x1ff1c52901e19c1c,41,47),(0x1d73a596eb66d655,42,50),(0xce4219667eb1cb73,43,44),(0x374b0a8cb430b3102,44,46),(0x5e66f2a1f9c256b88,44,51),(0xf41030ce499da5e43,45,45),(0xbfe6c1ae84f55f2d,45,52),(0x1cb208a250aa268e4,46,49),(0x243743888ef9e10d7,46,52),(0x2f8281896b3e1a674,47,50),(0xa88224081e60fa99e,48,48),(0x7fe4693bc4e1ad7e6,49,51),(0x4d2212d06c4f13b1,50,50),(0x60bb4b08629be1f38,50,51),(0x2d33defc03ccb9b89,51,51),(0x163187ea42fa049092,52,52)]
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
theorem conclusion : AffineWireTree.Solves t11027 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11027

namespace W113Vega13.C00.N11028
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11028
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11028.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x213b6f56fe4e90,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x120e146caa3480,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0x19fc50bca70d28,0x110201000110,[.raw 2 0x35fdfd7 35 0x12d02193301e13201fa2c012a042905280196240a1d0a1b32196e181e170a1203c21b]⟩,⟨2,0x8e28011f0b1e,0x1110010002111,[.raw 2 0x15f7fd5 10 0x130012e012c06013302]⟩,⟨2,0x4498b9d97f2fe,0x1110012000111,[.raw 2 0x15f7fd5 10 0x130012e012b06013302]⟩,⟨2,0xed7469bc8d29c,0x110012000111,[.raw 2 0x35f7fd5 10 0x12e0201330130012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11028.length) := [(0x262ddc3704cd30,3,29),(0x5d5d474c985f64,4,11),(0x541cf5b584bea0,4,36),(0x4160877783780e,4,45),(0x49f893fba4a8e0,7,24),(0x1500e7a411dfec8,11,26),(0x24023939d6efa0,11,29),(0x1945e94a3351e8,11,33),(0x578dd10e0b55da,11,48),(0x64c27d66393b8,13,13),(0x36cda9dd569d8,13,25),(0x108190f134d6e0,13,29),(0x3ab353d3c01a10,13,35),(0xe4141d9bc74640,13,36),(0xb02da6ab4f8,13,40),(0x3cfacbdf91acc,13,44),(0xff40a1a395648,13,46),(0x13eafe4d9e40d6,13,51),(0xed1e7a5f36638,14,49),(0x132f989f90d8d0,15,44),(0x119295bf4dd8e0,15,46),(0x5142f45c9aff8,15,51),(0x5142f45c9aff8,17,51),(0x3288b7a1c29098,18,35),(0x1d0ffc82e95e0c,18,51),(0xff5dc1e8680f8,19,51),(0x2e2f5c187593ac,21,44),(0x3245b22a522b88,22,44),(0x13bd56ff45b18c,22,47),(0x19464dc69ee508,23,47),(0x1ae038e31fb910,24,25),(0xe75d76e7c91280,24,34),(0xf8e8a6b3f6cc0,24,36),(0xc1d85847b3918,24,49),(0xa77e98edca880,25,25),(0x116bcfbb93bd268,25,35),(0x319b3edab99fc,25,40),(0x9c0fe407f81adc,25,44),(0xf305c0ba3cf25c,25,47),(0x375e6dab9ae5d0,25,50),(0x26aab0f4dd2388,26,45),(0x3197825adeb2c8,26,46),(0x583912598bba08,29,46),(0x1da72c4bf5820,29,48),(0x2f105e0cc5c11a,29,51),(0x15899b9ce9a620,30,44),(0x951486a157cb6,30,47),(0xa4e79ccf668020,32,34),(0x2737cef0b5ab80,32,35),(0x6580e22fecda40,32,36),(0x71ad7042be612c,32,44),(0xaedcaac4483c8,32,45),(0xf7d2e0778fcc8,32,46),(0x589f680fe16c42,32,51),(0x229b98d61c16a0,33,34),(0x14b5af3c1de448,33,35),(0x27415548371db4,33,44),(0x100e86a294f330,33,51),(0x75fff76da7d6a6,34,50),(0x2481eb56b6610,35,40),(0x505a83982ccc4,35,41),(0x51f9ef22274b30,35,43),(0x791e2cf1d4d4a0,35,45),(0x13712b0ba6a835c,35,46),(0xcec564f8f281ee,35,47),(0x1c3a6282397a30e,36,50),(0xaed4c24df294,38,44),(0x4b91fd24ea35e,38,46),(0x108c3c48428c1,39,47),(0x30a1bee45c6dc,39,50),(0x21b7c5b79b0e,40,40),(0x5d714e92cb0,40,44),(0x344934f0f9388,40,47),(0x1d7551f87b278,40,49),(0x4ad3e72c0fbe,41,50),(0x457fa02094955,42,50),(0x77712a3315a1cb,44,47),(0x26866dcab9eda0,44,49),(0x19e38d3b4abf4fe,45,45),(0x1b0cc671cb8a4a,45,46),(0x992b1cca846669,45,48),(0x1612bd38c20916,46,46),(0xa37035628c3f88,46,49),(0xc39e3de4b50868,47,49),(0x2ebd04d3ac711e,48,51),(0x2ec3cc80f17658,49,50)]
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
theorem conclusion : AffineWireTree.Solves t11028 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11028

namespace W113Vega13.C00.N11034
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11034
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11034.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x36481ee0b004893b834e,0x10011000211,[.raw 2 0x3df5ff5 8 0x133020130020904]⟩,⟨2,0x20269bb2a1531a2db2f4,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020134020904]⟩,⟨2,0x15e96baeac6e0676a414,0x2000100111100,[.raw 2 0x3fdf55f 34 0x13402193501963201962e01962c012a04280a1d0a191e131412280e02de0b039019]⟩,⟨2,0xe1afd4218f96b606694,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x2ea6d31ae4149e889d84,0x1020010000111,[.raw 2 0x1ff7fd5 25 0x135012e012c06053705320a230220021d021c021802120a11]⟩,⟨2,0x32c72b86390861d5c304,0x110210001110,[.raw 2 0x35f7f57 36 0x1370203db3502ac3364317d2f7d2c032a0728461d0a1c78190a1802841204a60905d51b]⟩,⟨2,0x316cb90cac1a12403364,0x20101000110,[.raw 2 0x3fddfd7 33 0x12f02018c3601962c0928019623019622081c401a080f040e040d02ac0b01f517]⟩,⟨2,0x18536513f7fbd2a79a7c,0x2111011000011,[.raw 2 0x3575ff5 34 0x193501963201962e01962c012a04280a1d0a191e131412280e02de0b039019013402]⟩,⟨2,0x100a04eaab1caf992688,0x1021010101011,[.raw 2 0x1f77775 21 0x5310f2c0a23021c02190216021302101411013602]⟩,⟨2,0x19dd3ac7728554013c0,0x1021010111001,[.raw 2 0x1f7757d 25 0x19360f350f31282c02283223041d021c101a020d3715012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11034.length) := [(0xb035b44f13e363baf448,0,25),(0x1d83e51e3ffd7e2d115c,0,40),(0x2aabc75a0ff794b4d816,3,40),(0x88857ef8984adeab5800,11,16),(0xe4bffec58764e4f24ec,11,19),(0x19a62c4e3480b07d8fe4,11,22),(0xd2a8d8a53c309161cbbc,11,26),(0x4e3bf2b0cf965792776,11,42),(0x261088a36f5e6bc1980,13,26),(0x59e0a3f7b9fcdadd81fc,13,34),(0x593c4573a07939b34b28,13,35),(0x24603e0277ac94bb44fa,13,53),(0xaef943ed2f1b477d641c,14,44),(0x41a6ee44774fd4051b42,14,45),(0x1bf40a3ddbfbdbee0588,14,53),(0x87b140af58305319b8b0,15,44),(0xfd5181939fc4a735de8,15,53),(0x27efdc7f84778dc5b154,15,55),(0x5e4940c08f5ab239467c,16,46),(0x31de6932cbd8a1012d44,16,53),(0x1ed157b75c28bc995044,17,44),(0xc224626517b3a477664,19,46),(0x20590f444cfc008454e8,19,54),(0x64baa74b741919bb2c,20,55),(0x4312f838d8f802808040,24,24),(0xdf5e17cda1aaf22aec7c,24,34),(0x3fb259b396e599f6ab70,24,44),(0x31f14754bb5eab8b67ec,24,55),(0x19b1a78c4722f94830ac,25,26),(0x13bb86018ae37ac83414,25,29),(0xfea83ae1db210e0c14c,25,33),(0xc65d74c67853fbe8f798,25,35),(0x117d04d0e7158be7cf57a,25,44),(0x8843afc582d8cd24a0bc,25,51),(0x935ad841242ad1a8d52c,25,54),(0x376c2f1a7bbdac1b056c,26,29),(0x47b7685f1f9cedfc6654,26,34),(0x1aa75ea0adf029747bd98,26,35),(0x54ce15a0fff7ff987008,26,44),(0x51eee5c2a90d6a12bb64,26,50),(0x953e4ccf3a5226d5983a,26,53),(0x1142a2f9b0573728afc56,26,55),(0x4368e28ab4a33936b320,27,34),(0x55fff8d6f2e74e6a6154,27,35),(0x14e66dc2892275f1454a,27,47),(0x2b27edf86debfbcc7cc8,28,29),(0x12c5bdf5d0be25f4e724,28,35),(0xe1de093ddef1130da94,29,30),(0x7c77093348936307714,29,31),(0xe16ce59d7f6fa725590,29,32),(0x5f3b27ca722284e56d4,29,38),(0x55fca5c8074b2f16b22,29,40),(0x3ae2b7954347651a6f3a,29,46),(0x8953e407b2bcc9980f42,29,55),(0x84c0f672415d06133118,30,35),(0x438ad2aa4866af517530,31,35),(0xb8e5a0184e47c22f6e44,31,44),(0x7081c08e4df214236e60,31,51),(0x4481c19ed954e35eeb50,31,53),(0xa9e228dcbc0b689fc2cc,33,35),(0x1e1035dde296367a5e86,33,44),(0x7c38ef2b3179dcce0ee4,33,46),(0x837b3e7ded536ec1e3e0,33,55),(0x3d49821ac43ff46231a,34,41),(0xce676dbd2147a1b521e,35,38),(0x1f24dc269eb64e6397f2,35,39),(0x1bcb91ac1af44b8bec8a,35,40),(0x8698cc089ca3b178f1a,36,40),(0x135cbecdcdcfa7a6711,38,44),(0x14a21e7c6f3f97afe4fb,38,55),(0x6b3de4356825afbe50,39,54),(0x2c6e64e94da80dd9c1,40,40),(0x1512d8b488691651e11a,40,51),(0x9a59c10ef15f4633aa3,40,52),(0x2f646374a478d7d6b31,42,44),(0x4ffb2fd622a0a7a66a6,44,53),(0x11fcb3bd3bc5d22cec4d,47,51),(0x7953e396a96f1d095925,48,53),(0xb431e74347af2d9d18ce,49,49),(0x455ed57e6e2b90a44b7f,51,51),(0x1bd718aabbfb6e40effd,53,53),(0x9c539913d5ce952bb895,55,55)]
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
theorem conclusion : AffineWireTree.Solves t11034 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11034

namespace W113Vega13.C00.N11035
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11035
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11035.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x192d0,0x10102000110,[.raw 2 0x3ddffd7 12 0x12f020137020b0207020308]⟩,⟨2,0x3fd54,0x110102000110,[.raw 2 0x35dffd7 10 0x12d0201370207020306]⟩,⟨2,0x1a8c4,0x110102001110,[.raw 2 0x35dff57 10 0x12d0203040137020704]⟩,⟨2,0x24c17,0x2000100111100,[.raw 2 0x3fdf55f 34 0x13402193501963201962e01962c012a04280a1d0a191e131412280e02de0b039019]⟩,⟨2,80374,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x2f302,0x11011000211,[.raw 2 0x3d75ff5 8 0x133020904013002]⟩,⟨2,47916,0x1020010000111,[.raw 2 0x1ff7fd5 27 0x135012e012c06053205310a230220041d021802120a0b0a030a13]⟩,⟨2,13103,0x1001012111001,[.raw 2 0x1f7757d 10 0x1370207020306012d02]⟩,⟨2,8274,0x1021010101011,[.raw 2 0x1f77775 21 0x5310f2c0a23021c02190216021302101411013602]⟩,⟨2,33179,0x1021010111001,[.raw 2 0x1f7757d 25 0x19360f350f31282c02283223041d021c101a020d3715012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11035.length) := [(15408,0,0),(31028,0,1),(30994,0,2),(30851,0,3),(30947,0,4),(30795,0,5),(30785,0,6),(30762,0,7),(30807,0,8),(30625,0,9),(30896,0,10),(30856,0,11),(30891,0,12),(0x2b2177,0,49),(0xcdd01,0,50),(15110,1,1),(30276,1,2),(30995,1,3),(30989,1,4),(31090,1,5),(31085,1,6),(31090,1,7),(31088,1,8),(31181,1,9),(30978,1,10),(31064,1,11),(30951,1,12),(15236,2,2),(30976,2,3),(30717,2,4),(31112,2,5),(31091,2,6),(30965,2,7),(31090,2,8),(31447,2,9),(30872,2,10),(31015,2,11),(30897,2,12),(15399,3,3),(30852,3,4),(30827,3,5),(30852,3,6),(30941,3,7),(30844,3,8),(30878,3,9),(30809,3,10),(30836,3,11),(30765,3,12),(0x1df325,3,29),(0x11115c,3,32),(0x4996ea,3,35),(0x588322,3,36),(0x7dbbd,3,47),(0x1cbbca,3,50),(15698,4,4),(30762,4,5),(30796,4,6),(31157,4,7),(30762,4,8),(30318,4,9),(30955,4,10),(30799,4,11),(30860,4,12),(0x408728,4,34),(15384,5,5),(30783,5,6),(30671,5,7),(30776,5,8),(30731,5,9),(30851,5,10),(30823,5,11),(30912,5,12),(15380,6,6),(30679,6,7),(30799,6,8),(30722,6,9),(30856,6,10),(30820,6,11),(30926,6,12),(15292,7,7),(30690,7,8),(30101,7,9),(31068,7,10),(30833,7,11),(31192,7,12),(0x58dc8,7,29),(0x13941c,7,44),(0x27bcc,7,55),(15381,8,8),(30755,8,9),(30870,8,10),(30777,8,11),(30936,8,12),(15399,9,9),(30907,9,10),(30857,9,11),(31110,9,12),(0x32a90,9,29),(15398,10,10),(30824,10,11),(30723,10,12),(15381,11,11),(30848,11,12),(0x1eeeae,11,33),(0x20738,11,41),(0x59020,11,48),(0x18fd17,11,53),(15274,12,12),(95536,13,44),(16708,15,44),(0x3b596,16,49),(15369,18,29),(0x2e597,18,35),(96817,18,46),(0x40f9a,18,49),(0x72b54,18,51),(66903,19,49),(0x50c9b,21,44),(7645,22,44),(6377,22,49),(0x1ae71,23,29),(0x19034,23,44),(25624,24,29),(0x1cc24,24,34),(0x10601a,24,36),(0x234080,25,35),(0x81939,25,44),(0x90974,25,54),(0x80b15,25,55),(0xac3c1,26,34),(0x96583,26,44),(0xdeac4,26,45),(0x2f832,27,51),(40024,28,29),(0x36ea7,28,49),(0x64932,29,51),(0x115ca4,29,55),(0x1c996,30,54),(0x50438,31,35),(0x24e15,31,44),(0x1ebfd,31,46),(0x275bc,31,54),(0x91e90,32,44),(0x22e5f,32,49),(20068,33,44),(4794,33,49),(0x17a52a,34,45),(0x2e95ca,34,46),(0x188b8,34,48),(0x1f8c6,34,49),(0x5be92,34,53),(0x2b0627,34,54),(0x8e725,35,35),(0x3a6d1,35,36),(84379,35,39),(0x4153fc,36,55),(972,40,40),(2314,40,44),(0x13e9ab,44,46),(0x8afa0,45,46),(0x2c118a,45,54),(0x706bf,46,46),(0xd632a,46,47),(0x656c6,47,49),(0x12a837,47,51),(0xabef7,47,54),(16174,49,49),(0x126851,49,53),(0x2d698,50,51),(0x63f9c,50,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2124,![8,-5,-24,3,40,-2,-2,24,-2,-32,8,0,3]),(1653,![9,-9,-13,-8,2,11,11,40,11,37,-15,0,-30])]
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
theorem conclusion : AffineWireTree.Solves t11035 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11035

namespace W113Vega13.C00.N11036
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11036
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11036.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x17d26169b56b4b2d2a553c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0x733c3e1e33a64197b59e10,0x2111011000011,[.raw 2 0x3575ff5 29 0x193605350a320a2e142d052c0128021d02120a0e080d140b3c19013402]⟩,⟨2,0xc5205922243255774fe6cc,0x2000100111100,[.raw 2 0x3fdf55f 29 0x13402193605350a320a2e142d052c0128021d02120a0e080d140b3c19]⟩,⟨2,0x1a585587f10c9f27520dbe,0x1100100110200,[.raw 2 0x17df5ff 12 0x135020b0401330209020306]⟩,⟨2,0xd58c2a52b58f2c7fad9736,0x110101000120,[.raw 2 0x35ddfdf 8 0x12d020136020404]⟩,⟨2,0x112334753d2f709c5ce070,0x11211001011,[.raw 2 0x3d75f75 25 0x536053305320531021f041d021802120a030a130135020b04]⟩,⟨2,0x3e85cb907c52fc9ffb853e,0x1001010111021,[.raw 2 0x1f7757d 8 0x136020404012d02]⟩,⟨2,0x17519890aff95ca860ea7e,0x10011001211,[.raw 2 0x3df5f75 12 0x1330203040135020b020906]⟩,⟨2,0x527e6f3fcb07020d6ae8fa,0x1020010000111,[.raw 2 0x1ff7fd5 23 0x135012e012c06053605320420021d021c02180a0b0a0f]⟩,⟨2,0x2ee333072b97732a29f16,0x1000010200111,[.raw 2 0x1ff7fd5 23 0x1360135012e06053605320420021d021c02180a0b0a0f]⟩,⟨2,0x51585955d107bdd0d11f4,0x1101010101021,[.raw 2 0x177777d 10 0x136020b04012f020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11036.length) := [(0x1799355c566ca3358fb87a,3,40),(0x3b5cb3d6f5b1a6fc40d39c,4,15),(0x323f6ffeb63ce3d7260e60,7,28),(0x1f5ce79bbe813cda3b52738,7,32),(0x2ceef84641ce08a874016,7,40),(0x6788f6a460e57d3a977b90,11,26),(0x1d3c9cffdb05e9dc1df478,11,33),(0x18619cfdaeedd5bd95d186,11,38),(0x1b9f4da9a10ff39a99ee68,11,42),(0x553b1fd0daabb9234de6c4,13,13),(0x3782ea154c24b183cf69e4,13,33),(0x35fcf94246d38cf89f44ff4,13,35),(0xc9c3bd8ffb4a994247a732,13,44),(0x6cd3b9a3e28f7b544ec336,14,45),(0x1f30fb0eb5f9a9c64ff730,15,15),(0x4be1a077725ab431f0240c,15,44),(0x9bbe7204074dcea5fc94c0,15,48),(0xa30e693ae0b1d70f612e9c,16,51),(0x35c857ec9e057cc91b46c2,17,50),(0x1b9b470a8440126cee823e,17,54),(0x40004cc8a4e7e27876a484,18,50),(0x5d4fcc1268b831b9b1be66,21,54),(0xcf18391c2c30c2f6d788d8,22,46),(0x43b72dde02cce64c2e2eea,22,49),(0x2136d11a5c5bd71594cc5c,23,29),(0x40e391744fc5d3f51de29c,24,24),(0x6bf2326f6baa79e4af138c,24,29),(0x14f5f895dee7002b7326446,24,49),(0xbf48d747ef87be2ea98a2c,24,53),(0x29f756679a906bb388ae4,25,25),(0x7c2472f786bc35637fd604,25,29),(0xaf54edd7e0f45a7615854,25,32),(0x18681126e91dade0ae1349c,25,35),(0x2e66876c4a01c77da9a4a,25,40),(0xeed4856c5a32ae47e36b64,25,44),(0x536441cd77934334612f30,25,54),(0x2f8ae91333d7a0004e598c,26,29),(0xb557d531155bff28315a04,26,34),(0xf621ff5de3e2f21c858180,26,35),(0x42f7e5ff46fde00c166c2c,26,44),(0x2d2b19fa28aa97a7428726,26,50),(0x1b8d8bb3e638620665a851e,26,54),(0x3ecf042175154411ae0f70,27,27),(0x23dfb5e99e953c7e0d870c,27,29),(0x1315d62472ce32d11f88810,27,45),(0x4da0a60dc7b7a3721fae82,27,53),(0x2026dcb281516a7745e1bc,28,30),(0x7ba22128470f48ed4558,28,40),(0x1d3d30364a765fde0664a8,29,30),(0x1d40a76b4b9b5f4e82e1dc,29,31),(0xee3b6fe698fcc29932824c,29,32),(0x2f3c16afeb99058304594,29,38),(0xc9ba98b13a3d8f4d5326e,29,40),(0x73c22727617f0e1296604c,30,32),(0xcf41b452c15a879310d584,30,35),(0x36919884f5e341ba989652,30,44),(0x566f023239f6c6a72084a4,31,34),(0xa8caea93d98436442bae06,31,44),(0x63c29dc00a645678200fc8,31,53),(0x9d4cd1eff2328128797de,32,40),(0x968b2b2b240875c63db8f6,32,54),(0x105e6b83603d948edd9792c,33,34),(0xaa1a7b0211de27a68d58d8,33,36),(0x7de10c68cc04982f5bbe4c,33,54),(0x133c9cfb74a1dbd32debb6,35,39),(0x1888da2e6e69daadef2ee6,35,40),(0x433b0337f4c93630d801c,38,44),(0x440bf28f6c1f380c58b109,38,54),(0x87819b1fb88b1af174b3a,39,51),(0x3c5c900b4d5c92016c95,40,40),(0xedb724170f4437bcc607,40,49),(0x2df7c9854f3c01204602aa,40,51),(0x9d229ec770cda9186cfef,41,51),(0x662d12204917ebb414a7a,42,49),(0x4ae13b9dff3eb03e42b30,42,53),(0x20f314e2b547b3a24ec19ce,44,46),(0xb766928d574853d335d860,47,47),(0x795431ef87c0ede72dd103,47,53),(0x1abe8adcd2e2e24ed79016,49,49),(0xd4cc4d5951e323f7fd17de,50,51),(0xee63d48e1b6f24aed0e09f,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11036 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11036

namespace W113Vega13.C00.N11039
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11039
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11039.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x10797180e9328bf85c,0x10011000211,[.raw 2 0x3df5ff5 8 0x133020130020904]⟩,⟨2,0x3ad8afd87a4055cfc,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020134020904]⟩,⟨2,0x138368a94620f2f1a2,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13402012b020b04]⟩,⟨2,0x2e21bf43f3ecadcf4,0x1001010111200,[.raw 2 0x1f7757f 8 0x13702012d020004]⟩,⟨2,0x1b10deed65e1410b1a,0x110101000210,[.raw 2 0x35ddff7 8 0x12d020137020004]⟩,⟨2,0x31270c791933e982,0x20101000110,[.raw 2 0x3fddfd7 25 0x12f0214371430142e142c01280a231e22041d041c040d2315]⟩,⟨2,0xbd11bb6cf7abcdeb6,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0xe3e69f3a6a886a454,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013402]⟩,⟨2,0x10262ce5630dc8b028,0x1001010111201,[.raw 2 0x1f7757d 8 0x137020004012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11039.length) := [(0x96ef703fa05e08626,0,40),(0x29f5e1cc1e9a0c0220,4,29),(0x16cf400648c2a14938,11,14),(0x2bea4dd1e01ddc89c,11,38),(0x7616d6fa831524030,11,39),(0x6b00fd0e0df3eaaefc,13,35),(0x18dcf85d56f6809c68,13,44),(0x12ead7445db600a2a8,13,53),(0x15c85daa787d2fcd90,14,34),(0x3245f78d77822d0414,15,44),(0x130442318e1de584c8,16,35),(0x67b5526ae77485a58,17,54),(0xd350d0450b3421b00,18,24),(0xe6579a381d93f020,18,25),(0x13c6e034fcffb5cc28,18,32),(0x72f55659f97f1e1b8,18,33),(0x28cdc7a3f3a32fd4,18,38),(0x36dcbd5e351994e3a,18,47),(0x39affbb8202662ed44,18,50),(0x88b2a9ad191734b58,18,54),(0x3b7796d3da485d87f8,19,35),(0x1b33ccd60ed5b75400,23,36),(0x1794eb7b0998807078,24,24),(0xa716fb0e9e8b43e620,24,34),(0x35f304c9edc6bc628,24,36),(0xd8c8d2a87ed583128,25,29),(0x614a2732afcab3cc0,25,32),(0x4660e0e3fd5a1dc5e0,25,35),(0x34b2e8ed6f3b0f4e94,25,44),(0x164aae88b2650028a,25,47),(0x53784c1b536e9122c,25,50),(0x198d6f806359ad2e94,25,52),(0xa9c5b476663657d64,26,29),(0x6813e3fbfb16ffa04c,26,34),(0x3a378a5c2fdb3885c,26,36),(0x3acae4bc29eb628836,26,44),(0x87a7beff9d518de78,27,34),(0x1091bd2b55bb32f50,28,36),(0xebb607788112ce30,29,29),(0x8796f23ba7723e790,29,33),(0x3b0159c5e509ed0e8,29,40),(0x26662034e1a98c37fc,29,48),(0x45d60b45ed9b461e0,29,53),(0x1f5cf87be03c5de00,29,54),(0x1f3d87c933fccb74f0,29,55),(0x2d8ce8218392e98d90,30,35),(0x7d96f77bd05cda0ca,30,47),(0x1e72b9c844ec4d3638,31,44),(0x5dde9fd5d419e313f0,32,35),(0x3be15765dbe0648d68,32,36),(0xa35f48149c6d40ac4,32,44),(0x3715fac0e358e48bb4,32,50),(0x31de75ff2e21fb7988,32,54),(0x89a1e93b9afd7336b8,33,35),(0x7e21ef60da0615eed0,33,36),(0xa29795abfe48dc72c,33,50),(0x1a24e7e70bfc3e0ccc,33,53),(0x5f674c2c3727e38d0,34,38),(0x8524035250b875d84,34,40),(0x612b201dd1635b546,35,39),(0x3760933acd1317e076,35,50),(0x53277167a4f7d669c,36,38),(0x14e3c2963bb6d2495,38,44),(0x2594dc7e2ee042d41,39,45),(0x77bb809f80b7cc4d,40,44),(0x1edfd31f9dd0ee552,40,51),(0x45befe4c46ab3a2a,40,52),(0xbea106c32334fd35,42,46),(0x58174150c27655313,42,51),(0x5f8faef6946bb1affa,44,46),(0x672afb77f1ae0938a,44,51),(0x5a9aaeabb91be23e65,44,55),(0x453b9484ddce7c538,45,45),(0x240711204b7290dfc,45,53),(0x3c27817cf39633f536,47,47),(0x25cb11f6c67f9baeee,47,50),(0x475b92d3dc2df18ae8,47,53),(0x50a00fd9f8938609be,48,48),(0x5110c7c60528df2736,48,54),(0x2600f74fccab2e3bb0,49,49),(0x4d7a02fb2bbacaf782,50,50),(0x5110f450ee16b0972a,50,52),(0x46237d2effaf020eee,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11039 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11039

namespace W113Vega13.C00.N11040
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11040.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x508afdaee352cf7b4764fa,0x10011000211,[.raw 2 0x3df5ff5 8 0x133020130020904]⟩,⟨2,0x1ada7a18c11c491b82f806,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020134020904]⟩,⟨2,0x5a1247751da3b83ec50e50,0x2000100111100,[.raw 2 0x3fdf55f 25 0x134024b3719324b2c032802271e193c0e140d01c80b02ac13]⟩,⟨2,0x4a52e05f667b17f9dbb030,0x2111011000011,[.raw 2 0x3575ff5 25 0x4b3719324b2c032802271e193c0e140d01c80b02ac13013402]⟩,⟨2,0x47734bf114d6143ee16218,0x111011200011,[.raw 2 0x3575ff5 25 0x5370a35053105251e230a22021d041b04190a0b1915013402]⟩,⟨2,0x119e055da9f4b1ca70f2f6,0x11211000011,[.raw 2 0x3d75ff5 29 0x193705350a3305320a31052c041d021b04190818021714091e19013002]⟩,⟨2,0x2cf4271daf7a13606fad4e,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0xfd7703538430991177a6c,0x1100200111100,[.raw 2 0x17ff55f 29 0x13002193705350a3305320a31052c041d021b04190818021714091e19]⟩,⟨2,0x420b225b1322b8a675a4d6,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x90acd3df458ea54d20795e,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x46bd1f6072210c8a82c32,0x111201000011,[.raw 2 0x357dff5 10 0x1370209040134020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11040.length) := [(0x1220a91341ba436e4eb186,4,40),(0x39f4dd2edfcedae0050eac,13,13),(0x16440b6a36cfcf33b5330c,13,32),(0xb19e227a3cd87805dd66,13,40),(0x1f66d9617f7e917f574c3c,13,53),(0xe1a2f091f84698be846dc,14,17),(0x959aaddf9416bfeb4e45a8,14,53),(0xed2785a507f4c0b0c80be2,15,44),(0x63c6a0069989a610f99958,15,48),(0x599fc5a5f53756a3f9668c,15,52),(0xf350df4c5d84031463ca7c,15,54),(0x12b5912cf87ac7d952af4,16,51),(0x338fd09f90452c07c4dc40,17,17),(0x93705208078b720d123ca0,17,50),(0x31089ae1d50724b8ac9d00,17,53),(0x2b15575d66f568eca6e158,18,29),(0x896838c374295e164455c,18,46),(0x1fb1c216e77a12ea5c2d7c,19,32),(0x2e21fde142850b45bf59d6,21,50),(0x8dcc9f372346bc1b37ca4a,21,51),(0x2790f77cdd4912136f9ca8,22,25),(0x367e9a3412bf92e5f17ea8,22,31),(0xfd3d67a6315bd0cacecd24,22,46),(0x39e6b235c9ea5f09b6ad26,22,48),(0x43583fe5de4eacb483632e,22,50),(0x10eb38c2eff26a9752b35aa,22,53),(0x1639de5e13559b7cd32ea,22,54),(0x1f449ec6f680e25b0ba3b4,23,29),(0x2f4773e07acb86965d0150,23,49),(0xc5e677babf88a4436144,23,55),(0xbb47080a95ba0a4de83e30,24,24),(0x4cfbe662403760de00bfac,24,29),(0x486577d43bc4c96a80468,24,39),(0x123ee2965b6809191a63140,24,49),(0x3d857a7499ca9a531136dc,25,28),(0xada84ce6dc477026692dfc,25,29),(0xd7858789e4418b979f2c4,25,32),(0x21d59eda15da6059f4b180,25,33),(0x16f8da680de867a38275f3c,25,35),(0x1d091adcd8b58d7c97126f4,25,44),(0x33b393613e9dda71c3600a,25,51),(0x76df53f499ed6bc0bb6884,26,50),(0xa2e36558c807373c4ae66,26,54),(0xa19100c0624348b7f4c880,26,55),(0x18b74fc61d29a2f203a6b34,27,55),(0x1f296637e8c56856e433d0,28,50),(0x60f0e595ffc09974d2f3ca,28,54),(0x2a383843ce6df683d31fc8,29,30),(0x980cb9504b5f7a81fffae,29,40),(0x3353f3cb765dbf6358b186,29,50),(0x157eced7b47112dba45487e,29,54),(0xe9a08f1c667c375748b820,31,35),(0x38ffd73e99bf7e814cd5ea,31,44),(0x6002e0bd8eb375504edea6,31,51),(0x29766706b23eff1749f448,32,33),(0x761ae7af055ca1dfbfe1a,32,40),(0x99291c18bee096cb6fc2,32,41),(0x3a10a633bdb834d7e37140,32,44),(0x411aaef0819c7849714c044,33,35),(0x2019b34ecddb008ea92d2e,33,44),(0x2c7a8bd1f3bad893b21bf4,33,50),(0x11ef28d4139d0a135ad0bbc,33,53),(0x3539e45a9a8f6f63e5bd49e,33,55),(0xd0c4a4f997e9ac99a98d4,34,40),(0x2b050b75746d28b0a28436,35,39),(0x28b88be2d6889a3a1765dc,35,40),(0x481dfc342ad2e90f959552,35,41),(0x35475395d2432596c69792,35,42),(0x7cc8047c7a216a9f146de,38,44),(0xd6f2f5d2baa55ce3d2aea,38,55),(0x396c22edcf516150964b4,39,51),(0x5425cd58ebfd20c02776,40,40),(0xae53b37e931cb87359f96,40,44),(0x1f2a8085c0154b9402f4fe,40,51),(0x3c964a575174f2662e967,40,52),(0x6cf645571333a35ec88be,40,55),(0x109e11f9e0895d4c7a1d4,41,52),(0x7a55d62d7fcca8ea1242c,41,55),(0x2020ccc83f752ec75557,42,46),(0x8f95ebe88321a0e998f61,42,51),(0x72d1732cad2a0788298beb,47,47)]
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
theorem conclusion : AffineWireTree.Solves t11040 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11040

namespace W113Vega13.C00.N11041
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11041
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11041.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2131f,0x2000100111100,[.raw 2 0x3fdf55f 35 0x1340219360196327d2e01962c012a042832240a1d0a191e130a12320e03900b03a91b]⟩,⟨2,73137,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020134020904]⟩,⟨2,6314,0x11011000211,[.raw 2 0x3d75ff5 8 0x133020904013002]⟩,⟨2,0x3fc13,0x2111011000011,[.raw 2 0x3575ff5 35 0x19360196327d2e01962c012a042832240a1d0a191e130a12320e03900b03a91b013402]⟩,⟨2,0x1971b,0x10011000211,[.raw 2 0x3df5ff5 8 0x133020130020904]⟩,⟨2,41743,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,40909,0x110102000110,[.raw 2 0x35dffd7 12 0x12d02013601350134020708]⟩,⟨2,44071,0x10110201100,[.raw 2 0x3dd7f5f 27 0x131020a3605350a300a2d052c0a23021d021a04190213140b1417]⟩,⟨2,52708,0x110110201100,[.raw 2 0x35d7f5f 27 0x131020b040a3605350a340a2d052c0a23021d021a041902131415]⟩,⟨2,89462,0x1021010111001,[.raw 2 0x1f7757d 14 0x1360131012c020b02040a012d02]⟩,⟨2,0x24b3b,0x110102001110,[.raw 2 0x35dff57 12 0x1350134012d060136020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11041.length) := [(10797,0,0),(21760,0,1),(21721,0,2),(21805,0,3),(21475,0,4),(21639,0,5),(21680,0,6),(21417,0,7),(21720,0,8),(21705,0,9),(21814,0,10),(21703,0,11),(21668,0,12),(10623,1,1),(21224,1,2),(21360,1,3),(21933,1,4),(21826,1,5),(21840,1,6),(22162,1,7),(21380,1,8),(21627,1,9),(21814,1,10),(21683,1,11),(21849,1,12),(10642,2,2),(21393,2,3),(22090,2,4),(21832,2,5),(21808,2,6),(22172,2,7),(21427,2,8),(21465,2,9),(21898,2,10),(21669,2,11),(21831,2,12),(10307,3,3),(21572,3,4),(22027,3,5),(22044,3,6),(22063,3,7),(21117,3,8),(22383,3,9),(21268,3,10),(21675,3,11),(22016,3,12),(0x1ef2f2,3,44),(0x52e7a,3,47),(10452,4,4),(21778,4,5),(21759,4,6),(21002,4,7),(21644,4,8),(22255,4,9),(21447,4,10),(21692,4,11),(21775,4,12),(0x11f985,4,34),(10804,5,5),(21556,5,6),(21577,5,7),(21882,5,8),(21507,5,9),(21746,5,10),(21670,5,11),(21599,5,12),(10766,6,6),(21574,6,7),(21929,6,8),(21477,6,9),(21742,6,10),(21665,6,11),(21564,6,12),(10430,7,7),(21869,7,8),(21772,7,9),(21747,7,10),(21683,7,11),(21579,7,12),(0x46f27,7,34),(0x429c8f,7,44),(10680,8,8),(21997,8,9),(21619,8,10),(21730,8,11),(21890,8,12),(10408,9,9),(22318,9,10),(21684,9,11),(21511,9,12),(10542,10,10),(21691,10,11),(21744,10,12),(0x11d8cf,10,51),(10851,11,11),(21666,11,12),(0xdec1f,11,33),(0xb78aca,11,35),(0x9740f0,11,36),(0x2eb50b,11,44),(0x129573,11,45),(0x2c7f5b,11,46),(0x147d35,11,48),(0x100ec2,11,54),(10797,12,12),(3132,13,29),(0x59373,13,44),(26666,13,54),(0x8e70b,14,53),(0x69d15,15,34),(0x1a859,15,44),(86977,18,29),(0x29163,18,44),(16779,19,29),(0x46d75,21,51),(7700,24,25),(0x1075d9,24,34),(0x44dac,24,36),(6620,24,53),(34707,25,26),(0x4c2ba,25,29),(67757,25,34),(0xd8424,25,35),(0x3b7b8,25,44),(0x613cd,25,52),(0x5573a,25,54),(0xccd98,26,34),(0x3f41d,26,44),(0x35397,26,47),(0x21620,27,35),(0x3e570,28,44),(83764,29,30),(61746,29,31),(3942,29,33),(0x25e42,29,36),(30589,29,40),(0xa0d23,29,46),(21756,29,48),(41827,30,44),(0x45aa1,32,34),(0x639e9,32,36),(0x98dd8,32,53),(0x4f4f1,33,45),(0x9c559,34,35),(69868,34,38),(0x19af6,34,50),(0x3e821d,35,36),(9763,35,40),(0x1ed93c,35,46),(0x135f6a,35,50),(0x323c58,35,53),(0x183604,35,54),(0x282db1,36,44),(0x35dc54,36,46),(0x341acd,36,49),(0x483e91,36,54),(10078,38,53),(6305,40,51),(9552,41,51),(0x19b264,44,46),(0xde0b3,45,46),(0x4f880,46,46),(0x9825c,46,54),(0x85bf7,47,53),(0x83a16,49,51),(0x6312c,49,53),(0x4f5c8,50,54),(0x10a698,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(676,![8,-23,-28,0,40,1,1,34,-4,-28,19,0,1]),(740,![23,21,18,7,26,-10,-10,27,17,11,-40,0,-10]),(1620,![5,-15,-11,-40,-4,13,13,17,-21,29,-19,0,13])]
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
theorem conclusion : AffineWireTree.Solves t11041 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11041

namespace W113Vega13.C00.N11046
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11046
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11046.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1f5a3d8edb4fcba4ece6,0x111021000011,[.raw 2 0x357dff5 8 0x134020138022404]⟩,⟨2,0x55d7a22cec6674ae3c4c,0x1020010000111,[.raw 2 0x1ff7fd5 21 0x13702053505320a230220021d021c021802120a11]⟩,⟨2,0x1126cea4cbd1ff461278,0x1001010111200,[.raw 2 0x1f7757f 8 0x13802012d020004]⟩,⟨2,0x227d0cd296b53517f688,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013402]⟩,⟨2,0x2fe70f3467c2bf33efd4,0x10011000211,[.raw 2 0x3df5ff5 8 0x133020130020904]⟩,⟨2,0x7be315386ec1990645c0,0x110101000210,[.raw 2 0x35ddff7 8 0x12d020138020004]⟩,⟨2,0x18151ddcff1c2014cc0c,0x20101000110,[.raw 2 0x3fddfd7 29 0x12f022838283614351430142c032846230a220c1d0c1c081a040d5519]⟩,⟨2,0x4fae5c9ae7e5a249ac4,0x110101000211,[.raw 2 0x35ddff5 8 0x12d020004013802]⟩,⟨2,0x1544a052d799dd261308,0x1001010111201,[.raw 2 0x1f7757d 8 0x138020004012d02]⟩,⟨2,0xa186b5234f7c53da618,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x53d9bc07f8960b2f964,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13002013402]⟩,⟨2,0x1c25e89bc2a5c83fe3f4,0x1100100211100,[.raw 2 0x17dfd5f 23 0x1300219340f310f2f0a230a22041c0a19041602122313]⟩,⟨2,0xa58b11dd5474b5633aa,0x11011200011,[.raw 2 0x3d75ff5 23 0x19340f310f2f0a230a22041c0a19041602122313013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11046.length) := [(0x32affac11ed9f4c0a66c,0,40),(0x1c7aeeb799b8ff6084e0,3,13),(0x1652d9762c4692825a308,3,32),(0x6b12f6dbb4e7b04d2248,3,33),(0xbd8f8aae6d26997c638,3,39),(0x4f7490a085e2716ff4b8,13,25),(0x1b3161e1e298eaba1aa8,13,35),(0xfaa3f768338747bbcaa0,13,44),(0x8a6989a4e361799bfb46,13,48),(0x3cd105511d503861f558,14,36),(0x7095af648f86ece9f8e6,14,48),(0x44df17d8fedc61dc971c,14,53),(0x46181b89e1c146b6b510,15,44),(0x6bd8c487519b433ce37e,15,48),(0x73fae3196feb25d3be4,16,51),(0xc6aa39135e16cc00a36c,17,50),(0x6f14f8e4819882753034,17,53),(0x3d2a7f9699f8088d208,18,18),(0x3656ed4860c75caeabe0,18,25),(0x25e09dc9cae2c3582350,18,29),(0x4810575f0b8f1bbd184,18,40),(0x2d38713d07178fd298fa,18,45),(0x8c88b9b689ec1e5c26c2,18,47),(0x1d0e3dc3695cfcd5818c,18,50),(0x30fd355895255c4ddb7c,19,46),(0x27586336ee06fb45f88,23,29),(0x51f8393c4aeae3fbb368,24,24),(0x45c62b7d0d6236ec2340,24,29),(0x196d16630f14c11f966a0,24,34),(0x43ce325eaf596f02c4,24,40),(0x57267f08cc485cc3660,25,25),(0x2d18f673ecee74681af0,25,29),(0x78af807d7be46b709990,25,32),(0xc2564745757718940c0,25,33),(0xb9c7bec9bd673e6d0ae8,25,35),(0xc8c3535f7203bad77d68,25,44),(0x42419262dab664c8b7c,25,56),(0x22b477b919fefe8520b80,26,34),(0xc30e6c93ed29747eebec,26,44),(0x239fde87f034905cbf96,27,52),(0x21dfce02e7bb72dab938,28,29),(0x76d7691ffec99b7c1a74,28,53),(0x83ddbc8cf942b749dee8,29,32),(0x5bd400eb961371516dc,29,40),(0x4c51eca30c1c6aa1f76e,29,52),(0x63c7d3eed67b1419e868,29,56),(0x238f7524717666f5edb8,30,35),(0x2cf72b930c811427e3d4,31,44),(0x98cad9f0a987b03c9b4,31,47),(0x338ecb93e5ecc7961c0,32,32),(0xa73544979e5d86a29e38,32,35),(0x5018de59564128d4cfdc,32,47),(0x39f00744fe261b4e8558,32,53),(0x1e231df7d623ef1dcaf28,33,35),(0xcbcc0b10004138bdfd30,33,36),(0x277b51650381cf266094,33,44),(0x847549f7bdb9c60e1068,33,53),(0x254e4aedd0ded6699c90,34,38),(0x281833499a9261f47784,35,39),(0x130e1e876aeface100b4,35,41),(0x760e5f8785464f73858,36,40),(0x29041a673955ca7b9d2,38,44),(0x87648a6ed3f338cfd2,38,47),(0x7f697fb83d58f156475,38,48),(0xeeac0d3298e3dddd6f0,38,53),(0x24102285c69df279305,39,46),(0x425d2c3bb7f3908f5fa,39,47),(0xca99d1d32b064284021,39,51),(0x6b1822f2ffa9c2d1308,39,52),(0x63ec9a845a3cfe08cd2,40,47),(0x185c2730621afe302450,40,49),(0x19fd3238db9d023bfa90,41,51),(0x178ae579a9cc7f9691702,44,51),(0xd56ecf66588f5c90a6a0,47,50),(0x2401738232b445f1365fe,47,51),(0x5b1a3e317c140a993d2c,49,49),(0x831834234c07825075c6,50,51),(0x105a10a22ca538ecc8dc5,52,52),(0x73b74d250fc033068970,55,55)]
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
theorem conclusion : AffineWireTree.Solves t11046 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11046

namespace W113Vega13.C00.N11047
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11047
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11047.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x64336d81fefd08012e,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013002]⟩,⟨2,0x5ea35ba70435c83e56,0x1020010000111,[.raw 2 0x1ff7fd5 21 0x13702053505320a230220021d021c021802120a11]⟩,⟨2,0x1b210826e1c798f4c4,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0xcc21e41ee2c0bed3ba,0x110201000011,[.raw 2 0x35fdff5 22 0x13802012a01290128012701261421141a461801af11]⟩,⟨2,0x6ebb4d75aeb8587dca,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0xb0ce584b56d72fa166,0x10011000211,[.raw 2 0x3df5ff5 8 0x133020130020904]⟩,⟨2,0x3fc084708aea9d0858,0x11011200011,[.raw 2 0x3d75ff5 23 0x19340f310f2f0a230a22041c0a19041602122313013002]⟩,⟨2,0x33350a6900e740041e,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x10f9d4ceafeaec9d06,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13002013402]⟩,⟨2,0xb9bb12ebdae3b37c2,0x1100100211100,[.raw 2 0x17dfd5f 23 0x1300219340f310f2f0a230a22041c0a19041602122313]⟩,⟨2,0x259a3b51f400380582,0x120101000011,[.raw 2 0x37ddff5 21 0x1380205370a2c14230620021d0818020e020d0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11047.length) := [(0x6ceb940f42628d2b24,3,14),(0x1d7efe85ebd77a8ae4,3,21),(0x17215c7cbe501c6c69c,3,22),(0x335eee931badcd8c5dc,3,33),(0x131b8131844806b2c,13,13),(0x9a938893d7ff5bb1c,13,33),(0x11ff95d1ca29098413c,13,44),(0xd7b08736b9ee59dece,13,48),(0xdfb6b7912405b5868,14,25),(0x19f3fc8dd287199f8c,14,56),(0xe69b798028316495e4,15,44),(0x1aff652555fd18a8d6c,15,48),(0x7341ba8986b3350f4,17,25),(0x895ea1d239bb6bbac4,17,50),(0x11359154d9054d90a8,18,18),(0x2addda52b91aaabe9c,18,47),(0x5fa2e6beba6362ccc4,18,51),(0x3b3b56424494039270,21,25),(0x406594a6f3475dffcc,21,35),(0xeccd5afaa84adc3e64,21,50),(0x15b0ec663299919ecb6,21,51),(0x96dd48537314cf5b60,21,56),(0x13aef438fab9a2e504,22,25),(0x5c7843f46f8f58e668,22,32),(0x8c07c933b17fbc2ee4,22,35),(0x926f7cc9da73a744,22,56),(0x1bcf53a0ffd5d8b8b8,24,24),(0x2d8ec4e089f097f41c,24,29),(0x13c0806a2e36e9666e,24,38),(0x203b1421e1bd6634e,24,40),(0xfee459982592651b38,24,52),(0x225e1a8345ce9a33f78,24,53),(0xdbe8ef1b41fdd6d074,25,28),(0xd6a47678ce9ea07f9c,25,29),(0x593d49c4539872299c,25,33),(0x1705fcea75c34cd212a,25,44),(0x1470cdcb08d3ebd7e7a,25,55),(0x16f8c9b174b4bcd3a5c,26,35),(0x15517bfac2149f26d74,26,50),(0x5588a8d55ce781ca40,26,53),(0xa566f87f3be124170a,27,52),(0x12302ee64e3027fffb2,27,53),(0x3c76af571e8cf5be8c,28,52),(0x854c412a17470a0294,28,53),(0x5f4e6b0dfa51fce83c,29,32),(0x184b96903ed67e53c8,29,40),(0x12c91af402984f8efec,29,52),(0x1b9815e3e921f0bd3dc,29,53),(0x367599c73ba9ba5314,30,35),(0x4f099fc4c92592ba444,31,35),(0x14a2d981f99e1c7aece,31,44),(0x59d563ec316038cdac,31,51),(0x92afa3ee770895f156,31,55),(0x86d336cf6a7166caec,31,56),(0x1d5c32284e2bab96cc,32,32),(0x8cdd27d94b015e652c,32,33),(0x46bff04d96b2b5ff9e,32,50),(0x2557db1d7a3d4794b3c,33,35),(0x446555b9f5e0ad2e26,33,44),(0x9dcb79de7c51d5cf34,33,50),(0xb0de35f8af6aab4ef6,33,51),(0x458f9065cb2c4718970,33,56),(0x1367c14c3ea3bdf768e,34,53),(0xbfd15ef17bf1fe42a,35,38),(0x121921cd58c433a50a,35,39),(0x71cb34dd736236c7aa,35,41),(0x623a44b7b91294840,38,48),(0x5efa795f17701c0de,38,50),(0x17e16b2fa292c911ac,40,44),(0x3d07b85a17847b0cd,40,47),(0x2a7859616835f9ed3b,40,49),(0x2cca64dac43f3f6d05,40,51),(0x8f25dcd7ffe7daa871,43,51),(0xdf651906693f938188,44,46),(0xc0e21b10a83b708237,44,51),(0x146c5746b80ad29a624,47,47),(0x812ee26b469c25fd97,49,49),(0xeb9192c5384450ca42,51,56),(0x6571140700a4f5b8bf,53,53),(0x1eeec69f0bb4738c6a3,53,54),(0xfbb18f0a85882f756a,55,55)]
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
theorem conclusion : AffineWireTree.Solves t11047 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11047

namespace W113Vega13.C00.N11049
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11049
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11049.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1ea85087dbc30056df565e252,0x1010010002111,[.raw 2 0x1df7fd5 10 0x1330130012c06013702]⟩,⟨2,0xd27e07f00aecc12bb7de082a,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13602013702]⟩,⟨2,0x3f3e9c057258b82ab26aee36,0x10012000111,[.raw 2 0x3df7fd5 26 0x1330219383c3755323c30012901270a200a1a3612141101dc15]⟩,⟨2,0xa00af20371e8115bae299080,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013002]⟩,⟨2,0x9a271496f35cc7c8ebc1efa6,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0x7b2eea5733c9fe6951c2ab94,0x11211000011,[.raw 2 0x3d75ff5 23 0x14340f2f052c0a240a22021d041804170a001413013002]⟩,⟨2,0xf6f8524f4b33b43827e874ec,0x1110010000121,[.raw 2 0x15f7fdd 25 0x136020a382d37282f0f2c0a240a230a220a1a061904122815]⟩,⟨2,0x4e4f62d4ee3aae62b61cb0a90,0x110101000120,[.raw 2 0x35ddfdf 23 0x12d020a3805370f2c0a240a230a220a1a061904122813]⟩,⟨2,0xdf086b51e9a01ace42a6ac20,0x1100100211100,[.raw 2 0x17dfd5f 23 0x1300219340f310f2f0a230a22041c0a19041602122313]⟩,⟨2,0x1492e4109632d6992e6dd04e2,0x1100100112100,[.raw 2 0x17df5df 10 0x1300201370133012c06]⟩,⟨2,0xa6715ecfc63417d0079391be,0x1001010111021,[.raw 2 0x1f7757d 23 0xa3805370f2c0a240a230a220a1a061904122813012d02]⟩,⟨2,0xe284eea6f8979910a85f6984,0x1010010200110,[.raw 2 0x1df7fd7 14 0x133013201300222080137020004]⟩,⟨2,0x692ec2d37de1d933f2bcc1b2,0x1101010111021,[.raw 2 0x177757d 23 0xa3805350a2c0a230a22081a061906123c0b2313012f02]⟩,⟨2,0xbfd19f32dc71e750d873ef2,0x101102111000,[.raw 2 0x375f57f 10 0x1370201330130012b06]⟩,⟨2,0x501a3479826b7680e055af72,0x1101102111000,[.raw 2 0x175f57f 26 0x19383c3755323c30012901270a200a1a3612141101dc15013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11049.length) := [(0x182d8a6a7f4d4fd27c8066af0,13,25),(0x14934c0365e815988902d4340,13,26),(0x512cbaad5f158c987a8c919c0,13,44),(0x33baa03972d762c773cdd44f4,14,53),(0xafbef9fc62a464cb5d5ed860,15,26),(0x13c02efadc8eae1d6b3c461f0,15,44),(0x19bbe2293edaf04a371b322ee,15,54),(0xcff2c0063d2a11efe9625684,17,55),(0xc4fcd2f568da392191e80558,18,18),(0x433ca7a83c88b329713a9d18,18,25),(0x2914c81dfc25d43582732e46,18,40),(0x22dbd15641dfbbd6ff85fd624,18,50),(0xd0dd7a5f771295cd3423dbac,19,35),(0x23a1c10576bd01be76630c8ec,19,48),(0x8df971c7b802f37df0d782f04,20,51),(0x5be13e15ae05d1b441fec1c4,22,26),(0x1cd9fc7988c30be52b7679720,22,35),(0x222541f49a97332ce07894c6,22,51),(0x178d1ea4649f70516630ee6ce,22,56),(0xd80fa5fc9ba74a51d39c4ff4,23,35),(0x112ba025f8b7df70c64b21a10,23,50),(0x1bdc47a8ddd8d9972eaf95d60,24,24),(0x7f47ba569384325d41af3a8c,24,29),(0x453cc6792210a238d9db8640,24,42),(0x46cdad00575f724db6f1f71a8,24,53),(0x3ee635f645c0e5a7661a14176,24,54),(0xb48241738837c27530b114bc,25,25),(0x2585ce214421e7f0c96e452c0,25,32),(0x72b96e015c203786d04c28ea4,25,44),(0xcc5b405895fc47bfbcc587f0,25,50),(0x3b58b63781ce626b6bc9f9e0,26,26),(0x147ab9ad78063df236e44bb224,26,35),(0x581a06d781f8dbb277c38e88e,26,44),(0x1e05101d2c83cc0f310fa4bac,26,50),(0x466ee24db15ed46ea0f800f6,26,54),(0x12f94468f43a51cf9555c87d2,26,56),(0x2c0d9a39c35998d509743c008,27,29),(0x1861861d0d36b497697c9fca8,27,34),(0x18faf8f8c2d785104038580cc,27,49),(0x29e99b0f6e4e53c7386e5e998,27,52),(0x177e0771be57a0dacdbcf1764,27,54),(0x2f65af74ccd84630c8e02d8c4,28,34),(0x2386f953d07951f6e19d9304,28,35),(0x33324e974041e24b686227932,28,49),(0x28a9e3c008c465f1bd9fa344c,28,56),(0x1a7307e1875c37386725e450,29,41),(0x4a27c91295112531f84e27c,29,42),(0x22b93c196b856399b4af0ae,29,49),(0x37fb00da30c1fe04a3e53e1de,30,44),(0x20fb0be90906e57945393810a,30,47),(0xa13f07bf4d5374598a04ac36,31,44),(0x11982477800dd3fba460bf976,31,47),(0x4a0a084627b41cff56bd55524,31,54),(0x1fac9d5871cd28a51cd6d836c,32,44),(0x6950e41cf07ab130b3e0b083c,32,56),(0x1bc15636f7a178f9aa0fac2cc,33,35),(0x690ce97cd3255fb7cacdd348,33,47),(0x83c6e6e070792d5070685b0c,33,49),(0x3b130c076b3de0fedfa95564,33,51),(0x104180a7a7f9e70991eed06ba,33,56),(0x1b8079279d85dcc4834b375c6,34,38),(0x471a54228b4a8b5a20de4578,34,42),(0x73892b84fd839af0d9e748,35,39),(0x9103b2047b83fd184a6ed99e,35,41),(0x40565f7697bc362e3d1eb68c,38,44),(0x80e19017e6c6e8a8c5f6f7ac,38,47),(0x13c7369f35f903118c5c70b5c,38,55),(0xd2ed1b0a4c7fd4b880a1571,39,47),(0x2160159a3d5bc217cc1dcfc,40,40),(0x12a0af84f191905a4b9e639c7,40,51),(0x7bf03e4399000f4e60de91c7,40,55),(0x87b963ae868846fc3707391,40,56),(0x256cc0a5315a6769fc68767f,41,48),(0xfd91b4944be4b77a02ef693c,41,51),(0x7f55ab1a2d42faaa5fbd625d,42,47),(0xef184057f1bfbc0523ae471,44,46),(0x54f93288e9115686e63dded41,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11049 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11049

namespace W113Vega13.C00.N11050
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11050
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11050.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x145f9c6cbee3d1f0,0x110011000211,[.raw 2 0x35f5ff5 25 0x12e020a38053714300a2f0f2c0a230220061d021a0a181e15]⟩,⟨2,0x2f4aee30a4ee0ee8,0x1010010002111,[.raw 2 0x1df7fd5 10 0x1330130012c06013702]⟩,⟨2,0x45675100b7c746f0,0x1012010000111,[.raw 2 0x1df7fd5 27 0xf3823360a3405330f2f192c142302200a1d021a10182d17013702]⟩,⟨2,0x8cc06a5745fcdb0,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13602013702]⟩,⟨2,0x1d1802bb1e91760,0x110211000011,[.raw 2 0x35f5ff5 27 0x1340224040a38053714300a2f0f2c0a230220061d021a0a181e15]⟩,⟨2,0x1fb66692f272bc0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13002013402]⟩,⟨2,0x2765048f6298b70,0x1100100111200,[.raw 2 0x17df57f 27 0x130020f3805351e3419330a2f0a2c0620061d061a0a18020e2d17]⟩,⟨2,0x13a68e6d27b031f0,0x110110201100,[.raw 2 0x35d7f5f 25 0x131020b040a38053714300a2f0f2c14230221061d0c191e13]⟩,⟨2,0x167bac353618d9f0,0x11211000011,[.raw 2 0x3d75ff5 27 0x53805350a340531052f052c0a24041d0219021802170f17013002]⟩,⟨2,0x15bc50f02b9e6888,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013002]⟩,⟨2,0x56be46a5b79a480,0x1002100111100,[.raw 2 0x1fdf55f 25 0xa38053714300a2f0f2c0a230220061d021a0a181e15013402]⟩,⟨2,0x213e560daee28af8,0x11011200011,[.raw 2 0x3d75ff5 27 0x53823341431142f052c0a231422021e081c101904163717013002]⟩,⟨2,0x4654a8f511d5a030,0x110110001120,[.raw 2 0x35d7f5f 23 0x135020a38053714300a2f0f2c14230221061d0c191e13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11050.length) := [(0x1ca11746c9356ee0,4,24),(0x3a73210042e3f510,4,49),(0x2aef57b7a30b7ee0,13,26),(0x103a279b8c4b48a0,13,35),(0x36b5ec7c17cf410,15,29),(0x27d436b60996c610,15,51),(0x182f967a431270,15,53),(0x4d3fc9d28aef368,16,29),(0x464803d7cb0c6d60,16,48),(0x5010b3961f518988,17,55),(0xdd83d53d8aa8a8,18,48),(0x1ebcadd1887c1734,19,54),(0x568e8baad07e74d0,20,53),(0x3c24ac5196797e40,21,53),(0x744b2b8e4edbffa2,22,51),(0x40cccc39e9edb690,22,53),(0xb17a5781ad155768,23,44),(0xea2ea08762bc0e0,24,24),(0x1bfb562f032fa720,24,26),(0x17d5b0deefa70cf8,24,44),(0x61b1219ceb584190,24,47),(0x4b7c1bf173020678,24,53),(0x4656959543435bb0,25,29),(0x6a785741953770b0,25,35),(0x3894e7bbeb6b7a5e,25,51),(0xbca0df31ac328960,25,56),(0x2bff443aaa353050,26,26),(0x18985e8dad9d9cd50,26,34),(0x1e9ecd0a07f0a780,26,35),(0x7837233c487ad8,26,38),(0x167ee6cd0b8b3fb8,26,46),(0x609c1bd958173af0,26,47),(0x10a18b42ab63ce610,26,50),(0x8a7bbc9dcebc7b84,26,51),(0xc7f0f6c1721ed8ac,26,54),(0x103a279b8c4b48a0,27,35),(0x481754edaa28ce58,27,44),(0xd3ce32e314eb1c8,29,30),(0x1a6f67a9006ae740,29,33),(0x25f0e503e6f2200,29,40),(0x81d4d50aedaabc8,29,41),(0x5c191dd603fba380,29,44),(0x18ad3cfcd230d168,29,49),(0xba3cadbd2c85f780,29,53),(0x16a1adb58bdf5696,30,51),(0xa18ebb580fd17cb8,31,44),(0x103d0685d04c2707e,32,51),(0xadfbc13be7de8530,32,53),(0x596363c5603b4110,33,34),(0x9f1c11bd2941150,33,36),(0x51ce5af5a31f99c4,33,46),(0xa77a6797f4e1f6fc,33,51),(0x301c44a2d2ea00,33,53),(0x41b838f8047c81f0,34,34),(0x2aa779e01f1c8428,34,40),(0xd886fec577dab768,34,44),(0x134656f940a946990,34,49),(0x15e31d68a285c6b0,35,41),(0x4bf7a86bd13c6544,35,54),(0xbaaf8453bf7110b8,36,44),(0xc359831921a4a35,38,51),(0x5b664d2afb362ec,40,44),(0xd03fad461272c5c,40,48),(0x606df0c0e78603f,40,51),(0x2b1994894037093b,41,51),(0x1fb66c35270050c,41,53),(0x308db7073265d629a,44,46),(0x634c2e79f81e10e0,44,49),(0xdacd7ce2ec17d708,45,45),(0xc878966f1e3741e,45,54),(0x1b331da0df553fb10,45,56),(0x206bd497fb5e65c0,47,52),(0x1dbc21994a61e6876,47,54),(0x16626e08449315240,48,48),(0x10c0ad2764699beba,49,51),(0x29589396abcc2147,51,51),(0x7e0b23d3f0622a70,52,56),(0xb5f904e89202efac,54,54),(0x1730bbb8a2490026,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t11050 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11050

namespace W113Vega13.C00.N11052
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11052
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11052.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0xdc381b7689e528,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137020404013402]⟩,⟨2,0x2cc56be58bbdfc,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13002013402]⟩,⟨2,0xcbeaf166aa7448,0x1010010002111,[.raw 2 0x1df7fd5 14 0x1330130012c0601360134013006]⟩,⟨2,0x21b6c5f89593fe,0x10011000211,[.raw 2 0x3df5ff5 8 0x133020130020904]⟩,⟨2,0x12591ccb7325f8a,0x110012000111,[.raw 2 0x35f7fd5 23 0x12e02053605320530052f052c02200219021804120f13]⟩,⟨2,0x847ec3ae0ad192,0x1000210101100,[.raw 2 0x1ff775f 22 0x13702012a01290128012701261421461d141a01af11]⟩,⟨2,0x690fa4d4d4852,0x1010010200110,[.raw 2 0x1df7fd7 18 0x13301320130022208013601340130020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11052.length) := [(0x37ec5b1dad1d64c,0,25),(0x2efcd673d8b40d4,0,53),(0x189cf87a8ad5356,2,53),(0x21dc32d8999bf8,4,33),(0x9a57dfb6e626b0a,9,45),(0x2883738cf2db5ee,9,47),(0x7255107c6f5f28,13,44),(0x10097377605314,14,26),(0x1b0104349750bf4,14,35),(0x250b4afe03b2d8c,14,52),(0xd9f99052891e4c,14,53),(0x26a5191303370,15,48),(0x347f5af68126c6,15,51),(0x1431bfbb218ce88,16,48),(0x26ef2e59e61142,17,47),(0x1d10e945ef16318,18,44),(0x898d5aad1199fe,19,54),(0xdce4d36dd58c54,22,35),(0x5b4f306bcdc0c6,22,44),(0x17ae971adf16484,22,53),(0x8a6a9b45edd944,23,35),(0xf5d0f94f88ce8e,23,48),(0x7c5e60e1095360,24,26),(0xcb9acc69946398,24,34),(0x126bf6b153dfd6c,24,48),(0x38adfcec8248a24,24,53),(0x543e4c350c30ac,25,25),(0x9c244a9ed1c5e0,25,29),(0x332e13b0db284b4,25,44),(0x51cdb1ace6c862c,25,48),(0x3e553df3d0d4b1c,25,51),(0xfe8979938b8d06,25,54),(0x44078c834057210,26,34),(0x22a0bc64ee676b0,26,35),(0x17d1fdc5ecc23aa,26,47),(0xd29bbe849e79ae,26,49),(0x1eacc4922301532,26,50),(0x19db8c04cac706,26,51),(0x130902b0349fe68,27,35),(0x342250911c23e2,27,53),(0x66c0d41ff55a58,28,35),(0xe1fd125906c962,28,53),(0x1747edec6237b4,29,29),(0xace50785c58a0,29,32),(0xa735f2c422f768,29,33),(0x4878e8ccb57359c,29,34),(0xf128522ce8e200,29,35),(0x1784914d069e450,29,36),(0x8ead83382658c,29,40),(0x16b0b57af77a190,29,53),(0x2880f820af4a148,29,54),(0x148ee1b41db6430,30,48),(0x15f51d91e07dd80,31,34),(0x1af2fe686a77900,31,44),(0x2aec967efc8281a,31,51),(0xb67525d07dd076,32,54),(0x3156f32548bc820,33,35),(0x2963b3f8fcc9744,33,44),(0x4f062b6572714d2,33,48),(0x1193f9431b911f2,33,51),(0xb3c836742da7ae,33,53),(0x69251ed8c378a0,34,40),(0x55b0e507274994,34,41),(0xe282532c1b236e,34,49),(0x2a53b0186f2734,35,38),(0x593bb6640d462c,35,39),(0xb7c182a03fda4,35,40),(0x1aade5dc179ae38,36,36),(0x1eb98be2519303,39,48),(0x4553c5c824f16,40,44),(0x5b8fc91f1a23e,40,51),(0x6f8f811b3f2978,40,54),(0x2e49578cff6815,41,44),(0x65a74928c8b88b,41,48),(0x92e2c9465e55e3,41,51),(0x14fd066c6442d5,41,54),(0x603a3fdce38eb,42,44),(0x3fef39a439c9fe0,45,45),(0x142b16ac2ca7890,47,52),(0x45fe460e72acc3c,47,54),(0x459c8a686de48f3,49,51),(0x1f05e91925f4ad2,49,53),(0x1bb9766627eeabf,50,54),(0x63a2102707499c8,51,53)]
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
theorem conclusion : AffineWireTree.Solves t11052 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11052

namespace W113Vega13.C00.N11053
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11053
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11053.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xb73c40e8cb412cd46a8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13002013402]⟩,⟨2,0x685a7646b42eababb72,0x10011000211,[.raw 2 0x3df5ff5 8 0x133020130020904]⟩,⟨2,0x1915b15218b0c4c63e14,0x110012000111,[.raw 2 0x35f7fd5 23 0x12e02053605320530052f052c02200219021804120f13]⟩,⟨2,0xfbbec019f4fd4c6314c,0x1100100112100,[.raw 2 0x17df5df 10 0x130020136012e012c06]⟩,⟨2,0x14e8fdf78116a347edce,0x1010010002111,[.raw 2 0x1df7fd5 14 0x1330130012c0601360134013006]⟩,⟨2,0x288a34ce3a3e41da4a0,0x1110010002111,[.raw 2 0x15f7fd5 10 0x130012e012c06013602]⟩,⟨2,0x9f666e40a71587e87c,0x20011000111,[.raw 2 0x3ff5fd5 30 0x133023237193619327d30192f192d4b2c032802260196220a1d32097d19]⟩,⟨2,0x2931ba60cf8d706d628a,0x20101000110,[.raw 2 0x3fddfd7 32 0x12f026e370a346e30642e6e2c07286e236e22041c081a2818080f040e01b91b]⟩,⟨2,0x1f99583213265343da1c,0x20110101100,[.raw 2 0x3fd775f 10 0x1310201370130012b06]⟩,⟨2,0xb10adbe2714a5ce457e,0x111012000011,[.raw 2 0x3577ff5 25 0x1340205360f3305321430052f052c02200219021804120f15]⟩,⟨2,0x63aa8ed8a2da7a0c864,0x11211000011,[.raw 2 0x3d75ff5 23 0x14340f2f052c0a240a22021d041804170a001413013002]⟩,⟨2,0x6a9f1c4284cede271ac,0x11011200011,[.raw 2 0x3d75ff5 37 0x3736028e342333019b31019b2f372c032a01be23019622081f3e1c7c19201603e01b013002]⟩,⟨2,0x87fad4c7691967e7004,0x1110010200110,[.raw 2 0x15f7fd7 14 0x1320130012e0222080136020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11053.length) := [(0x1c6ae029717f2e4dcb0,0,40),(0x4e8afb3b4a23a2d7a58,0,41),(0x6b87f4998e42fca97c8,13,44),(0x9c5de53ed526c09f71a,13,48),(0x49ab6fcee446344a1ea0,13,55),(0x32f6ac770ab4ac9353a6,14,44),(0x4fb2628d0db201edcf80,14,53),(0x19a202505b0384751a6c,15,26),(0x13c7cb1916d6f9f3de54,16,44),(0x2544a89f2553856c4378,16,48),(0x588c82a9628e4c5d6d0,16,51),(0x212497090e8163abeba8,17,47),(0x306d75ad3a4ed9596d4,18,18),(0x29c641e5d6d66c65302,18,47),(0x1a610c556088bcd87e26,18,54),(0x20e87bd5bac12e76f034,19,54),(0x8c9a2f51f639c0a5530,20,35),(0x4accb8789895d3f07c2,21,44),(0x29488ed04617b6a2bd8,22,26),(0x13c3e3433a1d6d2ed782,22,51),(0x323a11fa1038c94edf8,24,24),(0xe4b83fb707ec585b59c,24,25),(0x45c30a8e6594af36158,24,26),(0x388b590b4a6bbf4c520,24,29),(0x7ed52e142aa6cff44ac0,24,34),(0x6e46d8c42446c1228e30,24,52),(0x300069d7f1ae368fd962,24,53),(0x7cbecb4d6f30a6d84d80,25,35),(0x84c45c0e4ac15c7ebd7a,25,44),(0x379b33797a43dbe1672,25,47),(0x27f704f53db3cf53cd28,25,55),(0xd6b5abf66de00067f6c,26,26),(0x2ebb24d79ad46fe6d9c,26,34),(0x1c7f8c20d42105609df0,26,44),(0x23c23b31d3d725bd7a72,26,47),(0x23308e10a7ffcf3655c4,26,49),(0x1427de4e97cff058816,26,51),(0x5e44de1b51168d89c330,27,34),(0x3667d0df6b1353ad8bf6,27,52),(0x688b1243bfc69e70864,28,36),(0x94d3b2785e6f2e7e80,29,40),(0x24ff00587cc296b583b0,30,34),(0x4ad3ed0182a65d0a3f50,30,35),(0xa1709a9afe744b6dc6c,30,44),(0x859e0ce251972ec0aba,30,48),(0x283a3e012d8bb35165ae,30,51),(0xde517b03a4a962324ba,30,55),(0x4831c66031c9bc5c6d38,31,34),(0x4c00c9e5bd437192635a,31,44),(0x6a2b00a1936f698a3f42,31,51),(0x26be27b3a48a95c7e79e,31,55),(0x4c96371c85f48f5f2dec,32,53),(0x1d56a6509ee1ce0287bc,32,54),(0x2bbd1cfc0b3a76828760,33,35),(0x459d92ebfd13b29e9344,33,44),(0x19618b93e118779b04be,33,48),(0x12e2a8f0b77bce43d42,33,51),(0x6adced1d7a9013cb0d8,34,40),(0x407f9c84f746328fd2a,34,41),(0x7196adf2f8892a4567c6,34,49),(0xf857476f24dd1d3db32,36,40),(0x2689fb4c2daf359db00,39,44),(0x5e004fe947fefc9194a,39,48),(0x1d58583e1e67b50e92,40,40),(0x4cfc1817f5f56c2e637,40,44),(0x17457d3d475b8e62846,40,48),(0xd9cefa1f4d501f4e860,40,54),(0x5052e8b759ae0d4e3b0,40,55),(0x3461a9c9ad7420614c4,41,44),(0xc5d42856c9d27c44882,41,48),(0x1a43d202f88ab438ab61,41,51),(0x2320e2e29f9ceb3de1f,41,55),(0x275a3d3277e24649a3a,42,54),(0x813cc9c9e5c6678eafc,46,53),(0x60738e49b154bd011d90,47,54),(0x5caa4b03f1aed0b28cb8,49,49),(0x481b283feef2d084e2e8,49,53),(0x5695713eec4803dcc6d8,50,54),(0x10a7cc2dc1b2597172137,53,55)]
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
theorem conclusion : AffineWireTree.Solves t11053 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11053

namespace W113Vega13.C00.N11054
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11054
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11054.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x3ab441233e0,0x211011000011,[.raw 2 0x3d75ff5 6 0x13402013002]⟩,⟨2,0x118c45275a4,0x111012000011,[.raw 2 0x3577ff5 27 0x134020f3514330a323230192f0420041902180817021132033217]⟩,⟨2,0x1a88f7fa44c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0x33e87421fe4,0x10011000211,[.raw 2 0x3df5ff5 8 0x133020130020904]⟩,⟨2,0x383d62a0e00,0x110102000110,[.raw 2 0x35dffd7 10 0x12d0201350207020306]⟩,⟨2,0x5873742c3c,0x10110201100,[.raw 2 0x3dd7f5f 25 0x13102053505300a2d052c0a23021d021a04190212140b0f15]⟩,⟨2,0x14f859d0f6c,0x110110201100,[.raw 2 0x35d7f5f 29 0x131020b040a350530052f052d052c0a23021d021a041902130a031417]⟩,⟨2,0x1eaf69cae38,0x1021010111001,[.raw 2 0x1f7757d 14 0x1350131012c020b02040a012d02]⟩,⟨2,0x18a919fc4a8,0x110102001110,[.raw 2 0x35dff57 10 0x12d0203040135020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11054.length) := [(0xe4b13c21048,3,29),(0x79586db1c30,3,32),(0x660f828d4f8,3,35),(0x107f70164400,3,47),(0x164b721431f0,3,50),(0x18d4ad9cbf2c,3,53),(0x33f8addc1340,4,4),(0x1870c4ba9468,4,36),(0xf078143f2a0,7,34),(0x143a99dd2ee8,13,34),(0x14b623e0428,13,48),(0x6b783d19520,14,51),(0x12c2a5c7928,15,34),(0xdd9d57abf5e,15,44),(0x781159e855c,15,51),(0x2ce169cd4e8,16,34),(0x34459922354,16,48),(0x2225be0650,17,29),(0x13339d879f0,18,29),(0x6508eb9ce88,18,35),(0xe443181d84,20,52),(0x22ac06b8028,23,29),(0x3d1cf975c50,24,29),(0x2bd5ec5ded30,24,34),(0x1fdd5b20f28,24,51),(0xdc07ddb78,25,26),(0x139ea96e0aea,25,44),(0xc0f90cccecc,25,53),(0x1a365489f0c,26,26),(0x3f59300ded0,26,47),(0xc2e9c2bc650,26,52),(0xa11e6c14b0,27,51),(0x4d639491588,28,36),(0xbb38e7c558,29,32),(0x1665d6b41f8,29,33),(0x13fc5e3568,29,40),(0x153e503068a0,29,46),(0x404a8f89c,29,51),(0x3d4ee8f59b4,29,52),(0x76b3f40854c,29,53),(0x651bc648e8,30,35),(0x4724f20b3c,30,52),(0xefcfd6a3a84,31,44),(0x8b73ad2824c,31,51),(0x6633c90cfe0,32,35),(0x1e657e681080,32,36),(0x2b09b1fe318,32,44),(0x2e51234feb4,32,52),(0x162fb4d8bf40,33,35),(0x80b4e871f52,33,44),(0x6afd5a09cc8,33,47),(0xef26c770958,33,48),(0x18badb3cb3c,33,50),(0x5e11e19d7fa0,34,36),(0x2736a634b3c8,34,46),(0x82d7a6937a0,34,52),(0x6d1bc0488d40,35,35),(0x76a981c110,35,45),(0x8ddaa090fc,35,48),(0x77d34b59fd8,35,50),(0x438d5a9b5c,36,40),(0x8985e8f53c8,36,44),(0x39f8f8f44400,36,46),(0x6a8b791db04,36,48),(0x64ace5cbba0,36,49),(0x50bd892c6784,36,53),(0xe207e0c72,38,51),(0x425e2332b,40,40),(0xaf97a1014c,40,44),(0x63154d8408,40,51),(0x5c9fd7851,41,44),(0x54c2658b66,41,52),(0x2cea6033d3,42,44),(0x518b9718dc,44,47),(0xc84fb584a71,44,48),(0xf19a424429,44,51),(0x13a55debcc9,45,45),(0xf2b2373d1e4,45,46),(0x57970045ecc,47,47),(0x9c4b74ce0f2,47,53),(0x1ed50a623d44,48,48),(0x4aea30e7422,49,52),(0x70f8bd5269e,50,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t11054 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11054

namespace W113Vega13.C00.N11059
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11059
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11059.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x6533148704b3a48b54a8,0x110011000211,[.raw 2 0x35f5ff5 12 0x12e0201370133012f020008]⟩,⟨2,0x843544fd5c940d1df0f2,0x1001010111200,[.raw 2 0x1f7757f 8 0x13702012d020004]⟩,⟨2,0x9d95d6ffbc3b50ec85a8,0x110101000210,[.raw 2 0x35ddff7 8 0x12d020137020004]⟩,⟨2,0x25d5c6839c441ab53c4,0x110101000211,[.raw 2 0x35ddff5 8 0x12d020004013702]⟩,⟨2,0xa21e2579d2af60c1e5d6,0x210011000110,[.raw 2 0x3df5fd7 8 0x134020133020004]⟩,⟨2,0xde7d260a917bab701b0,0x110012000110,[.raw 2 0x35f7fd7 23 0x13402053705300a2f052c021c0219021704120a000f13]⟩,⟨2,0x6f88b127720a7680bfba,0x1001010111201,[.raw 2 0x1f7757d 8 0x137020004012d02]⟩,⟨2,0xb96a759042408621eb66,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x619b673d27a196da1cd2,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0x15c5333db5d176cc04b4,0x110010200110,[.raw 2 0x35f7fd7 25 0x134022204053705300a2f052c021c0219021704120a000f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11059.length) := [(0x642b0963d76db575c73a,0,42),(0x5e59705488dac72268a,3,40),(0x34230697b95a0b04a474,13,29),(0x167c72d1a852649fb4ac,13,51),(0x8f357654a2d245b4bd70,13,55),(0x408cbea44f3da8270e10,15,34),(0xd66087d335a0c4ab1fbc,15,44),(0xcdcb7f5c2bc14a6e878,15,51),(0x12149c8d433b9a6ce8564,16,48),(0x1c8e9ae9c68ad85faa7d6,17,51),(0x172916202662eb8612f0,18,18),(0x5c64059bd551d8ae6b9c,18,25),(0x58d9d028903886691b54,18,29),(0x3fd5f7418a89ec653b90,18,32),(0x4548e7fa8018ba1e6d56,18,47),(0x2d3299cbab1dda7645ae,18,52),(0x865a8f6ea7b8593c7632,19,48),(0x11442c9c80c1fd5acc584,20,52),(0x647f07e6272197e8982c,21,35),(0x423768bd8588a99fa900,21,44),(0x197ade7251dacefd2a2be,22,44),(0x9d269da0fea1761a5b44,24,24),(0x76639ac753124c81d702c,24,34),(0xa4bd63b82fcd9a74338,24,40),(0x6becc315bbbbb7c45e72,24,55),(0x65f888ce0f607194c5c2,25,25),(0x18fc9ebc2ddcdaf339ac,25,29),(0x127eeb15ceb5df0a439ac,25,32),(0x26d4ea048a0faaaf9e0d8,25,35),(0xa3aa5959c62b85e3ff,25,40),(0x44148e96f098a3d0c5cc1,25,44),(0x1bec954ab875369c90892,25,47),(0xc0a511e3dc5bc3791e1b,25,50),(0x42273f3687a37b68c6aa,25,51),(0x4873206bdb5af40fa2bd,25,55),(0xa13582a3f44c7b087060,26,29),(0x31d490270d06ce1a55780,26,34),(0xf13d636445dc1e93ce02,26,44),(0x18c4a6329fc9ccee9f4b8,27,34),(0x79a7dfafa63592f19428,28,35),(0x31f7f54a0a4ce18c61f70,28,36),(0x9ccbe3f932553c7cc9e,28,40),(0xd09429fd2feb275eaa82,28,52),(0x2c2f26fe72abc23b6a88,29,29),(0x2efa5aa6c594eb9f81d0,29,32),(0x1973c52d6da0e0f2c44,29,33),(0xebce0f077d1c842f5de,29,40),(0xecd7af3b67d045eceae6,29,55),(0x6195a5fe3c5d858711e8,30,44),(0xd29e8bfae7a8f43d66de,30,47),(0x1c6df1c32b9746a576d2,30,48),(0x10aef36c3f93c3d8d65f4,31,36),(0x19d3077aa858073e8412,31,44),(0x53c930290108c8f4cba6,31,47),(0x1050f24ab3d56869da072,31,48),(0x13dd6350f3d091412e914,31,52),(0x2f13061a7a0c80cba3bc,32,32),(0x3a092075124a8a6243dc,32,33),(0x2a6d315d3719fa506e55c,32,35),(0x1a457640580ac58724430,32,44),(0xc8c1378cb7c405028c1a,32,47),(0x1541e98866f3458b8725a,32,51),(0xbcb2e0a911b58e44d14,33,33),(0x4497118580f9ec7c96b44,33,35),(0x257aac29ea0d40e7b1090,33,36),(0x241b21a4a91ea10f6c8c2,33,44),(0x9f237cd4ed801cf48f32,33,48),(0xfe62ec1dbd42082a9ef0,33,51),(0x3cd0154a20dfbb1fdca4,34,38),(0x2cd782780075511650f2,35,39),(0x5b13ecac7b12848be6fe,35,41),(0x28ae57a93b481f2bed8,36,39),(0x25f9faecfc02a0874018,38,44),(0x21335f12aa34b069f706,39,47),(0x1227956d6981234c149b,39,52),(0x297898798128bed1875e,40,44),(0x4d17a126020dfc6f0c62,40,47),(0xdd216dd890e5aec2e7e,40,49),(0x22bd7d0c648431331124a,46,49),(0x347afc6f3774606a65d4c,47,47),(0x12f415663e76a3273dcd7,47,52),(0x3fa717eb439347469bfc,51,51)]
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
theorem conclusion : AffineWireTree.Solves t11059 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11059

namespace W113Vega13.C00.N11060
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11060
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11060.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x326edb0992a9b36eee07ff8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x36069dabe81346c2251e9a6,0x210011000110,[.raw 2 0x3df5fd7 8 0x134020133020004]⟩,⟨2,0x2712f6f00cc9ef9153929b6,0x110011000120,[.raw 2 0x35f5fdf 29 0x134020a370f3305300f2f0a2c14220221021d081a0219041702121919]⟩,⟨2,0x4ed58a2132d49fb0c170ae2,0x1001010100120,[.raw 2 0x1f777df 10 0x1350201370204020306]⟩,⟨2,0x17ddc3672bab3e23f7d3892,0x1001010101120,[.raw 2 0x1f7775f 10 0x1350203040137020404]⟩,⟨2,0x6e5342d3fad8ffbb4fe8006,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x197f4d820018ac21b972cec,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013302]⟩,⟨2,0x8dc60d1276efbbeece62c2,0x110101011021,[.raw 2 0x35ddd7d 10 0x1370204020306013502]⟩,⟨2,0x1e94a8287fa87ef16800d3c,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x48784e790eaaf023fd3effa,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0x10301be6b38197453ea395c,0x110101010021,[.raw 2 0x35dddfd 10 0x1370204040135020304]⟩,⟨2,0x96cad9e58ac65d5a301bd0,0x110010200110,[.raw 2 0x35f7fd7 21 0x134022204052f052c02200219021804120a000a0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11060.length) := [(0x87798d23fa5b95d81a6654,13,13),(0x3a85e328fccc45d968540c,13,25),(0x42bb2a8a2fdc5c85e1f738c,13,33),(0x2fa16b621304e23b12e190c,14,25),(0x28678f2f4b9b8f552911dd0,14,44),(0x2337e0c68da6629996cbe1c,15,24),(0xb87fecf194992649cf2d508,15,46),(0x27d5462e7ae6c5058dfa84,16,32),(0x3269e9b768b4a7db298ba04,16,48),(0x464d3a5291262d05096df70,16,54),(0x2f8445bb0da898338616456,17,48),(0x68b697d756eaa6028ca7080,17,51),(0xc0df01e11dcebf315bc914c,17,55),(0x3f60a7b55666f4be0cf5a54,18,18),(0x4cd340726003dd6ab97430,18,25),(0x3745ef92e4430223479450,18,29),(0xae78f93c80438c071a6e68,18,32),(0x872c5c0a58ec565449618c,19,29),(0xb82eed65d4d7bc828690b58,20,52),(0x130412b27f2b5fc3e527a968,21,35),(0x502d9ede7538344e1077ad4,21,44),(0x315d599d89f0f8b5c3176b6,21,47),(0x28a669d74be01969bccf1a4,23,32),(0x1711f7a51b4bd7e1771f2be4,23,35),(0x22e5ea339927eedb40ab51c,23,44),(0xbc636a7820200169f7c59ea,23,47),(0x90b6047d6fd761198cb5970,23,50),(0x450dacd0f08f29067ca6260,24,24),(0x10abef567eff4ef5061816c,24,40),(0x274c0eeb842f7454cf0484e,24,49),(0xbd9b2f227f5470498bbead2,24,51),(0x3c7358a1e330b0e9daa4c3a,24,52),(0x6627a0e7173b71a7dfd9290,25,28),(0x2131a23299df6e41fbb08c8,25,29),(0x41dc2741b3f6ef117727f0c,25,44),(0x4490c0f2ab45e9299c4b07c,25,50),(0x6af8ffee7672705cc7a05d0,25,54),(0x2774c87e7b5d3cc0cd47a0,26,40),(0x37a4a9dcaada5c48dfae850,26,44),(0xc784e04671ed44ee0d61662,26,48),(0xc47b08cb35c4a5d8042eb4,27,34),(0x48d6813c157ffc654e058e4,27,49),(0x3604192474b4fd198141ff8,27,55),(0x4831a225c70d9ef7c48eaa,28,40),(0x3269e9b768b4a7db298ba04,28,48),(0x67eb54210c5b165f6b4c9b2,28,52),(0x907dc5ff8d656bb61dca1ec,28,55),(0x2bda0b3003d965ea446c0a,29,40),(0x3718099e448632ea5e75d0e,29,50),(0x4b63ba7244f934ab7a7d432,29,51),(0x415f681c3b9e15cfb8e88f4,29,52),(0x2e13b506e9251730b609a9c,29,55),(0x5fe1bb15fc72dd2631be832,30,54),(0x39c8c8a6face47ad4375d8c,32,33),(0x5c94ddcff85f35155437dc,32,40),(0x258c4d880fe5650ab164652,32,48),(0x1568cf7ad97bc6fd3f949136,33,44),(0x6397746ac8bb6ff6fd7d72c,33,48),(0x9d11e2971f06f1dd1f6242,33,50),(0x14c29175538c5774eb7b1e96,33,55),(0xe811f256ae7a2bb958925a,34,42),(0x26efcff865c6a02909da966,35,39),(0x3f715791ea5b4c69568c46,35,40),(0x37670c640fa50302d05f48,35,42),(0x47c98a04fb43e194224007,38,44),(0xc59d173f6efe0253c3bb3b,38,47),(0x12b74e4c8e64d5f47e48f71,38,51),(0x1d3cf25f733d178ed3204b,38,52),(0xbc2ccda852fd3114844c5d,39,44),(0x3715c28a79464b6ae8b9bc,39,48),(0x192b53e4b0b985cac864f14,40,44),(0x338df4904edd18113e9f9f,40,47),(0x48c1493c418832cc365daa,40,49),(0x166da0b89a01beece609edd,40,54),(0x46720366d633435bc205e,41,54),(0x95f6ddcb9f0e5dae81079b,42,48),(0x693b124f3a1397a8570da8,42,54),(0x65d168f37169ead4b57fe3e,47,47),(0x2342768c48f1cff81b33343,49,49),(0x32837c12635cac0a102c725,50,50)]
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
theorem conclusion : AffineWireTree.Solves t11060 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11060

namespace W113Vega13.C00.N11061
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11061
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11061.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5da476fc2c1169dc02eb8c,0x210011000110,[.raw 2 0x3df5fd7 8 0x134020133020004]⟩,⟨2,0x145fc0337043b26622d0fce,0x110021000111,[.raw 2 0x35fdfd5 36 0x12e02019636193532343233193201af2c0129042801962464221e1d1e1901961803901b]⟩,⟨2,0xc2378891299a377bf9c27c,0x110201000110,[.raw 2 0x35fdfd7 33 0x12d022d361933462c022846243222021f0a1d041b14193a18140702840001b41b]⟩,⟨2,0x163b23bc69bfd8d21d1e5f0,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0xa853e6925e121a0d11d52a,0x110101000120,[.raw 2 0x35ddfdf 28 0x12d02463605334b2c02290a241422021d361a0619020d0a07019617]⟩,⟨2,0x47d7c9aff7a653f70059e2,0x1001210111000,[.raw 2 0x1f7757f 38 0x19636193532343233193201af2c0129042801962464221e1d1e1901961803901b012d020004]⟩,⟨2,0x8076ffb3a7b4d3f735b48e,0x1001210111001,[.raw 2 0x1f7757d 33 0x2d361933462c022846243222021f0a1d041b14193a18140702840001b41b012d02]⟩,⟨2,0x5ab263fb8b16a094851ae,0x1001010200110,[.raw 2 0x1f77fd7 23 0x135020536052f012814241e230a220821041c0a002313]⟩,⟨2,0x918f802ca74f0c3fae071c,0x1001010200111,[.raw 2 0x1f77fd5 25 0x135020004019636192f7d2c04290128322264200a0d029311]⟩,⟨2,0xedb5520b7e691719034dc8,0x1001010100120,[.raw 2 0x1f777df 22 0x135024136412c022914240a233021041d020d018211]⟩,⟨2,0x115289b26935e5f0a21f42,0x1110010001120,[.raw 2 0x15f7f5f 27 0x1340130012c06053605350531052f041d021a021902120a000a13]⟩,⟨2,0x4099193472ecedf3a4ea62,0x110101211000,[.raw 2 0x35ddd7f 25 0x19636192f7d2c04290128322264200a0d0293110135020004]⟩,⟨2,0x6832315b39e0af2602a820,0x110101011021,[.raw 2 0x35ddd7d 22 0x4136412c022914240a233021041d020d018211013502]⟩,⟨2,0x40bfcbfc1a69f72a6e6504,0x110101001020,[.raw 2 0x35ddf7f 14 0x136012d012c0601350204020006]⟩,⟨2,0x31a1211787e4ee5b948e2a,0x1001010111021,[.raw 2 0x1f7757d 28 0x463605334b2c02290a241422021d361a0619020d0a07019617012d02]⟩,⟨2,0x176c9291e8cf214ef19254c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020136020204]⟩,⟨2,0x29b2901fc01a545b27d9fc,0x1001010101020,[.raw 2 0x1f7777f 27 0x1360135012c060530052f052e0221041d0219020f0a020a000f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11061.length) := [(0xc9498ee380de0216ac9660,0,40),(0x636d9f79244d08a89543ac,0,41),(0x953eea601f7358da7b1c10,2,41),(0x2ed0d8eb8fdd76023c4480,13,13),(0x3afc1d80a7a2fef90e311c,13,23),(0xb56553bc0e2292bc555244,13,33),(0x2a56229ee73fc745b730ca,13,40),(0x12df847c49e332fbcb65c7e,13,44),(0x46b02aa43dff49e1f914910,14,34),(0x122fd196b639140aea46be8,14,36),(0x3da00a724fae2cfa24fe4c2,14,52),(0x29442812de38190a75c3cba,14,54),(0x3ce049d313e66cc06cc08,15,32),(0xcced511704ca65b7c7204,15,33),(0x121210530b269063dfd46b6,15,44),(0xc6e8e8e20cb87a46c296a0,15,46),(0x952fe58422e4caed6db12e,16,44),(0x28f61be287d2ea221658b2,16,48),(0xb6612aa8bbd0be5fa978c,16,52),(0xcabc182aa387e2f44c9b00,17,34),(0x981a7f219e032ad2fc9f58,21,35),(0x3f3c764749ac3a63616dfa,21,44),(0x487cc0a08e571fe080cfda,21,47),(0x9652f5a8caf85e0539499c,22,34),(0x11488970143cc1e2d5c24b6,22,44),(0x1dcc37acafb7827342e1722,22,52),(0x120e68240c6ba4f600c408,23,29),(0x1eb746fde0194384a37185c,23,44),(0x46d600d952bb876ce7a574,24,24),(0x2e40264f4623c4e8309c38,24,29),(0x17f7d3a245cd2565d6a374,24,40),(0x27bf3d1c2b0c362daeb702,24,41),(0x18fcdd6b66e5657e2ab6d6,24,51),(0xf099d6f7d1c7a2727256c,25,25),(0x536c8be6fd16d139c309c8,25,29),(0x4d04db6c2519b21fe841d9c,25,35),(0x2ede3eb44e77c81abcf7048,25,43),(0x3655a90bf27293055519472,25,44),(0x91e5031ba885c5bd5f4780,25,50),(0x6b168a648577fe0e5a2f394,26,34),(0x1ec7d88103bc7575f130976,26,48),(0x15d814c1bc9873a9bf25814,27,29),(0x1b1191b9730debd90d91648,27,34),(0x91d447e22face12e6a7ef4,27,46),(0x46d8bd9cd6de7baaa52cc86,27,48),(0x705240aff4d2fe69ed9c24,27,52),(0xca7712832067a611770bc,29,31),(0x102a8be5e2ff8d452d2bdd4,29,33),(0x15908144c82324d4a5d55f2,29,46),(0x4f6e34235563566fbd4d638,29,54),(0x18e51e7b3d210b264c90f92,31,44),(0x1779cdc9373c99b3adfad48,32,36),(0x2d30bf01a7f4049fcca66aa,32,47),(0x7efac96ddf65294865e5f70,32,54),(0x17481d3359dad1178038bb0,33,34),(0x5dabd415ab251b5c6fb9f78,33,44),(0x296531c71d6782bc1e61bc,33,46),(0x52f9fa1650899fcc4ba291a,33,48),(0x3f2a647d3c3e2007b01f822,33,52),(0x101a357d92ccc20ca0d7fa4,34,38),(0x661ced26019b42cac482d2,35,41),(0x8601f4d2745b0cd67b7283,38,44),(0x3359b2f97a5de492ec2006,38,54),(0x17b67c7469efdff7c4695,39,48),(0x2807041fc3c7fc828259a8,39,52),(0x12f43fba2ca1d52143dda,40,40),(0x13a4b280989692ee4266ed,40,47),(0x49b2a2bf90546344743d54,41,47),(0xc1863856cee1274a8045,42,52),(0x1470bd03e5c65946a9e8ea,47,47),(0x2230e3f1d93a6db05ec7b15,48,48),(0x4c989cadba2dc59fe235c78,48,51),(0x6326d106b27da19e707645c,49,49),(0x2419910394370ed9e29f0c,50,50),(0xfd411cc77393b7bb433cfb,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11061 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11061

namespace W113Vega13.C00.N11062
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11062
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11062.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xd0c86ba04d828ca44,0x210011000110,[.raw 2 0x3df5fd7 8 0x134020133020004]⟩,⟨2,0x23d00af4b3931edb3a,0x110012000111,[.raw 2 0x35f7fd5 23 0x12e020535053305320a2f0a230219041804120a030f13]⟩,⟨2,0x20fb166d3f7aa00eac,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0xc1da9f2fb34ab4bcc,0x10101000120,[.raw 2 0x3dddfdf 23 0x12f02053505340a33052c0a22021f041a0419140b0f13]⟩,⟨2,0x519340dbed651c0ee,0x20101000110,[.raw 2 0x3fddfd7 35 0x12f0201e63550345033502c052801e623038622041c241a3c18040f400e200d029d1b]⟩,⟨2,0xc024d01b4879d3990,0x10102000110,[.raw 2 0x3ddffd7 23 0x12f0205350534052e052c0a230219041804120a0b0a13]⟩,⟨2,0x1a026e0dd10bbc50f6,0x120101011001,[.raw 2 0x37ddd7d 32 0x13502053428320530282f01261423019622021d0a1a08180416100e020d551b]⟩,⟨2,0x37e375d5927af637e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0xd0eaa5a66337f530,0x1101210111000,[.raw 2 0x177757f 10 0x133020704012f020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11062.length) := [(0x81bd181b31bcdc928,0,42),(0x9cff9c724ca0e9438,13,18),(0xafc79839836176614,13,31),(0xddd0ec3e8ef9f92ec,13,36),(0xf3561e6c7b9695394,13,51),(0xbaf682b3dd805a78,14,42),(0xbeca7d7592705e252,14,44),(0x42e96070c5d27c836,14,46),(0x5a63b3642316c0b3e,14,52),(0x1f6ced5c083ecc5814,15,52),(0x3b4e05da1d0720e134,16,35),(0x120242a99b9af3f13e,16,53),(0xac24710f4faaf7238,17,44),(0x65948cfdc8e36efb5a,17,51),(0x2056615c3b92a3f28,18,24),(0x2dda9d6820c6948f78,18,29),(0x8a862f4f46f6ade90,18,44),(0x203c03c43d0e2eb4f8,18,47),(0x187aef40f94c906c7c,18,48),(0x8c1a547087b1d1d414,19,35),(0x159cc9a88b3a9d44c0,19,48),(0x3127506ab221c6e4d6,22,44),(0xc8d3f2b18c58a855f4,23,35),(0x8e429ffc9314559dc,24,25),(0x1b1cacc8aa28ff44a0,24,27),(0x1c30bd1fd42e0f68fc,24,29),(0x204c120c88ba4c9e60,24,31),(0xe3b7d9211336cfee34,24,36),(0x10a0d2905f8009caa,24,40),(0x653da557496f91d0,24,42),(0x262157f23d606bfd8,24,46),(0x1a00fa445510fc5828,25,25),(0xa5636b36409e5cb64,25,29),(0x5ebf180f9d62237072,25,44),(0x3e7a8fe858bcb9290e,25,47),(0x11afe6f4abacea863a,25,50),(0x6f577b8a01ce3e2abe,25,53),(0x3aed868918f13dd64,26,31),(0xd922321531609f4f78,26,34),(0x7cf0c9ee504a81f7c,26,36),(0x1e88c0c1c366988b92,26,44),(0x2332083902261f21c4,26,51),(0x6796221dc3829214da,26,52),(0x63a3c013a3c757e798,27,34),(0x8f8c7c5e4336488d0,27,46),(0x66ab8640db41c09f40,27,52),(0x1b19647eb7d7eb4ca8,28,44),(0x133c3a2701fcbbdb00,28,47),(0x19f9800968bb74ceb0,29,31),(0x18b9a748a4a520f1dc,29,33),(0xefc6a780e82d4215e,29,51),(0x12557b7217f6c1193a,29,53),(0x12c3b73882fd5f6f7c,30,47),(0x306f87540244b5d2ec,30,53),(0x390dc566f45fc998f4,31,34),(0x17bea1419f8bf3b8c4,31,44),(0x62d1821c833655ad0c,31,48),(0x2195d7929f3126cf40,32,34),(0x19e2f21f0e7adfd4a,32,44),(0xfbf28f37ef0feb186,32,47),(0x668f29baab58de1ba,32,51),(0x4d9f8685ccf8b63668,33,34),(0x3af9d539012e0fed68,33,44),(0x12fc198f9ae7b2347a,33,47),(0x2309f67f6020b437fa,33,48),(0x43c6c8e8a7f0853b9a,33,52),(0x68903635ed4885e68,33,53),(0xf03100b2024daf2f2,34,38),(0x78d0b1bbe8d425cc8,34,42),(0x6f9f6071d5a970368,35,39),(0x225be920b41cd0e0,35,40),(0x5b1d7cf208dd1ee56,35,41),(0x7a8bf2d4fba4bab9e,38,44),(0x25702c8d987b4ffca,39,44),(0x881095ad09d138390,39,47),(0x338e8ac4c22888e22,40,47),(0x1b41022f598a06533,41,47),(0x6585543dce33f1b02,41,53),(0x6a0f3e0d1f74df8ce,42,47),(0x748b696b53dad27bc7,46,46),(0x5cfc0710d53a9eb5df,48,51),(0x73d498adf0d97243e1,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11062 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11062

namespace W113Vega13.C00.N11065
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11065
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11065.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,41980,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13602012e020904]⟩,⟨2,0x45984,0x110201000110,[.raw 2 0x35fdfd7 8 0x12d020134020704]⟩,⟨2,0x49979,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13602012b020b04]⟩,⟨2,81555,0x110211000110,[.raw 2 0x35f5fd7 8 0x12d020704013402]⟩,⟨2,26791,0x111011000211,[.raw 2 0x3575ff5 8 0x12e020904013602]⟩,⟨2,46756,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,31286,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013602]⟩,⟨2,67443,0x1001210111001,[.raw 2 0x1f7757d 8 0x134020704012d02]⟩,⟨2,75498,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013302]⟩,⟨2,42197,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020136020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11065.length) := [(13573,0,0),(22934,0,1),(24085,0,2),(25130,0,3),(25070,0,4),(25524,0,5),(25711,0,6),(26026,0,7),(25480,0,8),(24521,0,9),(24998,0,10),(24955,0,11),(24989,0,12),(13705,1,1),(25779,1,2),(24949,1,3),(25269,1,4),(24493,1,5),(24850,1,6),(24140,1,7),(24536,1,8),(25237,1,9),(25063,1,10),(25070,1,11),(25549,1,12),(0x106b18,1,46),(12649,2,2),(25035,2,3),(25312,2,4),(24647,2,5),(25238,2,6),(24792,2,7),(24718,2,8),(25347,2,9),(25212,2,10),(25093,2,11),(25349,2,12),(0x36c43d,2,51),(0x26585,3,3),(25090,3,4),(25078,3,5),(25154,3,6),(25151,3,7),(25055,3,8),(25076,3,9),(25067,3,10),(25057,3,11),(25117,3,12),(25977,3,18),(0xf5d6f,3,35),(90351,3,40),(0x34b832,3,45),(0x1db792,3,47),(0xfeb3c,3,50),(12446,4,4),(25195,4,5),(24771,4,6),(25012,4,7),(25184,4,8),(25156,4,9),(25080,4,10),(25138,4,11),(24849,4,12),(0x2bf09,4,18),(0x1e3110,4,36),(29126,4,40),(0x1b5fc8,4,49),(12539,5,5),(25473,5,6),(25354,5,7),(25099,5,8),(24869,5,9),(25053,5,10),(25027,5,11),(25238,5,12),(12280,6,6),(25125,6,7),(25450,6,8),(25166,6,9),(25054,6,10),(25158,6,11),(24622,6,12),(12709,7,7),(25343,7,8),(25005,7,9),(25081,7,10),(25102,7,11),(24850,7,12),(12555,8,8),(24858,8,9),(25019,8,10),(25020,8,11),(25257,8,12),(12648,9,9),(25186,9,10),(25089,9,11),(25110,9,12),(12560,10,10),(25078,10,11),(25028,10,12),(12542,11,11),(25147,11,12),(0x27c86f,11,35),(16248,11,47),(12427,12,12),(31727,13,29),(0x1075f5,13,35),(0x4280b,13,44),(0x38c81,13,46),(0x9eec0,14,34),(0x210cd,16,46),(94552,17,44),(0x38b69,17,51),(35185,18,26),(0xc3a3e,18,35),(0xbc8ca,19,35),(20825,19,44),(0x21e11,21,44),(13338,22,46),(40501,23,29),(0x14c0a9,24,34),(0x4a410,24,36),(0x34cde,24,49),(0x292a7,25,29),(0x2f0a2,25,32),(0x18757,25,44),(0xbe9ca,26,44),(0x1e125,26,49),(19285,29,30),(0x25aed,29,32),(0x1a621,29,33),(88959,29,36),(8152,29,40),(2849,29,41),(0x54344,29,45),(0x4e8dd,29,50),(0x443af,29,51),(0x34a5d,29,54),(0x917a9,30,35),(0x24769,30,44),(0x3d461,31,32),(0xef0e6,32,34),(0x11827b,32,35),(0x112ffa,32,36),(0x7d126,32,44),(0x402b8,32,51),(0xea17d,33,46),(0x862a7,33,51),(0x2da377,34,46),(0x2ba7c,34,47),(0x15ac37,34,54),(7613,35,35),(0x5708f,35,44),(0x11d66f,35,45),(0x1ba35a,35,50),(0x3f884,36,54),(68473,40,44),(0x16e9dd,44,46),(0xa25da,44,48),(0x5c076,45,46),(0xa01ae,45,47),(0x434e4,46,47),(0x1a39b7,46,53),(0x90bfb,47,49),(0x4d105,49,53),(0x2230c,49,54),(0x26658,51,52),(0xae0a3,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(778,![40,-29,-23,0,-1,10,10,14,10,-18,-6,-3,2]),(3324,![28,-40,-6,2,-1,5,4,15,5,7,5,1,-10]),(1162,![12,13,22,4,-19,17,-40,-10,17,14,1,7,-29])]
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
theorem conclusion : AffineWireTree.Solves t11065 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11065

namespace W113Vega13.C00.N11066
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11066
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11066.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x39780,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013002]⟩,⟨2,3034,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x36570,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13002013602]⟩,⟨2,19032,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,77600,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013402]⟩,⟨2,0x627f5,0x110201000110,[.raw 2 0x35fdfd7 8 0x12d020134020704]⟩,⟨2,38920,0x1001210111001,[.raw 2 0x1f7757d 8 0x134020704012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11066.length) := [(7564,0,0),(15127,0,1),(15123,0,2),(15221,0,3),(15145,0,4),(15142,0,5),(15236,0,6),(15135,0,7),(15153,0,8),(15090,0,9),(15226,0,10),(15144,0,11),(15123,0,12),(0x2f63b1,0,48),(7578,1,1),(15176,1,2),(15268,1,3),(15044,1,4),(15180,1,5),(15155,1,6),(15120,1,7),(15197,1,8),(15321,1,9),(15103,1,10),(15237,1,11),(15020,1,12),(0x1ffbad,1,47),(7606,2,2),(15293,2,3),(15054,2,4),(15172,2,5),(15153,2,6),(15116,2,7),(15184,2,8),(15390,2,9),(15054,2,10),(15254,2,11),(14930,2,12),(0x119126,2,34),(0x11c9a1,2,36),(7441,3,3),(15179,3,4),(15206,3,5),(14857,3,6),(15163,3,7),(15197,3,8),(15202,3,9),(14976,3,10),(15188,3,11),(15215,3,12),(0xac873,3,14),(0x1f8447,3,29),(0xb9142,3,32),(0x292dd2,3,35),(1034,3,40),(0x138a0e,3,44),(0x27ea6,3,49),(7622,4,4),(15112,4,5),(15276,4,6),(15192,4,7),(15096,4,8),(14951,4,9),(15271,4,10),(15025,4,11),(15260,4,12),(0x32b48,4,18),(0x413d4,4,29),(0x1ea497,4,34),(0x11f473,4,45),(60283,4,47),(0x2a5ce0,4,51),(0x68e5d,4,54),(7573,5,5),(15145,5,6),(15149,5,7),(15134,5,8),(15214,5,9),(15117,5,10),(15197,5,11),(15068,5,12),(7524,6,6),(15196,6,7),(15143,6,8),(14959,6,9),(15183,6,10),(15053,6,11),(15408,6,12),(0xd2bc8,6,44),(7575,7,7),(15149,7,8),(15096,7,9),(15204,7,10),(15144,7,11),(15164,7,12),(7572,8,8),(15229,8,9),(15122,8,10),(15164,8,11),(15088,8,12),(7731,9,9),(14942,9,10),(15376,9,11),(14880,9,12),(7625,10,10),(15032,10,11),(15356,10,12),(7623,11,11),(15008,11,12),(0x6c4e4,11,46),(7652,12,12),(85019,13,33),(0x22a7c,13,36),(0x57552,14,34),(0x55d33,14,36),(0x6d1cb,15,44),(0x1ce47,16,35),(35455,19,35),(0x9cf4f,22,35),(61468,23,44),(0xe1d2f,24,34),(0x27ef1,24,36),(0x3ef4c,24,44),(0x24bc7,25,29),(0x1d38a,25,32),(0x112a6e,25,35),(0x5d09b,25,44),(0x2d557,25,48),(27095,25,52),(2960,26,29),(9342,26,40),(0x68067,26,44),(0x7b460,26,46),(0x22ff4,29,45),(0x93a15,29,46),(67023,29,47),(0x1e46f,29,50),(64733,29,53),(0x35358,29,54),(0x385a2,31,44),(0x540ef,32,34),(0xa840d,32,35),(0x2777c4,32,36),(0x1f6d7,32,44),(0x75e93,32,54),(0x11ad88,33,35),(0x8730a,33,45),(0x2991e,33,47),(0x671ac,33,48),(0x21665,33,50),(0x3de453,34,46),(0x146365,34,47),(0x196967,35,47),(0x7a5f48,35,48),(0x2bb057,35,50),(0x163846,35,51),(0xb32a9,35,52),(0x75c9b,36,52),(61395,40,52),(0x1b8cfb,44,46),(0xae9fe,44,47),(0x1dcff8,44,48),(79084,44,49),(95311,46,46),(0x49554,46,53),(75206,47,47),(0x2030ef,47,48),(0x4f62b,47,51),(0x753f7,47,53),(0x2e1d96,48,48),(81777,48,52),(0xbe3ed,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1165,![5,-17,-24,-10,23,-7,19,5,-7,-40,23,-23,33]),(0x1d4d5,![3,-4,1,0,2,1,-2,4,1,1,1,-1,-3]),(741,![9,11,14,-40,9,5,-33,4,5,-6,-14,0,20])]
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
theorem conclusion : AffineWireTree.Solves t11066 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11066

namespace W113Vega13.C00.N11067
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11067
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11067.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x4af32cff91a7c,0x110201000110,[.raw 2 0x35fdfd7 8 0x12d020134020704]⟩,⟨2,0x4a472adfbad68,0x2100100111100,[.raw 2 0x37df55f 6 0x13002012b02]⟩,⟨2,0x4ba48f515590,0x20101000110,[.raw 2 0x3fddfd7 32 0x12f0201c835642c0328022601fa2302de22141a3c18280e280d01c80b029317]⟩,⟨2,0x14906087ddc70,0x110012000111,[.raw 2 0x35f7fd5 23 0x12e020535053305320a2f0a230219041804120a030f13]⟩,⟨2,0x1f42305fb670c,0x110011000112,[.raw 2 0x35f5fd7 6 0x12e02013402]⟩,⟨2,0xa6e6fb47f3f8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013002]⟩,⟨2,0x2d3ca5d1c078,0x120101011001,[.raw 2 0x37ddd7d 19 0x135020a32052f1e220220021a0218040e0f0f]⟩,⟨2,0x10847c2231384,0x1021010100110,[.raw 2 0x1f777d7 19 0xa32052f1e220220021a0218040e0f0f013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11067.length) := [(0x22d94ed1858268,1,4),(0x3624ca2a0153c,1,48),(0x2b64f8ebad65f0,2,49),(0x67add0d96b3b8,7,24),(0x9e5bc805d9860,7,29),(0x581d9609414,12,44),(0xa1e945e9d660,13,25),(0x77a46b178d90,14,25),(0xb746a5c6216f0,14,34),(0x7a4ae60bfeb8,14,44),(0x248cdd68baa6c,14,49),(0x493a91da6bb8,15,34),(0x58dfc1a71fb98,15,46),(0x65af32622400,15,53),(0x3a74a4f60fc18,16,35),(0x43f554f7db6c,16,46),(0x1e5c9ea0119b8,16,48),(0x7da3c95b13808,17,51),(0x1e8eba6e82b4c,18,50),(0x6883537b62740,19,35),(0x18df17f237af8,20,35),(0x5d9f3ea2f8c72,21,44),(0x23eaf6f07727c,22,47),(0x4651e2a7e7c30,23,35),(0x572a359d06c80,24,25),(0xc53bbab3788,24,31),(0x189abf1443b1c0,24,34),(0xeebf3beb246a0,24,36),(0x6321d14a30a98,24,46),(0x4b1bb67966c9c,24,49),(0xa3963886098b4,24,51),(0x454dcf91ed38,25,29),(0x24175d09c1dc88,25,35),(0x24e1e9bf3fae8,25,44),(0xf305e8d7973d8,25,47),(0x1016695a19dcc,25,50),(0x6be7618159778,25,52),(0x18a6ab61bd2d08,25,53),(0x1234d11e4bce0,26,34),(0xc5a091c9ddda8,26,44),(0x1058c783d5968,26,45),(0x13a7fd31ce2158,26,46),(0x4e90052cbf1fc,26,50),(0x5b30e13c1b590,26,51),(0xd820fb6712d8,29,30),(0x283bb0d7d998,29,32),(0x66ad62c5e920,29,34),(0x110aca0a17a8,29,45),(0x30b6b007b5c4,29,46),(0x1e5c9ea0119b8,29,48),(0x119f8468404,29,49),(0x80237b4f12f20,30,35),(0x59fb047cc7fa8,30,47),(0x806decff5cdc,30,53),(0x16f0fed94de10,31,48),(0xbc087f29f9a20,32,34),(0xd07fddfc8d5a6,32,44),(0xd4d3f1a5c4dc,32,49),(0x2239ceec35a2c,32,51),(0x28471c120c790,32,53),(0x39ca696327580,33,34),(0xf128977ac8f88,33,45),(0x8b7874c85c5bc,33,46),(0x13abe026db4410,33,51),(0x72d4e51990d8,34,42),(0x3b6ef5fadf6e8,34,48),(0x4dd6496fd6fc,35,39),(0x8ffba8bc0608,35,41),(0x1f10b1514dffd0,35,47),(0x2d825b727274,40,52),(0x6f140835d64b9,44,50),(0xc6c9a8eb02cbd,44,53),(0x7d10949717e44,45,45),(0x946d4a7ff49b8,45,46),(0x85c8dc9cdb5c,46,51),(0x83fa38f968a,47,47),(0x66d39ca517f30,47,50),(0x567c34f90ec9e,49,49),(0x69aa708a23e92,49,52),(0x19c2993b2f1088,49,53),(0xc4680cefddcf6,50,50),(0x34f1016d00836,50,53),(0x1bd885b8c8fdc,52,52),(0x1518ebacb33a60,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11067 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11067

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve11067 : AffineWireTree.Solves t11067 goal := N11067.conclusion
theorem solve11066 : AffineWireTree.Solves t11066 goal := N11066.conclusion
theorem solve11065 : AffineWireTree.Solves t11065 goal := N11065.conclusion
theorem solve11064 : AffineWireTree.Solves t11064 goal := AffineWireTree.combine t11064 l11064 goal solve11065 solve11066
theorem solve11063 : AffineWireTree.Solves t11063 goal := AffineWireTree.combine t11063 l11063 goal solve11064 solve11067
theorem solve11062 : AffineWireTree.Solves t11062 goal := N11062.conclusion
theorem solve11061 : AffineWireTree.Solves t11061 goal := N11061.conclusion
theorem solve11060 : AffineWireTree.Solves t11060 goal := N11060.conclusion
theorem solve11059 : AffineWireTree.Solves t11059 goal := N11059.conclusion
theorem solve11058 : AffineWireTree.Solves t11058 goal := AffineWireTree.combine t11058 l11058 goal solve11059 solve11060
theorem solve11057 : AffineWireTree.Solves t11057 goal := AffineWireTree.combine t11057 l11057 goal solve11058 solve11061
theorem solve11056 : AffineWireTree.Solves t11056 goal := AffineWireTree.combine t11056 l11056 goal solve11057 solve11062
theorem solve11055 : AffineWireTree.Solves t11055 goal := AffineWireTree.combine t11055 l11055 goal solve11056 solve11063
theorem solve11054 : AffineWireTree.Solves t11054 goal := N11054.conclusion
theorem solve11053 : AffineWireTree.Solves t11053 goal := N11053.conclusion
theorem solve11052 : AffineWireTree.Solves t11052 goal := N11052.conclusion
theorem solve11051 : AffineWireTree.Solves t11051 goal := AffineWireTree.combine t11051 l11051 goal solve11052 solve11053
theorem solve11050 : AffineWireTree.Solves t11050 goal := N11050.conclusion
theorem solve11049 : AffineWireTree.Solves t11049 goal := N11049.conclusion
theorem solve11048 : AffineWireTree.Solves t11048 goal := AffineWireTree.combine t11048 l11048 goal solve11049 solve11050
theorem solve11047 : AffineWireTree.Solves t11047 goal := N11047.conclusion
theorem solve11046 : AffineWireTree.Solves t11046 goal := N11046.conclusion
theorem solve11045 : AffineWireTree.Solves t11045 goal := AffineWireTree.combine t11045 l11045 goal solve11046 solve11047
theorem solve11044 : AffineWireTree.Solves t11044 goal := AffineWireTree.combine t11044 l11044 goal solve11045 solve11048
theorem solve11043 : AffineWireTree.Solves t11043 goal := AffineWireTree.combine t11043 l11043 goal solve11044 solve11051
theorem solve11042 : AffineWireTree.Solves t11042 goal := AffineWireTree.combine t11042 l11042 goal solve11043 solve11054
theorem solve11041 : AffineWireTree.Solves t11041 goal := N11041.conclusion
theorem solve11040 : AffineWireTree.Solves t11040 goal := N11040.conclusion
theorem solve11039 : AffineWireTree.Solves t11039 goal := N11039.conclusion
theorem solve11038 : AffineWireTree.Solves t11038 goal := AffineWireTree.combine t11038 l11038 goal solve11039 solve11040
theorem solve11037 : AffineWireTree.Solves t11037 goal := AffineWireTree.combine t11037 l11037 goal solve11038 solve11041
theorem solve11036 : AffineWireTree.Solves t11036 goal := N11036.conclusion
theorem solve11035 : AffineWireTree.Solves t11035 goal := N11035.conclusion
theorem solve11034 : AffineWireTree.Solves t11034 goal := N11034.conclusion
theorem solve11033 : AffineWireTree.Solves t11033 goal := AffineWireTree.combine t11033 l11033 goal solve11034 solve11035
theorem solve11032 : AffineWireTree.Solves t11032 goal := AffineWireTree.combine t11032 l11032 goal solve11033 solve11036
theorem solve11031 : AffineWireTree.Solves t11031 goal := AffineWireTree.combine t11031 l11031 goal solve11032 solve11037
theorem solve11030 : AffineWireTree.Solves t11030 goal := AffineWireTree.combine t11030 l11030 goal solve11031 solve11042
theorem solve11029 : AffineWireTree.Solves t11029 goal := AffineWireTree.combine t11029 l11029 goal solve11030 solve11055
theorem solve11028 : AffineWireTree.Solves t11028 goal := N11028.conclusion
theorem solve11027 : AffineWireTree.Solves t11027 goal := N11027.conclusion
theorem solve11026 : AffineWireTree.Solves t11026 goal := N11026.conclusion
theorem solve11025 : AffineWireTree.Solves t11025 goal := AffineWireTree.combine t11025 l11025 goal solve11026 solve11027
theorem solve11024 : AffineWireTree.Solves t11024 goal := AffineWireTree.combine t11024 l11024 goal solve11025 solve11028
theorem solve11023 : AffineWireTree.Solves t11023 goal := AffineWireTree.combine t11023 l11023 goal solve11024 solve11029
theorem solve11022 : AffineWireTree.Solves t11022 goal := N11022.conclusion
theorem solve11021 : AffineWireTree.Solves t11021 goal := N11021.conclusion
theorem solve11020 : AffineWireTree.Solves t11020 goal := AffineWireTree.combine t11020 l11020 goal solve11021 solve11022
theorem solve11019 : AffineWireTree.Solves t11019 goal := N11019.conclusion
theorem solve11018 : AffineWireTree.Solves t11018 goal := N11018.conclusion
theorem solve11017 : AffineWireTree.Solves t11017 goal := AffineWireTree.combine t11017 l11017 goal solve11018 solve11019
theorem solve11016 : AffineWireTree.Solves t11016 goal := N11016.conclusion
theorem solve11015 : AffineWireTree.Solves t11015 goal := AffineWireTree.combine t11015 l11015 goal solve11016 solve11017
theorem solve11014 : AffineWireTree.Solves t11014 goal := N11014.conclusion
theorem solve11013 : AffineWireTree.Solves t11013 goal := AffineWireTree.combine t11013 l11013 goal solve11014 solve11015
theorem solve11012 : AffineWireTree.Solves t11012 goal := N11012.conclusion
theorem solve11011 : AffineWireTree.Solves t11011 goal := AffineWireTree.combine t11011 l11011 goal solve11012 solve11013
theorem solve11010 : AffineWireTree.Solves t11010 goal := N11010.conclusion
theorem solve11009 : AffineWireTree.Solves t11009 goal := N11009.conclusion
theorem solve11008 : AffineWireTree.Solves t11008 goal := AffineWireTree.combine t11008 l11008 goal solve11009 solve11010
theorem solve11007 : AffineWireTree.Solves t11007 goal := N11007.conclusion
theorem solve11006 : AffineWireTree.Solves t11006 goal := AffineWireTree.combine t11006 l11006 goal solve11007 solve11008
theorem solve11005 : AffineWireTree.Solves t11005 goal := AffineWireTree.combine t11005 l11005 goal solve11006 solve11011
theorem solve11004 : AffineWireTree.Solves t11004 goal := AffineWireTree.combine t11004 l11004 goal solve11005 solve11020
theorem solve11003 : AffineWireTree.Solves t11003 goal := AffineWireTree.combine t11003 l11003 goal solve11004 solve11023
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
    have v10833 : Valid t10833 x := by
      refine push_valid 38 t8833 ⟨negLinear l8833, true⟩ x v8833 ?_
      change 0 < evalLinear (negLinear l8833) x
      rw [evalLinear_neg, e8833]
      exact neg_pos.mpr (hneg 4793 (by decide))
    have e10833 : evalLinear l10833 x = signedMass w 3271 := eval_mask w 3271 l10833 (by decide +kernel)
    have v10834 : Valid t10834 x := by
      refine push_valid 38 t10833 ⟨l10833, false⟩ x v10833 ?_
      change 0 ≤ evalLinear l10833 x
      rw [e10833]
      exact hpos 3271 (by decide)
    have e10834 : evalLinear l10834 x = signedMass w 1350 := eval_mask w 1350 l10834 (by decide +kernel)
    have v10835 : Valid t10835 x := by
      refine push_valid 38 t10834 ⟨l10834, false⟩ x v10834 ?_
      change 0 ≤ evalLinear l10834 x
      rw [e10834]
      exact hpos 1350 (by decide)
    have e10835 : evalLinear l10835 x = signedMass w 1731 := eval_mask w 1731 l10835 (by decide +kernel)
    have v11003 : Valid t11003 x := by
      refine push_valid 38 t10835 ⟨negLinear l10835, true⟩ x v10835 ?_
      change 0 < evalLinear (negLinear l10835) x
      rw [evalLinear_neg, e10835]
      exact neg_pos.mpr (hneg 1731 (by decide))
    exact solve11003 x (fun j => hw.nonneg _) (weights_mass w hw) v11003
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := W113Vega13.PhysicalCase.solution
