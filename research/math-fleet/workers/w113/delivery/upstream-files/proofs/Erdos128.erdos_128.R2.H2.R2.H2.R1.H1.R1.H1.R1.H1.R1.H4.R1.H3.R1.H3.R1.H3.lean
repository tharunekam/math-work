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
def t11068 := AffineClosure.negative t10834 l10834
def l11068 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t11069 := AffineClosure.positive t11068 l11068
def l11069 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t11070 := AffineClosure.positive t11069 l11069
def l11070 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t11071 := AffineClosure.positive t11070 l11070
def l11071 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t11072 := AffineClosure.positive t11071 l11071
def l11072 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t11073 := AffineClosure.positive t11072 l11072
def l11073 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t11074 := AffineClosure.positive t11073 l11073
def t11075 := AffineClosure.negative t11073 l11073
def t11076 := AffineClosure.negative t11072 l11072
def t11077 := AffineClosure.negative t11071 l11071
def l11077 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t11078 := AffineClosure.positive t11077 l11077
def l11078 : Linear 13 := ![-1,1,1,1,-1,-1,-1,-1,1,-1,1,1,-1]
def t11079 := AffineClosure.positive t11078 l11078
def l11079 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t11080 := AffineClosure.positive t11079 l11079
def t11081 := AffineClosure.negative t11079 l11079
def t11082 := AffineClosure.negative t11078 l11078
def t11083 := AffineClosure.negative t11077 l11077
def t11084 := AffineClosure.negative t11070 l11070
def l11084 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t11085 := AffineClosure.positive t11084 l11084
def t11086 := AffineClosure.negative t11084 l11084
def l11086 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t11087 := AffineClosure.positive t11086 l11086
def t11088 := AffineClosure.negative t11086 l11086
def t11089 := AffineClosure.negative t11069 l11069
def l11089 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t11090 := AffineClosure.positive t11089 l11089
def l11090 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t11091 := AffineClosure.positive t11090 l11090
def l11091 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,-1,-1]
def t11092 := AffineClosure.positive t11091 l11091
def l11092 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t11093 := AffineClosure.positive t11092 l11092
def t11094 := AffineClosure.negative t11092 l11092
def l11094 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t11095 := AffineClosure.positive t11094 l11094
def l11095 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t11096 := AffineClosure.positive t11095 l11095
def t11097 := AffineClosure.negative t11095 l11095
def t11098 := AffineClosure.negative t11094 l11094
def t11099 := AffineClosure.negative t11091 l11091
def l11099 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t11100 := AffineClosure.positive t11099 l11099
def t11101 := AffineClosure.negative t11099 l11099
def l11101 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t11102 := AffineClosure.positive t11101 l11101
def t11103 := AffineClosure.negative t11101 l11101
def l11103 : Linear 13 := ![-1,1,1,1,-1,1,-1,-1,1,-1,-1,1,1]
def t11104 := AffineClosure.positive t11103 l11103
def l11104 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t11105 := AffineClosure.positive t11104 l11104
def t11106 := AffineClosure.negative t11104 l11104
def t11107 := AffineClosure.negative t11103 l11103
def t11108 := AffineClosure.negative t11090 l11090
def l11108 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t11109 := AffineClosure.positive t11108 l11108
def l11109 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t11110 := AffineClosure.positive t11109 l11109
def t11111 := AffineClosure.negative t11109 l11109
def t11112 := AffineClosure.negative t11108 l11108
def t11113 := AffineClosure.negative t11089 l11089
def l11113 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t11114 := AffineClosure.positive t11113 l11113
def l11114 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t11115 := AffineClosure.positive t11114 l11114
def l11115 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,-1,1,1]
def t11116 := AffineClosure.positive t11115 l11115
def l11116 : Linear 13 := ![1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1,1]
def t11117 := AffineClosure.positive t11116 l11116
def l11117 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t11118 := AffineClosure.positive t11117 l11117
def l11118 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t11119 := AffineClosure.positive t11118 l11118
def l11119 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t11120 := AffineClosure.positive t11119 l11119
def t11121 := AffineClosure.negative t11119 l11119
def l11121 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t11122 := AffineClosure.positive t11121 l11121
def t11123 := AffineClosure.negative t11121 l11121
def t11124 := AffineClosure.negative t11118 l11118
def l11124 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t11125 := AffineClosure.positive t11124 l11124
def t11126 := AffineClosure.negative t11124 l11124
def t11127 := AffineClosure.negative t11117 l11117
def t11128 := AffineClosure.negative t11116 l11116
def l11128 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t11129 := AffineClosure.positive t11128 l11128
def t11130 := AffineClosure.negative t11128 l11128
def t11131 := AffineClosure.negative t11115 l11115
def l11131 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t11132 := AffineClosure.positive t11131 l11131
def l11132 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,1,1]
def t11133 := AffineClosure.positive t11132 l11132
def l11133 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t11134 := AffineClosure.positive t11133 l11133
def l11134 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t11135 := AffineClosure.positive t11134 l11134
def t11136 := AffineClosure.negative t11134 l11134
def t11137 := AffineClosure.negative t11133 l11133
def l11137 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t11138 := AffineClosure.positive t11137 l11137
def l11138 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t11139 := AffineClosure.positive t11138 l11138
def t11140 := AffineClosure.negative t11138 l11138
def l11140 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t11141 := AffineClosure.positive t11140 l11140
def t11142 := AffineClosure.negative t11140 l11140
def t11143 := AffineClosure.negative t11137 l11137
def t11144 := AffineClosure.negative t11132 l11132
def l11144 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t11145 := AffineClosure.positive t11144 l11144
def l11145 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t11146 := AffineClosure.positive t11145 l11145
def t11147 := AffineClosure.negative t11145 l11145
def t11148 := AffineClosure.negative t11144 l11144
def t11149 := AffineClosure.negative t11131 l11131
def t11150 := AffineClosure.negative t11114 l11114
def l11150 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t11151 := AffineClosure.positive t11150 l11150
def l11151 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t11152 := AffineClosure.positive t11151 l11151
def l11152 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t11153 := AffineClosure.positive t11152 l11152
def l11153 : Linear 13 := ![1,-1,-1,-1,1,1,-1,1,-1,1,-1,1,1]
def t11154 := AffineClosure.positive t11153 l11153
def l11154 : Linear 13 := ![-1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t11155 := AffineClosure.positive t11154 l11154
def t11156 := AffineClosure.negative t11154 l11154
def l11156 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11157 := AffineClosure.positive t11156 l11156
def t11158 := AffineClosure.negative t11156 l11156
def t11159 := AffineClosure.negative t11153 l11153
def l11159 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t11160 := AffineClosure.positive t11159 l11159
def t11161 := AffineClosure.negative t11159 l11159
def l11161 : Linear 13 := ![1,-1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t11162 := AffineClosure.positive t11161 l11161
def t11163 := AffineClosure.negative t11161 l11161
def t11164 := AffineClosure.negative t11152 l11152
def t11165 := AffineClosure.negative t11151 l11151
def t11166 := AffineClosure.negative t11150 l11150
def l11166 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t11167 := AffineClosure.positive t11166 l11166
def l11167 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t11168 := AffineClosure.positive t11167 l11167
def l11168 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t11169 := AffineClosure.positive t11168 l11168
def l11169 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,-1,-1]
def t11170 := AffineClosure.positive t11169 l11169
def t11171 := AffineClosure.negative t11169 l11169
def t11172 := AffineClosure.negative t11168 l11168
def l11172 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t11173 := AffineClosure.positive t11172 l11172
def l11173 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t11174 := AffineClosure.positive t11173 l11173
def l11174 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,-1,1,1]
def t11175 := AffineClosure.positive t11174 l11174
def t11176 := AffineClosure.negative t11174 l11174
def t11177 := AffineClosure.negative t11173 l11173
def t11178 := AffineClosure.negative t11172 l11172
def t11179 := AffineClosure.negative t11167 l11167
def l11179 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t11180 := AffineClosure.positive t11179 l11179
def l11180 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,-1,1]
def t11181 := AffineClosure.positive t11180 l11180
def t11182 := AffineClosure.negative t11180 l11180
def l11182 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11183 := AffineClosure.positive t11182 l11182
def t11184 := AffineClosure.negative t11182 l11182
def t11185 := AffineClosure.negative t11179 l11179
def t11186 := AffineClosure.negative t11166 l11166
def l11186 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,1,1,-1]
def t11187 := AffineClosure.positive t11186 l11186
def t11188 := AffineClosure.negative t11186 l11186
def l11188 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t11189 := AffineClosure.positive t11188 l11188
def t11190 := AffineClosure.negative t11188 l11188
def t11191 := AffineClosure.negative t11113 l11113
def l11191 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t11192 := AffineClosure.positive t11191 l11191
def l11192 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t11193 := AffineClosure.positive t11192 l11192
def t11194 := AffineClosure.negative t11192 l11192
def l11194 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t11195 := AffineClosure.positive t11194 l11194
def t11196 := AffineClosure.negative t11194 l11194
def t11197 := AffineClosure.negative t11191 l11191
end W113Vega13.C00

namespace W113Vega13.C00.N11074
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11074
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11074.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x43992b1a002eb413c18dc,0x110201000110,[.raw 2 0x35fdfd7 29 0x12d0205350a340a2f0f2c1e241e22061d021c021a0c180e1704123c19]⟩,⟨2,0x5a0574e7579c32a935e04,0x1001010200110,[.raw 2 0x1f77fd7 19 0x133020534052c0a240420021c021902120a0f]⟩,⟨2,0xf710c9cd95e71455bf32,0x1001010100120,[.raw 2 0x1f777df 21 0x133020531052c0a2402210220021d021902120a11]⟩,⟨2,0x1db7abff9c821cbd407f8,0x110101000120,[.raw 2 0x35ddfdf 25 0x12d020531052c052405220120011d021a0319011802120a15]⟩,⟨2,0xc7a14ad76aea790419ce,0x1001010101120,[.raw 2 0x1f7775f 21 0x133020304053505310a240220041d021902120a0f]⟩,⟨2,0xf78c2d45cbb1b574f64c,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d020304053505310a22021d0419021802120a0f]⟩,⟨2,0x2dd26ef54340fbf7cb788,0x2011010000110,[.raw 2 0x3d77fd7 17 0x13002053505310a240220021906120a0d]⟩,⟨2,0x3179bae4530de605adf2a,0x210011000110,[.raw 2 0x3df5fd7 17 0x13202053505310a22021d021806120a0d]⟩,⟨2,0x19840ef84c14161687e3e,0x110021000110,[.raw 2 0x35fdfd7 29 0x1320205350a340a2f0f2c1e241e22061d021c021a0c180e1704123c19]⟩,⟨2,0x1e55f78b54b423203a500,0x110101010021,[.raw 2 0x35dddfd 21 0x53505310a240220041d021902120a0f0133020304]⟩,⟨2,0x1756d6146a6411c61c88c,0x1001010110021,[.raw 2 0x1f775fd 21 0x53505310a22021d0419021802120a0f012d020304]⟩,⟨2,0x253b1fcb8d80c1a53ff50,0x1001210111001,[.raw 2 0x1f7757d 29 0x5350a340a2f0f2c1e241e22061d021c021a0c180e1704123c19012d02]⟩,⟨2,0x5a7f048229b3e379b3a2,0x120100111100,[.raw 2 0x37df55f 19 0x53505310a220420021d021802120a0f012b02]⟩,⟨2,0x7a59a79fe410d37804c0c,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b02053505310a220420021d021802120a0f]⟩,⟨2,0x29aad6ab82037169df0,0x110101211001,[.raw 2 0x35ddd7d 19 0x534052c0a240420021c021902120a0f013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11074.length) := [(0x4122f4250243f253d8708,13,29),(0x57889e18991a4896f2714,14,18),(0x2982d0d627067bb029098,14,29),(0xa3beeeeb549f373a0f80,14,34),(0x4952c0a8f25a8ee79ae48,14,36),(0xab6bbdeb6888788da1628,14,44),(0x328eb8c24f529050b5f0e,14,49),(0x16ffd9f350f8ddd2e9e84,15,24),(0x155a37d19f6f48c87bf64,15,26),(0x1826839316ce4a78718444,15,52),(0x97e2c47eda37680971d90,17,19),(0x6f6dc7e5dc4645edc0414,17,25),(0xeeafa883991b8b1672f8,17,34),(0x1518f241359c0ac84f85d4,17,36),(0xdb07e8cf65e23cc43c098,17,44),(0x81d408facc5253d151002,17,49),(0x12cf12facfaf0bf207280,18,21),(0x31ce8d54b5f1590197480,18,23),(0x1bc3f710a266288df0d70,18,26),(0x1f71323972f081b0fb54,18,31),(0x38451b8b78a81317e71c,18,38),(0x7528fa02af9def6aa040,19,26),(0x1c16893e27ae1895efd76,19,48),(0xe7a63cc171f5e6a7eca54,21,36),(0x91f0d51a07833d105be4c,21,49),(0x4f461bc21f6c7288d1f84,22,25),(0x823a3b678a58fb280544,23,29),(0xef0a76ac5508b71a7bb3c,23,34),(0x12b2da264e6f64854b598,23,40),(0xf573edd13c735a3db4eae,23,48),(0x93ae2884cd4f5cb9ab78,24,24),(0x99b171c7d7ff38b435b8,24,29),(0xae88d2dfd72af61bd388,24,32),(0x1df27e7064f2a888ec900,24,33),(0x3b3f68ab5dea840e8e6c,24,34),(0xb0689015444fb9f9f58c4,24,36),(0x1c4c30d21fa981f8c0c48,24,53),(0x219e730e5546317587e78,25,28),(0xa5829df07cb4fac36d730,25,29),(0xd3cb62c7011e566eac,25,32),(0xe51b4d02032fc19101d6c,25,35),(0x1cfba88e59dd06e02a68,25,39),(0x7b599ccd7edff1033fe98,25,49),(0x13682a62ad185eace5b982,25,51),(0xaa19e6b689cdec162f57e,26,47),(0x63f749a4884514da3d67a,26,49),(0x7207ce5d84056e0f80be,26,52),(0x183c6e2a80d67755024688,26,53),(0x1620130ecf44ed14f60c58,27,34),(0x4b1b45b5791373c5b8a6,28,40),(0x1acfe66459f61a8646eda,28,50),(0x4c53804e28d27c4c22100,29,31),(0x6ee3cfcf60d6319cea686,29,45),(0x34f473a8f3e562ee85dc0,29,53),(0x56bd08356415dd74ba244,32,32),(0xe2b07701ab83a9ffc648c,32,34),(0x105d0cd1641b8999fe9244,33,36),(0x737d60d7d5b97a6aa6ade,33,49),(0x270fa661435ab69270e16,34,38),(0xc234686ec0b39ebfab04,36,38),(0x17f5345247f339c79fd6,38,44),(0xc36846f1662871354657,39,44),(0xa53cd11aeb766507e69a,39,45),(0x8635657dbc953e810810,39,48),(0x1ab365d7fcb749a331aef,39,49),(0x48ca51da01e22a42a930,39,50),(0xcd7cf6191cfa165f5d3e,39,51),(0x18e24b63134c8f661c0d,40,45),(0x7742fb3169712969c7b1,40,51),(0xbde8297c47e35daadeb5,41,48),(0x10d5e1ce69f95077298fd,41,53),(0x2d1b9a75bb95798974ac,42,52),(0x8384b648806d3ecdbf08,42,53),(0x25d19069145f9ecf05794,43,44),(0xbca2c112f2a3cd452e22f,44,48),(0x602a21eaa0735406379b,52,52),(0x8463212661bd77544ea60,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11074 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11074

namespace W113Vega13.C00.N11075
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11075
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11075.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x21a5001338f7556097e4,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02052f052c0a240a22021d041804170a001411]⟩,⟨2,0x12850beb4b4c457b3f66,0x110101000120,[.raw 2 0x35ddfdf 23 0x12d02053505310a2c0a240a22041a041902120a041413]⟩,⟨2,0xef804c6a6db8656484,0x1001010100120,[.raw 2 0x1f777df 21 0x133020531052c0a2402210220021d021902120a11]⟩,⟨2,0x10b06a6ee9dba6551d00,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020004013502]⟩,⟨2,0xa1dcf34346e3d659ef0,0x1021010000110,[.raw 2 0x1f77fd7 19 0x130020534052c0a240420021c021902120a0f]⟩,⟨2,0x2437c179fa65c01c7b9c,0x1001010200110,[.raw 2 0x1f77fd7 19 0x133020534052c0a240420021c021902120a0f]⟩,⟨2,0x26af0b970c6c8af2c814,0x210010000111,[.raw 2 0x3df7fd5 8 0x134020135020c04]⟩,⟨2,0x16707ac16130b877f6e8,0x110020000111,[.raw 2 0x35fffd5 25 0x134020a350532052c052b0a2402200219041802170a0c0f15]⟩,⟨2,0xa5c6be4a83744a9f8dc,0x1001010111021,[.raw 2 0x1f7757d 23 0x53505310a2c0a240a22041a041902120a041413012d02]⟩,⟨2,0xf3a23cfd5b6f7993336,0x110101011021,[.raw 2 0x35ddd7d 21 0x531052c0a2402210220021d021902120a11013302]⟩,⟨2,0x131408d4d7e77222ee54,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13002240223060135020004]⟩,⟨2,0x7c56a73af4c0ad343a6,0x110101211001,[.raw 2 0x35ddd7d 19 0x534052c0a240420021c021902120a0f013302]⟩,⟨2,0x4e5fe8e1ab447eb608,0x1011021000011,[.raw 2 0x1d7dff5 21 0x12b0205350a3405310a2402200219041802120a11]⟩,⟨2,0x119878b5b3aea60d71d2,0x100120111100,[.raw 2 0x37df55f 21 0x5350a3405310a2402200219041802120a11012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11075.length) := [(0x10891249459c8cd39d8a,0,40),(0x19c9061e71f41990aa2,0,41),(0x3137c790fc17112a3ac4,2,15),(0x10a94eb9b58437f9344e,2,41),(0x6661e9d1f954b6870838,12,17),(0x2633b2867f48a9b97c98,12,26),(0x8163a05336a82653f10,12,33),(0x1d3360f8255c16899914,13,33),(0x14e776267f3dc0ffcec,14,29),(0x5463155e87777b775c2c,14,34),(0x177908b2b4f639750758,14,36),(0x43dbebe06981085e2d0e,14,49),(0x9b8374e329eb424f30c,15,24),(0x19250c974e9b2e5aa6f0,15,26),(0x10ea84b0c9c0282cd05c,15,33),(0x2912924f587a369239ea,15,52),(0x358d466fc81a6b0980a0,17,19),(0x125fbd86e2cfc9a55618,17,34),(0x1f80aaa142b4267318fc,17,36),(0x2796cb799eb782b66a8,17,44),(0x3ca7c35ffdda6568566,17,49),(0x1017e9cc481b73da7a3c,18,18),(0x1c183755e734ab690978,18,49),(0x18f2c4523fc0049811f8,19,33),(0x31285721b574afd51b7c,21,25),(0x96d34839e93bca1f37f0,21,36),(0x542680a6c90b54766306,21,44),(0x122c993a2b199ae9a02,21,48),(0x7e98dd9724270ea4138,22,25),(0x14e42b7999832af747e0,22,32),(0x9e3c5c650e09567e838,22,48),(0x41dc8e695e26132a9ec,22,49),(0xaed9d75036f99f77ae4,23,29),(0x4dc4c0b38548fa2e12c,23,40),(0x1627a8d5501f155053a8,23,43),(0x29c837ff160c2a48a74,23,48),(0xbbef68f9805bb928e80,24,24),(0x2911a799d9695ae59b74,24,32),(0x356b2bb1b5beb38b89cc,24,36),(0x63bd18f8dc9ab0bb634,25,25),(0x9acdd73bf259665d1a0,25,26),(0x838ba75516bca470c,25,29),(0x6bb0ee8300fd7f1f5a2,25,51),(0x262ea97da6216d5801e6,26,48),(0x8489466898240de5b5c4,26,49),(0x378d9eebada706d26fe,28,40),(0x3db77f6a6e87aede8b8,28,50),(0x1d37ac016c5c391bcc,29,33),(0x87859e3569976928b5e,29,43),(0x71fafee4dd7d108799a,29,46),(0xedfadd5e97e45f6f1ac,29,50),(0x1de31cde467e6b59dfe0,31,32),(0x67731b4a479193b0555c,31,36),(0x49ccb1a0caa3a909062,31,48),(0x251c3c481d8df9e31d1c,32,32),(0x244dfaa9fd099bed6ea,32,40),(0x2437da8b25a9ad99676,32,42),(0x770b47a942562ed278c0,33,36),(0xc1f37ff6d55bd514752,33,44),(0x44651f1a4b512c9bec08,33,48),(0x74cec8fffc4ab479b956,33,49),(0x415c8dc2c15e2202082,35,38),(0x18157ca2cc0769d3d4a,35,39),(0xea89b03e155b23ff770,36,38),(0x60812a7a56a637c4d78,36,42),(0x7d1c95543ddf3fc9a24,38,44),(0x16c7e02c5b6075130d5,39,43),(0x3070af4b369b6e4476a,39,45),(0xdc23d1597a6a6a26d43,39,48),(0x1e741b93d6045dd2bfd,39,50),(0x915f5733dfe31efd3b5,40,52),(0x2709335f1b677ebf838,41,45),(0x4e2fe7924a64b1e9707,41,52),(0x7f993a41c7e25243184,42,48),(0x4ae2ef682775619f2cb,42,49),(0x57f06b8f250bc9d9cf,42,50),(0x5ffda1f1a87146b732b,42,52)]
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
theorem conclusion : AffineWireTree.Solves t11075 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11075

namespace W113Vega13.C00.N11076
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11076
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11076.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xc86acf0bc9930d6,0x110012000110,[.raw 2 0x35f7fd7 8 0x132020134020004]⟩,⟨2,0x1d28d2ccae8edc0,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013402]⟩,⟨2,0xf412ebeb4846d08,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02052f052c0a240a22021d041804170a001411]⟩,⟨2,0xcf26c92d28f80f4,0x110010002110,[.raw 2 0x35f7fd7 8 0x131020134020004]⟩,⟨2,0x178aa9d2ddd5b8,0x110010001120,[.raw 2 0x35f7f5f 27 0x131020f3405330530052d0a240a220221021d041902131e001417]⟩,⟨2,0x44c84ed727819f4,0x110021000110,[.raw 2 0x35fdfd7 21 0x13202052f052c0a240a22021d041804170a001411]⟩,⟨2,0x1a71da0ac67fcdf6,0x1001010100120,[.raw 2 0x1f777df 21 0x133020531052c0a2402210220021d021902120a11]⟩,⟨2,0x2f6bc292719dd44,0x1001010111021,[.raw 2 0x1f7757d 27 0xf3414310a2f0f2c1e241422041d021c0c1a0a1902123217012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11076.length) := [(0x44aadee55bdb4ee4,0,15),(0x1d7dc1a28fbb7a18,0,26),(0x9f43e89238755bc,0,27),(0x32fe00067c52b54e,0,46),(0x3ecf7aeef273bb48,2,15),(0x3a242635d7bed37c,2,36),(0x6e2f3800ec0f060,12,17),(0x6b1e6aec69b107e8,12,18),(0x1ea9fc922b483f00,12,33),(0x15d8af98c3f07ad8,13,33),(0x9fc7536242b4d8e,13,45),(0x7489f52171509c0,13,48),(0x1ff12034fd68b9c,13,49),(0x896a3346a95ed98,14,29),(0x12d114dd7ad16780,14,34),(0x73e610882d3fa7f8,14,36),(0x156f3abc183bfae,14,49),(0x246b80cc580b1b8,15,32),(0x24de13403a865d4,15,34),(0x11df6781c713ceb8,15,35),(0x896f2857e24c5d0,15,45),(0xbb30ad97cd03abc,15,48),(0x7580d4e096929ea,15,51),(0x7c78d9720a82a20,17,29),(0x5273338d9e8a8ee4,17,35),(0x263a1086f3b8d32e,17,49),(0xcf2b3ff006a3e90,18,18),(0xa5780f45f1b5670,18,29),(0x260175a2f2681f78,18,45),(0x5d7bc500a2103f6,19,48),(0x445928e48854a82,22,47),(0x139b13a7b0c7afc,23,40),(0x272c2b8b04f233c,24,29),(0x29553a43a9a9a60,24,32),(0x1ac3ec1156370140,24,34),(0x11f1f47e7a104460,24,35),(0x7e782b524a91f85c,24,36),(0x176667e2aa08090,24,40),(0x47bb0d81b54bb58,25,32),(0x126f09a01d432ea,25,49),(0x20ee3278c78cf6dc,25,50),(0x2ce16c0af8d50e44,26,48),(0x19b3f6e6fd48db4c,27,36),(0x3e48a32e32e226c,28,29),(0xd57e113f11f446,28,40),(0x13f73fb4f7a0970,29,29),(0xdf1487701f6c10,29,33),(0x6556ca56752a26,29,38),(0x126f09a01d432ea,29,49),(0x1b4a3875b39ef54,30,48),(0x116bb7eac2dc1b80,30,50),(0xebe0a640c208e14,31,48),(0x7a91d48031b32a8,32,34),(0x5442c83ddb997870,32,36),(0x13a0d341a96473c4,32,47),(0x29318aab3858b344,33,36),(0x2ab120f4b4d6db2,33,47),(0x1294e1a2f93a9cfe,33,48),(0x3d86b22fe902385e,33,49),(0xf3a30ea4fc3394,34,42),(0x75cb3e235635f20c,34,46),(0x66d932cc53faa9c8,34,51),(0x3f668d56dd088f0,35,38),(0x79f8b68eec9b25a,35,42),(0x5d594d1b411a5a08,35,47),(0x2c53513bb3f0c2b4,35,51),(0x11c03f14476d1c,36,42),(0x239293d8901eabe,38,48),(0xb261acb8173b1d,38,49),(0x409141db37041de,39,48),(0x2a00a86ab6b3d8,39,49),(0x1180b61cc0c93ef,40,43),(0x28c49da9618ef40,40,44),(0xcc7ba3adad5c16,40,51),(0x2040645e4f4f331,40,52),(0x4a5e945c791c3cf,41,48),(0x291c30876630bc0a,43,50),(0x995666788b9350d,44,46),(0x38589f4a1f472496,44,50),(0x4da225669163b219,45,45),(0x276a0981f00cc85f,45,49),(0x7f098f63edbcc28,46,46),(0x37a39fcdf3f842d8,47,48),(0x2ba86286eee7e987,50,51)]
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
theorem conclusion : AffineWireTree.Solves t11076 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11076

namespace W113Vega13.C00.N11080
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11080
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11080.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xa1d341631cd5f77af9a,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0xc44e9da7c3c1d26b73c,0x110021000110,[.raw 2 0x35fdfd7 31 0x132027d361934192f01962c0329022864243222141d0a1946183c1702de19]⟩,⟨2,0x7a1330ce2f466e0b0de,0x110201000110,[.raw 2 0x35fdfd7 31 0x12d027d361934192f01962c0329022864243222141d0a1946183c1702de19]⟩,⟨2,0x7338fe0b96f12198026,0x110101000120,[.raw 2 0x35ddfdf 25 0x12d021e3505330531052c01280a220c1a1019021802122815]⟩,⟨2,0xc21626b01e7dfd8efa0,0x110100001120,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩,⟨2,0x43841183e8d4ea5f820,0x1011010000210,[.raw 2 0x1d77ff7 8 0x130020136020604]⟩,⟨2,0x3bacfc9c3023e2629aa,0x1001010100112,[.raw 2 0x1f777d7 6 0x13402013302]⟩,⟨2,0x2f782d75bb08ed6f17a,0x1021010100110,[.raw 2 0x1f777d7 28 0x881300b2a03290b2707b62201dc201e1a01be196e160a9413013302]⟩,⟨2,0xdea9f7a8809c403496e,0x120100111100,[.raw 2 0x37df55f 27 0xa360a350a330f30052f28220e20021d0218020f0a043217012b02]⟩,⟨2,0x729763f78470bbc5e0c,0x120101011001,[.raw 2 0x37ddd7d 28 0x133020881300b2a03290b2707b62201dc201e1a01be196e160a9413]⟩,⟨2,0xffccc56fb24502b86e,0x1001210111001,[.raw 2 0x1f7757d 31 0x7d361934192f01962c0329022864243222141d0a1946183c1702de19012d02]⟩,⟨2,0xa924556c3eaaeb82a28,0x1021011000011,[.raw 2 0x1f75ff5 27 0x12b020a360a350a330f30052f28220e20021d0218020f0a043217]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11080.length) := [(0x1ef23af9d5a22a17574,0,42),(0x5733dd04ce2ddd9450c,13,13),(0x5cb8dc901475cb2faf8,13,14),(0xa66e926965b5a336c98,13,18),(0xb1e727273426924d574,13,25),(0x1b1b3c9c1d349936645c,13,49),(0x1c563a91644fd103d2c,14,14),(0x6e092ffc32bd34d7330,14,18),(0x3d5d0dcab788c09c8b0,14,19),(0x170943014189a1f5fa2a,14,44),(0x43170c52d357900d420,15,24),(0x2a975567413006e764a4,15,54),(0xddd4fdb518b2c71188e,16,48),(0xe098d76ab74381d4228,17,25),(0x7ba251085aef453dd4,17,29),(0x92682ed73ba95856ac,17,41),(0xe1e007c77971baf776,17,49),(0x12ef99db24d54d69794,18,18),(0xd4a000fc1cc0f23498,18,31),(0x102e7f3af581e2959c8,18,39),(0x7365c18b38f1b621e10,19,25),(0x2f5700a3dc154187af2,20,54),(0x1f394c57d2ad13ea0454,21,34),(0xcd7549043fdf616b1c8,21,36),(0xa8d4917e0f0c9cad7c,21,40),(0x3a75a00567eaf6b621c,22,34),(0x12c148422887bfbab760,22,49),(0x47251dae8878899a818,23,29),(0x2fefce3dd6a1c40c4e4c,23,34),(0x3d50272507e0bd06de4,23,40),(0x3eaaedcb3148fa0b128a,23,48),(0x302c81c6c889aec3b54,23,53),(0xadf29a885a5f0195f0,24,24),(0x2296386cc84485fe16a,24,40),(0x1a51aa2e1163b75b9e,24,41),(0x2106afb2c6f3fd95a2,24,42),(0x94ccf9a0fb2fdf41e9a,24,48),(0x19f5fbaaa1f46d156602,24,54),(0x23a5ac62c6d69b1dab8,25,29),(0x209f1aba47e746a25c74,25,32),(0x30ff21ea08619a7cedc8,26,34),(0x1321eaf8aa81f4d2db36,26,47),(0x199c4b51c4a359fb2dc2,26,48),(0x135d2ee120321886d22,26,49),(0x4feffdb2e7b590d9a26,27,45),(0x1bcd29ceeace8499c2,28,40),(0x3ac13b4d08dfac69dc,29,30),(0x2d25865c8eb40d09120,29,32),(0xa232b6544d26fe11ec,29,50),(0x351fc7e66d8850be708c,30,35),(0x9d72d32d868a9559b2,30,54),(0x31c1b851672054651c0,31,45),(0x4802649db2338c12264,32,32),(0x1496b9223ccb0534c54,32,40),(0x60a6d679d35aef5868,32,41),(0x1c6f08703703cfd4a6da,32,54),(0xbb18e67c2d197b8a07c,33,36),(0x1cc51e0736582f7f737a,33,49),(0x431c3429e9a2700970cc,33,53),(0x205818dc55a4cc6c259e,33,54),(0x243d2334628de0990e6,34,38),(0x19e0aece41290ed9ea0,35,41),(0xd700a0d8d4f4265bfe,36,38),(0x3b005bd8c53c161eff0,38,49),(0xa3d5321aae3127eb4cf,38,53),(0x500297949b871f98439,39,45),(0x1fc786f738b555c91c3,39,48),(0x74935e84a5642c385b,39,53),(0xca0535488877fc193d,40,43),(0x6412357bb8648249a31,40,45),(0x1bd18400f827f8407c9,40,51),(0xb13e21f88dcb0daba7,40,53),(0x469d6a2fe7e2b1e8fb3,41,48),(0x52f04d4a42c6051fe6c,41,50),(0x5924dc7c6bedc0e3d23,41,51),(0x36c3782530c9b17638e,41,54),(0x60151ed3ba2e0a1d772,42,48),(0x139596183fd6bd087d9,42,52),(0x3a700fd01fd47de627f,42,54)]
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
theorem conclusion : AffineWireTree.Solves t11080 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11080

namespace W113Vega13.C00.N11081
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11081
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11081.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x17a70e0483fec,0x110021000110,[.raw 2 0x35fdfd7 23 0x1320205340533052f052c0a240a22021d041804171413]⟩,⟨2,0x77d414594dba,0x110201000110,[.raw 2 0x35fdfd7 23 0x12d0205340533052f052c0a240a22021d041804171413]⟩,⟨2,0x157065df888ac,0x110101000120,[.raw 2 0x35ddfdf 25 0x12d021e3505330531052c01280a220c1a1019021802122815]⟩,⟨2,0xeb2e055004f2,0x1021010000110,[.raw 2 0x1f77fd7 31 0x13002019b33012a3c243c2364221e200a1f161c1e190a160a120a1001d219]⟩,⟨2,0xd0e7927124ce,0x1001010100112,[.raw 2 0x1f777d7 6 0x13402013302]⟩,⟨2,0x7b15772823f0,0x1021011000010,[.raw 2 0x1f75ff7 10 0x1360201330222020206]⟩,⟨2,0x2b1d53ca6b92,0x110100001120,[.raw 2 0x35dff5f 22 0x13502012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11081.length) := [(0x31b577a38992,2,19),(0x2189aa15b2a24,12,26),(0xf5a03430724,13,25),(0x807bae93ec7c,13,26),(0x17c8326c30074,13,35),(0xe0c9fe6f6fd6,13,45),(0x1afda62b1c84c,13,46),(0xbdd5387041d2,13,48),(0xa05d06903748,13,50),(0xaa2a55b64840,13,52),(0x5b74acee9116,14,19),(0x2666f9c2afbec,14,34),(0x517b25143e610,14,36),(0x2bf17696447ee,14,48),(0x20a2c285474ae,14,49),(0xc1c8bb0c6d54,14,50),(0x21542ffea5868,14,53),(0xab9f35dbffa8,15,48),(0xacb156d6fc90,17,18),(0xd6414e87a432,17,19),(0x522ff878b91c,17,25),(0x4efe6bcd9324,17,29),(0xb31a6e772400,17,35),(0x26731fd168418,17,49),(0x351087d0729a,17,54),(0x4198f7546330,18,18),(0x954f28ad017c,18,25),(0x1c53b477dbb0,18,29),(0x294b5474fb760,18,54),(0x120c6ff438388,19,35),(0x22c5403d71ff6,19,45),(0x488e1dadc961b,19,48),(0x22ad677dc49e1,19,50),(0x1707ffa137298,21,34),(0xba828e07f000,21,36),(0x44590680342,21,47),(0xdf9ddbae31f8,23,29),(0x6106ebdb8fa78,24,34),(0x75d2cfa4fb5c4,24,36),(0x5c730d454b362,24,48),(0x20077812c7e8c,24,51),(0x25bc08d54fe6,24,54),(0x73dcb6d97db0,25,26),(0x6b5220456ed4,25,29),(0xc605059ec1f0,25,33),(0x587ffde739400,25,35),(0x9051a5ba05ea,25,49),(0x10f8ba4c0269c,25,51),(0x4abe223330788,26,34),(0x202abda9832f0,26,35),(0x21562f70d26e2,26,47),(0x3f9759de11f4e,26,48),(0x121c245f939c,26,51),(0x2ff17afe8bbec,27,34),(0xc6bb66ec205a,27,54),(0x10c4d50ad9512,28,49),(0x14e7266a16c60,28,54),(0x16d77eadee1a0,30,35),(0x81d63bd79edc,31,48),(0x64008d91005e0,32,34),(0x543acd1c987d8,32,36),(0x2242c016ea6d8,32,49),(0x12351d1f3de40,32,50),(0x5ca8f3139324,33,34),(0x2ff17afe8bbec,33,36),(0x318ff751fc210,33,49),(0x2a31c38f0b762,33,51),(0x259db071ae198,33,53),(0x51d603e2ae84,34,42),(0x5584a4d3b909e,34,46),(0x141d4be5a792e,35,49),(0xd29300c77d39c,36,52),(0x1744043c546,39,49),(0x2b335fe6c20c,39,50),(0x28f1533e1be3,41,45),(0x7f464e7ab16a,41,51),(0x1f14ada568f2,45,50),(0x3d44830445cf,47,52),(0x60ac91002a46,49,49),(0x46d7b0fafd3cb,49,54),(0x74ce87e9d0fb1,54,54)]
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
theorem conclusion : AffineWireTree.Solves t11081 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11081

namespace W113Vega13.C00.N11082
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11082
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11082.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x22ae8c6b24636002c0,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x1570320bbceb37ba3e,0x110102000110,[.raw 2 0x35dffd7 8 0x12d020135020304]⟩,⟨2,0x29fbcc34a2b6b124,0x110101000120,[.raw 2 0x35ddfdf 23 0x12d0205330531052c0a22021a0419021802130a030f13]⟩,⟨2,0x1b04a04167dcc9eb0a,0x1021010000110,[.raw 2 0x1f77fd7 31 0x13002019b33012a3c243c2364221e200a1f161c1e190a160a120a1001d219]⟩,⟨2,0x31999b3d2d559fb476,0x110020001110,[.raw 2 0x35fff57 24 0x1310203c2350b2a042902de242821461d6e186e1705d511]⟩,⟨2,0xefce0afa819dc0ade,0x1001010100112,[.raw 2 0x1f777d7 6 0x13402013302]⟩,⟨2,0x58388cbe47b2da806,0x120101011001,[.raw 2 0x37ddd7d 28 0x133020881300b2a03290b2707b62201dc201e1a01be196e160a9413]⟩,⟨2,0x5d1cb4338a60ab5ee,0x110021000110,[.raw 2 0x35fdfd7 21 0x13202052f052c0a240a22021d041804170a001411]⟩,⟨2,0x703c47fe22ad38488,0x110101011002,[.raw 2 0x35ddd7f 6 0x13302013402]⟩,⟨2,0x5f4e542954e4d24a6,0x1001010111021,[.raw 2 0x1f7757d 23 0x5330531052c0a22021a0419021802130a030f13012d02]⟩,⟨2,0x471602152e298bc1a,0x1001210111001,[.raw 2 0x1f7757d 21 0x52f052c0a240a22021d041804170a001411012d02]⟩,⟨2,0x9e0fa3183e0412f6,0x1201010111001,[.raw 2 0x1f7757d 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11082.length) := [(0x1713f507f7a6987e00,0,33),(0x42792a208f3c55b4b0,2,15),(0x4c24b2f068ababe67c,2,19),(0xabaf09217e44c3d0,4,33),(0xd3cdc2956037e3ad0,12,17),(0x46c11897e75010bc34,12,26),(0x133554934be11b116c,13,18),(0x178a0a20c94b41b58c,13,33),(0x5cfb660604ced3b50c,13,49),(0x5cd512e8d0568a4a4,14,19),(0x666ca527c7fec2beb8,14,36),(0x4f076c8334b74dc7c2,14,48),(0x36dce47ef460b900ca,14,49),(0x12b9bc01d298c7f50c,15,33),(0xae368ed659dc91d40,15,51),(0x1e97452a48cbf2885a,15,52),(0x1cfe2fac22f8dbc060,17,19),(0x14015ef8401ff7dd18,17,34),(0x4201aaea37789440c,17,48),(0x2a36f80749c25d6c6a,17,49),(0x2308219e7e1a04be0,18,40),(0x24e2ed3bb8ad8711ee,18,49),(0x15c2e15b8ba42bced4,19,35),(0x77e152b29f5ad68dde,19,48),(0x309782337f3ff3a48,20,24),(0x3385f632eb643a70fa,20,48),(0x90613b36cb9842701c,20,53),(0x4292815e5c76dc5708,21,36),(0x1c8324ceee9aa48dfc,22,50),(0x23e4630c85e8d7636,23,40),(0x5f6e1ebebb6fa15448,23,45),(0x57e391fadb19445842,23,51),(0x63bde28663163a40c2,23,53),(0x163aeb3462c51783a4,24,24),(0xd1826ed8f819959a4,24,32),(0x7a21c1fed6814c232c,24,36),(0x4da7115ba01adff14,24,40),(0x57fc6307aa6a28e6ae,24,44),(0x1272e4cc54f170c980,24,48),(0xf71dea7865c9f2df8,25,29),(0x85bded6f8b01e89c3e,25,53),(0x9de82e56d96284906c,26,34),(0x18bb3287d98cd9b5cc,26,47),(0x3f5919a9e8ede9cf00,26,48),(0x27e5a408027777d5b6,26,51),(0x14b4022be7fcf0854,27,29),(0x22cde36830ac8977cc,27,34),(0x13b51cd70e82896474,27,36),(0xe974cda0c8f8a199e,27,48),(0x104e88d190c0d918e,28,40),(0x2a5c5a1de00b2d890,29,29),(0xc1385c076aa24f47e,29,43),(0x725ed59e2b2b400f60,31,34),(0x85c131c4383968bce,31,51),(0x96a7360987f7d95d8,32,32),(0x410b28a4aab3d3b1a8,32,34),(0x53e4e35af237ee1a4c,32,36),(0x499bbf381dbed4b53a,32,49),(0xa7da36739b0c58b78,33,36),(0x1d06da8bcab9f40c8c,33,46),(0x7d9904271a27142c0,33,48),(0x22a9f58675bcc9a2aa,33,52),(0x57f438a84baf0a078,34,38),(0x5288e1e01e50bbfba,34,42),(0x6ffd77a3397a11b98,35,39),(0x11e2faf5888eac1380,35,41),(0xd092d2e49e7206c6e8,35,47),(0x62ae5cd631e47a03,38,44),(0x3e1cdf3063ce5b012,38,45),(0x141caa9a244969883,39,48),(0x5d857418c831f72f6,39,49),(0x194bf5ea9ef66e7,39,53),(0xdb090c15ca38c644a,40,44),(0xd4c61f0e9a5b07242,40,45),(0x3065304998f08daa7,41,45),(0x7b15170666a97478f,41,51),(0x34e25efdef9760036,42,48),(0x395757eebc03129eb3,44,50),(0x244a8c95e371f52743,47,49),(0x1a73a91de78ff23057,52,52)]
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
theorem conclusion : AffineWireTree.Solves t11082 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11082

namespace W113Vega13.C00.N11083
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11083
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11083.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5a09a0b4052d0750b8,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02052f052c0a240a22021d041804170a001411]⟩,⟨2,0xa8ab120650cd8b655c,0x110101000120,[.raw 2 0x35ddfdf 21 0x12d0205340531052c0a22041a0219021702130f11]⟩,⟨2,0x683819d1753dffdef6,0x110021000110,[.raw 2 0x35fdfd7 21 0x13202052f052c0a240a22021d041804170a001411]⟩,⟨2,0x29556470ed75d89cce,0x1001210111001,[.raw 2 0x1f7757d 21 0x52f052c0a240a22021d041804170a001411012d02]⟩,⟨2,0xd61a3c423ffe98da2,0x120101000111,[.raw 2 0x37ddfd5 29 0x12d020004283405331e30052c012828231e22041a0619081804162d17]⟩,⟨2,0x2b99062631f49b3a36,0x1021010000111,[.raw 2 0x1f77fd5 26 0x1300200045f3401273224322332221220121c12190810018c13]⟩,⟨2,0xb8925e67984af0142a,0x120101011000,[.raw 2 0x37ddd7f 24 0x134023730012a6e220a1d0a1a0a1620150a0f6e0001a013]⟩,⟨2,0x1496a2989bc201ebc4,0x1001120111001,[.raw 2 0x1f5f57d 21 0x52f052c0a240a22021d041804170a001411013202]⟩,⟨2,0x1d332a0174ee5b7f3c,0x1021010100111,[.raw 2 0x1f777d5 24 0x3730012a6e220a1d0a1a0a1620150a0f6e0001a013013402]⟩,⟨2,0x4b872c3c0b503330e2,0x120100111100,[.raw 2 0x37df55f 10 0x1340222020206012b02]⟩,⟨2,0x414226ce3a1f0e2186,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b0201340222020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11083.length) := [(0xcaeadf1978a5529adc,0,15),(0x205487c365e1cef494,0,40),(0x221153f1bb0c0b020f8,2,19),(0x32d3b42f47af1cf44,12,26),(0x9e55795ce3898833d0,13,18),(0x1f3b094ab35f24e9acc,13,49),(0x29ae23d727d7000538,14,19),(0xf43eeff02411158a80,14,36),(0xe6f23683e81000c31e,14,44),(0x888212afef8751cc8e,14,48),(0x8707e3237e869339f2,14,49),(0x75f7fef5f76d8eced0,15,18),(0x3af4870fec282b2db8,15,24),(0x5f5081710621a7c23a,15,49),(0x3909c4e70d49fa338c,17,19),(0x7a06968caecc0069b8,17,29),(0xed3523022e0787125c,17,34),(0x1448f5f194d8380688,17,36),(0x63c43005fe0685ad24,17,49),(0x4992a2c89536d23bac,17,52),(0x6813455f0dbfd33820,18,21),(0x3e0d3661184c1169fc,18,25),(0x1edcebaec51c69261c,18,26),(0x17b70ee0939f717f00,18,32),(0x4cc04b82b0bcc9048,18,48),(0x47d72d64f918aa905c,19,26),(0x2a73d1b374c93cf92c,19,33),(0xd4f6f595f2aa16770,19,48),(0x2ad43c3ba3326bd3ba,19,50),(0x20af41cf7bce5c9f4d4,21,34),(0x1379acf56b3552f0e2,21,49),(0x4a40bda3e29246b7f0,22,34),(0x87570bf95fd609f28,23,29),(0x1df25eaa3d352cb704,23,34),(0x8710b7f303f99f436,23,40),(0xab6b6292fc2c1f142e,23,48),(0x2c9378e4add313f5a8,24,24),(0x1a5b3204ef42ca610,24,29),(0x1abe71aa7ba752d7f90,24,34),(0x427d4e4acafee79e6,24,40),(0x681e1a629d985bbb00,24,48),(0xc96d1fc6e24457e45c,24,51),(0x503e90888da6dc3508,25,25),(0x53eea9160f00122300,25,29),(0x29c7e7bf30a573b3100,25,35),(0x30af2e229e46c98d02,25,44),(0x776c2a6bee94d57dbe,25,45),(0x2c1a2b01d58cdd3eee2,25,52),(0xf19e512821c1ead098,26,34),(0xa8a81fce5aad445182,26,47),(0xe95cefd725e054b0dc,26,48),(0x13bb59f13ec10f06b66,26,49),(0x476fb0782756f9120,27,36),(0x2d5e51a7422ef7e88,27,40),(0x85466c36d401bb28e,27,42),(0xe4989b1a177cb6a0,29,29),(0x34a07854cc974eee94,29,32),(0x618bfef4c75c5f8aca,29,46),(0xd107f20e526011a710,29,51),(0xe5aaf2097d825cd604,29,52),(0x2b8daee32505ac8f8b4,31,34),(0x743988482027b99248,31,48),(0x93c77e8da9a052b74e,31,52),(0x345887f01e3fddf5880,32,34),(0x1fb6149982305a03364,32,36),(0x25e8c2362aa402275ba,32,49),(0x1456c554b87ef030168,32,52),(0x1d5d7ac134e2a533cac,33,36),(0x11cb21951029865b20e,33,49),(0x599e55d126ebbf8dd6,33,52),(0x2ff0e776f211e8be3a,35,39),(0x23d826ecaeccea20a6,36,38),(0x1cd912d0c172aa2744,39,45),(0x5a753e6532927495e,39,48),(0xb895f29a3781a868f,39,50),(0x1afe9459ab35b2166d,41,45),(0x6746b4123631bf398,41,46),(0x17b9930937cd667bab,42,43),(0x7fa3f36915118ac90,42,44),(0xca7050d48fcac4b98,42,48),(0x153400519dc689f47e9,44,44)]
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
theorem conclusion : AffineWireTree.Solves t11083 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11083

namespace W113Vega13.C00.N11085
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11085
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11085.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7f647f86dcb6a785e9c,0x110010000121,[.raw 2 0x35f7fdd 21 0x13302053205310a2d052c02200419021802120511]⟩,⟨2,0x462defe87803905f3e,0x110010001120,[.raw 2 0x35f7f5f 30 0x1310201eb3201d22d0229282168190a180a17141514141e130a1102cf17]⟩,⟨2,0x2f63ec37370d215ee4,0x1021010000110,[.raw 2 0x1f77fd7 19 0x130020533052c0a240420021c021902120a0f]⟩,⟨2,0x2a382c1da93f3856230,0x110010002110,[.raw 2 0x35f7fd7 8 0x131020132020604]⟩,⟨2,0x49ce1001ca26aacfaac,0x110201000110,[.raw 2 0x35fdfd7 28 0x12d0201af3303c23201af310b290428281f281a6e18018c1705d513]⟩,⟨2,0x4eed17054d4d7bfc5b2,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b020a330f320a3105300a220c20021d02180213020f1e15]⟩,⟨2,0x6ecf020efdb91159f12,0x110100001120,[.raw 2 0x35dff5f 26 0x1320131012d06012a01290128012701261421141a461901af11]⟩,⟨2,0x39524bdbaf49ecabcfa,0x120100111100,[.raw 2 0x37df55f 25 0xa330f320a3105300a220c20021d02180213020f1e15012b02]⟩,⟨2,0xb5adcf0238d150fc46,0x1001010110021,[.raw 2 0x1f775fd 27 0xa330f320a3105300a22021d0c1902180213020f1e15012d020304]⟩,⟨2,0x3a3ed152adfaf2bb43a,0x1001210111001,[.raw 2 0x1f7757d 28 0x1af3303c23201af310b290428281f281a6e18018c1705d513012d02]⟩,⟨2,0x2f068282e7fbf62521e,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x3b1c25e741915ede806,0x1011010000120,[.raw 2 0x1d77fdf 21 0x1300205330a320a310a2d02200419021702120511]⟩,⟨2,0x2975eaf3b64ef3e09e,0x100101111021,[.raw 2 0x37dd57d 21 0x5330a320a310a2d02200419021702120511013002]⟩,⟨2,0x738a699dcd955bf672,0x120101111001,[.raw 2 0x37dd57d 19 0x533052c0a240420021c021902120a0f013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11085.length) := [(0xe8e9facc356ed0df0c,13,13),(0x752483eb8f199630f0,13,17),(0x770d51e80c3f96000a0,13,18),(0x3b6304faad06a84b9c,13,25),(0xf6bc9cb9633c394a00,14,18),(0x699a199cb48d18aa6d6,14,44),(0x69641b023359a779580,15,26),(0x5168778cb000275b00,15,33),(0x33b3ae3e8e4e5722bac,15,50),(0x6e3de0f22d8ffccd418,16,33),(0x79e24365f1ccf900b78,17,19),(0x55ebaa571e2770da40,17,25),(0xaa32f69e13ce9a4a58,17,48),(0x5586805ddb00e67dd6c,18,22),(0x14ae45b29f528941178,18,29),(0xf82fb2dc28c2dd340,18,39),(0x35d6eed8b8fac7bbafe,18,44),(0x239f81ff04a03b91694,19,35),(0x29b1701f6174b6ab5d0,20,24),(0x9e78d6390c87b242492,20,51),(0x221f0f81357342e3f78,21,24),(0x939064f62fe6e0e600c,21,25),(0x14ab31c3ad8e92b24228,21,49),(0x142ba06074818242d16,21,51),(0x1aa10dc30e7ebe5d994,22,24),(0xcd38aeed1031af3b40,22,25),(0x1a6b49519ec67ce6dc8,22,47),(0x14ae45b29f528941178,23,28),(0x2a50a7064659e7e4688,23,32),(0x1c067f8dcb93c50dd72,23,40),(0x158c7d9133e3ca8b6a,23,42),(0x2282fb99f379de71ec2,23,51),(0x14f177550e682fc1fac,24,24),(0x5198fbd5147864907c,24,32),(0x887d66f768bb6f48a4,24,40),(0x8aa31c5fe3f5d948a2,24,42),(0x696b18583a7bd70bf4,25,25),(0x7a0650face64e724f4,25,26),(0x747da2a55bf5e576874,25,29),(0x1ac363270f837bbfba,25,38),(0x9435d70713261091efa,25,48),(0x9904c1185f997405020,26,35),(0x33b3ae3e8e4e5722bac,27,43),(0x2ee1b3d008aad216cd2,27,45),(0x14ae45b29f528941178,29,32),(0x6bad41baea8182d09b8,29,33),(0x8557e7f0987fd936d9c,30,32),(0x218397ce5ef1e992b86,31,44),(0xefdaa801c8abcafb2da,31,48),(0x130b5a87edc806e81cac,31,50),(0x6be722656c7dc8ee1dc,32,32),(0x1da88a03b997b1b6bc4,32,33),(0xa54c390fed478f0df8,32,41),(0x3bf6024b816a3f5675c,33,34),(0xdcbb6af670a4af3091c,33,49),(0xb0ce5f0afa114c55fe6,33,51),(0x4332ab1243bd611e8f8,35,41),(0x3d3935807073e392b0,36,38),(0xf6cbafb453e768c92,36,40),(0x3d3935807073e392b0,36,42),(0x8d2c72ad3dbbc12e56,38,48),(0x19feb3fbe6c50dac4be,38,49),(0x33dc394f4d1ef271475,38,50),(0xe1b43456f52233a822,39,43),(0x12078b415fc929fb620,39,45),(0x1bcb031c121a86e1330,39,49),(0xce1640a279c2ae89f5,40,43),(0x166c05bba8dbd9f833,40,44),(0x383f72b4b4b85347b5d,40,45),(0x18c012005524e591cbd,40,50),(0x2806970a90cfd4a3133,40,51),(0x1811c2b0267ca0b2662,41,48),(0xd606b403f49f67c900,41,50),(0x204ac3bc9bfa1082311,41,51),(0xaecd282222c9e17e51,42,43),(0x14add217c003633ced3,42,45),(0xf59c095f035bdcba91,42,50)]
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
theorem conclusion : AffineWireTree.Solves t11085 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11085

namespace W113Vega13.C00.N11087
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11087
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11087.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x5367fe34c8011ba03c352,0x110010002110,[.raw 2 0x35f7fd7 10 0x1310201330132012e06]⟩,⟨2,0xb573623ff177b8e4040c,0x110010002111,[.raw 2 0x35f7fd5 10 0x1320131012e06013302]⟩,⟨2,0x13bc648d74e5e651f020e,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013302]⟩,⟨2,0x39be09baf2b65a91c7afa,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d020534053205310a22021d021806170f0f]⟩,⟨2,0x29f8c8e8653aa2547edd2,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d0203040534053205310a22021d061902180f0f]⟩,⟨2,0x125783a33637ceeba31d4,0x110100001120,[.raw 2 0x35dff5f 26 0x1320131012d06012a01290128012701261421141a461901af11]⟩,⟨2,0x1842e3ec11caec877da5c,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13402013302]⟩,⟨2,0x1658330c813a9b67af296,0x110010001121,[.raw 2 0x35f7f5d 33 0x1320131012e060a330532053105300a2d052405220120011d0519011802130f19]⟩,⟨2,0x44b3e7dc2b466863d38fc,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b020534053205310a220620021d02180f0f]⟩,⟨2,0x1d29e1ee4371d0cc8bc54,0x120100111100,[.raw 2 0x37df55f 19 0x534053205310a220620021d02180f0f012b02]⟩,⟨2,0x5b73c638023f9db6ee94,0x110101000121,[.raw 2 0x35ddfdd 29 0x132012e012d0614330f32283105300a22021d0c1902180213020f1e15]⟩,⟨2,0x33304aeb6b4bea40a73e8,0x1001210111001,[.raw 2 0x1f7757d 19 0x534053205310a22021d021806170f0f012d02]⟩,⟨2,0x1551c22541288bffd9920,0x1001010111020,[.raw 2 0x1f7757f 29 0x14330f32283105300a22021d0c1902180213020f1e150132012e012d06]⟩,⟨2,0x492190389b92093a1532,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11087.length) := [(0x69fe02e39f03db5c16a52,0,40),(0xe24259fe2bc82c02185c,0,42),(0x8007bf7c964ae151e812,2,41),(0x796498d6a45716bf7fc0,13,17),(0x8082d51c8543206c7d7cc,13,35),(0xce9b44f0adddfbb949ce2,14,48),(0x364c864e10cda13b7fc4e,15,49),(0xc83a19211953a6b1d0f8c,15,50),(0x1a5a055d1118fd190ef8,15,52),(0x5955e68a037176b08b842,16,49),(0x304e209b193361c98a0,16,52),(0x13632adace55be4c5af8c,17,25),(0x2ae2a2e127942786004b0,17,29),(0x631cb4444f19d520e4ddc,18,18),(0x1c7a9f82bb208a2c80b4c,19,29),(0x2c57204c07910f94f7054,19,32),(0xc33ad22ae39bd301fbb18,19,35),(0xcc0b6fd8c4a52aa77bb7c,19,48),(0x94530437e3285bce8913a,19,52),(0x73ef1118f1391686bf8de,20,46),(0x712213ae4438f846d882c,21,24),(0x557eb84facd964264cf80,21,49),(0x168c31b24fc1cd1fe4b2c,22,24),(0x98567175038aedcd35218,22,49),(0xe1dcc49fbb073441ded4,23,24),(0x3713d7c5a0eeceb7ddb14,24,24),(0x5ed9e031b01baff51520,24,28),(0x10b3b1e2d1341b98882b8,24,29),(0x2e0c516ab1cd96f0145d0,24,32),(0x8b8ef1c3f955a9662866,24,40),(0x3767d6f004a4862f51a4,24,41),(0x18885372355c0fde8afa8,25,25),(0x513ad9f3f2b43302fed18,25,28),(0x35efc9836e5c54e3ee050,25,35),(0xb5b66381d22dbc0e9ce66,25,48),(0x4c7e3f9d8f18a4ce8724,26,26),(0x1a556f61c2a72f2ee5710,26,29),(0x90aef5176c8704225cdbc,26,34),(0x9270b3d008ef51c150310,26,35),(0xdcec1792ec63ab305fcf4,26,52),(0x441da36350c211f3edaf0,27,36),(0x1e1621c1d39b606fb96bc,27,48),(0x9519cbe77d4315388b860,27,50),(0x8c902143acbd8372db880,28,46),(0xfa2b5d5461223df16560,29,29),(0xe0c090ef0f646dafdc48,29,32),(0x362c23495c09b4ed1b0a4,29,33),(0x2c90b7ac6ba98855f1b8,29,42),(0x258c22e7bb8c53c1bfe00,29,46),(0x6dde359f2f713e71b790,29,52),(0x2a8912fff9c705596b068,30,32),(0x2aea6232e83dceb04a9d0,31,36),(0x8212fd3dceff5347074d4,31,48),(0x6041c2d3ebf7a86c826a0,32,32),(0x70b7a002bc3fb77ff066,32,41),(0x5de6e36a31091b48f2140,32,49),(0x92eb2c559973ddeaa5c78,33,34),(0xe49538a524ecb09594f98,33,49),(0x894c312b045c322097a92,33,52),(0x6f2e7f20a047bf92edd6,35,38),(0x690ccfb93a95ad7132d0,35,39),(0x1f8cb111d78787a2c3418,35,41),(0xc85a8cc3fef45142aca8,36,40),(0x2a6c0e752a9b5fb2eaaaa,38,49),(0x3396831b6fe4b34918e89,38,50),(0x11a206930b8cd3a548f63,39,45),(0xa04fef38162bbb434ad,39,48),(0x1bcca86d71ce7e5c7b7,40,42),(0x28731be0649276ef21012,40,43),(0x5090626fa1e2265c83ae,40,45),(0x45d436b5f37dadba211d,40,48),(0x4f992685eca16b027919,40,50),(0xba929bedce035d726f27,41,45),(0x92a14a942da26a6e36ef,41,46),(0x8d81508b472e8568a796,41,48),(0x8949a45144e1a36c91d3,42,46),(0x3faaef421c59809e421c,42,48),(0x6d56cf0d02c4896ae11e9,47,48)]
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
theorem conclusion : AffineWireTree.Solves t11087 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11087

namespace W113Vega13.C00.N11088
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11088.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xcb346789dab3e231f58,0x110021000111,[.raw 2 0x35fdfd5 12 0x12e0201340130012f022408]⟩,⟨2,0xbb4cbf6b1ce5a0f6704,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013302]⟩,⟨2,0x10114123388587e5714c,0x110010002110,[.raw 2 0x35f7fd7 10 0x1310201330132012e06]⟩,⟨2,0x1a911c378b8c0247130,0x110010001120,[.raw 2 0x35f7f5f 29 0x1310219330187326e2d012a01291e2140190a180a150a14141301d217]⟩,⟨2,0x1eb2b39f458f836409c,0x110201000110,[.raw 2 0x35fdfd7 32 0x12d02553214310f2f192e0f2c022832241e220c1f061d041b1419201801821b]⟩,⟨2,0x4fabbdf095bbae598f4,0x110201000111,[.raw 2 0x35fdfd5 16 0x132012e012d0601340130012f022408]⟩,⟨2,0x1897e8eec60e9d709122,0x110101000120,[.raw 2 0x35ddfdf 28 0x12d0219345a327331192c012902280a21281a2e190a130a1001be17]⟩,⟨2,0xf370f7373c9c88b9362,0x1012010000110,[.raw 2 0x1df7fd7 21 0x130020a34053205310f2e0a22021d021806120f11]⟩,⟨2,0x27dec33346964763cb0,0x1012010000111,[.raw 2 0x1df7fd5 14 0x1320130012e060134012f012d06]⟩,⟨2,0x45c6336428c843814fc,0x1021010000110,[.raw 2 0x1f77fd7 31 0x1300205340f3205310f2e052c01283224322306210620041d041c0212321b]⟩,⟨2,0x1aafd4c85573970803a,0x1001210111000,[.raw 2 0x1f7757f 16 0x1340130012f0224080132012e012d06]⟩,⟨2,0x142c1970c7d453e7e82,0x1110010001120,[.raw 2 0x15f7f5f 25 0x131020c040a34143205310f2e0f2d0a22021d061902180f13]⟩,⟨2,0x3301147d59478b77d52,0x1001210111001,[.raw 2 0x1f7757d 32 0x553214310f2f192e0f2c022832241e220c1f061d041b1419201801821b012d02]⟩,⟨2,0x4740a8e65122fe679ce,0x1001010111020,[.raw 2 0x1f7757f 25 0x53405330a321431053006190213020f0f110132012e012d06]⟩,⟨2,0xa1ca50154917c5298c2,0x1011020000110,[.raw 2 0x1d7ffd7 12 0x130020134012f012e022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11088.length) := [(0x79330d9e98769360f40,11,19),(0x405e3635d0d1fef33bc,13,14),(0x14e9f98a0af5489ad6f0,13,18),(0xb0af8761d24ff5a56c,13,22),(0x1995e1e85c27062f3958,13,26),(0x3f45a915186b81bae8,13,33),(0x3ecc77818df0aa7f0d0,13,35),(0xa9bab871c98a3d48bc8,14,49),(0xb17fbe1d0ed1528798,15,15),(0x51b3d7c84ad864d60ec,15,32),(0xd70672f5cfbcb3d286c,15,33),(0x1216218bd88b5d98e75c,15,34),(0x24b6399e518cfefe8712,15,46),(0xeb4b2efb1c03faf16a0,15,48),(0x321415ed211a61c77744,15,50),(0x79f6c18404c7aa9b488,17,19),(0x60e8fa2d43d4a2936e4,17,45),(0x7cd5ff3c5c07956df60,17,47),(0x1269f60f1573f0ca2646,17,49),(0x1727c174c57e99c5f59c,18,18),(0x38c317305535df69cf96,19,45),(0x95ea488923558532d34,21,29),(0x635e2a030063c0c19ef0,21,36),(0x2d44d3c2d6b1e6ac6ef4,21,49),(0x1fed3c838db6736d4f0a,22,46),(0x11f1638f446d5967c306,22,49),(0x356fecf2c34769fb04c,24,24),(0x2bb7156134fabf5af29c,24,34),(0x19dd1c6607422e12389c,24,36),(0x2c2295ce019fb1dbe94e,24,48),(0x13978d66908afe18c226,24,50),(0x5b76a2998bb9ca8113c,25,25),(0x1337b784b3f37185bcc8,25,32),(0xe808651af4901c62284,25,33),(0x2fe9fbd1fce761073b54,25,44),(0x14337a39a3f224ed7d34,25,52),(0x290ce9c0608d0149b9c4,26,34),(0x79ebebd9950cf9784544,26,35),(0x1fef38e73da784db2476,26,48),(0x42be8573e103a702dd8,27,29),(0x417ff517c407c12f89c8,27,36),(0x229f2d9077384820bba2,27,48),(0xcc157fd4d47c0fe30ee,28,49),(0x83c2f55cc15b479ffb8,29,29),(0x133a41aa1ddb340c4e94,29,32),(0x2ad14587a4b9fabc52,29,38),(0x666c078d0861cebff6,29,39),(0x392273d18f1daec1a6a,29,45),(0x657ff0b4d347b1f3974,29,48),(0x799fd34abf3aa8f9db0,31,36),(0x57bd7bac69eeaa28ccc,32,32),(0x5a1242c2de610c6c4e,32,46),(0x11626d22f0775de49ddc,32,49),(0x212c62cd344aca227e34,33,34),(0x569d5a8bd080831c3e88,33,36),(0x14ca9ea5ec1d95add154,33,48),(0x672cfcb4b9621bc5a1c6,33,49),(0xb6f72c7263c2d1e7988,35,38),(0x67fc31b9f1adc1156e8,35,39),(0x2dd5e5a0fd335bc402,35,40),(0x8a1fbe31af5a1bea042,35,41),(0x166f90fb6ed590e87ee8,36,38),(0x40827ebcd59b35b6fa4,36,40),(0xa2294e5802de4471fe2,38,48),(0x4034b10137a26f96bca,38,49),(0x1a7b0f2b38aa00c0361,38,50),(0x2247faf34e2d147fc19,39,49),(0x5ad5d2d4f01774fe7,40,40),(0x2f2bed76c40121e94c6,40,43),(0x6165096644da6ad0aba,40,46),(0x360697935fa4022bbd9,40,50),(0xc4856b789db74b9416e,40,52),(0xac012fe5b5cba9f1142,41,46),(0x40d4de00dd6d7853144,41,48),(0x348056d005223637d3c,41,50),(0xdeb6876cdbe62b0105,42,50),(0x275afb3514a002fb9a41,44,46)]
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
theorem conclusion : AffineWireTree.Solves t11088 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11088

namespace W113Vega13.C00.N11093
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11093
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11093.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x22b12,0x110021000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x58313,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02052f052c0a240a22021d041804170a001411]⟩,⟨2,27988,0x110010201110,[.raw 2 0x35f7f57 10 0x1320224022306013102]⟩,⟨2,49230,0x1001210111001,[.raw 2 0x1f7757d 21 0x52f052c0a240a22021d041804170a001411012d02]⟩,⟨2,0x2e692,0x1021010000110,[.raw 2 0x1f77fd7 23 0x1300205350531052f052c14240a2302210420041c1413]⟩,⟨2,0x21faa,0x10010201110,[.raw 2 0x3df7f57 10 0x1340223040131020b04]⟩,⟨2,90174,0x120011000011,[.raw 2 0x37f5ff5 21 0x1350205310a30052c0a2202210420021802120a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11093.length) := [(1889,0,0),(2437,0,1),(3510,0,2),(4448,0,3),(3988,0,4),(4385,0,5),(4936,0,6),(4366,0,7),(4386,0,8),(4985,0,9),(5654,0,10),(3980,0,11),(3874,0,12),(0x3fc74,0,15),(0x468e94,0,47),(2466,1,1),(3265,1,2),(4947,1,3),(3865,1,4),(4476,1,5),(5363,1,6),(3417,1,7),(3751,1,8),(4912,1,9),(4665,1,10),(5371,1,11),(5001,1,12),(0x2fa557,1,48),(0x4b5ccc,1,53),(1749,2,2),(4569,2,3),(0x327952,2,4),(4406,2,5),(4969,2,6),(4096,2,7),(4198,2,8),(4943,2,9),(5300,2,10),(4388,2,11),(4246,2,12),(0x3c1e2e,2,34),(0x6b0916,2,36),(2144,3,3),(4413,3,4),(4307,3,5),(4166,3,6),(4204,3,7),(4271,3,8),(4149,3,9),(3909,3,10),(4517,3,11),(4472,3,12),(0x4b1e0,3,29),(0x101c5d,3,32),(0x23cdca,3,34),(0xb00f6,3,44),(2123,4,4),(4361,4,5),(0x16fead,4,6),(4332,4,7),(4315,4,8),(4500,4,9),(4615,4,10),(4256,4,11),(4261,4,12),(0xb1b99,4,17),(0x2f9e9,4,32),(0x32958,4,33),(0x5d2713,4,35),(0x1077bf,4,45),(18960,4,49),(2152,5,5),(4253,5,6),(4306,5,7),(4324,5,8),(4231,5,9),(4160,5,10),(4364,5,11),(4364,5,12),(1918,6,6),(4361,6,7),(4348,6,8),(3860,6,9),(3497,6,10),(4419,6,11),(4485,6,12),(0x8a3f8,6,44),(2361,7,7),(4499,7,8),(4389,7,9),(4826,7,10),(3812,7,11),(3924,7,12),(2203,8,8),(4412,8,9),(4588,8,10),(4072,8,11),(4127,8,12),(1961,9,9),(3771,9,10),(4267,9,11),(4315,9,12),(1857,10,10),(3934,10,11),(4108,10,12),(2447,11,11),(4700,11,12),(0x312ba4,11,48),(0x58005,11,53),(2285,12,12),(0xa56ec,12,24),(32211,12,51),(0x1a6192,12,52),(1417,15,33),(63812,16,53),(96230,18,53),(45270,19,48),(0x43eaf,19,53),(6584,23,32),(0x2b819,23,44),(0x11cb47,24,34),(0xe59d7,24,44),(0x4c1ff,24,48),(0x2c150,25,32),(77868,25,44),(0x41db7,26,34),(0x66aad,26,48),(19694,29,32),(0x1c6d1,29,48),(0x3954a,29,52),(17133,32,33),(0xc58b4,32,34),(0x761e8,32,36),(0x4254c,32,44),(0xa16d4,32,47),(0xceb90,32,52),(0x8d967,32,53),(0x26158,33,33),(0x59f25,33,34),(0x38057,33,36),(0x297b4,33,45),(0x81027,33,48),(0x1d203,33,52),(0x328fe,33,53),(0x15fe48,34,46),(0xb9928,34,48),(0xa1cb5,34,52),(0x252cac,35,35),(0x2bb2a,35,36),(0x18c2e7,35,44),(0x559526,35,45),(0x52c1c,35,52),(0xacb30,35,53),(0x20470,36,47),(0x95112,36,48),(23756,36,50),(0xbec7d,36,51),(1543,39,53),(0x15f359,44,46),(0x1803df,44,48),(0x2aba3,44,51),(0x16f348,44,53),(0xfefa1,45,45),(0x580e6,45,52),(67015,47,49),(0x93a7a,48,48),(94359,48,52),(0x32933,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(97,![27,-40,8,-9,0,-3,-8,12,9,3,18,-19,-17]),(1672,![11,-36,-7,-11,10,-1,-9,40,14,-9,5,-36,-20]),(241,![40,37,36,-12,13,-4,-29,10,6,-24,-36,-5,1]),(244,![7,-29,3,-8,-7,-21,2,24,5,7,-18,33,40]),(63589,![2,0,-1,4,-2,0,0,0,0,-2,1,-1,2])]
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
theorem conclusion : AffineWireTree.Solves t11093 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11093

namespace W113Vega13.C00.N11096
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11096
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11096.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1efeee7ffe4979bfb0,0x1001010111021,[.raw 2 0x1f7757d 21 0x5370534052c0a220221021a041902120f11012d02]⟩,⟨2,0x74297cbd7a1ffe33c,0x110021000111,[.raw 2 0x35fdfd5 10 0x12e0201370134013106]⟩,⟨2,0x11c54c429bf7e0ffc50,0x110101000120,[.raw 2 0x35ddfdf 21 0x12d0205370534052c0a220221021a041902120f11]⟩,⟨2,0xcc43435dbe7d411698,0x12011000011,[.raw 2 0x3df5ff5 10 0x133020135012f012d06]⟩,⟨2,0x2be9191869369f5988,0x11021000011,[.raw 2 0x3d7dff5 12 0x1330201370135012e022408]⟩,⟨2,0x37b01ba047a71eac74,0x112011000011,[.raw 2 0x35f5ff5 10 0x133012f012d06013502]⟩,⟨2,0x1249cedd4ad66494428,0x1001010200110,[.raw 2 0x1f77fd7 23 0x136020533052f052c14240a230620021d02120a000f13]⟩,⟨2,0x94a7e164056faaa7c,0x1021010000110,[.raw 2 0x1f77fd7 23 0x130020533052f052c14240a230620021d02120a000f13]⟩,⟨2,0x35f7389959ba962b40,0x112010001110,[.raw 2 0x35f7f57 6 0x13202013102]⟩,⟨2,0x72ff5181cd4a1e3478,0x110210001110,[.raw 2 0x35f7f57 10 0x134012f012d06013102]⟩,⟨2,0xab8e2dba8aa3dbbaf4,0x1001210111000,[.raw 2 0x1f7757f 12 0x1370134013106012d020004]⟩,⟨2,0x42e9c77de2fa6f5a8,0x1001210111001,[.raw 2 0x1f7757d 21 0x52f052c0a240a22021d041804170a001411012d02]⟩,⟨2,0x127cea7bd643ecb10c,0x1100120111100,[.raw 2 0x17df55f 12 0x1370135012e022408013302]⟩,⟨2,0x2f33d33fec14dc634,0x110101211001,[.raw 2 0x35ddd7d 23 0x533052f052c14240a230620021d02120a000f13013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11096.length) := [(0x1597b88d6a469d59650,0,15),(0x140d4f0916abdb930f0,12,26),(0x41d643a5a4a4decf110,12,33),(0x197d506914ae0e6418,13,32),(0x15d2f9101dba4897d8,13,48),(0x26f7cec44bcc3b25c0,14,29),(0xb481da10ae37337eb0,14,34),(0x8b1c7f59c3e8c5b764,14,55),(0x5864b7cca02b717750,15,44),(0x1350d2049d2432f44ec,16,46),(0x107571f58d26d85f298,16,48),(0x17f61ecd5c2ad8ab8,17,29),(0x2c4bb4ecf8e56b50718,17,36),(0x6f24dfd6425742ff0c,17,45),(0x131bc039a1ec05b4f58,17,55),(0xaed035990408f72180,18,25),(0x89a1d99a44e6fd2eb8,18,49),(0x11dcf1ccba7423f6f78,19,45),(0xd66a87acbf3d323d8c,19,55),(0x1b0b241ea4963a2d7e8,22,35),(0x2b53eeaef3dc77a3570,22,36),(0x2cc0fa0a5a83d7030,22,55),(0x5479c7e8c91f83b0,24,29),(0x448ea2993d4d9999650,24,34),(0x1e25dd4bc3921aa54b0,24,36),(0x50488f3a038a8638fb0,25,35),(0x10aaf05dce3a972d948,25,44),(0x42272352a57cfa21240,25,48),(0x2e00819f5b05a13d24,26,26),(0x9bc17a27b442365320,26,33),(0x6fdae712f4354022e8,26,34),(0x13c2f2847d6590df28,26,44),(0xf5f30add28bd5667e4,26,48),(0x3476968756332374a5c,26,55),(0x121a98db4df92b82268,27,36),(0x440eee363b2ae0568c,27,45),(0x6062d625f5f173e870,28,46),(0x206baa4359fe685230,29,29),(0x8ed9471f89652c9bfc,29,45),(0x25a4c7abfa080b3610,29,48),(0x114d935b8cf94d7320,29,49),(0x142741ab37f45c53498,30,48),(0xde707b97d4c3030d68,31,35),(0x1ae2fbbc23b87bb6b90,31,36),(0x6539eb4a00e0f26a40,32,32),(0x1b157151d7624b0aaf0,32,36),(0x163ae7429eb903eb5c,32,40),(0xe955c7829fa9d3d18c,32,46),(0x324507d5ad99e7fc6d8,33,35),(0x2e1a4f44c1e5892e60,33,36),(0x2b9494a5e41e89b026c,33,46),(0x9e1f0f00f5fdbc8778,33,48),(0xfb3cd583e7bbb32eb74,34,46),(0xac84ec3d6fde2b4b58,34,47),(0x10c66bffbda52c2264,35,39),(0x52dbd76caf75819990,35,40),(0x376f873976c8095d34,36,38),(0x22e8e6a3bca5c98ffe0,36,50),(0x56c29a99b292e063ce,38,44),(0x2322f5c15256b0bdbe,39,55),(0x221e7c8014bd38849,40,40),(0x1087a1bb21f66c1774,40,51),(0xf9e201bea89b54566,41,48),(0x26bfd84c5ada2e412d0,44,44),(0x5ff54d062517b9e5eae,44,46),(0x4ea5c0f13f77d1220e,44,52),(0x7fc56a8b551dda5801,45,45),(0xd45b1e9c6189382342,45,50),(0x2254d3d687067551f1c,45,54),(0x101e6e8d574e9688c50,46,52),(0x24000d4980a7476c02c,48,52),(0x154ab3055a3c1f44d4a,48,55),(0x11674d3f882275bbec0,49,49),(0x808bbcfa19362bc3ee,50,54),(0x28b1be807b6d2139328,50,55),(0x1b6ba3e1b0a2fa6a946,51,51),(0x764cdfebd89c95a6ba,52,52),(0x34349c2aff42e07b1e,54,54)]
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
theorem conclusion : AffineWireTree.Solves t11096 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11096

namespace W113Vega13.C00.N11097
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11097
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11097.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x13c18911,0x12011000011,[.raw 2 0x3df5ff5 10 0x133020135012f012d06]⟩,⟨2,0x23bb67b,0x110011000211,[.raw 2 0x35f5ff5 6 0x12e02013502]⟩,⟨2,0x9464102,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d0205370a2f052c0a240a22021d041804171411]⟩,⟨2,0x6ce97c3,0x110210001110,[.raw 2 0x35f7f57 10 0x134012f012d06013102]⟩,⟨2,0xb9fc250,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13602053705330a2f052c14240a230620021d02120f13]⟩,⟨2,0x9e8ef5f,0x1001210111001,[.raw 2 0x1f7757d 21 0x5370a2f052c0a240a22021d041804171411012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11097.length) := [(0x6634f,0,0),(0xccb3e,0,1),(0xcca33,0,2),(0xcc9d9,0,3),(0xcc876,0,4),(0xccc4f,0,5),(0xcc840,0,6),(0xcca36,0,7),(0xcc9aa,0,8),(0xccb3e,0,9),(0xcc8ef,0,10),(0xcc983,0,11),(0x627b53c,0,12),(0x30d3683,0,13),(0x10575b840,0,36),(0x6b76c1f7,0,47),(0x66490,1,1),(0xcca75,1,2),(0xccb15,1,3),(0xccac4,1,4),(0xcc99f,1,5),(0xcca58,1,6),(0xcc99c,1,7),(0xccbb4,1,8),(0xcc908,1,9),(0xcc9c7,1,10),(0xcc9ab,1,11),(0xcca95,1,12),(0x665d7,2,2),(0xcca3b,2,3),(0xccb64,2,4),(0xcc9de,2,5),(0xccb45,2,6),(0xcc86a,2,7),(0xcc9e6,2,8),(0xcc9de,2,9),(0xcc8b3,2,10),(0xcc9de,2,11),(0xccbfb,2,12),(0x661cd,3,3),(0xcc93a,3,4),(0xcca81,3,5),(0xccacf,3,6),(0xccada,3,7),(0xcc62b,3,8),(0xcce16,3,9),(0xcc993,3,10),(0xcc96c,3,11),(0xcca9a,3,12),(0x1e666406,3,32),(0x5a2725b2,3,35),(0x2340fba2,3,48),(0x664ef,4,4),(0xccb72,4,5),(0xcc99a,4,6),(0xcc908,4,7),(0xcca17,4,8),(0xccae8,4,9),(0xcc7df,4,10),(0xcc8d3,4,11),(0xcccb1,4,12),(0x210a3c20,4,44),(0x66059b8c,4,46),(0x6644a,5,5),(0xccba0,5,6),(0xcca10,5,7),(0xcc9bf,5,8),(0xcc975,5,9),(0xccb1f,5,10),(0xccaf0,5,11),(0xcc928,5,12),(0x66451,6,6),(0xcc8de,6,7),(0xccc09,6,8),(0xcc9e5,6,9),(0xcc7b2,6,10),(0xcc848,6,11),(0xcccc1,6,12),(0x665c7,7,7),(0xccace,7,8),(0xcc9f7,7,9),(0xccba1,7,10),(0xcca9b,7,11),(0xcc7f8,7,12),(0x6626f,8,8),(0xcccc3,8,9),(0xccb6f,8,10),(0xccbe4,8,11),(0xcc8b7,8,12),(0x663aa,9,9),(0xccab6,9,10),(0xcca90,9,11),(0xcc996,9,12),(0x66547,10,10),(0xcc91a,10,11),(0xcc909,10,12),(0x66441,11,11),(0xccac8,11,12),(0xe68e034,11,13),(0xd15d2805,11,48),(0x665f8,12,12),(0x318ca9,12,18),(0x159511af,12,24),(0x3fd0ae52,12,25),(0x2ccd037,12,26),(0x1836c5fe,12,33),(0x1c62585c,12,47),(0x8cd6afb,13,18),(0x5b48e7,13,33),(0x23cfea1b,13,35),(0x22f84b,13,46),(0xdd6e799,13,50),(0x21ed5530,13,55),(0x230035da,14,36),(0x410bad6,14,47),(0x3f9c469,15,36),(0x7082436,15,44),(0x546fc86,23,47),(0x354ae7b6,24,34),(0x7593de,24,36),(0x114e9494,24,44),(0x2c2ce4d9,24,47),(0x3c3d9c1,25,29),(0x7e697f4,25,32),(0x257c811,25,33),(0x39637569,25,34),(0xf1a5484,25,44),(0xa2f25df,25,45),(0x368e877a,25,48),(0xa737a0,29,46),(0x5c8bc2b,29,48),(0x5d86f143,32,36),(0xcec4336,32,46),(0x5dd534,33,38),(0x1e478d7,33,46),(0x106e64c2,33,48),(0x34049e1,34,38),(0x107a3152e,34,46),(0x11344441,34,51),(0x128362b,35,38),(0x147e5db2,35,44),(0x57d6c8ec,35,45),(0x1b1c2729,35,46),(0x26599d79,35,48),(0x363b35a7,35,50),(0x4f5e8ca,35,51),(0x180b22b4,35,52),(0x7e04bf,36,40),(0x2c36fa90,36,44),(0x8e975af,36,46),(0x7d55402,36,48),(0x831554f4,36,50),(0x3401c71a,36,52),(0x3520acd,40,44),(0x974bc7,40,47),(0x1a151375,43,47),(0x8e1e6c35,44,46),(0x185427c8,44,47),(0x3464ff6e,44,48),(0xab6516a,44,51),(0x1d6ca899,44,52),(0x254b462,45,52),(0x267d4db2,47,47),(0x31f8b4dd,47,49),(0x6fa50a90,48,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xad25d9c,![1,-4,-3,-1,0,1,1,0,1,1,3,-4,0]),(0x23287,![7,-40,-30,-11,-2,12,11,0,11,7,25,-36,-2]),(0x5a79b,![6,-7,11,20,-12,13,-13,7,28,-40,-9,-13,27]),(0x5293cd2,![4,-2,2,-1,1,-1,1,2,0,-2,0,-2,0]),(0x77ccb,![6,-5,-26,1,-14,-6,-9,26,-3,1,31,14,-40]),(0x87d5719,![1,-1,-2,0,0,1,4,-2,-2,0,2,0,1]),(0xb49dc,![40,-23,1,-29,7,-15,5,1,21,6,-8,-24,10]),(0x5ee88,![4,0,-1,-1,2,-3,4,1,-4,0,4,4,-4]),(0x9a5d8,![35,-2,-13,-6,19,-30,36,12,-37,-3,40,36,-40]),(24573,![11,-11,-2,40,9,-8,-2,-4,29,-26,5,3,-5])]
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
theorem conclusion : AffineWireTree.Solves t11097 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11097

namespace W113Vega13.C00.N11098
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11098
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11098.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x15fb1cfb2df1eb90fc0,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x2cbdb594404fa6e1ca,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02052f052c0a240a22021d041804170a001411]⟩,⟨2,0x89d4cdc7bf9b053ef4,0x12011000011,[.raw 2 0x3df5ff5 10 0x133020135012f012d06]⟩,⟨2,0x3b03b4328dc32a522,0x1001210111001,[.raw 2 0x1f7757d 21 0x52f052c0a240a22021d041804170a001411012d02]⟩,⟨2,0x1ea2fb9a70d8153bdc,0x1021010111001,[.raw 2 0x1f7757d 27 0x2d361e30052c012828231e22041a0619081804160a002d17012d02]⟩,⟨2,0x8de1b6d6da2a73208c,0x110011000211,[.raw 2 0x35f5ff5 6 0x12e02013502]⟩,⟨2,0x9b9005bdd0d7bb4c14,0x112011000011,[.raw 2 0x35f5ff5 10 0x133012f012d06013502]⟩,⟨2,0x588d9e637e0c4056b6,0x21011000011,[.raw 2 0x3f75ff5 18 0x13302013601350130012f012d022402230e]⟩,⟨2,0x736a92c7549b908c20,0x110210001110,[.raw 2 0x35f7f57 10 0x134012f012d06013102]⟩,⟨2,0x1fc8341cfbfc0c8986,0x1120100111100,[.raw 2 0x17df55f 18 0x13601350130012f012d022402230e013302]⟩,⟨2,0x42d7854f47899d841a,0x120101011001,[.raw 2 0x37ddd7d 28 0x136020881300b2a03290b2707b62201dc201e1a01be196e160a9413]⟩,⟨2,0x8b41da75e9f796928e,0x10210001110,[.raw 2 0x3df7f57 10 0x134020131012f012d06]⟩,⟨2,0x237c54da4a19cf5a6e,0x1002100111100,[.raw 2 0x1fdf55f 10 0x135020133012f012d06]⟩,⟨2,0x590ba63d4a58902182,0x1021010100110,[.raw 2 0x1f777d7 28 0x881300b2a03290b2707b62201dc201e1a01be196e160a9413013602]⟩,⟨2,0x3ced717dd3cccc140,0x12101000110,[.raw 2 0x3dddfd7 10 0x1350133012d06012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11098.length) := [(0x86245711301565e62e,0,40),(0x4abd067da963a0cfd8,0,42),(0x675982fd22c7b26b2a,1,50),(0x70ddc4c5bfaf2402a4,13,33),(0xbb7986c21e5742752c,13,35),(0x456d75f1418e4fca56,13,44),(0xfbbe06cbdfd155a800,13,45),(0x4eebd077f382a0a912,13,48),(0x138b75131267c02f06,13,50),(0xa21a26461a52fb0050,13,52),(0xfa40a5f2dfc2cf8138,14,36),(0x14912d01da0baf75d1e,14,45),(0x154d2f3bc0565a7e00c,15,36),(0xbcd55b8398893d4f58,15,44),(0xb2bdecb0681df53e9c,15,54),(0x518fdbc34eec8f679e4,16,35),(0x14bdba569153352fd08,16,48),(0xe11e9e79645b84342e,17,45),(0xd1fd7a9c94b5758070,18,18),(0x1cbfa4ce697a2dae3c0,18,48),(0x238aaf8c0fe9c455ea4,19,35),(0xa06432422253c80cf0,22,35),(0x1d59a5934be79197db4,23,34),(0xaadc6b44acac4df990,24,24),(0x6874b8408741cd99874,24,34),(0x11fc7b1f50f4a11e638,24,36),(0x519401944e494af0e30,25,35),(0xdacc02e409da24f262,25,44),(0x253ac9b2cb0e9b32c8e,25,48),(0xc476760a003a1fb24c,25,50),(0x3731d0ec6e0e87da942,25,54),(0x46630b586a1da07060,26,26),(0x202fbbb4347c5a80eec,26,36),(0x8939a7d1f7af192ec,26,44),(0x1eb22d44a5640ef8c28,26,47),(0x31dc711db2168802c54,26,48),(0x23ba806eaf931ab4d0,26,52),(0x830d986c1956c3f30c,27,34),(0x3ea257dd98d85ebaf0,29,46),(0x292bd18c246a258762,29,47),(0x649b010e8022637fc,30,44),(0x162eee3f6c3daa2d70a,30,54),(0x1a5958c00cd3ab5de2c,31,34),(0x14926f826135ff118e4,31,36),(0x36ecd9b596f028fae8a,31,48),(0x16f301ff3a8839b49ea,31,54),(0x3052d2f73de32900d6,32,44),(0x7bb0418cd4c09cc7e8,32,54),(0x81fb14007fcce23ad8,33,33),(0x452bf92e6c28a29b684,33,35),(0x3578b348e2a05c867ac,33,36),(0x21230837b497c74780a,33,46),(0x245213446ffaaf5bf76,33,47),(0x35228f72d4701ec0f6,34,38),(0x59ba65125805b9f0a,34,40),(0x2b2efe03bfb4c4752,34,42),(0x181b1b81fb4d06b16de4,34,46),(0x55a2b465f21b7694a4,35,39),(0x48a0239c5f80bebb6e,35,41),(0x3c108fb0e22b7bd8ac,36,38),(0x383504e72de6419ee4,38,44),(0xfdff22228a11564d,38,54),(0x4b9e85fe495ca63af,39,48),(0x730a39327169dd98,40,40),(0x152cbbb40b1f11329c,40,48),(0x10a29f01e045b2c464,40,51),(0x1c3ebb4c66429446d6,40,54),(0x37ee9f0cf3f81474fd,41,48),(0xfccd338547a90e0c6,41,54),(0x5aa5af697a8f596468c,44,46),(0x624280549138cc8259,44,50),(0x3f33ba9a24d0cf4eb6,46,46),(0x80ab53973e8e22473,46,54),(0xac188973e2f7a01891,47,52),(0x1a8f64fae3094b21359,50,50),(0x28d32c6ecbe13fd0786,51,51),(0x466e4d160271668ea39,52,52)]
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
theorem conclusion : AffineWireTree.Solves t11098 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11098

namespace W113Vega13.C00.N11100
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11100.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x3fadf,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02052f052c0a240a22021d041804170a001411]⟩,⟨2,0x22fc2,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x5a416,0x21011000011,[.raw 2 0x3f75ff5 10 0x1330201350222020c06]⟩,⟨2,66645,0x1001210111001,[.raw 2 0x1f7757d 21 0x52f052c0a240a22021d041804170a001411012d02]⟩,⟨2,97976,0x110210001110,[.raw 2 0x35f7f57 8 0x132022404013102]⟩,⟨2,61563,0x1021010100011,[.raw 2 0x1f777f5 8 0x12b022204013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11100.length) := [(8278,0,0),(18446,0,1),(18554,0,2),(19964,0,3),(20168,0,4),(20110,0,5),(19729,0,6),(18396,0,7),(19110,0,8),(19404,0,9),(20150,0,10),(18584,0,11),(19291,0,12),(0xa761d,0,24),(0xbb5c7,0,29),(0x750e0,0,44),(8314,1,1),(20116,1,2),(19166,1,3),(19597,1,4),(19220,1,5),(19411,1,6),(19132,1,7),(20155,1,8),(20243,1,9),(19766,1,10),(18620,1,11),(18831,1,12),(0x140bc3,1,52),(8446,2,2),(19530,2,3),(17624,2,4),(20471,2,5),(19382,2,6),(19078,2,7),(19137,2,8),(19565,2,9),(19888,2,10),(19254,2,11),(19110,2,12),(0x2a5dae,2,36),(0x414a5a,2,47),(9516,3,3),(18950,3,4),(19050,3,5),(19183,3,6),(19506,3,7),(19507,3,8),(19453,3,9),(19168,3,10),(19394,3,11),(19152,3,12),(0xa98c5,3,34),(0xa5533,3,53),(8492,4,4),(19815,4,5),(19126,4,6),(19670,4,7),(19741,4,8),(19910,4,9),(19597,4,10),(19519,4,11),(18811,4,12),(0x1a9fa3,4,35),(0x12015c,4,52),(0xdbac1,4,53),(9310,5,5),(19144,5,6),(19542,5,7),(19338,5,8),(19106,5,9),(18848,5,10),(19431,5,11),(19370,5,12),(9608,6,6),(19459,6,7),(19343,6,8),(19285,6,9),(19179,6,10),(19403,6,11),(19282,6,12),(9476,7,7),(19171,7,8),(19261,7,9),(19530,7,10),(19084,7,11),(19318,7,12),(9424,8,8),(18843,8,9),(19146,8,10),(19416,8,11),(19575,8,12),(9327,9,9),(18998,9,10),(19517,9,11),(19637,9,12),(9428,10,10),(19572,10,11),(19477,10,12),(9517,11,11),(19191,11,12),(0x3d7bd3,11,35),(9521,12,12),(0x2e1608,12,34),(0x38411d,12,36),(0x561d5,15,36),(0x5275a,15,44),(69242,15,47),(12843,16,47),(27465,17,47),(0x6afa1,18,51),(0x4d308,18,52),(5231,19,46),(0x3647f,21,44),(0x22043,22,36),(13978,22,47),(88080,22,52),(0x29dfb,23,52),(0x231a26,24,34),(93734,24,47),(0xdedcc,24,51),(0x24e3e,24,52),(0xaaec7,25,34),(0x92e67,25,44),(0xcb3ab,25,45),(24533,25,46),(0x60d88,25,50),(0x5e57a,25,52),(51461,26,34),(0x309f4,26,46),(0x531ec,26,48),(31027,26,52),(0x4ca9d,26,53),(0x3391a,28,52),(30599,29,31),(0x8b307,29,35),(4664,29,40),(0x6c364,29,46),(0x2b200,29,50),(0x33ff1,29,51),(0x2b48b,30,44),(0x5a81a,31,44),(0x1f58c,31,47),(66943,32,44),(67741,32,52),(0x6e3f4,33,35),(0x37a15,33,44),(0x8d6a2,33,45),(0x4ad45,33,48),(0x2c4fa,33,53),(0x5cc66e,34,36),(0x52e421,34,46),(0x63246a,35,35),(0x54a243,35,36),(0x17e1ff,35,44),(0x2fbe5d,35,45),(0x146c74,35,53),(0xe0c8f,36,46),(0x1dd18f,36,47),(0x50663,36,48),(0x78a476,36,53),(21006,40,44),(0xb3af1,44,46),(0xbfa4a,44,52),(0x1bc849,45,45),(0x533f6,45,50),(0x52c39,46,48),(59472,47,47),(0x7bece,47,53),(0x2ac46,48,48),(0xe8ef6,50,50),(0x4394d,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(827,![22,-40,8,-14,-27,-6,-4,10,24,24,4,-3,-15]),(616,![40,13,40,-8,18,-25,-6,12,-3,-13,-21,11,7]),(75288,![1,1,0,0,1,-1,2,-1,-1,2,-1,-2,-4]),(314,![31,37,-32,-5,-40,7,-5,10,-3,-2,-4,13,-1])]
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
theorem conclusion : AffineWireTree.Solves t11100 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11100

namespace W113Vega13.C00.N11102
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11102.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x45d5a4c1c7a0bd644,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201360224020206]⟩,⟨2,0xdc780433a3460e60,0x1001010111021,[.raw 2 0x1f7757d 23 0x5360535052c0a240220021d041a02190a030f13012d02]⟩,⟨2,0x54feee5a54fb09fe,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02052f052c0a240a22021d041804170a001411]⟩,⟨2,0x573fd68fad253c1fe,0x110101000120,[.raw 2 0x35ddfdf 23 0x12d0205360535052c0a240220021d041a02190a030f13]⟩,⟨2,0x1b907d69729dc8828,0x1001010100021,[.raw 2 0x1f777fd 19 0x1350205360a2d052c04210220021902180a0f]⟩,⟨2,0x2ae1d9cc979234682,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0xbb11f9f724ad275c,0x1001010110021,[.raw 2 0x1f775fd 10 0x135020404012d020304]⟩,⟨2,0x40df1bad04a96fed6,0x1001210111001,[.raw 2 0x1f7757d 21 0x52f052c0a240a22021d041804170a001411012d02]⟩,⟨2,0x3699ea0020bf1aee2,0x1021010000110,[.raw 2 0x1f77fd7 23 0x1300205340533052f052c1e240a2302210420041c1413]⟩,⟨2,0x28e673dfc076106ba,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0203040135020404]⟩,⟨2,0x1a00ef9ee80e2f394,0x110210001110,[.raw 2 0x35f7f57 8 0x132022404013102]⟩,⟨2,0x825c624acea51724,0x1201010111001,[.raw 2 0x1f7757d 6 0x12f02012d02]⟩,⟨2,0x1c9a88f5f40e9844c,0x2011010000110,[.raw 2 0x3d77fd7 10 0x1300201340224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11102.length) := [(0x1ca0762604c34c9c0,0,14),(0x1d4bb2107471f8dac,0,24),(0x23c48c911eaf5e0cee,0,46),(0x9f7c5fb1ab7029d8,3,40),(0x310c2b1e3fb796366,3,44),(0x1a19cd36c97f62fb8a,6,51),(0x8770fc5fe7ec72df2,13,52),(0x690a6c4f573534402,14,44),(0x1cda9f85233fb18ea,14,52),(0x776b23e215c414f2e,15,48),(0x13fffe2363faccfae,16,48),(0x388937fd1791fa4b6,17,44),(0x4491d498fa93b861a,17,53),(0x868af1de55ed3f30,18,24),(0xab5f34592d490d70,18,46),(0x879278335597a5b6,19,48),(0xba9ce7cc1aedc260,19,53),(0x29dbb7611b06dc818,20,54),(0x34f70b1b913433e88,21,36),(0x29dbb392120484fed4,22,36),(0xf5ca94dc136c82d32,22,48),(0xd8cb43b8ef1348bc2,22,54),(0x815861cc524cc11c8,23,44),(0x3b7c05e62d209c874,23,51),(0x3dd02f978c482f342,23,52),(0x1cc042ec1b81c0f20,24,24),(0x41d8d8260f0f1fe58,24,27),(0xdd636b1c4dff11ab0,24,34),(0x5c2b078bf3b36fcc,24,40),(0x17633914ecc15d24,24,42),(0x6856c31cf998af2d6,24,45),(0x149d14c389395139ec,24,52),(0xbc627fcae9bdd224,25,25),(0x1ebf76803183751014,25,35),(0xbf4d052f0ebc4011c,25,44),(0x76021a4f7d7ecf71e,25,45),(0x282853f208beac0a0,25,52),(0x2c286883882f7928c,25,54),(0x220ce142584818060,26,33),(0xd17c7c920df44de0e,26,47),(0x1816c4b27d382e344c,26,48),(0x4108d95f638c5fcfe,26,52),(0x1974bbafb36d2a55c,26,53),(0xcd98add64fe14c538,27,36),(0x33beeb1caf4aa0e6c,28,36),(0x403f136bf7cb587e8,28,48),(0xd2bbdb7cf35719b4,29,45),(0x64b827b1ddc38d5b2,29,46),(0x520f2708e9fb00b1a,29,48),(0xe35c21a7f23f4256e,29,52),(0x18b1a565025993302,29,54),(0x37ce9023857f24298,31,36),(0x3b24878ab816ef7c8,32,32),(0x19cc88f506f5145dc4,32,35),(0x4c94f79532c951cc4,32,36),(0x7a096165bf904ec06,32,44),(0x470d09c85911709be,32,51),(0x87ce78d3fde2f9dc0,32,54),(0x33c348f943f97dd18,33,33),(0x19a6c0c795d07e1c98,33,36),(0x7329975d92d896bac,33,48),(0x966c3e7c85d370af0,33,54),(0x34dd1995f8bd5df238,34,46),(0x4736433e7608a20b2,36,38),(0x4d1ed59e549cc77b,38,44),(0xddde80b194370801,39,45),(0xf9d1c635dd2a1b3d,39,51),(0x1fdbc5aaaba4159da,39,54),(0x2f3f8a6d6364049e,40,46),(0x90badbecbcd02a4f,42,46),(0xa83f5f427a351a7f,42,52),(0xd76c76685084cce,42,53),(0x1eb486ca0677cb72a2,44,46),(0x227111921e30e3f1c7,45,45),(0xd3f0dfe93fa853518,45,51),(0x124e44d0cfb708cb6b,46,47),(0xe68b1f2e54be407db,47,47),(0x1e25144084cdcfdc5,49,52),(0x141ad7f2fbef6e888d,51,51)]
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
theorem conclusion : AffineWireTree.Solves t11102 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11102

namespace W113Vega13.C00.N11105
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11105.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xc995823e0c855e00c997089a,0x12011000011,[.raw 2 0x3df5ff5 27 0x133020a380f370f3405320a30052c02210620041d0c1806121e17]⟩,⟨2,0x4f644954cb1801aff0d46fee,0x110201000110,[.raw 2 0x35fdfd7 29 0x12d020a3805310a2f0f2c1e241422041d021c021a0a180a1702123219]⟩,⟨2,0xddda94a17d9ddd567c826b02,0x110210001110,[.raw 2 0x35f7f57 8 0x132022404013102]⟩,⟨2,0x31993fc7495abff331d802c,0x1021010001011,[.raw 2 0x1f77f75 36 0x12c0202f73801fa3602f7347d3001fa2d012a132903cc200a1d3c1901c8180a0f088119]⟩,⟨2,0xb0c8793f1a95d4b51cb620dc,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x32907009ef01183be435d3d2,0x110010000211,[.raw 2 0x35f7ff5 17 0x138020536052c02200219021804110a0d]⟩,⟨2,0xc29d3a488a4ba20b672ba4ee,0x110010000112,[.raw 2 0x35f7fd7 17 0x138020536052c02200219021804120a0d]⟩,⟨2,0x6515756c627dc21d0e6dcc46,0x1001010110021,[.raw 2 0x1f775fd 10 0x135020404012d020304]⟩,⟨2,0x2f2888fbb3aaeaf781886bae,0x110010001211,[.raw 2 0x35f7f75 25 0x1380203040536053405310530052d02200219041802110f13]⟩,⟨2,0x7094b2c5e3aa053cc96b960,0x10110201110,[.raw 2 0x3dd7f57 27 0xa370a3519330a320530052c32240a220c20041a04181917013402]⟩,⟨2,0x356ea09eba16a375bc47ce42,0x210110001110,[.raw 2 0x3dd7f57 8 0x132022404013402]⟩,⟨2,0xe69a8acc33150f7078be9a6,0x20110111100,[.raw 2 0x3fd755f 27 0xa3805330a2c0f2405220920011d031907180f130134012d012c06]⟩,⟨2,0x1387bb34a45ca1ff195fb482,0x2011010000110,[.raw 2 0x3d77fd7 10 0x1300201340224020306]⟩,⟨2,0x2d098910aefe777f1d4767ce,0x1100100111120,[.raw 2 0x17df55f 8 0x137020404013302]⟩,⟨2,0xd95b712620ce7e06400fe102,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x17c92193697b1a35461a15fc,0x1001010100021,[.raw 2 0x1f777fd 10 0x13502012d0204020306]⟩,⟨2,0x17802d2aa8d7b0c3432fd8a8,0x1020110000110,[.raw 2 0x1fd7fd7 27 0x13002240405380a340533052c0a230420021d021c021814030f15]⟩,⟨2,0x2a0b7ed85ac0ac01855517e,0x1101001200011,[.raw 2 0x177dff5 27 0x13701340133060a3805330a2c0f2405220920011d031907180f13]⟩,⟨2,0x1838cd9c24bd52a416353b18,0x1101001210001,[.raw 2 0x177ddfd 27 0x134020a370a3519330a320530052c32240a220c20041a04181917]⟩,⟨2,0x7ab2270ccc1b5b7acb997ac,0x1101001110002,[.raw 2 0x177d5ff 23 0x1340214380f360a33052c1e240a22021d08183c031e13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11105.length) := [(0x1d1dcb7548dc2b85e954fcc8,3,39),(0x3193fd477bcc6ddaf281d4bc,13,13),(0x7ab74c847e553641f879e3ec,13,22),(0x6bd11e561dea38a8791a9424,13,26),(0x7b04c7f334d316470901db24,13,32),(0x8e72175c4c3e56d6e952489a,13,44),(0xa8d7f14bbbb70ba4a479dd50,14,29),(0xf638f474656bb2d6c42c13cc,14,44),(0x18592ab707dcf25aeaa09c134,14,55),(0x184ad0baecb6c0336ce5d1ec,15,15),(0x2ce0e5f53c62943225f88f04,15,24),(0xcce4cf2fb83ee8bbf1fe2c00,15,26),(0x45a413dd025c966045d26110,15,33),(0x27a53e4e79124916d5c57a14,17,18),(0x63ec14a85d8500546e3f007c,17,29),(0xb216ac8d1aba08079427dbe0,17,55),(0x1123620c1948209281dcbea04,18,18),(0x2109a35cb12aa5dffcc8be54,18,29),(0x40088e108136491e874a0802,18,52),(0xf83c9e85e1bad5d3da1ab13c,19,52),(0x1076e54998a68ec1fa310834c,20,56),(0xbc0b7f03ad9dfdab227ff3e4,22,24),(0x934a84b8685439ecadeea240,22,25),(0x8692f3ef8698cf4965f8acf6,22,56),(0x4334529d899382f4b24bc7fc,23,50),(0x88601d7b7a9e795bf31e95c0,24,24),(0x41ca83500adc36f34e15afec,24,28),(0x139f63e16d4d6bdffb1ef0de,24,40),(0xb2fa3aa604920d3c3ebac8a,24,42),(0x296e9ea7d8440fb40d217ac,25,25),(0x84f0daa0cf7a000cf2ecc70c,25,32),(0xd172401468822d47abb29ed8,25,35),(0x14631bc1aade3fe31a403dda,25,41),(0x21ea7e521cdef4a0650600b80,25,44),(0x13cf3f6436220ae8f619fde44,25,48),(0x253af14d0e7991cb54dc3746,26,48),(0x13bc829949d8fb1986be1438a,26,50),(0x1b6270c676276333dd16f6d6,26,53),(0x2a8319193cbaa093ff522a6e,26,55),(0xf53197396464bce5f678fd02,26,56),(0x6adc59447ad96fb5ea0bc36,27,50),(0xea95061ef898a2eabe38771e,28,56),(0x1409a0f8aeb331bb5a0660e8,29,29),(0x1cc68876043d56728dcf05e8,29,33),(0x46e00dd3e0fb3e001af985de,29,52),(0x2a5b462404ef0991fea0579e,30,51),(0x1dab1a9f9cd8e236247d71464,31,44),(0xfa47961db5702c3b9bd22c8c,31,48),(0x3464b7bd2a4beed86839fb26,31,50),(0x142bf1bfe4b23b0deeafb0fc,32,38),(0x222f5bac703fcd022cee8f92,32,39),(0x204a840f2b8de9c0bcd9d0b2,32,40),(0xce446db0891e451568b9b10,32,41),(0x18e94b723129135b7086a0cce,33,48),(0x28bafb4b1a41278e91efb381e,33,56),(0x100393979bdc158573973e6a,35,39),(0x10d595fa62e356155ea98e82,35,41),(0x8271e9cc824909341d7a8ed,38,44),(0xd475f70e6e6eea585b6aa51,39,44),(0x25d586332b4c6f0360f4ba1,39,45),(0x28fd51c4f460fcf23dd1d4b8,39,48),(0x513e70f93f76050a05398c3,39,50),(0x55f3ab2d4c7403487a49e5,39,51),(0x1fbbe0c80c59b77b8fd1130,40,40),(0x50d82dbe78f17d6685a6472e,40,44),(0x67cf82ba513ea60cc9ef2641,40,54),(0x1a91f22b535b2c13f318a91f,41,48),(0x1b61d7b81872eadabaf7f3fb,42,44),(0x14a341d0ae38b2528b5808e0,42,48),(0x1ecf88ea5ed2cc53ee8420,42,50),(0x9f790717ab5926630ca15e1,42,55),(0x38f609ad4bda89cc692bcf25,42,56)]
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
theorem conclusion : AffineWireTree.Solves t11105 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11105

namespace W113Vega13.C00.N11106
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11106.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1dc9a,0x110101000120,[.raw 2 0x35ddfdf 10 0x12d0201350204020306]⟩,⟨2,86002,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d0205360a2f052c0a240a22021d041804171411]⟩,⟨2,0x3f5bc,0x1001010110021,[.raw 2 0x1f775fd 10 0x135020404012d020304]⟩,⟨2,0x380d2,0x11011000021,[.raw 2 0x3d75ffd 8 0x133020137020404]⟩,⟨2,0x23f12,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013802]⟩,⟨2,40062,0x110210001110,[.raw 2 0x35f7f57 8 0x132022404013102]⟩,⟨2,9926,0x1001210111001,[.raw 2 0x1f7757d 21 0x5360a2f052c0a240a22021d041804171411012d02]⟩,⟨2,9860,0x1021010001011,[.raw 2 0x1f77f75 21 0x12c02053505340530052e0a240620021d02180a11]⟩,⟨2,95821,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11106.length) := [(2659,0,0),(3779,0,1),(1723,0,2),(2640,0,3),(2354,0,4),(2134,0,5),(2000,0,6),(4617,0,7),(1143,0,8),(1203,0,9),(2729,0,10),(2640,0,11),(1817,0,12),(0x3a5679,0,47),(2166,1,1),(2448,1,2),(2987,1,3),(1281,1,4),(2823,1,5),(2139,1,6),(2348,1,7),(1566,1,8),(1656,1,9),(2298,1,10),(2975,1,11),(2530,1,12),(0x111c06,1,52),(1876,2,2),(2069,2,3),(2614,2,4),(3145,2,5),(2532,2,6),(1379,2,7),(2491,2,8),(2465,2,9),(2192,2,10),(2639,2,11),(2597,2,12),(0x2d80e5,2,36),(1541,3,3),(2065,3,4),(2444,3,5),(2443,3,6),(2494,3,7),(2564,3,8),(2538,3,9),(2479,3,10),(2712,3,11),(2706,3,12),(0x96472,3,47),(0x8f07a,3,50),(1702,4,4),(2356,4,5),(2558,4,6),(2619,4,7),(2637,4,8),(2637,4,9),(3341,4,10),(2406,4,11),(2515,4,12),(0x2f028,4,36),(0x34620c,4,52),(2114,5,5),(2474,5,6),(2327,5,7),(1352,5,8),(1311,5,9),(2588,5,10),(2119,5,11),(2163,5,12),(1317,6,6),(2251,6,7),(2961,6,8),(2953,6,9),(2437,6,10),(2576,6,11),(2677,6,12),(2779,7,7),(1478,7,8),(1449,7,9),(3177,7,10),(2120,7,11),(1552,7,12),(2211,8,8),(4370,8,9),(2124,8,10),(2768,8,11),(3160,8,12),(2190,9,9),(2098,9,10),(2722,9,11),(3161,9,12),(1570,10,10),(2205,10,11),(2393,10,12),(1421,11,11),(2714,11,12),(1507,12,12),(10208,13,29),(0x15d14c,13,34),(0xed301,13,44),(0x97e6f,13,52),(83456,13,54),(0x19f87,13,55),(0x4a328,14,45),(40983,15,32),(0x804f9,15,36),(10234,17,45),(0x2afe6,17,52),(0x58d4f,18,45),(0x3c819,21,36),(0x22d65,24,29),(0xf7067,24,34),(0x9b405,24,44),(0x9a0bf,24,45),(0x14d970,24,47),(0x12a3e8,24,48),(23612,24,50),(0x98de3,25,34),(0x33dd6,25,48),(58819,25,52),(0x35167,26,36),(0x7e9d5,29,46),(6401,29,55),(0x33c19,30,52),(99570,31,45),(44060,31,48),(0xc5f6a,32,36),(2461,32,40),(1551,32,44),(0x6d836,32,47),(0xf54b6,32,48),(0x2cb51,33,36),(0x1925b,33,45),(0xc6fe6,33,48),(32483,34,38),(1402,34,55),(0xb858b,35,47),(0x507c7,35,52),(49548,36,42),(0x1eceba,36,46),(0x54537,36,48),(0x1d37ce,36,54),(23718,38,44),(21077,40,55),(0x9caca,44,46),(0xae952,44,55),(0x227a3,45,45),(0x8eda8,45,55),(0x15aaf3,46,47),(0x314bb5,46,48),(0x13fe53,46,50),(0x55803,47,52),(0x1241e2,47,54),(0x88406,47,55),(0x25a215,48,53),(30744,48,54),(0x49128,48,55),(0x4c309,50,54),(0xd530e,50,55),(0x1e402,52,55),(0x4b72f,52,56),(0x457f2,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(396,![2,30,10,-2,40,-4,-2,-8,-13,-13,-7,-10,-1]),(1003,![36,22,-22,15,-21,11,-10,40,-26,-26,3,-1,-13]),(571,![40,24,33,-13,28,-12,-21,-7,-11,-11,-15,1,-13]),(1102,![17,17,-19,13,-8,-40,4,-8,21,21,-5,12,13]),(224,![30,8,-9,-1,-40,8,12,14,-18,-18,-1,3,-1]),(316,![20,-25,-20,-10,23,-18,2,40,0,0,19,-12,-10]),(360,![40,-9,22,-24,-23,-19,-4,38,9,9,-36,22,-24]),(30,![34,38,13,-7,24,8,-8,-1,-40,-40,7,-1,-7]),(1656,![28,13,-21,9,-12,-40,28,-10,4,4,12,-10,9]),(167,![9,-37,-4,17,40,-24,-16,38,-3,-3,36,24,17])]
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
theorem conclusion : AffineWireTree.Solves t11106 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11106

namespace W113Vega13.C00.N11107
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11107.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,26802,0x1001010110021,[.raw 2 0x1f775fd 10 0x135020404012d020304]⟩,⟨2,77531,0x110101000120,[.raw 2 0x35ddfdf 10 0x12d0201350204020306]⟩,⟨2,0x33ea4,0x110201000110,[.raw 2 0x35fdfd7 25 0x12d0205372335052f052c012814240c21021c101802122d15]⟩,⟨2,0x29b80,0x1001010111021,[.raw 2 0x1f7757d 10 0x1350204020306012d02]⟩,⟨2,24093,0x1001210111001,[.raw 2 0x1f7757d 25 0x5372335052f052c012814240c21021c101802122d15012d02]⟩,⟨2,36325,0x1021010001011,[.raw 2 0x1f77f75 34 0x12c023c3737367334372e01af2d0129052401af224f200b1d17192d18220f029d1b]⟩,⟨2,0x1e605,0x110210001110,[.raw 2 0x35f7f57 8 0x132022404013102]⟩,⟨2,0x3d509,0x1121001000011,[.raw 2 0x177dff5 29 0x134012d012c060f370a350a320530052c32240a220c20041a04181915]⟩,⟨2,76159,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11107.length) := [(9856,0,0),(19191,0,1),(19855,0,2),(18825,0,3),(19522,0,4),(18591,0,5),(18011,0,6),(18268,0,7),(19217,0,8),(19017,0,9),(19111,0,10),(19126,0,11),(19387,0,12),(0x51fe4,0,52),(9554,1,1),(18828,1,2),(19084,1,3),(18695,1,4),(19242,1,5),(18384,1,6),(18959,1,7),(19370,1,8),(18878,1,9),(19074,1,10),(19143,1,11),(19342,1,12),(10351,2,2),(18534,2,3),(20307,2,4),(18183,2,5),(17829,2,6),(18215,2,7),(19135,2,8),(19259,2,9),(18996,2,10),(18867,2,11),(19066,2,12),(9169,3,3),(18599,3,4),(19120,3,5),(19708,3,6),(18577,3,7),(18752,3,8),(19678,3,9),(19188,3,10),(19289,3,11),(18530,3,12),(0x118589,3,34),(0x1ec01f,3,36),(0x331710,3,50),(0x19f384,3,53),(0x28e6a5,3,55),(10049,4,4),(18340,4,5),(18269,4,6),(18482,4,7),(19161,4,8),(19352,4,9),(18923,4,10),(18830,4,11),(18907,4,12),(0x60364,4,50),(9392,5,5),(20013,5,6),(19263,5,7),(19012,5,8),(19473,5,9),(18802,5,10),(19089,5,11),(19266,5,12),(9634,6,6),(20637,6,7),(19549,6,8),(18463,6,9),(18817,6,10),(18694,6,11),(18698,6,12),(9516,7,7),(18385,7,8),(19481,7,9),(19141,7,10),(19156,7,11),(18181,7,12),(9086,8,8),(18961,8,9),(19272,8,10),(19191,8,11),(18736,8,12),(9014,9,9),(19023,9,10),(18772,9,11),(19060,9,12),(9442,10,10),(18973,10,11),(19368,10,12),(9506,11,11),(19359,11,12),(9469,12,12),(0x32003,13,35),(0x2b24a,13,44),(49992,14,53),(0x26464,17,53),(0x51627,18,44),(0x897d0,18,45),(0x2ef32,18,55),(0xbebfa,24,34),(0x8e348,24,44),(0x14fd69,24,52),(0x35dc7,24,55),(0x43285,25,34),(0xab360,25,35),(0x2ff86,25,44),(0x29191,25,50),(0x24c86,26,50),(0x1d308,29,44),(0x204ef,29,45),(0x89812,29,46),(0x2053a,29,48),(0x622e0,29,52),(62423,29,54),(0x34d35,31,55),(0xb0195,32,35),(0x3ff35,32,36),(0x71085,32,47),(0x785a2,32,55),(8957,33,44),(0x52234,33,48),(51895,33,50),(0xaeadd,33,52),(0x9d302,34,52),(0x37463,35,35),(0x64b1b6,35,36),(11621,35,40),(0x39d5e,35,47),(0x30a860,35,50),(0x105f80,36,46),(0x4e9597,36,50),(0x21ac0e,36,52),(0x56deab,36,54),(0xf4651,36,55),(0x5d1c5,44,44),(0x86165,44,48),(0x2c3994,44,52),(0xe4d28,45,45),(0x406dc,45,50),(0xb5c3f,45,53),(0xd51c0,46,47),(0x12d509,46,50),(0x15587a,46,53),(0x111f2b,47,54),(67233,48,48),(0x1cbacb,48,50),(0x911e6,48,52),(0x1bb610,48,53),(0x1f7bd3,48,54),(43833,50,50),(0x28a1d,51,53),(59557,51,55),(0x1cd33b,52,52),(0x1ee469,52,53),(28440,52,54),(0xd09f2,53,55),(0x91b35,54,55),(0x3ce4d,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(31217,![4,-2,4,-2,-1,-2,-3,-1,2,2,-1,0,0]),(54324,![0,2,1,-1,4,0,-3,-2,-1,-1,1,0,0]),(269,![2,3,0,2,-1,-3,1,-1,-1,0,-1,1,4]),(496,![16,30,-1,18,-8,-30,10,-12,-5,0,-7,5,40]),(68948,![0,1,0,-4,0,-1,4,-4,-3,3,1,1,-2]),(2006,![0,9,-1,-37,-2,-11,40,-37,-27,33,10,13,-23]),(575,![30,8,40,-6,27,-23,-35,-28,2,1,1,1,16]),(968,![7,12,7,14,13,23,6,-7,-40,-39,13,0,-11]),(458,![15,34,-24,16,-30,-4,-2,-12,0,-7,1,13,40])]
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
theorem conclusion : AffineWireTree.Solves t11107 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11107

namespace W113Vega13.C00.N11110
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11110.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x5d9ee,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02052f052c0a240a22021d041804170a001411]⟩,⟨2,0x33be7,0x110210001110,[.raw 2 0x35f7f57 8 0x132022404013102]⟩,⟨2,0x3b35f,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,81175,0x1001210111001,[.raw 2 0x1f7757d 21 0x52f052c0a240a22021d041804170a001411012d02]⟩,⟨2,80885,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11110.length) := [(5558,0,0),(12617,0,1),(14067,0,2),(12732,0,3),(11170,0,4),(12570,0,5),(11879,0,6),(12378,0,7),(12589,0,8),(13074,0,9),(12634,0,10),(12904,0,11),(11642,0,12),(0xbd872,0,24),(0x48ce7,0,29),(0xb9a30,0,32),(46236,0,40),(0x2e7392,0,47),(6367,1,1),(11562,1,2),(12805,1,3),(12984,1,4),(12230,1,5),(12620,1,6),(12564,1,7),(12270,1,8),(12032,1,9),(12232,1,10),(12128,1,11),(13074,1,12),(5922,2,2),(12159,2,3),(12869,2,4),(12615,2,5),(12354,2,6),(12361,2,7),(12621,2,8),(12983,2,9),(12161,2,10),(11796,2,11),(13048,2,12),(5623,3,3),(13321,3,4),(12351,3,5),(13447,3,6),(12267,3,7),(12332,3,8),(11211,3,9),(12999,3,10),(13058,3,11),(11598,3,12),(0x6eb54,3,29),(0x28844,3,40),(0x1c5076,3,46),(0xba386,3,48),(5900,4,4),(12302,4,5),(12015,4,6),(12617,4,7),(12292,4,8),(12574,4,9),(12300,4,10),(12484,4,11),(12552,4,12),(6256,5,5),(12347,5,6),(12401,5,7),(12506,5,8),(12648,5,9),(12462,5,10),(12465,5,11),(12364,5,12),(5938,6,6),(12619,6,7),(12359,6,8),(12906,6,9),(12032,6,10),(12082,6,11),(13128,6,12),(0x4df34,6,29),(0x5a36c4,6,35),(6214,7,7),(12410,7,8),(12150,7,9),(12561,7,10),(12592,7,11),(12306,7,12),(6197,7,53),(6245,8,8),(12677,8,9),(12447,8,10),(12427,8,11),(12377,8,12),(6143,9,9),(12936,9,10),(12946,9,11),(11454,9,12),(6035,10,10),(11976,10,11),(13130,10,12),(5884,11,11),(13401,11,12),(5587,12,12),(0x50625,13,35),(0x422ee,13,44),(24414,16,53),(69232,17,29),(23306,18,18),(23018,18,29),(11405,21,29),(36919,23,29),(0x28f38,23,53),(28456,24,24),(0x1e24f,24,28),(10141,24,34),(0xb0b5f,24,47),(0x71d97,24,53),(12807,25,28),(0x25330,25,32),(0x110b81,25,35),(852,25,40),(0x4c283,25,44),(0xd7502,25,45),(0xc835a,25,50),(0x67f67,25,53),(92547,26,32),(0x3795a,26,53),(0x3558c,27,53),(65434,29,32),(93953,29,35),(0xa2b2f,29,43),(0x54815,29,46),(77861,29,53),(1595,31,32),(0x43787,31,53),(0xbe9a5,32,34),(0xe70f1,32,36),(0xee423,32,44),(85776,32,47),(64920,32,50),(0x3a732,33,35),(10633,33,40),(0xd79d1,33,45),(0x5c1e9,33,50),(0x220a35,34,46),(0x52d43,34,47),(0x1678dd,34,48),(0x1c1bd,34,50),(0x218a4d,34,51),(37308,34,53),(0x2db40a,35,44),(0x2f8c1c,35,45),(0x10d00a,35,46),(0xd4eff,36,45),(0x3fe8c,36,46),(0x840c5,36,48),(0x44fd30,36,50),(0x1c3b30,36,53),(0x33eba1,44,46),(0xe04f1,44,48),(0x625e5,44,49),(0xb6f41,44,53),(0x97325,45,45),(0x871c5,45,50),(0xc17e6,45,51),(0xbc46f,46,51),(0x6006e,47,49),(0x1d1fc2,50,50),(0xc0c8a,50,51),(0x86bb5,50,52),(0x1de8f,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2451,![3,-4,4,-2,-2,1,-1,-1,1,4,0,0,-2]),(513,![33,-38,36,-24,-22,15,-14,-9,15,40,3,-2,-17]),(1491,![17,23,22,-4,26,-7,-37,-35,-7,-4,-36,40,15]),(22004,![0,2,-1,-1,-2,0,1,-4,0,1,1,-1,1]),(3626,![11,-12,-20,33,-5,0,-21,6,0,25,-21,-27,40]),(1470,![40,-12,-27,-22,28,1,16,-3,1,-12,1,-6,6])]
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
theorem conclusion : AffineWireTree.Solves t11110 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11110

namespace W113Vega13.C00.N11111
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11111
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11111.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,65015,0x110210001110,[.raw 2 0x35f7f57 8 0x132022404013102]⟩,⟨2,0x696e8,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02052f052c0a240a22021d041804170a001411]⟩,⟨2,46949,0x1001210111001,[.raw 2 0x1f7757d 21 0x52f052c0a240a22021d041804170a001411012d02]⟩,⟨2,0x20c95,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020004013502]⟩,⟨2,0x24699,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x2a2ce,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11111.length) := [(5849,0,0),(10531,0,1),(11050,0,2),(10900,0,3),(11298,0,4),(12351,0,5),(11553,0,6),(11167,0,7),(10661,0,8),(10586,0,9),(11528,0,10),(10025,0,11),(11299,0,12),(6548,0,32),(0x239f05,0,36),(76287,0,40),(0xd63f9,0,44),(0xeb340,0,47),(79551,0,51),(5811,1,1),(10061,1,2),(12397,1,3),(11025,1,4),(10828,1,5),(11558,1,6),(11762,1,7),(10699,1,8),(10956,1,9),(10459,1,10),(12404,1,11),(11354,1,12),(5099,2,2),(11383,2,3),(11033,2,4),(10183,2,5),(12101,2,6),(11884,2,7),(11669,2,8),(12278,2,9),(12405,2,10),(10652,2,11),(10214,2,12),(0x2b99be,2,34),(0x19238c,2,36),(5249,3,3),(11285,3,4),(10578,3,5),(10639,3,6),(10113,3,7),(11380,3,8),(11089,3,9),(10875,3,10),(11306,3,11),(11663,3,12),(0xd5e57,3,29),(0x94ae8,3,35),(0x113fea,3,47),(0x816a3,3,50),(5535,4,4),(11794,4,5),(11240,4,6),(11224,4,7),(10769,4,8),(10695,4,9),(11190,4,10),(10769,4,11),(11368,4,12),(5338,5,5),(11584,5,6),(10705,5,7),(11513,5,8),(11752,5,9),(11412,5,10),(10858,5,11),(11180,5,12),(5014,6,6),(10632,6,7),(11225,6,8),(10644,6,9),(10523,6,10),(11362,6,11),(11610,6,12),(11706,6,29),(5029,7,7),(11603,7,8),(11258,7,9),(11446,7,10),(10656,7,11),(11334,7,12),(5487,8,8),(11042,8,9),(11413,8,10),(10778,8,11),(10766,8,12),(5362,9,9),(11402,9,10),(10654,9,11),(11022,9,12),(4996,10,10),(12221,10,11),(10676,10,12),(4970,11,11),(11650,11,12),(0x7acab,11,33),(5701,12,12),(30206,13,29),(0x460bf,14,36),(0x202f3,22,44),(0xa27af,24,34),(0x49f4b,24,44),(0x5f3d9,24,47),(0x33a50,25,29),(0x374d2,25,32),(0xf5af2,25,35),(5225,25,40),(0xde534,25,44),(0xa4760,25,45),(0xcc51b,25,46),(8739,26,40),(80292,26,44),(0x8643b,26,48),(0x399a9,26,51),(94368,28,44),(0x21ee7,29,32),(0x3059f,29,35),(62951,29,44),(0x3d633,29,45),(43501,29,46),(0x19b55,29,51),(13450,31,32),(30715,31,35),(52081,31,48),(0xcf814,32,34),(0x1c28f3,32,36),(0x123e67,32,44),(0x94cc8,32,46),(93074,32,50),(53777,32,52),(0xb26d8,33,35),(0x8d6c7,33,45),(0x73710,33,46),(0x1a9e1,33,50),(0x4310f4,34,46),(0x195212,34,48),(0xbc9a0,34,51),(0xee50c,35,45),(0xb409f,35,46),(0x6b65a,35,50),(0x4db73,35,52),(0x1dfe56,35,53),(0x130bf9,36,45),(0xe945d,36,46),(0x20926,36,48),(0x617b1,36,50),(0xfafdd,36,51),(0xf7889,44,44),(0x2fa128,44,46),(0x8b264,44,48),(0x2257c,45,46),(0x25e71f,45,50),(0x1e2cd1,46,48),(0x494ad,46,50),(23542,47,51),(19764,47,53),(58509,48,50),(0xe9b9e,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(46661,![2,-4,1,-1,0,1,0,1,1,1,3,-3,-2]),(338,![15,-40,15,-12,-3,7,-2,13,13,14,29,-30,-20]),(915,![37,-5,24,-7,-2,-4,-40,-9,14,2,-19,22,8]),(728,![13,-29,-29,23,6,-14,18,36,5,27,-21,40,-20]),(413,![16,15,-25,-24,16,-40,10,-28,20,26,14,-6,2]),(221,![40,-10,-24,-4,17,28,18,-10,-17,-16,-9,-11,16]),(1484,![0,2,2,-1,1,0,-2,-2,0,-1,-4,4,1]),(1101,![2,-21,-22,12,-7,0,16,17,-2,6,40,-36,-8]),(982,![27,-40,0,22,34,-5,-24,25,16,9,-3,27,-11]),(291,![15,-6,-25,18,8,13,40,-6,-26,-11,-22,14,7])]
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
theorem conclusion : AffineWireTree.Solves t11111 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11111

namespace W113Vega13.C00.N11112
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11112.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x76262,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02052f052c0a240a22021d041804170a001411]⟩,⟨2,83898,0x110210001110,[.raw 2 0x35f7f57 8 0x132022404013102]⟩,⟨2,85904,0x1021010111001,[.raw 2 0x1f7757d 27 0x2d341e30052c012828231e22041a0619081804160a002d17012d02]⟩,⟨2,0x2fcf4,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x23fe0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,3008,0x1021010100110,[.raw 2 0x1f777d7 28 0x881300b2a03290b2707b62201dc201e1a01be196e160a9413013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11112.length) := [(52724,0,0),(0x19e0c,0,1),(0x19663,0,2),(0x19c47,0,3),(0x19c6e,0,4),(0x19392,0,5),(0x19c99,0,6),(0x19c79,0,7),(0x19894,0,8),(0x197dc,0,9),(0x19863,0,10),(0x19c4e,0,11),(0x19c22,0,12),(47718,0,40),(0x109319,0,48),(0x30f29,0,51),(51931,1,1),(0x19e1d,1,2),(0x194b3,1,3),(0x198e2,1,4),(0x19c29,1,5),(0x196a3,1,6),(0x197fb,1,7),(0x19bff,1,8),(0x19e2c,1,9),(0x19c21,1,10),(0x19940,1,11),(0x197ca,1,12),(0x12844b,1,35),(52328,2,2),(0x19ce4,2,3),(0x19a29,2,4),(0x19a73,2,5),(0x19ac1,2,6),(0x19a12,2,7),(0x19893,2,8),(0x19753,2,9),(0x19708,2,10),(0x19b51,2,11),(0x19c89,2,12),(0x385249,2,34),(0x11608b,2,47),(52668,3,3),(0x19957,3,4),(0x19c8f,3,5),(0x196b7,3,6),(0x1999a,3,7),(0x19aab,3,8),(0x19c55,3,9),(0x19e88,3,10),(0x19c79,3,11),(0x193c7,3,12),(17738,3,29),(0xe7bf1,3,34),(0x176027,3,47),(0x2e227d,3,48),(52540,4,4),(0x198d5,4,5),(0x199b0,4,6),(0x19a2f,4,7),(0x19a80,4,8),(0x19b10,4,9),(0x19b15,4,10),(0x19ace,4,11),(0x1992e,4,12),(53168,5,5),(0x199b1,5,6),(0x1986d,5,7),(0x1996b,5,8),(0x197d5,5,9),(0x19776,5,10),(0x19970,5,11),(0x19c16,5,12),(52586,6,6),(0x19a92,6,7),(0x19b86,6,8),(0x19c84,6,9),(0x19cd0,6,10),(0x19705,6,11),(0x198af,6,12),(0x28a9d,6,29),(0x9ff7e,6,44),(52648,7,7),(0x19a62,7,8),(0x19b3f,7,9),(0x19cd0,7,10),(0x1995f,7,11),(0x1978f,7,12),(52452,8,8),(0x198ca,8,9),(0x19884,8,10),(0x199ac,8,11),(0x19c37,8,12),(52122,9,9),(0x19777,9,10),(0x19a24,9,11),(0x19d34,9,12),(0x1579d9,9,44),(52519,10,10),(0x19a81,10,11),(0x199cf,10,12),(53142,11,11),(0x19764,11,12),(0x2909a7,11,35),(71352,11,50),(0xa2b37,11,52),(52670,12,12),(0x50dee,16,35),(0x57b0a,16,52),(0x616d4,17,34),(2167,17,47),(0x594a5,18,52),(27516,19,35),(0x36ed2,19,52),(32356,23,48),(0x1fcdb1,24,34),(14331,24,40),(0x59dc6,24,44),(0x2753b,24,46),(0xe8531,24,47),(0x2e7d2f,25,35),(0x51507,25,43),(0x1b0de,25,44),(0xf834f,25,45),(85465,25,46),(0x5e68f,25,48),(0x82135,25,50),(0xf2152,25,52),(6338,26,40),(0x20347,26,45),(18218,26,46),(41251,26,51),(0x7a72d,29,35),(0x1e79b,29,46),(0x3f65f,29,48),(0x28a51,29,51),(0x1beba,30,35),(0x28a99,30,52),(0x1d719,31,48),(0x4984f,31,52),(0x53caa,32,44),(0x8f29d,33,45),(0x28a7e8,34,35),(0x4a2bc6,34,46),(0xbb2da,34,48),(0x155111,34,51),(0x235999,34,52),(0x283f96,35,36),(0x5953ed,35,44),(0x3ae927,35,45),(0x3b682,35,46),(0x1a7706,35,52),(0x49a092,36,45),(0x200bc3,36,48),(0x55521,36,52),(11631,40,49),(24444,40,52),(0x1c3020,44,46),(0x1ab7eb,44,48),(0x4e47b,44,50),(0x1424ff,44,52),(0x3f4810,45,50),(0x3d95f,45,51),(0xb427b,46,50),(0x68512,46,51),(81964,49,49),(57227,50,50),(0x10d985,50,51),(0xd2e29,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(554,![28,-40,26,-31,-8,16,-21,-12,15,30,24,-6,-25]),(0x22007,![2,2,1,-1,1,-1,-3,-2,0,0,-3,4,2]),(268,![23,17,13,-12,8,-9,-30,-21,0,3,-30,40,18]),(19092,![0,1,0,-1,3,-1,-4,-2,-2,-3,4,-3,1]),(54559,![2,-1,4,2,-3,-1,-2,3,3,-4,-1,-2,2]),(1054,![18,7,-10,-40,4,-25,21,4,9,9,-7,-29,27]),(1962,![32,-5,-12,15,12,-40,6,19,-5,0,19,19,-22])]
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
theorem conclusion : AffineWireTree.Solves t11112 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11112

namespace W113Vega13.C00.N11120
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11120.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x42758cb27ac4c891e,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x120e3cabdc99286708,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x598292ca496e23be0,0x1021010111001,[.raw 2 0x1f7757d 27 0x1439053705320a2f192c012828230a20081d041a0a182817012d02]⟩,⟨2,0x11d8eac670b9fd96d8,0x1020010000111,[.raw 2 0x1ff7fd5 17 0x139020538052c0420021c021802130a0d]⟩,⟨2,0x673a85a49d7da1a20,0x1021010001011,[.raw 2 0x1f77f75 25 0x12c0205380f320a300f2e14220a20041d041802110a0b1915]⟩,⟨2,0x2760b3011905fc7fa,0x2010101000110,[.raw 2 0x3dddfd7 12 0x1320130012d020308012f02]⟩,⟨2,0x1624927eb2220ea94,0x111012000010,[.raw 2 0x3577ff7 10 0x1380201320203020206]⟩,⟨2,0x67bd8ae85b85edae0,0x110210001110,[.raw 2 0x35f7f57 6 0x13402013102]⟩,⟨2,0x85d41cacacfc56b4,0x1021010110001,[.raw 2 0x1f775fd 27 0xa3905380537053605320a2f0a220420021d04180a15012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11120.length) := [(0xa9185561d2d9e6b70,0,15),(0x38a3246027d2b1fd14,0,24),(0x88a6e4fb90fb54c8,3,30),(0x139fc73ac2ce406cd0,4,26),(0x5c3743a43df6fa0410,11,26),(0x97f96ca542023d170,13,53),(0xd676c042567b2de70,13,57),(0x1e45896d54ba9f8f44,14,50),(0x659e408e6e57246b0,15,26),(0x1992bee03c4c28938,15,33),(0xd56b39e82a039a98,15,46),(0xa5816a0ad88c02ae8,15,53),(0x4ebcf7aaaab43c70,16,53),(0x2a9f8916b7c60e7d14,16,57),(0x2a4813cbb2dc344af0,17,52),(0x1aa618d685fb5afdbc,18,47),(0x1142959ee072d7726c,18,50),(0x9be26873ff7396230,18,57),(0x7289bc9a1b3729e8,19,26),(0x9040a170eacbbd1c0,19,57),(0x48b710c502a407306,21,47),(0xa52d610298e525648,22,47),(0x49877200514b146b0,22,56),(0xa88f672898115be3c,24,24),(0xb7f3da19350cc89c,24,27),(0x6249485a228f1ec58,24,28),(0x4da9249f24af90b68,24,31),(0x6457492e2f978a1c0,24,34),(0x19db4e9cf388537c8,24,40),(0x6a3e7b0a5b8296094,24,44),(0x643eb16d7be436d7c,24,50),(0x10ebfd4b2ade591a16,24,55),(0x178b1c2c8d388b97e0,24,57),(0xf51e5567a23d08448,25,32),(0x811bb4bd4e1d62d98,25,33),(0x56b0dca88e0df74ef0,25,35),(0x300b0e45c4d382c40,25,53),(0x88cbd153b33e75830,26,34),(0x9d7bb555897957360,26,45),(0x31d71b7b4bac2961ec,26,48),(0x6f5a477b77e6b3548,26,51),(0x58648ded66679f078,26,56),(0x3778c61c714457df0,27,29),(0x3aaa690b2aee500d30,27,34),(0xc0fb93c9b5a9ec94,27,44),(0x1363e345b68df7cf54,27,56),(0x3ef24f8d80a94a058,28,29),(0xae16bb8ce36b08938,28,32),(0xcb4c1f2b5c6b7cb08,28,47),(0x578d8bf102fa2b978,29,29),(0x19c295650419566a0,29,35),(0x2491b9b5ed38e61ba8,29,46),(0x10c86862354773db2c,29,48),(0x655db292b2275e970,29,55),(0x177c8d2683feb8e934,30,56),(0x1ed722c2a0710f1fbc,31,44),(0x23ff3591402a6237bc,31,50),(0x10d468a99959be2118,31,56),(0xa42b43580d3d15250,32,32),(0x41d43707526deda18,32,33),(0x4a17fb853a285f6078,32,34),(0x248636c3c90fcace70,32,36),(0x40ab18179bc507ec58,32,52),(0x177a4a828568741e94,32,55),(0x19c0126500ac9838b8,33,35),(0x2dff566afbc089d64,33,56),(0x7eaa8ceee04eedac,34,38),(0x15952394dea411b,38,47),(0x16157ea49765f6b56,40,47),(0x1e15eb5f84f164ce,40,50),(0x351812eb6d3998430,40,55),(0xad79fbcf82176f9,42,47),(0x4211eccd00f7274f9c,44,46),(0x1a7992f68be8512ab6,44,55),(0x660318fea37fa17fe,44,57),(0x2524d08c8d4f9386b2,45,53),(0x8fc07014c352d40ffe,46,52),(0x47cee8075a72e268,50,53),(0x2a202677a3f64e6344,50,55),(0xdda2f80c63ce00228,51,52),(0x373127a6f5b23e872e,51,56),(0x17869536da6e50a02,53,53),(0xde34b399db86d75c4,57,57)]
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
theorem conclusion : AffineWireTree.Solves t11120 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11120

namespace W113Vega13.C00.N11122
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11122.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,92262,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x5401e,0x110102000110,[.raw 2 0x35dffd7 25 0x12d02053a05370536053505320a2f0420021904180a030f15]⟩,⟨2,0x25afb,0x1001210111001,[.raw 2 0x1f7757d 21 0x532052f052c0a22021f021d041802170f11012d02]⟩,⟨2,0x3585d,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020004013902]⟩,⟨2,85489,0x120110111100,[.raw 2 0x37d755f 28 0x413a053841340532412f0129462226200e1d1a180e0f018217013602]⟩,⟨2,0x19872,0x1021001000011,[.raw 2 0x1f7dff5 28 0x13602413a053841340532412f0129462226200e1d1a180e0f018217]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11122.length) := [(9523,0,0),(16715,0,1),(17210,0,2),(15303,0,3),(16660,0,4),(14140,0,5),(15314,0,6),(14751,0,7),(16167,0,8),(16236,0,9),(16771,0,10),(17379,0,11),(16549,0,12),(0x1c4f2f,0,44),(0x71f57e,0,48),(0x1faf08,0,50),(0xa81f0,0,52),(7739,1,1),(15161,1,2),(15576,1,3),(15363,1,4),(15569,1,5),(16091,1,6),(16774,1,7),(16712,1,8),(16505,1,9),(16294,1,10),(15716,1,11),(15852,1,12),(9266,2,2),(13981,2,3),(17025,2,4),(16112,2,5),(13697,2,6),(15298,2,7),(16877,2,8),(16475,2,9),(16567,2,10),(16877,2,11),(16196,2,12),(0xb7a3c,2,34),(0x1ac42e,2,52),(8648,3,3),(15430,3,4),(16247,3,5),(17400,3,6),(17107,3,7),(16642,3,8),(15700,3,9),(15950,3,10),(15590,3,11),(14749,3,12),(0xf23ec,3,34),(0x28af0f,3,44),(0x416335,3,50),(0x473f7f,3,56),(8800,4,4),(15672,4,5),(14846,4,6),(15521,4,7),(16842,4,8),(16642,4,9),(16706,4,10),(16162,4,11),(15123,4,12),(0x4ca7d,4,32),(0x2abcc2,4,35),(0xeeb1c,4,54),(8835,5,5),(16070,5,6),(16558,5,7),(16021,5,8),(15425,5,9),(15430,5,10),(15820,5,11),(15804,5,12),(8896,6,6),(17156,6,7),(16031,6,8),(15722,6,9),(15736,6,10),(15396,6,11),(15542,6,12),(8089,7,7),(15066,7,8),(15550,7,9),(15420,7,10),(15618,7,11),(16418,7,12),(7754,8,8),(15485,8,9),(15954,8,10),(16814,8,11),(16134,8,12),(8392,9,9),(16249,9,10),(15461,9,11),(16564,9,12),(8155,10,10),(16310,10,11),(16116,10,12),(8723,11,11),(15718,11,12),(8447,12,12),(0x24d0d,13,58),(88869,15,34),(22210,16,58),(79691,18,44),(0xb06bb,23,47),(0x9ab88,24,35),(0x622d8,24,44),(0xc10a5,24,50),(0x54ff9,24,52),(0x208da,24,56),(0xd487e,25,35),(0x1e48d,25,47),(0x23444,26,32),(78930,26,44),(76370,26,48),(0x5ebbd,26,52),(0x22495,26,56),(85969,28,47),(0x80108,28,50),(56599,29,33),(0x80b12,29,35),(22515,29,46),(0x7ca06,29,47),(0x2b61e,29,54),(0x42ff5,31,47),(0x196666,32,34),(0x27616,32,44),(0x133f8f,32,52),(0x3efda,32,58),(0x23993,33,58),(0x7ab57,34,35),(0x17a0b1,34,46),(0x2ed5e3,34,47),(0x2b20fe,34,48),(0x68d5f,34,51),(0xb93b4,34,53),(0x1e0c79,34,58),(0xa2079,35,44),(17627,35,56),(0xe3e41,35,58),(0x29c9d3,36,47),(0x1ef3fc,36,54),(0x32bd50,36,58),(4016,40,47),(40210,40,58),(6140,41,47),(0x14389d,44,47),(2792,44,54),(0x6de93,44,57),(0x82d09,44,58),(0xe9f36,47,53),(49293,47,56),(0x150644,48,48),(0x48d8a,48,52),(0xbbeed,48,53),(5700,48,55),(93199,50,50),(0x331f9,50,55),(0x97954,50,57),(0x6489e,52,54),(0xf602e,52,58),(0xb1e0f,54,56),(0x141516,54,58),(0x126394,56,57),(0xf1e9f,56,58),(0x6d423,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(203,![36,10,40,-29,-15,-4,-22,-18,-4,-14,-2,36,32]),(305,![40,15,-28,13,-8,-38,22,-1,-1,5,9,4,1]),(1166,![8,-8,5,28,17,9,5,-10,20,-33,1,40,-36]),(4067,![1,-4,-3,-2,-1,0,-1,3,4,2,1,-2,-3]),(1087,![6,-40,-27,-23,-13,-2,-10,34,40,21,13,-20,-27]),(559,![34,-5,40,-26,40,-22,-37,-25,10,20,19,8,-4])]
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
theorem conclusion : AffineWireTree.Solves t11122 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11122

namespace W113Vega13.C00.N11123
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11123.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0xcef8ed092858e,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x6519018a47ed08,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x8707ad0ba6ef26,0x12011000011,[.raw 2 0x3df5ff5 8 0x13702013a020204]⟩,⟨2,0x17d6f36b1614a8,0x1001210111001,[.raw 2 0x1f7757d 21 0x532052f052c0a22021f021d041802170f11012d02]⟩,⟨2,0x24ce0f85438f2,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020004013902]⟩,⟨2,0x13bfb7077a5684,0x1021010111001,[.raw 2 0x1f7757d 25 0xa370a320a300f2f0f2c0a22082002180a040a001415012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11123.length) := [(0x1bb7de45b3ce108,0,24),(0x4af19fa8bdb1c0,0,29),(0x8df8f8484d53b0,4,32),(0x64a035fb278d2e,13,44),(0x17ddc75e4cd496,14,47),(0x6b4933e5e69600,14,50),(0x1d977cb5a1f69e,14,52),(0x32af39a4ea0726,15,44),(0x9e85a2e604fa26,15,50),(0x2543229665e0a2,15,52),(0x68fdf6eb5581d0,15,55),(0x23fa6b12d0f0a0,16,33),(0xe404c7bd599a70,16,35),(0x3d329f2a028ada,16,52),(0xdc1e84b039868,24,24),(0x5885b2298719c8,24,29),(0x156a8ae9bfa9fca,24,47),(0x30834c3a800e0,25,32),(0xededcd46d85a0,25,33),(0x2728ad774959e8,25,34),(0x184cd80c326ff60,25,35),(0x793cc4681814dc,25,45),(0xe4d898130e8f4e,25,54),(0x350924aceeff66,25,58),(0x27d065ab918030,26,34),(0x6a3a35ac0621fc,26,45),(0xb2b1167b7156ba,26,47),(0xc30cf45aee3792,26,48),(0x3f6823d739664a,26,58),(0x2954ed8df74218,27,34),(0x29c08e432282f4,27,47),(0xa324d491645d92,28,50),(0x2bd876a2aec218,29,29),(0x5a92a8330632,29,32),(0x15f227c098e23e6,29,46),(0x58251a2b2c1966,31,46),(0x64d7724b9a1362,31,48),(0x2c2568233c630,32,32),(0x1618fd3d04f566,32,33),(0x1d17196f836dc0,32,34),(0x10b2a9b717174b3,32,44),(0x5b4972fee06a8a,32,50),(0x5d7702daaa5a08,32,52),(0xed02a3a8d935be,32,56),(0x26ad28ba7aba23,32,57),(0x3c5be2ce3c9ac8,33,33),(0x2459115b1f1d638,33,35),(0x56a6f01615e902,33,50),(0x831d60243c1fc,33,51),(0x69843d9593043e,33,53),(0x3665387066d1ec,33,54),(0x49554006716bf2,33,58),(0x2160a82f5e82a6,34,38),(0x5bc85b4235708,34,40),(0x2572841c41dfe16,34,46),(0xa6c759879b97f0,34,55),(0x90079aad0a2c80,35,35),(0x20116f2f849ec6a,35,56),(0x7a634904f2889,38,50),(0xcda5ad1c101ca,40,44),(0x65b728bb51810,40,47),(0xaf4743da1b2f,40,50),(0xb790e47ac8a3a,40,55),(0x84df756370fc,41,46),(0x1b3ebbba51eee,42,46),(0x5b7e9b5a36607,42,47),(0x9f4cc48bf7edbf,43,44),(0x369ae79251f6c1,44,44),(0x261e800f2beb23b,44,46),(0xe7c68119501cd1,44,50),(0xe6f5b79bb332d,44,54),(0x26b676a1c87f27a,44,55),(0xadd85c9bd79483,45,53),(0xc958c5b7dd03a7,45,56),(0x82f31b1eba31a5,46,46),(0x1c08eae60ec9aeb,46,47),(0xe22703646b0361,47,47),(0x78b4822073459a,47,50),(0xda302ddc79436,48,50),(0x1223f6702a61677,48,52),(0x931e2c1c023f1,48,55),(0x1b4ad19166ecc,53,53),(0x2717dda8a833618,53,58),(0xadaa7f2375c15f,54,56),(0xb1a55d6732afc5,56,58),(0x6570fb3719ecf,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t11123 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11123

namespace W113Vega13.C00.N11125
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11125.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3beae,0x110101000120,[.raw 2 0x35ddfdf 10 0x12d0201390222020306]⟩,⟨2,31011,0x110102000110,[.raw 2 0x35dffd7 29 0x12d020f390a381e37053619351432142f052e0a2c1e2310200e183219]⟩,⟨2,13966,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x2f336,0x11011000012,[.raw 2 0x3d75ff7 8 0x137020138020b04]⟩,⟨2,0x2cb7e,0x1001010110021,[.raw 2 0x1f775fd 10 0x139022204012d020304]⟩,⟨2,94821,0x1001210111001,[.raw 2 0x1f7757d 27 0xa3805370f340f32142f0f2c1e22061d021b0a180c173c17012d02]⟩,⟨2,24048,0x1021010001011,[.raw 2 0x1f77f75 27 0x12c0205370f320a300a2e052d0a230a220a20041d06181e0b1917]⟩,⟨2,73347,0x110210001110,[.raw 2 0x35f7f57 6 0x13402013102]⟩,⟨2,634,0x2111010000110,[.raw 2 0x3577fd7 10 0x130020b040132020304]⟩,⟨2,0x223db,0x1021001000011,[.raw 2 0x1f7dff5 27 0x136020a370f3405320a2f0a2e14220820021d0618040f0a041e17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11125.length) := [(1116,0,0),(2905,0,1),(2827,0,2),(4185,0,3),(2103,0,4),(3201,0,5),(3283,0,6),(2747,0,7),(3386,0,8),(2990,0,9),(2940,0,10),(3074,0,11),(3854,0,12),(1526,1,1),(2850,1,2),(2438,1,3),(2796,1,4),(3450,1,5),(3154,1,6),(3264,1,7),(3225,1,8),(3667,1,9),(2463,1,10),(3057,1,11),(2597,1,12),(1572,2,2),(3384,2,3),(2613,2,4),(2743,2,5),(3006,2,6),(2912,2,7),(3852,2,8),(3519,2,9),(2507,2,10),(2999,2,11),(3545,2,12),(0xe2e31,2,50),(1295,3,3),(3585,3,4),(2151,3,5),(2608,3,6),(3494,3,7),(3444,3,8),(2317,3,9),(3681,3,10),(3035,3,11),(3295,3,12),(0x3d5be,3,45),(681,4,4),(3279,4,5),(3406,4,6),(2949,4,7),(4328,4,8),(4014,4,9),(1977,4,10),(3035,4,11),(3722,4,12),(0x480e38,4,35),(1915,5,5),(3174,5,6),(3325,5,7),(1938,5,8),(2795,5,9),(3317,5,10),(3023,5,11),(2034,5,12),(1508,6,6),(3182,6,7),(2608,6,8),(2908,6,9),(3263,6,10),(3053,6,11),(2617,6,12),(1449,7,7),(2433,7,8),(2590,7,9),(3421,7,10),(3039,7,11),(3087,7,12),(1652,8,8),(3271,8,9),(2995,8,10),(3045,8,11),(3200,8,12),(2239,9,9),(2007,9,10),(3051,9,11),(2099,9,12),(1920,10,10),(3056,10,11),(3882,10,12),(1518,11,11),(3034,11,12),(0x7f279,11,44),(0x11db14,11,51),(0x99046,11,53),(0x1e8d6b,11,56),(1815,12,12),(10170,13,34),(0x40443,17,45),(0x5d0fc,17,54),(0x641ad,19,47),(86188,19,48),(20775,24,29),(88209,24,45),(0x894bf,25,47),(0x7edd5,26,47),(0x67511,26,48),(56270,27,45),(0x2d68f,27,47),(0x5cf0d,28,47),(75538,28,50),(0x77c8b,29,35),(9949,29,40),(0xf191d,29,45),(0x30e1c,29,46),(0x1b2ab,29,47),(0x1b3eb,29,48),(0x41c57,29,50),(0x45a98,29,56),(0x1b060,31,48),(0x219d6c,32,34),(0x4964d,32,36),(0x53dae,32,50),(0x2dd20,32,53),(0x1ef33,32,57),(30793,33,48),(0x1b403c,34,46),(0x65899,34,47),(0x730343,34,48),(0x2b7d6b,34,50),(0x14093b,34,53),(0x148678,34,56),(0x1355a8,34,57),(68563,35,48),(0xb72ae,35,50),(0x185864,35,52),(0x42634,35,57),(0x6e7ea,36,46),(55397,36,56),(2890,38,54),(10042,40,44),(15677,40,52),(0x970c3,44,46),(0x588e1,45,48),(503,45,51),(0x2b327,45,52),(0x5632f,45,53),(68053,46,48),(0xf2db3,46,52),(0x54444,47,47),(0x8fa2e,48,50),(0xd8c1c,48,53),(0x3e8fc,48,55),(0x4a6a4,48,56),(0x54de3,50,55),(0x3449e,50,56),(0x34c45,52,52),(0x2a505,53,54),(0x23de0,53,56),(0x1d5f1,54,54),(63877,54,55),(0x1fa7b2,54,57),(49802,56,56),(0x67081,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(534,![32,-1,17,-32,40,-22,-14,6,3,3,2,0,-19]),(73995,![0,2,1,2,4,-1,0,-2,-4,-1,2,0,-1]),(128,![1,-20,-14,-16,-40,5,5,19,35,12,-16,0,9]),(991,![6,10,17,-21,27,-17,-8,-9,20,40,-31,0,-19]),(0x21df7,![2,-2,2,2,1,-4,-1,0,3,-1,1,0,3]),(279,![17,-18,18,21,11,-40,-13,-4,29,-13,10,0,32]),(3379,![3,1,-4,1,-1,-4,3,0,-1,2,2,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t11125 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11125

namespace W113Vega13.C00.N11126
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11126
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11126.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1756d32a0128886a20064,0x21011000011,[.raw 2 0x3f75ff5 10 0x137020139020c020406]⟩,⟨2,0x13c0c865e25e78a1c4374,0x110201000110,[.raw 2 0x35fdfd7 27 0x12d020a3805370f340f32142f0f2c1e22061d021b0a180c173c17]⟩,⟨2,0xb81677df45e4b9796934,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x54896b5a4ef6277db5bc,0x1001010201110,[.raw 2 0x1f77f57 23 0x133020a3905370a32052f052e0220041d0219020f0f13]⟩,⟨2,0x7142f6530d6a774046ec,0x110210001110,[.raw 2 0x35f7f57 6 0x13402013102]⟩,⟨2,0xaa3420e3c9abb523008,0x1021010111001,[.raw 2 0x1f7757d 29 0x1438193705321430142f192c0128142314220a20021828043219012d02]⟩,⟨2,0x6866433bdffd857d6200,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩,⟨2,0x23b458d1b34d21bf3d30,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020139020404]⟩,⟨2,0x89d1ebfb76e2c2a77400,0x120110101100,[.raw 2 0x37d775f 10 0x1390207040136020404]⟩,⟨2,0x5d26ebace844f1bf7c94,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11126.length) := [(0x11a85fb6f90f786d9cdb8,13,33),(0x3f5d8ef8329afccd4b44,13,44),(0x3d7e0e9ee02ead556250,15,33),(0xe131521ab4a3ae016aa4,15,44),(0x2e550da34ae311cae4dc,15,47),(0x1e199757a0f6ea421bc48,15,56),(0xe93d06208adfeb85e1f4,16,48),(0x181c7d96ce4959f9b0278,17,29),(0x3527c91dfe299a572d48,17,34),(0x5bbd9e2a51bc8bab2bf8,17,35),(0x19b1401d0bfb8ddfbb38,18,29),(0x28bba27115470c0086a78,18,55),(0x48ed9b07aa0ff8941fc0,19,46),(0x1921b1860ce68101f6e4,19,53),(0x555796543798c639b678,23,54),(0x16997064a436cc6ee5d18,23,57),(0x57c863812fbeaeb15770,24,24),(0xa62159e4e277993b6430,24,29),(0x3f4b934bd9b45ec42b6e0,24,47),(0x159542621e984035cec4,24,50),(0x66941c17fd4dc28e4bad0,24,55),(0x1fe932b219ffae16d2c82,24,56),(0x126655cd00c8859fb1c7c,24,57),(0xeefad5640e7583eb5db8,25,35),(0xbde038cc6559fef7f9e8,25,53),(0xd6b5d1385b11b685a6b0,25,54),(0xb7c7d70f0e3132180688,26,26),(0x223f18c8cf562a114f5bc,26,45),(0x1e314757ca17751dbbd5c,26,46),(0x7b35cb0eb2ce8872989c,26,48),(0x942ab4fcc766669b9b28,26,53),(0x4b4cd51f831f110bc71a,26,56),(0x60bbb77e1a9bb2bc982c,27,47),(0x19f04f61a15aaeec190ee,27,56),(0x377ba32b6d72c2911f94,27,57),(0x676369fb6a80110741f4,28,50),(0x3613b2c0d300e671ae6bc,29,46),(0xbf215eca34d00055c0bc,29,53),(0x3376429e82d1dbb762fd0,29,55),(0x15c0f86a048263b8c8de4,29,57),(0x65f0d1714bda9820ae60,30,53),(0x1bf99599457fd6b1fd28c,31,47),(0x31603212499511c8b6d8,31,54),(0x1f99e18577ac5f17f2868,31,57),(0x52db4c48638bbdfb0268,32,32),(0x559eb56abf0c30f8f1050,32,35),(0xd49f6287998226ed2f60,32,44),(0x2cd1aac64c8fb7e4efd84,32,50),(0x63c31cbfb380ab7454fcc,32,52),(0x339f56fb275664ad9450,33,33),(0x50c5b5fc5aa2daafcb98,33,35),(0x1178a3a859a648b793ce4,33,50),(0x11e633bb05063bb2371d8,33,53),(0x154472a108105f349c860,33,54),(0xf18b52deb1ef8bb9fab64,34,46),(0x329f285c5ff7c51accb04,35,51),(0x110fa87c7ae1d706027e,38,44),(0x12325d440e59c4319f8,38,47),(0x256bb39b884d893b5a58,38,50),(0x147c9eae5714911ed61e,38,57),(0x17b2af4ecb0a5f1b101e,39,53),(0x8ad0ce00684ba10758,39,57),(0x4af500ea193af4b86a7e,40,47),(0x1b6a271057711d0a4a36,40,54),(0x2fdace21faa9b66b9ea9,40,56),(0xe0e6e07d0b3dc5f2bdc,41,46),(0x3048a879cb2d0a412c9a,41,48),(0x8247f6fc40067cc64f0,41,56),(0x14d1fd4dc7dbf7990fae,41,57),(0x157a318a1eed98bd1a2,42,56),(0x6718190125b60568f5450,44,46),(0xd33012ac48f104b6e3a0,45,53),(0x54aefedf529786b93f3c,46,46),(0x8fead7be1d7d2d620ed4,46,48),(0x4cc3797728ed08b566f10,46,52),(0x6dc376f1ab11884f6a616,48,52),(0x1761edfd89ff56c118f5a,50,54),(0xbaed0fb769e91bca096c,51,51),(0xfc96ce60205a5b6275d0,51,53),(0x236cc2f6af31dd5d171a0,53,54),(0x85549554725f773619292,55,55),(0x238168549eabfb001b349,56,56)]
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
theorem conclusion : AffineWireTree.Solves t11126 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11126

namespace W113Vega13.C00.N11127
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11127.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x7ea00,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,98752,0x1001210111001,[.raw 2 0x1f7757d 21 0x532052f052c0a22021f021d041802170f11012d02]⟩,⟨2,0x37a77,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩,⟨2,0x1e628,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,30178,0x1021010000110,[.raw 2 0x1f77fd7 23 0x1300205340a32052f052c0a230420021f021d021c0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11127.length) := [(953,0,0),(3133,0,1),(2666,0,2),(3295,0,3),(2442,0,4),(2341,0,5),(3382,0,6),(3036,0,7),(2230,0,8),(2735,0,9),(2749,0,10),(3114,0,11),(2314,0,12),(0x3a165c,0,47),(1608,1,1),(3187,1,2),(2078,1,3),(2965,1,4),(2726,1,5),(1905,1,6),(2141,1,7),(2737,1,8),(2424,1,9),(2522,1,10),(2567,1,11),(2917,1,12),(1466,2,2),(2738,2,3),(2687,2,4),(2456,2,5),(2575,2,6),(2575,2,7),(2377,2,8),(2608,2,9),(2689,2,10),(3068,2,11),(2667,2,12),(1223,3,3),(2824,3,4),(2942,3,5),(2298,3,6),(2545,3,7),(3080,3,8),(2791,3,9),(2710,3,10),(2475,3,11),(2917,3,12),(0x3072e0,3,35),(25538,3,40),(1415,4,4),(2660,4,5),(2697,4,6),(2606,4,7),(2653,4,8),(2583,4,9),(2644,4,10),(2849,4,11),(2710,4,12),(0x2fc71,4,44),(68222,4,46),(0xf5463,4,52),(2471,4,53),(1346,5,5),(3038,5,6),(2918,5,7),(2646,5,8),(2709,5,9),(2721,5,10),(2772,5,11),(2618,5,12),(1231,6,6),(2655,6,7),(3168,6,8),(2843,6,9),(2773,6,10),(2159,6,11),(2871,6,12),(1326,7,7),(3002,7,8),(2812,7,9),(2823,7,10),(2296,7,11),(2810,7,12),(1281,8,8),(2723,8,9),(2740,8,10),(2924,8,11),(2566,8,12),(1417,9,9),(2776,9,10),(2625,9,11),(2680,9,12),(1346,10,10),(2630,10,11),(2643,10,12),(1290,11,11),(2860,11,12),(0x3a00b,11,26),(1310,12,12),(33028,13,29),(78409,14,29),(35058,17,29),(0x448f2,17,52),(8104,23,40),(0x159974,24,34),(10565,24,40),(0x207fe,24,44),(0xb59dd,24,47),(49125,24,54),(0x2baa1,25,29),(0x34397,25,32),(0x177cb7,25,35),(8893,25,40),(0x6886e,25,44),(0x90bf2,25,46),(92543,25,47),(64591,25,48),(36014,25,52),(0x11fe9c,25,54),(0x26e95,26,45),(0x4898f,26,48),(0x1efd7,28,50),(0x76953,29,32),(14663,29,33),(21771,29,35),(0x7a808,29,45),(0x46a76,29,46),(33599,29,48),(13234,29,51),(0x47988,29,53),(3434,29,55),(45202,31,32),(0x4304c,31,48),(0x3e249,32,34),(0x1d5cf0,32,35),(6921,32,40),(0x1732eb,32,44),(0x43808,32,46),(0xc6048,32,50),(0x74038,32,52),(95192,32,53),(0x81702,33,34),(0x34363,33,45),(0x2f5f3,33,52),(0x2aa5cc,34,46),(0x109ef3,34,47),(0x212f1e,34,48),(0x59a9f,34,53),(0x11fc9e,35,35),(0x62e162,35,45),(28860,35,46),(10702,35,48),(0x1c43f8,35,52),(0x537a5,35,53),(0x15fe36,36,46),(46683,40,44),(2131,40,46),(0xa6d1b,44,44),(0x30ca9b,44,46),(0x51c04,44,48),(0x15db90,44,54),(0x1884de,45,52),(0x80d49,46,47),(0xa81e8,46,52),(0x53242,46,55),(0xd30c8,47,47),(0x324a5,47,50),(0x288e7,48,50),(0x2d936,52,53),(0xbd1be,52,54),(0x6d930,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(390,![40,-19,37,-7,2,-7,-34,-21,3,8,0,10,3]),(91857,![2,-4,-1,-1,0,1,1,4,2,0,3,-3,-3]),(5905,![0,0,0,1,-2,0,1,-4,1,-1,2,-3,1]),(100,![3,-3,0,-5,21,-3,-5,40,-7,14,-25,32,-11]),(535,![12,-40,-21,5,-20,4,27,22,5,18,14,-13,-6]),(900,![40,-25,14,-22,7,10,-32,-17,18,3,-1,-14,12])]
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
theorem conclusion : AffineWireTree.Solves t11127 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11127

namespace W113Vega13.C00.N11129
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11129.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1e66840357c0,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x21304350ac22,0x11021000011,[.raw 2 0x3d7dff5 8 0x137020136020c04]⟩,⟨2,0x838e6409202,0x111021000011,[.raw 2 0x357dff5 16 0x137012f012d06013601320130020308]⟩,⟨2,0x1276ade4b03c,0x1021010111001,[.raw 2 0x1f7757d 29 0xf37053614321430192f192c0a220e20021d021a02180a001e19012d02]⟩,⟨2,0x2396a5b5bba,0x1000120111100,[.raw 2 0x1fdf55f 16 0x136013201300203080137012f012d06]⟩,⟨2,0x7334f03cca,0x2011010000110,[.raw 2 0x3d77fd7 12 0x130020132012f012d020308]⟩,⟨2,0xa3f6497080e,0x110210001110,[.raw 2 0x35f7f57 6 0x13402013102]⟩,⟨2,0x888e87c4c12,0x1021010000110,[.raw 2 0x1f77fd7 23 0x1300205340a32052f052c0a230420021f021d021c0f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11129.length) := [(0x4eba4ff9d884,0,24),(0x9e12636183fc,0,46),(0x4a3d198ad28e,0,47),(0x6361dd6ddeac,0,50),(0xac2caa6899ac,1,35),(0xe0fc54c4b6c,11,54),(0xe8cee178954,13,33),(0x39e4bd73de2c,13,35),(0x1e269b48d746,13,45),(0x37ee7d7b0c7a,14,47),(0x36cbc1ee00c,14,50),(0xc299e01a65c,14,54),(0x30198a154cc,15,34),(0x70413476595e,15,44),(0x1ded8816d274,15,50),(0x2cc4c7d18ea,15,54),(0xe4746388ecc,17,29),(0x2724c91c8ee,18,53),(0x14d7c1826cd6,18,54),(0x17ddb700b5de,18,55),(0x316398ee9814,22,50),(0x341135b0690,24,24),(0x339bc4dc452c,24,47),(0xcba5a121e7c,24,48),(0xcaa2a9dfa86,24,55),(0xf109b241d74,25,32),(0x84d5cb257184,25,35),(0x368cfcf37a2c,25,44),(0x20164056754,26,26),(0x281956d89fcc,26,34),(0x38ea9e4fc8da,26,47),(0x580c5eb25530,26,48),(0x24cd5da8f45e,28,50),(0xda421b17bd2,28,54),(0x4a3d90ef180,29,32),(0x3c44e1f8e44,29,33),(0x250843199d10,29,35),(0x147e334ab62a,29,46),(0x179faf1ef1c0,29,48),(0x2e6335b8e9e6,29,50),(0x3143227fa562,29,53),(0x2f506939fd8,29,54),(0x8b6e5471086,31,48),(0x10f19536fd3cc,32,35),(0xabca60805030,32,44),(0x358de1f156ae,32,50),(0x1518d3d4177c,32,52),(0x7b185992fbf2,32,54),(0xfe70f1ec4cc,33,33),(0x496b86eb2f2c,33,34),(0x2c0f134a38c,33,35),(0x1da318430002,33,45),(0xcab583ef6ec,33,48),(0x686e5113858,33,50),(0x6e5fa12562e,33,54),(0x7b0149cf43ea,34,46),(0xbdf22871c0c2,34,47),(0x12c93056b3eb8,34,48),(0x21de40bfd246,34,53),(0x15dd3a1189844,34,54),(0xceb5780a22b8,35,44),(0x27fdfdc3e4a52,35,45),(0xa64a9565da98,35,53),(0x10a29a54806,40,50),(0x1c16bb94898,42,48),(0x7553dfcfcc79,44,46),(0x1a0c4a10bbf,44,50),(0x3a1403d1866,44,51),(0x84e717fe61df,44,53),(0x38fe6f2e44c3,45,46),(0x59ed8700de11,45,52),(0x4f4e40eb9d39,45,53),(0x292c1ac72698,45,54),(0x45fb818728ab,46,50),(0x7e2f6167a50c,46,52),(0x5c6f66ca7b23,47,47),(0x4a180555fee9,47,50),(0x6c05bf6751ed,48,50),(0x6859167d41b9,48,52),(0x4d7ef08c9855,51,53),(0x32829a8ba188,52,52),(0x42027f359f3,53,53),(0x60c6b996fe57,53,55),(0x85279c3b9d88,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11129 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11129

namespace W113Vega13.C00.N11130
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11130
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11130.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x356ec,0x1001010111021,[.raw 2 0x1f7757d 21 0x53705360a2c0a22021d021a061914031411012d02]⟩,⟨2,90451,0x110101000120,[.raw 2 0x35ddfdf 21 0x12d02053705360a2c0a22021d021a061914031411]⟩,⟨2,0x37f28,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x1ea4d,0x2100100111100,[.raw 2 0x37df55f 6 0x13702012b02]⟩,⟨2,92349,0x110210001110,[.raw 2 0x35f7f57 6 0x13402013102]⟩,⟨2,51322,0x2011010000110,[.raw 2 0x3d77fd7 27 0x1300205370a350a3419320a2f052d052c0a230221042004121e17]⟩,⟨2,28380,0x1021010000110,[.raw 2 0x1f77fd7 23 0x1300205340a32052f052c0a230420021f021d021c0f13]⟩,⟨2,0x2807a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11130.length) := [(5646,0,0),(8842,0,1),(10653,0,2),(9479,0,3),(8842,0,4),(9369,0,5),(8451,0,6),(9514,0,7),(9813,0,8),(9145,0,9),(9622,0,10),(9971,0,11),(10024,0,12),(0x114648,0,47),(0x4ed5f6,0,48),(0x311bf1,0,54),(0x338e0,0,55),(5384,1,1),(9115,1,2),(10535,1,3),(9976,1,4),(9370,1,5),(9773,1,6),(9432,1,7),(8870,1,8),(9165,1,9),(9104,1,10),(9719,1,11),(9948,1,12),(5152,2,2),(9220,2,3),(9760,2,4),(9319,2,5),(8692,2,6),(9237,2,7),(9636,2,8),(9562,2,9),(9639,2,10),(10207,2,11),(9792,2,12),(0x1a72b4,2,54),(5501,3,3),(9046,3,4),(9369,3,5),(9696,3,6),(9803,3,7),(9068,3,8),(8572,3,9),(9169,3,10),(9405,3,11),(10248,3,12),(0x51cab,3,35),(41585,3,40),(0x3aec66,3,44),(54747,3,47),(0x19209f,3,50),(0x17122b,3,54),(5985,4,4),(9015,4,5),(9450,4,6),(8697,4,7),(8689,4,8),(9531,4,9),(10012,4,10),(9911,4,11),(9391,4,12),(0x15b5b5,4,35),(4933,5,5),(9926,5,6),(9827,5,7),(10003,5,8),(9942,5,9),(9535,5,10),(9373,5,11),(9296,5,12),(5401,6,6),(10047,6,7),(9633,6,8),(9603,6,9),(9876,6,10),(8599,6,11),(9125,6,12),(5062,7,7),(9888,7,8),(9461,7,9),(9684,7,10),(9014,7,11),(9481,7,12),(5164,8,8),(10169,8,9),(9550,8,10),(9497,8,11),(9246,8,12),(5436,9,9),(9347,9,10),(9932,9,11),(8969,9,12),(83888,9,13),(0x469f8,9,50),(5151,10,10),(9057,10,11),(9304,10,12),(5288,11,11),(9796,11,12),(0x114ae9,11,53),(5060,12,12),(6486,13,29),(0x26759,13,44),(85764,14,29),(0x20c61,17,29),(40360,17,45),(55631,17,54),(0x27f73,23,35),(1864,23,40),(0x7f92d,24,35),(32118,24,40),(12231,24,45),(0x4540c,25,32),(0x183290,25,35),(0xd692e,25,44),(0x318fe,25,46),(0x4ce91,25,48),(0x52d40,26,47),(0x24059,26,55),(36624,27,46),(54516,27,48),(4337,28,40),(0x460cc,28,46),(0xb31f9,28,50),(76943,29,29),(81839,29,33),(0x9df93,29,35),(17628,29,46),(3009,29,47),(0x2071d,29,48),(0x198fb,29,50),(54989,29,53),(0x93119,32,34),(0x1a8a44,32,35),(0x1bf67f,32,44),(0xc6886,32,45),(0x34f7f,33,34),(83912,33,47),(0xd8fbd,34,46),(0x2d8051,34,48),(61250,34,53),(0xb7b88,35,44),(0x1f1f4,35,46),(0x1ca858,35,53),(0x1a8b5d,35,54),(0x279f4,43,46),(0x552ec,44,44),(0x2d8de2,44,46),(0x5c70c,44,47),(0x1b927c,44,48),(0x8b788,44,50),(0x5a9d8,44,53),(0x1ea6b,45,45),(0x21d14f,45,46),(0x1d28ef,45,48),(0xad71f,45,53),(0x13e6c0,45,54),(0x1668f2,46,50),(0x840fa,48,50),(0x14a249,48,51),(75896,48,53),(58355,52,53),(0xbbfd3,54,55),(0xa376b,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(663,![40,-21,30,-16,-7,-5,-34,-9,9,5,-2,22,6]),(371,![3,-24,-8,-14,-40,18,16,20,28,17,4,-16,-14]),(517,![19,-23,6,-5,17,-9,11,7,-8,-34,40,-31,-1]),(0x342c8,![2,1,-1,-3,0,0,2,-3,0,0,-3,-3,4]),(7,![19,13,-2,40,-38,-2,-5,13,-4,-30,-12,-5,23])]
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
theorem conclusion : AffineWireTree.Solves t11130 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11130

namespace W113Vega13.C00.N11135
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11135.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x62a3f,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x3a24d,0x1001010200110,[.raw 2 0x1f77fd7 23 0x1390205340a32052f052c0a230420021f021d021c0f13]⟩,⟨2,55520,0x1001210111001,[.raw 2 0x1f7757d 21 0x532052f052c0a22021f021d041802170f11012d02]⟩,⟨2,53578,0x1021010001011,[.raw 2 0x1f77f75 33 0x12c02029335193201e12e192d012a09266e200a1d141946130a1101960b04a619]⟩,⟨2,29662,0x1021010000110,[.raw 2 0x1f77fd7 23 0x1300205340a32052f052c0a230420021f021d021c0f13]⟩,⟨2,0x2c771,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b020135020b020306]⟩,⟨2,20420,0x2111010000110,[.raw 2 0x3577fd7 10 0x130020b040132020304]⟩,⟨2,16504,0x120100111100,[.raw 2 0x37df55f 10 0x135020b020306012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11135.length) := [(7820,0,0),(14603,0,1),(14570,0,2),(15571,0,3),(14909,0,4),(14604,0,5),(14967,0,6),(15022,0,7),(15299,0,8),(14382,0,9),(15646,0,10),(14081,0,11),(15637,0,12),(0xab4e0,0,13),(8328,1,1),(15711,1,2),(14596,1,3),(14667,1,4),(15074,1,5),(15350,1,6),(14266,1,7),(13848,1,8),(15674,1,9),(13868,1,10),(16057,1,11),(15801,1,12),(7837,2,2),(15689,2,3),(14653,2,4),(15447,2,5),(14934,2,6),(14951,2,7),(13860,2,8),(14448,2,9),(14816,2,10),(14886,2,11),(15797,2,12),(0xed801,2,56),(7496,3,3),(15325,3,4),(14952,3,5),(14403,3,6),(14767,3,7),(15130,3,8),(14188,3,9),(15156,3,10),(14560,3,11),(15563,3,12),(0x242d2,3,32),(0xcc151,3,35),(80572,3,38),(48964,3,40),(0x14e7c5,3,45),(0x79198,3,53),(70812,3,56),(8038,4,4),(15387,4,5),(14940,4,6),(14748,4,7),(14901,4,8),(14397,4,9),(15995,4,10),(15421,4,11),(13706,4,12),(7719,5,5),(14861,5,6),(14998,5,7),(14725,5,8),(14840,5,9),(15040,5,10),(15440,5,11),(14420,5,12),(7647,6,6),(14803,6,7),(15151,6,8),(15759,6,9),(14498,6,10),(15589,6,11),(14854,6,12),(7898,7,7),(15838,7,8),(15335,7,9),(14930,7,10),(14576,7,11),(14698,7,12),(8143,8,8),(15272,8,9),(15626,8,10),(14260,8,11),(14312,8,12),(8380,9,9),(14124,9,10),(15880,9,11),(14441,9,12),(0x339d5f,9,50),(37016,9,56),(7992,10,10),(14655,10,11),(14371,10,12),(8315,11,11),(13785,11,12),(0x244de,11,24),(0x9c0d2,11,46),(8980,12,12),(49924,13,18),(0x59a5a,13,35),(3098,14,25),(0x2807a,14,47),(11365,17,25),(24614,17,35),(0x913c9,17,44),(0x2b079,17,50),(0x18da2,17,54),(0xfc5e2,17,56),(0x1e8f5,18,24),(0x1c5f9,18,25),(13705,18,40),(0x1bfb5,18,46),(82833,18,47),(19615,18,54),(0x96153,23,47),(0x719a2,24,35),(50754,24,44),(0x785ea,24,47),(0x4281a,24,54),(0x1b1cb,24,55),(54342,25,32),(0x96e01,25,45),(0xf726b,25,48),(94700,26,45),(0x3d5d8,26,48),(0x583ac,27,47),(19261,28,47),(63421,29,35),(5650,29,38),(5492,29,40),(0x6f84b,29,46),(0xa1a12,29,48),(8562,29,55),(27256,31,47),(0x205af,31,48),(79000,32,50),(67763,32,52),(25812,33,55),(6003,34,38),(0x29e40d,34,46),(0xa8ab6,34,48),(40132,35,38),(0x1cbf8e,35,46),(0x3db5fd,36,46),(0xc7ce1,36,48),(2427,40,47),(0x1a5732,44,46),(0xd3702,44,47),(0x22464c,44,48),(0x8b8ab,44,55),(0x14aa49,45,52),(0x348a5,46,47),(0x3a26c,46,52),(0x6e6e6,46,56),(0x551c5,47,54),(0xba1d7,47,55),(0xa2d3d,48,52),(0x12e9ea,48,56),(0x1ac52,50,53),(0x13e469,53,55),(0x507e8,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(189,![40,-22,37,-22,34,-6,-34,-27,14,-34,2,-4,15]),(1881,![10,-40,-26,3,-2,-9,-1,24,39,4,18,-24,-15]),(4,![30,-13,16,10,17,-8,-19,-22,-2,-40,17,-19,31]),(1824,![14,12,-13,-4,-28,-21,13,-2,8,18,-17,-15,40]),(1473,![27,-33,13,2,23,5,-29,4,17,-40,20,-27,-8]),(51941,![1,3,4,1,2,-2,-1,0,-2,-3,-1,4,0]),(607,![3,-6,-25,-11,33,-1,10,-17,10,10,17,29,-40])]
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
theorem conclusion : AffineWireTree.Solves t11135 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11135

namespace W113Vega13.C00.N11136
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11136.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x6eb2a,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x2dc11,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013902]⟩,⟨2,11796,0x1001210111001,[.raw 2 0x1f7757d 21 0x532052f052c0a22021f021d041802170f11012d02]⟩,⟨2,16784,0x1021010111001,[.raw 2 0x1f7757d 32 0x7d39323601e1354b3002932c1528042602de23141c01a01a140d04f117012d02]⟩,⟨2,19261,0x110210001110,[.raw 2 0x35f7f57 6 0x13402013102]⟩,⟨2,5671,0x1021010001011,[.raw 2 0x1f77f75 33 0x12c02029335193201e12e192d012a09266e200a1d141946130a1101960b04a619]⟩,⟨2,0x2caf4,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013901350133020b08]⟩,⟨2,0x1c6f7,0x1021010000110,[.raw 2 0x1f77fd7 21 0x1300214390f3201281e231e220a21061e061c3c11]⟩,⟨2,6162,0x120100111100,[.raw 2 0x37df55f 12 0x13901350133020b08012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11136.length) := [(28879,0,0),(57289,0,1),(57528,0,2),(57439,0,3),(57436,0,4),(57129,0,5),(57372,0,6),(57098,0,7),(57470,0,8),(57021,0,9),(57218,0,10),(56877,0,11),(58018,0,12),(0x85199,0,47),(29148,1,1),(57628,1,2),(57389,1,3),(57543,1,4),(57236,1,5),(57911,1,6),(56965,1,7),(56820,1,8),(57504,1,9),(56970,1,10),(58595,1,11),(57387,1,12),(29052,2,2),(57514,2,3),(58273,2,4),(57222,2,5),(56829,2,6),(57129,2,7),(57139,2,8),(56859,2,9),(57257,2,10),(57338,2,11),(57337,2,12),(28732,3,3),(57418,3,4),(57284,3,5),(57410,3,6),(57250,3,7),(57354,3,8),(57236,3,9),(57279,3,10),(57320,3,11),(57636,3,12),(0x54623,3,35),(29276,4,4),(57321,4,5),(56286,4,6),(57380,4,7),(57205,4,8),(56769,4,9),(57493,4,10),(57062,4,11),(56830,4,12),(0x3e5c66,4,35),(0x139523,4,46),(28796,5,5),(57245,5,6),(57694,5,7),(57470,5,8),(57614,5,9),(57617,5,10),(57424,5,11),(56868,5,12),(29345,6,6),(57094,6,7),(57119,6,8),(57833,6,9),(56991,6,10),(58344,6,11),(57990,6,12),(28908,7,7),(57626,7,8),(57671,7,9),(57737,7,10),(57158,7,11),(56832,7,12),(28887,8,8),(57353,8,9),(57615,8,10),(56650,8,11),(57380,8,12),(28988,9,9),(57465,9,10),(57898,9,11),(57045,9,12),(0xb286d,9,25),(0x26bcf4,9,50),(28859,10,10),(57049,10,11),(56853,10,12),(29698,11,11),(56874,11,12),(0x143a3e,11,51),(0x1e682a,11,54),(29526,12,12),(0x1ae7d,17,25),(0x3ffbd,17,44),(0x27339,17,54),(0x106d21,17,56),(5011,18,25),(15481,18,40),(0x8a767,18,47),(0x1bc32,23,47),(0x27f1a,24,34),(12784,24,35),(0xa3e8c,24,44),(0x13663b,24,47),(0x38944,24,53),(29926,24,54),(0x6f9cc,24,55),(390,25,29),(0x1b979,25,35),(0x54d81,25,45),(0x21950,25,47),(0x67496,25,48),(0x3bd40,25,57),(0x50c8a,26,35),(0xdfb4d,26,45),(5710,26,46),(0x23cc0,26,48),(0x262d6,26,55),(0x5193f,27,47),(0x20933,29,35),(2151,29,38),(0x128275,29,48),(6073,29,50),(0x187fe,29,55),(0x1f63a,30,57),(49397,31,47),(55188,32,57),(0x304651,34,46),(0x7c982,34,48),(0x2cf484,35,35),(0x1e2456,35,52),(0x1ca87e,35,57),(0x265f18,36,46),(0x16d72e,36,48),(0x138cd0,36,57),(7541,38,44),(0x2a8e9b,44,46),(0xb9aab,44,47),(0x1ea9f7,44,48),(0x9cbbf,44,55),(0x82335,45,51),(0xd953b,45,52),(0x102c22,45,56),(0x11dc1c,46,47),(0xa062e,46,50),(6227,46,51),(0x873fa,46,53),(0x1cd553,46,56),(0x1015fb,47,54),(35638,47,55),(0xa8ee3,48,50),(0x2533e4,48,51),(0xe2959,48,56),(0x5d5da,50,53),(0x87aed,52,57),(0x17710c,53,55),(0x56a3b,53,57),(9886,55,56),(0xe3061,56,57),(0xe3ced,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(18810,![1,3,4,1,4,-2,-1,-3,-2,-3,-2,1,2]),(677,![14,30,40,9,36,-18,-11,-26,-22,-29,-19,11,19]),(95595,![2,-1,-1,0,-2,-1,1,-1,1,-1,-1,-2,4]),(692,![17,-10,-8,5,-18,-10,14,-10,7,-7,-9,-22,40]),(61950,![1,-2,1,0,2,0,-3,1,1,-1,1,-4,-1]),(2995,![6,-23,10,0,21,2,-34,8,13,-14,11,-40,-6])]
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
theorem conclusion : AffineWireTree.Solves t11136 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11136

namespace W113Vega13.C00.N11139
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11139.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x191e9,0x1001010111201,[.raw 2 0x1f7757d 12 0x13a01380134020008012d02]⟩,⟨2,0x41657,0x110102000110,[.raw 2 0x35dffd7 8 0x12d020138020704]⟩,⟨2,63431,0x110101000210,[.raw 2 0x35ddff7 12 0x12d02013a01380134020008]⟩,⟨2,0x310c6,0x1001010111200,[.raw 2 0x1f7757f 12 0x13a0138013406012d020004]⟩,⟨2,0x2572d,0x1100210101100,[.raw 2 0x17f775f 27 0x13702053905380a3505330a2d0a2c02210a1d0219021804171917]⟩,⟨2,10311,0x1100110201100,[.raw 2 0x17d7f5f 27 0x1370205390a380a350533052c14230220021e0a1d041902161917]⟩,⟨2,90959,0x1021011000011,[.raw 2 0x1f75ff5 14 0x12b02013801350134012f012d0a]⟩,⟨2,47136,0x1021010001011,[.raw 2 0x1f77f75 37 0x12c0204bf3a01af3501af3202de2e01af2d102a0929142104d820018c1d4613460f0d8b19]⟩,⟨2,63121,0x2011010001011,[.raw 2 0x3d77f75 19 0x12c02013a013801370132012f032d0204020f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11139.length) := [(6689,0,0),(13647,0,1),(13366,0,2),(13817,0,3),(14060,0,4),(13917,0,5),(14021,0,6),(13286,0,7),(13113,0,8),(13498,0,9),(14326,0,10),(13141,0,11),(13274,0,12),(6838,1,1),(13651,1,2),(13634,1,3),(13709,1,4),(13687,1,5),(13688,1,6),(13589,1,7),(13567,1,8),(13619,1,9),(13741,1,10),(13594,1,11),(13599,1,12),(6855,2,2),(13889,2,3),(13558,2,4),(13613,2,5),(13709,2,6),(13812,2,7),(13681,2,8),(13678,2,9),(13546,2,10),(13887,2,11),(13776,2,12),(6784,3,3),(13307,3,4),(13401,3,5),(13340,3,6),(14025,3,7),(14143,3,8),(13759,3,9),(13065,3,10),(14176,3,11),(14041,3,12),(0x27ada6,3,50),(0x212230,3,52),(0x182296,3,53),(6957,4,4),(13802,4,5),(13595,4,6),(13256,4,7),(13470,4,8),(13590,4,9),(13976,4,10),(13135,4,11),(13402,4,12),(6878,5,5),(13620,5,6),(13417,5,7),(13574,5,8),(13622,5,9),(13837,5,10),(13349,5,11),(13475,5,12),(6752,6,6),(13607,6,7),(13826,6,8),(13643,6,9),(13571,6,10),(13611,6,11),(13635,6,12),(7117,7,7),(14043,7,8),(13833,7,9),(13084,7,10),(14421,7,11),(14104,7,12),(12315,7,44),(6844,8,8),(13717,8,9),(13469,8,10),(14092,8,11),(13915,8,12),(6849,9,9),(13514,9,10),(13841,9,11),(13779,9,12),(89617,9,13),(0x14b6d9,9,29),(0x32d9d7,9,50),(0x21f039,9,58),(7055,10,10),(12931,10,11),(13204,10,12),(7322,11,11),(14281,11,12),(0x9ec6e1,11,34),(7019,12,12),(0x1fa8a,12,52),(0x88e63,13,56),(0x47ab2,15,44),(23625,15,52),(0x632fd,18,53),(0xab5c9,23,35),(0x61669,23,44),(98773,23,55),(0x7e4a7,24,35),(0x27c79,24,44),(0x4d4d1,24,53),(78883,24,55),(0x12946b,25,35),(0x3bc35,25,53),(0x94499,25,56),(70630,26,44),(24377,26,53),(51727,28,50),(65523,29,35),(0x2648e,29,56),(0x10bae1,29,57),(0x1a189,29,58),(0x4414b,31,44),(30382,31,53),(0x4c7b6,31,55),(0x93a0b,32,52),(0x4498d,33,55),(0x1e6a6f,34,46),(0x12dd64,34,48),(0x304100,34,58),(0x49f4c4,35,45),(0x14fbf8,35,50),(0x92bc32,35,52),(0x78f100,35,56),(0x15115e,35,57),(0xddbd0,36,53),(11854,40,51),(21541,41,44),(12481,42,44),(0xa256d,43,55),(29569,44,44),(0x1012b0,44,47),(0x39309,44,54),(29386,44,55),(0x87a15,45,46),(0xb3f0e,45,54),(0x5f55f,45,55),(0x53601,45,57),(0x41b6b,46,48),(0x6af33,47,47),(13040,47,48),(0x9e80b,47,51),(0x50dec,47,53),(0x6cef9,47,58),(0x1a8e84,48,51),(0x43ec3,48,52),(0x98076,48,57),(0xb441c,49,55),(0x112af0,50,55),(0x73222,50,56),(32677,50,57),(39178,51,52),(1162,52,53),(0x153f17,52,56),(0xe96a1,53,55),(96976,54,54),(0xecfb7,54,57),(0x6fddd,55,56),(0x28146e,55,57),(48850,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(79852,![0,2,2,2,4,-2,-2,-4,-2,-2,-1,2,3]),(380,![40,3,11,-33,-9,-7,-23,-2,23,3,-19,1,4]),(4080,![21,3,-9,-21,21,13,3,-31,-18,-8,30,-40,-25])]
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
theorem conclusion : AffineWireTree.Solves t11139 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11139

namespace W113Vega13.C00.N11141
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11141
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11141.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1aec9eac65215d8,0x1001010100120,[.raw 2 0x1f777df 8 0x13b02013a020404]⟩,⟨2,0x174d21da99e8a48,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d02053a0536052f0a22021d041804170f0f]⟩,⟨2,0x49dae96ae39ee70,0x110102000110,[.raw 2 0x35dffd7 8 0x12d020138020704]⟩,⟨2,0x9d41ecc3804634,0x1001210110100,[.raw 2 0x1f775df 17 0x5370535021d02190418020e0a0d013a02]⟩,⟨2,0x6ab986df8364d8,0x1021010111001,[.raw 2 0x1f7757d 39 0x1c83901c83808813503902f09c92c4328082603902301aa2003a41a5a1601aa0d11e319012d02]⟩,⟨2,0x28773850bd3ede4,0x1001010200110,[.raw 2 0x1f77fd7 29 0x13b021e3a0a390f320a2f052e02283c220c211220061c021a06195a19]⟩,⟨2,0xc6b9b4ea83ae84,0x1021010001011,[.raw 2 0x1f77f75 33 0x12c02029335193201e12e192d012a072902266e200a1d1419501101960b04a619]⟩,⟨2,0x2bfde8b94c1ca14,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b020135020b020306]⟩,⟨2,0x114400ba7acc590,0x1100210101100,[.raw 2 0x17f775f 27 0x137020f3a0a390a380a350a3002210e1d04190618021702142317]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11141.length) := [(0x72a266a241f5190,9,29),(0x33dda8d3d9694a8,9,40),(0x341a263c511145fc,9,50),(0x1cc8e8b33c82ec78,11,26),(0x16f2e46fc915438,11,33),(0x271328f11dc26ac,13,48),(0x2e2abb6b6f2a69a,13,57),(0x1147c85f0d3a618,14,29),(0x741eca60c5b632c,16,47),(0xb6992c5e1dce5c,16,48),(0x113230941f62828,17,35),(0x5d0d1abb5679c84,17,52),(0x8a586135fdee0f8,17,54),(0x3e830f290abd610,20,47),(0x6c6b86c5bc245f0,24,35),(0x4b76f679832cde8,24,44),(0x5aa2ffc910e6a10,24,52),(0x49f709659ab6040,24,53),(0x508975d604b0a5c,24,54),(0x8b8bdbf9efd8298,25,47),(0xb7f3f5a5fcc1e50,25,48),(0xf73a29b24c0f280,25,56),(0x6161019ecc9b62a,25,57),(0x6193a11434791d8,26,45),(0x615855dd8eae3f0,26,48),(0x5d418616270d2c,26,52),(0xa600982c07b5c8,27,53),(0x3d1505bf1daa418,27,55),(0x1adeeb3dd2e0764,27,59),(0x658a56b7d0684,28,40),(0x1748fa59861b28,29,45),(0x54cbd34c577023c,29,46),(0x3c24651b6a051cc,29,47),(0x315edd2d1ca90f4,29,48),(0x45837e1340ce0,29,56),(0xce444ef6a6ec730,32,35),(0x6941123f9345274,32,52),(0x320d987c04b900c,32,54),(0x3c844a58705700c,32,59),(0x4a02e3311bb3c0,33,35),(0x674a086eafc6d4,33,45),(0x249ece0fe44c0b0,33,53),(0x287edd626795b20,33,54),(0x2674eb4f25524dba,34,57),(0x388db0d438aa11c,35,45),(0xac0062956553688,36,56),(0x129834ad12940e,38,59),(0x109c8509a70f68,39,59),(0x537bb2fcdb82e,40,40),(0x3ba4c9e36acc86,40,53),(0xc7bc74f4b59c10,40,55),(0x20df2e7cec12ac,40,57),(0x2aaf031ec262b6,41,57),(0xf321ea2c13326e2,44,48),(0x2c3cd084c1dafc8,44,55),(0x6054e6b72af62d9,44,57),(0x13406058fbb61a0e,45,45),(0x1269eae3d904dd36,46,52),(0x40c2e692ae922c2,46,53),(0xbeaadd766e1d084,46,54),(0xb64b6c49b7232ac,46,58),(0x6c82f1c9efee102,46,59),(0x63afed5cc1654e,47,50),(0x9e83410dd80c064,47,54),(0x3f67c6b3eb614ce,47,58),(0x1d4f2c578c63642,48,52),(0x26e7fd297d3e6112,48,58),(0x1791e67088f89228,48,59),(0x81e5bb11b6e4418,50,53),(0xde1f2cccffc35cc,50,55),(0x18f372fab6a6ae2,51,59),(0x6fea1556bf907f6,52,56),(0x31ec29ed877320a,52,57),(0x236d5646b77b842,52,59),(0x2ffca13687041ec,53,53),(0x40c1a12a31923a2,53,54),(0x118eb35c7626d335,53,57),(0xf866bc51f662cb4,54,54),(0xab86dff18915a4e,54,55),(0x691b7aeb96e5b24,55,57),(0x15d97db7f804c744,56,58),(0x15ac7aed12dad1f8,57,58),(0x1236df650fa9c5b2,59,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t11141 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11141

namespace W113Vega13.C00.N11142
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11142
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11142.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1ff60,0x110201000110,[.raw 2 0x35fdfd7 19 0x12d02053a0536052f0a22021d041804170f0f]⟩,⟨2,0x36539,0x110102000110,[.raw 2 0x35dffd7 8 0x12d020138020704]⟩,⟨2,0x40b7e,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013b02]⟩,⟨2,84895,0x1001210111001,[.raw 2 0x1f7757d 19 0x53a0536052f0a22021d041804170f0f012d02]⟩,⟨2,28860,0x1021010111001,[.raw 2 0x1f7757d 39 0x1c83901c83808813503902f09c92c4328082603902301aa2003a41a5a1601aa0d11e319012d02]⟩,⟨2,10636,0x1021010001011,[.raw 2 0x1f77f75 33 0x12c02029335193201e12e192d012a072902266e200a1d1419501101960b04a619]⟩,⟨2,82326,0x1100210101100,[.raw 2 0x17f775f 27 0x137020f3a0a390a380a350a3002210e1d04190618021702142317]⟩,⟨2,10734,0x2011010000110,[.raw 2 0x3d77fd7 17 0x13002013b013801370132020b0201020d]⟩,⟨2,0x280be,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b020135020b020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11142.length) := [(20073,0,0),(40305,0,1),(39900,0,2),(41259,0,3),(40031,0,4),(40201,0,5),(41055,0,6),(40772,0,7),(40199,0,8),(40201,0,9),(40997,0,10),(40448,0,11),(40785,0,12),(0x1a85f,0,47),(20496,1,1),(40577,1,2),(40658,1,3),(41182,1,4),(40396,1,5),(40440,1,6),(40419,1,7),(40376,1,8),(40748,1,9),(40292,1,10),(40563,1,11),(39988,1,12),(19848,2,2),(41763,2,3),(40348,2,4),(40026,2,5),(41175,2,6),(40818,2,7),(39971,2,8),(40253,2,9),(41051,2,10),(40464,2,11),(40545,2,12),(19795,3,3),(41017,3,4),(40765,3,5),(39450,3,6),(39829,3,7),(40806,3,8),(40092,3,9),(39776,3,10),(40503,3,11),(40858,3,12),(20548,4,4),(40251,4,5),(40602,4,6),(40600,4,7),(40156,4,8),(40796,4,9),(40418,4,10),(40503,4,11),(39953,4,12),(0x6960a,4,53),(0x4aae4,4,57),(20237,5,5),(40843,5,6),(40771,5,7),(40410,5,8),(40691,5,9),(40729,5,10),(40478,5,11),(40368,5,12),(19956,6,6),(40171,6,7),(40911,6,8),(40636,6,9),(40030,6,10),(40521,6,11),(40496,6,12),(20186,7,7),(40794,7,8),(40767,7,9),(40225,7,10),(40522,7,11),(40369,7,12),(20207,8,8),(40641,8,9),(40803,8,10),(40488,8,11),(40387,8,12),(20732,9,9),(40330,9,10),(40547,9,11),(39592,9,12),(0x1680ce,9,25),(0x66e35,9,29),(55343,9,40),(0x253885,9,50),(20120,10,10),(40495,10,11),(40778,10,12),(20251,11,11),(40405,11,12),(0x36383e,11,54),(20741,12,12),(49549,13,53),(0x5c358,13,55),(54809,17,53),(0x2c09a,18,55),(0x5b4b2,19,47),(0x1dfcc,19,48),(0x8e975,23,47),(68365,24,29),(0x118238,24,34),(0xe8c2d,24,35),(0x64c76,24,44),(0x81539,24,53),(0xdaa03,24,55),(0x21319,25,47),(0xc568f,25,48),(0x237ea,25,53),(0x67944,25,55),(0x118fa5,25,56),(11346,25,59),(0xde5ee,26,45),(0x4f575,26,47),(0x6f4c6,26,48),(0x5c1bd,27,48),(0x1610c7,29,35),(0x240bb,29,47),(0x78cb0,29,48),(0x39f40,29,55),(22127,29,57),(0x7d593,31,47),(0x9719d,32,35),(0xa747c,32,55),(0x2d597,34,47),(0x237720,34,48),(0xaf679,34,55),(0x1e4df3,34,57),(0x55d735,35,35),(59384,35,51),(0x6c659,35,52),(47290,38,44),(21336,40,56),(30558,40,59),(515,41,47),(0x3cb93,44,47),(0xc2e89,44,48),(0x13d2bb,44,55),(0x7bd8f,44,56),(0xc51af,44,57),(0xd9543,45,45),(0x2dbaa,45,51),(0x23de12,46,52),(0xb3ae7,46,53),(0x94fc7,47,47),(0xeaa3a,47,54),(0x75955,47,58),(0x11446a,48,51),(0xf62cd,48,52),(99960,48,54),(77799,48,58),(44526,50,53),(0x22955d,50,57),(0x4131e,50,59),(0x1cf3d7,52,56),(0x1422c6,52,57),(0x7c95c,53,54),(0x968a3,53,55),(417,53,57),(0x230219,53,59),(0x6e344,54,54),(0x175afd,54,56),(0xad54a,55,55),(0x590da,56,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(828,![5,-36,-23,-35,-40,21,16,16,22,29,10,0,-6]),(452,![25,-1,34,-40,11,14,-29,-17,16,0,-22,1,4]),(622,![15,-22,5,8,-24,-3,-2,-7,-1,-36,10,-3,40])]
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
theorem conclusion : AffineWireTree.Solves t11142 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11142

namespace W113Vega13.C00.N11143
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11143.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x837ad3a80e5811b3529dda,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0xa760439bad34f146273674,0x110102000110,[.raw 2 0x35dffd7 8 0x12d020138020704]⟩,⟨2,0x434aa036315583c09e1ad0,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013902]⟩,⟨2,0xec04dcedcae93ca2ae8240,0x2010010000111,[.raw 2 0x3df7fd5 8 0x136020139020604]⟩,⟨2,0x18f754fd6300ffb93682aa,0x110210001110,[.raw 2 0x35f7f57 6 0x13402013102]⟩,⟨2,0x3806fa9f9deeb7177c8fea,0x110110001120,[.raw 2 0x35d7f5f 21 0x1340205390f3805360f2d0a22021d021a06191411]⟩,⟨2,0x34a0f9e06e0f8a7dd2360e,0x1021010111001,[.raw 2 0x1f7757d 37 0x1c83806eb3501c82f01c82e08b32c392808260390236e2002fc1a1e166e0d0ea119012d02]⟩,⟨2,0x10044f037b282607fbb8d8,0x1100210101100,[.raw 2 0x17f775f 21 0x1370205380535052d052c021f041d021902180a11]⟩,⟨2,0x3a69144a12fb7750b1c1f6,0x120100111100,[.raw 2 0x37df55f 12 0x13801350134020b08012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11143.length) := [(0x2b362907e5bf362f79ce66,0,40),(0x4ecd46ebf91017dff25d9c,13,26),(0xc19b6ce5f7c02b28f64760,13,35),(0x528967f3d475414a48f028,13,46),(0x1ff2f9b1d4d1a6b5d37c30,13,51),(0x334e06bd6679a43b0217c4,14,29),(0x1820e1832c381002e37010,14,44),(0xeddf33e2dc1b7f7ce598fe,14,52),(0xc9ba8f5f3f20b3e1081c28,14,57),(0x716363f20a2000fa3d56a8,15,53),(0x5225b4aa453d4e5479bd4,15,54),(0xd6397a3fe7f49ef34d678,16,35),(0x100ad4c3ab2174fa6a6349e,16,46),(0xf524c2868cd09f12022264,17,45),(0x1229f8507815b1a3dd9c3e8,17,57),(0x1087ce106659da426f4067e,18,57),(0x15296cc1b7435c730d8680,19,47),(0xb8a923ea39394831fd76c,19,48),(0x325a7e71c82b299f6f968e,21,44),(0xb53088302096ef38485846,21,52),(0xc203b6b5c1c60de8cc78d2,22,53),(0x3d69f008297b7f3351aa58,22,54),(0x42912b3a1252f7fe5e074,23,24),(0x444f04bdc1276799ca5398,23,47),(0x16a842556a927cc4d70d50,24,27),(0x26a0cb57cbcd7471e6a100,24,29),(0x151c538600002fed2029da,24,40),(0xb43d2a1a8dc5d64a4a1afa,24,55),(0x3dd6631e9780bfb80e5e4,25,28),(0x477f7fdbca966306a795a8,25,32),(0x2268d462879d589faa4798,25,35),(0x8a6e7b585669f98812c956,25,46),(0xfc27c056a759ca6680b70,25,47),(0x1fc1a9204b7f36e97c5f4f8,25,56),(0x3e8ec58b4a3c39fcd12930,26,32),(0x369781519713b61d3c33a44,26,35),(0x212b2dbf8caf1e1843ba4c,26,47),(0x228246a192ac0d59a5191d6,26,48),(0x2886f6ac12875d412f08cf0,26,52),(0x561bb78827e3ceae408668,26,53),(0x1e6feafdb54e0a6fb698e7c,26,57),(0x71b05c7482b5e5613df38,27,29),(0x18b3282dd44e254117267c,27,44),(0x5ab655160ac07ab8e8d36e,27,53),(0x6d0475d100fafe56ed2e30,28,47),(0x1e82be6c92f8d707ae0174,29,29),(0xadcb90c07cd9bdba2e3d4,29,33),(0xeee9bdc87daae3cf748692,29,46),(0x949fee07d6c46fa267ea08,29,47),(0x367c2e4c9f6213406629de,29,48),(0xc1e9cdfde3dd558d452e16,29,53),(0x13173abae0659c27c1b14a,29,54),(0xd4bd366a64c02dbed966a8,30,35),(0xfb96148b8eea653d34216,31,40),(0x5c688a0c9a0fae215f3bc2,31,44),(0x9f37dfd66c4b6203b0458,32,33),(0x122cf18c80b343e085086ca,32,52),(0x36f09b472b2f66c7084b74,33,33),(0x1c22fcb839fa93f6d2ef10c,33,35),(0x17a8301015aafd1b187b52,33,47),(0x10feac075c5d8c795823502,33,52),(0xa6680b3d07576e7deeb6f4,33,54),(0x629dfbc6f071c6486e6b60,33,57),(0x2312fa8fdf41cf1cc468d8,34,38),(0x15d73c0a49a4ef47291627,38,52),(0xcbce29de1c5cc89241fc,38,54),(0x17246443261eb1b213793f,39,46),(0x3bad6dba53946d2e1c180a,40,44),(0xc496b4936eca3b80b7226,40,50),(0x139c5ffe21942fe8b00cbb,40,53),(0x2502dc257168031af23c4,40,56),(0x2c2a04fb7753b0677520c0,41,46),(0x4c902349a08a2bc7f9a3a,41,47),(0x235767a0bb828925d4115,41,53),(0x1e1d949dbc39d0eed4356b,41,56),(0xf7ef940b692030533e7b7,42,48),(0x7706beb3ff7a638ec5b10,42,53),(0x2931c27901e4249a3e6b656,44,46),(0xea8e861e0334708920c98a,46,57),(0x25f1d56ab8d5eb3ce3c1a29,47,50),(0x196644af35d914df904ebfe,48,54),(0x12f8861a2384374c26efeb4,53,53),(0x40079ea51f599a8d5a7171,53,54)]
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
theorem conclusion : AffineWireTree.Solves t11143 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11143

namespace W113Vega13.C00.N11146
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11146.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4a8f2369b28713afc0e98724,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x18dc8d145eb2f030d29bcbde,0x1001010111021,[.raw 2 0x1f7757d 14 0x137013401330132012f0a012d02]⟩,⟨2,0xc1d3a6ed77ecf8ea4a3c32c,0x11011000211,[.raw 2 0x3d75ff5 8 0x138020904013902]⟩,⟨2,0x538e60d5802c6ed0ce73148c,0x10011000211,[.raw 2 0x3df5ff5 8 0x138020139020904]⟩,⟨2,0x1e891da75bcfeafe01bb42e8,0x1100100121100,[.raw 2 0x17df75f 8 0x139020137020704]⟩,⟨2,0x5248eb1cdd5181c30cd8b0b2,0x1001010101120,[.raw 2 0x1f7775f 12 0x13302013701340132020b08]⟩,⟨2,0x552cc4c67a585aeddc5d1934,0x2100100111100,[.raw 2 0x37df55f 6 0x13902012b02]⟩,⟨2,0xf7f79b128e8a68729d09a18,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013902]⟩,⟨2,0x282bdee953d15a0e31bb2b20,0x110210001110,[.raw 2 0x35f7f57 6 0x13402013102]⟩,⟨2,0x1c89f5e5727258a66eddf562,0x110110001120,[.raw 2 0x35d7f5f 25 0x1340205390f3705360a330532052d0a230419021304121915]⟩,⟨2,0x1d8386cd6671cbc5bae3d654,0x1001001110021,[.raw 2 0x1f7d5fd 25 0x5390f3705360a330532052d0a230419021304121915013402]⟩,⟨2,0xed6bad6bc456e61dee3e19a,0x1001201110001,[.raw 2 0x1f7d5fd 6 0x13102013402]⟩,⟨2,0x9e907e03997f50802e14f8c,0x110101010021,[.raw 2 0x35dddfd 12 0x13701340132020b08013302]⟩,⟨2,0x2af93ee307608c2cca42b75c,0x11011020011,[.raw 2 0x3d75ff5 8 0x137020704013902]⟩,⟨2,0xa8e7bb145870e80f0108382,0x1021010000110,[.raw 2 0x1f77fd7 23 0x1300205340a32052f052c0a230420021f021d021c0f13]⟩,⟨2,0x4847c5ac901b70570d98620,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b020135020b020306]⟩,⟨2,0x24fcb638f997d43a1dd2c26,0x10101010021,[.raw 2 0x3ddddfd 12 0x13701340132060133020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11146.length) := [(0x2d66aaeac504802abb52e92e,3,40),(0x863320232d8cad42c94b0f58,13,44),(0x494740f189bdec7f8660d52c,13,55),(0x84804ab4d37fa1c0cce69106,14,50),(0x234fb3620793e82bed59e6d6,15,44),(0x4db69b42f0c169febc29fa7c,16,35),(0xbe29ead30c0eef96e6d8544,16,47),(0x21078cfe2fad6bc968da577c,16,55),(0x529d58520c95e41a225d74b2,17,45),(0x2326991d02e3ea8155be880c,18,24),(0x68d881c6eacb61e9aaf02b8,18,40),(0x18ec8ab6943b18b52a65a870,19,47),(0xab549ebed56fce5e4c7d9dd2,19,48),(0x1727bdd44ba3627a28a4942a,21,44),(0xaf3d7daf8f36e66ce692a92c,22,35),(0x65044812c019ce5366a63616,22,44),(0x2a3c2c4b1fab402e1581cd2,22,54),(0xc554d9cb3e50d94a0306b754,22,56),(0x298527e1a83fa91ed1cce46,23,53),(0x7043f167ec6858e5423dcb0,24,24),(0x2ca72302bb7503ffaa39b3400,24,34),(0x32686eae5b03207383fd7c2,24,39),(0xd0aa21e9ddfe7f515b6d3c4,24,40),(0x2f4dbf4e45d3a34805e98010,25,32),(0x86f1f443261ad82804172b04,25,35),(0x3cf2a367a4f48f9475b42bf8,25,44),(0x302c84bd10284505ddeb5e16,25,48),(0x20f7335c3f2128928d25455e,25,53),(0x15a30aa60e734140da1f88b88,25,55),(0x44b642fa7c5f4b1618b513a4,25,56),(0x704470566dd3c5d7f1e60860,26,35),(0x1ffb14bd922cfe419c307a4a,26,52),(0x3cb6ab0a1752bb92235150b2,26,54),(0x667b12f235212314e2d930bc,27,34),(0x94f0652e8f0331d4830df6d0,27,52),(0xb96aaf4ce14752fd1e208430,28,50),(0x2709b432d49227c451f301cc,29,29),(0x11bae94406e25e85db2619960,29,45),(0xaa18bc8edb057f066e50827c,29,46),(0x7e938ea45da42539a7791498,29,47),(0x6d343f1cd53ec80c2c4e8f88,30,44),(0x37c288fc1b77f8b90cafc64,30,55),(0xa00305d7a20bfe1626d73c46,30,56),(0x25456b4cf32b01b089587eac,32,32),(0x601e9a5584372cd3315be234,32,44),(0x1f9e7cd5fd48e48cfd0a61c4,32,50),(0xb2c1d417a6791a60fbe40754,33,35),(0xaaac8fae4948b1cf2c179e2,33,45),(0x6eb1c29784b1b9647f2411c2,33,52),(0x695e753d48da3fd61f89d3f2,33,54),(0x1d509836bd9ebfc9e311f926,34,38),(0x3734746f523b75d2f0067654,35,39),(0x3b33565efccc8bf83a7cdac,35,41),(0x158a62725d21ed9830ecdb7e,38,44),(0x4fd78c7a2d3cab0a5b06cc7,38,45),(0x5d14f1405b6ba454f887413,38,50),(0x1527970348f93b82719fd8bc,38,52),(0xae2e8a5c9ef0abda716b5e4,39,51),(0x8618ee855724b95a468b00e,39,55),(0x382ad73f203829d43763e1e,40,44),(0x5ce00898e2d794153a7fa7c,40,53),(0x1c866390daec0134f443d3b0,40,55),(0x1c04afbe0e268f25a1ec506d,40,56),(0x959e69c8b95c9314f470454,41,47),(0x88af7bfb3bb5459a7c7f4ed,41,53),(0x27eda7fa9859859191ef4d2,42,53),(0x1d31efac055d56ab80c065dac,44,56),(0x135ced098b91afd0908e4eb6f,47,47),(0x730e07cf05e791fe0289cb55,47,52),(0x33a9e92fb3d6c163b921354,47,57),(0x126b11258effd21899e7675ee,50,56),(0x13552570f56af577b689eadbf,52,52),(0x854a8d3bb3a80d87d3f2d6b0,54,54),(0x75868604f81ffa97b5d050a2,56,56),(0x14043bdabcbdb795487508ae9,57,57)]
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
theorem conclusion : AffineWireTree.Solves t11146 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11146

namespace W113Vega13.C00.N11147
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11147.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x32e45b6f29b584e3a4,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0xa572a56e2665745696,0x110101000120,[.raw 2 0x35ddfdf 14 0x12d020137013401330132012f0a]⟩,⟨2,0xff8006a66c1770b90c,0x21011000011,[.raw 2 0x3f75ff5 12 0x139020135020c020b020308]⟩,⟨2,0x16d8f55067aac660,0x1021010111001,[.raw 2 0x1f7757d 37 0x2933701af3602de3501af2f048d2c2b28072602de23462001fa1a2816280f09e219012d02]⟩,⟨2,0x53a3e09f00983568f2,0x10101200110,[.raw 2 0x3dddfd7 31 0x1e390537193532332d323c2d052c142202210620061e041c0216461b012f02]⟩,⟨2,0x6e88d7b7e793fb9c10,0x110210001110,[.raw 2 0x35f7f57 6 0x13402013102]⟩,⟨2,0x2aa2ea6379d47a05d0,0x1021010110001,[.raw 2 0x1f775fd 39 0xf3901d23701d23603a9350f3201e13003b32f042a15280a230a225019281605ee1b012d020304]⟩,⟨2,0x5b4ba60cc5477c6ed6,0x1001010101120,[.raw 2 0x1f7775f 12 0x13302013701340132020b08]⟩,⟨2,0x1b431e25f2656fcd5a,0x10101010021,[.raw 2 0x3ddddfd 12 0x13701340132060133020b04]⟩,⟨2,0x1ae12163c5b0d50e70,0x1001010201110,[.raw 2 0x1f77f57 27 0x133020f390536053505341432052f0a220620021d021c280b1917]⟩,⟨2,0x19bf030c53747ceaa2,0x1021010000110,[.raw 2 0x1f77fd7 23 0x1300205340a32052f052c0a230420021f021d021c0f13]⟩,⟨2,0xda33d633e8b46c09c,0x1121010000110,[.raw 2 0x1777fd7 29 0x130020b0414390a3505341932052f052c0a2202210620021c32031e17]⟩,⟨2,0x249e6118e526e2390,0x2111010000110,[.raw 2 0x3577fd7 10 0x130020b040132020304]⟩,⟨2,0x2a3a1d1abdcf4a3a3e,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b020135020b020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11147.length) := [(0x5cc987af96c70b95724,3,32),(0x43c7e9fbe17881ba938,11,26),(0x65c3069e9d71f79ff4,11,33),(0x10d4fb60f4d865070e8,13,45),(0x1f80951a53e31c7204,14,18),(0x78087fa80b93e90d58,15,47),(0x1358570660d53d147a8,15,54),(0xb71149bd2ef5a4cbc8,16,35),(0x213947bd8929e88b24,16,47),(0x1897a254805c49f7298,16,54),(0x2f1d82dba9462e30336,17,50),(0x1ace466a8b7682b06e,18,40),(0x8c8a51a323269492,18,42),(0x4437738e03f5fb3eea,18,50),(0x2d3509081b556c8af52,18,57),(0xaa4e924a077a6e198a,19,47),(0x9762eaccc74565697c,21,45),(0x33e3b3c413e94352ba,22,45),(0x13703d7b9d20eb14fec,23,54),(0x4aded4ae1afbd40db0,24,27),(0x8487e0cc7171660778,24,29),(0x9bba6b09d73ac99f28,24,34),(0xed34b0f4c17255c3fe,24,47),(0x7f353fb9061b451888,24,52),(0x12168f77d18c75e8104,24,53),(0x1684e561d0b5d61a42a,24,57),(0xfdbf5bc3e1aeb053d4,25,32),(0x14005b48e26f401c0bc,25,35),(0x15854ca41ad1cfdcc20,25,44),(0x166141dcba4288f5dd2,25,48),(0x1f14ce267bff31f012,25,54),(0x1935a30b26c8d3bf710,25,55),(0x7062166d2770d1c7a0,26,35),(0x18f85c240cffecddb46,26,47),(0x9672ebdff90cd08952,26,54),(0x583462a101bbf0527e,27,57),(0x89475d0b5f83a60010,28,45),(0x13fa562e8f450349c18,29,45),(0x1ab235dfe1aa19d0462,29,46),(0x3e282605ad779893f4,29,48),(0x2b24dd423cb76a81f6,29,57),(0x30d003d594acd6f536,30,54),(0x23d5645e4ada7f73e,31,52),(0x22d59a60a57ca4ac08,31,54),(0x6bd9f5333c75ddd414,32,32),(0xfa6200b07abca5ee6c,32,35),(0x39ac6f888a39f5b3668,32,36),(0x940ea48b171a2b6d36,32,52),(0x1360ff049a09a52bdc,33,33),(0xccfd1eaf4d0179c2aa,33,45),(0x234f8e5ab331df7cb6c,33,54),(0x3e0d4274b08cdbe054,34,38),(0xe67b2e0355ae02a3e,34,40),(0x63389ac30165dbe1136,34,46),(0x42447434f310b62fd98,34,56),(0x2480f309aedfd7a9684,34,57),(0x11290904cbd08ea2b8a,35,51),(0x29745208da0448c3ef,38,44),(0x8da3ba90722acc399,38,45),(0x2ba03197f505ac9579,38,52),(0x218edec28c4aecc6b0,39,45),(0xbb933bac7638722c3,40,53),(0x1875fcb57d2f99fd03,41,45),(0x88c75250367ccbc23,41,47),(0x5ccf11e08f04657c8,41,54),(0x52040c0f5447abab0,42,57),(0x4857a3cba0d27637476,44,56),(0x2518e5d3a5d919a5313,46,53),(0x229b56a72851a69be2,47,50),(0x149ab23a8e0097d0fef,48,50),(0x125d865a98e5831075a,48,57),(0x2c7ebdac86e893417c2,50,53),(0x11e4d49c3e2b167cbf0,50,54),(0x31fa3f7afb10d8b2bcc,51,51),(0x11a381b71e986ac7cf9,52,56),(0x9b1ddd7a05ffcd4211,53,53),(0xc3187e9aaaf0325dee,55,55),(0x2727c74d66da5e9fa76,57,57)]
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
theorem conclusion : AffineWireTree.Solves t11147 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11147

namespace W113Vega13.C00.N11148
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11148
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11148.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xc6191693e7fbd3af6a48f2,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x8b9c30d9fcee0ab2908064,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x21f2dbda5630a57a4101dc6,0x110101000120,[.raw 2 0x35ddfdf 25 0x12d02053805370a340532052f052c0a22041a061914031915]⟩,⟨2,0x2b10fd1bcdf3af42c6b3780,0x2010010000111,[.raw 2 0x3df7fd5 8 0x136020138020604]⟩,⟨2,0xb554183f944848fb1681fe,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013802]⟩,⟨2,0x7cc2b6c457d73f04d5995e,0x1001010101120,[.raw 2 0x1f7775f 12 0x13302013701340132020b08]⟩,⟨2,0xbd706858dc12cb2b226abc,0x110210001110,[.raw 2 0x35f7f57 6 0x13402013102]⟩,⟨2,0x9ae682f01b6b053f7d69c2,0x1001100111020,[.raw 2 0x1f5f57f 14 0x13801370134013301320a012e02]⟩,⟨2,0x358fd249cf68f9747a1d9a,0x120100111100,[.raw 2 0x37df55f 10 0x135020b020306012b02]⟩,⟨2,0x71fb7a3799915ca6200786,0x1021011000011,[.raw 2 0x1f75ff5 10 0x12b020135020b020306]⟩,⟨2,0x1c9b117f1e2886758ad718,0x20100111100,[.raw 2 0x3fdf55f 10 0x135020304012b020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11148.length) := [(0xd2e8a7695b82fac8f54420,0,40),(0x63998c78f3c516e94d7e0,3,40),(0x163c2adc700fd976ca4ae90,13,26),(0x669fef35da46939f6f3e32,13,46),(0x2770a23e0e6f36de5beb44,13,54),(0x16bec84d0dbbd44613b2d04,13,55),(0x78e90e2802b3b22fccc74,14,29),(0x2ef3af6776abf7df678fff8,14,52),(0x14c307e10359fc2ed3e957c,14,56),(0x18424317483eeeb921d9c6,15,52),(0x168968ed8ac0e933621049e,15,53),(0x26b211daca720552a7d8d46,15,54),(0x4c61d5a85f510479e15438,15,55),(0x23eb06e50b1a86123af8744,17,25),(0xb6c2ec5bb057f5d241342a,17,50),(0x6aa9e8df68a13d0c2139624,17,56),(0x1dd3822bbeb976560c970,18,25),(0x3af382a99cde4f1cf7030,18,56),(0x2058ad84cd9907bb4b71bb8,21,44),(0x341f9291171215c0bf7a72,21,55),(0x1deb50fd47618b13b5ea2c8,22,35),(0x823a239b5be35e4863aeb4,22,52),(0x1a4093fe0063c65c6df77f2,22,53),(0x72fecc4be4ee31f3583efa,22,54),(0x1549f6b1efbf68b66f266a,23,40),(0x4812fd98b9743f15f1b5d0,24,24),(0xa560ab248a73d565f4b84,24,40),(0xf4454bdfc05e327a960132,24,52),(0xc4460b4d8c4bcdf234d6ee,24,53),(0x115770c4d5fd10bc0d9c9b4,25,32),(0xe54629fcb06a6da38ac540,25,35),(0x1de60eeb52516d161b47bcc,25,44),(0x497228dccd5f1536a44c6c,26,32),(0xdff6abc72007b12657804a8,26,35),(0xa382fc566f1bd0e4fa8a8e,26,47),(0x1aca25c56677847220a9bd6,26,48),(0x725812f4aa193e6a26ef920,26,52),(0x1ed2229ba203fcb73d5e830,26,54),(0xf22137cbee598891a3fe5c,26,55),(0x2a0fb0cf707f3f2f5700838,26,56),(0x88af26e34ef15265f2564,27,29),(0x2028a3023fe79e0b9da1980,27,48),(0x2754b9ef2717e125ecb35f4,27,53),(0x14f8504931dd0fcebbf778e,27,56),(0x5222d73535cc1a0c110c0,28,40),(0x16aaf1fa4d5d87b79c3641e,28,50),(0x7b43d41a9f2a07b71bc3cc,28,53),(0xc6a02673c96fdf02643f4,29,29),(0x206581ce0073abc6c75a3ce,29,46),(0x6b1065cfda82db6d438b70,29,53),(0xe8748c750dc604ef265c4c,29,54),(0x152472db2e43c00bcecb49c,30,35),(0xc9a8140da2067c8506c98,31,40),(0x2b60d2a64f6d110d333cec,31,48),(0x1284ad5107b5eb624b7dcb2,31,52),(0x7705eeadc9943f41b40a8,32,32),(0x643db43152ed7fa4df13bc,32,33),(0x481198aed5ea4c10e169894,32,52),(0x1b735c8cbb195b9795c9340,33,35),(0x3a70b3602a82d07aa4a737c,33,52),(0x35ebe8964b55c302c079fa,33,53),(0xfe06837de80be03cf6c752,33,54),(0x5c145f3606b0155fd94050,33,55),(0x305a974523bc568bb449b5a,33,56),(0x7953184cb878a707906a76,34,38),(0x189d7ff9a8a55bb97b6e4c,35,40),(0x666927288d8f6c2320be28,38,52),(0x91e0f97fcd16528e4db15,38,53),(0x509d28ad994368688f5aa9,39,46),(0x321fd8fdc0c97968438138,40,44),(0xe02a4f8bc163dc3c05c25,40,51),(0x2b492bec0dbd3073a8e67,40,55),(0xa4d046719a388227dfc23b,41,46),(0x1dd35fb14aaa90d261ee5f,41,55),(0x3019500b2d8e0aca10b7f3,42,45),(0x1e3177ff36d81a2c13cb5,42,48),(0x2531c3d37795e9dffcce15,42,52),(0x435fc790906ccb5cf2b415,42,56),(0x6f8a475b2fce47731b9b9f9,44,46),(0x34539635717f67b8df22062,48,54),(0x2e28bc1764f3543645ec4d5,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11148 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11148

namespace W113Vega13.C00.N11149
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11149
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11149.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x591db,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,62585,0x110012000111,[.raw 2 0x35f7fd5 12 0x12e02013601320130020308]⟩,⟨2,0x22a5b,0x1001210111001,[.raw 2 0x1f7757d 21 0x532052f052c0a22021f021d041802170f11012d02]⟩,⟨2,42238,0x110210001110,[.raw 2 0x35f7f57 6 0x13402013102]⟩,⟨2,85466,0x120100111100,[.raw 2 0x37df55f 12 0x135012f012d020308012b02]⟩,⟨2,5459,0x1010012000111,[.raw 2 0x1df7fd5 12 0x1320130012e020308013602]⟩,⟨2,0x2ed11,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020004013602]⟩,⟨2,35256,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b020135012f012d020308]⟩,⟨2,70300,0x20100111100,[.raw 2 0x3fdf55f 12 0x135020304012f012d012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11149.length) := [(272,0,0),(1825,0,1),(1288,0,2),(2134,0,3),(824,0,4),(1650,0,5),(1143,0,6),(1097,0,7),(1271,0,8),(950,0,9),(902,0,10),(900,0,11),(1193,0,12),(15182,0,40),(0x69ebc,0,46),(0x47fc2f,0,47),(0x5ed69e,0,48),(0x248231,0,50),(0x25c70c,0,53),(341,1,1),(1247,1,2),(881,1,3),(1111,1,4),(911,1,5),(1434,1,6),(2052,1,7),(1630,1,8),(1259,1,9),(1439,1,10),(1097,1,11),(844,1,12),(566,2,2),(1530,2,3),(1078,2,4),(1270,2,5),(1333,2,6),(1479,2,7),(1391,2,8),(1184,2,9),(1252,2,10),(1084,2,11),(919,2,12),(0x125da7,2,50),(0x478831,2,52),(48,3,3),(1690,3,4),(587,3,5),(1179,3,6),(1449,3,7),(1099,3,8),(1335,3,9),(1776,3,10),(1810,3,11),(1283,3,12),(0xaf328,3,13),(0x1c98d5,3,35),(0x7bdb39,3,36),(0x3834f,3,52),(444,4,4),(1654,4,5),(1379,4,6),(1483,4,7),(1561,4,8),(1246,4,9),(870,4,10),(792,4,11),(1265,4,12),(0x1ceec6,4,35),(0x20211c,4,45),(506,5,5),(1262,5,6),(1120,5,7),(1145,5,8),(1455,5,9),(1457,5,10),(1567,5,11),(1396,5,12),(562,6,6),(906,6,7),(1021,6,8),(1263,6,9),(1253,6,10),(1441,6,11),(1518,6,12),(265,7,7),(733,7,8),(951,7,9),(1447,7,10),(1701,7,11),(1270,7,12),(415,8,8),(1220,8,9),(1416,8,10),(1646,8,11),(1493,8,12),(677,9,9),(1044,9,10),(1198,9,11),(1513,9,12),(501,10,10),(918,10,11),(1137,10,12),(345,11,11),(1047,11,12),(0x963aa,11,46),(41265,11,54),(545,12,12),(21501,14,44),(69128,14,47),(41252,17,52),(0x3755b,18,44),(13837,18,47),(0x536d8,23,47),(0x13c09f,24,44),(0x119d59,24,47),(19436,24,48),(0x3a31c,24,50),(0xb3e2e,24,53),(0x1f8d6,25,32),(0x55790,25,35),(0x673f3,25,45),(0x3d375,26,35),(0x9e871,26,45),(0x63658,26,47),(23777,26,53),(0x1fbf2,27,47),(0x39c21,28,50),(0x6684d,29,44),(0x7c7cc,29,45),(21511,29,46),(0x51b8b,29,47),(0x27525,31,47),(0x10d35c,32,34),(0x4b524,32,44),(0x751d7,32,52),(0x819d5,33,35),(35324,33,44),(76943,33,46),(36301,33,52),(0x2f2c1,33,53),(0x1ef945,34,46),(0xe29e8,34,48),(56792,34,54),(0x177427,35,35),(0x1fe2ec,35,52),(0x804fb,35,54),(0x14481c,36,46),(0x36ef2,36,48),(57906,36,54),(14265,40,44),(0x13e174,44,44),(0x35f8fb,44,46),(0x3f8df,44,47),(0x72b7e,44,50),(0x28b83,44,53),(0x190c3f,45,52),(15992,45,54),(0x1bcc7,46,46),(0xde4b0,46,48),(0x40810,46,50),(0x75186,46,53),(0x3edf1,47,47),(0x32528,48,48),(0x19f549,48,51),(0xb87b3,48,53),(0x4181c,50,53),(0x445ac,50,54),(0x4d28e,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(274,![4,-36,-17,-15,-40,14,12,29,23,17,7,-5,-18]),(184,![40,17,26,-13,-2,-40,-12,38,-3,-31,36,16,-38]),(1141,![10,-31,-8,-2,-14,0,16,40,27,4,-5,-22,-17]),(1252,![8,3,-24,22,18,-2,11,-15,-3,9,14,1,-40]),(579,![36,-11,10,-40,18,-28,-3,8,-7,1,24,23,-5])]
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
theorem conclusion : AffineWireTree.Solves t11149 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11149

namespace W113Vega13.C00.N11155
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11155.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x3c09e,0x1001010201110,[.raw 2 0x1f77f57 23 0x133020a39053805350a320a240a220220021d061c1413]⟩,⟨2,0x72eb0,0x110102000110,[.raw 2 0x35dffd7 21 0x12d020a390a34052f052c0220021a06170a031411]⟩,⟨2,25576,0x1001210111001,[.raw 2 0x1f7757d 21 0x532052f052c0a22021f021d041802170f11012d02]⟩,⟨2,7731,0x110112001110,[.raw 2 0x35d7f57 27 0x6e3903276e2408211e1f081e161d1e18080d01dc0301cd15013402]⟩,⟨2,0x3d0d8,0x1021010001011,[.raw 2 0x1f77f75 31 0x12c025a380a3746350a320a305a2d032a0a22018420201d1e19201801ff19]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11155.length) := [(27060,0,0),(53513,0,1),(53970,0,2),(54452,0,3),(54262,0,4),(54127,0,5),(53807,0,6),(53997,0,7),(53897,0,8),(53853,0,9),(54425,0,10),(54304,0,11),(53988,0,12),(0x2f7fac,0,34),(27627,1,1),(54465,1,2),(53551,1,3),(53377,1,4),(54070,1,5),(54280,1,6),(54198,1,7),(53526,1,8),(54042,1,9),(53120,1,10),(53007,1,11),(53759,1,12),(0x81d3f,1,51),(0x2ada88,1,56),(0x31568c,1,57),(27616,2,2),(54076,2,3),(54088,2,4),(53536,2,5),(53287,2,6),(53512,2,7),(53842,2,8),(53467,2,9),(54414,2,10),(54449,2,11),(53749,2,12),(0x160647,2,34),(26640,3,3),(0x454d60,3,4),(53161,3,5),(53642,3,6),(53168,3,7),(55147,3,8),(54072,3,9),(54508,3,10),(55229,3,11),(54367,3,12),(0xa3582f,3,36),(0x117d00,3,48),(0x1ce22b,3,50),(27212,4,4),(53915,4,5),(53597,4,6),(53817,4,7),(54061,4,8),(53797,4,9),(54645,4,10),(54650,4,11),(54050,4,12),(26832,5,5),(54310,5,6),(53738,5,7),(54760,5,8),(54374,5,9),(53685,5,10),(54150,5,11),(54271,5,12),(27347,6,6),(54430,6,7),(54018,6,8),(54403,6,9),(53294,6,10),(53253,6,11),(54067,6,12),(26934,7,7),(54683,7,8),(54400,7,9),(53567,7,10),(53956,7,11),(54233,7,12),(26546,8,8),(53807,8,9),(54208,8,10),(53537,8,11),(53773,8,12),(27101,9,9),(53634,9,10),(53453,9,11),(53994,9,12),(27543,10,10),(55171,10,11),(54074,10,12),(27408,11,11),(53881,11,12),(26993,12,12),(0x159f3e,14,36),(0x4de79,14,44),(0x1e279,14,57),(53294,17,36),(0x548b1,17,57),(0xbc735,18,44),(46393,19,56),(0x2ab83,20,57),(0x31fcf,22,56),(0x5625a,23,56),(71933,23,57),(0x405ff,24,29),(0x142f3e,24,34),(0x285823,24,36),(0xab856,24,44),(0x2883e,24,45),(0x1dfc6,24,50),(0xbcea6,25,44),(0x39e26,25,52),(0x27264,25,56),(0xade56,26,45),(0x4aa15,26,48),(0x9def8,26,56),(0x5f9ef,26,57),(0x5b296,27,56),(61727,27,57),(0x89b12,28,36),(0x33eee,28,56),(59447,29,32),(0x643b6,29,34),(0x281b2,29,45),(0x6cb54,29,48),(0xdcb05,29,52),(0x517af,29,53),(0x65382,29,54),(0x778d2,29,55),(0x1c03f,29,57),(0x2e403,30,56),(0x8c2a9,31,36),(0x2ec55,31,44),(0xce532,31,45),(0x71863,31,48),(11247,31,56),(0x43b7a,32,34),(0x17d1d4,32,36),(0x7d5d5,32,54),(0x33383,32,55),(0x46617,33,34),(33796,33,53),(2387,33,57),(0x3786e2,34,45),(0xb0509,34,52),(0x1c2870,34,53),(0x38569,34,55),(0x2a731b,36,47),(0x491e1c,36,52),(0x3d3333,36,55),(2065,40,40),(16527,40,54),(0xfed26,44,44),(0xb9393,44,51),(0x3e9d9,44,54),(0x6ba43,44,57),(0x96c17,45,53),(0x8cc89,45,55),(0x14679b,48,51),(0x2f591,48,57),(0x2187b,50,51),(0x75d3e,50,54),(0x16be6f,51,52),(0x2d292,51,56),(61357,52,54),(0x9fc17,53,53),(0x8926b,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(69616,![1,-4,0,-1,-3,0,0,2,2,1,2,-1,-3]),(718,![13,-26,24,23,23,-11,-31,-17,0,-18,40,40,-1]),(3014,![7,7,-2,-40,0,-26,2,-23,37,10,-5,20,11])]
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
theorem conclusion : AffineWireTree.Solves t11155 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11155

namespace W113Vega13.C00.N11157
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11157.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xf7d43df4adbf44f8e94,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x729ec01a8bd1ff8df20,0x110102001110,[.raw 2 0x35dff57 10 0x12d0203040134020704]⟩,⟨2,0x40304d9a3be98c02f98,0x110101001210,[.raw 2 0x35ddf77 16 0x12d020304013a013901380137012d0a]⟩,⟨2,0x1d12e945c844014927bc,0x1001012110001,[.raw 2 0x1f775fd 10 0x134020704012d020304]⟩,⟨2,0x13594cff756694ed4c86,0x1001010110201,[.raw 2 0x1f775fd 16 0x13a013901380137012d0a012d020304]⟩,⟨2,0x7d78d511ac972dd086a,0x1002100111100,[.raw 2 0x1fdf55f 10 0x13a0139012d06013602]⟩,⟨2,0x279dc01f0d2098143be,0x2010101001110,[.raw 2 0x3dddf57 14 0x13a0132022d012c02030a013802]⟩,⟨2,0x1bad20247f50dfe3bf66,0x112011000011,[.raw 2 0x35f5ff5 10 0x13602013a0139012d06]⟩,⟨2,0x2058a278e4dc6a8d6d06,0x111021000011,[.raw 2 0x357dff5 8 0x13602013a022404]⟩,⟨2,0x4ad68c82bdf623acad8,0x111201000011,[.raw 2 0x357dff5 12 0x1390136012d06013a022404]⟩,⟨2,0xe72f9fe827df58acbcc,0x1000210111100,[.raw 2 0x1ff755f 12 0x13a02240401390136012d06]⟩,⟨2,0x11dc2163b74ed6d6038a,0x110112001110,[.raw 2 0x35d7f57 10 0x12d0207020306013402]⟩,⟨2,0x2927bb1ed32dc97d2bb4,0x1001010201110,[.raw 2 0x1f77f57 23 0x1330205380a3605350a320a240a220620021d021c1413]⟩,⟨2,0x39ebf9f935b6a5901ea,0x110110201110,[.raw 2 0x35d7f57 12 0x12d02220207020308013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11157.length) := [(0x3b58d5178d3629805f6c,11,33),(0x6a70b86d396f76d9394,13,18),(0xc31a02ace77eaf017b8,13,29),(0xf1accd71eff8b67c058,13,33),(0x11ba99f0bb60c88d83978,13,35),(0x1307d46dbd8ddd4af382,13,44),(0x40565439f8f588ec476c,13,45),(0x21c95a624bb0d4e1d840,13,47),(0x54e3ecb32526e1ab9c2,13,52),(0x37d94d1cf7020c74045c,13,57),(0x20dac1eb0443ac7de1b8,14,36),(0x3b57a7134e313912434,14,44),(0x243371024e2b1705504,14,45),(0x6f0a0d9cf25bad4d4bc,15,44),(0x3ff1d043378d6b6abe7a,15,53),(0x13b5335346a7ec4d11b8,16,35),(0x1159545e31e0c96cd02e,16,47),(0x301c610e7cce468f942a,16,53),(0x930bcc6dcc29fd15e7e,16,56),(0x618011681c9f3ac7f708,16,58),(0xda4c59b268188d02b68,18,32),(0x16f5383d35760795dd9c,18,33),(0xc721e72d5cbab15e710,18,47),(0x65e84ad17838200ce00,18,50),(0x3bc9d45daae8e007f6c4,18,52),(0x47d428cc3cdaeab74b4,19,33),(0x2c0027d087f30a215512,19,56),(0x793103df6652290c9d14,22,36),(0x36b8e93773035fe99f18,22,56),(0x1c6460d1047ccf0057d0,24,24),(0x707dbae1443a51e90cc8,24,34),(0x1b6e3254e03beab89bb2,24,44),(0x316a2dc745d53fa28434,24,50),(0x6151f1482a7d01bcd53c,24,55),(0x7ff7400ab04b664efb64,24,57),(0x7efe5cbdae102ae725c,25,29),(0x580e01ff766f23d211b0,25,34),(0xd16478c3bd8bab3aec3a,25,48),(0x2a79574a6a52595b09fe,25,51),(0x4bb61dad4a3fa7d05cd4,25,52),(0x10bf6b93bdaf0277c93a,25,57),(0x135d4dccef122fe5fbb2,26,44),(0x14748fa84b2076917894,26,53),(0x1a02614f15828b8e8326,27,54),(0x6436fe82af335c4c378,27,55),(0x584d0a1ec8d6d49588e0,28,36),(0x204b2574fd17ee057d06,29,45),(0x8f00eadc6fef69ad5d2,29,50),(0xb7ab8bafb87319cded6,29,52),(0x620c9bc7dd07dafde5e4,30,35),(0xb339b378796221b636c,31,34),(0x32caa4f5e103029db754,31,44),(0x2c3befcaaaf5a6aae31c,31,53),(0x17c3b4b546add189be90,32,32),(0x2cadc84da9c1afa47350,33,45),(0x26a3abc6d68a7ccee8ba,33,52),(0x79e30e42abc2c031ca72,33,53),(0xb164a48eb5dd660a9d6,34,38),(0x8ab6b2572be92b6abfe0,34,55),(0x2f0f7e3e4b3f1c89a8e,35,39),(0x1434599ad899010afaaa,36,38),(0xa4738bf4e6a7e9131fe,38,44),(0xc83b798b54a91e2cc8a,39,45),(0xc7b2266effba805513,39,54),(0x3c421f63564a954fd8,39,56),(0x6a625aaa83f7d9567b,40,40),(0x1fe6df961b427ef0a87,40,52),(0x9ff3b5250984f742479,40,55),(0x2318e88b8dd63bbb752,40,56),(0x654e6ae3baa14ea4f47,41,52),(0xd5646b1b78ba583d48,41,53),(0x3f9f0da966b3e1492c9,41,56),(0x10abf769b126946dec9,42,54),(0xd4beb6c9723a7a153e,42,55),(0xd582a1776a1bdb9df3,42,56),(0x4d8c3cced6e5909c1fda,44,46),(0x1aa3d57a776d218dc62e,53,53),(0x16d3c84693dbdaf2f038,55,57)]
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
theorem conclusion : AffineWireTree.Solves t11157 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11157

namespace W113Vega13.C00.N11158
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11158
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11158.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x560e4,0x110102000110,[.raw 2 0x35dffd7 10 0x12d0201340207020306]⟩,⟨2,0x239b7,0x1001012111001,[.raw 2 0x1f7757d 10 0x1340207020306012d02]⟩,⟨2,0x1b446,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013a02]⟩,⟨2,33968,0x110211000110,[.raw 2 0x35f5fd7 8 0x12d020704013902]⟩,⟨2,96066,0x1001010101120,[.raw 2 0x1f7775f 8 0x13302013a020404]⟩,⟨2,35377,0x1021010001011,[.raw 2 0x1f77f75 31 0x12c025a380a3746350a320a305a2d032a0a22018420201d1e19201801ff19]⟩,⟨2,0x284f4,0x1121010000011,[.raw 2 0x1777ff5 23 0x138012d012c06053705330532052c0620021d02180a0f]⟩,⟨2,59387,0x110110201110,[.raw 2 0x35d7f57 12 0x12d02220207020308013402]⟩,⟨2,76,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x13402012d02220207020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11158.length) := [(8633,0,0),(17375,0,1),(18680,0,2),(18548,0,3),(17537,0,4),(18235,0,5),(16610,0,6),(17927,0,7),(16810,0,8),(17312,0,9),(17980,0,10),(18222,0,11),(16597,0,12),(9009,1,1),(17293,1,2),(17519,1,3),(18072,1,4),(17362,1,5),(17923,1,6),(16962,1,7),(17027,1,8),(17697,1,9),(17501,1,10),(17441,1,11),(17902,1,12),(86758,1,32),(8902,2,2),(16894,2,3),(17581,2,4),(16689,2,5),(16614,2,6),(17879,2,7),(18475,2,8),(17169,2,9),(17454,2,10),(17432,2,11),(17041,2,12),(8026,3,3),(17539,3,4),(16149,3,5),(17626,3,6),(0x7ab29,3,7),(19032,3,8),(17416,3,9),(17006,3,10),(16770,3,11),(17937,3,12),(0x177d0e,3,34),(0x1224daf,3,36),(0x7d154a,3,47),(9263,4,4),(17003,4,5),(17643,4,6),(16704,4,7),(17069,4,8),(17632,4,9),(17597,4,10),(17507,4,11),(17754,4,12),(0xd0e76,4,32),(0x542c5,4,52),(8267,5,5),(17913,5,6),(17564,5,7),(19053,5,8),(17443,5,9),(17004,5,10),(16755,5,11),(18037,5,12),(9423,6,6),(16891,6,7),(16849,6,8),(18011,6,9),(17356,6,10),(17237,6,11),(18509,6,12),(9189,7,7),(18355,7,8),(17177,7,9),(17519,7,10),(17585,7,11),(16912,7,12),(0x3aea37,7,35),(22620,7,38),(0xa364d,7,51),(0xf4598,7,52),(8225,8,8),(17426,8,9),(18094,8,10),(18448,8,11),(16586,8,12),(8844,9,9),(17429,9,10),(17367,9,11),(17915,9,12),(8658,10,10),(17280,10,11),(17571,10,12),(8602,11,11),(17549,11,12),(0x361fe7,11,34),(0x1e5642,11,45),(0x164486,11,48),(0x52fa80,11,53),(9061,12,12),(0x2caac,13,35),(0x46ddc,13,44),(0x5e291,17,56),(59288,18,48),(0x526f5,19,56),(0x51fcc,24,24),(0x1d9d6d,24,35),(0x1ccdfc,24,36),(60933,24,40),(0x15c803,24,45),(0xc32e9,24,48),(0x4537f,24,53),(61301,24,56),(0x132c0d,24,58),(0x8d5bb,25,35),(1252,25,40),(0x9933f,25,44),(0x2c066,25,54),(0xb897e,26,48),(0x4ce43,27,56),(0x6028f,29,45),(0x20baa,29,53),(0xa0e91,29,56),(0xc8226,31,48),(0x358bf,31,58),(0x6fe74,32,34),(0xdbac9,32,36),(88298,32,45),(0x27022,32,55),(0x10f72f,32,58),(0x613c9,33,45),(11569,33,48),(36983,34,38),(0x41664,34,47),(0x2a9c9b,34,53),(0x131bd7,35,54),(6835,36,38),(0x7ec60d,36,47),(1386,36,48),(0x4e532b,36,52),(0x6acf2,36,53),(0x5eec29,36,55),(30530,38,44),(7566,39,56),(50208,40,44),(56403,40,54),(55686,44,44),(0xd823c,44,52),(0x930bf,44,53),(0x5ad13,44,55),(0x144a9f,45,53),(0x23b018,45,58),(0xabf97,48,53),(0x768d0,48,57),(0x712ef,48,58),(8812,51,54),(0x5397b,51,56),(0x11271a,52,56),(0x9e23d,53,58),(0x4b1f6,55,58),(0x64c28,56,57),(0x2dbbe,56,58),(0x12a992,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(627,![14,16,17,2,40,-22,-18,-22,-13,-2,5,6,-6]),(898,![22,-18,28,1,-16,-1,-40,29,21,-15,5,10,-32]),(0x2f2d8,![3,0,-2,-4,0,-4,0,0,4,0,-1,-2,1]),(11,![26,1,-18,-39,-1,-36,4,-5,40,-3,-14,-21,13])]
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
theorem conclusion : AffineWireTree.Solves t11158 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11158

namespace W113Vega13.C00.N11160
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11160.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x23f952f2935212db6,0x121011000011,[.raw 2 0x3775ff5 21 0x13602053905350532052d0a2c0a22062004180a11]⟩,⟨2,0xdb83a83b8c82cba2,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x1981b79bf4e12b01c,0x110102000110,[.raw 2 0x35dffd7 12 0x12d0201380134012f020708]⟩,⟨2,0x367b49142aef1b62,0x110102001110,[.raw 2 0x35dff57 10 0x138020b040134020704]⟩,⟨2,0x45bb02355f630722,0x10101200110,[.raw 2 0x3dddfd7 33 0x64382d370a364b340a32642d01290a2501d22204200c1e0819121801911b012f02]⟩,⟨2,0x92b6bbe5d9684d0,0x1001012110001,[.raw 2 0x1f775fd 10 0x1340207040138020b04]⟩,⟨2,0xec3f81ac97589d0c,0x1001210111001,[.raw 2 0x1f7757d 21 0x532052f052c0a22021f021d041802170f11012d02]⟩,⟨2,0x6ffa7e3baaa08312,0x1101001010021,[.raw 2 0x177ddfd 10 0x1390201380222020706]⟩,⟨2,0x4444e149102d4b78,0x10110101120,[.raw 2 0x3dd775f 10 0x1380222020706013902]⟩,⟨2,0x52c557b8d5cd7cf6,0x1021010000110,[.raw 2 0x1f77fd7 23 0x1300205360532052f052c14240a2302210420041c1413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11160.length) := [(0x8ed4b2a35298f6924,0,24),(0x6b5e9327cfe38984,1,32),(0x640e4c0ca8ade1d68,3,32),(0x6ac78e0b531126b8,11,26),(0x45eb090ab521355dc,11,33),(0x21e7ff7946f178aea,13,44),(0x2a38b8cb6642f3bc6,13,56),(0x648ab920465d6df8,13,57),(0x2d00bd06b20d8243c,15,34),(0x3239148ae97900bbe,15,53),(0x22b7afaa8c772beac,16,35),(0x141d68f39078fe484,16,53),(0x1375b36d55e541836,16,57),(0x45d84fc24fd6b3e4,17,29),(0x1a958dcb1eac15558,17,34),(0x62493121b78db0368,18,36),(0xfa676b55d15afb64,18,53),(0x2003a6fa2d27407d6,18,55),(0x3312435a62152495a,23,44),(0xc97f212407221bb8,24,24),(0x8d369a972ca9c894,24,27),(0xeb1b7645a997a0c,24,28),(0xeeb8f518a0dd829c,24,29),(0x32f7cb0ccafd8c72,24,40),(0x3ca1fe8eedaa2950,24,50),(0xa493d7e2f204a89a,24,52),(0x1b31116577b22fe8a,24,55),(0xd4eb40d62d789e20,25,32),(0x7df58f496c899fdc,25,34),(0x36407b5944daffff4,25,35),(0x342dd2148c519b692,25,44),(0x3a8e26729e1fc638,25,47),(0x211540d1efd3da122,25,48),(0x1a60896160eb405fe,25,52),(0x342831837e88d3104,26,34),(0xb65fb4d0c849bc04,26,45),(0x230cc5d948736c68a,26,57),(0x76bda6a68ba4dab8,27,29),(0xe06edbad77d2e114,27,55),(0x10595b1106f8ee6e0,28,36),(0x3741a916286b41fb6,28,54),(0x7920f8460b620678,29,31),(0x394ea332c480cc93c,29,46),(0x4541934c2dbb38442,29,52),(0x68fa69e5ae8d837e,29,54),(0xba6acf391b26ef8c,29,55),(0x2159d7ce7419dc1c8,30,34),(0xc33d828d71dff0d4,30,35),(0x19519d638a51aa45a,30,56),(0x240a1121e76293206,31,44),(0x767053549362b03e,31,48),(0xa8865327929e64c0,31,53),(0x2bda322bbefb7fd24,32,32),(0xae83f179f4d7a70c,32,35),(0x139a660a97f5853bac,32,36),(0x33674aeadfbf20ef8,32,44),(0x37a4b6b45eb742722,32,56),(0xa12e49dc5fe41ee76,32,57),(0x482fb2045a3a9f8b8,33,34),(0x11abb07261e799f92,33,47),(0x95118b099f73325c,33,48),(0x41a134873a90ae40c,33,53),(0xeea9188ef25ba93c,34,38),(0x13c77641fe75dbbae4,34,46),(0x3daf47ec13ce1d594,35,51),(0xb21bd5ba67f7da4,36,40),(0xc3dd8937e09b76bae,36,52),(0x4a537f50372b78c9c,36,53),(0x304759b8a86378e,38,44),(0x10fadc2efe0779b1,38,56),(0x1829508ed89c37dc,39,56),(0x4b3f3b7227bd94f,40,44),(0x6d78f34a03833ea8,40,47),(0x396a62ac16cf0ded,40,50),(0x177ecb16e3281466,41,52),(0xf58de4561c0c2aa8,44,57),(0x28acb4c09c62d9235,45,55),(0x30bac4ce7927eebbe,47,50),(0x57d78a2ac0cd95cf5,52,54),(0x382ce8ecd6e7b4e08,53,53),(0x1d159c227c6e934c3,54,56),(0x84cf594916f6c3dda,57,57)]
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
theorem conclusion : AffineWireTree.Solves t11160 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11160

namespace W113Vega13.C00.N11162
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11162
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11162.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,54644,0x110102001110,[.raw 2 0x35dff57 12 0x138012f012d060134020704]⟩,⟨2,78579,0x110102000110,[.raw 2 0x35dffd7 12 0x12d0201380134012f020708]⟩,⟨2,23733,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,12743,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x1d916,0x110101000210,[.raw 2 0x35ddff7 30 0x12d024b3a2d3728340530552f282c01261e2112201c1a2218021101c319]⟩,⟨2,0x223fe,0x20110101100,[.raw 2 0x3fd775f 14 0x139020134012f022d012c02040a]⟩,⟨2,20777,0x120110101100,[.raw 2 0x37d775f 16 0x139012f012d060134012d012c020408]⟩,⟨2,1940,0x10110201100,[.raw 2 0x3dd7f5f 12 0x139020134012f012d020108]⟩,⟨2,36323,0x110110201100,[.raw 2 0x35d7f5f 12 0x139012f012d060134020104]⟩,⟨2,0x30639,0x1001010111201,[.raw 2 0x1f7757d 30 0x4b3a2d3728340530552f282c01261e2112201c1a2218021101c319012d02]⟩,⟨2,28020,0x12101000110,[.raw 2 0x3dddfd7 27 0xa3a053919380a360f340a330a30192d0a1d021c08182817012f02]⟩,⟨2,69836,0x1001010201110,[.raw 2 0x1f77f57 23 0x1330205390a3605350f320a2f052d0a220620041d1413]⟩,⟨2,8572,0x1101012110001,[.raw 2 0x17775fd 12 0x134012f012d020708013802]⟩,⟨2,8031,0x1102010111001,[.raw 2 0x17f757d 27 0x12f020a3a053919380a360f340a330a30192d0a1d021c08182817]⟩,⟨2,18049,0x20110111100,[.raw 2 0x3fd755f 14 0x1390204040134012f022d012c08]⟩,⟨2,39056,0x1121010001011,[.raw 2 0x1777f75 25 0x12f012d012c06053905350534052d0420021d021902180a11]⟩,⟨2,0x22345,0x1021001000011,[.raw 2 0x1f7dff5 16 0x134012d012c060139012f012d020408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11162.length) := [(6719,0,0),(12254,0,1),(13016,0,2),(12461,0,3),(12749,0,4),(11949,0,5),(12160,0,6),(12328,0,7),(13138,0,8),(12764,0,9),(12848,0,10),(12686,0,11),(13240,0,12),(0x1aeb83,0,47),(6379,1,1),(12592,1,2),(13363,1,3),(13051,1,4),(13079,1,5),(12860,1,6),(13100,1,7),(12726,1,8),(12228,1,9),(12706,1,10),(12656,1,11),(12086,1,12),(6490,2,2),(12742,2,3),(12753,2,4),(12626,2,5),(12085,2,6),(12511,2,7),(12831,2,8),(12518,2,9),(12830,2,10),(12665,2,11),(12621,2,12),(6085,3,3),(12224,3,4),(12902,3,5),(12624,3,6),(12506,3,7),(11969,3,8),(12903,3,9),(12483,3,10),(12680,3,11),(13226,3,12),(0x3030b,3,13),(0x5a96d8,3,36),(0x2c1ae0,3,48),(6106,4,4),(12711,4,5),(12364,4,6),(12569,4,7),(12391,4,8),(12725,4,9),(12611,4,10),(12709,4,11),(13387,4,12),(6772,5,5),(12960,5,6),(12967,5,7),(12023,5,8),(12636,5,9),(12629,5,10),(12674,5,11),(11917,5,12),(6763,6,6),(13073,6,7),(12565,6,8),(12833,6,9),(12396,6,10),(12708,6,11),(12833,6,12),(6412,7,7),(12221,7,8),(12776,7,9),(12486,7,10),(12677,7,11),(12758,7,12),(6298,8,8),(13134,8,9),(12528,8,10),(12712,8,11),(13841,8,12),(6376,9,9),(12836,9,10),(12724,9,11),(12362,9,12),(0x58619,9,45),(6369,10,10),(12720,10,11),(12866,10,12),(6350,11,11),(12711,11,12),(0xc37af,11,29),(98988,11,54),(6248,12,12),(60009,13,29),(0x6e3e4,13,44),(0x47593,13,56),(0x3e741,15,47),(0x1d19d,18,47),(16424,22,47),(0x3e004,24,29),(7116,24,32),(0x115fc9,24,34),(0x88f04,24,35),(0x8a7d1,24,44),(0xd9fc4,24,52),(0x44ec8,24,58),(0x19011,25,52),(0x3bf2a,25,58),(0x4b65d,26,47),(31432,26,53),(49502,27,45),(30258,29,29),(2482,29,38),(2171,29,40),(2488,29,45),(0x1aeee,29,48),(0xde5a6,29,52),(0x785e9,29,53),(53665,29,58),(0x1a1fe,30,45),(0x1cf9e,31,48),(0x156c46,32,36),(0x2fa97,32,51),(0x50ff2,32,57),(0x30e5e,33,48),(15189,34,38),(0xba871,34,46),(0x115be7,34,55),(0x3abd0,34,58),(1108,35,38),(0x7ba46,35,55),(0x1fe3d5,36,48),(0xa7470,36,52),(0x1f166f,36,56),(0x39d224,36,58),(11754,38,45),(5137,40,54),(11242,44,46),(41034,44,48),(0xb8a77,44,52),(0x70577,45,48),(0x26e9e,47,50),(0x237b6,47,53),(0xfd2db,48,51),(0x14cd9c,48,58),(14179,51,53),(0xe1d61,52,54),(0x282c4,53,53),(0x5f20a,53,54),(0x7e164,54,54),(0x6428d,54,57),(0x44d11,54,58),(66658,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(54036,![4,-3,2,-1,-1,-3,-3,-3,3,2,1,0,1]),(115,![40,-32,17,-7,-5,-33,-32,-26,29,15,14,0,12]),(540,![0,17,25,7,40,-13,-8,-15,-23,-4,3,0,-3]),(214,![2,-18,6,6,5,18,-12,5,2,-6,11,0,-40]),(766,![33,-19,-1,-15,8,-40,0,-1,35,-7,-3,0,34]),(548,![12,23,36,8,38,-11,-40,-19,-20,-20,10,0,1]),(1613,![5,-25,-2,27,22,2,1,10,27,-13,11,0,-40])]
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
theorem conclusion : AffineWireTree.Solves t11162 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11162

namespace W113Vega13.C00.N11163
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11163.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xb66b2544caaa1be956d410,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x121b8df61ac5724e3e3828,0x10101002110,[.raw 2 0x3dddfd7 6 0x13802012f02]⟩,⟨2,0x53502ec087ecb8aecf60d4,0x10102001110,[.raw 2 0x3ddff57 12 0x138020134012f012d020708]⟩,⟨2,0x1f7cc87def54f8643ad2ec,0x2010101000110,[.raw 2 0x3dddfd7 15 0x13801320130012d020c020b012f02]⟩,⟨2,0x691a3b84731b3727b63912,0x1020010000111,[.raw 2 0x1ff7fd5 27 0x135020a3a05390a36053405300a220220021c0218021202110f17]⟩,⟨2,0x99dd2e019ed1ec975acfee,0x121011000011,[.raw 2 0x3775ff5 23 0x13602053a0a350534052d052c0a220420041802120a13]⟩,⟨2,0x298fbc635a9c342b63fb12,0x1021010111001,[.raw 2 0x1f7757d 23 0xa390a34052f0a2c0220021d021a020f020d0f13012d02]⟩,⟨2,0x487133c1317c88035fd24,0x2101010111001,[.raw 2 0x377757d 15 0x12f02013801320130012d020c020b]⟩,⟨2,0x100710f5e8df2b00fe9334,0x1001012110001,[.raw 2 0x1f775fd 12 0x1340207040138012f012d06]⟩,⟨2,0x72abe2a182fcea265c84a,0x20110101100,[.raw 2 0x3fd775f 25 0x13902053a0a350534052f052d052c0a23041d0411020d0f15]⟩,⟨2,0x408dbfe3928e49b584ecb6,0x10110201100,[.raw 2 0x3dd7f5f 27 0x139020a3a053514340a33142f052e142d0a23021d021a06131e17]⟩,⟨2,0x78f0773aee8b96b53278aa,0x1001010201110,[.raw 2 0x1f77f57 23 0x1330205390a3605350f320a2f052d0a220620041d1413]⟩,⟨2,0xf154ef8b51bac7398f5ec,0x1020100111100,[.raw 2 0x1fdf55f 23 0x53a0a350534052d052c0a220420041802120a13013602]⟩,⟨2,0x177a7d796a5a8937ed8e2,0x1101001210011,[.raw 2 0x177ddf5 27 0xa3a053514340a33142f052e142d0a23021d021a06131e17013902]⟩,⟨2,0x16bb86092b7e9664815d20,0x1121001010011,[.raw 2 0x177ddf5 25 0x53a0a350534052f052d052c0a23041d0411020d0f15013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11163.length) := [(0xd1b5c767362590c06a6e5a,13,44),(0x5638c869d3fbd9bc2c8aa4,14,36),(0x4a3a31612317bf2d23d38e,14,58),(0x59b88460ac298ac87688cc,15,33),(0xab2b44eac15a57e99c68c4,15,47),(0x10624e2517cd4c3483c63da,15,53),(0xc5cd9d3c6ee83d128df68a,16,53),(0x790ab6750df37e0a044988,17,34),(0xeb815f95fb6fcb7d90f878,17,36),(0x2152e1a98dfe42238b6b5e,17,53),(0xc3aa26223a2d0913f0ab7e,17,58),(0x173e4cefc9d14458683d4,18,24),(0x2f5a1f18f0827131a39c2,18,40),(0x50ed579846655a129b37aa,18,50),(0xb19167984e0fbd7de5142a,18,53),(0x10872fe99e77de8e1a36620,19,47),(0x278307781391848402a33c,19,53),(0x7b3183e0aa048e9c863e8c,20,46),(0x36633c556c296be44de368,20,55),(0x524ab5af46551748cef570,22,24),(0x3f0cd21107564d1ab0650a,22,45),(0x3369f4734de66fb06f5d20,22,58),(0x29e16979caecd78f5f55c,23,44),(0x4d521174ef54365e560308,23,47),(0xb0c3dcfabff4de7224c35c,23,52),(0x51474e7015778e84438e78,24,24),(0x2ceb708cedec39d192efa0,24,26),(0x5068d400dbe6df11876a40,24,28),(0xab458568aa5b62bc6eb974,24,29),(0x47022db6f09afab6f8138,24,40),(0x4ae12c8a7b45dafddaa0c,24,42),(0x255359ca6cb9fb59093bda,24,47),(0x15e7ac1d04ea8dd497ccc36,24,53),(0x74d1d2166fb1d260013a14,25,35),(0x2ecea96c6225b2e8aabd52,25,44),(0x16ae6a2e45b6cc4c511488e,25,48),(0xae4ce152bf4a678b95a368,25,51),(0xc963554ec0b20c4b8e8730,26,34),(0x1e8f235e805c6e645385ad4,26,35),(0x38f47f1ef035230dfe0148,26,47),(0x1a459092ad9619456a3f9a,26,48),(0x433ca0b2afb8d83ad65350,26,53),(0xd7dd0a2ee9187b2e97b208,26,58),(0x51bb4895cf04910a1dd378,27,29),(0x4a736db2309c1ffe47b53a,27,57),(0x1dfbb239428b8e8b74404a,28,58),(0x1b4aba60e8f790909f3c6,29,38),(0x67353fed35d87f7fcc32c,29,40),(0x5869810518e1ea20849034,29,52),(0x172f994aa0e1d05bd1f48f8,29,54),(0xeec2768b3ec2ded2054b80,29,55),(0x2a2ae5a3331ed21f62b774,31,32),(0x1752ababba7bc4efccb32c2,31,44),(0xe7773d55cbc004176078f6,31,52),(0x3d9d652e8f1629dfcf1f94,32,57),(0x18742cd971b3010f89eaad2,32,58),(0x8c2a4460d761cf80e74d7c,33,50),(0x16c2c1c918eb6718014b7c4,33,53),(0x3202b424a45c70d52b4a04,34,38),(0x5d5b7ecf40353415e5e2c24,34,46),(0x495a949e46c1ac58f3d192,36,38),(0x93d0d37ad710d040f0b80,38,44),(0xc966433af9863e2994350,39,55),(0x10eab925b720bd5fc02de8,40,52),(0x71d8ac6a6314f6c34b49a,40,55),(0x31cc2de28d9b11df458936,40,57),(0x9996e34b26c2c59dbdae6,41,47),(0x35008e9f39f35c12d60377,41,52),(0x7846c2a35e847776ac58a,42,45),(0x5f2834b127826870d6b38f,44,55),(0x1e3c32ff5af7f533b37dca1,48,51),(0xa9ebd988cfd1328967c2ee,50,53),(0x7423febdc8919beef72a4f,52,58),(0x1faef1560eefec7a6bf7dbe,53,53),(0xa0a35b12baa0968e232fc6,54,54),(0xfc1b90212559d8c361d5e3,55,58),(0x1f64737a110c4060f5fbc7d,57,57)]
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
theorem conclusion : AffineWireTree.Solves t11163 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11163

namespace W113Vega13.C00.N11164
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11164.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x271af5e9bedb3404,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x2531aa5f5af879e4,0x110102000110,[.raw 2 0x35dffd7 10 0x12d0201340207020306]⟩,⟨2,0x2baab702c4c44eb0,0x110102001110,[.raw 2 0x35dff57 10 0x12d0203040134020704]⟩,⟨2,0x1dbf2452d3691098,0x2010010000111,[.raw 2 0x3df7fd5 8 0x135020137020604]⟩,⟨2,0xa2df991ef4cfc70,0x1001012110001,[.raw 2 0x1f775fd 10 0x134020704012d020304]⟩,⟨2,0x4893cf949f7f3358,0x121011000011,[.raw 2 0x3775ff5 25 0x136020f370f35053319321430142c14220621122006182815]⟩,⟨2,0x1d5298de2fff638,0x110110201110,[.raw 2 0x35d7f57 12 0x12d02220207020308013402]⟩,⟨2,0x1a0717826f53466c,0x1021010111001,[.raw 2 0x1f7757d 27 0xa360a35053405320a2f142c0a220a20021d021906181417012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11164.length) := [(0x366cf4ad41a5cd60,3,13),(0x9b1909ce7ffdc080,3,32),(0x1be0132165558f58,13,34),(0xede26020c33a5a38,13,35),(0x220faf87dcc3f90c,13,44),(0x53a0f66c24d5e28,13,50),(0x8da04e40966a27c,13,51),(0xde3cac9d9115bac,13,55),(0x1c3b6cdd4e77e318,15,33),(0x86d7f328dd7d5a48,15,34),(0x38a2ea79f10a7f90,15,52),(0x71f194d62972269c,15,53),(0x7c9453cb0433560,16,33),(0x991253132eac76d8,16,35),(0x298f57e39983cfc4,16,46),(0x2d03018d8e321e80,16,47),(0x741cdba31b872d98,17,55),(0x2677ccec12975f90,18,47),(0x507aa34a618555ec,18,54),(0x8aef440abeb1030,22,54),(0xb91a968146bf9b0,23,29),(0x52171eb6bc0959c,23,54),(0x2bb6325ec048a0c8,24,24),(0xe3e9e05b8215dd8,24,28),(0x4920cca83570a072,24,29),(0x2940e9487f7d4a08,24,31),(0x12b1f26e3aa2db040,24,34),(0x912710afd773030,24,40),(0xe8d9136628f06a4,24,50),(0x46a5ada13281dff4,24,53),(0x89f8611ea7e306a8,24,54),(0x22e29df8ec611c56,25,29),(0x40967caa771c3c8,25,32),(0xe85001f523f9f8c8,25,35),(0x2d6210917802e208,25,44),(0x2370ff15c54937d4,25,48),(0x6552b2bf80c307e4,25,52),(0x47c16a932bc1ce4c,25,55),(0x381e67d0d3689e00,26,35),(0x7d5cbad591a51e04,26,48),(0x41331667f955522,27,29),(0x7cdbacfe67ae25c,27,53),(0x2c936b5ef2d8ed8,27,54),(0xc1135eba82c3d550,28,54),(0x1718cae66288393,29,40),(0x11629ff7dafb72c36,29,46),(0x4e62c490e67d27,29,50),(0x7f4c94dd09534f8e,29,52),(0x37fb3c0a2e0140bc,29,53),(0x5e5103644315e186,29,54),(0xa7ca09d5597a5648,31,53),(0x40967caa771c3c8,32,32),(0x12f8ceebc166ed30,32,33),(0x446c464449115a88,32,34),(0xb64f1dd9b2240860,32,35),(0xf403f493cd09dde8,32,36),(0x314ee9cb0e22ff04,32,44),(0x36ec48685a3de428,33,33),(0x694ae5e34534b238,33,35),(0x36124b75f7bd7364,33,45),(0x5837c24b5e2c3584,33,53),(0xe2390533ca53c810,33,55),(0x1e4759591b9ade8,34,38),(0x10c54f58e2c00a14c,34,46),(0x6f93a0313a58abec,34,47),(0x12973e8e3db1dc54,36,38),(0x146650cb91e97dc4,36,40),(0x2eedc51bf29e9b120,36,52),(0xcc7e1eed3842fa,38,44),(0xbbd6d1367d3b652,40,44),(0x764b9e29e2034da,40,50),(0x13f5af7910f4b9c,41,52),(0xc4d97b04cbb7478,41,53),(0xce1490eaf4b0db02,44,46),(0x2e4a7b3d3e42c114,44,47),(0x13958c8accc0cde4,44,54),(0x5d717f38b72ee8aa,45,45),(0xc4a5267adbfb24f8,45,46),(0xd91ffec357d4f522,46,51),(0x6a39547b9b8c227e,46,55),(0xec1de7e70559fc34,47,50),(0xdaffea9ee885f1e,48,51),(0xa2cbed6f495a234,52,55),(0x1fac1be29d97af9c,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11164 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11164

namespace W113Vega13.C00.N11165
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11165.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1f9260edfb136efa,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x5ab93523903d7636,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13602012f012d012b06]⟩,⟨2,0x45ed7852811a502a,0x110102001110,[.raw 2 0x35dff57 10 0x12d0203040134020704]⟩,⟨2,0x44949d76624df8d8,0x2111011000011,[.raw 2 0x3575ff5 10 0x12f012d012b06013602]⟩,⟨2,0x2c3e1f3366fc1642,0x110011000211,[.raw 2 0x35f5ff5 8 0x12e020136020904]⟩,⟨2,0x347fd51b2fa6efea,0x1001210111001,[.raw 2 0x1f7757d 21 0x532052f052c0a22021f021d041802170f11012d02]⟩,⟨2,0x1b26432f8767065c,0x1021010111001,[.raw 2 0x1f7757d 23 0x5350a34052f0f2c0a220620021d021814070f13012d02]⟩,⟨2,0x1949e654aed678,0x110110201110,[.raw 2 0x35d7f57 12 0x12d02220207020308013402]⟩,⟨2,0xeb957b2a9c8c884,0x110112001110,[.raw 2 0x35d7f57 10 0x12d0207020306013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11165.length) := [(0x1dd0368d808618e30,3,32),(0xfe0602ebab17386c,3,45),(0x114b831764ec0399c,4,36),(0x2b0ca2ab50d5de48,7,40),(0x1f2058d7060bc5ae6,7,52),(0x601c0cb61d11f74,13,29),(0x316a881ef4daed8d4,13,35),(0xc11c2fb8a6e17398,13,44),(0x370b63748b40c9a,13,47),(0x1882493fbad7e3e8,14,47),(0x1854676757a994c,15,29),(0xaf5cfcfb678e8cfa,15,44),(0x1687fe91f86f959fc,16,35),(0x198df1024ed981a2,16,47),(0x97ccce669c80f12a,18,47),(0x897c7006399832ca,18,48),(0x4d958b1aaad6dac,19,35),(0x7258a28b1f0246ae,19,47),(0x115f8693a28294d4,22,47),(0x2b234a6d0242542,23,40),(0x568ea425432428a8,24,24),(0x78d89bb0ceac5dc,24,27),(0x3288bdfd5a14e0e4,24,31),(0x40330270c18474708,24,34),(0x1129df381fc446858,24,36),(0xd10065e7279df8d2,24,44),(0x199ac5594a6dca28,24,53),(0xb6c19d1936db8c,25,25),(0x457bef31d67aca0c,25,29),(0x846e5b55dc312ca4,25,35),(0x24166b6632b698ea,25,44),(0x5f32cd5cd1250ae8,25,52),(0x37184975e360da64,25,53),(0x2bc8654a88a21f4e,25,54),(0x26bf81cb7c7683b0,26,29),(0x8875bdce3b4c0dfe,26,44),(0x86fbc3e1c24c45f6,27,46),(0x8a0ecc279e86a0bc,28,34),(0x2154ff021fc7678,28,40),(0x6ae309a37b8e8d4,29,29),(0x4134e91617a8e2ec,29,32),(0x5a12dd2df2992d4,29,38),(0x16a56a32fdbfff4,29,40),(0x497100d7c4e5e2e,29,41),(0x2a1965c471e329dc,29,50),(0x4b6793b4f2397248,29,52),(0x687e93969aa6b8ea,29,53),(0xd34d95f38bf478d4,30,35),(0x197d949bb8213ea8,31,32),(0x75c9bd8e00097bae,31,44),(0x1842bbbe574db170,31,46),(0x2d70a3e959ebb48a,31,53),(0x24371ac2d9081fe4,32,34),(0x1bea492428d66aa50,32,36),(0x2dd4906cb6562a56,32,44),(0x7b5d13b6f9189790,32,45),(0x830ed7f3d85134f8,32,47),(0x35ddb27c10b0b696,32,51),(0x6bdda4caae4ff6d4,33,34),(0x5e9173be7b9be338,33,44),(0x1e8146c712d0e71fe,33,45),(0x13700e0fca2a72f34,33,47),(0x38ab473e3376bd3e0,34,46),(0x17bfd44ecc6423ba6,34,52),(0x5c2276e1a5aa71e4,34,53),(0x2510322021deb8fb0,35,35),(0xe77df110c7fa6c0,35,39),(0x2c588e951d0847018,35,45),(0x20ea27a35afe726bc,36,53),(0xcc80ebf5bef7231,40,44),(0x6042294769a062d,40,46),(0xd8575ccfe7a332e,40,52),(0x7378dea98780e52,42,46),(0x26862e9400014e816,44,46),(0x36852e9e0f8d9f63,45,45),(0x6db047a04a83518,45,48),(0x55b14fca919ab52,45,51),(0x731d57ce27e8a4d5,47,52),(0x13a2f5ce3bd39bdaa,47,53),(0x865a633d7346edf9,47,54),(0x105a2ae04aa5fda1a,48,51),(0x23f7ab080eb4a519,53,53),(0x22f34fe13aab0d66,54,54)]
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
theorem conclusion : AffineWireTree.Solves t11165 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11165

namespace W113Vega13.C00.N11170
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11170.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xd4189df,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x76a9ae8,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d0201390133012f022408]⟩,⟨2,0xf975f27,0x1001010110021,[.raw 2 0x1f775fd 14 0x1390137012f022408012d020304]⟩,⟨2,0x30e8900,0x2110010000111,[.raw 2 0x35f7fd5 12 0x13802013501320130020308]⟩,⟨2,0x35971aa,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020004013502]⟩,⟨2,0x95ee226,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13802013502]⟩,⟨2,0x5b3f2ad,0x1000110101120,[.raw 2 0x1fd775f 10 0x1330224040139020b04]⟩,⟨2,0x1dc7694,0x11001010021,[.raw 2 0x3d7ddfd 10 0x1390201330224020b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11170.length) := [(0xbbe8e,0,0),(0x177a48,0,1),(0x177cf1,0,2),(0x177a0f,0,3),(0x177e95,0,4),(0x177bea,0,5),(0x1779d2,0,6),(0x177d21,0,7),(0x177e69,0,8),(0x177d2b,0,9),(0x177da0,0,10),(0x177c4e,0,11),(0x177999,0,12),(0xbbd87,1,1),(0x177cff,1,2),(0x1781f3,1,3),(0x1779dd,1,4),(0x177af6,1,5),(0x177ddc,1,6),(0x177f41,1,7),(0x177dd7,1,8),(0x177aab,1,9),(0x177c2a,1,10),(0x177c6a,1,11),(0x177df9,1,12),(0x3ff186,1,46),(0x6593d528,1,48),(0xbbdd9,2,2),(0x177a00,2,3),(0x177d19,2,4),(0x177d34,2,5),(0x177bba,2,6),(0x177aa2,2,7),(0x177b30,2,8),(0x177d0e,2,9),(0x177bbf,2,10),(0x177c37,2,11),(0x177bee,2,12),(0xbc24b,3,3),(0x1773ff,3,4),(0x177c54,3,5),(0x1781d2,3,6),(0x177c24,3,7),(0x1779df,3,8),(0x1779f7,3,9),(0x17786d,3,10),(0x177d19,3,11),(0x1781ae,3,12),(0xd87f40,3,40),(0xaa85fc46,3,46),(0x15626ad6,3,56),(0xbc0bb,4,4),(0x177de3,4,5),(0x17772c,4,6),(0x177ba6,4,7),(0x177dcd,4,8),(0x177e6f,4,9),(0x177e5c,4,10),(0x177bbe,4,11),(0x177738,4,12),(0xefefb,4,40),(0x65d6b70c,4,56),(0xbbd8f,5,5),(0x177d7f,5,6),(0x177b8d,5,7),(0x177aef,5,8),(0x177bcb,5,9),(0x177d08,5,10),(0x177bc0,5,11),(0x177d68,5,12),(0xbc02a,6,6),(0x177d62,6,7),(0x177ace,6,8),(0x1779a5,6,9),(0x177a20,6,10),(0x177c26,6,11),(0x17803d,6,12),(0xbbcb0,7,7),(0x177a59,7,8),(0x177d22,7,9),(0x177b19,7,10),(0x177cef,7,11),(0x177d5c,7,12),(0x10ed64ec,7,31),(0xbb3ee1a9,7,34),(0x148288e66,7,35),(0x8a59263,7,45),(0xaa73947a,7,46),(0x217248aaf,7,52),(0x2849d7e4,7,55),(0x7d739cec,7,56),(0xbbdfd,8,8),(0x177e24,8,9),(0x177ca1,8,10),(0x177cd9,8,11),(0x177ad1,8,12),(0xbbe9b,9,9),(0x177dcd,9,10),(0x177c25,9,11),(0x1779aa,9,12),(0xbbe5a,10,10),(0x177c72,10,11),(0x177a19,10,12),(0xbbe3e,11,11),(0x177c15,11,12),(0xed4cae1d,11,45),(0xbc01f,12,12),(0x1502a0b1,13,34),(0x72d8fd5,13,35),(0x32baa5e,13,44),(0x6ddc512,13,46),(0x24e213d,13,52),(0x9709347,14,36),(0xf1210b4,15,34),(0x110133d0,15,55),(0x460720e,15,56),(0xd21cdd3,18,47),(0x4edc5dc,19,47),(0x170d425,21,48),(0xb2e4a7d,22,47),(0x361a861,24,32),(0x2e77e403,24,35),(0x279af86a,24,36),(0x448f5fb,24,44),(0x3c64bdbb,24,54),(0x37485d1,26,47),(0x25c41515,26,48),(0x1a016d44,27,48),(0x1dd75a5,27,53),(0x28845fa,27,54),(0x456e00,28,36),(0x1f32087,29,32),(0xc02777d,29,46),(0xae36757,29,53),(0x982ad93a,31,36),(0x6fd77cd,31,45),(0x2ececa60,31,48),(0x133f45af,31,53),(0x148b2106,31,54),(0x228dcc3e,32,34),(0x340b1453,32,36),(0x1fc992b7,32,55),(0x18c77d33,32,57),(0x1e886a98,33,47),(0xef2830,34,38),(0x1b1e0b24,34,47),(0xecab8d,35,38),(0x34f5307f,35,47),(0xcddf18d,36,48),(0x14112b824,36,52),(0x2533d216,36,56),(0x2102fd8,38,44),(0x38a51f,40,51),(0x5bb672,40,54),(0x1e6610,40,57),(0x4f8aeefc,44,46),(0x8a4547b,45,46),(0xfc419b2,45,48),(0x1e212a30,46,53),(0x2c29a19b,46,54),(0x377d08da,47,52),(0x3fd52c20,48,50),(0x2714eeb9,48,55),(0xd1f37ee,48,56),(0x4cb2f753,52,54),(0x393aad47,52,57),(0xa466dc2,54,56),(0x23049a8c,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5ffc7,![20,-19,6,-39,40,-13,-36,0,20,20,21,0,-36]),(0x2e4ebc3,![1,2,-1,-2,1,0,1,-4,-3,1,-1,0,1]),(0x32b6e4,![11,19,-10,-20,15,-5,11,-40,-29,11,-7,0,11]),(0xfd83f,![1,-15,8,-40,26,15,-9,-10,-9,1,9,0,-9]),(0x1422a9,![2,-33,16,19,28,-40,-5,16,18,2,26,0,-5]),(0x106b6f,![2,-2,1,-40,22,22,7,-31,-29,4,-9,-16,7])]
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
theorem conclusion : AffineWireTree.Solves t11170 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11170

namespace W113Vega13.C00.N11171
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11171.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x33191,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,68896,0x110102000110,[.raw 2 0x35dffd7 10 0x12d0201340207020306]⟩,⟨2,0x5108c,0x1001010200110,[.raw 2 0x1f77fd7 23 0x137020532052f052c0a240a230420021f021d021c0f13]⟩,⟨2,50531,0x110102001110,[.raw 2 0x35dff57 10 0x12d0203040134020704]⟩,⟨2,61100,0x1001012111001,[.raw 2 0x1f7757d 10 0x1340207020306012d02]⟩,⟨2,578,0x1001012110001,[.raw 2 0x1f775fd 10 0x134020704012d020304]⟩,⟨2,45832,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13802013502]⟩,⟨2,91085,0x2011001000011,[.raw 2 0x3d7dff5 12 0x134012d012c060139020404]⟩,⟨2,0x19c0a,0x2100110111100,[.raw 2 0x37d755f 12 0x1390204040134012d012c06]⟩,⟨2,35282,0x2100110101100,[.raw 2 0x37d775f 12 0x139020134012d012c020408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11171.length) := [(11157,0,0),(22295,0,1),(22418,0,2),(22446,0,3),(22354,0,4),(22267,0,5),(22181,0,6),(22249,0,7),(22405,0,8),(22184,0,9),(22415,0,10),(22374,0,11),(22335,0,12),(0x1afcf,0,13),(18964,0,32),(22000,0,40),(0x10cdc9,0,47),(11202,1,1),(22257,1,2),(22251,1,3),(22238,1,4),(22352,1,5),(22387,1,6),(22386,1,7),(22260,1,8),(22403,1,9),(22267,1,10),(22250,1,11),(22300,1,12),(0x1b5073,1,46),(11076,2,2),(22029,2,3),(22285,2,4),(22422,2,5),(22435,2,6),(22574,2,7),(22253,2,8),(22492,2,9),(22024,2,10),(22345,2,11),(22400,2,12),(0x5eeaa8,2,36),(10914,3,3),(22286,3,4),(22460,3,5),(22640,3,6),(22534,3,7),(22137,3,8),(22680,3,9),(21919,3,10),(22290,3,11),(22386,3,12),(0x377d77,3,35),(0x89c034,3,36),(0x1bb11,3,40),(0x1e8303,3,44),(0x30df9,3,47),(0x43bdf,3,56),(11164,4,4),(22341,4,5),(22372,4,6),(22385,4,7),(22330,4,8),(22339,4,9),(22249,4,10),(22364,4,11),(22315,4,12),(0x1b8bc6,4,44),(0xf8237,4,46),(0xb3f2b,4,57),(11134,5,5),(22278,5,6),(22147,5,7),(22332,5,8),(22219,5,9),(22495,5,10),(22310,5,11),(22241,5,12),(11109,6,6),(22060,6,7),(22356,6,8),(22161,6,9),(22651,6,10),(22256,6,11),(22228,6,12),(11052,7,7),(22470,7,8),(22058,7,9),(22604,7,10),(22387,7,11),(22320,7,12),(0xb6d52,7,52),(0x136d3c,7,57),(11173,8,8),(22374,8,9),(22137,8,10),(22406,8,11),(22402,8,12),(11060,9,9),(22675,9,10),(22256,9,11),(22218,9,12),(10942,10,10),(22269,10,11),(22364,10,12),(11207,11,11),(22379,11,12),(0x8f9de,11,44),(0x13bd2e,11,46),(11176,12,12),(99108,13,34),(0x2ffb6,13,44),(0x641bc,13,52),(0x78e45,13,53),(0x18f291,24,35),(44825,24,36),(0xd8dfa,24,54),(0x5b7f8,24,56),(61517,24,57),(0xdc78e,25,48),(40437,25,53),(0x208a1,28,32),(87671,28,54),(83503,29,32),(0x32b76,29,52),(33785,29,53),(0x1ec28,29,57),(0x1d496,31,47),(25239,32,32),(38491,32,34),(0x290c7,32,44),(25809,32,45),(0x1d7c1,32,52),(0x46d80,32,56),(0x1bb53,32,57),(0x26259,33,35),(0xa23c3,33,48),(48951,34,40),(0x1299e0,34,48),(0x12da39,34,57),(0x2f8210,35,46),(0x16a21b,35,48),(0x36b491,35,52),(0x2e0ef2,36,46),(0x328e78,36,48),(0x563961,36,52),(0x8448d,36,57),(28041,40,52),(0x1a74f0,44,46),(0x103b2f,44,47),(0x2f8514,44,48),(0x1f91a1,44,52),(0x8f7a9,44,53),(0xce6a8,44,57),(0x6f89c,45,46),(0xfccb2,45,47),(0x15ab24,45,48),(75839,45,53),(0xa1e9f,46,48),(0xd19f7,46,54),(0x93a24,46,56),(0x9b43e,47,52),(0x63c04,48,55),(24432,50,53),(0x1dead,52,53),(0x2f839,53,56),(0x3bcdc,53,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(509,![12,-6,-27,-40,-6,14,29,26,-17,32,-39,-3,6]),(666,![0,10,1,-40,19,-7,-9,-38,-8,8,12,6,11]),(0x502e2,![2,-4,-2,0,0,0,1,2,2,0,2,-2,-1]),(1256,![15,-22,22,3,9,-15,-40,17,39,-31,-9,40,20]),(40646,![4,-2,-1,-4,4,2,2,-2,-3,-1,-1,2,0])]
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
theorem conclusion : AffineWireTree.Solves t11171 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11171

namespace W113Vega13.C00.N11175
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11175
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11175.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x132fc56297ffdda4c58,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13702053a0532052f052c14240a230420021f041c1413]⟩,⟨2,0xe1e3ed48d6fc89bf104,0x1001010100120,[.raw 2 0x1f777df 10 0x13702013a0224020306]⟩,⟨2,0x78db5977c0744500a64,0x110101000120,[.raw 2 0x35ddfdf 10 0x12d0201390222020306]⟩,⟨2,0x86e9e4e8e4996dbe23a,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x53bb77cb7eea52545fc,0x110102000110,[.raw 2 0x35dffd7 33 0x12d02053b2d390f382d340f32052f3c2e0a2c02285a2318180a1701be03018c1b]⟩,⟨2,0x7f06b30f14b1d10266c,0x1001010110021,[.raw 2 0x1f775fd 10 0x139022204012d020304]⟩,⟨2,0x2ce073a7793a746d88e,0x1001010101120,[.raw 2 0x1f7775f 8 0x13302013a022404]⟩,⟨2,0x1cf973383ad528692d6,0x10211000110,[.raw 2 0x3df5fd7 14 0x1380130012e0224080136020004]⟩,⟨2,0x2a7eb3a97f110c0ad0a,0x110021000111,[.raw 2 0x35fdfd5 12 0x12e0201380130012f022408]⟩,⟨2,0x2e8a2d529bac362cf84,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020004013502]⟩,⟨2,0x1d0291216d59441125c,0x1112010000111,[.raw 2 0x15f7fd5 10 0x130020b020006013802]⟩,⟨2,0xdf5211d7225d2b05ad8,0x1101012000011,[.raw 2 0x1777ff5 29 0x13b02193814321430142e0f2c0a240a2204211220021a041802162819]⟩,⟨2,0xe11ffb721cbd651932,0x1000110101120,[.raw 2 0x1fd775f 8 0x133022404013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11175.length) := [(0x4dcbaf5f2467fb185254,0,15),(0x760db7452e9f664466a,13,47),(0x3a08ae72b4d53fec55e,13,54),(0x35b35f968d8137cdc1a,13,59),(0x4055a03bc40d182c34bc,14,36),(0x18920314a2655f27dd2c,14,44),(0x84d690dc913bc208c2,14,47),(0x6988b8df9f1b1d565a6,15,47),(0x39e54946e76ddaa3096,16,46),(0x2575d9401d9261082a8,16,59),(0x269cb0f0bb7758c63c58,17,36),(0xe0950b634b307e38d04,20,48),(0x5b487151762475010c4,21,34),(0x37e7f24f2da570dada,22,47),(0x158492526956a8372e18,23,44),(0x65e59c3c1adc6d6e0e0,23,48),(0x3cd083ff0722ab54cf0,24,29),(0x2dbdb97b28e29fd33c34,24,34),(0x1fc32c83d2c0f0db083c,24,36),(0x9411df1445b3ba2c356,24,46),(0xb1b5c8a9012d70f14aa,24,48),(0x1516a564848029783170,24,50),(0x1c957e537b7db5c7c04,25,47),(0x1caca9befe5a41253fc,25,52),(0x608f9177db5372dfd0,25,55),(0x2249b7bd3c03eed830c4,26,35),(0xe7d1c76103830e343a6,26,47),(0x223a2c3813bf278cb31e,26,48),(0x12bbb29a40659cd523e,26,58),(0x197f46b8dad0a7f7e1e0,27,34),(0x2d801f8e58c3eb3e8150,27,36),(0x9afa947c9cd156ff62,27,40),(0x4617b43e960a4cbaff8,28,34),(0x6c99114918c68e114e0,28,46),(0x13be0305d30b8c91772,28,48),(0x14eb1adfb30924eac5a6,29,46),(0x1c52c864415e20858792,29,48),(0x14a4a011077866e58774,29,52),(0x90df40192629ca0de2e,30,46),(0xd6916d9d8b4a6a23588,30,48),(0x56f9f6d23ebbef6ad98,31,44),(0x457894df330e87d1114,31,59),(0xd565335ee67e63f362a,32,45),(0x90773c4ccd35f66b528,32,54),(0x3d8224fe8bccff24d1c,33,33),(0x5d755f0463ac45f6a64,33,44),(0xd8bd3fd395e7e610b36,33,48),(0xaec1be9c8792d10393c,33,54),(0x1a58308f726e97e689f8,33,58),(0x5652a9bd35b142c520e,33,59),(0x89b7850596e00b6d44c,34,38),(0x182abdc3a291f48e68e,34,40),(0x1b0beb23f88cc389ab8,34,42),(0x54851c635da98f715d00,35,35),(0xa67fd802eb1ce1a7bb0c,35,55),(0x11211861c84dadd5c32,38,44),(0x25fa77191811f83160c,38,48),(0xa04838e0b5abd5270f,38,59),(0x469aeee162dfdfa959,39,48),(0x38e2cd2580a4c0fb12,39,56),(0x2df595a4bdb2ab2d5d3,39,59),(0x9a3bf2bfba4eb4c8,40,40),(0x1022b530afd952bcd87,40,44),(0x127a82fb2405c09ca46,40,46),(0xc79f083ecc11364ed6,40,47),(0xbbd68c05151222fe46,40,52),(0x5b9dd6735a5e1858ee6,40,56),(0xca1787c4366c458efd,40,59),(0x1c5e32b1072dc194fb2,41,46),(0x2202e71746df08aa4cc,41,48),(0x36ad21793dadf19a08e,41,52),(0x19d26d4bfcaff28d43,42,56),(0x9d1778903506ca5d64c,44,57),(0x1d06d7ecbd114346489,47,47),(0x1df7d47aa6a35fa151d1,47,50),(0xf6e11e556c8b6abd3f4,47,52),(0x971c46e813256d3d760,55,56),(0x38e02771eef4e60e21a4,56,56),(0x2ff6b8bdd01414fdf5a8,57,59)]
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
theorem conclusion : AffineWireTree.Solves t11175 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11175

namespace W113Vega13.C00.N11176
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11176.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1e573,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x1d20a,0x110101000120,[.raw 2 0x35ddfdf 10 0x12d0201390222020306]⟩,⟨2,56299,0x1001010100120,[.raw 2 0x1f777df 10 0x13702013a0224020306]⟩,⟨2,9140,0x1001010101120,[.raw 2 0x1f7775f 8 0x13302013a022404]⟩,⟨2,15808,0x10211000110,[.raw 2 0x3df5fd7 14 0x1380130012e0224080136020004]⟩,⟨2,88786,0x1001010110021,[.raw 2 0x1f775fd 10 0x139022204012d020304]⟩,⟨2,41943,0x1001210111001,[.raw 2 0x1f7757d 21 0x532052f052c0a22021f021d041802170f11012d02]⟩,⟨2,0x21a7a,0x1001010111021,[.raw 2 0x1f7757d 10 0x1390222020306012d02]⟩,⟨2,15204,0x20110111100,[.raw 2 0x3fd755f 14 0x13b0207040134012d012c020b08]⟩,⟨2,12083,0x110012000111,[.raw 2 0x35f7fd5 35 0x12e02643901e1387d36193401e1327d30192d4b2c042701261e201e1102de0303c21b]⟩,⟨2,0x19a0f,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020004013502]⟩,⟨2,38420,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013802]⟩,⟨2,32032,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b02013b020b04]⟩,⟨2,1717,0x1120100110100,[.raw 2 0x17df5df 16 0x13b01320130040b080138012e012c06]⟩,⟨2,0x26826,0x1001011020011,[.raw 2 0x1f75ff5 8 0x13902013b020b04]⟩,⟨2,44429,0x1000110101120,[.raw 2 0x1fd775f 8 0x133022404013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11176.length) := [(16421,0,0),(33176,0,1),(33458,0,2),(33003,0,3),(33126,0,4),(33935,0,5),(33212,0,6),(33153,0,7),(32830,0,8),(32922,0,9),(33029,0,10),(33192,0,11),(32923,0,12),(0x7dde6a,0,36),(0xfc3dc,0,46),(0x335e17,0,47),(0x7203bd,0,48),(0x1446fb,0,58),(16535,1,1),(33144,1,2),(33227,1,3),(33220,1,4),(33123,1,5),(33064,1,6),(33273,1,7),(33210,1,8),(33294,1,9),(33193,1,10),(33160,1,11),(33303,1,12),(16457,2,2),(33401,2,3),(33252,2,4),(32475,2,5),(33081,2,6),(33263,2,7),(33480,2,8),(33375,2,9),(33313,2,10),(33150,2,11),(33421,2,12),(0x6a2815,2,36),(16535,3,3),(33127,3,4),(33597,3,5),(33185,3,6),(33120,3,7),(32954,3,8),(32983,3,9),(33054,3,10),(33153,3,11),(32982,3,12),(0x54eb0d,3,34),(0xce45a,3,36),(32075,3,47),(0x471852,3,48),(16579,4,4),(33321,4,5),(33221,4,6),(33133,4,7),(33057,4,8),(33082,4,9),(33121,4,10),(33166,4,11),(33069,4,12),(0x3894ba,4,52),(15858,5,5),(33330,5,6),(33070,5,7),(33804,5,8),(33489,5,9),(33492,5,10),(33167,5,11),(33468,5,12),(16645,6,6),(33146,6,7),(33165,6,8),(33069,6,9),(33173,6,10),(33208,6,11),(33090,6,12),(16573,7,7),(33200,7,8),(33163,7,9),(33224,7,10),(33171,7,11),(33166,7,12),(0x43f92,7,52),(16439,8,8),(32991,8,9),(33031,8,10),(33192,8,11),(32996,8,12),(16562,9,9),(33095,9,10),(33176,9,11),(33135,9,12),(16564,10,10),(33191,10,11),(33104,10,12),(16600,11,11),(33179,11,12),(0xb9065,11,46),(0xded32,11,57),(16562,12,12),(0x18abb,13,56),(1152,18,47),(32060,19,46),(37157,22,47),(0x236ba,23,47),(0x43835,24,34),(0x22673,24,35),(1219,24,40),(0x2db4c,24,52),(0x2598b,24,54),(0x5882a,26,47),(40192,26,48),(59739,28,47),(0x652c8,29,45),(0x62498,29,46),(0x88588,29,52),(0x235ce,29,56),(29610,31,46),(87560,32,34),(0x8a4b4,32,44),(20135,33,46),(0xafa4f,33,47),(0x22adc,33,48),(61121,34,38),(0x2946ae,34,48),(0xdcfa3,34,52),(0x1ca81e,35,47),(0x243b6,35,48),(0x2da175,35,55),(0xde2d8,36,44),(0x963e3,36,46),(0x911aa,36,51),(0x3740a,36,52),(5121,38,44),(29923,40,44),(57812,40,47),(60586,40,55),(0xd56a8,44,46),(54347,44,50),(0x5f010,44,56),(0x2a2c69,44,57),(0xa69b9,45,57),(0x1ebb4b,46,48),(0x32cf2,46,54),(0x92574,46,55),(0x464ef,46,57),(0x2ab4f,47,50),(0x36afc,47,52),(0x732ce,48,51),(0x129d2f,48,59),(0x1e7aa,50,56),(0x2f651,52,57),(0x65f5f,52,59),(0x74527,53,57),(0x47b86,55,55),(0x1c869c,55,57),(2453,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x19c53,![0,2,3,1,4,-2,-1,-3,-3,-2,0,0,1]),(71817,![2,-4,2,-4,3,0,-3,0,2,0,3,0,-1]),(701,![20,-1,-18,11,4,-40,3,-2,18,9,9,0,9]),(2905,![27,-24,-18,30,22,21,40,-21,5,-37,-3,0,-40])]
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
theorem conclusion : AffineWireTree.Solves t11176 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11176

namespace W113Vega13.C00.N11177
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11177.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x629ac599e7f29454384,0x1001010110021,[.raw 2 0x1f775fd 10 0x139022204012d020304]⟩,⟨2,0x3edbeaaaa0832559d00,0x1001010200110,[.raw 2 0x1f77fd7 23 0x137020532052f052c0a240a230420021f021d021c0f13]⟩,⟨2,0xf1d33aecf4fa4f9cfa,0x110102000110,[.raw 2 0x35dffd7 25 0x12d02053a0a3905380a3405330a2f0a2e0a2c062004171915]⟩,⟨2,0xb0ad49d8062169e3d6,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x22edfbdb789ad9c7a7e,0x110101000120,[.raw 2 0x35ddfdf 10 0x12d0201390222020306]⟩,⟨2,0xeeae85b4958b321a50,0x1001010111021,[.raw 2 0x1f7757d 10 0x1390222020306012d02]⟩,⟨2,0x17671c7ff9d1217baa4,0x1000210101100,[.raw 2 0x1ff775f 22 0x13a02012a01290128012701261421461d141a01af11]⟩,⟨2,0x1258090eadf12671fd2,0x10101200110,[.raw 2 0x3dddfd7 25 0x283814321930142e282d28241e231e22022108162d15012f02]⟩,⟨2,0x24dee436295ab0d8708,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0203040139022204]⟩,⟨2,0x392d5ab7bf424fdd104,0x2000110101100,[.raw 2 0x3fd775f 25 0x13a020f36143405300f2d0a2c0a230a220821020e0a0d2315]⟩,⟨2,0xa5450794db1acd0c50,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04013802]⟩,⟨2,0x1986bdd1a0fd4f5162,0x1112010000111,[.raw 2 0x15f7fd5 12 0x130012f012d020008013802]⟩,⟨2,0xad93c6d13efcad2e82,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020004013502]⟩,⟨2,0x257099d925c0a60a38c,0x110021000111,[.raw 2 0x35fdfd5 12 0x12e0201380130012f022408]⟩,⟨2,0x139c8d27b48a3666b0,0x110012000111,[.raw 2 0x35f7fd5 36 0x12e02283a018c3901d73873360f34193301af323230282d01be2c03274220321103ae1b]⟩,⟨2,0x15c0f50a3b6efb12670,0x1001012110001,[.raw 2 0x1f775fd 10 0x134020704012d020304]⟩,⟨2,0x1e0718ba9807540ae4,0x1110210000111,[.raw 2 0x15f7fd5 14 0x130012f012d022402000a013802]⟩,⟨2,0x20453d281201c8228,0x110102001110,[.raw 2 0x35dff57 10 0x12d0203040134020704]⟩,⟨2,0x88f36fead5b3a82594,0x1010010200110,[.raw 2 0x1df7fd7 12 0x13002240223060135020004]⟩,⟨2,0xb867db9c722aaa4df4,0x11012001011,[.raw 2 0x3d77f75 18 0x138012e012c06013a0134012f022d02040a]⟩,⟨2,0x319e792373d2392a0e0,0x1000110201100,[.raw 2 0x1fd7f5f 29 0x13a02012902b62314200a1e481d0a1c141a0a160a130a0e0a0d01cd17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11177.length) := [(0x1a37882ff34261a26930,0,15),(0x12bc056975964ffa5210,2,13),(0x28efb30d7a89c989ac0,2,15),(0x465ed2bd4e2331c54cc,13,44),(0x78d362eacd3532964f0,13,47),(0x2b6068553101b7b6048,13,52),(0xbac89a6d3127f4df10,14,47),(0x519e11682c84c57c800,15,32),(0xc8e424f457ea6ea67a8,15,34),(0x22739b3ea2b041eb40c,15,47),(0x7b8d649ba72fb80aeb8,15,48),(0x1f8c490eb1e9b0fdf080,15,52),(0xaa02a5490db84665048,16,46),(0xa0ed2b4a2f2451d0ba8,16,47),(0xb2d5d842b9b7a9412f8,16,48),(0x4efde2f08a0a888d2d8,17,36),(0x43c446c80543939e80c,17,54),(0x9e3103c666034112cc,17,58),(0x6cc2f464c5df6f89c36,21,47),(0x2f28232d20f7b2d724,22,47),(0x9383ac8de8730c22344,23,58),(0x2f7f2c5674a0a0eba5a0,24,34),(0x1ce87c52c44a4b76506,24,45),(0x3723d387752bb8585070,25,35),(0xad0dcca850d9a5d2dfc,25,48),(0x98012b8a3fe4009db5c,25,52),(0x6bc8648ab179728977c,25,54),(0x216828976209fa76048,25,56),(0xf74bff18e7592eb44e0,26,48),(0x1cf34ccc9760f5bf5a8,27,29),(0xc0332bef4c781437e0,27,36),(0x27d3ac93eb478e91a10,28,29),(0x956cf8541030078a58,29,32),(0xbc17d10a06199617948,29,34),(0x188e21f55d8a992560e0,29,52),(0x57e47d45652457cbf7c,30,48),(0xa636277b25902607d4,31,44),(0x62388d64f0a649db638,31,45),(0x402e60ab92b0d660d8,31,54),(0xea2af6bed561f2a47a0,32,34),(0x468f9fe1ba68d52500,32,40),(0x491403c865a6cd14de0,32,47),(0x5e6660f99d87b1db934,32,48),(0x53d244e285223a14d8c,32,54),(0x39e5a4d2222bbaadc38,33,33),(0xb185bc8bce03c16cbc,33,44),(0x85ed8cb9ca2745eac22,33,47),(0xb65bad7d31e499fab1c,33,48),(0x32b23388526087a69e8,33,58),(0x13db77ac59a2e04b828,34,38),(0x8421642db5b4eb401c,34,41),(0x153d910f2a0e8935030,38,44),(0x1285d2891d4a2909ba0,38,45),(0x3b5b618bc91f058228,38,58),(0x27c874bab9d197cf7e,39,44),(0x126ba5d7e05fe56ad56,39,45),(0x1102f2306025a667f0,39,56),(0xda41b7262a743e7bee,40,44),(0x25426c0187200246378,40,46),(0xdc4dbd2131946215f,40,47),(0x1a5a735fd2c84ab612,40,52),(0x29bbde0793d8afacade,40,56),(0x150314edfd280514620,40,58),(0xdb9f486f6f939f53ce,41,46),(0xb7819b7c07dfd6c3a,41,47),(0xea54802a9e52aea8f0,41,48),(0x15d5bcc3fbed902da0,42,46),(0x6d671b4284896343f96,44,44),(0x1d859f03ed89319b4581,47,47),(0x15ad056ba0d0aa75c372,52,57),(0x1e44c6514604f2fe2a6,56,56)]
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
theorem conclusion : AffineWireTree.Solves t11177 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11177

namespace W113Vega13.C00.N11178
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11178.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xddfb7a2a1d5153494e,0x110102000110,[.raw 2 0x35dffd7 10 0x12d0201340207020306]⟩,⟨2,0xe790df222f36cde52e,0x110101000210,[.raw 2 0x35ddff7 21 0x12d0205390a34052f0a2e052c0221021a06180f11]⟩,⟨2,0x317c5752d17a847fe4,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x67b7b1ae291b91a1c8,0x1001010111201,[.raw 2 0x1f7757d 21 0x5390a34052f0a2e052c0221021a06180f11012d02]⟩,⟨2,0x21f62c1f78d59805bf6,0x110102001110,[.raw 2 0x35dff57 10 0x12d0203040134020704]⟩,⟨2,0x41f22c17f2d1ced874,0x110110201110,[.raw 2 0x35d7f57 10 0x1390207020106013402]⟩,⟨2,0xec15900ef1cca0050e,0x1001010200110,[.raw 2 0x1f77fd7 25 0x1370205390538053201280a241e230a220821021f021d1e15]⟩,⟨2,0x14fb1b76147d71cd4ec,0x110110201100,[.raw 2 0x35d7f5f 10 0x1390207040134020104]⟩,⟨2,0x1a2c52cf29bef4600a,0x12011000111,[.raw 2 0x3df5fd5 12 0x1380130012e020008013602]⟩,⟨2,0x67ecdfaa06bd7e5ef0,0x110021000111,[.raw 2 0x35fdfd5 12 0x12e0201380130012f022408]⟩,⟨2,0x966ff2bf85a7625a76,0x110012000111,[.raw 2 0x35f7fd5 8 0x12e020138020c04]⟩,⟨2,0x136b8e486956069b824,0x1001210111000,[.raw 2 0x1f7757f 14 0x1380130012f022408012d020004]⟩,⟨2,0x6f52317d0011677478,0x120110101100,[.raw 2 0x37d775f 14 0x1390207040134012d012c020408]⟩,⟨2,0x17c3c618f76b82ca9a8,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013902]⟩,⟨2,0x118274ad8b2c9d9a94c,0x120100111100,[.raw 2 0x37df55f 8 0x139020404012b02]⟩,⟨2,0x2b6510852a6af81840,0x21011001011,[.raw 2 0x3f75f75 18 0x138012e012c06013901320130020b02040a]⟩,⟨2,0x9be5450984215940d6,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020139020404]⟩,⟨2,0x137198ce26c22dac52,0x110100201100,[.raw 2 0x35dff5f 22 0x13902012a01290128012701261421141a461901af11]⟩,⟨2,0xa8893c57037b7ce20,0x120100101100,[.raw 2 0x37df75f 29 0x1390205380a3223300a2e0f2c01280c210420021d0e190418060d3219]⟩,⟨2,0x44d7477861b8969b6,0x1120100110100,[.raw 2 0x17df5df 18 0x13901320130020b02040a0138012e012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11178.length) := [(0x2b645e04ca3cc7648c8,7,52),(0x28e3d82ddb9c2931962,13,44),(0xf6a5c664d0db56fff8,13,48),(0xf090cfd3e6a83b308,13,52),(0x15aa36a80f607cea908,14,29),(0x2c293076305f8293568,14,36),(0x2773e17603b49717bfa,14,44),(0x2f93a7fe3528a437404,14,54),(0x8c2a77e7fa641339f0,15,24),(0xf2bfa503b16f37b19c,15,33),(0x24d4f220a34aab5b6d0,15,47),(0x6b1ef65166c86378a14,15,57),(0x681aa83380f0e4ce4,16,33),(0x103ffdf45112a369a5c,16,48),(0x1ed3159c01d0c24be1e,17,48),(0x37ab10d2ac1e12468e6,17,54),(0x1f0fc09a85759c633a,18,44),(0xb1371a08236b9989c,18,47),(0x46eb6037da1deebb20,19,46),(0xf6a5c664d0db56fff8,19,48),(0x3355298a43197cb32f8,20,46),(0xc969b71aacbed41384,22,36),(0x91dc651ef6e40fbe,23,46),(0x2e8ee4d7fcedc440fa4,24,29),(0x5e36bfcd477ec275378,24,34),(0x7d133cf961f4281a078,24,36),(0x4e5e2898c2bf8a2b98,24,40),(0x48f1ecea1e8ecc0bfaa,24,44),(0x476f0075a6f0b9c3aa,24,47),(0x32255d03491a304a3c6,24,48),(0x4121fbaf9701472e570,24,50),(0x8e3f4e7987f74b32bee,24,57),(0x52368c7754e4396a834,25,52),(0x2986e51de2cc2986192,25,56),(0x119d913a1bb30254188,26,26),(0x2e479b2dbca438fad0c,26,47),(0x569bfb0ff7931999d58,26,48),(0x18a7b451f755d4354ac,26,54),(0x1a4c4c589e6347c381c,26,55),(0x8a604efe84a248df0a,28,46),(0x3491d4cacb6553fb6c,29,40),(0xc947fa798e044022d0,29,46),(0xc579db488ccbd7e0fe,29,47),(0x7e0bd0b8166198d276c,29,52),(0x3b02bea62c3b5def292,29,57),(0x23fafbd7111aff34f04,31,44),(0x5cc81d960d677ccf3e,31,46),(0x32b7790c65e6fe02c32,31,57),(0x3fae6b0250b7db7c080,32,57),(0x238701308c5fa94d990,33,33),(0xe7b1deb2ddc2dbcb8c,33,36),(0x2d35127d2cbd994725a,33,45),(0x3da29fa74371023c982,33,46),(0x55a8a25c5fb1c4ce43c,33,54),(0x368cf4639ed8f0c1a6,36,40),(0x3bee1893cb2b104becfe,36,52),(0xddd6db069951fa583,38,44),(0x2ec01821924a3861f2,39,48),(0xd2603356da843c653,39,56),(0xae9d9a435b294306fd,40,44),(0x42b81b33dcc3068dd7,40,47),(0x1192bf3606485c12a7,40,56),(0x550b7fc77181800a8a,40,57),(0x4061d1804fa3057e3c,41,46),(0x2c3d204d5833aa089,42,44),(0x443b8926dcc7373712,42,46),(0x5553f98517837476589,44,50),(0x2050539ee981826f2c5,45,51),(0x5076e3a7b57622e6947,47,50),(0x1738a5e72add8ab2fa6,51,51),(0xb0c58b6a199ff1316ac,52,53),(0x254377e569e9152d883,56,56)]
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
theorem conclusion : AffineWireTree.Solves t11178 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11178

namespace W113Vega13.C00.N11181
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11181.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x394beedd2eeeb37a0,0x1001010111201,[.raw 2 0x1f7757d 30 0xa3955380a370a2f552e0a2c02280a230a22181a2218061701aa19012d02]⟩,⟨2,0x1ebe93b028a74f07c,0x1001012111001,[.raw 2 0x1f7757d 12 0x13701340133020708012d02]⟩,⟨2,0xf0a0832b5b2fc280,0x1021010111001,[.raw 2 0x1f7757d 27 0x23392337232c01281e220820021d021a08190a16020f3c17012d02]⟩,⟨2,0x332bff72745a042c,0x110102000110,[.raw 2 0x35dffd7 12 0x12d02013701340133020708]⟩,⟨2,0x7fc29ebe4a8c29a34,0x110101000210,[.raw 2 0x35ddff7 30 0x12d020a3955380a370a2f552e0a2c02280a230a22181a2218061701aa19]⟩,⟨2,0x168437936edf7b218,0x1001012110001,[.raw 2 0x1f775fd 12 0x13402070401370133012d06]⟩,⟨2,0x7e7340a32b53bb58,0x110102001110,[.raw 2 0x35dff57 12 0x1370133012d060134020704]⟩,⟨2,0x2e5f4f22b93d94fc4,0x110110201110,[.raw 2 0x35d7f57 14 0x1370133012d022202070a013402]⟩,⟨2,0x49587fa73291ad4b0,0x2000110111100,[.raw 2 0x3fd755f 18 0x139013701330224080134012d012c020b08]⟩,⟨2,0x3e63ddf8b4a0df540,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013702]⟩,⟨2,0xc4ebbffee4f02d24,0x1001010120110,[.raw 2 0x1f777d7 8 0x139020104013702]⟩,⟨2,0x2b85ae538126a357a,0x110011000211,[.raw 2 0x35f5ff5 23 0x12e020a380536053305320a2d052c0220021d06181413]⟩,⟨2,0x6cad8f657e73b6a4,0x110021000111,[.raw 2 0x35fdfd5 12 0x12e0201390135012c022408]⟩,⟨2,0x11e9f41eadd1efe76,0x110012000111,[.raw 2 0x35f7fd5 14 0x12e02013701350133013201300a]⟩,⟨2,0x88e039477497e27c,0x1001120111000,[.raw 2 0x1f5f57f 12 0x1390135012c022408012e02]⟩,⟨2,0x2096f5478586ffa00,0x1001002110001,[.raw 2 0x1f7f5fd 12 0x1340201370133012d020708]⟩,⟨2,0x21be60b8f8f0885c,0x1021011000011,[.raw 2 0x1f75ff5 14 0x12b02013902370133012d02220a]⟩,⟨2,0xc33b64d5f5ac494,0x2010011000111,[.raw 2 0x3df5fd5 14 0x137013301320130012e0a013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11181.length) := [(0x24429cbc15b8666e20,13,35),(0xcbf1f918e634ebda8,13,44),(0x196098048f8c5d0c8c,13,45),(0xa4e4c265065d654b8,13,54),(0x49bf30e21a9ffdc0c,13,56),(0x285b63ffea0f1d278,14,36),(0x8a5b255d48ba1a1ec,14,44),(0x115943a9283bb86d6,14,46),(0x8eebc593c7dbb1180,15,34),(0x8b9aafab54454e848,15,44),(0x8973d11cc4768c430,16,35),(0x882183cf895c32ce8,17,45),(0xa444aa071a7930efc,18,48),(0x502ba7fa725b067d4,18,57),(0xf4961bc444c654f6c,19,47),(0x12e090f0851e4b308,19,57),(0x1494bc9924bb73f274,22,57),(0x187f5827549cb6e600,24,34),(0x5ab5e14712b8d5f4,24,40),(0x296956367bd8329b0,24,57),(0x2130c9734d27843d8,25,25),(0xdbb3231af4f379b70,25,35),(0x6616ab9f3f972832c,25,52),(0x14d9d163986784fd0,25,54),(0x92397d136fb83b68,26,35),(0xb36178389fb5dd00c,26,44),(0x844a80eb01fa4d044,26,47),(0x23c935cfa503acc278,26,48),(0x14a56c60aa65cb1ad8,26,54),(0xd9ff0775ac64a6b14,26,55),(0x124fd6ec40b337b54,26,57),(0x15e53b622e4518c278,27,34),(0x5b26f828c20adec50,28,48),(0x21bfd8d5363b9ebb4,29,46),(0x3727c1b9210735fa0,29,47),(0x679b793bb341a5b98,29,48),(0xa967383a7d0d4e1e8,29,52),(0x790f5cc9a90e9cb74,29,56),(0xc425f226db00e2f70,30,44),(0x27113f9a3127fba8,31,34),(0x5874fee58d6ecd638,31,36),(0x343684cd1cfe67ac,31,44),(0xb6c4056fa82189742,31,46),(0x1eb405fe7d35633a10,32,35),(0x15eaa810a8b741896c,32,54),(0x2651a1a672edc79a50,33,35),(0x10e91f11f5b91fb510,33,36),(0x618fca628e958239c,33,45),(0x5ae6b3361b0f4b6b8,33,48),(0x34d92f3e794e57c7c,33,54),(0xe470fd6fdc9ad96cc,33,55),(0x15095ecf02a1823fc,34,38),(0x697d8c49f4e74f4,34,42),(0x5cf05febae6ddfccd0,35,51),(0x220d680e91f4edcfc,36,38),(0x90f741e249b25749d4,36,56),(0x34761f51849c3e2c,38,44),(0x146de5f414ee99b42,38,45),(0x124103e596bf22e88,39,45),(0x208b657bf14ad56e,40,40),(0x46c54c5a1ee0c230,40,44),(0x62b6b7b6fb9be7f8,42,46),(0xea2c43471d7746d8,42,57),(0x6bee0efe0a872d9e9,44,46),(0xbf4335ec7741f07de,44,47),(0xae6157e65d83da79e,46,46),(0xd8267db2060fc2161,46,47),(0x366a8b4f56b40bcbe8,47,56),(0x68a01289c05f197ca,48,56),(0xb1be0200bf725c694,50,55),(0xb07abfedf1f2ee8be,51,53),(0xc4bcef08cdb0a26fa,55,56),(0x905be34b5089dcef2,56,57)]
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
theorem conclusion : AffineWireTree.Solves t11181 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11181

namespace W113Vega13.C00.N11183
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11183.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x491f1f7408d13d1a,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x65752dbe9bfc9be6,0x110102000110,[.raw 2 0x35dffd7 14 0x12d02013a01350132012e012c0a]⟩,⟨2,0xde04ed8d22602e14,0x110101000210,[.raw 2 0x35ddff7 30 0x12d0255380a370a2f552e0a2c02280a230a22141a04192618021701a019]⟩,⟨2,0x247a16a99e6d0108,0x1001012111001,[.raw 2 0x1f7757d 14 0x13a01350132012e012c0a012d02]⟩,⟨2,0x81a2e23b5c117f3a,0x1021010111001,[.raw 2 0x1f7757d 29 0x2d3a6e3705343730052e0a2c022814236e221419061812166e19012d02]⟩,⟨2,0xc9648c71e2eee936,0x2000110111100,[.raw 2 0x3fd755f 14 0x13a0224040134012f022d012c08]⟩,⟨2,0x9cbe822b8058c5e4,0x110011000211,[.raw 2 0x35f5ff5 23 0x12e020a380536053305320a2d052c0220021d06181413]⟩,⟨2,0x153043496b0d2a40,0x110102001110,[.raw 2 0x35dff57 12 0x1370133012d060134020704]⟩,⟨2,0x23cf12c062c4b3a0,0x110110201110,[.raw 2 0x35d7f57 14 0x1370133012d022202070a013402]⟩,⟨2,0x4c9b3dde223057a2,0x1021011000011,[.raw 2 0x1f75ff5 12 0x12b02013a0137012d022208]⟩,⟨2,0x122bce694ce4c7a,0x1001012110001,[.raw 2 0x1f775fd 12 0x13402070401370133012d06]⟩,⟨2,0x897bb44723bbed96,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013702]⟩,⟨2,0x47b184f74fbda9f6,0x1001002110001,[.raw 2 0x1f7f5fd 12 0x1340201370133012d020708]⟩,⟨2,0x11d451cfcda24926,0x2110110001110,[.raw 2 0x35d7f57 14 0x13a012f022d012c02240a013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11183.length) := [(0x4ee895c102c2839e8,0,46),(0xc36f447a4d34924,13,26),(0x3f5a17ad11145b74c,13,35),(0x208a2341935054158,13,44),(0x1d124ee4c3bb04e3e,13,45),(0x1634876bd1683161a,13,54),(0xb21147e83da5407a,13,57),(0xe76ca1e22c6a34ac,14,48),(0x1d1836ccc0005d5e0,15,34),(0xfeee86a6e19f05fe,15,44),(0xdf54d99a836d796,15,48),(0xd2737201e1d5bb64,16,35),(0x55e8e463c4bb911c,17,45),(0xbf5b1bc6fe80a664,17,48),(0x5fc83016a33899e4,17,54),(0x147f30b21a1965424,18,48),(0x2b4c2ab80f3298ee,19,46),(0x1a785f6d1fcde60a4,19,47),(0x754cc887768ee1034,24,34),(0x131b93067d50d7ba,24,40),(0x560d52712b16b9ec,25,25),(0x30392af284c86fe40,25,35),(0xdcadb276bc88f69c,25,44),(0xb90d0e2d4d7d7f54,25,52),(0x19c3402350d4bb9c6,25,54),(0xd8d200f758a53650,25,55),(0xd8c3e195ed70acf4,26,47),(0x5c0a237a95b2302fe,26,48),(0x13e0a04acab39dc76,26,54),(0xe8db1ffdcaef2f7a,26,55),(0x28a64a6b12ce35470,27,34),(0x1001ab8322f59bf2a,28,48),(0x17923bbcef0f42cc0,29,46),(0x1a094cf5f7be21ba8,29,52),(0x1630b56aad4cc4850,29,56),(0x945150d970cb52e8,30,57),(0x6648e072d3e0f350,31,36),(0xad537592ad1a113c,31,46),(0x24dc29a431317004,32,45),(0xe929a04bc1d738c,32,48),(0x18fd11bf147b358ba,32,54),(0x719ceccc80ede3220,33,35),(0x1992381cb4f83cd4,33,36),(0xf1a99969942a1e5c,33,45),(0xa0830a2a54a13e64,33,48),(0x147e6bd0ac5231b96,33,54),(0x24f71e76a17b12ff2,33,55),(0x419763ae65ff8a02,34,38),(0x14219ba2b766d6a6,34,40),(0x262999552223a2098,34,56),(0x1406a15e9a0b58612c,35,35),(0x208fb8467519ea80c,35,44),(0x407ede19a9fa152c4,35,51),(0x1e7ef7a172e46ef0e,35,54),(0x9426bd5355b5b65e,35,57),(0x50fa481be3bc1f334,36,46),(0xb31b1c230a6910974,36,55),(0x15aaa544760ca8297a,36,56),(0x3b016e187150559,40,40),(0x2b0b117bd8b4f9,40,42),(0x6e01a6a8d117f9e,40,48),(0x1e287a0264463279,42,46),(0xa9019a83df2f078,42,48),(0x25217071f3ac70468,44,46),(0xa6a5310c84d29462,44,58),(0xb50944b8f086be90,46,46),(0x1d3766cadcbcdaccc,46,47),(0x22176c6506bbf1d6b,46,57),(0x1ff6c623e2364c09,47,50),(0x988fed5b45f253995,47,56),(0x2039e9d5f77bf6fef,47,57),(0xd847c0b08c8c72c4,48,56),(0x11db16c60eb649519,51,53),(0x969b05ff516be076,52,52),(0x734341248b859470,52,53),(0x1d628548a806548d9,53,57),(0x478b05d16f66fdef1,57,58)]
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
theorem conclusion : AffineWireTree.Solves t11183 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11183

namespace W113Vega13.C00.N11184
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11184.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0xd31c90a0720,0x110102000110,[.raw 2 0x35dffd7 12 0x12d02013701340133020708]⟩,⟨2,0x2c3a61c60e84,0x110101000210,[.raw 2 0x35ddff7 30 0x12d0255380a370a2f552e0a2c02280a230a22141a04192618021701a019]⟩,⟨2,0x5dfdada30d6,0x110011000211,[.raw 2 0x35f5ff5 23 0x12e020a380536053305320a2d052c0220021d06181413]⟩,⟨2,0x909187ff9c,0x110211000011,[.raw 2 0x35f5ff5 25 0x13a0207040a380536053305320a2d052c0220021d06181413]⟩,⟨2,0x87277744a84,0x2010011000111,[.raw 2 0x3df5fd5 14 0x137013301320130012e0a013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11184.length) := [(0x10bdac817ebc0,7,51),(0xb605e40ff8a2,7,52),(0x2f44e47326a4,13,36),(0x17a272399352,13,53),(0x61d96cb5ce6,13,54),(0x23a550314ed0,14,54),(0x11bc9022b43e,15,46),(0xeb5652a23a2,15,47),(0x49ccc65275ec,16,46),(0x2da18337bd3b,17,48),(0x1c25c17f1716,17,54),(0x656f8a3a890,18,54),(0x58ae73f0bc0,19,35),(0x72559b85c3d,19,48),(0x24438941b80b,20,48),(0x1a922259aeb0,20,55),(0x339c4929c9a3,21,48),(0x1432c23f0e9a,22,47),(0x7269819a4ae,22,54),(0xbf52e992ac1,23,48),(0x2efb0201b5e,23,55),(0xa956a267dbf0,24,24),(0x644500e60ad8,24,32),(0x230c7be3c830,24,34),(0x7a2491bb39f8,24,35),(0xb3731e27d8,24,40),(0x4e99835d6bb2,24,46),(0x1040a578f09d8,24,47),(0xa3d9951d70be,24,48),(0x22e361e813452,24,58),(0x29b9fd341ae4,25,35),(0x12bda3bbb2b4,25,36),(0x2e48c38af2d4,25,48),(0x95ed1ddd95a,25,53),(0x3186fd0176e6,26,47),(0x660be474102f,26,48),(0x47b0d4e05f2,26,54),(0x4453c706c16a,26,55),(0x4bdb1887020,27,46),(0x56cba4ecba0a,29,46),(0xeb5652a23a2,29,47),(0x2f44e47326a4,30,35),(0x46c408318518,31,55),(0x14dcfe9a0d72,32,58),(0xa249d8a9bff4,33,35),(0x3b22b25de3cc,33,45),(0x1405189f73a2,33,54),(0x1c5fb9806f44,33,55),(0x5dd64a8734b6,34,46),(0x89a2b08894ba,34,47),(0x157ebd362158e,34,56),(0x103a95aa9332,35,39),(0x103a95aa9332,35,41),(0x86beb018d76,36,39),(0xc393c10d9800,36,51),(0x146ec43c73c48,36,52),(0x855eb42ec42,38,48),(0x6d52d80acf1,38,55),(0x8871bde50e5,38,58),(0x14cafdc3a03,39,45),(0x435f580c6bb,39,53),(0x504535b450,39,54),(0x15de0b41fcf,39,55),(0xba7ddab6908,40,58),(0xf74ea60630,41,47),(0xb19b1c20b63,41,55),(0x459778d7fed,42,46),(0x137073624a,42,47),(0x1b2c6c8dae5,42,48),(0x12d536f1bc8,42,55),(0x8871bde50e5,42,58),(0x61c9e086cc00,51,53),(0xa37621e39e24,52,53),(0x111c2008dc7d,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11184 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11184

namespace W113Vega13.C00.N11185
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11185.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x98395b714945d7074c48,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x32fda1efff546b81170f4,0x110101000120,[.raw 2 0x35ddfdf 25 0x12d020f380a370a36053505320f2c0a230a22101a04192815]⟩,⟨2,0x111e3381d3bfd5bf1f7a4,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x749e84476cd35982639c,0x1001210111001,[.raw 2 0x1f7757d 21 0x532052f052c0a22021f021d041802170f11012d02]⟩,⟨2,0x1adc779877cd343d1a6e0,0x1001010102110,[.raw 2 0x1f777d7 6 0x13302013702]⟩,⟨2,0x16eee4d4d23d356623b9e,0x1021010111001,[.raw 2 0x1f7757d 33 0x1af370a346e300a2e142c0428018223018222121a16191e18121601af19012d02]⟩,⟨2,0x23a75e54e5c0d47efb762,0x120101011001,[.raw 2 0x37ddd7d 28 0x137020881300b2a03290b2707b62201dc201e1a01be196e160a9413]⟩,⟨2,0x28f1c89a439a911ec5f2,0x110012001111,[.raw 2 0x35f7f55 14 0x1370133012e0601350132013006]⟩,⟨2,0xa5c7798371fa1ab497a4,0x110101012001,[.raw 2 0x35dddfd 6 0x13702013302]⟩,⟨2,0xc89aa8af9c2d40005b7a,0x110102001110,[.raw 2 0x35dff57 34 0x1370133012d0619380a376e340a2f552e0a2c02280a230a2218192618021701a019]⟩,⟨2,0x965f485babdb3f20ccee,0x1021010100110,[.raw 2 0x1f777d7 28 0x881300b2a03290b2707b62201dc201e1a01be196e160a9413013702]⟩,⟨2,0x1775d6c60c09dc6b6856a,0x110021000111,[.raw 2 0x35fdfd5 25 0x12e020f380a370a36053505320f2c0a230a22041910182815]⟩,⟨2,0x48abdfeab0f1a40abc88,0x110012000111,[.raw 2 0x35f7fd5 14 0x12e02013701350133013201300a]⟩,⟨2,0x2592385f750f79150be84,0x210011000111,[.raw 2 0x3df5fd5 6 0x12e02013602]⟩,⟨2,0x5e9a255bf6ff210648c0,0x120011000111,[.raw 2 0x37f5fd5 23 0x12e02053605350a320a300f2c0a220620021d02180f13]⟩,⟨2,0x18caee4a60fa3283d1ede,0x1001012100110,[.raw 2 0x1f777d7 21 0x538233423331e2e1e2d01270a190c183c11013702]⟩,⟨2,0x129c462197675d6c70b00,0x1001012110001,[.raw 2 0x1f775fd 34 0x19380a376e340a2f552e0a2c02280a230a2218192618021701a01901370133012d06]⟩,⟨2,0xc5c4f71e08606d6c1292,0x1001120111000,[.raw 2 0x1f5f57f 25 0xf380a370a36053505320f2c0a230a22041910182815012e02]⟩,⟨2,0x17ffce8620ccefb1ced24,0x2010011000111,[.raw 2 0x3df5fd5 14 0x137013301320130012e0a013602]⟩,⟨2,0xd6bc6bdf0e0fb3a20b2a,0x1001002110001,[.raw 2 0x1f7f5fd 27 0x1340228380a3728330530052e01260c2102200e1f021802114b17]⟩,⟨2,0x5d1c90494ca420c427dc,0x1021001000011,[.raw 2 0x1f7dff5 33 0x134012d012c060f380f370a300a2f0f2e28220a20021f021d041a0a18020f2319]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11185.length) := [(0x15125e03478790ef5ba40,13,26),(0x25912c7ffd769fa2c9af4,13,33),(0x20993cb390864a3ec4632,13,44),(0x39c9c4401736a0dbd5c74,14,47),(0x4273574ab15cacb9c190,15,24),(0xf485652adc5f050b0f68,15,31),(0x33260520119adf947df5c,15,36),(0x1c96a6cb1713c87d0bcd0,15,46),(0x12f2c94588c1fd31d2a4,16,24),(0x17b12d4d0c7eaf38ec260,16,26),(0x5ae61b87bc0d643bbda68,17,34),(0x6940d5b78c5836bd855ba,17,45),(0xa623f2057cd5938dd61c0,17,54),(0x46b6b2b2ae339f7b5f438,17,56),(0x1b04951f98718bc9878ba,19,45),(0x253af15c57f68b1223e1c,19,48),(0x237dc8a5e6f4a9dc7ed8,19,54),(0x1478bac1a9332f92ce610,20,48),(0x1f9a8f568880d4333e6d8,22,47),(0x4a7c64bdcecefb62691f6,22,56),(0x1219d754934d3c36e3526,23,48),(0x206da0d4ce7bd5d45247a,23,52),(0x2b4023444147c25cbf9bc,23,56),(0x2a6db6daca3d86ff7ed44,24,24),(0xbe438bdbf1c6058cc4bb8,24,34),(0x15148bf4d5827aeae5b8,24,40),(0x1796bf84fe97e2869f36,24,42),(0x5524a79201815fe585072,24,48),(0xf3eb1b48dfefdf03ca4e,24,50),(0x8695861cf955bef8711e,24,56),(0x27afeceb83e964a4f274e,25,44),(0x579167c9d584d8a4b7d3a,25,52),(0x10ea04613fb5b0f69a6a8,26,33),(0x3ebbb5866eccc814f6f60,26,34),(0x145a403ba9afc219785770,26,35),(0x96ff664fb32df11593060,26,47),(0xff5bb25e33106e116e8dc,26,48),(0x987dcd945a6b84081bf74,26,54),(0x160d180929a7955731810,27,34),(0x1993029008cd6fca3efae,27,50),(0x9bd740caac81e12ec4970,27,56),(0x3804f9ca893000177ee6,28,44),(0x283bb0a977d4527abbd1a,28,56),(0x7863c67ec40caaa20d22,29,44),(0xb068c0494d3caab98c08,29,54),(0xa9a1ddd60213500a24c4c,31,34),(0x45a93503b7bb09a513198,31,48),(0x5ba6d33ba14bb0515fdf2,31,56),(0xf785dfaa5c35498e5a98,33,33),(0x4e0d264f378c1cad1391c,33,48),(0x51be7ea336ab40b913ca,33,50),(0x459af548772c1435d87f6,33,54),(0x3a07ebc8771e0e9851518,34,38),(0x1df340b20762f0a55fee8,34,42),(0x1842036570af98bc6fdf0,35,39),(0x8ccb90b01b60fc6e52dc,36,38),(0x1288de1aad3179e8cb28,36,42),(0xbb6c42c1d9f2ddcabaa3,38,44),(0x625319339ae195bfc2aa,38,55),(0x14643f71539fb6e301890,39,48),(0x133fafc5ea6f25ffae857,39,52),(0x570e417e41b644566a38,39,55),(0x115fb0c3fae6e15a1ce05,39,56),(0x297a7f33f02f363cac01,40,44),(0xf5273af5c9b030f8d83b,40,52),(0x7490a39023880c2910c6,40,55),(0x86afd0f3c458c403b894,41,46),(0x724868f6282c53a5350e,41,47),(0x1a0579898a8b5b065df31,41,52),(0xdd899070a4f872c8040b,42,47),(0x19dfde31b5b0cf83b6a09,42,48)]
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
theorem conclusion : AffineWireTree.Solves t11185 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11185

namespace W113Vega13.C00.N11187
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11187.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x24e10,0x110012000111,[.raw 2 0x35f7fd5 12 0x12e02013501320130020308]⟩,⟨2,0x2f2d6,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d02013701330132020308]⟩,⟨2,70334,0x1001010110021,[.raw 2 0x1f775fd 12 0x1370133013206012d020304]⟩,⟨2,71689,0x1010012000111,[.raw 2 0x1df7fd5 8 0x136020c04013502]⟩,⟨2,63919,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020004013502]⟩,⟨2,0x2263c,0x1001210111001,[.raw 2 0x1f7757d 21 0x532052f052c0a22021f021d041802170f11012d02]⟩,⟨2,71700,0x1001010111021,[.raw 2 0x1f7757d 12 0x13701330132020308012d02]⟩,⟨2,13996,0x110102001110,[.raw 2 0x35dff57 10 0x12d0203040134020704]⟩,⟨2,62628,0x110112001110,[.raw 2 0x35d7f57 10 0x12d0207020306013402]⟩,⟨2,32107,0x120110111100,[.raw 2 0x37d755f 25 0x537053605350a220220021f0218040f0f110134012d012c06]⟩,⟨2,0x1f5d8,0x1021001000011,[.raw 2 0x1f7dff5 25 0x134012d012c060537053605350a220220021f0218040f0f11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11187.length) := [(14872,0,0),(29737,0,1),(29435,0,2),(29871,0,3),(29160,0,4),(29267,0,5),(29621,0,6),(29708,0,7),(29381,0,8),(29393,0,9),(29538,0,10),(29493,0,11),(29674,0,12),(0x46df07,0,36),(0x246197,0,47),(0x6ab343,0,48),(0x1b85c1,0,55),(14917,1,1),(29396,1,2),(29988,1,3),(29085,1,4),(29262,1,5),(29620,1,6),(29723,1,7),(29369,1,8),(29381,1,9),(29537,1,10),(29508,1,11),(29691,1,12),(14731,2,2),(29426,2,3),(29639,2,4),(29628,2,5),(29473,2,6),(29439,2,7),(29546,2,8),(29597,2,9),(29465,2,10),(29506,2,11),(29487,2,12),(0x4e99c6,2,36),(0x267025,2,55),(15052,3,3),(28903,3,4),(29096,3,5),(29733,3,6),(29813,3,7),(29293,3,8),(29274,3,9),(29561,3,10),(29490,3,11),(29769,3,12),(0x81b082,3,35),(0x24dd4f,3,36),(0x82651,3,55),(15038,4,4),(29856,4,5),(29325,4,6),(29194,4,7),(29715,4,8),(29686,4,9),(29460,4,10),(29513,4,11),(29248,4,12),(14867,5,5),(29381,5,6),(29308,5,7),(29642,5,8),(29608,5,9),(29467,5,10),(29506,5,11),(29316,5,12),(14796,6,6),(29597,6,7),(29440,6,8),(29421,6,9),(29539,6,10),(29512,6,11),(29579,6,12),(14849,7,7),(29389,7,8),(29416,7,9),(29522,7,10),(29489,7,11),(29672,7,12),(14786,8,8),(29565,8,9),(29474,8,10),(29497,8,11),(29413,8,12),(14782,9,9),(29480,9,10),(29485,9,11),(29408,9,12),(14756,10,10),(29507,10,11),(29536,10,12),(14751,11,11),(29495,11,12),(0x155793,11,45),(0xcf16f,11,52),(14823,12,12),(0x10ddad,13,34),(0xdbcfc,13,44),(0x33840,13,45),(0x2bb92,14,47),(75628,15,54),(0x1d2e4,17,45),(93324,18,44),(32372,19,52),(0x15a133,24,35),(0x5ddd1,24,44),(6264,24,48),(0x47047,25,45),(0x22c38,25,52),(0x310c5,26,45),(0x9d53a,26,47),(0x571b9,26,48),(1086,27,40),(0x8dcd8,32,34),(0xb8ff2,32,36),(0x3092b,32,55),(15103,33,55),(0x595748,34,36),(15155,34,40),(0x1de07e,34,48),(0x6dbc2,34,54),(0x2dca3f,35,35),(0x167fa5,35,51),(0x2105f2,35,53),(0x18b3a2,35,54),(0x20e989,35,55),(0x412b4b,36,54),(632,40,44),(16006,40,51),(12218,40,53),(36556,40,54),(0x35655,44,46),(0x87560,44,47),(0x149230,44,50),(0x391c1,44,52),(0x15d3dd,44,53),(0x6fbaa,44,54),(0x107805,45,45),(0x36586,45,51),(0x27218d,45,52),(0x4ca94,45,53),(46198,45,55),(11562,46,46),(0x8ced8,46,47),(0x34e65,46,48),(0x7607c,46,55),(0x1c81e8,47,50),(0x498cc,47,54),(0x769b6,48,48),(0xc053d,48,51),(0x118827,48,54),(0x273471,50,52),(0x155e8c,50,53),(0xf08c9,51,52),(0x88e6d,52,52),(0x4c3d5,52,53),(0x1d5a94,52,55),(0x11fab5,53,55),(0x127d23,54,54),(0x2a7f2,54,55),(64496,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(93791,![0,2,2,1,4,-1,-1,-3,-2,-2,0,0,3]),(45154,![1,-3,0,0,0,-4,0,-2,3,3,1,0,2]),(748,![23,28,-7,40,-38,-25,13,20,-13,-13,4,0,17]),(71988,![2,-1,-3,3,2,0,4,-3,0,0,0,0,-4])]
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
theorem conclusion : AffineWireTree.Solves t11187 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11187

namespace W113Vega13.C00.N11189
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11189
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11189.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1ed7b75e8f4d05dbea,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x7914de0df9518c68a,0x110102000110,[.raw 2 0x35dffd7 32 0x12d02193701963619357d347d2f02280326321914181e170a0d03f40302f719]⟩,⟨2,0x9c08ae4c4592f2932,0x1001012111001,[.raw 2 0x1f7757d 32 0x193701963619357d347d2f02280326321914181e170a0d03f40302f719012d02]⟩,⟨2,0xab1237443204bcaf6,0x1001210111001,[.raw 2 0x1f7757d 21 0x532052f052c0a22021f021d041802170f11012d02]⟩,⟨2,0x114863089f3162afb2,0x110102001110,[.raw 2 0x35dff57 10 0x12d0203040134020704]⟩,⟨2,0x1cd9cff485dfe8d26,0x1021010111001,[.raw 2 0x1f7757d 33 0x50365034372f01a02c022832235a2224201c1d061a041920181c0f01b91b012d02]⟩,⟨2,0x29ad31d5508b1e81e2,0x2100100111100,[.raw 2 0x37df55f 6 0x13802012b02]⟩,⟨2,0x24140fe1159af7e990,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013802]⟩,⟨2,0x9340aca9484a2107c,0x2010010001111,[.raw 2 0x3df7f55 16 0x1380136012c06013501320130020b08]⟩,⟨2,0x1ed4c6108cd70c4d0,0x1010010002111,[.raw 2 0x1df7fd5 10 0x1380136012c06013502]⟩,⟨2,0x9b6e50f938febf9ba,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020004013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11189.length) := [(0x1fcf2f73c0c94c37d8,4,13),(0x46c218f5d48122fe44,4,32),(0x207bb832d282850530,13,35),(0x3a4c91e33533494e40,13,44),(0xd07f6bfe614cfbf32,13,53),(0x280a010253ea58e878,14,34),(0x5b384a61161af0b760,15,34),(0x4e6a3c31aca4b96e6,15,54),(0x4acd266be0b681a42,17,53),(0xaa586ab6c44ab538c,18,24),(0x12feaa5c8830a5fce6,18,47),(0x62673251a0f4b0030,19,47),(0xd3d13e2cd7063c30,20,54),(0x2800f3798bb2976f70,21,54),(0x8173bada8df1cbfc0,22,34),(0x478ac1c941452c5b58,22,54),(0x3cec4228ea58766ac,24,24),(0x21dc4b5e2b9005badc,24,27),(0x97da22aed2c13731ec,24,34),(0x3636ffe9c5f32fbde4,24,36),(0xefe87783efb4a488,24,40),(0x923fe73f3586627d3e,24,47),(0x556014ae64b2118c5a,24,50),(0x15fcf84717609ede7c,25,25),(0xebb1397cba9e84e0c,25,29),(0x15fcf84717609ede7c,25,32),(0xe0fa61271af23d7824,25,35),(0x8812e2d75814d08132,25,44),(0x3926afc2916d9c21f8,25,52),(0x4103c69ec606c5c648,26,34),(0x98377ee3bcc14409c0,26,44),(0x8bcbc328a3c661410a,26,45),(0x1ca9ac4adfbae78766,26,56),(0x1cf1eca124a064b8cc,27,34),(0x2344847956ef776e50,28,34),(0x5c1325f0c86b11cec,29,29),(0xc06bb29295059cfc0,29,32),(0x62882820dc19a67e,29,40),(0xd95904bb92bf710a,29,41),(0x4ff57710867f807456,29,46),(0x7441d1ac86c7b21b0a,29,47),(0x3ba4f8229a5faf469c,29,50),(0x4b47ad5ef363450e2,29,52),(0x17da85aae7f659ef10,29,53),(0x6b66e3279d88335754,31,47),(0x470b535b7f15f510a,31,48),(0x36706bd61c0cb5336,31,56),(0x9454f7a72c94dc2c08,32,35),(0x1682dead2d5f4f1a42c,32,36),(0xee50aa2082f9f76cce,32,44),(0x23bda9c4574dcadaa2,32,48),(0x7c179f98abbead6e26,32,53),(0x6b0d9fed1ea2086814,32,54),(0x4a09460a0976507904,33,34),(0x7ec2117745590f6d0c,33,45),(0x1d16eaf91f2896571c,33,48),(0x92a559722b59c659c,34,38),(0x3c8dbecd1f7e57f00,34,42),(0xef51044676ab536ff8,36,47),(0x680106dfe391b8e7f4,36,52),(0x447b4211baa11b115,38,44),(0x76bf17d8cc41c7586,38,53),(0x1f3a47a465b72a00a,39,53),(0x11f2756cbad489ed72,40,44),(0x30c1f3e30c671681d,40,50),(0x3b9cbc19338069251,40,52),(0xf753447bc94775f7d,40,54),(0x756076411789ae62c,41,54),(0x572073b54e008b6fb1,44,44),(0x3361103f6ba1cbfe8,44,47),(0x40f0d8950397918270,44,52),(0xd6ac1baa0513e70d4a,44,54),(0x305f98ebf9c486beba,45,45),(0x93cfaf50f2ee0640b,46,56),(0x79edd4c307b9e72898,47,47),(0x15e2d69723dfd029c63,47,56),(0x725218ec48f3db9d8f,48,51),(0x2e76ef6c425dcabed5,48,54),(0x11be8bce8390dcb412,50,50),(0x54d47211cf8b801544,52,53),(0x23c4178aac2ca5b209,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11189 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11189

namespace W113Vega13.C00.N11190
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11190
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11190.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,75457,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x4a55a,0x110102000110,[.raw 2 0x35dffd7 32 0x12d02193701963619357d347d2f02280326321914181e170a0d03f40302f719]⟩,⟨2,0x5983e,0x11012000011,[.raw 2 0x3d77ff5 10 0x138020137020b020406]⟩,⟨2,0x1f83a,0x1021010111001,[.raw 2 0x1f7757d 31 0x19381e3637341e2f552c01283c2216200a1d081a0c18140f0a046e1b012d02]⟩,⟨2,70135,0x1012010000111,[.raw 2 0x1df7fd5 8 0x130020004013502]⟩,⟨2,10095,0x10110201110,[.raw 2 0x3dd7f57 18 0x136013501300224022202030c0134020b04]⟩,⟨2,22967,0x110110201110,[.raw 2 0x35d7f57 12 0x12d02220207020308013402]⟩,⟨2,21137,0x2010101000110,[.raw 2 0x3dddfd7 17 0x13701320130022d012c0204020d012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11190.length) := [(17495,0,0),(36112,0,1),(35388,0,2),(35924,0,3),(35682,0,4),(35454,0,5),(35480,0,6),(34904,0,7),(34952,0,8),(34957,0,9),(35218,0,10),(35346,0,11),(35959,0,12),(0x50e8f3,0,36),(0x2102a,0,47),(17100,1,1),(35920,1,2),(35116,1,3),(34676,1,4),(34976,1,5),(35036,1,6),(36090,1,7),(35616,1,8),(35595,1,9),(35652,1,10),(35366,1,11),(34309,1,12),(18054,2,2),(36498,2,3),(35441,2,4),(35212,2,5),(35311,2,6),(35162,2,7),(34785,2,8),(34709,2,9),(35393,2,10),(35365,2,11),(35643,2,12),(18305,3,3),(34971,3,4),(35040,3,5),(35077,3,6),(36066,3,7),(34740,3,8),(34726,3,9),(35795,3,10),(35355,3,11),(34609,3,12),(0x90fd24,3,35),(17503,4,4),(35210,4,5),(35234,4,6),(35529,4,7),(35667,4,8),(35697,4,9),(35313,4,10),(35331,4,11),(35082,4,12),(0xa1a12,4,33),(0x37b4e1,4,34),(0x59d47,4,35),(0x5d03dc,4,44),(0xc69e8,4,45),(0x41acea,4,52),(17674,5,5),(35284,5,6),(35596,5,7),(35512,5,8),(35563,5,9),(35381,5,10),(35332,5,11),(35067,5,12),(17644,6,6),(35492,6,7),(35533,6,8),(35502,6,9),(35397,6,10),(35333,6,11),(35085,6,12),(17725,7,7),(34795,7,8),(34820,7,9),(35484,7,10),(35348,7,11),(35461,7,12),(17801,8,8),(35580,8,9),(35099,8,10),(35340,8,11),(35882,8,12),(17821,9,9),(35073,9,10),(35329,9,11),(35941,9,12),(17740,10,10),(35358,10,11),(35261,10,12),(17683,11,11),(35321,11,12),(0xf7d9c,11,33),(0x2f6697,11,35),(17507,12,12),(0x71e56,12,52),(0x1e5cd,13,35),(0x7bc03,13,44),(10730,13,45),(43337,13,51),(6625,15,34),(0x2a35b,15,48),(50404,19,47),(0x63da1,22,47),(0x894bd,23,47),(0x3756d,24,29),(0xa1cf9,24,34),(0x2927e,24,48),(49997,25,46),(51511,26,32),(0x7983c,26,45),(98231,26,47),(0x3a158,26,48),(0x160293,28,36),(0xbe4d2,29,46),(0xa5c2a,29,47),(48326,29,51),(0x53a82,29,55),(0x66f3a,31,47),(0x77753,31,48),(65762,32,33),(0x1e349,32,35),(0x24d845,32,36),(0x25a38,32,44),(0x48a3d,32,45),(0x1e865,32,48),(21283,32,50),(0x8b020,33,35),(0xa338d,33,45),(46621,33,48),(0x116140,34,36),(0x336ee0,34,46),(0x190111,34,47),(0x459487,34,48),(0x6827e,34,50),(0xdf925,34,55),(0x322d69,35,35),(0x1c3f4a,35,52),(23133,36,40),(0x2d42c9,36,44),(0x1f360e,36,46),(0xd5a2f,36,48),(0x17a01d,36,52),(0x3a18d8,36,54),(0x148c9a,36,55),(38053,41,47),(0x8d6c1,44,54),(0x111242,44,55),(0x59a1c,45,45),(0x102ae8,45,46),(0x115560,45,52),(0x21d95b,46,48),(0xc944a,47,54),(0x87b94,48,50),(0x51211,48,54),(0xbac84,48,55),(0x684ad,50,52),(0x1a5d4,50,55),(0xc70ed,52,53),(75495,53,54),(0x95f47,54,56),(0x14f8e9,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(529,![25,-40,15,-15,-19,-11,-10,20,14,14,6,0,-29]),(39488,![2,-1,4,0,1,-2,-1,-4,1,1,-2,0,3]),(679,![20,-8,40,3,6,-17,-7,-36,7,7,-17,0,32]),(960,![8,7,26,40,-6,-5,-4,14,-21,-21,10,0,-11]),(1836,![4,4,9,-13,40,2,-12,-4,-4,-4,10,0,-18])]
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
theorem conclusion : AffineWireTree.Solves t11190 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11190

namespace W113Vega13.C00.N11193
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11193
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11193.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0xcf57c976d3847ea70984a,0x110201000110,[.raw 2 0x35fdfd7 30 0x12d0223350533052f282c0128462450220e1d0c1a1e1820170e12019619]⟩,⟨2,0xa72864deeb74402b5314,0x120101010001,[.raw 2 0x37dddfd 24 0x133023730372c03276e231e201e1a08161e14080d01cd13]⟩,⟨2,0x13eff890a6777b1c7b236,0x1021010001011,[.raw 2 0x1f77f75 27 0x12c0219351e331930052d012a0a2228200c190a18081302115017]⟩,⟨2,0x14b5aa8af7af4f72bda02,0x1021010110001,[.raw 2 0x1f775fd 29 0x7d3346300a2f0a2c02285a234622061a1219161812167317012d020304]⟩,⟨2,0x22c6d6c4ece55ff355898,0x1020010101110,[.raw 2 0x1ff7757 14 0x130022402230203080133020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11193.length) := [(0x30a5fc0a7f9b986049039a,1,48),(0x1b648d65f426fd48a8c04,3,13),(0x8c809056a9d0b6f6892f8,3,16),(0xf203d1d0c51b3161d11d0,3,29),(0x5f5dc760f7eba95443be0,3,32),(0x2176d505f52fe5776b44ec,3,48),(0x166a132957dbf27d56e7c,7,40),(0x102afca8ee2d5162679a94,11,52),(0x54a1e5337ae33c3b34f6e,13,45),(0x1df72770fe04b6e357d1a,13,47),(0xf5ae03075c25cb9aff1e,14,47),(0x2a15ef5672fae79656114,15,53),(0x215c711db4c7cc03467c6c,16,35),(0x7044efee22b0b8ebc071e,16,53),(0x2b02897ac6fa948af834c,17,25),(0x4536425c7bf4d06b2731f4,17,34),(0x1291321ed5183a41323ae0,17,36),(0x8664f2ecb6575f20213c4,17,44),(0x18d1b84e396d749b563c3e,17,45),(0x269b3de244750dd539a002,17,47),(0x131283a7169f5a70d0e3d4,18,24),(0xf5d8098ea37727e8f49c,18,25),(0x11be885476e9f907b4a380,18,44),(0x4461f3d3a73886c013e04,18,47),(0x8676340c9098c4613aebc,19,51),(0xa015ea1c2a720d1b6f6c2,19,53),(0x41947621c82b0c497d396,22,44),(0xd2f48a81857b6abed9474,23,51),(0x9797961e14d127e98d542,24,24),(0x7335831f7f3ca5964338a,24,32),(0xd349619b886f3d698b2f0,24,35),(0x9ba7007fa46abe5ee8bc,24,39),(0x7efc129eecbb800ad171,24,40),(0x864ec37649cb4fefef57a,24,44),(0xdb22b749756aed7630951,24,48),(0x7dd9861982aca7d874f94,24,50),(0x92414a2b5fa778dc18f3d,24,52),(0x2aa2ed0f78c0add4d2f9e9,24,53),(0x1d68e53650c71fb88c7df0,25,35),(0x39a711c3e5154daecc2c,25,39),(0x12de88e804cd8b84660744,25,45),(0xa27a7c8b5a73f85120e26,26,48),(0x754434ab235cca0ae94b0,26,51),(0x88e5f499912127d6cdafc,28,51),(0x12e8dbfea42a7ed6872bf8,29,35),(0x161094c93996df4f3c22,29,38),(0xb5ceb1dfcb6f7517a04a0,29,47),(0xfe5d65d95535bc5dc0860,29,48),(0xa1c497f0ecd8d7aa2d1e,29,53),(0x1fe863a487706ee4feaa,30,40),(0x905c58ecb51df74b16826,31,45),(0x13ac55cc00c1078d3c3ce,31,48),(0x78ad4c44746b81d37f148,31,51),(0x40d49de1f9cf579dd845c,32,51),(0xaed130bd9f76566870c04,33,45),(0x51197042f42f250ebd776,33,53),(0x1c3cf2cae108e71c78b0a,34,38),(0x20070cc0511b9b01935b78,34,50),(0x2f6504059c16d43afe3396,34,52),(0x7bae23f56b57df76bbfea2,34,53),(0x1e92fdf4265d92e4964404,35,36),(0x7466c1bd02f6be70a064,35,40),(0x7e6d90dee0225b610d820,35,44),(0x133210af0d3c95dedc5a6,35,47),(0xed8be252d67ea029c634,36,38),(0x1f976208bd95f19bc312,36,40),(0xfa83cc9e6c9f1db06f3a6,36,48),(0x4d1a0787a25293f19449c,36,50),(0x1e9e8dd997b88253bc87d,38,44),(0x4d83f2644aa3c169465a,38,45),(0x1b44ce4ef0e3668f640ea,39,44),(0x3a23bbc6fe38af3a165c,41,51),(0x48a4d975548b7cbfb5d3,42,51),(0x86a0b6a822b4c9999ba85,44,47),(0x27ec376ba602e57b715271,44,50),(0x8f0bae99fa05b5413253f,44,52),(0x4c3ea3ab84ce5dc61f0017,44,53),(0x3be6184718915074591367,45,45),(0x11ec56bcda074024b15b69,47,51),(0x3d2f427ff1bf6d8a2f2bbe,47,52),(0x8b5e3fd5e0f865a4893db,51,53),(0x111039c7725b7aa3747611,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1203b7eede654c9bf5a7c,![1,0,2,-1,2,-2,-2,-1,-1,3,0,-2,-4]),(0x152977e208b2ba3d4612c,![0,2,2,1,4,-2,0,-1,-2,-2,-1,0,3]),(0x52b5ab25f442c17d254,![6,-8,17,10,3,0,-40,-26,-3,-2,20,-18,-21]),(0x383ccb430fdd98f435cfc,![1,1,-1,4,-1,2,1,-1,-2,0,0,3,-1])]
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
theorem conclusion : AffineWireTree.Solves t11193 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11193

namespace W113Vega13.C00.N11195
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11195.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2cf019ab269e693fca4,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013502]⟩,⟨2,0x57d2eebe77f1f7805aa,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x4f589b44c243fc2b1bc,0x110102000110,[.raw 2 0x35dffd7 10 0x12d0201350134012f06]⟩,⟨2,0x30fccafc5c39920f0ec,0x1021010111001,[.raw 2 0x1f7757d 27 0x14330a30142c012814230a220620081a0219041802162317012d02]⟩,⟨2,0xb05f52873274aa14fce,0x10012000111,[.raw 2 0x3df7fd5 10 0x134020135012f012d06]⟩,⟨2,0xd1fcf3aa7417a2fde76,0x120101010001,[.raw 2 0x37dddfd 24 0x133023730372c03276e231e201e1a08161e14080d01cd13]⟩,⟨2,0x8c353bfb6f7ce086f86,0x110210001110,[.raw 2 0x35f7f57 6 0x13602013102]⟩,⟨2,0x365605ff2ad8af69e6c,0x1021010110001,[.raw 2 0x1f775fd 29 0x7d3346300a2f0a2c02285a234622061a1219161812167317012d020304]⟩,⟨2,0x287261e7c3bc76aa66,0x1021010101110,[.raw 2 0x1f77757 24 0x3730372c03276e231e201e1a08161e14080d01cd13013302]⟩,⟨2,0x1d47a3f4ecaad4975e,0x1021010100110,[.raw 2 0x1f777d7 30 0x881300b2a03290b2707b62201dc201e1a01be196e160a94130133020304]⟩,⟨2,0x1b11ff10723775464,0x1021010000111,[.raw 2 0x1f77fd5 14 0x130020004013601350133022308]⟩,⟨2,0x23b592e6dbc5614b14,0x1020010100110,[.raw 2 0x1ff77d7 14 0x130022402230601330209020306]⟩,⟨2,0x58f5e64059d40b74d2,0x10101200110,[.raw 2 0x3dddfd7 12 0x1350134012d022208012f02]⟩,⟨2,0x17a4f55aaa9dc7c0884,0x120101111000,[.raw 2 0x37dd57f 14 0x136013501330223080130020004]⟩,⟨2,0x11913f9ead373723e0,0x20011000111,[.raw 2 0x3ff5fd5 18 0x13402013501330130012f012d022202030e]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11195.length) := [(0x5032e7c0702722045d0,3,16),(0x1a4185aad7aa1543c74,13,33),(0x75bfc4676453a975be4,14,44),(0x9fa286531f241f70fd4,14,51),(0xa6a0d1a8fa5fe5720e,14,54),(0x51f61d96acd47a5706,15,44),(0x25ee02ca745ff54face,15,54),(0xd8a674dd35567acd6cc,17,34),(0x100e8c428e2f046d5b42,17,44),(0x1ba1c641e9cad0d33930,17,45),(0x3116c0b2990da3b7232,17,50),(0x68cd246a5c5e97064f2,17,51),(0x638f1235fee2f68314,18,40),(0x276e1b0bbf7aee8ecbc,18,48),(0x2049f4232bb34b6501ac,18,53),(0x316f75f171b510b4c03c,19,35),(0x15984e5c7143fb4bbb86,19,47),(0x57067e2993951856af4,19,48),(0x156f06a37d419a312068,19,51),(0x171862815d1635e9d4a8,22,35),(0xa68fccc4fbf101daa46,22,47),(0xed43b2073a98676e79c,23,35),(0x841acc3c220dce49818,23,51),(0x2f73f067d884e17c7ec,24,24),(0x6a529549266c470044,24,27),(0x422852569dbce52c82,24,38),(0x2780dbabdb8589daec,24,40),(0x2770ddfa9a246ae72c,24,42),(0x59cdfac6a94f32d95f8,24,48),(0x93a0628fb3735f696c0,24,52),(0x40b0c0bfd3932f51254,25,33),(0x20ec4254a823e044340,25,44),(0xb9bbeb289bae674ce6,25,46),(0x938be2fa239e075e18a,25,52),(0x1662a3021ff757e11824,26,35),(0xabe2efcc3e3d6d5dd34,26,46),(0x10bc006b56b2f36fa1f0,26,47),(0x208377fdd72588b86584,26,48),(0x120f497ce32e11631136,26,51),(0x137baa34a42c3c52d5f8,26,54),(0x2ca2f7a092b6b99dd90,27,34),(0x37cbb588b76468054f4,27,48),(0x43f4d3ca1f0e69040fc,27,51),(0x200c0b285f8a52e948,28,35),(0x476b25cdb78ac29628,29,29),(0x368aea1de260e067b78,29,45),(0xf9c86fa2b049880c06,29,47),(0x356e3cf86df56f78a22,30,52),(0x2923b9e6bbee85909a44,31,35),(0x1745c215f68bd10bc448,31,48),(0x1bfdd45cbb9ff139e80,31,52),(0x21a5dee397d84929a782,31,54),(0x38cc15e1fa60ba9c998,32,50),(0x7f52cb159d5197ee942,32,54),(0x12aeb4fa05eb08db0902,33,45),(0x1db8bba3a805ad55b3d4,33,47),(0x786d7dc3dd389496696,33,48),(0x2ca2f7a092b6b99dd90,33,50),(0x15ebd87b33f160504d78,33,51),(0x646e7b0073d6556bd62,34,38),(0x1b0813ddf35eeda8256,35,39),(0xcc58d4648829722efe,35,41),(0x170c97c1474bd1d22ae,35,42),(0x67c5308b7bef66216,38,44),(0x29939df6cdfad81425b,38,51),(0x10ed2e11d3cec6741c,39,39),(0x182a5232d35beefee9f,39,44),(0xdd50bac28a6cd57a8,40,40),(0x24a5a43b39340b49152,40,44),(0x2835ae967a54a40e81a,40,52),(0x105ac440c3f9e2f793,42,44),(0x34ffde695e0bd07772a,42,48),(0x46de191df6b1aec76c,42,51),(0xfd1b077f2192819801,42,54),(0xd260618352906cf7a41,44,50),(0x24484c6c89069ac1487e,52,52),(0x3ceb56951c636fad3b19,52,54)]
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
theorem conclusion : AffineWireTree.Solves t11195 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11195

namespace W113Vega13.C00.N11196
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11196
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11196.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x21705,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x29e26,0x110102000110,[.raw 2 0x35dffd7 10 0x12d0201350134012f06]⟩,⟨2,63087,0x110102001110,[.raw 2 0x35dff57 10 0x12d0203040136020704]⟩,⟨2,0x18d01,0x1021010111001,[.raw 2 0x1f7757d 29 0x536053419331430232c022814231e220c20101a021904183c19012d02]⟩,⟨2,69965,0x1001012110001,[.raw 2 0x1f775fd 10 0x136020704012d020304]⟩,⟨2,68416,0x110110201110,[.raw 2 0x35d7f57 12 0x12d02220207020308013602]⟩,⟨2,78605,0x120101010001,[.raw 2 0x37dddfd 24 0x133023730372c03276e231e201e1a08161e14080d01cd13]⟩,⟨2,98351,0x1021010101110,[.raw 2 0x1f77757 24 0x3730372c03276e231e201e1a08161e14080d01cd13013302]⟩,⟨2,0x1baa3,0x1001001210001,[.raw 2 0x1f7ddfd 12 0x13602012d02220207020308]⟩,⟨2,5160,0x1020010101110,[.raw 2 0x1ff7757 14 0x130022402230203080133020904]⟩,⟨2,61520,0x110012000111,[.raw 2 0x35f7fd5 6 0x12e02013502]⟩,⟨2,31426,0x1021010001011,[.raw 2 0x1f77f75 30 0x12c02373637333230052f642e412d02296e22522002192a18121301d219]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11196.length) := [(4396,0,0),(9612,0,1),(9649,0,2),(9031,0,3),(8941,0,4),(8922,0,5),(9268,0,6),(8975,0,7),(8986,0,8),(9112,0,9),(8953,0,10),(9201,0,11),(8950,0,12),(4357,1,1),(8806,1,2),(8938,1,3),(9548,1,4),(9177,1,5),(8938,1,6),(9098,1,7),(9067,1,8),(9025,1,9),(9035,1,10),(8957,1,11),(9115,1,12),(0x512dc,1,35),(4389,2,2),(8940,2,3),(9478,2,4),(9149,2,5),(8732,2,6),(9082,2,7),(9073,2,8),(8903,2,9),(9107,2,10),(8835,2,11),(9060,2,12),(0x16ce33,3,3),(0x112410,3,4),(9263,3,5),(8984,3,6),(9196,3,7),(9249,3,8),(9089,3,9),(9259,3,10),(0x349a7b,3,11),(9224,3,12),(0x3d3a5a,3,34),(0x6a4282,3,36),(0xc5337,3,45),(0x75f92f,3,48),(4414,4,4),(9045,4,5),(8832,4,6),(9008,4,7),(9097,4,8),(8871,4,9),(9101,4,10),(8849,4,11),(8980,4,12),(0x2d5300,4,35),(4506,5,5),(9349,5,6),(9111,5,7),(9089,5,8),(9220,5,9),(9101,5,10),(9328,5,11),(9102,5,12),(4471,6,6),(9198,6,7),(9249,6,8),(9012,6,9),(9408,6,10),(8983,6,11),(9246,6,12),(4582,7,7),(9141,7,8),(9159,7,9),(9185,7,10),(9211,7,11),(9140,7,12),(4550,8,8),(9211,8,9),(9110,8,10),(9226,8,11),(9135,8,12),(4521,9,9),(9328,9,10),(9044,9,11),(9183,9,12),(0x34d00,9,25),(0x188c78,9,36),(4545,10,10),(9370,10,11),(9170,10,12),(4524,11,11),(9236,11,12),(0x36c3f4,11,34),(0x1d73ef,11,44),(0x12c813,11,54),(4574,12,12),(99727,16,24),(54661,16,47),(0xb7115,17,34),(90669,17,45),(0x220a8,18,47),(0x26c58,18,48),(0x198d5,20,48),(0x5dd05,23,47),(94296,23,48),(63436,24,24),(76515,24,31),(64010,24,32),(0x116171,24,34),(1506,24,40),(14999,24,42),(0xc591a,24,45),(81322,24,50),(0x54d4f,24,51),(85027,24,52),(0x9202d,24,54),(96059,25,47),(0x5dba4,25,51),(85010,25,52),(0x8641d,25,54),(36243,26,45),(0xbec9b,26,47),(0x1018b8,26,48),(0xbc036,26,51),(0x1c268,27,51),(0x71f9f,28,47),(0x2e16a,28,48),(0xe9e1c,29,35),(0x5088a,29,48),(50185,29,52),(81759,29,54),(0x8562b,30,48),(0x207b0,31,48),(54063,32,34),(0x75993,32,47),(0x134d54,33,45),(0xabc21,33,47),(31122,34,38),(0x1367cd,34,46),(0x384b59,34,48),(0x20d6d4,34,51),(0x4f3d97,35,36),(0x326e94,36,47),(0x221ca4,36,48),(0xed552,36,52),(41543,38,44),(823,39,40),(31912,39,51),(14010,39,54),(28725,40,47),(20287,42,51),(0xfc684,44,46),(0x1911b3,44,54),(0x3157e0,45,51),(0x13b49d,46,51),(0x56838,47,53),(0x3a8b3,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(73621,![3,2,4,0,3,-2,-4,-3,-1,-3,-1,0,1]),(596,![23,-12,-28,-21,-23,24,-40,4,13,-26,27,-31,8]),(0x63a76,![1,-1,-1,-3,1,-4,-1,1,1,2,1,0,2]),(0x7f3be,![2,-4,-3,3,4,-1,2,-3,4,-2,0,-1,-2])]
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
theorem conclusion : AffineWireTree.Solves t11196 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11196

namespace W113Vega13.C00.N11197
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11197
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11197.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 6 → CachedRows.Data := ![⟨2,0x7bef0,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d020532052f052c0a22021f021d041802170f11]⟩,⟨2,0x2124c,0x1021010111001,[.raw 2 0x1f7757d 27 0x14330a30142c012814230a220620081a0219041802162317012d02]⟩,⟨2,0x274a9,0x120101010001,[.raw 2 0x37dddfd 24 0x133023730372c03276e231e201e1a08161e14080d01cd13]⟩,⟨2,44201,0x2010011000111,[.raw 2 0x3df5fd5 12 0x1320130012e020308013402]⟩,⟨2,5443,0x1021010101110,[.raw 2 0x1f77757 24 0x3730372c03276e231e201e1a08161e14080d01cd13013302]⟩,⟨2,0x23a6f,0x120011000111,[.raw 2 0x37f5fd5 23 0x12e020534053305320a2d0f2c14230220021d06180a13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11197.length) := [(21041,0,0),(41938,0,1),(41955,0,2),(41788,0,3),(41746,0,4),(41727,0,5),(42274,0,6),(42386,0,7),(41632,0,8),(41571,0,9),(41661,0,10),(41663,0,11),(41635,0,12),(20854,1,1),(41773,1,2),(41814,1,3),(41313,1,4),(41990,1,5),(42138,1,6),(42381,1,7),(41909,1,8),(41903,1,9),(41977,1,10),(41779,1,11),(41273,1,12),(21035,2,2),(42012,2,3),(41467,2,4),(41712,2,5),(42386,2,6),(42586,2,7),(41768,2,8),(41509,2,9),(41921,2,10),(41796,2,11),(41321,2,12),(78779,2,51),(0x6d6b75,2,52),(21073,3,3),(41469,3,4),(41806,3,5),(42042,3,6),(42146,3,7),(41838,3,8),(41710,3,9),(42092,3,10),(0x4db3c3,3,11),(41402,3,12),(0xfc8c5,3,25),(0x411c1,3,26),(0x52fe84,3,34),(0x5fe1c2,3,36),(0x38bd0b,3,44),(0x59ab41,3,45),(0xf46d7,3,52),(20619,4,4),(42255,4,5),(41672,4,6),(42157,4,7),(42257,4,8),(42391,4,9),(41901,4,10),(41732,4,11),(41469,4,12),(0x187f3,4,18),(0x220e70,4,35),(0x381416,4,45),(0x1cbea1,4,46),(20860,5,5),(41557,5,6),(41267,5,7),(41736,5,8),(41742,5,9),(41702,5,10),(41820,5,11),(42356,5,12),(20975,6,6),(42176,6,7),(41585,6,8),(41593,6,9),(41888,6,10),(41958,6,11),(41167,6,12),(21097,7,7),(41278,7,8),(41125,7,9),(41616,7,10),(41865,7,11),(41537,7,12),(0x34d0a5,7,18),(0x43f3a0,7,45),(0x36696,7,50),(20874,8,8),(41777,8,9),(41731,8,10),(41842,8,11),(42380,8,12),(20875,9,9),(41617,9,10),(41737,9,11),(42690,9,12),(0xc64b1,9,36),(39994,9,44),(0x3a6cc,9,51),(21007,10,10),(41921,10,11),(41927,10,12),(20908,11,11),(41879,11,12),(20833,12,12),(0x47ef2,13,51),(0x5afae,14,44),(99915,17,25),(0x78a08,17,34),(0x80992,17,44),(0x41468,17,52),(0x5c644,18,51),(0x337a1,18,52),(0x51d3a,20,35),(23200,20,51),(0x5c63c,22,48),(0x1ff4c9,23,35),(0x9b556,23,44),(0x4a5e9,23,51),(0xc9d9e,24,24),(10722,24,27),(0x20044,24,34),(0x283a6,24,35),(0x125e40,24,44),(0x5c33d,24,46),(0xb6777,24,47),(0xbf2c7,24,51),(1816,25,38),(0x8e412,25,48),(32788,25,50),(0x1a3be0,26,35),(0x652e1,26,47),(0x5694f,26,48),(0x18dac5,26,51),(0x1b242,27,35),(18850,28,35),(29104,29,47),(0x4594f,29,48),(0x6e9be,30,35),(0xb1f08,31,48),(0x21a2f,31,51),(84335,33,51),(84500,34,38),(0x5dd621,34,46),(0x2ff08b,34,48),(14219,35,41),(0x1c6f02,35,44),(0x47283,35,47),(0x45f7dc,35,52),(13738,36,45),(0xfb73b,36,48),(43974,38,44),(5033,38,51),(0x20aca,40,51),(0x1e22d,44,44),(0x1232e0,44,47),(0x544e7,44,48),(0x247fa,44,51),(0x9d7a9,45,48),(0x1397f9,45,52),(0x1d69fe,46,48),(66477,48,48),(0xd3c7e,49,52),(35370,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(28,![2,28,14,13,40,-24,2,-27,-24,-30,-11,1,34]),(189,![22,7,25,-4,11,-1,-40,-20,-1,22,-4,17,-25]),(764,![28,6,27,-3,1,-13,21,40,-13,-15,-16,-4,-24]),(70101,![2,2,4,1,3,-2,-4,-4,-2,-1,-1,2,0]),(0x1b3fd,![1,-3,2,-1,-1,2,-4,2,2,-2,1,-1,-1]),(1039,![7,25,29,40,-21,-19,36,29,-19,-39,23,7,-33])]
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
theorem conclusion : AffineWireTree.Solves t11197 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11197

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve11197 : AffineWireTree.Solves t11197 goal := N11197.conclusion
theorem solve11196 : AffineWireTree.Solves t11196 goal := N11196.conclusion
theorem solve11195 : AffineWireTree.Solves t11195 goal := N11195.conclusion
theorem solve11194 : AffineWireTree.Solves t11194 goal := AffineWireTree.combine t11194 l11194 goal solve11195 solve11196
theorem solve11193 : AffineWireTree.Solves t11193 goal := N11193.conclusion
theorem solve11192 : AffineWireTree.Solves t11192 goal := AffineWireTree.combine t11192 l11192 goal solve11193 solve11194
theorem solve11191 : AffineWireTree.Solves t11191 goal := AffineWireTree.combine t11191 l11191 goal solve11192 solve11197
theorem solve11190 : AffineWireTree.Solves t11190 goal := N11190.conclusion
theorem solve11189 : AffineWireTree.Solves t11189 goal := N11189.conclusion
theorem solve11188 : AffineWireTree.Solves t11188 goal := AffineWireTree.combine t11188 l11188 goal solve11189 solve11190
theorem solve11187 : AffineWireTree.Solves t11187 goal := N11187.conclusion
theorem solve11186 : AffineWireTree.Solves t11186 goal := AffineWireTree.combine t11186 l11186 goal solve11187 solve11188
theorem solve11185 : AffineWireTree.Solves t11185 goal := N11185.conclusion
theorem solve11184 : AffineWireTree.Solves t11184 goal := N11184.conclusion
theorem solve11183 : AffineWireTree.Solves t11183 goal := N11183.conclusion
theorem solve11182 : AffineWireTree.Solves t11182 goal := AffineWireTree.combine t11182 l11182 goal solve11183 solve11184
theorem solve11181 : AffineWireTree.Solves t11181 goal := N11181.conclusion
theorem solve11180 : AffineWireTree.Solves t11180 goal := AffineWireTree.combine t11180 l11180 goal solve11181 solve11182
theorem solve11179 : AffineWireTree.Solves t11179 goal := AffineWireTree.combine t11179 l11179 goal solve11180 solve11185
theorem solve11178 : AffineWireTree.Solves t11178 goal := N11178.conclusion
theorem solve11177 : AffineWireTree.Solves t11177 goal := N11177.conclusion
theorem solve11176 : AffineWireTree.Solves t11176 goal := N11176.conclusion
theorem solve11175 : AffineWireTree.Solves t11175 goal := N11175.conclusion
theorem solve11174 : AffineWireTree.Solves t11174 goal := AffineWireTree.combine t11174 l11174 goal solve11175 solve11176
theorem solve11173 : AffineWireTree.Solves t11173 goal := AffineWireTree.combine t11173 l11173 goal solve11174 solve11177
theorem solve11172 : AffineWireTree.Solves t11172 goal := AffineWireTree.combine t11172 l11172 goal solve11173 solve11178
theorem solve11171 : AffineWireTree.Solves t11171 goal := N11171.conclusion
theorem solve11170 : AffineWireTree.Solves t11170 goal := N11170.conclusion
theorem solve11169 : AffineWireTree.Solves t11169 goal := AffineWireTree.combine t11169 l11169 goal solve11170 solve11171
theorem solve11168 : AffineWireTree.Solves t11168 goal := AffineWireTree.combine t11168 l11168 goal solve11169 solve11172
theorem solve11167 : AffineWireTree.Solves t11167 goal := AffineWireTree.combine t11167 l11167 goal solve11168 solve11179
theorem solve11166 : AffineWireTree.Solves t11166 goal := AffineWireTree.combine t11166 l11166 goal solve11167 solve11186
theorem solve11165 : AffineWireTree.Solves t11165 goal := N11165.conclusion
theorem solve11164 : AffineWireTree.Solves t11164 goal := N11164.conclusion
theorem solve11163 : AffineWireTree.Solves t11163 goal := N11163.conclusion
theorem solve11162 : AffineWireTree.Solves t11162 goal := N11162.conclusion
theorem solve11161 : AffineWireTree.Solves t11161 goal := AffineWireTree.combine t11161 l11161 goal solve11162 solve11163
theorem solve11160 : AffineWireTree.Solves t11160 goal := N11160.conclusion
theorem solve11159 : AffineWireTree.Solves t11159 goal := AffineWireTree.combine t11159 l11159 goal solve11160 solve11161
theorem solve11158 : AffineWireTree.Solves t11158 goal := N11158.conclusion
theorem solve11157 : AffineWireTree.Solves t11157 goal := N11157.conclusion
theorem solve11156 : AffineWireTree.Solves t11156 goal := AffineWireTree.combine t11156 l11156 goal solve11157 solve11158
theorem solve11155 : AffineWireTree.Solves t11155 goal := N11155.conclusion
theorem solve11154 : AffineWireTree.Solves t11154 goal := AffineWireTree.combine t11154 l11154 goal solve11155 solve11156
theorem solve11153 : AffineWireTree.Solves t11153 goal := AffineWireTree.combine t11153 l11153 goal solve11154 solve11159
theorem solve11152 : AffineWireTree.Solves t11152 goal := AffineWireTree.combine t11152 l11152 goal solve11153 solve11164
theorem solve11151 : AffineWireTree.Solves t11151 goal := AffineWireTree.combine t11151 l11151 goal solve11152 solve11165
theorem solve11150 : AffineWireTree.Solves t11150 goal := AffineWireTree.combine t11150 l11150 goal solve11151 solve11166
theorem solve11149 : AffineWireTree.Solves t11149 goal := N11149.conclusion
theorem solve11148 : AffineWireTree.Solves t11148 goal := N11148.conclusion
theorem solve11147 : AffineWireTree.Solves t11147 goal := N11147.conclusion
theorem solve11146 : AffineWireTree.Solves t11146 goal := N11146.conclusion
theorem solve11145 : AffineWireTree.Solves t11145 goal := AffineWireTree.combine t11145 l11145 goal solve11146 solve11147
theorem solve11144 : AffineWireTree.Solves t11144 goal := AffineWireTree.combine t11144 l11144 goal solve11145 solve11148
theorem solve11143 : AffineWireTree.Solves t11143 goal := N11143.conclusion
theorem solve11142 : AffineWireTree.Solves t11142 goal := N11142.conclusion
theorem solve11141 : AffineWireTree.Solves t11141 goal := N11141.conclusion
theorem solve11140 : AffineWireTree.Solves t11140 goal := AffineWireTree.combine t11140 l11140 goal solve11141 solve11142
theorem solve11139 : AffineWireTree.Solves t11139 goal := N11139.conclusion
theorem solve11138 : AffineWireTree.Solves t11138 goal := AffineWireTree.combine t11138 l11138 goal solve11139 solve11140
theorem solve11137 : AffineWireTree.Solves t11137 goal := AffineWireTree.combine t11137 l11137 goal solve11138 solve11143
theorem solve11136 : AffineWireTree.Solves t11136 goal := N11136.conclusion
theorem solve11135 : AffineWireTree.Solves t11135 goal := N11135.conclusion
theorem solve11134 : AffineWireTree.Solves t11134 goal := AffineWireTree.combine t11134 l11134 goal solve11135 solve11136
theorem solve11133 : AffineWireTree.Solves t11133 goal := AffineWireTree.combine t11133 l11133 goal solve11134 solve11137
theorem solve11132 : AffineWireTree.Solves t11132 goal := AffineWireTree.combine t11132 l11132 goal solve11133 solve11144
theorem solve11131 : AffineWireTree.Solves t11131 goal := AffineWireTree.combine t11131 l11131 goal solve11132 solve11149
theorem solve11130 : AffineWireTree.Solves t11130 goal := N11130.conclusion
theorem solve11129 : AffineWireTree.Solves t11129 goal := N11129.conclusion
theorem solve11128 : AffineWireTree.Solves t11128 goal := AffineWireTree.combine t11128 l11128 goal solve11129 solve11130
theorem solve11127 : AffineWireTree.Solves t11127 goal := N11127.conclusion
theorem solve11126 : AffineWireTree.Solves t11126 goal := N11126.conclusion
theorem solve11125 : AffineWireTree.Solves t11125 goal := N11125.conclusion
theorem solve11124 : AffineWireTree.Solves t11124 goal := AffineWireTree.combine t11124 l11124 goal solve11125 solve11126
theorem solve11123 : AffineWireTree.Solves t11123 goal := N11123.conclusion
theorem solve11122 : AffineWireTree.Solves t11122 goal := N11122.conclusion
theorem solve11121 : AffineWireTree.Solves t11121 goal := AffineWireTree.combine t11121 l11121 goal solve11122 solve11123
theorem solve11120 : AffineWireTree.Solves t11120 goal := N11120.conclusion
theorem solve11119 : AffineWireTree.Solves t11119 goal := AffineWireTree.combine t11119 l11119 goal solve11120 solve11121
theorem solve11118 : AffineWireTree.Solves t11118 goal := AffineWireTree.combine t11118 l11118 goal solve11119 solve11124
theorem solve11117 : AffineWireTree.Solves t11117 goal := AffineWireTree.combine t11117 l11117 goal solve11118 solve11127
theorem solve11116 : AffineWireTree.Solves t11116 goal := AffineWireTree.combine t11116 l11116 goal solve11117 solve11128
theorem solve11115 : AffineWireTree.Solves t11115 goal := AffineWireTree.combine t11115 l11115 goal solve11116 solve11131
theorem solve11114 : AffineWireTree.Solves t11114 goal := AffineWireTree.combine t11114 l11114 goal solve11115 solve11150
theorem solve11113 : AffineWireTree.Solves t11113 goal := AffineWireTree.combine t11113 l11113 goal solve11114 solve11191
theorem solve11112 : AffineWireTree.Solves t11112 goal := N11112.conclusion
theorem solve11111 : AffineWireTree.Solves t11111 goal := N11111.conclusion
theorem solve11110 : AffineWireTree.Solves t11110 goal := N11110.conclusion
theorem solve11109 : AffineWireTree.Solves t11109 goal := AffineWireTree.combine t11109 l11109 goal solve11110 solve11111
theorem solve11108 : AffineWireTree.Solves t11108 goal := AffineWireTree.combine t11108 l11108 goal solve11109 solve11112
theorem solve11107 : AffineWireTree.Solves t11107 goal := N11107.conclusion
theorem solve11106 : AffineWireTree.Solves t11106 goal := N11106.conclusion
theorem solve11105 : AffineWireTree.Solves t11105 goal := N11105.conclusion
theorem solve11104 : AffineWireTree.Solves t11104 goal := AffineWireTree.combine t11104 l11104 goal solve11105 solve11106
theorem solve11103 : AffineWireTree.Solves t11103 goal := AffineWireTree.combine t11103 l11103 goal solve11104 solve11107
theorem solve11102 : AffineWireTree.Solves t11102 goal := N11102.conclusion
theorem solve11101 : AffineWireTree.Solves t11101 goal := AffineWireTree.combine t11101 l11101 goal solve11102 solve11103
theorem solve11100 : AffineWireTree.Solves t11100 goal := N11100.conclusion
theorem solve11099 : AffineWireTree.Solves t11099 goal := AffineWireTree.combine t11099 l11099 goal solve11100 solve11101
theorem solve11098 : AffineWireTree.Solves t11098 goal := N11098.conclusion
theorem solve11097 : AffineWireTree.Solves t11097 goal := N11097.conclusion
theorem solve11096 : AffineWireTree.Solves t11096 goal := N11096.conclusion
theorem solve11095 : AffineWireTree.Solves t11095 goal := AffineWireTree.combine t11095 l11095 goal solve11096 solve11097
theorem solve11094 : AffineWireTree.Solves t11094 goal := AffineWireTree.combine t11094 l11094 goal solve11095 solve11098
theorem solve11093 : AffineWireTree.Solves t11093 goal := N11093.conclusion
theorem solve11092 : AffineWireTree.Solves t11092 goal := AffineWireTree.combine t11092 l11092 goal solve11093 solve11094
theorem solve11091 : AffineWireTree.Solves t11091 goal := AffineWireTree.combine t11091 l11091 goal solve11092 solve11099
theorem solve11090 : AffineWireTree.Solves t11090 goal := AffineWireTree.combine t11090 l11090 goal solve11091 solve11108
theorem solve11089 : AffineWireTree.Solves t11089 goal := AffineWireTree.combine t11089 l11089 goal solve11090 solve11113
theorem solve11088 : AffineWireTree.Solves t11088 goal := N11088.conclusion
theorem solve11087 : AffineWireTree.Solves t11087 goal := N11087.conclusion
theorem solve11086 : AffineWireTree.Solves t11086 goal := AffineWireTree.combine t11086 l11086 goal solve11087 solve11088
theorem solve11085 : AffineWireTree.Solves t11085 goal := N11085.conclusion
theorem solve11084 : AffineWireTree.Solves t11084 goal := AffineWireTree.combine t11084 l11084 goal solve11085 solve11086
theorem solve11083 : AffineWireTree.Solves t11083 goal := N11083.conclusion
theorem solve11082 : AffineWireTree.Solves t11082 goal := N11082.conclusion
theorem solve11081 : AffineWireTree.Solves t11081 goal := N11081.conclusion
theorem solve11080 : AffineWireTree.Solves t11080 goal := N11080.conclusion
theorem solve11079 : AffineWireTree.Solves t11079 goal := AffineWireTree.combine t11079 l11079 goal solve11080 solve11081
theorem solve11078 : AffineWireTree.Solves t11078 goal := AffineWireTree.combine t11078 l11078 goal solve11079 solve11082
theorem solve11077 : AffineWireTree.Solves t11077 goal := AffineWireTree.combine t11077 l11077 goal solve11078 solve11083
theorem solve11076 : AffineWireTree.Solves t11076 goal := N11076.conclusion
theorem solve11075 : AffineWireTree.Solves t11075 goal := N11075.conclusion
theorem solve11074 : AffineWireTree.Solves t11074 goal := N11074.conclusion
theorem solve11073 : AffineWireTree.Solves t11073 goal := AffineWireTree.combine t11073 l11073 goal solve11074 solve11075
theorem solve11072 : AffineWireTree.Solves t11072 goal := AffineWireTree.combine t11072 l11072 goal solve11073 solve11076
theorem solve11071 : AffineWireTree.Solves t11071 goal := AffineWireTree.combine t11071 l11071 goal solve11072 solve11077
theorem solve11070 : AffineWireTree.Solves t11070 goal := AffineWireTree.combine t11070 l11070 goal solve11071 solve11084
theorem solve11069 : AffineWireTree.Solves t11069 goal := AffineWireTree.combine t11069 l11069 goal solve11070 solve11089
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
    have v11068 : Valid t11068 x := by
      refine push_valid 38 t10834 ⟨negLinear l10834, true⟩ x v10834 ?_
      change 0 < evalLinear (negLinear l10834) x
      rw [evalLinear_neg, e10834]
      exact neg_pos.mpr (hneg 1350 (by decide))
    have e11068 : evalLinear l11068 x = signedMass w 5766 := eval_mask w 5766 l11068 (by decide +kernel)
    have v11069 : Valid t11069 x := by
      refine push_valid 38 t11068 ⟨l11068, false⟩ x v11068 ?_
      change 0 ≤ evalLinear l11068 x
      rw [e11068]
      exact hpos 5766 (by decide)
    exact solve11069 x (fun j => hw.nonneg _) (weights_mass w hw) v11069
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := W113Vega13.PhysicalCase.solution
