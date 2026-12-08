import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
def t11409 := AffineClosure.negative t10833 l10833
def l11409 : Linear 13 := ![1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t11410 := AffineClosure.positive t11409 l11409
def l11410 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,1,-1]
def t11411 := AffineClosure.positive t11410 l11410
def l11411 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t11412 := AffineClosure.positive t11411 l11411
def l11412 : Linear 13 := ![-1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t11413 := AffineClosure.positive t11412 l11412
def l11413 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t11414 := AffineClosure.positive t11413 l11413
def l11414 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11415 := AffineClosure.positive t11414 l11414
def t11416 := AffineClosure.negative t11414 l11414
def t11417 := AffineClosure.negative t11413 l11413
def l11417 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11418 := AffineClosure.positive t11417 l11417
def t11419 := AffineClosure.negative t11417 l11417
def l11419 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t11420 := AffineClosure.positive t11419 l11419
def t11421 := AffineClosure.negative t11419 l11419
def l11421 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t11422 := AffineClosure.positive t11421 l11421
def t11423 := AffineClosure.negative t11421 l11421
def t11424 := AffineClosure.negative t11412 l11412
def l11424 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t11425 := AffineClosure.positive t11424 l11424
def l11425 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11426 := AffineClosure.positive t11425 l11425
def t11427 := AffineClosure.negative t11425 l11425
def t11428 := AffineClosure.negative t11424 l11424
def l11428 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t11429 := AffineClosure.positive t11428 l11428
def t11430 := AffineClosure.negative t11428 l11428
def t11431 := AffineClosure.negative t11411 l11411
def l11431 : Linear 13 := ![1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t11432 := AffineClosure.positive t11431 l11431
def l11432 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t11433 := AffineClosure.positive t11432 l11432
def l11433 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t11434 := AffineClosure.positive t11433 l11433
def t11435 := AffineClosure.negative t11433 l11433
def t11436 := AffineClosure.negative t11432 l11432
def l11436 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,1]
def t11437 := AffineClosure.positive t11436 l11436
def l11437 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11438 := AffineClosure.positive t11437 l11437
def l11438 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11439 := AffineClosure.positive t11438 l11438
def t11440 := AffineClosure.negative t11438 l11438
def l11440 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t11441 := AffineClosure.positive t11440 l11440
def t11442 := AffineClosure.negative t11440 l11440
def t11443 := AffineClosure.negative t11437 l11437
def t11444 := AffineClosure.negative t11436 l11436
def t11445 := AffineClosure.negative t11431 l11431
def l11445 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11446 := AffineClosure.positive t11445 l11445
def l11446 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t11447 := AffineClosure.positive t11446 l11446
def t11448 := AffineClosure.negative t11446 l11446
def t11449 := AffineClosure.negative t11445 l11445
def l11449 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t11450 := AffineClosure.positive t11449 l11449
def t11451 := AffineClosure.negative t11449 l11449
def l11451 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,1,1]
def t11452 := AffineClosure.positive t11451 l11451
def l11452 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11453 := AffineClosure.positive t11452 l11452
def l11453 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11454 := AffineClosure.positive t11453 l11453
def t11455 := AffineClosure.negative t11453 l11453
def l11455 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t11456 := AffineClosure.positive t11455 l11455
def l11456 : Linear 13 := ![1,1,1,-1,1,-1,-1,1,-1,1,-1,-1,1]
def t11457 := AffineClosure.positive t11456 l11456
def t11458 := AffineClosure.negative t11456 l11456
def t11459 := AffineClosure.negative t11455 l11455
def l11459 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11460 := AffineClosure.positive t11459 l11459
def t11461 := AffineClosure.negative t11459 l11459
def t11462 := AffineClosure.negative t11452 l11452
def l11462 : Linear 13 := ![1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1,1]
def t11463 := AffineClosure.positive t11462 l11462
def l11463 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t11464 := AffineClosure.positive t11463 l11463
def t11465 := AffineClosure.negative t11463 l11463
def l11465 : Linear 13 := ![1,1,1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t11466 := AffineClosure.positive t11465 l11465
def t11467 := AffineClosure.negative t11465 l11465
def t11468 := AffineClosure.negative t11462 l11462
def t11469 := AffineClosure.negative t11451 l11451
def l11469 : Linear 13 := ![-1,1,-1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t11470 := AffineClosure.positive t11469 l11469
def l11470 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11471 := AffineClosure.positive t11470 l11470
def t11472 := AffineClosure.negative t11470 l11470
def l11472 : Linear 13 := ![-1,1,-1,-1,-1,-1,1,-1,1,-1,1,1,-1]
def t11473 := AffineClosure.positive t11472 l11472
def t11474 := AffineClosure.negative t11472 l11472
def t11475 := AffineClosure.negative t11469 l11469
end W113Vega13.C00

namespace W113Vega13.C00.N11415
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11415
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11415.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x9c1a7510b0a875c093be,0x112011000011,[.raw 2 0x35f5ff5 12 0x131012f012d06012e020204]⟩,⟨2,0xfa8b266a6f170ac525e,0x112011000111,[.raw 2 0x35f5fd5 19 0x5310a300220021f02190211020e0f0f012e02]⟩,⟨2,0x783d999c34c835ddb6f2,0x110211000111,[.raw 2 0x35f5fd5 19 0x53014240220021f021b0219020e0f0f012e02]⟩,⟨2,0x45a33b74a2629fff9c44,0x12011000011,[.raw 2 0x3df5ff5 12 0x13102012f012e012d020208]⟩,⟨2,0x97229418ae01d71ebfe8,0x110101000120,[.raw 2 0x35ddfdf 32 0x12d02643228314b2f282e232c01284624462202210c1d5c1a2a190e0f02931b]⟩,⟨2,0x412fdc1bee0802390b3c,0x112101000011,[.raw 2 0x35ddff5 23 0xf310a30052e142d052c0a240a22021d08121913013402]⟩,⟨2,0x1afda69cb2f75057a656,0x12011000111,[.raw 2 0x3df5fd5 12 0x131020204012f012e012d06]⟩,⟨2,0x9995d646d22cc3ecd7f4,0x1001010111200,[.raw 2 0x1f7757f 8 0x13402012d020004]⟩,⟨2,0x22eed095339236283b38,0x1001210111001,[.raw 2 0x1f7757d 23 0x5330530052f052e0a240a22021d021806171413012d02]⟩,⟨2,0x9810c4ae30081f33824,0x112011000110,[.raw 2 0x35f5fd7 14 0x1340131012f022d08012e020004]⟩,⟨2,0x46c051bb0e569cf4bfe,0x1001010111021,[.raw 2 0x1f7757d 32 0x643228314b2f282e232c01284624462202210c1d5c1a2a190e0f02931b012d02]⟩,⟨2,0x44b0568bc24f2700d808,0x1001010111201,[.raw 2 0x1f7757d 8 0x134020004012d02]⟩,⟨2,0x1ba469491ff38ceb8a18,0x111201000011,[.raw 2 0x357dff5 25 0xf310a30052e142d052c0a240a22021d081219130134022404]⟩,⟨2,0x960a0c883fed4b4438da,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1340224040131012f012d06]⟩,⟨2,0x26268c92c0d744cbf172,0x1100120111100,[.raw 2 0x17df55f 12 0x134012f012d022408013102]⟩,⟨2,0x1450a803bbf3248f3264,0x1102100111100,[.raw 2 0x17df55f 12 0x12f012e012d020208013102]⟩,⟨2,0x75c039f14a5a38f6f746,0x1000210111100,[.raw 2 0x1ff755f 25 0x1340224040f310a30052e142d052c0a240a22021d08121913]⟩,⟨2,0x1a3fe182a215f6e79368,0x112010000111,[.raw 2 0x35f7fd5 8 0x13002012e020604]⟩,⟨2,0x163e4ec513dd2562a290,0x1001200111001,[.raw 2 0x1f7f57d 10 0x12e020004012d020704]⟩,⟨2,0x1da5a5298190227da7f6,0x1002101111000,[.raw 2 0x1fdd57f 8 0x12e020604013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11415.length) := [(0x12aa501b873c8ae29174,13,13),(0x96f0a2c2b20fae24bc94,13,18),(0xa1956a19a4fc53363c9c,13,29),(0x49e23ae0d22fb156f590,13,33),(0x86f93ec7fbb601dcde744,13,35),(0x82c2ebfb4468f84ec5be,13,46),(0xd348276843360bb9ce42,13,47),(0x2325bd7b67ca68a63c880,13,51),(0xd35388d8b7f56143b39e,14,50),(0x1e84409046f7ea025c348,15,51),(0x3d84366a2b495e9d51cc,17,18),(0x385f6415ce4d7a6e847e,17,50),(0x36056e262840975df2bc,18,18),(0x16e65fe80f838143ecf8,18,33),(0x39cb4b01092d1db3f5f2,18,47),(0x3c790c9febbc3ebbe5ac,19,25),(0x8320ca956d9ffe030e48,19,32),(0x39deba66b865483d7198,19,33),(0x78b2ae2db2f7db6d402e,19,47),(0xd660bb04309d8bc895b0,20,36),(0x26fe87a92b054e76ebc58,21,35),(0x6648e90eeaf078e7101c,22,25),(0x28475295f397576ead7c,23,45),(0xc87b5b8a0c2c75aaf690,24,24),(0x2850ebbae331e40b81c8,25,29),(0x19dc7f7c8696df78d6e2c,25,45),(0x49871d48db37f942eae68,25,46),(0x1f37fac04f1a6ce82302,25,50),(0x29b2e5104ee625170b0a2,25,51),(0x548d62bd02f3a591f0a30,26,35),(0x881b434692e00b64dbbe,26,47),(0x5de19d465cf37f10712c,26,51),(0x17c28b8283688756f38fc,28,36),(0x539cb53befdb53b65cc4,29,32),(0xf27c49ba9b1988eb692c,30,35),(0xae899064c439034205f8,30,36),(0x39159f69be37a76f31254,31,34),(0x336ada4bade3f658f3e2c,31,35),(0x4a54f2d47542f5c823a,31,42),(0xda389b2dad95dbfe1dca,31,45),(0x30ca023a1a0b1d22cd5a,31,50),(0x2f7e214c8d2a740fa2570,31,51),(0x2b0a4396238f99c4c7e28,32,34),(0x710c6322696c653ea76,32,40),(0x26493e959d3041345b8,32,41),(0x12a72dc52e7f0e7728412,32,46),(0x19c5a9970a66c6595737c,32,50),(0x20a497d15e6cfca3df978,33,35),(0x31db399bba42343f5786c,33,36),(0x16cc5f34774e1970a4356,33,46),(0x1a0ba0cf7d082c44c9834,33,50),(0xd63bd9cbfc8ce7f8b3c0,33,51),(0x5956ce5b332aef43dba0,35,38),(0x367b15fc3cabddd9e41c,35,39),(0x14ef92c46b75da2ea254,35,40),(0x2414b136dd28bdbf0778,35,41),(0x5fc11d9e94c2d875e11e,36,38),(0x2fa96dd656589d5746d0,36,40),(0x3abe37f67dcf8d5fdece,36,42),(0x253e423a85af6b4fa328,38,46),(0x20c471ae9d3ba7645791,38,51),(0x2facf9c52bd9bacdd6fa,39,45),(0x3b0f2e289d3b2388d488,40,49),(0x15260213404c2a48a0b,40,51),(0x320c2798d6bebd957067,42,48),(0xfb75f65234e37db2570,42,49),(0x3539badb243da34002e,42,52),(0x245e8718d22b6556d37cb,44,52),(0x3dd52d09d8c9ab70701cc,46,52),(0x12d9ce04a7bee7afb6348,48,48),(0x2f553b3ef860638468f3f,49,49),(0xd0233c75c4578b9fd97,51,51)]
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
theorem conclusion : AffineWireTree.Solves t11415 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11415

namespace W113Vega13.C00.N11416
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11416.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xe7ecc94ed7bc8,0x12011000011,[.raw 2 0x3df5ff5 12 0x13102012f012e012d020208]⟩,⟨2,0x1a80250a034f78,0x112011000011,[.raw 2 0x35f5ff5 12 0x131012f012d06012e020204]⟩,⟨2,0x729f32de97848,0x12011000111,[.raw 2 0x3df5fd5 12 0x131020204012f012e012d06]⟩,⟨2,0x3746976637798,0x110211000111,[.raw 2 0x35f5fd5 19 0x53014240220021f021b0219020e0f0f012e02]⟩,⟨2,0xa12825ae4ce0e,0x110201000111,[.raw 2 0x35fdfd5 23 0x134020204053405320531052f052e02190618020f0f11]⟩,⟨2,0x3e81628055484,0x110211000110,[.raw 2 0x35f5fd7 10 0x12d020704012e020004]⟩,⟨2,0x81e7231d667e,0x1001210111000,[.raw 2 0x1f7757f 23 0x53405320531052f052e02190618020f0f110134020204]⟩,⟨2,0xc150a866e5f3a,0x1001010111021,[.raw 2 0x1f7757d 32 0x643228314b2f282e232c01284624462202210c1d5c1a2a190e0f02931b012d02]⟩,⟨2,0x1965e53ec5c688,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x85975cf4b8f60,0x1002100111100,[.raw 2 0x1fdf55f 12 0x12e0202040131012f012d06]⟩,⟨2,0x64db9880d19b6,0x1102100111100,[.raw 2 0x17df55f 12 0x12f012e012d020208013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11416.length) := [(0x37d26e03b33848,2,24),(0x5412c162891c84,2,36),(0x4be44732a5ef84,2,50),(0x54126d4fceae00,4,14),(0x135ff5e354f320,4,31),(0xe759122876987a,4,50),(0x37c5fcb690e948,7,14),(0x34247d98a67ee18,7,34),(0x5b8630c7c31840,7,35),(0x1e9a456099c7040,7,46),(0xa421d3cfdffc0,11,17),(0x77a8b03747308,11,24),(0x971b5f723bb1c,12,32),(0x261611c8eda28,13,14),(0x6c492074da3960,13,35),(0x351084edbf10b4,13,47),(0xf608a3ecff700,13,48),(0x495634b4a0fc2a,13,49),(0xaf1034deaa0a,13,52),(0x22da7fec7f8a0c,14,25),(0xbe20aebe80860,14,32),(0x32d7f30247dec0,14,35),(0x1bd0ae2cd9f528,14,36),(0x541504f782cde,14,50),(0xe9fb19241f188,15,31),(0x31348a94af1bb0,15,35),(0xb0728fcf5eb82,15,47),(0xfbf4ac3f278b2,15,51),(0xebb4c65e740,17,24),(0xc7b5b77303c20,17,47),(0x2b960ad809b10,18,25),(0x2058cc97cb9a8,18,32),(0x4f3b2802aac5c,19,25),(0x7100f8a9abcd8,19,32),(0x551674c816c94,20,51),(0x5080493731e64,21,25),(0xcbde755ccb654,22,25),(0x1c832b9fbad79e,22,51),(0x7ee2c12afbde,23,51),(0x183c7d499e8044,24,24),(0x4b586b9b2f498c,24,47),(0x4c65990fec130,25,26),(0x1768a3b94353ec,25,29),(0x224f0c1a909b34,25,32),(0x460009bf55c3b4,25,34),(0x9e76e30b3ad7bc,25,35),(0xd742e45d1c7706,25,46),(0x334bc6134f4bbc,25,51),(0x222be96c9fc36c,26,36),(0x65d2fa14aab80,26,45),(0x22e841c2d0339c,26,51),(0xa47048c6a2ec6,28,45),(0x383da28d0f622,29,47),(0x135a438913e360,30,51),(0x104b559ae3aab84,31,35),(0x48d878e90363fc,31,36),(0xe52ec8d07e5d08,32,35),(0x1ad883e27ef2,32,42),(0xd3df635b51df02,32,46),(0x2157762dd5bac6,32,47),(0xea168256b585e,32,51),(0x547a162fd14c1e,32,52),(0xa8a8d36b417fe0,33,36),(0x228e8525845dfe,33,45),(0x9d552d9eec6d0,33,51),(0x1163329e2442a68,35,48),(0x65f5b2ef636cfa,36,48),(0x12a9c947938a088,36,49),(0x7427eea93a9d0,38,45),(0x93f2609c37c35,38,51),(0x929cadf59e0f,40,45),(0x13569f68f3c42,40,51),(0x5cae320900ac3,45,47),(0x75577acb8f2d08,46,47),(0x38a374be4dd325,48,48),(0x99a480e138b648,48,52),(0xad1951cad7c84,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x14b073ab0e485c,![4,0,-4,1,3,-2,2,-1,-1,-2,3,2,-2]),(0x164bc6ef49aa58,![2,2,0,2,1,0,0,-4,0,-1,-3,3,3]),(0x1e68fa494638c,![4,-1,-3,2,1,0,2,-2,-3,-1,4,1,-4])]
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
theorem conclusion : AffineWireTree.Solves t11416 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11416

namespace W113Vega13.C00.N11418
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11418
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11418.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xf1d84bc3249abc,0x1001010111200,[.raw 2 0x1f7757f 8 0x13402012d020004]⟩,⟨2,0x35edae13e82647,0x12011000011,[.raw 2 0x3df5ff5 12 0x13102012f012e012d020208]⟩,⟨2,0xe80705f8c061e,0x110101000210,[.raw 2 0x35ddff7 8 0x12d020134020004]⟩,⟨2,0x130de62be0770de,0x110101000120,[.raw 2 0x35ddfdf 32 0x12d02643228314b2f282e232c01284624462202210c1d5c1a2a190e0f02931b]⟩,⟨2,0xa656d5ab4f4caa,0x11021000011,[.raw 2 0x3d7dff5 12 0x131020134012f012d022408]⟩,⟨2,0x663b08809e6acc,0x1001210111001,[.raw 2 0x1f7757d 21 0x52f052c0a240a22021d041804170a001411012d02]⟩,⟨2,0x2792cc49601ce6,0x1001010111021,[.raw 2 0x1f7757d 32 0x643228314b2f282e232c01284624462202210c1d5c1a2a190e0f02931b012d02]⟩,⟨2,0x2f4fa3007a7dc,0x1001010111201,[.raw 2 0x1f7757d 8 0x134020004012d02]⟩,⟨2,0xa23d93f2ec64f0,0x1001210111000,[.raw 2 0x1f7757f 29 0x5330f321931142f192e1e24041912180210040f020d3c17012d020004]⟩,⟨2,0x51349381a65bb9,0x12011000111,[.raw 2 0x3df5fd5 12 0x131020204012f012e012d06]⟩,⟨2,0x684cca39c798e,0x111021000011,[.raw 2 0x357dff5 12 0x131012f012d060134022404]⟩,⟨2,0x1201d44be93b636,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1340224040131012f012d06]⟩,⟨2,0xa3558453f26981,0x112011000011,[.raw 2 0x35f5ff5 12 0x131012f012d06012e020204]⟩,⟨2,0x9a21a4110a88d5,0x112011000111,[.raw 2 0x35f5fd5 19 0x5310a300220021f02190211020e0f0f012e02]⟩,⟨2,0x5f43a5d60825a4,0x1002100111100,[.raw 2 0x1fdf55f 12 0x12e0202040131012f012d06]⟩,⟨2,0x28fd889967ec0a,0x110211000110,[.raw 2 0x35f5fd7 10 0x12d020704012e020004]⟩,⟨2,0x38bf26472ec1c,0x110211000111,[.raw 2 0x35f5fd5 19 0x53014240220021f021b0219020e0f0f012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11418.length) := [(0xfd8cd9e71865a4,0,25),(0x5752a91021dd8ea,0,47),(0x89acac2644fb1b0,12,13),(0x9dd53851d0ebc8,12,26),(0x5eedbb751d44e40,12,31),(0x1fbbe666f93b034,12,33),(0x28791ab0752c682,12,47),(0x130b54fa16468ec,12,50),(0x233cb34577468,13,32),(0x110465a81ba6e98,13,33),(0xcfcc60c8b8c9c24,13,35),(0x26287cbf6bab068,13,44),(0x1a8df39b8df6b20,13,46),(0x1c2a074fbbf200,14,24),(0xbc8b782dc1baa40,14,35),(0x406e393d0cbd4,14,42),(0x2383fe73f8ffe8,14,48),(0x1cb9065510bf66c,14,49),(0x83cfec3355e68c,14,51),(0xa790d544c7e6b8,15,36),(0x2fbbc33c002b0bc,17,46),(0x111d3631a9ee414,20,36),(0x15a883ede4cadb4,21,35),(0x1895932b5f67838,22,35),(0xcac5e8fb9cbafec,22,36),(0x2378b116942446c,22,52),(0xa3b0f975f8692a,23,46),(0x30ad85e325ef00,24,24),(0x84f2b7775cc0280,24,36),(0x10113eb290af030,24,45),(0x3ada282cb2f2a32,24,48),(0xeaea0079c5d60,25,32),(0x9c06e46cc3f552,25,44),(0x1bd86d1dd2a96e,25,45),(0xa1a9cffdef32484,25,46),(0x3da486da92e0d14,26,35),(0xe6788aaeb352b6,26,45),(0x5817c02daa304,26,48),(0x14bba17f293cf04,26,52),(0x3e54b65aee3531c,28,35),(0x40726c0233c0e64,28,36),(0xa1f7480d8abf774,30,35),(0x1380dc8d987eaa4,31,34),(0x6f3f9b9850b170,31,35),(0x1e2a80881955dec,31,36),(0x2fe8eb0637ea5ba,31,44),(0x32b191fb00153a8,31,45),(0x15e95db9c4d131e,31,46),(0x5ed7e7c063af1a8,32,36),(0xc63cf082a581c6,32,44),(0x4e52bb0eb74e800,32,46),(0xc14cbc328d56b0,33,33),(0x91e6f5766c95ba4,33,35),(0x5669d8832b7d9a0,33,36),(0xf2d6ba98ea839c,33,46),(0x6fd29c080e9be2,33,50),(0x8171a52d319bbb2,34,52),(0x4b2f35fdefd933a,35,49),(0x2a9c4c8fe33f3a,36,38),(0x12ee7e23272b146,36,44),(0x2addbc938436812,36,48),(0x2596148e5d18,40,40),(0x3f5885fbca4c8e,40,49),(0x5554c6d57f314,42,45),(0x2962b842c6586e,42,48),(0x9b913044878bafa,44,52),(0x17c0c77c1e262f7,45,45),(0x1ac987c40a623f1,45,51),(0xd03862cf014ff29,46,52),(0x290d424ab2c58ad,47,47),(0x186113b0fe9e54d,48,48),(0x2f86b6a65823d5f,48,52),(0x408580f22490053,49,49),(0x40406c7d27d80a9,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t11418 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11418

namespace W113Vega13.C00.N11420
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11420
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11420.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x65df1,0x12011000011,[.raw 2 0x3df5ff5 10 0x13102012e020b020206]⟩,⟨2,25280,0x110201000110,[.raw 2 0x35fdfd7 23 0x12d0219340531052f052e01280a240a1a0c180a002313]⟩,⟨2,87505,0x110201000111,[.raw 2 0x35fdfd5 23 0x134020204053405320531052f052e02190618020f0f11]⟩,⟨2,0x28866,0x110101000120,[.raw 2 0x35ddfdf 32 0x12d02643228314b2f282e232c01284624462202210c1d5c1a2a190e0f02931b]⟩,⟨2,15972,0x1001210111000,[.raw 2 0x1f7757f 23 0x53405320531052f052e02190618020f0f110134020204]⟩,⟨2,15016,0x1001210111001,[.raw 2 0x1f7757d 23 0x19340531052f052e01280a240a1a0c180a002313012d02]⟩,⟨2,2702,0x1001010111120,[.raw 2 0x1f7755f 17 0x532052d0a23041a0418020d0a0d013402]⟩,⟨2,0x27b57,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,2443,0x1102100111100,[.raw 2 0x17df55f 10 0x12e020b020206013102]⟩,⟨2,0x18cb3,0x112011000011,[.raw 2 0x35f5ff5 10 0x131020b04012e020204]⟩,⟨2,3625,0x112011000111,[.raw 2 0x35f5fd5 21 0x5350533053105300220021b021a040e1411012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11420.length) := [(7927,0,0),(16480,0,1),(16846,0,2),(16321,0,3),(16209,0,4),(16493,0,5),(16386,0,6),(16591,0,7),(16499,0,8),(16733,0,9),(16471,0,10),(16124,0,11),(16698,0,12),(0x48d35,0,13),(0x48e67,0,53),(8321,1,1),(16150,1,2),(17013,1,3),(17064,1,4),(16151,1,5),(16721,1,6),(16287,1,7),(16163,1,8),(16349,1,9),(16770,1,10),(16391,1,11),(16435,1,12),(8031,2,2),(16500,2,3),(16362,2,4),(16677,2,5),(16421,2,6),(16670,2,7),(16684,2,8),(16078,2,9),(16721,2,10),(16667,2,11),(16648,2,12),(0x8f388c,2,36),(0xecc34,2,45),(0xc71a8,2,50),(8369,3,3),(16938,3,4),(16047,3,5),(16853,3,6),(16125,3,7),(16014,3,8),(16729,3,9),(16455,3,10),(16277,3,11),(16442,3,12),(8574,4,4),(15923,4,5),(16990,4,6),(16039,4,7),(15878,4,8),(16697,4,9),(16619,4,10),(16165,4,11),(16543,4,12),(0x3a93b,4,25),(0xf57f7,4,35),(0x1d0c0a,4,49),(8409,5,5),(16205,5,6),(16861,5,7),(16779,5,8),(16456,5,9),(16501,5,10),(16469,5,11),(16487,5,12),(8304,6,6),(16280,6,7),(16227,6,8),(16600,6,9),(16474,6,10),(16402,6,11),(16294,6,12),(0x5222e,6,46),(8256,7,7),(16837,7,8),(16502,7,9),(16023,7,10),(16896,7,11),(16636,7,12),(0x20bf87,7,48),(8399,8,8),(16450,8,9),(16523,8,10),(16463,8,11),(16466,8,12),(8079,9,9),(16777,9,10),(16616,9,11),(16581,9,12),(7891,10,10),(16818,10,11),(16505,10,12),(7909,11,11),(16493,11,12),(0x86394,11,45),(7984,12,12),(81760,12,17),(0x358f7,12,18),(0x299551,12,25),(0xc139c,12,32),(20668,12,50),(0x1d533f,12,51),(0x49c278,12,53),(2427,13,33),(91188,13,35),(0x41c08,13,44),(0x3ada3,13,48),(64748,13,52),(0x1ae40,14,26),(7898,14,33),(0x62fae,14,44),(0x1cb42,14,45),(0x71d97,14,46),(0x5ff16,14,48),(52670,15,25),(0xa7e5d,15,35),(0x4fcca,15,36),(0x2e05c,15,53),(10629,18,32),(99466,21,35),(0x3bdc4,24,24),(0xc0836,24,35),(0x1e05c,24,45),(0x8b9eb,24,47),(0x426be,25,32),(0x21f58,25,33),(0x137313,25,35),(0x14c20d,25,46),(0x6619d,25,48),(0xe401b,25,52),(45525,26,32),(0x97a16,26,35),(64226,26,45),(22302,32,33),(0x45277,32,36),(0x41080,32,46),(0x2aa9c,32,50),(0x1bd583,32,52),(0x3b751,33,35),(0x8336d,33,53),(46623,35,38),(0x33f52,35,45),(0x1e1fd6,35,48),(0x33fb15,35,49),(0x51c3e0,35,53),(0xf7c9b,36,36),(0x556028,36,44),(0x1e6d1b,36,45),(0x3494ce,36,48),(0xb3bdc,36,52),(0x5dd71,44,49),(0x45302,44,53),(0x4c204,45,47),(0x263ad,45,48),(0x22402c,46,53),(0xcb0a8,48,49),(0xf3895,48,53),(0x7efd4,49,49),(0x151b8e,49,52),(0x5d13a,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2953,![14,10,7,-3,6,7,-2,-25,7,7,-40,36,-1]),(391,![6,-26,11,-29,-40,27,-22,23,27,-6,-5,8,3]),(632,![18,1,10,-1,7,-4,-11,9,-4,7,2,-3,-40]),(707,![40,-20,-40,18,14,7,2,4,7,-35,18,25,1]),(868,![40,30,-4,-33,-28,-11,33,-3,-11,-7,2,-13,6])]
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
theorem conclusion : AffineWireTree.Solves t11420 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11420

namespace W113Vega13.C00.N11422
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11422
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11422.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xdad7231ba4a8e7cd2,0x112011000011,[.raw 2 0x35f5ff5 12 0x131012f012d06012e020204]⟩,⟨2,0x53c8f22ba2db72b4,0x112011000111,[.raw 2 0x35f5fd5 19 0x533053105300220021f021a040e0f0f012e02]⟩,⟨2,0x61f78776ace7e98aa,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x4909360a45baf181a,0x1001010111120,[.raw 2 0x1f7755f 17 0x532052d0a23041a0418020d0a0d013402]⟩,⟨2,0x93682bbea1dd57302,0x12011000011,[.raw 2 0x3df5ff5 12 0x13102012f012e012d020208]⟩,⟨2,0x49aa2f9a8af36d948,0x1001010110021,[.raw 2 0x1f775fd 10 0x1360222040132020204]⟩,⟨2,0x2ebd2479b3fa833d4,0x1001210111000,[.raw 2 0x1f7757f 34 0x233578322d31462f0a2e192c0228462432220a1d22196a180e0f02931b0134020204]⟩,⟨2,0x1de26e172e1ac838,0x110201000110,[.raw 2 0x35fdfd7 29 0x12d0205351e3405310a2f052c01281424021c0c1a101802170a003219]⟩,⟨2,0xd9e12c2a458a6ca8,0x110101000120,[.raw 2 0x35ddfdf 32 0x12d02643228314b2f282e232c01284624462202210c1d5c1a2a190e0f02931b]⟩,⟨2,0x8c1e93d2ab10675ea,0x110101001120,[.raw 2 0x35ddf5f 10 0x1320202040136022204]⟩,⟨2,0xac0381ffd1c79b44,0x1002100111100,[.raw 2 0x1fdf55f 12 0x12e0202040131012f012d06]⟩,⟨2,0xcb695c010a5cde6,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053014240220021f021b0219020e0f0f]⟩,⟨2,0x94e66fdf88652794,0x1002100111000,[.raw 2 0x1fdf57f 19 0x12e020533053105300220021f021a040e0f0f]⟩,⟨2,0x35d00f3224cd4443c,0x110201000011,[.raw 2 0x35fdff5 22 0x13402012a01290128012701261421141a461801af11]⟩,⟨2,0x8b27833f92b19ac48,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13502012a01290128012701261421461f141a01af11]⟩,⟨2,0x17ec4147770790a74,0x1001011010021,[.raw 2 0x1f75dfd 10 0x1360201320222020206]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11422.length) := [(0xb8861d0082fe30dd0,12,33),(0x4dac3ab36282846c0,13,13),(0x2593af4509aa32ec8,13,14),(0xf89492bd24893abd4,13,35),(0x78146df2613d6b54,13,44),(0x714b986d0b926c02e,13,47),(0x2fdd6a87b70fdd44e,13,48),(0x8cf518bfe1977e92c,13,52),(0xce06cf6e9a1d7d1e8,14,25),(0x45fdc45e92ee4e74a,14,48),(0x88f3c4a91d70fd642,14,50),(0x173f8122b8b050b88,15,15),(0x2e0de3b959d959b40,15,24),(0xda00fb03053cd3e0,15,26),(0x3e09069ea9c2a1b88,15,31),(0x4a143db3e1068df2,15,40),(0x137c154ed10f012fce,15,44),(0x660f92706df45a476,15,48),(0x149e24f781efbcee64,15,49),(0x5333bc09136254644,17,17),(0x22ecf04b922a4d294,17,53),(0x365933246c2ae104,18,32),(0x956c2673e685e918,18,47),(0x107dfa30183c8219c0,18,54),(0x8b835f352b514a68,20,35),(0x4ac1416e3dceefc0,20,36),(0x1089062ccf1313078c,21,35),(0x316cfac0ba61d56cfc,22,36),(0x17fd30fabc53f7b2d2,22,54),(0x448d021f5401c2500,23,32),(0x4cdea3df3e3100e1a,23,53),(0xbfde9021a6ee445c4,24,24),(0x43553e5c9cfc99f58,25,32),(0x13e29b4b72af9ec01a,25,44),(0x410fcbb01477e49dc,25,48),(0x23cb22935808cb372a,25,53),(0x5afbbb59221c9f1b28,26,35),(0x69ca518de57e954da,26,47),(0x1593beac3fc4b83720,27,36),(0x40d033e18a476bc04,27,53),(0x32bf53a730337de88,28,36),(0x13c4cab0f4b2d3db8c,29,52),(0x15fdbbfa1f47869824,31,36),(0xb8fc3772d72df9948,31,44),(0x17099fc8262b47764,31,50),(0x323031be2b23be42e,31,53),(0x964689e12dc65472c,32,33),(0x5d02d414e93dc32a,32,40),(0xda8f12cc835e2dba6,32,43),(0x40de37662d928cf60,32,44),(0x3df1ca1f1746c2314,32,50),(0x274a96314788a1ab2c,32,52),(0x74cd8b80887a86884,32,54),(0x33021b88355a14be60,33,35),(0x2359a0f266d1ac62a8,33,36),(0x6a68de01d131df38a,33,47),(0x175d18230195628b8,33,52),(0xb16bbe08275310dc,33,53),(0x2c0f89c90bd4124256,33,54),(0xb3d7a39e50c2bb81a,35,38),(0xa0099f5f880218faa,35,41),(0x387955f193fb8bb6e,36,38),(0x198e1e44c71ce146c,36,42),(0x244cb8a42911191e1,38,44),(0x4509d2e2328780b25,38,53),(0x1de26e172e1ac838,40,44),(0xde0ecd1b893c0867,40,48),(0x13d4fac957281780e,42,48),(0x1a550367ff51c64c5d,44,49),(0x23c3a262df9ee99cbe,44,54),(0x49d991566f822bd98,47,53),(0x824ff61e4385ea26d,48,48),(0x1a550367ff51c64c5d,48,49),(0x36de9af141d06e1357,49,49),(0x16618828c5f5210ff0,51,53),(0xa576b86fa4ed6d65b5,53,54)]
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
theorem conclusion : AffineWireTree.Solves t11422 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11422

namespace W113Vega13.C00.N11423
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11423.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x6ff8e90ad,0x112011000011,[.raw 2 0x35f5ff5 12 0x131012f012d06012e020204]⟩,⟨2,0x10d3a099a,0x112011000111,[.raw 2 0x35f5fd5 19 0x533053105300220021f021a040e0f0f012e02]⟩,⟨2,0x703c9054f,0x110201000111,[.raw 2 0x35fdfd5 34 0x134020204233578322d31462f0a2e192c0228462432220a1d22196a180e0f02931b]⟩,⟨2,0x8872985f4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x1893c274c,0x1001010110121,[.raw 2 0x1f775dd 29 0x73357330012a78243c231621441a4419160f0c0e01e602029d17013202]⟩,⟨2,0x31f2e29f3,0x1001210111000,[.raw 2 0x1f7757f 34 0x233578322d31462f0a2e192c0228462432220a1d22196a180e0f02931b0134020204]⟩,⟨2,0x40c758e64,0x1002100111100,[.raw 2 0x1fdf55f 12 0x12e0202040131012f012d06]⟩,⟨2,0x68498339d,0x110101001020,[.raw 2 0x35ddf7f 29 0x1320273357330012a78243c231621441a4419160f0c0e01e602029d17]⟩,⟨2,0x43fa32f30,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020136020404]⟩,⟨2,0x26698db1a,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013502]⟩,⟨2,0xb18ad0dd2,0x120100111100,[.raw 2 0x37df55f 8 0x136020404012b02]⟩,⟨2,0x60e7d7b06,0x1001011210011,[.raw 2 0x1f75df5 22 0x12a01290128012701261421141a461901af11013602]⟩,⟨2,0x66314788,0x110100201100,[.raw 2 0x35dff5f 22 0x13602012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11423.length) := [(0x353921f52,0,13),(0x72df6a340,2,31),(0xa516e248f0,2,35),(0xbe6070677c,2,36),(0xd695b5d729,2,45),(0x1e64fd3ef,2,47),(0x24d325e5ed,2,50),(0xe13a05eddc,3,12),(0x5eb680649c,3,24),(0x2c6faefe3e,3,36),(0x3342ff4dce,4,47),(0x2bfdc9e252,6,44),(0x2bfdc9e252,6,50),(0x18b1e9e692,6,53),(0x117c22fd5c0,7,35),(0x7d00810358,7,44),(0x81194704d3,7,53),(0x90e39fdbe7,7,54),(0x9188e5212,12,24),(0x6e65a6dba,13,18),(0x812435444,13,44),(0x4360c4224,14,14),(0x4b82c5a12,14,25),(0x112933f8b0,14,26),(0x452b4117a,14,35),(0x61432a63,14,44),(0xa1d4f8e50,14,50),(0x66d80711d,14,52),(0x29af547e86,15,35),(0x4cf55f9d8,17,25),(0x67466fbe4,18,25),(0xa3f70c6bc,24,24),(0x2096c62c74,24,36),(0x8cc5b93aa,24,47),(0x1a8d067f50,25,48),(0x162b4cd335,25,49),(0x756a5e210,25,50),(0x2ce500089,25,51),(0x1d9f65855d,25,53),(0x44a5ef864a,26,35),(0x3d5df22796,26,36),(0x232f0c8328,31,35),(0x36819afada,31,36),(0x1b40cd7d6d,31,49),(0x6b1ecc261,31,54),(0x1b6d6ab10,32,32),(0xaa55d578,32,33),(0x141d43865a,32,36),(0x1363b71be3,32,47),(0x933af1f27,32,48),(0x1024fc35c1,32,49),(0xa975b8839,32,50),(0x58da0ad88,32,51),(0x8763fb460,32,52),(0x29bc4acab9,32,53),(0x116c475612,32,54),(0x30242504c,33,33),(0x212d7d7e92,33,35),(0x29af547e86,33,36),(0x240d291117,33,47),(0x1b40cd7d6d,33,50),(0xafab1b55c,33,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x807bc24ba,![2,2,-2,-1,-1,-4,1,0,0,-2,4,4,-2]),(0x12655c56e4,![1,1,-1,0,3,2,3,-4,0,-2,-1,-1,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11423 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11423

namespace W113Vega13.C00.N11426
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11426
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11426.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x5aa039cb67190fea,0x1002100111100,[.raw 2 0x1fdf55f 12 0x12e0202040131012f012d06]⟩,⟨2,0x100f3a792cd1fd8e4,0x110201000110,[.raw 2 0x35fdfd7 25 0x12d020532052f052e052c0a240a22021f021d021804171415]⟩,⟨2,0xd16c6d76f697e05c,0x110101000210,[.raw 2 0x35ddff7 8 0x12d020132020304]⟩,⟨2,0x71c92833f5f5f90c,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x95ce8b3cf03f0cdb,0x12011000011,[.raw 2 0x3df5ff5 12 0x13102012f012e012d020208]⟩,⟨2,0xf8877220d99656ee,0x11021000011,[.raw 2 0x3d7dff5 12 0x131020134012f012d022408]⟩,⟨2,0x14084afcdee6dc667,0x112011000011,[.raw 2 0x35f5ff5 12 0x131012f012d06012e020204]⟩,⟨2,0x5b6306ef7ece8818,0x1001010111201,[.raw 2 0x1f7757d 8 0x132020304012d02]⟩,⟨2,0x748700141536c4e8,0x1001210111001,[.raw 2 0x1f7757d 25 0x532052f052e052c0a240a22021f021d021804171415012d02]⟩,⟨2,0x2a0373aa7cd88578,0x110211000110,[.raw 2 0x35f5fd7 10 0x12d020704012e020004]⟩,⟨2,0x122ea996d9e2eb070,0x1001010111200,[.raw 2 0x1f7757f 8 0x13402012d020004]⟩,⟨2,0x2ab4283d085cf6d6,0x1100120111100,[.raw 2 0x17df55f 12 0x134012f012d022408013102]⟩,⟨2,0x135b39b49e47c2004,0x1000120111100,[.raw 2 0x1fdf55f 12 0x1340224040131012f012d06]⟩,⟨2,0x28fe6d79f12a4997,0x12011000111,[.raw 2 0x3df5fd5 12 0x131020204012f012e012d06]⟩,⟨2,0x35239e3da086d7b0,0x110211000111,[.raw 2 0x35f5fd5 23 0x7d32193001962d042901283224641f0a19029311012e02]⟩,⟨2,0x9c4b06262ed13b9b,0x112011000111,[.raw 2 0x35f5fd5 19 0x5310a300220021f02190211020e0f0f012e02]⟩,⟨2,0x2fa2d4d7ccf9cfba,0x1002100111000,[.raw 2 0x1fdf57f 19 0x12e0205310a300220021f02190211020e0f0f]⟩,⟨2,0x1217e78cf6cb4f8f2,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012d020004]⟩,⟨2,0x1782584917afa80e,0x111201000011,[.raw 2 0x357dff5 25 0xf310a30052e142d052c0a240a22021d081219130134022404]⟩,⟨2,0x9d04d75897d8e7c,0x112010000111,[.raw 2 0x35f7fd5 8 0x13002012e020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11426.length) := [(0x2acbd80397d83cd6,0,40),(0x36d9885af0e9f6554,12,13),(0x7b2d6e841ed74dd8c,12,33),(0x46990c120d5624566,12,51),(0x4edf9d51bd82f028,13,13),(0x68316c1040156220,13,18),(0xfe6484db26d6046c,13,33),(0x14888fa2de1d473e64,13,35),(0x3d36ba3dfc7625f56,13,44),(0x6b89d644ed12222f8,14,35),(0x2cb10f5a5033ff7ec,14,47),(0x4c13afa5e419f2f1e,14,49),(0x3e1bcd708aaa23ec0,15,36),(0x1a7fcf47fa13a5dca,15,44),(0x3badebc83d0eac92,16,47),(0xf1acb6b839b17a1e,16,48),(0x3e09c5dacdcb501d2,16,52),(0x22a57fa8cde5b92,17,46),(0xaa52f65200d2ca62,18,47),(0x14c758ce1561bd528,18,51),(0x5b0c869c594c39618,21,35),(0x1562124b17422e9f4,22,35),(0xead67844adfe7693c,22,36),(0x624f53b3c1c69ddc8,23,46),(0xfd59178ce89b88d4,24,36),(0x3d6366e453c79965e,24,48),(0x488b4f5d7870b29e4,24,50),(0x2686fa4c1c130d340,25,44),(0x7a1b4d074ebc680f2,25,46),(0x1e656839473e5bcfc,25,50),(0x2767c905961a55efc,26,35),(0x134e69ff937dde95a,26,45),(0x13a68b38829227ef6,26,52),(0xfd4699053a34ac0c,27,35),(0x33d8fd8b35b39b1a8,28,35),(0x48c1c604cae34f974,28,36),(0x512dca65ebb24680,29,32),(0x89da4a1e4d3646348,30,35),(0x404feda7d104708a0,31,34),(0x548a8ff3afc6c37ac,31,36),(0x4dcf3cbcc7b492e9a,31,44),(0x158e821055dd3c398,31,45),(0x65245f1b4f037df40,32,46),(0xcaf279fecd3db040,32,51),(0x138fd30da76feb29c,33,33),(0x1205fec1dfd8b9b3ac,33,35),(0x96f025a0292ef0394,33,36),(0x16a51ed457131fdec,33,46),(0x1325b4fd09db1372a,33,51),(0xd0a285f40a293dce,34,52),(0xca337ef60229560c,35,39),(0x2727ca82108725a6,35,41),(0xe8a504343f6af14e,36,38),(0x71e0830fb5aead76,36,40),(0x91f3ffdfa46ab058,36,48),(0x2c7651abe717eaa3,38,44),(0x40e7805f0806f20b,39,45),(0xcfd1624c98d2a0,40,40),(0x5a7e55a0abf5e3fb,40,49),(0x5472bfc28e1e4bfa,43,49),(0x33f8b281d60f7ab7a,44,51),(0xc9b0b6b60240a5ce2,44,52),(0xd861dff8e9db657c4,45,51),(0xb2bd6ef56feb2c03,45,52),(0xadd90256cb4d32aed,46,51),(0x1502bb04537a15b03b,46,52),(0x4c8f2b86054b76f24,47,47),(0x2044e3f8ba4507dc3,47,48),(0x87981130064ea502c,47,50),(0x61f29a5803b0d8824,48,50),(0x49ffe83e30efc2787,49,49),(0x1ac8409da685e6c8e,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t11426 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11426

namespace W113Vega13.C00.N11427
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11427
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11427.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0xa503c69df563c91fc20,0x12011000011,[.raw 2 0x3df5ff5 12 0x13102012f012e012d020208]⟩,⟨2,0x24948773e35003bf3658,0x112011000011,[.raw 2 0x35f5ff5 12 0x131012f012d06012e020204]⟩,⟨2,0x15e548aa1a24ec00aa9c,0x110201000110,[.raw 2 0x35fdfd7 31 0x12d022334053205310a2f052e052c01280a240a2202210a1a10180417321b]⟩,⟨2,0x37593992bbe0f7e1e4,0x1002100111100,[.raw 2 0x1fdf55f 12 0x12e0202040131012f012d06]⟩,⟨2,0x9229ac04e0f83d21bc8,0x1102100111100,[.raw 2 0x17df55f 12 0x12f012e012d020208013102]⟩,⟨2,0x15273422230ac216607c,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013402]⟩,⟨2,0x366b350a943905e896c,0x1001010111201,[.raw 2 0x1f7757d 8 0x132020304012d02]⟩,⟨2,0x704d5c9fb06d54ada94,0x1001210111001,[.raw 2 0x1f7757d 31 0x2334053205310a2f052e052c01280a240a2202210a1a10180417321b012d02]⟩,⟨2,0x156ebc91cb12ce8e50c,0x110201000111,[.raw 2 0x35fdfd5 10 0x134020204012e020704]⟩,⟨2,0x744f3a8cd000df6ce80,0x110211000111,[.raw 2 0x35f5fd5 17 0x5341e321e2d0129161f0a073c0d012e02]⟩,⟨2,0x1b45cf7f5a501b24894,0x120101110100,[.raw 2 0x37dd5df 23 0x5340a320531052f052e0f2d06200219020f0f13012c02]⟩,⟨2,0x199104730b0d89ae0b4,0x1001010110102,[.raw 2 0x1f775df 8 0x132020134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11427.length) := [(0x50b08075c54cf3161cd0,12,24),(0x18263f8980c76b7f2000,12,25),(0x186ce0a4cbdf3cbb5890,12,26),(0x70119adf8570bb85b1c0,12,51),(0x72737fc2705516b0bc4,13,14),(0x923eecfa6470972fa04c,13,35),(0x1b61182885e61fdc39ec,13,45),(0x47fbd3519a7b54fb2c14,13,49),(0xfa99d0c75d7c66547e8,14,26),(0x3f0998711c245bbd504,14,44),(0x814d3936ec8f0f42c6,14,45),(0x54404a7c647f9b8ef30,15,24),(0xf32115fc4ebbb60b400,15,31),(0x3b0e0f4f69cff2e87bb8,15,44),(0x105abc9d15b90f7d9a90,15,45),(0x23f41bb6cd0994159140,15,49),(0x2b54f01c0cea3ff2c3e0,17,36),(0x300ba58d477fb0afb58c,20,35),(0x3efef1bc744ecf5e25d0,20,36),(0x302dfccfc643573d3f70,22,36),(0x1f385e5ccf874e2a2ee0,23,50),(0x13d90265f08d7c8f0b28,24,24),(0x64eeaffc250e16320714,24,35),(0x2c87c6a00ae6fc2a3aec,24,44),(0x10949c3bbd1505cdb738,25,32),(0x4b1e47a52b2a2c54d7c4,25,35),(0x4600f9de14113ec2f510,25,44),(0x89e1c513c747eab893c,25,45),(0x2cdb6483b1c96800f89c,25,50),(0x1cdc3c9eab6e47cfa18,26,26),(0x45a1bfea51df7b6d270,26,31),(0x362c2cd2340a12f99a64,26,35),(0x3ac1a9ae68c490802818,26,45),(0xc9393e0e27a579a73ec,27,35),(0x311d9fba2f195ee12db0,28,36),(0x19fb90a547d5bd4ac268,29,35),(0x32506d607e379be7760,29,36),(0x2fda315b83424d6c5710,30,35),(0x1108c6361aef6505acaa,30,50),(0x2c29994aaed6f5c630,31,33),(0x30f24105c5afe8c2f804,31,44),(0x21b6f6a10dfee0792888,31,45),(0x11b798b4d2988e9c1688,31,46),(0x1bf56d0cb3b5047e7460,31,48),(0xc06da413ca879453238,32,34),(0x134271714847ab5aca1c,32,44),(0x92de77d09d8101e9b52c,32,46),(0x11eaadd7f9427d71a904,32,49),(0x671ae1ccbbbde3364470,32,52),(0x9faacbc64167243d6504,33,35),(0xa4653779853e6e2ee220,33,36),(0x28405b709fecbc6b1ac,33,45),(0x39354fc64eea0cc3a734,33,51),(0x469bf70e67b17976994,35,38),(0x97796f2ee18999b0472,35,39),(0x101bc34be5b34d402e700,35,45),(0x48c41d8eef1e87507dde,35,49),(0x338eef39a828b750e10,36,38),(0x490896f6f62c3a26d,39,50),(0x9bc0f07c9a3dd472bc,40,49),(0x320276fcabe5ea5fbb6,40,50),(0x7b30ea9dc0631485ce12,44,49),(0x371c90fd2585ca4e41a0,44,50),(0x70ca92b5683fd3da84ce,45,45),(0x678e81e5cb88775149b4,45,51),(0x1004a5a9511109c4a56fc,46,49),(0x16f5b23724d3e9cd4173,46,50),(0x1d92e45f4d04523179d92,46,51),(0x9f81802fd877b0fe61fa,47,50),(0x64a9820756ba8d652062,48,51),(0x4a12f9d8231066b8e4e4,49,49),(0xcfbab47c1e0ebccc976,49,50),(0xc5700b2c86385904d294,49,52),(0x68aa110339e77a9e63e,50,52),(0x8d3ebb8341d4689b0878,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x5161d390f68e1d827f8,![0,0,2,-2,0,-1,-3,4,-1,-1,3,3,-3]),(0xe5e16d18e55dad508,![6,20,11,-18,4,-1,27,-34,-1,1,-13,-11,-40]),(0x5576ec33ec9c3520f8,![6,5,16,-40,-16,-2,-12,21,-2,-3,11,-8,-24]),(0x3ea048f4d130083b0da0,![2,1,-1,0,0,-1,2,0,-2,-2,3,4,-1])]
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
theorem conclusion : AffineWireTree.Solves t11427 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11427

namespace W113Vega13.C00.N11429
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11429
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11429.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3f0194ec645a,0x1120100111100,[.raw 2 0x17df55f 25 0xa340a3305320a2f142e0f2d0a230421040f020d1415013102]⟩,⟨2,0xe6d37c81edd2,0x110201000110,[.raw 2 0x35fdfd7 29 0x12d020a3305320530142f0f2c28240a22061d021a08180c1702133719]⟩,⟨2,0x849b7063472c,0x1002100111100,[.raw 2 0x1fdf55f 27 0x53305320f2e052d0221021a02180211020e14130131012f012d06]⟩,⟨2,0xdd95e4dda104,0x120100111100,[.raw 2 0x37df55f 12 0x133012f012d020408012b02]⟩,⟨2,0xad840f06f03a,0x112011000011,[.raw 2 0x35f5ff5 27 0x131012f012d06053305320f2e052d0221021a02180211020e1413]⟩,⟨2,0x3980149546f6,0x21011000011,[.raw 2 0x3f75ff5 25 0x131020a340a3305320a2f142e0f2d0a230421040f020d1415]⟩,⟨2,0x646793da3cd2,0x1001010111201,[.raw 2 0x1f7757d 8 0x132020304012d02]⟩,⟨2,0x1e13ecdfe90e,0x110211000011,[.raw 2 0x35f5ff5 29 0x131012f012d022408053305320f2e052d0221021a02180211020e1413]⟩,⟨2,0x2f5ab13504f2,0x110211001011,[.raw 2 0x35f5f75 18 0x131012f012d022402030a0132012e012d06]⟩,⟨2,0xe4a4676d207c,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x70589df6fc50,0x2110011000111,[.raw 2 0x35f5fd5 6 0x13402012e02]⟩,⟨2,0x417f98d1738c,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012d020004]⟩,⟨2,0x1f4b30280dcc,0x110101001210,[.raw 2 0x35ddf77 8 0x12d020304013202]⟩,⟨2,0x46ca58a9f172,0x1001011210011,[.raw 2 0x1f75df5 26 0x12a01290128012701261421141a461901af110133012f012d06]⟩,⟨2,0x6f71c4c0cc6a,0x20100101100,[.raw 2 0x3fdf75f 22 0x13302012a01290128012701261421141a460d01af11]⟩,⟨2,0x37489456c69a,0x10100201100,[.raw 2 0x3ddff5f 27 0x1330205340a30192f0a2d0221061e101906130411020f040d3217]⟩,⟨2,0x17eaba996032,0x1021011010011,[.raw 2 0x1f75df5 21 0x533052b022102190218040d0a0d0133012f012d06]⟩,⟨2,0x3a973d38d71c,0x1001010110201,[.raw 2 0x1f775fd 8 0x13202012d020304]⟩,⟨2,0x156467c801c0,0x1121011010011,[.raw 2 0x1775df5 22 0x12a01290128012701261421141a460d01af11013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11429.length) := [(0xc14a58217f14,3,16),(0x2d2f521d82c28,7,48),(0x315d0cf03c5a6,7,51),(0x141b244fa8494,13,33),(0x359a6f2b807e,13,52),(0x141294534e1c,14,25),(0x250a6ab3a774,14,36),(0x1a9ca4757724c,14,45),(0x18be0d5d9e264,16,35),(0xcd256735f66a,16,52),(0x3c4930452008,17,25),(0x31253adb99cc,17,36),(0xa0671ac68208,17,45),(0xc4a3174dd184,17,46),(0x113a51187e3a8,18,25),(0x11a6b784d5514,18,33),(0xbd9c0592c068,24,24),(0x3d0bbaaee218,24,26),(0x18972350655cc,24,36),(0x1ab3868a73f8a,24,44),(0x377ea302f19fe,24,46),(0x3917c429de858,24,51),(0x1780f3b848500,25,51),(0x972493cc309c,26,26),(0x2ae65d0c25f4c,26,35),(0x68fa1522a7518,26,45),(0x2725c46079d8,26,51),(0x4a516b88a200,26,52),(0xe34268968cd0,29,49),(0x3a711b3efbb58,30,35),(0x8ef469953f34,30,45),(0x495cb3e4afd0,31,34),(0x718354cd069d4,31,36),(0x234fc1c9e58dc,31,44),(0x227de41f8e596,31,45),(0x1f252eef29f6a,31,46),(0x1f955ae2e7666,31,48),(0x1afce4f710cc2,31,51),(0x2c502ad5d9d0,32,33),(0x152c619ac5624,32,34),(0x402a2e390ccc,32,35),(0x7585f7b0976a0,32,36),(0x1428111a10268,32,44),(0x58e1230ab5880,32,45),(0x2e344785cf7fe,32,46),(0xcad9a7441b9a,32,47),(0x29bb82f6a1d8e,32,51),(0x7440829d1294,33,33),(0x7a1276869c1ec,33,35),(0x3c912fa48e430,33,36),(0x108887ed91614,33,46),(0x3f6a14c567df8,33,47),(0x314375700f7d0,34,50),(0x28304fbce5f2e,36,48),(0x919a99d6315dc,36,50),(0x6adda154916c,38,47),(0xb50f5c504e4,40,47),(0x309dc2dd9ede,40,49),(0x80bae9acfb53c,44,52),(0x95c6f6cbafdce,45,45),(0x25fb2ebe10f50,45,52),(0x2b7a8ac44f5cf,46,50),(0x3e79345574a54,46,52),(0x72c0a54d8ffcc,47,50),(0x7d74e046a19,47,51),(0x11d15b06dc1e2,48,48),(0x3304d8e938906,48,50),(0x836bdba53028,48,51),(0x8a0d970f8523,48,52),(0x257cba3de882f,49,49),(0x6316e862946f,49,51),(0x1eeb13c7d4735,50,51)]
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
theorem conclusion : AffineWireTree.Solves t11429 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11429

namespace W113Vega13.C00.N11430
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11430
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11430.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3ca056e398b4,0x110101000120,[.raw 2 0x35ddfdf 19 0x12d020534052f052c0221021a041902100f0f]⟩,⟨2,0x3960bba22730,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x34ff5ec4ea4,0x110101000210,[.raw 2 0x35ddff7 8 0x12d020132020304]⟩,⟨2,0x538f4dcdade2,0x2100111100,[.raw 2 0x3fdf55f 12 0x134020204012f012d012b06]⟩,⟨2,0x7cdf655c6ca,0x112011000011,[.raw 2 0x35f5ff5 27 0x131012f012d06053305320f2e052d0221021a02180211020e1413]⟩,⟨2,0xe8e7eda7606,0x1112011000111,[.raw 2 0x15f5fd5 22 0x12a01290128012701261421141a460e01af11013402]⟩,⟨2,0x1ad13fb29fa4,0x110211000111,[.raw 2 0x35f5fd5 23 0x7d32193001962d042901283224641f0a19029311012e02]⟩,⟨2,0x202a0b2d189a,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012d020004]⟩,⟨2,0x370b20a72076,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b020a340a3305320a2f0f2d0a230421040f020d1413]⟩,⟨2,0x41f9fe1e15dc,0x120100111100,[.raw 2 0x37df55f 23 0xa340a3305320a2f0f2d0a230421040f020d1413012b02]⟩,⟨2,0x1d21374d483a,0x1121011000011,[.raw 2 0x1775ff5 12 0x12f012d012b060133020404]⟩,⟨2,0x1fcb45a87e98,0x1001010111021,[.raw 2 0x1f7757d 19 0x534052f052c0221021a041902100f0f012d02]⟩,⟨2,0x2a464629ea68,0x1001010111201,[.raw 2 0x1f7757d 8 0x132020304012d02]⟩,⟨2,0x21ca6628e1a,0x1001011210011,[.raw 2 0x1f75df5 26 0x12a01290128012701261421141a461901af110133012f012d06]⟩,⟨2,0x201d4cc5d158,0x20100101100,[.raw 2 0x3fdf75f 22 0x13302012a01290128012701261421141a460d01af11]⟩,⟨2,0x257cc8e27f6a,0x110100201100,[.raw 2 0x35dff5f 26 0x133012f012d06012a01290128012701261421141a461901af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11430.length) := [(0x12f9a70ca11d4,3,25),(0x43fcd21d3450,3,26),(0x771a8a5ed0,6,18),(0x3d6a2728789a,6,44),(0x340ff8140afdc,6,52),(0x31127583d3bee,7,51),(0x2306cc7c257c,11,26),(0x4221ad96c88,13,33),(0x23a2bb1611d4,13,36),(0xe48552db0c,13,40),(0x83047973ccb4,13,44),(0xcc8d10f66f52,13,47),(0x8079deb6bf6,13,51),(0x487713a572,14,40),(0x23a2bb1611d4,14,49),(0x162f62d57ed4,15,31),(0x124b5306f9e64,15,35),(0x38e1b076ec7c,16,24),(0x41c2ae776564,16,31),(0x6817e285ff4,16,35),(0x1a3fcbac9f7a,16,50),(0x1f2fb86278,17,26),(0x5dff22911104,18,25),(0x1303cb5252f4,18,32),(0x1f0858774050,18,50),(0x11d15d8b08ea,19,45),(0x3c323885ab58,24,24),(0x120289ed70bc,24,26),(0xdbdd2b403a8c,24,46),(0xb74983433cce,24,47),(0x996b44c217fa,24,51),(0xa6a3f6858f4,24,52),(0x18f1c91b4b0c,25,44),(0x26787fcf1692,25,45),(0xc5ff2c594394,25,49),(0x8b9cc55db950,25,52),(0x491f0fa2365c,26,26),(0x2dcba70930238,26,35),(0x1545e79bfe99c,26,36),(0x12b8b28d6b3cc,26,45),(0x11c7cacb310,30,45),(0x2fecaf57fd20,31,35),(0x51e1074dfe88,31,36),(0x934269a106,31,47),(0x5f5486369842,31,48),(0x26c1b84685f2,31,49),(0xc45448a12ce4,31,51),(0x7eb7706a1b9c,31,52),(0x3e2c175cfb60,32,33),(0x30d2ff072759c,32,35),(0x36236d6faeaac,32,36),(0xd9fc4b204532,32,44),(0x1b855d4c7fdf6,32,45),(0xd78292975652,32,47),(0xf318543bbae,32,51),(0x2588820547d6c,32,52),(0x3e01a4a1e7c0,33,33),(0x17b16f9d7fde8,33,36),(0x10860fcff36a4,33,47),(0x39c1832b08b2,33,52),(0x3426a5036236a,36,50),(0x5a50f02de5a,40,50),(0x12bab7a803ed,42,45),(0x670222f1af1,42,50),(0x2eb83c9ebbaa,44,50),(0x166e494c9b860,45,45),(0x89a2ddb8e4d,46,50),(0xdaec950312b,47,50),(0x1c5fb753bff96,48,50),(0x22d479d1a92e4,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11430 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11430

namespace W113Vega13.C00.N11434
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11434
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11434.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x54ba3e3,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02052f052c0a240a22021d041804170a001411]⟩,⟨2,0x5fbbbda,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d0201340132012c020408]⟩,⟨2,0x7657267,0x1001010100120,[.raw 2 0x1f777df 12 0x134020132012d012c020408]⟩,⟨2,0x850f7e0,0x1001010111021,[.raw 2 0x1f7757d 12 0x1340132012c020408012d02]⟩,⟨2,0xb0b7564,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩,⟨2,0xd7005a8,0x2100100111100,[.raw 2 0x37df55f 6 0x13102012b02]⟩,⟨2,0x5b3ca6,0x110101011021,[.raw 2 0x35ddd7d 12 0x132012d012c020408013402]⟩,⟨2,0x146dd33,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x67f6b18,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020604012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11434.length) := [(0x5ced2,0,0),(0xb9c0f,0,1),(0xb9e5f,0,2),(0xb9ed0,0,3),(0xb9e0d,0,4),(0xb9d88,0,5),(0xb9cd6,0,6),(0x8fd711e,0,7),(0xb9f2b,0,8),(0xb9f55,0,9),(0xb9cd7,0,10),(0xb9e13,0,11),(0xb9d8b,0,12),(0x4353df47,0,36),(0x5ce11,1,1),(0xb9fca,1,2),(0xba0e7,1,3),(0xb9eb2,1,4),(0xb9ce5,1,5),(0xb990d,1,6),(0xb9f99,1,7),(0xba05e,1,8),(0xb9ddc,1,9),(0xb9dba,1,10),(0xb9dda,1,11),(0xb9f1a,1,12),(0x5cf78,2,2),(0xb9be5,2,3),(0xb9def,2,4),(0xb9ee1,2,5),(0xb9dcb,2,6),(0xfd284989,2,7),(0xb9ba7,2,8),(0xb9d61,2,9),(0xb9de0,2,10),(0xb9f72,2,11),(0xb9cc4,2,12),(0x4ae739f9,2,35),(0x5c4c3a65,2,36),(0x46ca946d,2,44),(0x98e77bb4,2,45),(0x2148e9bf,2,48),(0x5ce36,3,3),(0xb9e08,3,4),(0xb9d5d,3,5),(0xba130,3,6),(0xb9b3e,3,7),(0xb9cfa,3,8),(0xb9bad,3,9),(0xb9de3,3,10),(0xb9de3,3,11),(0xb9e15,3,12),(0x5cf61,4,4),(0xb9d99,4,5),(0xb9d1e,4,6),(0xb9d23,4,7),(0xb9e44,4,8),(0xb9d7c,4,9),(0xb9c6b,4,10),(0xb9f07,4,11),(0xb9dfa,4,12),(0x215e4ba2,4,47),(0x7248b098,4,50),(0xb7d95c2,4,52),(0x5cfc8,5,5),(0xb9c69,5,6),(0xb9f46,5,7),(0xb9c6b,5,8),(0xb9ee4,5,9),(0xb9e6d,5,10),(0xb9dcf,5,11),(0xb9d7a,5,12),(0x5ce7e,6,6),(0xba055,6,7),(0xba187,6,8),(0xba064,6,9),(0xb9dc8,6,10),(0xb9b98,6,11),(0xb9e42,6,12),(0x2f5f8e74,6,45),(0x5ce7a,7,7),(0xb9af4,7,8),(0xb9d53,7,9),(0xb9f45,7,10),(0xb9dd9,7,11),(0xb9d34,7,12),(0x9f8fc92,7,32),(0x189b6949,7,33),(0x5cf2b,8,8),(0xb9c64,8,9),(0xb9c6c,8,10),(0xb9e7f,8,11),(0xb9dca,8,12),(0x5cfae,9,9),(0xb9ceb,9,10),(0xb9ef8,9,11),(0xb9c0a,9,12),(0x5d0c4,10,10),(0xb9ada,10,11),(0xb9f2c,10,12),(0x5d042,11,11),(0xb9ce8,11,12),(0x260b1bb8,11,32),(0x5cf9e,12,12),(0xaaa7664,13,33),(0x81cc215,13,35),(0xecd2328,13,44),(0x45e99e4,13,46),(0x9ee2da5,13,48),(0x9228a1b,13,50),(0xd8d3b6,14,29),(0x1ce6013a,14,35),(0x2557026f,14,36),(0xe57951e,14,44),(0x19c954c2,14,48),(0xa3fcf4e,15,48),(0x3dd120d,18,36),(0x377b54d5,24,34),(0x4b6fdbff,24,35),(0x43a977ff,24,36),(0xb5ebc98,24,44),(0x1b4f765c,24,45),(0x1d95349b,24,46),(0x2480f286,24,47),(0x89f4e81,24,52),(0xf1c1eeb,25,32),(0x4276c79f,25,35),(0x31b123,25,40),(0x391cb76a,25,43),(0x2081d0db,25,44),(0x1d207d3,25,45),(0x2c7cad57,25,46),(0xba659b0,25,48),(0x2cb665,27,45),(0x74a0a0,31,45),(0x10fb175d,32,36),(0x79a9a8f,32,43),(0x35f181dc,32,44),(0x11e8e0d1,32,45),(0x149b33cd,32,50),(0x166ff6,32,52),(0x6b591f9,33,35),(0x3cc8b7,33,40),(0xd16b4,33,47),(0x3e1775e,33,52),(0x63a1d8bd,34,51),(0x3f5b8ade,35,51),(0x81a84418,36,48),(0x19694762,36,49),(0xba8db32,36,50),(0x57ce3d8d,44,51),(0x23519414,45,45),(0x10cb65c1,45,50),(0x4e88b40,45,51),(0xbbfda87,45,52),(0x2894da30,46,51),(0x1db67879,48,49),(0xfe6f98,48,51),(0x65524d1,48,52),(0xcd0ea9e,49,49),(0x3a7eb3b9,49,50),(0x143d0727,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x157586d,![1,-2,0,-2,-1,2,-1,1,1,-2,4,-4,0]),(0x26bd8cd,![1,3,1,1,0,0,-2,0,-1,-4,0,0,3]),(0x61c9aad,![0,1,1,0,1,-2,-1,-2,0,1,-4,4,2]),(0x1199514,![2,-3,-1,-3,1,1,1,0,4,2,-2,1,-4]),(0x24c05f2,![2,-1,-4,2,2,-3,2,0,0,1,1,-1,2]),(0xad674,![17,33,-13,-35,-4,10,40,-24,-32,-12,5,9,-11]),(0x1568a2,![8,2,4,3,16,-9,-8,-11,18,9,-40,31,-11]),(0xb5da2,![12,-22,-14,-4,-12,-4,40,0,8,23,-5,-8,-17]),(0xce5fe,![8,1,21,-32,-5,32,-7,10,-40,21,-2,18,-24])]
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
theorem conclusion : AffineWireTree.Solves t11434 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11434

namespace W113Vega13.C00.N11435
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11435.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x2ceca,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02052f052c0a240a22021d041804170a001411]⟩,⟨2,0x2ef51,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,30855,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,34079,0x1201010111001,[.raw 2 0x1f7757d 6 0x12f02012d02]⟩,⟨2,49970,0x1001210111001,[.raw 2 0x1f7757d 21 0x52f052c0a240a22021d041804170a001411012d02]⟩,⟨2,0x33626,0x2100100111100,[.raw 2 0x37df55f 6 0x13102012b02]⟩,⟨2,86996,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020604012e02]⟩,⟨2,34,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012d020004]⟩,⟨2,0x33931,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11435.length) := [(4342,0,0),(10510,0,1),(10271,0,2),(9721,0,3),(8923,0,4),(9343,0,5),(9558,0,6),(8470,0,7),(9345,0,8),(8369,0,9),(9141,0,10),(10362,0,11),(9387,0,12),(4320,1,1),(9418,1,2),(9100,1,3),(9235,1,4),(9701,1,5),(8508,1,6),(9916,1,7),(9758,1,8),(8471,1,9),(9806,1,10),(8869,1,11),(9955,1,12),(0x91ed0,1,35),(4657,2,2),(10009,2,3),(9704,2,4),(9200,2,5),(8573,2,6),(0x5ebb86,2,7),(9196,2,8),(9097,2,9),(8938,2,10),(9563,2,11),(10085,2,12),(0x2a0833,2,34),(0xf2fd4,2,44),(0x19b358,2,46),(0x19ec09,2,48),(0x6b127,2,50),(4461,3,3),(8546,3,4),(9913,3,5),(9080,3,6),(9336,3,7),(9837,3,8),(8129,3,9),(9985,3,10),(9040,3,11),(9549,3,12),(0x11010f,3,45),(4687,4,4),(9726,4,5),(9361,4,6),(9321,4,7),(9719,4,8),(8771,4,9),(9864,4,10),(9473,4,11),(9222,4,12),(0x5089d3,4,45),(0x12a05d,4,50),(4552,5,5),(9418,5,6),(9342,5,7),(9093,5,8),(9871,5,9),(8877,5,10),(9665,5,11),(9478,5,12),(5045,6,6),(9934,6,7),(9442,6,8),(10975,6,9),(9681,6,10),(8362,6,11),(8785,6,12),(4476,7,7),(9330,7,8),(9366,7,9),(9456,7,10),(9769,7,11),(8999,7,12),(4561,8,8),(9860,8,9),(8915,8,10),(9689,8,11),(9460,8,12),(5353,9,9),(10302,9,10),(8409,9,11),(7897,9,12),(4553,10,10),(9501,10,11),(9357,10,12),(4671,11,11),(10014,11,12),(4967,12,12),(0x23661,13,26),(62838,13,44),(0x1f802,13,50),(44044,13,51),(0x9fd7e,14,36),(0x5ed5e,14,44),(0x4a364,14,46),(0x8098b,14,48),(0x1df00,15,48),(0x19487,22,35),(5021,23,52),(0x127594,24,34),(0x14c08f,24,36),(0x5793d,24,44),(0x2d69c,24,46),(0xdf376,24,47),(0x1aa0c,24,48),(0x3d81f,24,50),(81039,25,28),(88316,25,32),(0x12fba9,25,35),(1144,25,38),(3330,25,40),(0xbcc87,25,43),(0xa3378,25,44),(79562,25,45),(0x58323,25,46),(0x33e64,25,48),(0x5685c,25,52),(0x29d11,26,35),(5096,26,40),(8083,27,52),(0x1a09d,29,51),(10763,30,52),(0x99579,31,35),(0x825a9,31,52),(0xd49de,32,44),(53227,32,50),(0xa86d5,33,35),(0x10cb10,34,51),(0x23370,35,36),(0x208e0,35,41),(0x6f1bf,35,48),(0x22aa10,35,51),(0x272fe8,36,48),(0x99271,36,49),(44553,40,52),(59048,41,52),(8958,42,52),(0x2557a,43,44),(0x1b8f2,43,51),(0x1a1d58,44,51),(0x88e70,44,52),(0xc2488,45,50),(0x15c3df,45,51),(0xc524e,46,51),(0x42fe0,47,52),(0xa7a4e,48,48),(0x1139a5,48,49),(0x65927,48,51),(0x690d2,48,52),(25391,49,49),(0x142813,49,50),(0x8c73a,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(83,![21,-40,0,-29,-27,21,2,14,21,-8,29,-38,-9]),(425,![6,-9,9,-18,10,18,11,14,18,8,-40,20,-32]),(0x19393,![0,0,1,1,0,0,1,-2,0,2,-4,3,-1]),(1019,![18,17,17,19,-4,-2,-27,-7,-2,-40,-12,18,25]),(417,![17,-26,-2,-4,-40,12,22,4,12,15,17,-39,-17]),(1086,![7,-10,4,-9,-2,7,-1,-11,7,12,-20,14,-6]),(1606,![40,-17,-28,18,22,-10,-22,27,-10,27,-15,-15,20]),(94769,![1,-1,-1,0,-2,1,1,2,1,-1,3,-4,-1])]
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
theorem conclusion : AffineWireTree.Solves t11435 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11435

namespace W113Vega13.C00.N11439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x4c115f3b3f2bfc0,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13602012f012d012b06]⟩,⟨2,0x108dece31cfbde4,0x2111011000011,[.raw 2 0x3575ff5 10 0x12f012d012b06013602]⟩,⟨2,0x25797d2888308a,0x1000100111200,[.raw 2 0x1fdf57f 8 0x136020130020604]⟩,⟨2,0x16698a4897e044a,0x1001010111201,[.raw 2 0x1f7757d 6 0x13502012d02]⟩,⟨2,0x14415f6dbb35b96,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x8cbd916aa3d5b8,0x110201000110,[.raw 2 0x35fdfd7 25 0x12d02193305320530052c01280a24081f0a1a021802172315]⟩,⟨2,0x615d482cecfcd8,0x111211000011,[.raw 2 0x3575ff5 21 0x13302320130022d012c012b020904070211013602]⟩,⟨2,0x1a4c6df1006610,0x111201000011,[.raw 2 0x357dff5 21 0x13302320130022d012c012b0209020f0136020704]⟩,⟨2,0x15fdb7b00dcc302,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x116081d58d4a65e,0x110201001011,[.raw 2 0x35fdf75 25 0x132012d012c060a340f330a300a240420021b04190a181911]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11439.length) := [(0x668ce4398abb7ec,3,13),(0x3331e667aad234,3,38),(0x5d22b26d555dda,3,39),(0x257e23f6d77f4a,7,38),(0x873391d9bfc7c,7,39),(0x6c765fc3e3886,7,40),(0x287d5cdc8067c28,11,14),(0x42ab2e27aff70b0,11,33),(0x219cd63b43d5d50,13,13),(0x105e670e850b68,13,17),(0x1161ae156bbc5484,13,35),(0x9f77785380b7c2e,13,44),(0x420b99eedb4ee56,13,45),(0x5ad4f1096b5376,13,46),(0x67f4b6fc47a2830,13,50),(0xaa867eb8c2abb0,14,14),(0xbc551c0b9127fa4,14,35),(0xdb287af6951ca6,14,45),(0x111da3d1bc66bec,14,49),(0x26bead89007b7c,15,31),(0xbbb739903be8bc,16,32),(0x292f938b0e32624,16,35),(0x1fc0141debbc514,16,54),(0x16e27380aa14432,17,45),(0x1b49493dd254818,19,35),(0x3719114ac5546c,21,31),(0x42660a065c4c4e,21,48),(0x20e7b9f66ea8db4,22,31),(0x21c4d9be696b188,22,48),(0xca5926ec13e23c,23,48),(0x2bfb8cfba02af08,24,24),(0x2c0a05bd4201fa,24,40),(0x2e9a2121bd84a26,24,44),(0x756b521a5a35aa,24,51),(0x6b7fad2dc67904,25,25),(0xd37ece7f4c0e50,25,28),(0x12afe9148df7c04,25,29),(0x22df053dfe511ec,25,35),(0x7bac844f0094c,25,39),(0x2abf8f9f10e9b4,25,40),(0x38c536da452668e,25,44),(0x12d9fc7b75f68b8,25,50),(0x14ad00354f721be,25,51),(0xe65f576082a5048,26,35),(0xda4a49ee92a40c,26,44),(0x6d1b0e3ca410186,26,45),(0x6e4f4cb6e72974,27,48),(0x596e091ed85fc4,29,32),(0x2681c8a1e8e46d8,30,32),(0xd061b0d2286bc0,31,45),(0x178831c29b9c6c4,31,48),(0x22a173de80c99a,31,52),(0x262b49b299e0088,32,36),(0x3525dfc0d178a2,32,40),(0x25465551ef1178,32,41),(0x7f4fe0c79233ed2,32,44),(0x4bc001c9d9d9cf0,32,50),(0x79671bb1849acd6,32,51),(0x4bc7a817c47b2a4,33,34),(0x3a9f2665ff6be1c,33,35),(0x3ecbf50b2911204,33,44),(0xc287015af0ffaa,33,45),(0xf504f674b7c874,33,49),(0x50beb46be30ecbe,33,50),(0x35d41a479b92b6,33,51),(0x13680bef5b11694,35,39),(0xeb5893f4c3114,35,42),(0x3200808f2b5a56,38,45),(0x3b10f5b28b1525,40,48),(0x3f45de573c9f87,40,53),(0x1150785cd126db,42,48),(0x37d0dc749abd8e6,44,52),(0xd1d3b1e1980b1c7,44,53),(0x26fb35786b3a1b1,44,54),(0x18345c1b2a7b4a6,45,45),(0x41c21c55d3edfb9,47,53),(0x4cdea044c0b02b8,48,53),(0xc947b64d6d4fc8b,50,53),(0x12f7fe0ba2c14137,51,53)]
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
theorem conclusion : AffineWireTree.Solves t11439 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11439

namespace W113Vega13.C00.N11441
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11441
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11441.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x7c73d5ab6b0eb4fe5e5e6923ea0,0x110201000110,[.raw 2 0x35fdfd7 25 0x12d02193305320530052c01280a24081f0a1a021802172315]⟩,⟨2,0x8adbfb0721fc158160bac9c84da,0x1001010111201,[.raw 2 0x1f7757d 6 0x13502012d02]⟩,⟨2,0x5f3a595614f80c0989daa0560d4,0x112011000011,[.raw 2 0x35f5ff5 10 0x136020135012e012d06]⟩,⟨2,0x5a121be53c1b787ba233185d56,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013102]⟩,⟨2,0x513b66dc03658b13ed7b4741d92,0x110101000210,[.raw 2 0x35ddff7 6 0x12d02013502]⟩,⟨2,0x4f793d1f38b8e76e3d269faf6a4,0x1002100111100,[.raw 2 0x1fdf55f 10 0x135012e012d06013602]⟩,⟨2,0x6ee77c58145ad675e7f96e9eeee,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013602]⟩,⟨2,0x8c8ea35e82e242f4183a4bbeae,0x110211000110,[.raw 2 0x35f5fd7 10 0x12d020704012e020004]⟩,⟨2,0x15f81f2bb6e03c83062d3303166,0x110211000011,[.raw 2 0x35f5ff5 12 0x1360224040135012e012d06]⟩,⟨2,0xa023f2cf2edb04711b28ca465a,0x110201001011,[.raw 2 0x35fdf75 25 0x132012d012c060a340f330a300a240420021b04190a181911]⟩,⟨2,0x3aa167b9f2bf2e086bf3f38e7ec,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩,⟨2,0x1ffbc520a74fec950bd65642cc2,0x2100100111100,[.raw 2 0x37df55f 6 0x13102012b02]⟩,⟨2,0xa0797b592817b5dfaa89a86bcd4,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x18adf721f0cee9d864e3726d396,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11441.length) := [(0x214da0bc0351908c54f750ced7d4,1,52),(0x692298303396630a03b3c92ec50,4,14),(0x1663864f3a202c92a9033b729598,4,28),(0x130a2692e4d4f283af0e69aa454c,4,31),(0x1ac24b049fc713325daafbddd25e,7,43),(0x41bf86bb13fe409d31f6e845afc6,7,51),(0x528cbe6e988be9a25c128812624,13,32),(0x2239e42b451ece8c95ad2c24e1ec,13,35),(0x8ceb1cbe1d35b140b581fbb8388,13,43),(0x7e291ed107a205cb037e549f69a,13,44),(0x2ddd2cd9ce6f0d9926ed51f9276,13,50),(0x178314a0aa55feef3f61d7763be2,13,54),(0x2bdc21984df059688fec7e5abe0,14,25),(0x31689c324858bbfe0fc4b8780668,14,35),(0xa4dad907a61ab81afca8ae7d698,14,36),(0x48015475bef73ead2c71caa9380,15,48),(0x129064cda48fcf6e3d97ed7f605c,16,32),(0x51b98250c35d144b03fb49339cc,16,52),(0x16e951c399586504f13cf7339c,18,25),(0xb13bf9740ab92f758e28a5e6aa4,24,24),(0x496ed2d12636d394f287671ce5b4,24,35),(0xf9a051c295036b61c03e271f38a,24,44),(0x1cf0603ae5fb08376d962d6ca2ce,24,45),(0xc844d1e52ce3b5979471e38ffc8,24,51),(0x159a2790311055522642f9220790,25,32),(0x26ad96bdc194ae15369f878b6ccc,25,35),(0x43230973a7c936f547bff255fee,25,43),(0x3a313a8fb4f19fa7d83580baf6d8,25,44),(0x15f8558dae60afe38e19c185ef42,25,50),(0x145b8b41e2d9aa1261529320f1c8,25,51),(0x8c04b5eec099582461727c66a4c,25,55),(0x3aae9a03809fb448b52cbfac2854,26,35),(0x145985adca3c85fd5e623e945208,26,45),(0x9ac6cd6cc4f4ecaa415e8d9c65c,26,48),(0x174c804fc41a22daf285cfd4e2,26,52),(0x6e273bb8a1d4a213c9146f85a4,31,44),(0x28db204989639c8c9634baa6bcc,31,48),(0x1d90c6a79e6b327fd07fb3f2018,31,51),(0x778dbd420dcfef5af01d13c3f10,32,32),(0x5321ebe55263d7f9bf899db2c,32,36),(0x95de22fb851675a9483be307e,32,40),(0xed3d3b7282ebf92cf2b5cf9a2,32,41),(0x37d64ca328de74dec52fa7df7204,32,44),(0x2749f27949524327bd1b135b673c,32,46),(0x2c998e670784d7657de4faa7fb8e,32,50),(0x101ccd6e2a9d33c34345c9691558,32,51),(0x1195c5592f13ebca5bc02eeefae4,33,35),(0xc0d02933c746ccb163f2a35e24e,33,44),(0x14c9c805e949197f8df143f05426,33,52),(0x31112b8b5e16958ba8a2eda84cc0,34,52),(0x5f0303eb5756277783d1cc6829e,34,53),(0x2f0b14b84415166ef3eda01768,35,38),(0xe4d896a556de222ba48c7d793350,35,45),(0x18f8f53a1da481b50ebd9d0bc7a2,35,52),(0x68af883642a23a673a9e92e5b208,36,53),(0x2b287f7b4e8baf67d75acff7fa94,36,55),(0xe20af90f899f930e908ffcc1dc6,44,48),(0x47c7d7d8c726f0c063c687fe224b,44,52),(0x1dda8af88ea87f70c9e566f72b83,44,53),(0x390906a9b771eea18c8cbca798d4,45,45),(0xccbb7a0865d721bbfef1c9fbbaa,45,52),(0x15523f2ca75396e591d813c76213,46,52),(0x317bed3f632362d5b22ef5659ea,47,48),(0x2adb5f8d462b4839837498c7932e,47,53),(0x13f7abc419a3a50ad00f6d44deca,48,48),(0x26c95c582ceb29e81e62be22d379,48,50),(0x19ffc7f58dc0ac9dbbb4ac166499,49,52),(0x29acd63444130f777f1cabdf8341,49,53),(0x598101b386999221d33f572b723,50,52),(0x58341c846d515b9eafdb8f4d4f80,51,53),(0x31368b4d2115f51719e8a1af8535,51,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x17f11e9ba5a2790c646fedfcec,![25,-5,-7,16,40,-9,-10,-16,-13,23,-25,8,18]),(0xc33dca55e974038432f7e7758,![15,34,-8,-8,15,1,35,-40,-15,-25,14,14,-24]),(0x6d3cfa6fc6d040890c454d820,![14,20,40,-7,-8,1,-26,8,-4,-16,9,-1,-20]),(0x1c2bb6705760fdad5d593b7da0,![10,-9,-6,30,-3,9,-40,29,-18,27,-1,-34,25]),(0xcfcf25e0234feddb57ba93578,![38,-40,-18,-31,9,-1,12,19,7,20,21,-13,-38]),(0x135d7b4996084c2cdc971d464,![14,14,-1,2,-19,-40,1,13,27,-1,-1,-7,7])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11441 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11441

namespace W113Vega13.C00.N11442
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11442
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11442.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x112b15366a0,0x1002100111100,[.raw 2 0x1fdf55f 10 0x135012e012d06013602]⟩,⟨2,0x14f64f1d174,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013602]⟩,⟨2,0x1c972a7a674,0x112011000011,[.raw 2 0x35f5ff5 10 0x136020135012e012d06]⟩,⟨2,0x21b2bc92b1c,0x1001010111201,[.raw 2 0x1f7757d 6 0x13502012d02]⟩,⟨2,0xdc46145b0e,0x211011000011,[.raw 2 0x3d75ff5 6 0x13602013102]⟩,⟨2,0x1a504ce8c7e,0x110201000110,[.raw 2 0x35fdfd7 25 0x12d02193305320530052c01280a24081f0a1a021802172315]⟩,⟨2,0x877ee43d68,0x110101000210,[.raw 2 0x35ddff7 6 0x12d02013502]⟩,⟨2,0x2115520087e,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x3aa47a4434,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11442.length) := [(0x13ae76075e94,2,49),(0x214aac479d8,4,18),(0x34d8a4e784,4,22),(0xd9ae2382e0,4,28),(0x12ab7303330c,4,44),(0x1df184e44d4e,7,43),(0x638f9c14386,7,44),(0xf8f45d2588c,7,45),(0x5611f0eb192,7,51),(0x180c73ca218,13,32),(0x89d4eeee618,13,35),(0x3241d1de52c,13,43),(0x16092428832,13,44),(0x3a32f631674,13,48),(0x5c1b1789db2,13,50),(0x17cb1d08d7c,13,51),(0x3c68544b408,13,54),(0x251ee03af6,13,55),(0xef957a1dd0,14,25),(0x373da93a2c8,14,36),(0x8975a47848,14,55),(0x1131a8637c0,15,32),(0x3949bee984,15,35),(0x1ccae760dbc,16,32),(0x161da06e200,18,25),(0x2971adb0c,22,52),(0xc8d7ef6130,24,24),(0x325c935b988,24,35),(0x44cd1386bb2,24,55),(0x3045f650074,25,32),(0xf4a4866bb4,25,33),(0x590be77f570,25,35),(0x553d2e3ac4e,25,44),(0x1b6b6cf4b12,25,45),(0x1b6575a1c34,25,48),(0x65359899d8a,25,51),(0x886214d1b0,26,26),(0xa4bed4d7db0,26,35),(0x1bb33fe56ec,26,45),(0x11208b0413e,26,48),(0x19681aed3a0,26,53),(0x428dcc00e50,30,35),(0x66314146e00,31,35),(0x6fbba3e46,31,43),(0x235bc92052e,31,45),(0x14ed7f09f16,31,51),(0x38c4d9deb1c,31,55),(0xa84932b4db0,32,35),(0x634ccfea0a4,32,36),(0xa1ddc0efa,32,40),(0x653bfc73562,32,44),(0xaaf0a8fbf88,32,46),(0x4748df4be14,32,50),(0xf72530ae2c,32,51),(0x12769b9a0c8,33,33),(0xd1880beeb0,33,35),(0x17b5c480b74,33,36),(0x1180080cd52,33,48),(0x1b41785b214,33,50),(0x51b39bb04a0,33,52),(0x9bb8aba24f4,34,52),(0x32479a2ec106,35,45),(0x13210c34fbda,35,52),(0x5e0ba84d924,36,53),(0x141cdf6e73e0,44,52),(0x89d3b7ad64b,44,53),(0x10997c37eca6,45,45),(0x24076248aa7,45,49),(0xa4d1500e3,46,52),(0x7ac9aa04738,47,53),(0x3e2666dfc85,48,48),(0x4adfc8e2a43,48,55),(0xd57209cf61f,49,52),(0xba2a15be65,50,52),(0x33116ff19ba,50,53),(0x3443d882e60,51,52),(0x163c87a29872,51,53),(0x16411f0b8b7,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x195cfcd27f4,![4,-3,-1,-2,0,0,0,2,0,1,1,1,-4])]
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
theorem conclusion : AffineWireTree.Solves t11442 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11442

namespace W113Vega13.C00.N11443
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11443
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11443.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x26a4198cbc,0x1001210111100,[.raw 2 0x1f7755f 24 0x12a01290128012701261421141a461801af110135020004]⟩,⟨2,0x2647e6f9c,0x1001010111120,[.raw 2 0x1f7755f 23 0xf350a230220081a0618020e020d0a030f110135020004]⟩,⟨2,0x1d50d0862c,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020604012e02]⟩,⟨2,0xf20c0ec14,0x1001010110021,[.raw 2 0x1f775fd 27 0x5350a330a30052f052c14240a23041a06190a041915012d020304]⟩,⟨2,0x1d2fed4fd0,0x110101001120,[.raw 2 0x35ddf5f 27 0x12d02030405350a330a30052f052c14240a23041a06190a041915]⟩,⟨2,0x1bcf4f8f90,0x2110011000111,[.raw 2 0x35f5fd5 6 0x13402012e02]⟩,⟨2,0x2461d322c,0x1001200111100,[.raw 2 0x1f7f55f 19 0x12e020204013501320130012b02240207020d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11443.length) := [(0xbe3afb5c90,0,13),(0x1c9df5e858,0,31),(0x119c0b710a8,2,15),(0x9211f69d4,2,48),(0x121f9ed75bc,2,49),(0x2d595474308,2,53),(0xc01af1d65c,3,52),(0x456fe33e38,4,14),(0x5335df9250,7,14),(0x2f2459b228,7,22),(0x285900ee080,7,43),(0xae569f6a3c,7,44),(0x89d78bc160,7,51),(0xbcb561770,13,14),(0x2407422108,13,33),(0xb42b45e450,13,35),(0x210024b94c,13,44),(0xcf5c74f8c,13,50),(0x704f51b32c,13,51),(0x6a5098958,14,25),(0x21cf786e28,14,35),(0x140a5d69c0,14,47),(0x4f6b7db2ba,14,52),(0x801da26794,14,53),(0xaba5107da8,15,35),(0x121b7ac60a,17,52),(0x2ef9d9a33c,21,35),(0x27049340a6,21,48),(0x41d63b3fb8,24,24),(0x87a99fa160,24,44),(0x6ddc79d746,24,48),(0x22238c4e76,24,49),(0x21d8703ac4,24,51),(0x344234175c,24,52),(0x206f806170,24,53),(0x1588f354f6,25,32),(0xa4c98558e0,25,35),(0x2b16c8e2d6,25,44),(0x17d2f1d968,25,48),(0x41235a230,25,50),(0xb586703d52,25,51),(0x1449f5d2e8,25,53),(0x95f85ab9e4,26,35),(0x177cecd19e,26,49),(0x3a7c31d7f4,26,52),(0x7e0b6a5dcc,27,35),(0x94a5eb7c8,31,32),(0x55c5eb1ca0,31,35),(0xe08bd9dc28,31,36),(0x138d026c,31,40),(0x3b0ef0aa66,31,44),(0x1f52ed0dfc,31,48),(0x373a5dd34e,31,51),(0xa7ddcc10c,32,34),(0x506560ec2,32,35),(0x96fe6001e0,32,36),(0x2274b887f,32,40),(0xcd18aed5,32,42),(0x2433a980fb,32,44),(0x1099cd6fc3,32,47),(0x4f4d832f24,32,48),(0x41235a230,32,50),(0x36b586bda2,32,52),(0x5aba239712,32,53),(0x47e01ebcc,33,33),(0x4568e7ff10,33,35),(0x27c9e23c2c,33,44),(0x12f56c016c,33,47),(0x1161e6d2e2,33,50),(0x44c6d335be,33,53),(0x8c0faa992,35,38),(0xb97f5346,38,52),(0x19f2cd1ac,39,52),(0x8ed02310b8,44,52),(0x288b6079cc,45,48),(0x9d1accc123,48,48),(0x9d1accc123,48,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11443 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11443

namespace W113Vega13.C00.N11444
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11444
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11444.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0xdf3c15b3da8,0x120100111100,[.raw 2 0x37df55f 25 0x534053305310a30052c0a240a2302210620020f1415012b02]⟩,⟨2,0x2877026057a,0x1001010110021,[.raw 2 0x1f775fd 27 0x534053305310a30052c14240a23021a0619020d1415012d020304]⟩,⟨2,0x11e02ffdad9c,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b020534053305310a30052c0a240a2302210620020f1415]⟩,⟨2,0x147deeedde58,0x110101001120,[.raw 2 0x35ddf5f 27 0x12d0203040534053305310a30052c14240a23021a0619020d1415]⟩,⟨2,0x4299f820d80,0x1001200111000,[.raw 2 0x1f7f57f 19 0x12e02053014240220021f021b0219020e0f0f]⟩,⟨2,0x122bb42d5fa8,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012d020004]⟩,⟨2,0x3a91dd0fea0,0x1112011000111,[.raw 2 0x15f5fd5 22 0x12a01290128012701261421141a460e01af11013402]⟩,⟨2,0x301f47215f8,0x2100111100,[.raw 2 0x3fdf55f 12 0x134020204012f012d012b06]⟩,⟨2,0x2a16c602994,0x1112011000011,[.raw 2 0x15f5ff5 12 0x12f012d012b060134020204]⟩,⟨2,0x1c190dd54f4,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13302012a01290128012701261421461f141a01af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11444.length) := [(0xfc5be91287b0,2,48),(0x1a7833e3685c,3,44),(0x22e4459191ea,4,48),(0x45eea9a19fc,6,38),(0xbfb17d9ec4,6,40),(0x380ee3b8efa0,6,43),(0x16a5269ef3f4,7,15),(0x5db5504462,7,40),(0x6f12cfbbfc,7,42),(0x907fefbfa2c0,7,48),(0x92adc192ac4,13,13),(0x25bb51f720f6,13,44),(0x453cdc02c8e,13,47),(0x2cf8dd096822,13,49),(0xa3b4fe0b2be,13,50),(0xb3f986532b2,13,52),(0x1cfb8b5cc420,14,25),(0x20089f266728,14,35),(0x4d9ed7e7f8,14,39),(0x54b3d93e1ac,14,44),(0xab911ff51e8,14,45),(0x2ae4452140b8,14,52),(0x315dd0f9be0,15,31),(0x68b08d346bf0,15,35),(0x11d4fc91950,16,24),(0x14dee80cc34,16,31),(0x4e0654f1eb4,22,31),(0x215f0993064,24,24),(0x7bab752ddec,24,36),(0x9e4be3e000,24,39),(0x2724d4a1a,24,40),(0x42e56f42cb00,24,44),(0xe430fb748ea,24,47),(0x4523caaac6e2,24,49),(0x1df0c60575c4,24,51),(0x209d27adca70,24,52),(0x7f6ceb1b070,25,25),(0x81dabf91332,25,32),(0x4ee05acad670,25,35),(0xef4a4ff7cf4,25,45),(0x1f1f32479c38,25,48),(0xb362d8b6320,25,50),(0x454daedd2e58,25,51),(0x59b670a290d8,25,52),(0x6177c15650f0,26,35),(0x6c0e3c7e1448,26,36),(0x54b3d93e1ac,26,49),(0x4705e2a368,31,31),(0x1cadf2916c2,31,32),(0x599c69bafdd8,31,36),(0xea6c9a058,31,40),(0x1343b5affc42,31,44),(0x2633e1efa958,31,52),(0x26dd4762c2,32,32),(0x47a78eecbb70,32,35),(0xdbe10b5e581c,32,36),(0x81909d92ac2,32,43),(0x1c58ec6c8962,32,45),(0x3294aaa18233,32,48),(0x189a74f86f8e,32,50),(0x78df2224eb1b,32,52),(0xb8e0607c768,33,33),(0x679c6aa4badc,33,35),(0x4d9bb6f3e4,33,36),(0x59cfb1765ae,33,44),(0x1d19452c1d72,33,45),(0x1a63c0e319f6,33,49),(0x1b2f58495988,33,50),(0x157e5c6e50c4,33,51),(0xf1187842fe,33,52)]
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
theorem conclusion : AffineWireTree.Solves t11444 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11444

namespace W113Vega13.C00.N11447
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11447
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11447.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1dfa21bb7c9f9b30,0x1001010111021,[.raw 2 0x1f7757d 21 0x534052c0a22021d041a04190a0714031411012d02]⟩,⟨2,0x30d92b3b2ac5a2a2,0x1000100111200,[.raw 2 0x1fdf57f 8 0x133020130020604]⟩,⟨2,0x83ff809cb3ec2b5c,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13302012f012d012b06]⟩,⟨2,0x1b4ada4d25af93e6,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x775d109442e3d47c,0x110101000120,[.raw 2 0x35ddfdf 21 0x12d020534052c0a22021d041a04190a0714031411]⟩,⟨2,0x38c8604f2ca7b2a0,0x120100111100,[.raw 2 0x37df55f 25 0x53405330a30052c05240a220820011d011805041415012b02]⟩,⟨2,0x39ed8347092c26d0,0x110101001120,[.raw 2 0x35ddf5f 27 0x12d020304053405330a30052c05240a22011d0819011805041415]⟩,⟨2,0x77d1cd3f6073f62,0x111011000211,[.raw 2 0x3575ff5 8 0x130020604013302]⟩,⟨2,0xec03bd6480f98ca,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020604012e02]⟩,⟨2,0x1484185fc8155382,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b02053405330a30052c05240a220820011d011805041415]⟩,⟨2,0x24bb1c8ca3b620de,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012d020004]⟩,⟨2,0x1bd23f96f408f35a,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020130020604]⟩,⟨2,0xccd6b11ce75d986,0x110210000111,[.raw 2 0x35f7fd5 10 0x130022404012e020604]⟩,⟨2,0x2d54c3680af7bd88,0x1001010110021,[.raw 2 0x1f775fd 27 0x53405330a30052c05240a22011d0819011805041415012d020304]⟩,⟨2,0x9b8fac691c0e634,0x121010000111,[.raw 2 0x3777fd5 21 0x1300205340533052e052c0f2b0a24082002190f11]⟩,⟨2,0xcd39dec5444c8b6,0x2111010000011,[.raw 2 0x3577ff5 12 0x1340130012b060133020604]⟩,⟨2,0x91de1d92dc35b72,0x111010000121,[.raw 2 0x3577fdd 23 0x1300205340533052e0a2d052c0220021f06190a030a13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11447.length) := [(0x19a277f0bbf14476,3,40),(0x2be064c1064c2b8c,6,39),(0x1dfea0439f163d94,13,18),(0x358f3ed8e69921190,13,35),(0x14f4830b64d73a646,13,44),(0x70f17b4c9922a06,13,46),(0xd25848f724769e38,13,47),(0x9cdf42ee26b60c0,13,52),(0x3068c71e98a87f34,14,35),(0xe4572ffd3f0f352c,14,44),(0xd472620739e1d1f8,14,45),(0x17ff1dc6a825c9cc,14,46),(0x1014fa6bd5a0cba7e,14,52),(0x30c4498a69baf59a,15,51),(0x292a42d789fc4cb0,20,24),(0x9b3ae85613741bc,20,51),(0x12a5b5215f7464c,21,48),(0x73e413e57fdf2c28,22,31),(0xb9ce2c8ba222fbf4,22,35),(0x85097a37394db7e,22,50),(0xf19fc23e4c265a,22,51),(0x7aa5ffde7e36eac,24,24),(0x15870bb5c5492974,24,27),(0x16114ab6396d8628,24,28),(0xffe2454fa47a3fc,24,31),(0x13d7cc784db19de0c,24,34),(0x1e8e59cee74ad74,24,40),(0x194110d6824064,24,42),(0xad3c4e6223acf824,24,46),(0x1653cbfdad8139a0,25,25),(0x6b191d46790131f8,25,29),(0xe3600fe630c43460,25,35),(0x9278e8258ae7076,25,40),(0x1ec57d73c6447d0,25,41),(0x2db7b47ad95ee3c,25,42),(0x39c2718a653e67e80,26,35),(0xadedce5cc56b73da,26,44),(0xaaa41ff95ff4adf4,26,48),(0x37d17dfa31c31010,26,50),(0xc5a27f3aed78ce44,26,51),(0x140f4696b33ef9ba4,26,52),(0x681b5d9dce3d7604,27,48),(0x31dec2ea9af6fac4,28,32),(0x42d13123910fafb0,28,51),(0x157b1c9b6f262278,29,32),(0x5674b245b8767188,29,33),(0x680a05b78788cca8,30,51),(0x3a8e996a50f6f2f8,31,31),(0xa0339f7ed2d54048,31,32),(0x2bd005aae1febde2,31,44),(0x52616830c21c1fce,31,46),(0x1157e646b4a95c,31,51),(0x29c9cc71e7292d1e4,32,34),(0x1ef4d04b7d59e6c,32,40),(0xfbcc922d712d0a4,32,41),(0x3f4357b55ec05aa,32,42),(0xb76df5cc00675042,32,44),(0xb5c6a688aad285f6,32,46),(0x112a312e03d2867fc,32,52),(0xed3e34ea1e2c2cc,33,33),(0x376f1eb21738dc84,33,36),(0x688e3eb9aa41d306,33,48),(0x13ecd8d68d2acfe6,33,51),(0xde4ff8aa55211110,33,52),(0x1079154fb391b4cc,35,39),(0xe6dc9f850fc52a4,41,51),(0x27dea59ece33ef73,42,48),(0xd8fc98ca28332,42,50),(0x2c7cda7e78d27934,44,47),(0x17b35f65d7de5479,47,52)]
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
theorem conclusion : AffineWireTree.Solves t11447 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11447

namespace W113Vega13.C00.N11448
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11448.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x5b2f9923fcd80f0eac,0x1001010111201,[.raw 2 0x1f7757d 10 0x1340133012f06012d02]⟩,⟨2,0x46623cea4e9f00eba4,0x1000100111200,[.raw 2 0x1fdf57f 10 0x133020134012f012d06]⟩,⟨2,0xb1c96453ac5e455e4c,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13302012f012d012b06]⟩,⟨2,0x35fda222a34f67055a,0x110201000110,[.raw 2 0x35fdfd7 23 0x12d0205330530052f052c0a240a22021d021806171413]⟩,⟨2,0x46be4c50996fe9466,0x110101000210,[.raw 2 0x35ddff7 10 0x12d0201340133012f06]⟩,⟨2,0x1ba68ce8cda6431ba4,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x8a2d72a06705bb10c,0x2111011000011,[.raw 2 0x3575ff5 10 0x12f012d012b06013302]⟩,⟨2,0x16e6bc65944d7d4e3c,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x3467756b84bdabb488,0x110211000111,[.raw 2 0x35f5fd5 19 0x53014240220021f021b0219020e0f0f012e02]⟩,⟨2,0x9b04cf38847c6782,0x112011000111,[.raw 2 0x35f5fd5 10 0x134012f012d06012e02]⟩,⟨2,0x1f146663f575324d8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩,⟨2,0x5fa82842334b71e86,0x12101000110,[.raw 2 0x3dddfd7 10 0x134012e012d06012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11448.length) := [(0x20805d1bdf3f6f054e0,3,13),(0x5296980c13991e71f4,3,14),(0x296099fa27c1700380,3,17),(0x1000233cec067c253e4,3,31),(0x30305328f6ac7af4c,3,39),(0x7975ade6e01db604e38,3,45),(0x5cc9332c7523521cdc,4,18),(0x9ac18536e76082fa4,4,40),(0xa1ca191306ce79528,7,42),(0xc9471ce64f0adbcd4,13,13),(0x143b60a8874c17c8b4,13,25),(0x4532390e55ef68838e4,13,35),(0x124c2c811f6439b6cd8,13,44),(0x139012e434a41e63650,13,45),(0x8cfe228737ca39efa4,13,46),(0xad88f8376324dbc296,13,47),(0x12d87ce67ca24c8c64,14,35),(0x62ec748876e8ecbdea,14,44),(0x8150c51f806c34ae74,16,51),(0xf48a80815bc3698b74,17,35),(0xa2b52611797db75918,17,45),(0x7e8fd101c4afb0afae,18,47),(0x102e81fd430f7bcffe,21,47),(0x1b188ace74964e385c,23,24),(0x10d6819abd4fe20bac,23,48),(0x554c8610a24041b654,24,31),(0x948c0976251ad143c4,24,34),(0xabf45d0c1d7d246ef0,24,36),(0x42908c6005784e834,24,42),(0x72d60fd523b897bc9c,24,44),(0x26d0189a7ed0955a44a,24,46),(0x8179a540c8886013c8,24,48),(0x5e93d46163416c9438,25,29),(0x30cc3e7f673c3e5d38,25,32),(0x16f51c312019fdf2cac,25,36),(0xc5a374566747e0ca,25,40),(0xab6555a775c648c372,25,44),(0x27b8c444a0b97885aa,25,46),(0x1e4fba18fb5e6b4ca80,26,35),(0x4d57396d1a96988c44,29,32),(0x1d3716c75af5fb3ae0,29,33),(0x66ab30c19551f54a84,29,47),(0x5470c0f2db2fbb3b58,29,51),(0x68ceead7097b576910,30,31),(0x1c90ddd6dff0269484,30,32),(0x115493551c2dabd4efc,30,35),(0x7378a4887861b7c58,30,45),(0x53a1b7f0e908be9210,30,51),(0x9c667dda4bbcfd44,31,44),(0xa0937a07a3db4ee83e,31,48),(0x782b4c9ff079e6a542,31,50),(0xe9734c001ee70a1d74,32,34),(0x1215098f7818a08f98,32,35),(0x356ff071079ab6e1140,32,36),(0x5a6dce77a53b483b6,32,40),(0xc3f74242587f64917e,32,44),(0x5269f8f5b9668df700,32,45),(0x25c2ab37be27a34d2ca,32,46),(0x150123521163d9aec0c,33,35),(0x1e02774d276af19c2d0,33,36),(0xd2d0efd2c665781242,33,44),(0x6aa175b5986c76c74e,33,46),(0xcc48e2992def5077c0,33,47),(0x1fa6a0fb421e317008c,34,48),(0x2d7824256ce0ae2282c,34,52),(0x5fb1e3c731e268e658,35,39),(0x1671ce2a2d96cfae466,35,49),(0x4259880f3693fd866,39,50),(0x120229057db514f0d,39,51),(0x1b3083bdb0c49366bd,40,47),(0x1cb16a2364f815c09e,40,52),(0xef7cc56a56e244900,42,48),(0xb41a3ff77904698ec5,44,51),(0x2b8da3e9b0aed2461d1,45,45),(0x502c5ac935f73937ad,46,52),(0x265b62ff4e28b52ae30,47,51),(0xd960924b6ec5df8585,48,48),(0x149909cbb0bdd0f254b,48,51),(0xb0eff619743a03e521,49,50)]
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
theorem conclusion : AffineWireTree.Solves t11448 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11448

namespace W113Vega13.C00.N11450
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11450
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11450.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,15302,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013302]⟩,⟨2,0x533ed,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02052f052c0a240a22021d041804170a001411]⟩,⟨2,83177,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012e020204]⟩,⟨2,0x1c8c0,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013302]⟩,⟨2,61882,0x2100100111100,[.raw 2 0x37df55f 6 0x13102012b02]⟩,⟨2,65322,0x1001210111001,[.raw 2 0x1f7757d 21 0x52f052c0a240a22021d041804170a001411012d02]⟩,⟨2,0x1950f,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013102]⟩,⟨2,48175,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩,⟨2,42454,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,85139,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020604012e02]⟩,⟨2,36953,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012d020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11450.length) := [(8562,0,0),(17195,0,1),(16355,0,2),(17261,0,3),(0xacaae,0,4),(17579,0,5),(17327,0,6),(16694,0,7),(17116,0,8),(15894,0,9),(15956,0,10),(16121,0,11),(17713,0,12),(46602,0,25),(0x1486ef,0,36),(0x36d288,0,47),(7835,1,1),(16425,1,2),(17219,1,3),(17761,1,4),(17938,1,5),(17422,1,6),(16237,1,7),(17493,1,8),(16382,1,9),(16858,1,10),(16837,1,11),(16228,1,12),(0x3e208,1,32),(7564,2,2),(18363,2,3),(17885,2,4),(16644,2,5),(17787,2,6),(17461,2,7),(15604,2,8),(15944,2,9),(18948,2,10),(16828,2,11),(17823,2,12),(0x4ada4,2,34),(0x9a9b14,2,35),(0x655b7e,2,36),(0x2ad631,2,46),(7740,3,3),(16253,3,4),(16181,3,5),(15798,3,6),(17097,3,7),(17329,3,8),(18366,3,9),(16195,3,10),(17223,3,11),(15797,3,12),(0x81334,3,50),(7545,4,4),(16801,4,5),(15795,4,6),(17842,4,7),(16966,4,8),(16896,4,9),(16172,4,10),(15669,4,11),(17763,4,12),(0x1b3f2,4,23),(0x5203cb,4,35),(23523,4,40),(0x1f8ab5,4,45),(7669,5,5),(16887,5,6),(17132,5,7),(16099,5,8),(17879,5,9),(17403,5,10),(17374,5,11),(16815,5,12),(7986,6,6),(16925,6,7),(17513,6,8),(17409,6,9),(15772,6,10),(16371,6,11),(16882,6,12),(7619,7,7),(17347,7,8),(17672,7,9),(16008,7,10),(17927,7,11),(15959,7,12),(7927,8,8),(16580,8,9),(17889,8,10),(16697,8,11),(17845,8,12),(7250,9,9),(17808,9,10),(16309,9,11),(18153,9,12),(7475,10,10),(17238,10,11),(16126,10,12),(7614,11,11),(18151,11,12),(7235,12,12),(40192,13,29),(27329,13,35),(22060,13,36),(12170,14,29),(22700,14,33),(0x546af,14,34),(65924,14,36),(0x5518d,14,44),(2461,14,46),(7115,18,25),(19099,24,35),(0x19241,24,48),(23525,24,50),(0x2ff79,25,29),(0x27476,25,32),(0x113352,25,35),(7782,25,40),(70214,25,43),(0x11fac2,25,44),(46035,25,45),(88929,25,46),(0x1e155,26,50),(22757,29,36),(0x83299,29,52),(59097,32,34),(0x8f140,32,35),(0x19838b,32,36),(0x1213cb,32,44),(0x747c8,32,46),(0x79751,32,47),(0x8c10b,32,51),(0x1a659,32,52),(0xc24a6,33,36),(7711,33,38),(0x13c8c6,33,45),(0x2b7f6,33,49),(91784,34,50),(0x131736,35,36),(0x62e12d,35,45),(0x1f0d11,35,49),(0x27ec35,35,52),(0x931b5,36,46),(0x20130b,36,48),(0x3bfc2,36,49),(0x16ca87,36,50),(0x19e1ab,44,52),(0xdef17,45,45),(0x92fbe,45,52),(0x78023,46,50),(0x91027,46,52),(0x41c8b,47,50),(0x28c99,48,48),(0x18db79,48,50),(0x1752c6,48,52),(39673,49,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(743,![22,-40,-3,-15,3,16,-6,27,18,4,29,-26,-30]),(11742,![3,-1,-4,2,3,-1,1,-2,-1,0,2,0,2]),(671,![27,-11,-40,21,27,-5,15,-20,-12,1,19,-1,20]),(1675,![14,1,7,-18,18,-17,7,-24,2,40,-9,23,-35]),(42780,![1,-4,-3,0,-2,0,0,3,4,3,2,-3,-4]),(8230,![3,-2,1,4,1,0,-3,2,0,-1,0,0,2]),(1559,![31,-20,15,40,14,-3,-33,22,-1,-5,-2,-1,19]),(113,![7,-1,36,-22,-17,9,-29,-16,25,23,-40,-4,-9]),(500,![23,3,6,-17,18,-20,-4,5,2,3,13,40,-26]),(220,![40,7,-25,-5,5,2,14,-15,6,-1,-16,-10,8]),(713,![13,39,0,-24,-34,-40,-18,32,-23,24,15,-20,25])]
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
theorem conclusion : AffineWireTree.Solves t11450 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11450

namespace W113Vega13.C00.N11454
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11454
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11454.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x325a5eea10ab62115cfa,0x1001010111201,[.raw 2 0x1f7757d 10 0x1370136013306012d02]⟩,⟨2,0x92075cdaec6863a28d20,0x1001010111200,[.raw 2 0x1f7757f 10 0x1370201360133012d06]⟩,⟨2,0x70318ad88b1341079c9e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404013302]⟩,⟨2,0x48916cda96798b28ad10,0x1002100111100,[.raw 2 0x1fdf55f 15 0x1370136012e012d0209020b013302]⟩,⟨2,0x72709249c2db09969cc,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020604012e02]⟩,⟨2,0x678280a487f35d8d8cec,0x110201000111,[.raw 2 0x35fdfd5 12 0x1360133012d06012e020704]⟩,⟨2,0x103625986c0daf0aeb1e,0x110201001111,[.raw 2 0x35fdf55 14 0x1360133012d0203080134020704]⟩,⟨2,0x1745b9620adc8cc001a,0x110211000111,[.raw 2 0x35f5fd5 21 0x5350530052b0a240220041f021b02190f11012e02]⟩,⟨2,0x42902f788c4da7518216,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013402]⟩,⟨2,0x1c531b7dd40531468bcc,0x110101000210,[.raw 2 0x35ddff7 10 0x12d0201370136013306]⟩,⟨2,0x45dc2c4826f31e0b8bec,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013302]⟩,⟨2,0x352b4363d71a00b4985c,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x18c67d8cbfa85a36d2e8,0x110210000111,[.raw 2 0x35f7fd5 10 0x130022404012e020604]⟩,⟨2,0x32a07dd42f05cb8efed8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩,⟨2,0x163287913d4d62fc26bc,0x2100100111100,[.raw 2 0x37df55f 6 0x13102012b02]⟩,⟨2,0x2ff0d4b0e5b12f9e4112,0x112011000011,[.raw 2 0x35f5ff5 15 0x1330201370136012e012d0209020b]⟩,⟨2,0x22e2adc3bb213417b758,0x112101000011,[.raw 2 0x35ddff5 12 0x1360233012e012d08013702]⟩,⟨2,0x352d3bc26948e6f94d80,0x1201010111001,[.raw 2 0x1f7757d 6 0x12f02012d02]⟩,⟨2,0x1985144b8ca91ab499fa,0x1001200111001,[.raw 2 0x1f7f57d 12 0x1360133012e06012d020704]⟩,⟨2,0x3199e441781d06a45cc,0x111201000011,[.raw 2 0x357dff5 14 0x1360233012e012d080137022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11454.length) := [(0x8f6a35dbb28236b7df4,13,13),(0x5af7eb00c3f7c7b2aa4c,13,18),(0x2fd4f12b64863079f9dc,13,25),(0xc54f77f97286144d78b8,13,33),(0x56bf3497b727476d1cc44,13,35),(0x4f03fa4e443ec0c4a516,13,44),(0x1342023af8adb9a99d026,13,46),(0x1340b0e932772d7344c5e,14,44),(0x11398e2c0146745ca3210,15,44),(0x3942f124b994534015cc,16,31),(0x67bdeb93a4d764dc064c,16,54),(0x11351bb43ef77fddae84a,16,55),(0x3ba35541b616bc28b91a,17,53),(0x324b67444b82b8fdfe1c,18,25),(0x8f488accace320faf7f0,18,53),(0x1a7ceb3640fb86094f0e,19,53),(0xa50e4040a9ae9fd638c4,20,35),(0x3a2e47b0d93488a20cdc,21,35),(0x175a91dfd0c5194ecd48,22,31),(0x35a59b54aa2c1cc958d54,22,36),(0x1990dcd7add4e652a338,22,48),(0x1f89ecfe3013c31867bde,23,52),(0x96f02cae18b68ec20e84,24,24),(0x42b38babb289be438fa,24,40),(0xb15001b3a350332198a4,24,48),(0x95b5d4f9936b9eec7572,24,52),(0x9610929f0b72118c1934,25,32),(0xd5db75beffb73c4a9b8,25,33),(0x2604a13a062a3cd46abc0,25,44),(0x461b3ef5e91458b66843c,26,35),(0xd15866dd87070ac63de,26,53),(0x9b3263a9f3b510b90264,27,35),(0x6588fb38296299dfb5be,27,52),(0xce2023a3145d4a8d5330,28,36),(0x3cce9fa565c3aab5114,29,32),(0x14b3ddce9a0bb6c9a9e,29,40),(0xd755f0a2609e01be380,30,31),(0x440361ab0b068fdb7b04,30,32),(0xa616d55110c8453e4330,31,31),(0xec35b7d20a70060a3570,31,36),(0x2dca394f58d4c14c35b4,32,32),(0x2a304f61b96184aae0c7c,32,36),(0x90630f80178225d6e30,32,40),(0x2ff19ccaa190f92631760,32,46),(0x549df6ab4262bb35d0064,33,35),(0x333278d9b655aa8dc5a34,33,36),(0x1b004e6cb5d6d4d1f1d52,33,44),(0x17fcc7c45393677d76964,33,46),(0x19e8f9282f50babd7f9b0,33,49),(0x37ef3d2466e16d8b785a,35,38),(0x4e83cfff6579efa8c214,35,39),(0xcf50e1718af728221ce,35,41),(0x4634f38e6c41db0d034a,35,42),(0x21a61561ddaf65dcb2c8,36,38),(0xebba03d32079b3bbb58,36,42),(0x2a0d45057050ac68ad5f,38,44),(0xd28691afad2924039d1,39,53),(0x13473fa924d848de7814,39,55),(0x23eca2e05bf5af9da8,40,40),(0x3c5b2548143709248eb,40,48),(0x2dde01443197d71b738e,40,51),(0x4cff29fe05302cdc2e8,40,55),(0x240a5215694d42de003,42,48),(0xc2b0765d15ae087abcb5,44,54),(0x3429564e8c55dda8864fb,45,45),(0x6a90924fd8c7bce3618b4,46,55),(0x780c6f80e0d3693b5c3f,47,50),(0x195863e01a5ad50c3aec4,47,54),(0x22551cb803d5d5fd34b9,47,55),(0x1c5798caab9120eb523fd,48,48),(0x4e37ea6ba71ed538a7a8,49,49),(0x17a9c4c5d69dee1dd8a15,49,53)]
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
theorem conclusion : AffineWireTree.Solves t11454 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11454

namespace W113Vega13.C00.N11457
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11457
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11457.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x56669be38556ba926d02,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012e020204]⟩,⟨2,0x16b77124625f41e1c992,0x110211001110,[.raw 2 0x35f5f57 14 0x12d020702030601360134013306]⟩,⟨2,0x3ddec4ca5bf699701a08,0x1001010110021,[.raw 2 0x1f775fd 16 0x1390133012e022402230a012d020304]⟩,⟨2,0xbd6f608913ab6265534,0x1001010111021,[.raw 2 0x1f7757d 16 0x1390133012e0224022302030c012d02]⟩,⟨2,0x6711127f2a0a50e1626,0x110201000110,[.raw 2 0x35fdfd7 23 0x12d02053605300a2f0a2c14241422041d06180a172813]⟩,⟨2,0xa1e083ed15392011f712,0x110101001120,[.raw 2 0x35ddf5f 16 0x12d02030401390133012e022402230a]⟩,⟨2,0xf3510066479583112d2,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013302]⟩,⟨2,0x381c1cfd4265489e15b2,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x15ac073a099e39cf5a44,0x1001200110001,[.raw 2 0x1f7f5fd 14 0x1360134013306012d0207020306]⟩,⟨2,0xd5e39e68c933489aeae,0x1001210111001,[.raw 2 0x1f7757d 23 0x53605300a2f0a2c14241422041d06180a172813012d02]⟩,⟨2,0x2eda572aa66ea2c609f6,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013302]⟩,⟨2,0x9bef495a5ea0bcfe518,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩,⟨2,0x1fced190d28eae799c74,0x2110010000111,[.raw 2 0x35f7fd5 8 0x13802012e020604]⟩,⟨2,0x4e5d831fe8d403cd82,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020130020604]⟩,⟨2,0x19995c416957e26e8074,0x2110011000111,[.raw 2 0x35f5fd5 8 0x138020604012e02]⟩,⟨2,0x11ff2fe1c83c859972f8,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13402012a01290128012701261421461f141a01af11]⟩,⟨2,0x2aaf3031fe5c1a4c9d10,0x2100100111100,[.raw 2 0x37df55f 6 0x13102012b02]⟩,⟨2,0x47df47db96c9472fdd4,0x1201010111001,[.raw 2 0x1f7757d 6 0x12f02012d02]⟩,⟨2,0x19db5efc0cecbba7cf0,0x1021010001011,[.raw 2 0x1f77f75 15 0x12c02053805340620021b02190a0b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11457.length) := [(0x3113b10d5265d27650fc,13,29),(0x1a7eec1f15baef2a03eb0,13,35),(0x7183f8d4b4cda5e323b8,13,44),(0x7c8d8d0af61833eb6516,13,56),(0x466c3f1afe13ffaca8d2,13,57),(0x6d3a75544324e207754,14,47),(0x73575a09449b86e422dc,14,52),(0x3a017f65bad9e0058148,14,53),(0x2a783579602807a169c8,15,48),(0x2a540db5411677403840,15,54),(0x706a4434c96eed9cc64,16,31),(0x416609e610129f589e48,16,32),(0x754849f4f941cf6e3be,16,50),(0x1e2c44480e46e588c280,16,56),(0x333e5b5459d1f3da5da,17,46),(0x10626b7e6355ebe8e8ac8,17,49),(0x9b837ef5ce035cd6f4e0,17,52),(0x554aef9ddc53faa54f8,18,33),(0x5b90437170be8a412d32,18,57),(0x8b9dc9c6ae8ed1be2b0,19,32),(0x3bca90c13382524e3620,20,31),(0x1667287a8f158dd0fc38,20,32),(0x5fa7676075c6d8be2750,22,24),(0xab5ed93381758fc00542,22,56),(0x278f0b5ab93c61f3c6c2,22,57),(0x5befd967eaf5e00c2938,23,32),(0x663e5ea134740a9ad8,23,40),(0x382f3373c01153dec708,23,44),(0x75491c1b04070afe8656,23,52),(0xa9bcbba87502baef073c,24,24),(0x1c7838219e4f3bc96e8,24,42),(0x12421cb477f7bc0901ef0,25,35),(0x141936e4c53b036234ae0,25,43),(0x39eea18917c300fad4ca,25,44),(0x528d26fdae3e0488d16,25,50),(0x1f93815774d6c6ba83132,25,52),(0x2201be57faa0dd6e36508,26,35),(0x306e50db5375ab829468,26,44),(0x97a2128d6537b258808,26,50),(0xafda883822d694fea064,26,56),(0x85e73455193286fc7966,27,51),(0x8d06412250b0e0a4b2ca,27,52),(0x4eaa675bd4e8561c390,28,32),(0x2b5b7b4fa7b84e19058c,29,51),(0x1d9d7c31563959374122,29,57),(0xd6db8a6fc3019d499e4,30,31),(0xca0a0f8e82f08b4fdd4,30,32),(0x844e08e7d4d248bf8512,30,50),(0x1cc2b001abb6d2db0870,31,31),(0x416cbbfbae07335cbfe,31,39),(0x426187f25ef1b6e803c,31,40),(0x6521a4bb5705320be86e,31,55),(0x11be894fd44298f1e120,32,41),(0x34f5055ad20e8824bfc4,32,46),(0xb8495c24eb661b013e0,33,33),(0x16602d06ab6e685fd328,33,44),(0x655ea6fafc457016147c,33,46),(0x781d3a0feca7263b28a8,33,47),(0x16ae35139498b9adb6d4,33,49),(0xfb5d9aa10d28f498b2e,33,54),(0x11a70b658253a6de8ea24,33,55),(0x35aef29c3bc1bee4f7ea,35,38),(0x507657b6ed67fb5ea98a,35,41),(0x285b0c14d45492a34256,38,44),(0x23f16a33ba1de615363e,38,55),(0xaf7c14d8ca2e03c399,40,40),(0x7b86e16385f21341cd,40,51),(0x3888245975113c8218f,40,55),(0x102f507f8057e46f9229,40,57),(0x16b4823310cf29e13720,41,57),(0xd0a061307ad4ac9b1474,44,54),(0x3e0ef98491f8baccc94,47,57),(0x436e432f68168912d4ba,48,48)]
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
theorem conclusion : AffineWireTree.Solves t11457 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11457

namespace W113Vega13.C00.N11458
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11458.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x170353cd27c344e4ce,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012e020204]⟩,⟨2,0x1dd90b43f24f3699e4,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x13478be1ba7b0b4b7e,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013302]⟩,⟨2,0x23469339305babb96,0x110211000111,[.raw 2 0x35f5fd5 17 0x5380a240220021f041b02190f0d012e02]⟩,⟨2,0x85f1966d395a4de86,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013402]⟩,⟨2,0x757ae4ce950e8ee76,0x1020100111100,[.raw 2 0x1fdf55f 31 0x5383236233428322d2c052b14240421282008190410040f0a0c5a1b013302]⟩,⟨2,0xd29f6521af7a0355c,0x110201001111,[.raw 2 0x35fdf55 19 0x13701360130012d02060403020d0134020704]⟩,⟨2,0x465d84b3d4ecbe2ec,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x82e491aaf16df3630,0x110201001011,[.raw 2 0x35fdf75 19 0x137020304053805340220021b021904180a0d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11458.length) := [(0x2fa3fda3e5de48df8b4,2,36),(0x4cdadf73865605490,2,49),(0x32d61848c98d947f58,3,14),(0xbd4c23b68d20ed317c,3,24),(0x17b321a0bce6e8c5954,3,54),(0x55a72fcd3401af5d00,3,56),(0x312b0f629dbeca3f44,4,31),(0x19fe524210a41f2eab0,6,50),(0x1df16d19b54a9527f80,6,53),(0x4a3d41fc1ca9330dac,7,43),(0x3357dfa7033691f6662,7,44),(0x9980bac637b2cc85a0,7,54),(0x7307ab2b3bef0a984,13,25),(0x76dd11f58f858927c,13,56),(0xd9b01c5627c68da410,14,35),(0x1165e0a70510435aa8,14,36),(0xa5d6ee4e234cf3c4,14,49),(0x71112beadab1b12cc,14,50),(0x40e89404ad4649d78,16,32),(0x4a6394b869a0aeab64,16,35),(0xaa56891ff3db58ed4,17,56),(0xd561054e663dfbd8c,18,25),(0x2f526749a7b209470,19,25),(0x13320a42e491d87f18,19,35),(0x1014874db93fa9b18,21,25),(0x73100da91c1d4cc0c,22,25),(0x97cb5141f2d9b5c0,23,32),(0x84a82ba9a886efed0,24,24),(0x1e0df24d6c5aab2b18,24,32),(0x6e8d807145ad39ca66,24,49),(0x683a04744424dc392a,24,50),(0x106502381c0c79a0c2,24,57),(0x2d61817f329803ee4,25,25),(0x410308d0fdefe300c,25,28),(0x5dbf0b98f3e73c338,25,29),(0x35ec937142fb923418,25,32),(0x2d18e1b5bf20f458,25,39),(0x23b6b690149dc84538,25,44),(0x3a72c44ecfc6e4aede,25,46),(0x18e80ca4ab8924748,25,57),(0x72fec956a1d7ecba2,26,45),(0x5d30668fbc093b666,26,56),(0x2bb82bde968b802ec8,30,35),(0x51d50d402845f9720,31,32),(0x19d2d01f73d076d5c,31,33),(0x52f6f28bea0a835aec,31,35),(0x154638f950b8c188c4,31,45),(0x26f6955813ff801d44,32,36),(0x12f32833fc03a91c,32,39),(0x39e346364b7678eae6,32,44),(0x54659a1d72865d5f06,32,46),(0x298b4a7790d4dccf4a,32,47),(0x129329da83f4073baa,32,52),(0x57476cd378956ecd5e,32,57),(0x6a158842d1f1b18998,33,35),(0x4be37eb95ed27c3948,33,36),(0x44a6e56cf25f03aca2,33,45),(0x33cb3e43b7267b0b2a,33,55),(0x4c887b2ccb526fbac2,33,56),(0x745fccc032b3178daa,33,57),(0x6706985c95e2d7962,35,41),(0x1cdafb37c6e6aa866,35,42),(0xbd30b7e5a3c8b1cd2e,35,56),(0x1fcba41dbea8ecb6c,36,47),(0xb2f9b3bc911a6ef122,36,48),(0x32df6cfc64417abe,38,50),(0xf88372b68656024e,39,56),(0x3d16f40acc80c183c0,44,56),(0x3390f51b8675a37480,45,48),(0x3f50a8a7279aedb317,46,56),(0x851c059140652e6c0,47,50),(0x1a43759f3c4bec451,48,57),(0x3dc58d8581bdb8d990,49,56),(0x1d620fd648eb9265aa,56,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x26261e69b4212180,![29,32,28,6,6,2,-3,-12,2,-40,-13,-16,-3]),(0x4d879339eeb3db274,![1,0,-1,2,3,-2,-1,-3,-2,1,1,2,4]),(0x11eda2aa89b6635e0c,![0,1,2,-2,-4,-2,-3,1,-2,0,3,2,1]),(0x107625c0d1a8ae1d5c,![3,3,-3,1,4,-3,1,-4,-3,1,3,3,-1]),(0x24a639d1c08a0174,![3,-5,-6,-37,-5,4,10,35,4,-8,17,25,-40])]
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
theorem conclusion : AffineWireTree.Solves t11458 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11458

namespace W113Vega13.C00.N11460
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11460
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11460.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x38b58b7006a,0x1001010111201,[.raw 2 0x1f7757d 6 0x13902012d02]⟩,⟨2,0x841c48b40b6,0x1002100111100,[.raw 2 0x1fdf55f 31 0xa38143605340f320a30142e052d02210220021a041802160811371b013302]⟩,⟨2,0x600e0dbc0e8,0x112011000011,[.raw 2 0x35f5ff5 31 0x133020a38143605340f320a30142e052d02210220021a041802160811371b]⟩,⟨2,0x1abed4d38e4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013302]⟩,⟨2,0x4b6fd964074,0x2100100111100,[.raw 2 0x37df55f 6 0x13102012b02]⟩,⟨2,0xdcab5bcd9b,0x110201000110,[.raw 2 0x35fdfd7 23 0x12d02053605300a2f0a2c14241422041d06180a172813]⟩,⟨2,0x46b5b382d1c,0x110201001110,[.raw 2 0x35fdf57 14 0x12d020304013901340133022408]⟩,⟨2,0x1259bb7416,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩,⟨2,0x18d0260a546,0x110101000210,[.raw 2 0x35ddff7 6 0x12d02013902]⟩,⟨2,0x24be335bb83,0x110211001110,[.raw 2 0x35f5f57 14 0x12d020702030601360134013306]⟩,⟨2,0x812b44b5bee,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x7648994c3a7,0x110201000111,[.raw 2 0x35fdfd5 25 0x5380f370f360a300f2d0220021f0219040e1e13012e020704]⟩,⟨2,0x571d3bef02f,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11460.length) := [(0x351e18f849c,3,31),(0x24e4c2180cec,3,50),(0x6a4f5f62c50,4,14),(0x602be2bce896,4,55),(0x5bbb19f9a58,6,56),(0xb19f482e7e,7,40),(0x102f224831c0,7,44),(0x3925ce3728,7,48),(0x861a35a7ef0,13,13),(0x750da11c2b0,13,33),(0x23bc59f6b9c,13,35),(0x11ed8fe772da,13,44),(0x10125e43050a,13,56),(0x5d8b647634d0,14,35),(0x316ceb0ab5c0,14,36),(0x757a1a6a270,14,53),(0x20d44c056a54,15,35),(0x14cca3dd115a,15,57),(0x91c35e84dec,16,50),(0x979a5f60c20,18,53),(0xf1043d0388,21,53),(0x44e717c5204,22,53),(0xb0b3d6f73f4,24,24),(0x1e077f40c54,24,31),(0x240bbcf1ec8,24,50),(0x521368afc62,24,57),(0x23677feed20,25,33),(0x6b9781f00a44,25,35),(0xdc290f2037c,25,44),(0x272b743f3574,25,46),(0xa87732fd5dc,25,50),(0xb56c7a9276a,25,52),(0x16dfa77f9ba6,25,55),(0x329efe72022,25,56),(0x164266ae6030,26,31),(0x1f98525fdd90,26,35),(0x64e1bc43d0c,26,50),(0x12ed039bdbe4,27,35),(0xd6886b2abb0,30,32),(0x20d1e7d2fbac,30,35),(0x1007fb0a4e08,30,50),(0x1c584c262fd0,31,34),(0x3c63f09cadc,31,35),(0x4d69258eb4f4,31,36),(0x20ac182a14a,31,44),(0xd480748f9c,31,49),(0xb1057faa1a0,32,34),(0x4f5537095aac,32,36),(0x40ba8f6d72ea,32,44),(0x21c6aede1818,32,47),(0x282e162f5398,32,52),(0x171471d54688,32,55),(0x2ad48b6bcd78,32,56),(0x6d129550d830,33,35),(0xdbcf976cf50,33,36),(0xeac1d5fe6aa,33,45),(0x212766fac7c0,33,49),(0x11b256007d2c,33,55),(0x1b8057bfcc8,35,38),(0x648c4623d246,35,53),(0x772b549a7f8,36,57),(0xdb3e5dc81a,39,50),(0x55d5bb78b270,44,57),(0x9c1b6951b4b,45,45),(0x1ce3d24ef55c,45,53),(0xef355b29ccc,47,47),(0xb3081ef9ad6,47,57),(0x84e3373b764,48,48),(0xfd42a4cf938,48,51),(0xfb22deca8ad,48,53),(0x1e98765e23dd,48,55),(0x577ee4b8ce86,49,49),(0x480c8f106ab0,49,50),(0x12dd9f8a87a9,50,50),(0x6741c624139a,52,57),(0x190211da0f3,53,55),(0x4b09fe478f53,53,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t11460 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11460

namespace W113Vega13.C00.N11461
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11461
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11461.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xd953b0f164c6,0x110201000111,[.raw 2 0x35fdfd5 47 0x5380f370f360a300f2d0220021f0219040e1e13503919381e2f1e2c02281e240a22021d101a0a193218060f018719]⟩,⟨2,0x158404afa5f6c,0x112011000111,[.raw 2 0x35f5fd5 17 0x5380a300220021f0219040e0f0d012e02]⟩,⟨2,0x2e9e1dae12fa0,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x46a53a79b9d9e,0x112011000011,[.raw 2 0x35f5ff5 31 0x133020a38143605340f320a30142e052d02210220021a041802160811371b]⟩,⟨2,0x54a7ef56cdfcc,0x120100111100,[.raw 2 0x37df55f 23 0xf390a360a30052f052c0a23062004180a040f13012b02]⟩,⟨2,0xa0bb322e3a22,0x1001010110121,[.raw 2 0x1f775dd 30 0x3736323532323c30052d02291420121b3c1a2c19021801d2170139020304]⟩,⟨2,0xd5fcc3b35a3bc,0x110101001120,[.raw 2 0x35ddf5f 27 0x12d02030405390a340a30052f052c14240a23041a06190a041915]⟩,⟨2,0x23fa0504effde,0x1001010110021,[.raw 2 0x1f775fd 27 0x5390a340a30052f052c14240a23041a06190a041915012d020304]⟩,⟨2,0x3286cd05c9fb4,0x1002100111100,[.raw 2 0x1fdf55f 31 0xa38143605340f320a30142e052d02210220021a041802160811371b013302]⟩,⟨2,0x37db390b3d0fc,0x1001210110100,[.raw 2 0x1f775df 27 0xa3505340a320a300a240420021b04190618041719150137020304]⟩,⟨2,0x61431137e96c8,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b020f390a360a30052f052c0a23062004180a040f13]⟩,⟨2,0x411ca5a8dd5f8,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x46422efa45e46,0x1001210111000,[.raw 2 0x1f7757f 47 0x503919381e2f1e2c02281e240a22021d101a0a193218060f01871905380f370f360a300f2d0220021f0219040e1e13]⟩,⟨2,0x166b65a6b0530,0x1001200110000,[.raw 2 0x1f7f5ff 22 0x13402012a01290128012701261421461f141a01af11]⟩,⟨2,0x31045ffda21a6,0x120101111000,[.raw 2 0x37dd57f 36 0x28390a380f2f0f2c01280a240a2202211a20061a0619020f4119013601320130012b0209]⟩,⟨2,0x1b3199958a748,0x1021010000111,[.raw 2 0x1f77fd5 36 0x13601320130012b020928390a380f2f0f2c01280a240a2202211a20061a0619020f4119]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11461.length) := [(0x2353b1aa6afacc,3,54),(0xfc43e3a6229a,7,42),(0x4d869dd7844d80,7,48),(0x211f549f73210,13,13),(0x4b22ae4079868,13,18),(0x239f5bfaaf828c,13,35),(0x1094d9c93b3542,13,44),(0xd5e33c50c51d4,13,47),(0x8979cf272fc0c,13,57),(0x61625410eab78,14,14),(0x446f3b0fa4594,14,25),(0x1272c616e571c4,14,44),(0x11c52733412f2c,14,52),(0xe33b8410509fc,14,53),(0x6d3869b79dc08,14,55),(0x13c95c99083e78,14,57),(0x23f52f7101e78,15,31),(0x2371f6a1c11a9c,15,35),(0x21b3937ebc26e,15,47),(0x8e19bdc5ebe8,16,31),(0xa6cd41d782c2,16,50),(0x8f113e60d3ec,18,33),(0x7c54ca4a381e,21,47),(0xc797f26cbf568,22,31),(0x1f52df7d49736,24,38),(0x350bb7fa3a32,24,39),(0x8802febdc3b8,24,40),(0x14b447b9125736,24,44),(0x17578d380f67a,24,46),(0x1803e7ed4c0176,24,49),(0x616f7518ae71e,24,54),(0x11f23a287f1050,24,57),(0x31bb841db00c,25,28),(0x6fbdf09399460,25,29),(0x51ffec8e74910,25,32),(0x2849c12bee4ab8,25,35),(0x263d997bafd34,25,48),(0x9684c268c46e4,25,51),(0x2c86db8b3d7f60,25,52),(0x31f66f3a65e060,26,35),(0xe492371afdd18,26,50),(0x1272b2e9719ec4,26,53),(0xae5a0fd12014a,26,54),(0xc274f2e00518,29,32),(0xaf76cbfaccc8,29,47),(0x1487f85a172ac,31,48),(0x48e71ef41764,31,50),(0x1e6cc18ea98d2,31,53),(0x7e1766d53cf6a,31,54),(0x6fa441e0a5d26,31,57),(0x115e61870573c,32,32),(0x8fa7df614ac7c,32,33),(0x44939d233aa280,32,34),(0xba19fdb708ba4,32,36),(0x6c6205421030,32,40),(0x28cdc46281e2,32,41),(0x20e563fd5ff3e,32,47),(0x1bd85281274ed6,32,55),(0x4507fc7a6082e,32,56),(0x11a64fa588fa0c,32,57),(0x50de9e82be80c,33,33),(0x1e658eeb4304d8,33,47),(0xf4059bbfa5bd6,33,54),(0x32a1a5d0b37a46,33,57),(0x12b692e5ae754,35,41),(0xc5b27e87ef758,35,48),(0xf643a935ff5,39,50),(0x4589ed6b8b21d,44,50),(0x1ec64e93f9f3a,47,48),(0x321cadcff25d2,47,50)]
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
theorem conclusion : AffineWireTree.Solves t11461 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11461

namespace W113Vega13.C00.N11464
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11464.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1a65f09a7c508bb8,0x1001010111021,[.raw 2 0x1f7757d 27 0xa360a2f0f2e0a2c14240a230a220421021f081a06192317012d02]⟩,⟨2,0xebe53287f3652f0,0x110201000111,[.raw 2 0x35fdfd5 25 0x12d0200040f360a2f0f2e0a2c28240220021c04190c182813]⟩,⟨2,0x68eb2b1256f68dc,0x110201000110,[.raw 2 0x35fdfd7 23 0x12d0205340530052f052c1424021c021a021804171413]⟩,⟨2,0xb2fd3c0a5805d8,0x110101000120,[.raw 2 0x35ddfdf 27 0x12d020a360a2f0f2e0a2c14240a230a220421021f081a06192317]⟩,⟨2,0x1bfea1a512ae0720,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020604012e02]⟩,⟨2,0x13c64060f1265604,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013302]⟩,⟨2,0x67d3b2f95342fa8,0x1001210111000,[.raw 2 0x1f7757f 25 0xf360a2f0f2e0a2c28240220021c04190c182813012d020004]⟩,⟨2,0x2e6559c73eb5d1c,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013302]⟩,⟨2,0x31c3dd38e586228,0x1001001200011,[.raw 2 0x1f7dff5 23 0x1370205360a30052f052c1e240a23062004180a040f13]⟩,⟨2,0x899290c4877a80,0x110110211100,[.raw 2 0x35d7d5f 23 0x5360a30052f052c1e240a23062004180a040f13013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11464.length) := [(0xb92a66e23e5f81b8,0,13),(0x18bd7e4322cef310,0,33),(0xc4be75f96604e0bc,0,48),(0xdddcba61f210c4fc,0,54),(0x2c9a580146889b0c,0,56),(0x450b275048c7826e0,2,36),(0x67370c33c8c39d5c,2,52),(0x18cdb7777a22dd73c,2,53),(0x1279a988284c0690,3,32),(0x11a5c40777aaea5fc,3,56),(0x140c5f9b8b705cf0,4,18),(0x6269b56c7d3a064,4,40),(0x465a5ee54646faac,4,47),(0x7a03e6a1550c190c,7,44),(0x392fe270a7503ea4,7,52),(0x4d2b3f90695d8390,7,55),(0x68b20b94dde02340,13,35),(0x1addca79b35ff530,14,33),(0xee23725d443347a0,14,35),(0x44b901eaf20d7050,14,36),(0x64cf7de2f288c20,14,48),(0x22322ccb21bea1a0,14,50),(0x17cdac52fad2e7fc,14,52),(0x26b8b2d334496ff8,14,53),(0x538d466517af7910,14,54),(0xd446098c73f6608,15,32),(0xc117a579a1d6a8,16,32),(0x2e80af05f74e2e,23,50),(0x10cb168c3bd21568,23,56),(0x236379be3d476c70,24,24),(0x43d1cd5a37ffc8,24,32),(0x99f1a405df8ae890,24,35),(0x726263f83926c694,24,44),(0x611d1461d6d6720,24,46),(0x714d86777ab16de,24,50),(0x7ad0a03ce1e85d0,24,52),(0x1038d5edfbc72c0,25,25),(0x5e2d9ca39afaf80,25,29),(0x129e80832120f610,25,33),(0xa3f48d1e86d593a8,25,35),(0x2faf111786960608,25,36),(0xde525f86c8508,25,40),(0x96ffbe40eaa83600,25,44),(0xa4999fe16a552eac,25,46),(0x37ac8f8473aa5288,25,54),(0x15754aaa4f6769d8,25,55),(0x19cd2f3513b1e6f8,26,32),(0x811edbac22bd6a60,26,35),(0x347c141dec540640,26,53),(0x5302a582cf160d0,30,32),(0x8838ad9b7a7f89e0,31,35),(0x4b97a78c0f7a81c4,31,50),(0xbde649e4445b0d8,31,53),(0xf60fe8304ba61958,32,35),(0x884a519dca6fa7e8,32,36),(0x6c828a93b558312c,32,44),(0x691e831f5b98ac30,32,46),(0x879cb1ae571e63c,32,47),(0x4cf7662d1ae09ca4,32,54),(0xfdecf175a92a358,33,33),(0x1cf8d5e2117699ac,33,48),(0x8e7ab8f5cb99b00,33,53),(0xa6849cd308ec05d8,35,48),(0x6ff7016062201acc,35,53),(0xe5ee3058d35effc,35,54),(0x5ddc1def3da6db44,35,56),(0x730a7f2cf87c90e4,36,56),(0xc816b7df062b06de,44,56),(0x2879abcd81ce9b94,45,48),(0x32946c5f7b35c22c,46,56),(0x3280a007492b81a,47,50),(0xd4925280943eda4,48,48),(0xdbcab58e2b4d4f07,48,50),(0x9eb12b1387de682,48,53),(0x1e7803aeb498e0de,49,56),(0x3c01b3ab370a1805,50,54),(0x51f7b9a653f09ebe,53,54),(0x1e09f6a40b2e4136,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xb058df29b4e30,![23,-32,-30,-38,8,-15,25,-25,-11,16,40,35,25]),(0xb8c9d2521203db8,![4,-2,-2,-1,-1,2,0,4,2,-1,0,1,-4])]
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
theorem conclusion : AffineWireTree.Solves t11464 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11464

namespace W113Vega13.C00.N11466
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11466
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11466.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x42724e16102dbcb2b84,0x1001010111021,[.raw 2 0x1f7757d 25 0x536052f052e052c0a240a220221041a04190a031415012d02]⟩,⟨2,0x891b918fa214f6de1b,0x110201000110,[.raw 2 0x35fdfd7 25 0x12d0205381934052f052c01280a240a1f0a1a02180a002315]⟩,⟨2,0x2822b5143608f4be523,0x110201000111,[.raw 2 0x35fdfd5 27 0x12d02000405380536052f0a2e052c0a24021f02190418020f1415]⟩,⟨2,0x48149a73ed91d4647d8,0x110101000120,[.raw 2 0x35ddfdf 25 0x12d020536052f052e052c0a240a220221041a04190a031415]⟩,⟨2,0x1fb356cd546e316456a,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012e020204]⟩,⟨2,0x1b118bc89ae2e9fb93e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩,⟨2,0x20f5ddd25d92f3436de,0x211011000011,[.raw 2 0x3d75ff5 6 0x13302013102]⟩,⟨2,0x190057356de9f4c0bdc,0x1001200111100,[.raw 2 0x1f7f55f 10 0x12e0202040133022404]⟩,⟨2,0x19448609281e9ef6674,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013302]⟩,⟨2,0x20d771fe30c5dc8cf1c,0x1001210111000,[.raw 2 0x1f7757f 27 0x5380536052f0a2e052c0a24021f02190418020f1415012d020004]⟩,⟨2,0xb225ea8687f13d7769,0x110211000110,[.raw 2 0x35f5fd7 23 0x538053605350532052d061f0219020f0f11012e020004]⟩,⟨2,0x8886e539ba9a8a64a5,0x110211000111,[.raw 2 0x35f5fd5 19 0x53014240220021f021b0219020e0f0f012e02]⟩,⟨2,0xb22778b2d0c0f68294,0x110201001111,[.raw 2 0x35fdf55 12 0x12d02030200060134020704]⟩,⟨2,0x853aed749c79a679a2,0x1001210111001,[.raw 2 0x1f7757d 25 0x5381934052f052c01280a240a1f0a1a02180a002315012d02]⟩,⟨2,0x2dc711e2343445c5420,0x2100100111100,[.raw 2 0x37df55f 6 0x13102012b02]⟩,⟨2,0x16ff539bcfcad16397a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013302]⟩,⟨2,0x4bb2fe40fbc6aa052a,0x1001001200011,[.raw 2 0x1f7dff5 23 0x1370205360a30052f052c1e240a23062004180a040f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11466.length) := [(0x9aad404eaa960c4e1a,0,40),(0x1f8e3ccbaa372b87a56,4,40),(0x4d3ff4a814c29d3f37c,13,33),(0x73dea3eddeb8f0bf038,13,35),(0x81cb283a1d67d3cfbf4,13,47),(0x2cb43328e9662db4618,14,36),(0x12dcc7f4b50c31abf6,14,48),(0x540b0eaebe9ee42b814,14,52),(0x10e128020fd9ea4c01e,14,54),(0x1e86f2bc2b8e9b64b74,15,31),(0xd6dabdebcbda2bd97c4,15,44),(0x19e54b28bdb03b31a6c,16,32),(0x4117be765a3228e4e02,16,57),(0x31871229be99f10d3ac,17,53),(0x3a9aeb83a68a5f6cf32,17,54),(0xf7877544fa19da4230,19,32),(0x16de1e7cb4a21f0eaa,19,57),(0xc45bf7baf7f3ffedc88,20,35),(0x621ab5942a666a43820,22,36),(0x13378fb9e9fae52bba2,22,50),(0x7d81fba9b9509f7c30,23,32),(0x5b887c09311f5e6820,23,35),(0x400c842f0864d12eb92,23,47),(0x60354fa982834f3c408,24,24),(0x1c85603fef496965da0,25,32),(0xb1e092281bfd10b39c,25,33),(0x1a1e6326d7927b594208,25,35),(0x17a284ddfcf209e20288,25,44),(0xef1aaecccf3c2a84a6,25,47),(0x1b481246ce39598d0b90,26,35),(0x7e18095c6b1121eeb8,26,44),(0x4a88f74f58063893a20,26,49),(0x133a7175a0274ff01b44,27,36),(0x5c949b299689643522,27,48),(0x61c508d6c37864338e6,27,53),(0x92ca272095d3e3ac6a6,27,56),(0x66f7ac42d8dbc2e97e0,29,57),(0x2891a36f3806d5e8d74,31,31),(0x88b30a9b3336ad6f04,31,32),(0x7fe5e8d6b1d32eee254,31,48),(0x6713aee4f7010f79e3a,31,50),(0x222ee3cc0579086d32d8,32,36),(0x39cd143c679bf4966,32,40),(0x4e2abb3a5259045652,32,41),(0x59b715dfb00d156d96a,32,44),(0xe1516cda4868e8dd662,32,46),(0xb74cb49bea11ea82e2,32,47),(0x2fc8981866779bc6be4,33,33),(0x16a6f403b332ec69c1d4,33,35),(0x4c86487ad703feae4,33,40),(0x7023e5b9b5a850f6f86,33,55),(0x3c5386a111673710432,35,38),(0x5d7d65b42180f99d24,35,39),(0x95e763c023ebac6bba,35,40),(0xf3b1d58d04cf3550d8,35,41),(0x1b2b6e0b739f56f932,36,38),(0x189e10973ff3ded0559,38,44),(0xc2f2196feec61a074,38,56),(0x27750d6edfbbbe48cd,40,44),(0x109158401a77ae3f794,40,56),(0x781bde4facb400e6d7,42,50),(0x121ec79d751742991d3,44,44),(0xecffa22035ecfc7f2b9,44,57),(0xb4463683f0160c24a78,46,57),(0x152a370f70a80098b3b5,48,48),(0x1c583a7c299afb2a35b,48,50),(0xbf782d4252257873f54,48,53),(0x2d098568082167ac2f01,49,49),(0x15b44f7a30f9c9ba1125,52,57),(0x15f2e46fa7c7af757d69,53,56),(0x456a8dc160d29e60029,54,54),(0xf7044843aa6fcc489c7,54,56),(0x46265fa333bf337cfa2,54,57),(0x13c6713cd126b38c1751,55,57),(0x720199dae383a368743,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t11466 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11466

namespace W113Vega13.C00.N11467
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11467
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11467.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x2718cda42376,0x110101001120,[.raw 2 0x35ddf5f 21 0x12d0203040539053405300a24041a0419020d0f0f]⟩,⟨2,0x29a60f0225c7,0x110201000111,[.raw 2 0x35fdfd5 19 0x12d0200040539052e021f02190418020d0a0d]⟩,⟨2,0xf9a2fca4864,0x1001010110021,[.raw 2 0x1f775fd 21 0x539053405300a24041a0419020d0f0f012d020304]⟩,⟨2,0x2f76ed12e56,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012e020204]⟩,⟨2,0x77ca0ba42bb,0x110211001011,[.raw 2 0x35f5f75 17 0x539052e061f0219020d0a0b0134020204]⟩,⟨2,0x215a75bcb8e4,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013302]⟩,⟨2,0xa0014b2cfe1,0x1001210111000,[.raw 2 0x1f7757f 19 0x539052e021f02190418020d0a0d012d020004]⟩,⟨2,0x1aaabefc3f86,0x120100111100,[.raw 2 0x37df55f 19 0x5390534053002210420021a020f0f0f012b02]⟩,⟨2,0x2995dd77a983,0x1001210110000,[.raw 2 0x1f775ff 19 0x134020704053905370421021f0218020e0a0d]⟩,⟨2,0x2b826c8e7aa,0x1002100111000,[.raw 2 0x1fdf57f 19 0x12e020538053305300220021f021a040e0f0f]⟩,⟨2,0x48c9145bda8,0x1001010210011,[.raw 2 0x1f77df5 30 0x539053405300a24041a0419020d0f0f053905370420021f0218020e0a0d]⟩,⟨2,0xd73a830771b,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110139020204]⟩,⟨2,0x1a227199689b,0x1021011000011,[.raw 2 0x1f75ff5 19 0x12b0205390534053002210420021a020f0f0f]⟩,⟨2,0x10dc5a673b4d,0x1021010000111,[.raw 2 0x1f77fd5 31 0x1320200041e390a3605310a2e052c0a2406211420021e08190617080d3c19]⟩,⟨2,0xcf965a5a51c,0x1001011200011,[.raw 2 0x1f75ff5 30 0x5390537021f04190218020e0a0d05390534053002210420021a020f0f0f]⟩,⟨2,0x7dc729a0e92,0x110100211100,[.raw 2 0x35dfd5f 30 0x5390534053002210420021a020f0f0f05390537021f04190218020e0a0d]⟩,⟨2,0x1d6531490f99,0x110101201100,[.raw 2 0x35ddf5f 30 0x53905370420021f0218020e0a0d0539053405300a24041a0419020d0f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11467.length) := [(0x9c3265b86f8a,0,26),(0xfb9e287cb6a,0,31),(0xb9722e1158dc,2,16),(0x92412ad2eda,2,30),(0x5729349098e,2,39),(0x66eab100194d,3,43),(0x61b4c0051898,3,44),(0x23b6276984de,7,48),(0x63c6aa16ca4,13,18),(0x3734713ef5d,13,40),(0x182568130ec,13,44),(0x422b12bc8214,13,47),(0x3312a42df07,13,52),(0x3802bb29570c,13,55),(0x71c0753cd7d,13,57),(0x510e454b0ec,14,16),(0x1e8c626f6956,14,46),(0xf459c623991,14,49),(0x37657fc9a9f2,14,50),(0x9d3d2f843c7b,14,52),(0x63f453a50d83,14,54),(0x1ecae83b8c02,14,57),(0x911fd4f5aca0,15,35),(0x2794755bb3b5,15,47),(0x2794755bb3b5,15,50),(0x7ee82a8b95c,17,33),(0x1ba4e077650a,21,31),(0x2acb64c79bce,24,24),(0x57314d3fea4,24,38),(0x846ca62d84,24,39),(0x846ca62d84,24,40),(0x71111293fa32,24,46),(0x86bd4f1886f,24,49),(0x1fb40e75e7f2,24,53),(0xcb4f58c7dc60,24,57),(0x3ae5eb3f8aca,25,48),(0x401f3c5ac0d,25,52),(0x5419c1158275,25,55),(0xa4531c92599b,25,56),(0x39abe5932f0e,25,57),(0xf0d7627558c,26,26),(0x7689e74d9990,26,35),(0x1c7ee6cb3c8,26,47),(0x4fe12148eb8d,26,50),(0x76391643a826,26,53),(0x2a683a897480,29,32),(0xef941748576,31,31),(0x1190666cdf33,31,48),(0x7dcf143e5b5,31,50),(0x18b4d4b52cf9,31,53),(0x87fe203971a4,31,57),(0x178f748c9b4e,32,33),(0x1a3583016ef4,32,36),(0x32ed1a3b7f92,32,52),(0x281fe3677061,32,53),(0x3436041ec0da,32,56),(0x11518cc162eed,32,57),(0x2eb60a063e40,33,33),(0x43589f26cf1f,33,49),(0x5374b540731,33,53),(0x35a856927717,33,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11467 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11467

namespace W113Vega13.C00.N11468
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11468
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11468.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x87347a06c2123cf1e,0x1001210110000,[.raw 2 0x1f775ff 12 0x134020704012d0203020006]⟩,⟨2,0x15470c571d28b53ac,0x1001210111000,[.raw 2 0x1f7757f 29 0x53705360534052f0a2e052c0a24021e0219041802171917012d020004]⟩,⟨2,0x60f82b151cafcec70,0x110210001111,[.raw 2 0x35f7f55 12 0x13002240203060134020604]⟩,⟨2,0x8d79958bf4683094,0x110211001110,[.raw 2 0x35f5f57 31 0x19370a36053205311e2d01270a240220101f0c190218460346190134020004]⟩,⟨2,0x3feb7d0f8f3697af4,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013402]⟩,⟨2,0xa7e674d847879095c,0x1001010111021,[.raw 2 0x1f7757d 27 0xa360a2f0f2e0a2c14240a230a220421021f081a06192317012d02]⟩,⟨2,0x522f8c955f09e6118,0x1001210111001,[.raw 2 0x1f7757d 25 0x5372834052f052c01280a220e1f0c1a06170a003215012d02]⟩,⟨2,0x241e814301a456046,0x110101000120,[.raw 2 0x35ddfdf 27 0x12d020a360a2f0f2e0a2c14240a230a220421021f081a06192317]⟩,⟨2,0x6f9a490540bebf8be,0x110201001110,[.raw 2 0x35fdf57 12 0x12d02030401340207020006]⟩,⟨2,0x9ac7ce2b8529bfa6,0x110201000111,[.raw 2 0x35fdfd5 29 0x12d020004053705360534052f0a2e052c0a24021e0219041802171917]⟩,⟨2,0x1ebdf0224e1ae950e,0x110201001111,[.raw 2 0x35fdf55 12 0x12d02030200060134020704]⟩,⟨2,0x7be755eac2878909a,0x2100100111100,[.raw 2 0x37df55f 6 0x13102012b02]⟩,⟨2,0x1502b1c08c679233a,0x120100111100,[.raw 2 0x37df55f 21 0x537053405310530052c1422022108201911012b02]⟩,⟨2,0x96731bd8f030b4000,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012e020204]⟩,⟨2,0xe1eb7c572a1475e8,0x110211001010,[.raw 2 0x35f5f77 14 0x136022402030601340202020006]⟩,⟨2,0x189cb6e65759e94ec,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b020537053405310530052c1422022108201911]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11468.length) := [(0x12bd2019b68486f224,0,27),(0x73f84901f08bd1070,0,40),(0x8b0575f39ae10d5c,0,42),(0x44e2f65ca3afa7558,13,18),(0x6a2cd698c2d43243c,13,33),(0x224a7bfa1e75b08878,13,35),(0x135c30c606ea60d946,13,44),(0x52153c056bddebb8,14,14),(0xaceb1c9ba7845f2ec,14,25),(0xb3da8d521ef433668,14,44),(0x116e677ef60cb95858,14,51),(0x31cafdc86eaa8bec7e,14,52),(0x2703bf99f6a99c1f2,14,53),(0x24a0c1b8250c8ecc70,15,35),(0x600d438980c65ff1a,15,44),(0xa7055d5a38459a934,16,55),(0x10991e05f2da85989c,17,53),(0x6b971f7b47074128a,17,54),(0xb00b808736813270,18,32),(0x11147839e468cc59b0,18,53),(0x12a2b9e27ac5fed652,18,55),(0x1305b9a2fc3aa50e32,20,35),(0x1336ce25c78d113ebe,21,35),(0x887720a6a68e30c94,22,25),(0x13805186a5d7d7cec0,22,36),(0x24af8550dbe0632656,22,55),(0x1c9baacfe39a3b4542,23,35),(0x6aac7cc294721aba,23,40),(0xb2b19d8bda4a1a6d2,23,52),(0xeee2a5c39a886f58c,24,24),(0xb3b4f206c8277bfc4,24,36),(0xff7ae9f940bbf7102,24,52),(0x112e7b13ea98b4b3a,24,54),(0x97c00abe6deacade0,25,28),(0x175e5039d5660aca7c,25,35),(0x17e85863701a67b84e,25,44),(0x6fedb24fbcf1c5d6a,25,48),(0x68b1e9e2669e3b77c,25,50),(0x1c6a1c105fd3185c1e,25,52),(0x8adb8d12feedceca,25,54),(0x42e90cd814f4743c26,26,35),(0x1a4caa86eb2d38f85a,26,44),(0xe62560ca263128a94,26,53),(0xda972074c139f23e4,27,52),(0x8e36b17920497e08,29,32),(0x892f22fe13b8d5bf4,29,33),(0x13dc032d8858a65c6,29,53),(0xe50ba0e92f0fd586c,31,31),(0x34c308aa381f28a404,31,35),(0x1de6143dc46dfd604c,31,36),(0xbb574a4fd1eab25a2,31,48),(0x20ded6a0d0a10f0922,31,50),(0xda872426a81bedec,31,53),(0xee9a6ae6b009c654a,31,55),(0x87b142fe4d44f0b8,32,40),(0x911a00295274593d0,32,46),(0x26795218da8d24f1ea,32,52),(0x19ea2f6d224b494270,32,54),(0x6d3d0f5784acb119c,33,33),(0x58c915f4d8a111fbd8,33,35),(0x25d1d10e9c7d30a480,33,53),(0x2930ee634bed2f829,35,38),(0x6e3e490def572cc8c,35,39),(0x191974fc0c9a3d6a5,35,41),(0x3c339581f2ab33b3d,38,44),(0x223c3e5217a57a228,38,52),(0x10bc5037df67ed1ac,40,55),(0x1bf8c5211134251cb,42,50),(0x1416caaba5c04081d7,44,55),(0x34b108c15ea6c0b020,45,45),(0x69ccb34e10c868054,45,48),(0xac4260e0b646bdcd6,47,55),(0x289aa5be5973f420fb,48,48),(0x18377919920ad3a274,48,53),(0xc9ac37fcdd19631c7,49,49),(0x19e38fa577ecdcb1df,53,54)]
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
theorem conclusion : AffineWireTree.Solves t11468 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11468

namespace W113Vega13.C00.N11471
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11471
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11471.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x333b2822602961cedd0,0x1001010111200,[.raw 2 0x1f7757f 8 0x13702012d020004]⟩,⟨2,0x111bd83fdabe1796f9c,0x1001010111021,[.raw 2 0x1f7757d 27 0xa3605350a2f052e052c0a240a22021d0a1a0619020f2317012d02]⟩,⟨2,0x808b14e2ce67135f0e,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013102]⟩,⟨2,0x4bc5c674181a72bb710,0x1001010110120,[.raw 2 0x1f775df 31 0x143705360534053205310a300f2d0a240a22021a08190a0419190136020004]⟩,⟨2,0x5fac568fc9414e8d626,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012e020204]⟩,⟨2,0x472a8e1d32c8b8edf46,0x1001210111001,[.raw 2 0x1f7757d 23 0x5351e34052f01280a240a1f0a1a02180a002313012d02]⟩,⟨2,0x37a6f120c8a719e6de2,0x1001210111000,[.raw 2 0x1f7757f 28 0x3c363c3541343c2f01293c240c193a180c0f0a0701b415012d020004]⟩,⟨2,0xb8a35402d86c62383ba,0x110101000120,[.raw 2 0x35ddfdf 27 0x12d020a3605350a2f052e052c0a240a22021d0a1a0619020f2317]⟩,⟨2,0xf31a80be6b2667cb70,0x110201000111,[.raw 2 0x35fdfd5 28 0x12d0200043c363c3541343c2f01293c240c193a180c0f0a0701b415]⟩,⟨2,0x4bd8e2812c9c380eb94,0x110211000111,[.raw 2 0x35f5fd5 19 0x53014240220021f021b0219020e0f0f012e02]⟩,⟨2,0x3d3774cd6f4dcc4cb72,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013302]⟩,⟨2,0x315537b60d1e3efe974,0x2100100111100,[.raw 2 0x37df55f 6 0x13102012b02]⟩,⟨2,0x3caab41b630fa0f52e8,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404013302]⟩,⟨2,0x427109bf55ea067720,0x110210001110,[.raw 2 0x35f7f57 16 0x1370136013002240801340206020006]⟩,⟨2,0x427893e3566f1b6956,0x1001201110001,[.raw 2 0x1f7d5fd 16 0x1340206020006013701360130022408]⟩,⟨2,0xcac01085fa36c5d558,0x1021010000111,[.raw 2 0x1f77fd5 31 0x1320200041e3605350a340533052f0128142414230f221320031923044119]⟩,⟨2,0x413ace28c475cc73e82,0x120101111000,[.raw 2 0x37dd57f 31 0x1e3605350a340533052f0128142414230f2213200319230441190132020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11471.length) := [(0x44d31bf2c10269de05a,0,40),(0x1a94b1380d156295354,13,13),(0x88e1dc08df4ac5e91e4,13,18),(0x4406f9c9eb380642d78,13,25),(0x4c96ec921411f34281c,13,33),(0x2ccc4169f1945364f258,13,35),(0x1d72dd8f9afe21e551b6,13,44),(0x16e6e33bc8f3d50f93e,13,47),(0x15a5308591dca9b9036,13,49),(0x1b90df122a1d886f3ca,13,54),(0xc5508220a8df33106c,14,14),(0x9ffb08f6d94aaaf3872,14,44),(0x6abcccdfca8f450db88,14,47),(0x8ba41e186c3b9700f50,14,54),(0xe843f60080aa0f762c,15,33),(0x1ff2f7da08ada9daf86,15,53),(0x144f1c35b9120bb0a8c,16,31),(0x15f434e2aa72a6b0a3da,16,55),(0xb66a2dec2cc4d8fdd4,17,49),(0x8dad36a89759880aeea,17,52),(0x116aefbd54201f1e7884,21,35),(0x191cef4873eecc270dc,22,31),(0x345601f98dbd92f5473c,22,36),(0x37d0b7d28564297c20e,22,50),(0x14884b9f4f1c528285a8,22,55),(0x6478ab8e5eca0229ac6,24,52),(0x14bee38deed66e34e4,25,25),(0x5c81d4fea109e479108,25,33),(0xae7bd250cf7786d14b4,25,35),(0x9afb0a5dd6424a63176,25,44),(0xc5f568230efcae83f94,25,46),(0x14ded419c4799a30ec1a,25,52),(0x4385f2a6be43b4cbcaa,25,54),(0x367ad8284b681515ae8,26,32),(0x3b8cff2a5de1cc6afa10,26,35),(0x10253d9bdc3c885015ea,26,55),(0x7a8c525b6fd672435f4,27,48),(0xc0b15bf0ecfba355910,27,52),(0xc81d87be702ec924614,28,36),(0x404bbd69857b1b732c0,29,32),(0x835a14fd35fd7a788c8,31,31),(0x6b84aee6030ff5d6b4,31,32),(0x7ce8a5caa5a34c9ff0,31,40),(0x2fd9050f013545e198,31,42),(0xfc09af848617e39dd80,31,50),(0x547d03710de16b70a26,31,54),(0x932ef6292da1bd72e48,32,34),(0xa4a78c5c4ef2138d818,32,36),(0x5517dcb2472ab0509a,32,40),(0xffd0a2ad07516f3d44,32,41),(0x3624952119f54733e3e,32,44),(0x2c7b2f0a41465ce7ecc,32,46),(0x1a26d5d4f22475e46098,32,54),(0xb053aed0d200c00fd4,33,33),(0x2358e911cd45e9d0249c,33,35),(0xc044408361143938780,33,36),(0x2c825cf727dd99a856a,33,44),(0x1c559279f3177fb54d86,33,49),(0xd4d89476632679d1e82,33,52),(0xc8cba84a74aa7bb6b1c,33,54),(0x3926787b73d3c40bedc,35,38),(0x2b44be6ead394c04a36,35,39),(0x1eb585319c99c261782,35,41),(0x1612823d8961adbda12,36,38),(0x1ccd66878ce6ef6596,36,40),(0x41011f9f156ed027b3c,36,42),(0x41d938cab9d551c5789,38,52),(0xa8a9be336f03288753,38,54),(0x55306024e45f096fb1,39,50),(0xae7e530f5365b2364c,40,53),(0x3e579303db114e7627f,40,55),(0xd5aaec24eca3f90a6b,42,48),(0x18d5129f3dd1188ff5b8,46,55),(0xefcf3d78d8df8f34bf3,48,48),(0x2250b7df9a0c170f2aa4,49,49)]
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
theorem conclusion : AffineWireTree.Solves t11471 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11471

namespace W113Vega13.C00.N11473
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11473
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11473.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1464be7fa,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012e020204]⟩,⟨2,0x6c8bd6d3,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020604012e02]⟩,⟨2,0x3b1c75f8,0x110201000111,[.raw 2 0x35fdfd5 34 0x137020204233855362d352d34462f192c0228462432220a1d22196a180e0f02931b]⟩,⟨2,0x1787d0d4d,0x110101001120,[.raw 2 0x35ddf5f 29 0x1350131012d0605380a340a30052f052c14240a23041a06190a041915]⟩,⟨2,0x89c29aa9,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x121f07445,0x1001010110021,[.raw 2 0x1f775fd 29 0x5380a340a30052f052c14240a23041a06190a04191501350131012d06]⟩,⟨2,0xbf142ea5,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013302]⟩,⟨2,0x1a15353c,0x1001210111000,[.raw 2 0x1f7757f 34 0x233855362d352d34462f192c0228462432220a1d22196a180e0f02931b0137020204]⟩,⟨2,0x3022c222,0x1021010000111,[.raw 2 0x1f77fd5 34 0x1320200042d383236233523342d2f0a2c0228142432220a21462018190a0f01be1b]⟩,⟨2,0xf8014bfb,0x120101111000,[.raw 2 0x37dd57f 34 0x2d383236233523342d2f0a2c0228142432220a21462018190a0f01be1b0132020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11473.length) := [(0x554a7b2e2,0,13),(0x2db45d160,0,25),(0x8265b882,0,26),(0x7fb3c2d5c,0,31),(0x4869e3ce0,0,47),(0x767b96e0,3,23),(0x26b63863e6,4,35),(0x18d3d3fe,7,21),(0x2685df6fb4,7,35),(0x981f724ef,7,48),(0x6b1b6b342,7,52),(0xf8f108e2c,7,55),(0x5c8fe97a,12,24),(0x89ddadabd,12,49),(0xe2a9ea42,13,13),(0x8c737378,13,25),(0x1077edb5c,13,35),(0x11cd4e20,13,40),(0x115c5e1c4,13,44),(0x40d47890,13,47),(0x12f15492b,13,52),(0xa9d98f7e,13,53),(0x1731a076a,13,55),(0xf18103de,14,36),(0x1e37d66af,14,49),(0x2cb36a60f,14,50),(0x2183c1882,14,56),(0x738efd302,15,35),(0x30e7cb08,15,50),(0x85e9a950,15,53),(0x111a82a2,18,33),(0x29c4357e,23,33),(0x30e7cb08,23,49),(0xb6d17458,23,50),(0x1dae9543e,24,24),(0x9b5b9da0c,24,36),(0x116bd81c,24,38),(0x358b70ce0,24,44),(0x178f97ce7,24,49),(0xdcfec9,24,50),(0x6b215440,25,25),(0xc5dbb31c,25,32),(0x185cc4c0,25,33),(0x222460176,25,35),(0x85e9a950,25,48),(0x6a32b2c54,25,52),(0x15521e45d,25,55),(0xe3c72314,29,32),(0x1ed2cb226,31,32),(0x3cc412e34,31,36),(0x1038ff59,31,40),(0x2df4839ec,31,44),(0x1eabe00aa,31,49),(0x562473b57,31,50),(0x8f627340,31,52),(0x227d51636,31,55),(0x8e59a8ef2,32,36),(0x912a316,32,40),(0x2c42c6b51,32,47),(0x2c0078ce,32,48),(0x5d422c480,32,52),(0x20d5af6f9,32,53),(0x1937058e8,32,55),(0x1c740c87e,32,56),(0x4e6b1d20,33,33),(0x1f47080,33,40),(0xb27b98fc,33,47),(0x4465178ff,33,49),(0x4e7e5bf,33,54),(0x1a36445de,33,56),(0xe10a4f420,35,35),(0x6004a8c2d,35,50),(0x1380f6bb,36,49),(0x708527a10,36,53),(0x7a437b94,47,50),(0x7a437b94,49,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11473 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11473

namespace W113Vega13.C00.N11474
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11474
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11474.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1335f81a4,0x112011000111,[.raw 2 0x35f5fd5 10 0x1380133012d06012e02]⟩,⟨2,0x87ba11b80,0x112011000011,[.raw 2 0x35f5ff5 10 0x133020138012e012d06]⟩,⟨2,0x74d73d218,0x110211000111,[.raw 2 0x35f5fd5 19 0x53014240220021f021b0219020e0f0f012e02]⟩,⟨2,0x14cc16b3d0,0x110201000111,[.raw 2 0x35fdfd5 30 0x1380137012d063c363c3541343c2f01293c240c193a180c0f0a0701b415]⟩,⟨2,0x4e942ca9c,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013402]⟩,⟨2,0xa3a86605c,0x1001010110121,[.raw 2 0x1f775dd 27 0xa380a3405310f300a2d0a240221061a08190215020f1e17013602]⟩,⟨2,0xda2ed6d90,0x1002100111100,[.raw 2 0x1fdf55f 10 0x138012e012d06013302]⟩,⟨2,0x11f9f333b4,0x1001010111120,[.raw 2 0x1f7755f 17 0x536052d0a23041a0418020d0a0d013702]⟩,⟨2,0x164d8c28f8,0x2100100111100,[.raw 2 0x37df55f 6 0x13102012b02]⟩,⟨2,0x4671c6a8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13102013302]⟩,⟨2,0x7f1db4fe4,0x110101001020,[.raw 2 0x35ddf7f 27 0x136020a380a3405310f300a2d0a240221061a08190215020f1e17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11474.length) := [(0x2c29248128,4,14),(0x1303870ff08,4,35),(0x20b831a870,6,33),(0x8bbcd45cd6,6,50),(0x3dbc5c0068,7,24),(0x8d884cebc,7,48),(0x1708f6c0ed4,7,52),(0x4d1ea4148,13,13),(0x14c474eb58,13,33),(0x238b0f3f80,13,44),(0x1dba947118,13,47),(0x9cc678ee8,13,53),(0x22b914ba0,13,54),(0x1105f3e4c0,13,55),(0x78ac0d5028,14,35),(0x3ec87aefc0,14,36),(0x27cacc3de0,15,35),(0xe4cd33b28,15,56),(0x2377b702c4,17,49),(0x23d2ec950a,21,50),(0x21a330208,23,32),(0xb1c0dc270,24,24),(0x9ba58c550,24,31),(0xdcca93530,24,32),(0x137f89dd88,24,35),(0x28dee7e7ce,24,50),(0x423d545248,24,56),(0x11b223f208,25,32),(0x93c0243a8,25,33),(0x1418b4cee10,25,35),(0x10db0df0c,25,40),(0xef7536a64,25,44),(0xa808875b8,25,47),(0x62b4548c6c,25,52),(0x2d7e3e0048,25,53),(0x2e66c4d4f4,25,55),(0x287dfa0028,26,36),(0x39082cf358,26,49),(0x143c37cb40,31,31),(0x11733f943b8,31,35),(0xa8629cc650,31,36),(0x257ed84a34,31,54),(0x9129be1698,32,34),(0x5a6ab74750,32,35),(0x3f91d7e648,32,36),(0x2d2b47740,32,40),(0x123793896c,32,44),(0x5aee7ab2e8,32,46),(0x194ab787d0,32,47),(0x1ff656ca64,32,52),(0x55cce853ec,32,54),(0x4317c545b8,33,35),(0x2f720ea000,33,36),(0x34802c8328,35,36),(0x15c23914ef4,35,45),(0x313ad9b064,35,48),(0x1c8847ce996,35,50),(0x361da9d7418,35,56),(0xf0d831d188,36,45),(0x4beb73765c,36,48),(0xf6af2b8300,36,50),(0x2607b6600c,36,53),(0x2380ea0182c,36,56),(0xb8b476da,40,56),(0x632f32c9bc,44,56),(0x71063d1e50,45,45),(0xd888a533c,45,48),(0x4a6af20d6e,45,49),(0xd1b5322b2,46,49),(0x11b96b43cc,46,50),(0x6019abb3fe,48,48),(0x41727783a6,48,49),(0x1dc2eeee10,49,49),(0x2f4ecffbb6,49,52),(0x4abe0acda6,49,54),(0xb2f0f0467,50,50),(0x3b9cc11222,50,53),(0x83bf460d78,50,54),(0x36f144f831,50,56),(0xdb0cecd348,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11474 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11474

namespace W113Vega13.C00.N11475
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11475
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11475.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x295ce44bd502,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013302]⟩,⟨2,0x5bf9ece0f268,0x1001010111201,[.raw 2 0x1f7757d 10 0x1360135013106012d02]⟩,⟨2,0x5a37ecea2dff,0x110201000110,[.raw 2 0x35fdfd7 29 0x12d020536053528340a2f052c012814240e1f021c0c1a021802173219]⟩,⟨2,0x7ab3a5e381c,0x110101000210,[.raw 2 0x35ddff7 10 0x12d0201360135013106]⟩,⟨2,0x571a0f99373,0x110211001110,[.raw 2 0x35f5f57 14 0x1350131012d0207080134020004]⟩,⟨2,0x1077d5a1db52,0x1001200110100,[.raw 2 0x1f7f5df 14 0x134020204013501330131022408]⟩,⟨2,0x390b97230c7e,0x112011000011,[.raw 2 0x35f5ff5 8 0x13302012e020204]⟩,⟨2,0x567e566ff642,0x2100100111100,[.raw 2 0x37df55f 6 0x13102012b02]⟩,⟨2,0x426c3c5e8f23,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x1c8571461589,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11475.length) := [(0x27a99921211c,0,4),(0x131c1fe533160,4,18),(0x53e63e7bac67c,4,45),(0x28706ab468274,6,36),(0x4080fb00620fe,6,52),(0x1969bcf41fb6a,7,44),(0x18bc672ee7102,7,45),(0x2a307459d695c,7,52),(0x160387d774a8,13,13),(0x1367d2dc5764,13,18),(0xe6e8df45448,13,29),(0x5da3a7f0cdc8,13,33),(0xe03e889b5b0c,13,35),(0x4ad2a1e491ac,13,36),(0x38a8514257e,13,40),(0x9c3252d85ae2,13,44),(0x2136f874e82,13,52),(0x165edefcca350,14,35),(0xf2728c44efd4,14,36),(0x4be425955178,15,53),(0x456a21925db2,16,49),(0x14485f959726,22,49),(0x39292f746334,23,32),(0x39965155780c,24,24),(0x256e0d8ed798,24,31),(0x47ec277171cc,24,32),(0x39974c894a30c,25,35),(0x1373e6a0d5760,25,44),(0x53fe1dd9eb84,25,45),(0x8755d2496f88,25,52),(0x25799b187ee4,26,31),(0x5f10136866b8,26,35),(0x373282ecc2fa,26,49),(0x32090f588594,30,32),(0x118c51ce7c78c,30,35),(0x19b732a8216dc,31,35),(0x30657f7748864,31,36),(0xc5ad38b95996,31,48),(0x9718f084986a,31,49),(0x192641864b2ba,31,50),(0x11dcded45f004,32,34),(0x1570bfb7bd9b4,32,35),(0x2f102aea6634c,32,36),(0x1373e6a0d5760,32,44),(0x1c52e9737abe,32,46),(0x17881575331a6,32,47),(0x18f844a58459e,32,52),(0xe657d5965262,32,53),(0x21cdf772beac,33,33),(0x36bf91e391774,33,35),(0xb0bb2630fd6c,33,36),(0x3d6fcd0d729c,33,47),(0x50b82e64a35c,34,50),(0xb153cb241e9c,34,54),(0x1f745d3e657a,35,38),(0x61a54d2335062,35,45),(0x7ccf09db67ada,35,50),(0xd75d0c9bdfde,36,50),(0x366bd1aff3f0c,36,53),(0x30b65ab8d56ac,36,54),(0x181e285e115,40,53),(0x19a0feabd592b,43,53),(0x1a00f3b78e43e,44,49),(0xefb236a9d868,44,50),(0xb81608a4ce3d,44,53),(0x3749ec8e30e2a,44,54),(0x2a5e215776b8c,45,45),(0x3c41abc5a9b70,45,49),(0x1180cff6db09e,45,50),(0x18feba946c69a,46,49),(0x28d124d1b1a86,46,50),(0xebbcc03a8d88,47,47),(0x21fe0a553e46b,47,54),(0xaaeb335ad605,48,48),(0x7ef8bda2627a,48,54),(0x118a4642c2af0,49,49),(0x816c7376ae47,49,50),(0x1472287ea5a55,50,50),(0x3f905ef7c1aea,52,54),(0x118cc7c3cdfb3,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t11475 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11475

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve11475 : AffineWireTree.Solves t11475 goal := N11475.conclusion
theorem solve11474 : AffineWireTree.Solves t11474 goal := N11474.conclusion
theorem solve11473 : AffineWireTree.Solves t11473 goal := N11473.conclusion
theorem solve11472 : AffineWireTree.Solves t11472 goal := AffineWireTree.combine t11472 l11472 goal solve11473 solve11474
theorem solve11471 : AffineWireTree.Solves t11471 goal := N11471.conclusion
theorem solve11470 : AffineWireTree.Solves t11470 goal := AffineWireTree.combine t11470 l11470 goal solve11471 solve11472
theorem solve11469 : AffineWireTree.Solves t11469 goal := AffineWireTree.combine t11469 l11469 goal solve11470 solve11475
theorem solve11468 : AffineWireTree.Solves t11468 goal := N11468.conclusion
theorem solve11467 : AffineWireTree.Solves t11467 goal := N11467.conclusion
theorem solve11466 : AffineWireTree.Solves t11466 goal := N11466.conclusion
theorem solve11465 : AffineWireTree.Solves t11465 goal := AffineWireTree.combine t11465 l11465 goal solve11466 solve11467
theorem solve11464 : AffineWireTree.Solves t11464 goal := N11464.conclusion
theorem solve11463 : AffineWireTree.Solves t11463 goal := AffineWireTree.combine t11463 l11463 goal solve11464 solve11465
theorem solve11462 : AffineWireTree.Solves t11462 goal := AffineWireTree.combine t11462 l11462 goal solve11463 solve11468
theorem solve11461 : AffineWireTree.Solves t11461 goal := N11461.conclusion
theorem solve11460 : AffineWireTree.Solves t11460 goal := N11460.conclusion
theorem solve11459 : AffineWireTree.Solves t11459 goal := AffineWireTree.combine t11459 l11459 goal solve11460 solve11461
theorem solve11458 : AffineWireTree.Solves t11458 goal := N11458.conclusion
theorem solve11457 : AffineWireTree.Solves t11457 goal := N11457.conclusion
theorem solve11456 : AffineWireTree.Solves t11456 goal := AffineWireTree.combine t11456 l11456 goal solve11457 solve11458
theorem solve11455 : AffineWireTree.Solves t11455 goal := AffineWireTree.combine t11455 l11455 goal solve11456 solve11459
theorem solve11454 : AffineWireTree.Solves t11454 goal := N11454.conclusion
theorem solve11453 : AffineWireTree.Solves t11453 goal := AffineWireTree.combine t11453 l11453 goal solve11454 solve11455
theorem solve11452 : AffineWireTree.Solves t11452 goal := AffineWireTree.combine t11452 l11452 goal solve11453 solve11462
theorem solve11451 : AffineWireTree.Solves t11451 goal := AffineWireTree.combine t11451 l11451 goal solve11452 solve11469
theorem solve11450 : AffineWireTree.Solves t11450 goal := N11450.conclusion
theorem solve11449 : AffineWireTree.Solves t11449 goal := AffineWireTree.combine t11449 l11449 goal solve11450 solve11451
theorem solve11448 : AffineWireTree.Solves t11448 goal := N11448.conclusion
theorem solve11447 : AffineWireTree.Solves t11447 goal := N11447.conclusion
theorem solve11446 : AffineWireTree.Solves t11446 goal := AffineWireTree.combine t11446 l11446 goal solve11447 solve11448
theorem solve11445 : AffineWireTree.Solves t11445 goal := AffineWireTree.combine t11445 l11445 goal solve11446 solve11449
theorem solve11444 : AffineWireTree.Solves t11444 goal := N11444.conclusion
theorem solve11443 : AffineWireTree.Solves t11443 goal := N11443.conclusion
theorem solve11442 : AffineWireTree.Solves t11442 goal := N11442.conclusion
theorem solve11441 : AffineWireTree.Solves t11441 goal := N11441.conclusion
theorem solve11440 : AffineWireTree.Solves t11440 goal := AffineWireTree.combine t11440 l11440 goal solve11441 solve11442
theorem solve11439 : AffineWireTree.Solves t11439 goal := N11439.conclusion
theorem solve11438 : AffineWireTree.Solves t11438 goal := AffineWireTree.combine t11438 l11438 goal solve11439 solve11440
theorem solve11437 : AffineWireTree.Solves t11437 goal := AffineWireTree.combine t11437 l11437 goal solve11438 solve11443
theorem solve11436 : AffineWireTree.Solves t11436 goal := AffineWireTree.combine t11436 l11436 goal solve11437 solve11444
theorem solve11435 : AffineWireTree.Solves t11435 goal := N11435.conclusion
theorem solve11434 : AffineWireTree.Solves t11434 goal := N11434.conclusion
theorem solve11433 : AffineWireTree.Solves t11433 goal := AffineWireTree.combine t11433 l11433 goal solve11434 solve11435
theorem solve11432 : AffineWireTree.Solves t11432 goal := AffineWireTree.combine t11432 l11432 goal solve11433 solve11436
theorem solve11431 : AffineWireTree.Solves t11431 goal := AffineWireTree.combine t11431 l11431 goal solve11432 solve11445
theorem solve11430 : AffineWireTree.Solves t11430 goal := N11430.conclusion
theorem solve11429 : AffineWireTree.Solves t11429 goal := N11429.conclusion
theorem solve11428 : AffineWireTree.Solves t11428 goal := AffineWireTree.combine t11428 l11428 goal solve11429 solve11430
theorem solve11427 : AffineWireTree.Solves t11427 goal := N11427.conclusion
theorem solve11426 : AffineWireTree.Solves t11426 goal := N11426.conclusion
theorem solve11425 : AffineWireTree.Solves t11425 goal := AffineWireTree.combine t11425 l11425 goal solve11426 solve11427
theorem solve11424 : AffineWireTree.Solves t11424 goal := AffineWireTree.combine t11424 l11424 goal solve11425 solve11428
theorem solve11423 : AffineWireTree.Solves t11423 goal := N11423.conclusion
theorem solve11422 : AffineWireTree.Solves t11422 goal := N11422.conclusion
theorem solve11421 : AffineWireTree.Solves t11421 goal := AffineWireTree.combine t11421 l11421 goal solve11422 solve11423
theorem solve11420 : AffineWireTree.Solves t11420 goal := N11420.conclusion
theorem solve11419 : AffineWireTree.Solves t11419 goal := AffineWireTree.combine t11419 l11419 goal solve11420 solve11421
theorem solve11418 : AffineWireTree.Solves t11418 goal := N11418.conclusion
theorem solve11417 : AffineWireTree.Solves t11417 goal := AffineWireTree.combine t11417 l11417 goal solve11418 solve11419
theorem solve11416 : AffineWireTree.Solves t11416 goal := N11416.conclusion
theorem solve11415 : AffineWireTree.Solves t11415 goal := N11415.conclusion
theorem solve11414 : AffineWireTree.Solves t11414 goal := AffineWireTree.combine t11414 l11414 goal solve11415 solve11416
theorem solve11413 : AffineWireTree.Solves t11413 goal := AffineWireTree.combine t11413 l11413 goal solve11414 solve11417
theorem solve11412 : AffineWireTree.Solves t11412 goal := AffineWireTree.combine t11412 l11412 goal solve11413 solve11424
theorem solve11411 : AffineWireTree.Solves t11411 goal := AffineWireTree.combine t11411 l11411 goal solve11412 solve11431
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
    have v11409 : Valid t11409 x := by
      refine push_valid 38 t10833 ⟨negLinear l10833, true⟩ x v10833 ?_
      change 0 < evalLinear (negLinear l10833) x
      rw [evalLinear_neg, e10833]
      exact neg_pos.mpr (hneg 3271 (by decide))
    have e11409 : evalLinear l11409 x = signedMass w 6841 := eval_mask w 6841 l11409 (by decide +kernel)
    have v11410 : Valid t11410 x := by
      refine push_valid 38 t11409 ⟨l11409, false⟩ x v11409 ?_
      change 0 ≤ evalLinear l11409 x
      rw [e11409]
      exact hpos 6841 (by decide)
    have e11410 : evalLinear l11410 x = signedMass w 3719 := eval_mask w 3719 l11410 (by decide +kernel)
    have v11411 : Valid t11411 x := by
      refine push_valid 38 t11410 ⟨l11410, false⟩ x v11410 ?_
      change 0 ≤ evalLinear l11410 x
      rw [e11410]
      exact hpos 3719 (by decide)
    exact solve11411 x (fun j => hw.nonneg _) (weights_mass w hw) v11411
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := W113Vega13.PhysicalCase.solution
