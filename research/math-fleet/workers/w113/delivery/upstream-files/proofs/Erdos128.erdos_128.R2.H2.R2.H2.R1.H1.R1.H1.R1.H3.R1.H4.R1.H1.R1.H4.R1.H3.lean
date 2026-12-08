import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
def t1 := AffineClosure.positive t0 l0
def l1 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t2 := AffineClosure.positive t1 l1
def l2 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t306 := AffineClosure.negative t2 l2
def l306 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t328 := AffineClosure.negative t306 l306
def l328 : Linear 13 := ![-1,1,1,1,-1,-1,1,1,1,-1,1,1,-1]
def t500 := AffineClosure.negative t328 l328
def l500 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t501 := AffineClosure.positive t500 l500
def l501 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t502 := AffineClosure.positive t501 l501
def l502 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t503 := AffineClosure.positive t502 l502
def t504 := AffineClosure.negative t502 l502
def l504 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,1,1,-1,-1,1]
def t505 := AffineClosure.positive t504 l504
def t506 := AffineClosure.negative t504 l504
def t507 := AffineClosure.negative t501 l501
def l507 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t508 := AffineClosure.positive t507 l507
def l508 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,1,-1]
def t509 := AffineClosure.positive t508 l508
def t510 := AffineClosure.negative t508 l508
def t511 := AffineClosure.negative t507 l507
def l511 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,1,-1]
def t512 := AffineClosure.positive t511 l511
def t513 := AffineClosure.negative t511 l511
def t514 := AffineClosure.negative t500 l500
def l514 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,1,-1,-1,-1,1]
def t515 := AffineClosure.positive t514 l514
def l515 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,-1,1]
def t516 := AffineClosure.positive t515 l515
def l516 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,1,1,-1,1,-1]
def t517 := AffineClosure.positive t516 l516
def l517 : Linear 13 := ![1,1,-1,1,-1,-1,1,1,-1,1,1,1,-1]
def t518 := AffineClosure.positive t517 l517
def l518 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t519 := AffineClosure.positive t518 l518
def l519 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t520 := AffineClosure.positive t519 l519
def l520 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t521 := AffineClosure.positive t520 l520
def l521 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t522 := AffineClosure.positive t521 l521
def t523 := AffineClosure.negative t521 l521
def t524 := AffineClosure.negative t520 l520
def l524 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t525 := AffineClosure.positive t524 l524
def t526 := AffineClosure.negative t524 l524
def t527 := AffineClosure.negative t519 l519
def t528 := AffineClosure.negative t518 l518
def t529 := AffineClosure.negative t517 l517
def t530 := AffineClosure.negative t516 l516
def l530 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t531 := AffineClosure.positive t530 l530
def t532 := AffineClosure.negative t530 l530
def t533 := AffineClosure.negative t515 l515
def l533 : Linear 13 := ![1,1,-1,1,-1,1,1,1,-1,-1,-1,-1,1]
def t534 := AffineClosure.positive t533 l533
def l534 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t535 := AffineClosure.positive t534 l534
def l535 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t536 := AffineClosure.positive t535 l535
def t537 := AffineClosure.negative t535 l535
def l537 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t538 := AffineClosure.positive t537 l537
def t539 := AffineClosure.negative t537 l537
def t540 := AffineClosure.negative t534 l534
def l540 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t541 := AffineClosure.positive t540 l540
def t542 := AffineClosure.negative t540 l540
def t543 := AffineClosure.negative t533 l533
def l543 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t544 := AffineClosure.positive t543 l543
def l544 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,1,-1,-1,-1,1]
def t545 := AffineClosure.positive t544 l544
def t546 := AffineClosure.negative t544 l544
def t547 := AffineClosure.negative t543 l543
def l547 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,-1]
def t548 := AffineClosure.positive t547 l547
def t549 := AffineClosure.negative t547 l547
def t550 := AffineClosure.negative t514 l514
def l550 : Linear 13 := ![-1,1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t551 := AffineClosure.positive t550 l550
def l551 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,1,-1,1,1]
def t552 := AffineClosure.positive t551 l551
def t553 := AffineClosure.negative t551 l551
def t554 := AffineClosure.negative t550 l550
def l554 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t555 := AffineClosure.positive t554 l554
def l555 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,1]
def t556 := AffineClosure.positive t555 l555
def t557 := AffineClosure.negative t555 l555
def l557 : Linear 13 := ![1,-1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t558 := AffineClosure.positive t557 l557
def l558 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,1,-1]
def t559 := AffineClosure.positive t558 l558
def l559 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t560 := AffineClosure.positive t559 l559
def t561 := AffineClosure.negative t559 l559
def t562 := AffineClosure.negative t558 l558
def t563 := AffineClosure.negative t557 l557
def t564 := AffineClosure.negative t554 l554
end W113Vega13.C08

namespace W113Vega13.C08.N503
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t503.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2626b,0x1101001210001,[.raw 2 0x177ddfd 10 0x130020b020606012702]⟩,⟨2,0x4dcd4,0x1101021010011,[.raw 2 0x177ddf5 8 0x131020b04012f02]⟩,⟨2,93244,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13102012f020b04]⟩,⟨2,0x21508,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x1300206040532052f052d0a22041e021d021802100f11]⟩,⟨2,8362,0x1001011020001,[.raw 2 0x1f75ffd 23 0x1330205320530052d05270420021d021802100a010a13]⟩,⟨2,5957,0x1101001011012,[.raw 2 0x177dd77 11 0x13202192f012b012a1907]⟩,⟨2,28201,0x1001011020011,[.raw 2 0x1f75ff5 21 0x1310205320530052f052d0420021d021802100a11]⟩,⟨2,14196,0x1001000210001,[.raw 2 0x1f7fdfd 25 0x130021932032a022902280326282101b41e281a0a1403a913]⟩,⟨2,0x35f94,0x110010000112,[.raw 2 0x35f7fd7 21 0x12d0205300a2e0a24021f021d0217021402110f11]⟩,⟨2,17565,0x110010001112,[.raw 2 0x35f7f57 31 0x132012f012d0605330f30052f052e1424021d021b02140213021114061417]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t503.length) := [(14748,0,0),(29257,0,1),(28844,0,2),(28964,0,3),(28733,0,4),(28636,0,5),(28492,0,6),(29120,0,7),(28684,0,8),(28520,0,9),(29113,0,10),(28873,0,11),(29220,0,12),(14863,1,1),(29139,1,2),(28832,1,3),(28411,1,4),(29578,1,5),(29281,1,6),(29135,1,7),(27997,1,8),(29506,1,9),(28938,1,10),(28438,1,11),(28197,1,12),(0x179b3f,1,14),(0x500a6,1,17),(0xcd6a4,1,37),(14575,2,2),(28873,2,3),(28835,2,4),(29448,2,5),(29395,2,6),(28967,2,7),(28626,2,8),(29493,2,9),(28816,2,10),(28755,2,11),(28495,2,12),(0x14815e,2,50),(14429,3,3),(29115,3,4),(28811,3,5),(28925,3,6),(28886,3,7),(29194,3,8),(28951,3,9),(29002,3,10),(29071,3,11),(0x124acc,3,12),(0x10b234,3,36),(14729,4,4),(28448,4,5),(28795,4,6),(28775,4,7),(29620,4,8),(28585,4,9),(28970,4,10),(29368,4,11),(29461,4,12),(0x25aebe,4,50),(15039,5,5),(30019,5,6),(29031,5,7),(28081,5,8),(30176,5,9),(28688,5,10),(28513,5,11),(27816,5,12),(15078,6,6),(28889,6,7),(28222,6,8),(30172,6,9),(28593,6,10),(28585,6,11),(27831,6,12),(0x1b9b6a,6,29),(0x76eba,6,35),(0xcfd9d,6,45),(14509,7,7),(28822,7,8),(28935,7,9),(29014,7,10),(28883,7,11),(28918,7,12),(15077,8,8),(28043,8,9),(29088,8,10),(29541,8,11),(30059,8,12),(0x309ec5,8,48),(0x41a07,8,50),(15131,9,9),(28638,9,10),(28443,9,11),(27693,9,12),(0x271162,9,51),(14543,10,10),(28982,10,11),(29242,10,12),(0x205b21,10,48),(14630,11,11),(29461,11,12),(0x2d2289,11,44),(15140,12,12),(0x55686,12,24),(13611,14,29),(17119,14,43),(0x1f1b3,14,45),(0x4325a,14,49),(0x21ab5,15,29),(0x650cf,15,48),(0x19a73,15,50),(0x4b3ae,16,48),(69403,17,29),(0x130d14,17,35),(55671,17,39),(0xdfe1c,17,45),(52215,17,49),(0x18ff5,17,50),(21828,18,32),(0x81ae6,19,50),(0x334a2,20,20),(61939,20,36),(0xf2acb,20,47),(0x34305,20,48),(70226,21,29),(0x1bed8,21,48),(0x548ee,21,51),(89300,23,48),(14457,23,50),(0xe73a4,24,36),(0xccdfe,24,44),(66866,26,29),(0x46e6d,26,51),(34470,27,32),(0x1ea09,27,51),(0x62c6c,28,50),(0x269ef,28,51),(0x19278,29,30),(78347,29,31),(0x6e96c,29,36),(22325,29,42),(21789,29,43),(13423,30,44),(30493,30,50),(0x29a87,30,51),(97478,31,32),(98231,31,35),(0xe54fd,32,45),(0xac69e,32,48),(45713,32,50),(0x30916,32,51),(35667,33,37),(21179,33,38),(0x3551e,33,50),(0x6f544,35,44),(6375,36,38),(31800,37,43),(16902,41,48),(26890,43,48),(24582,43,50),(37664,43,51),(0x1f8099,44,45),(21197,44,47),(0x20e67,46,48),(0x11067c,46,51),(0x8146b,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(645,![6,-24,-15,4,17,-36,-34,-2,34,-39,8,17,40]),(79195,![1,-1,-1,-2,0,2,1,1,-1,-4,-4,4,-3]),(4447,![40,36,-8,-9,-28,-11,-26,14,-26,-18,15,-13,1])]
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
theorem conclusion : AffineWireTree.Solves t503 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N503

namespace W113Vega13.C08.N505
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t505
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t505.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x5206c,0x1101021010011,[.raw 2 0x177ddf5 8 0x131020b04012f02]⟩,⟨2,97413,0x1101001210001,[.raw 2 0x177ddfd 10 0x130020b020606012702]⟩,⟨2,4230,0x1001011020011,[.raw 2 0x1f75ff5 11 0x131021933012b01261907]⟩,⟨2,97244,0x1001010210001,[.raw 2 0x1f77dfd 10 0x1300207040133020604]⟩,⟨2,0x1f082,0x1001120111000,[.raw 2 0x1f5f57f 8 0x13402012d020604]⟩,⟨2,0x19450,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f0205330a320530052d14230220041908130211020e020d2317]⟩,⟨2,0x2e237,0x110010000112,[.raw 2 0x35f7fd7 21 0x12d0205300a2e0a24021f021d0217021402110f11]⟩,⟨2,45541,0x110020000111,[.raw 2 0x35fffd5 8 0x12d020134020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t505.length) := [(1892,0,0),(3684,0,1),(3871,0,2),(4137,0,3),(4022,0,4),(4617,0,5),(4155,0,6),(3505,0,7),(4179,0,8),(3892,0,9),(3899,0,10),(4653,0,11),(3542,0,12),(1971,1,1),(3842,1,2),(4315,1,3),(4345,1,4),(4211,1,5),(3861,1,6),(3616,1,7),(4662,1,8),(3882,1,9),(3831,1,10),(4163,1,11),(4015,1,12),(0x1813f1,1,14),(2219,2,2),(4076,2,3),(3975,2,4),(3884,2,5),(3964,2,6),(3846,2,7),(3743,2,8),(4361,2,9),(4353,2,10),(4101,2,11),(4147,2,12),(1722,3,3),(4000,3,4),(3496,3,5),(4429,3,6),(4941,3,7),(3791,3,8),(4188,3,9),(3882,3,10),(3414,3,11),(0x7d9c8,3,12),(0x27966,3,17),(0x26780d,3,36),(0x135457,3,49),(2157,4,4),(3568,4,5),(3565,4,6),(4300,4,7),(4647,4,8),(3559,4,9),(3823,4,10),(3629,4,11),(4613,4,12),(2117,5,5),(4283,5,6),(4409,5,7),(3264,5,8),(3660,5,9),(3743,5,10),(4300,5,11),(3629,5,12),(2080,6,6),(3817,6,7),(3540,6,8),(4590,6,9),(4556,6,10),(3988,6,11),(3658,6,12),(0x160ad4,6,29),(0x4b8dfa,6,45),(0x126602,6,50),(0x1664dd,6,52),(1570,7,7),(4640,7,8),(4505,7,9),(4385,7,10),(4052,7,11),(3808,7,12),(0x60c75,7,29),(0x21710c,7,48),(2472,8,8),(3204,8,9),(3388,8,10),(3286,8,11),(4837,8,12),(0x246543,8,48),(2801,9,9),(5046,9,10),(3102,9,11),(4134,9,12),(0x1243d4,9,44),(0xecf3d,9,49),(2295,10,10),(3558,10,11),(4066,10,12),(2422,11,11),(3657,11,12),(60683,11,29),(0x1b7950,11,50),(2285,12,12),(0x24f990,12,47),(8523,13,17),(0x9ddb9,13,48),(0x6d7fb,13,50),(0x2014a,14,32),(0xb8d01,14,49),(0x492f7,14,50),(0x3f26e,15,48),(0x30577,17,29),(0x1288e7,17,35),(0x5c608,17,49),(0x4aea3,17,50),(0x35da4,17,52),(43281,18,29),(0x29bb8,18,49),(0x2653d,20,48),(0x1b9f1,23,48),(0x380b7,24,44),(49261,25,48),(0x47ac8,25,50),(0x1c803,27,32),(5372,27,35),(0xa7d27,29,36),(7245,29,38),(14152,29,43),(0x568d9,29,45),(0x21d59,29,47),(0x590e3,30,50),(37321,31,32),(0x36596,31,35),(0x69415,31,45),(0x3767c,32,36),(35632,32,37),(0x5fa06,32,50),(16684,33,38),(0x2f13f,33,48),(0x66b68,33,52),(0x36fe4,36,48),(0x342ac0,36,50),(0x1eddc,37,39),(36869,37,43),(28379,37,47),(0x5859f,37,49),(4174,38,44),(52128,43,48),(0x1c3de,43,50),(0x1267bd,44,45),(0x1abff1,44,47),(0x10e916,44,52),(0x770b8,45,50),(0x504c5,46,49),(0x7ef55,46,52),(0x17c012,47,52),(0x2df6c,48,49),(0x7b1fa,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(7375,![0,4,0,-3,-2,3,-2,-1,0,-1,-4,4,-1]),(464,![19,-3,-23,6,-40,30,37,24,-40,27,7,-10,-38]),(40135,![1,-4,3,-2,1,-1,1,0,-4,-3,0,3,-1]),(995,![14,-40,27,-21,14,-15,14,0,-35,-28,-4,33,-13]),(92674,![4,2,1,0,-3,-2,-4,-1,-3,-1,4,0,1]),(1411,![6,7,-4,-9,8,7,-15,-9,13,-40,-26,23,-1]),(396,![7,-8,22,-14,-19,11,0,-15,-40,2,10,33,-13]),(585,![15,12,-2,-35,-5,-13,21,40,-19,-9,-16,-11,2]),(328,![26,3,-34,-21,-14,29,26,15,-15,-32,-27,21,-40]),(1439,![3,3,-32,25,-2,3,15,24,19,15,1,-40,-3]),(5538,![0,2,-2,2,-1,2,-4,-2,3,-3,-1,1,1]),(404,![37,26,8,-4,-34,-18,-22,26,-40,-8,17,-19,16])]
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
theorem conclusion : AffineWireTree.Solves t505 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N505

namespace W113Vega13.C08.N506
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t506
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t506.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x46722,0x1121001010011,[.raw 2 0x177ddf5 21 0x534053205300220021d0214040d0a0c0f11012f02]⟩,⟨2,32617,0x1101021010011,[.raw 2 0x177ddf5 8 0x131020b04012f02]⟩,⟨2,67664,0x10110201100,[.raw 2 0x3dd7f5f 27 0x12f020a3405330f320530052d3c23021a041914130611080d5017]⟩,⟨2,43335,0x20110101100,[.raw 2 0x3fd775f 21 0x12f020534053205300220021d0214040d0a0c0f11]⟩,⟨2,72294,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020130020b020606]⟩,⟨2,0x23ba5,0x1001010111002,[.raw 2 0x1f7757f 27 0x1320130012f0207080f3405301424021f021d021b021402111411]⟩,⟨2,19138,0x1101001210001,[.raw 2 0x177ddfd 10 0x130020b020606012702]⟩,⟨2,38827,0x110110201110,[.raw 2 0x35d7f57 23 0x532052f052d0a22041e021d021802100f110130020604]⟩,⟨2,30984,0x1001110111200,[.raw 2 0x1f5757f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013402]⟩,⟨2,0x3451d,0x110010000112,[.raw 2 0x35f7fd7 21 0x12d0205300a2e0a24021f021d0217021402110f11]⟩,⟨2,8352,0x10011000211,[.raw 2 0x3df5ff5 25 0x1340131012f0605320530052f052d021d0218041102100a11]⟩,⟨2,37600,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13102012f020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t506.length) := [(19071,0,0),(37911,0,1),(37458,0,2),(38624,0,3),(37440,0,4),(37925,0,5),(37590,0,6),(37963,0,7),(38125,0,8),(37514,0,9),(38156,0,10),(37584,0,11),(37611,0,12),(19208,1,1),(37797,1,2),(37979,1,3),(37257,1,4),(37952,1,5),(37741,1,6),(38094,1,7),(37658,1,8),(37977,1,9),(37775,1,10),(37591,1,11),(37950,1,12),(19317,2,2),(37461,2,3),(38116,2,4),(37921,2,5),(37681,2,6),(37283,2,7),(37594,2,8),(37907,2,9),(37416,2,10),(38648,2,11),(38045,2,12),(19277,3,3),(37820,3,4),(37972,3,5),(37357,3,6),(37418,3,7),(38034,3,8),(37547,3,9),(37858,3,10),(37662,3,11),(37170,3,12),(0x191447,3,37),(0x3508ca,3,47),(0x2d31b9,3,49),(19223,4,4),(37801,4,5),(38069,4,6),(37541,4,7),(38381,4,8),(37997,4,9),(37734,4,10),(38060,4,11),(37400,4,12),(5841,4,24),(0x6d63c,4,50),(18880,5,5),(37156,5,6),(37274,5,7),(38013,5,8),(37652,5,9),(38205,5,10),(38127,5,11),(38266,5,12),(18942,6,6),(38004,6,7),(38216,6,8),(37978,6,9),(38454,6,10),(37552,6,11),(38788,6,12),(19448,7,7),(37487,7,8),(37620,7,9),(38607,7,10),(37217,7,11),(39170,7,12),(19214,8,8),(38273,8,9),(37385,8,10),(37513,8,11),(36484,8,12),(19200,9,9),(37941,9,10),(37599,9,11),(37775,9,12),(0x917ed,9,13),(0x7180c,9,16),(0x2abbf,9,32),(0x1d01d3,9,49),(18788,10,10),(37446,10,11),(37401,10,12),(0x25ea1,10,24),(19351,11,11),(37843,11,12),(0x7b102,11,52),(19103,12,12),(0x268d03,12,45),(0x12c442,12,48),(0x3ba0d,13,24),(30982,13,27),(0x1c1a1,13,48),(0x39cdc,13,50),(0x29f21,14,29),(0x1a5028,14,49),(0xbf236,14,51),(44205,15,24),(0x84b22,15,50),(0x2d0d5,17,24),(33090,17,29),(98685,18,48),(38504,20,20),(51300,20,44),(0x2099c,21,50),(13457,24,38),(0x2f443,24,44),(0x3eabd,24,45),(0xd66ca,24,48),(0x43bc1,24,51),(0xa8ddf,24,52),(33488,26,50),(75280,27,29),(26856,27,32),(0x33e26,27,48),(0x188f4,27,51),(0x3e139,28,50),(6257,29,31),(0xf9fae,29,36),(11824,29,38),(992,29,40),(0x5f144,29,48),(78064,29,50),(0x9d4f8,29,52),(83,31,38),(0x1ff22,31,48),(56844,32,37),(19442,32,40),(0x2fc07,33,50),(89828,35,37),(0x1765d4,36,45),(0x1614e6,37,47),(59,38,38),(1916,38,43),(40037,38,45),(0x186a1,38,52),(8775,40,47),(27811,40,48),(37190,40,49),(31293,41,48),(7764,41,50),(7562,43,48),(32091,43,50),(0x1b01b,44,45),(0x34593,45,46),(0x25fce7,45,47),(0x6b8c7,45,48),(0x388a32,45,52),(0x18ed65,47,47),(0x14ed47,47,49),(0xe1735,48,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1312,![4,-3,2,0,-3,27,31,22,-25,6,-33,-1,-40]),(182,![14,-34,-3,-4,30,-19,11,11,1,-40,-4,8,0]),(418,![32,6,-40,27,-6,-5,-3,11,18,-2,14,-36,-21]),(9,![3,-5,12,15,14,6,-16,-40,22,1,-12,13,-35]),(1012,![25,9,4,27,-28,23,-35,-2,-37,-40,0,22,8])]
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
theorem conclusion : AffineWireTree.Solves t506 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N506

namespace W113Vega13.C08.N509
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t509
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t509.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x39516,0x1021011000011,[.raw 2 0x1f75ff5 19 0x133020530052d0420021d021802100a030a0f]⟩,⟨2,97848,0x1101021010011,[.raw 2 0x177ddf5 8 0x131020b04012f02]⟩,⟨2,0x1ad25,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13102012f020b04]⟩,⟨2,56891,0x1101001210001,[.raw 2 0x177ddfd 10 0x130020b020606012702]⟩,⟨2,50957,0x1001011020011,[.raw 2 0x1f75ff5 19 0x131020530052d0420021d021802100a030a0f]⟩,⟨2,70260,0x1000100111102,[.raw 2 0x1fdf55f 23 0xf30052f052c14240221021f021a04110a030f13013402]⟩,⟨2,34822,0x1001000111002,[.raw 2 0x1f7f57f 31 0x1300203044b314b2d022b052a022601962414210a201e1f141e1e1b029317]⟩,⟨2,0x27828,0x110010000112,[.raw 2 0x35f7fd7 21 0x12d0205300a2e0a24021f021d0217021402110f11]⟩,⟨2,0x2264f,0x110010001112,[.raw 2 0x35f7f57 29 0x12d0203040a330f3205310f30192e2824041d041b0218041306112817]⟩,⟨2,41877,0x1000100110102,[.raw 2 0x1fdf5df 27 0x14322830192c012b05272824081f021312111e012d150134020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t509.length) := [(8597,0,0),(16382,0,1),(16342,0,2),(16467,0,3),(16004,0,4),(16150,0,5),(16117,0,6),(16468,0,7),(15630,0,8),(15820,0,9),(17014,0,10),(16383,0,11),(16388,0,12),(8233,1,1),(16435,1,2),(16390,1,3),(16365,1,4),(16428,1,5),(16458,1,6),(16427,1,7),(16454,1,8),(16449,1,9),(16471,1,10),(16474,1,11),(16440,1,12),(0x6fcff,1,16),(0x4b5b8,1,17),(0x89143,1,18),(16144,1,20),(0x49f48,1,21),(0x45b03,1,22),(0x268eb,1,23),(0x116874,1,37),(10633,1,40),(59785,1,42),(0x163d96,1,44),(8071,2,2),(16392,2,3),(16047,2,4),(16228,2,5),(15914,2,6),(16743,2,7),(16943,2,8),(17093,2,9),(16581,2,10),(16301,2,11),(16642,2,12),(8220,3,3),(16473,3,4),(16446,3,5),(16381,3,6),(16385,3,7),(16381,3,8),(16392,3,9),(16397,3,10),(16377,3,11),(16402,3,12),(0x10d8ff,3,15),(0x9a176,3,28),(0x21cba,3,30),(58723,3,38),(714,3,41),(21490,3,43),(0x30e661,3,49),(7993,4,4),(16333,4,5),(15728,4,6),(17003,4,7),(17674,4,8),(17536,4,9),(16341,4,10),(16194,4,11),(16809,4,12),(8279,5,5),(16414,5,6),(16562,5,7),(16883,5,8),(16815,5,9),(16326,5,10),(16204,5,11),(16407,5,12),(7997,6,6),(16902,6,7),(17421,6,8),(17465,6,9),(16627,6,10),(16120,6,11),(16640,6,12),(0x1d1618,6,29),(0x1070a8,6,48),(8019,7,7),(15943,7,8),(15815,7,9),(16170,7,10),(16608,7,11),(16204,7,12),(8298,8,8),(16189,8,9),(15356,8,10),(16789,8,11),(16242,8,12),(0x15253d,8,48),(8077,9,9),(15575,9,10),(16792,9,11),(16231,9,12),(0x1d0a76,9,49),(8431,10,10),(16499,10,11),(16168,10,12),(8283,11,11),(16630,11,12),(0x225d7,11,29),(8204,12,12),(0xcb623,12,48),(61450,13,24),(0x18fa1,13,29),(48339,13,31),(0x3fb99,13,36),(0x82936,13,48),(0x23bc8,13,49),(0x22090,14,49),(0x792d8,15,48),(95208,16,31),(60193,16,33),(0x61170,16,36),(0x83494,16,44),(0xa80e8,17,45),(0x34aca,19,48),(9768,20,44),(0x2bded,23,48),(21351,24,32),(0x1d580,24,35),(0xcfa9a,24,36),(0x505e5,24,39),(7964,24,43),(0xa4f6f,24,44),(73838,24,50),(0x644e1,24,51),(0x28712,29,32),(0x516f4,29,35),(0x16503a,29,36),(0x584e2,29,45),(86926,29,46),(0x6c12a,29,49),(0x592fa,29,52),(0x7d53d,32,36),(0x50807,32,45),(0x26b73,33,45),(0x1c4e2,36,39),(22586,36,43),(0x1bd59,36,45),(0x14ebef,36,48),(0x46b7c,37,48),(0x25423,39,44),(64618,39,47),(24101,41,48),(9048,42,48),(0x16a245,44,45),(0x7be7e,44,49),(0x182867,44,52),(77258,45,49),(92888,47,47),(0x2326d,48,49),(0x36fb2,49,49),(0x7a218,49,51),(0x65084,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(7501,![1,0,2,0,1,-3,-3,0,0,0,-1,4,3]),(363,![6,0,19,0,15,-32,-31,0,-1,1,-10,40,26]),(962,![2,0,-26,0,-40,-11,-38,27,37,40,20,-16,14]),(600,![16,0,-22,0,14,4,-11,15,30,-40,-19,-3,-5]),(1642,![40,0,-7,0,-23,-14,-15,1,-40,-29,33,-4,-5])]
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
theorem conclusion : AffineWireTree.Solves t509 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N509

namespace W113Vega13.C08.N510
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t510.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xd5e70ea036b9ddc,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13402012d0209020606]⟩,⟨2,0x3fd82c4f4593f5c,0x2011011000011,[.raw 2 0x3d75ff5 8 0x133020134020b04]⟩,⟨2,0x8464e8959c21470c,0x2111011000011,[.raw 2 0x3575ff5 8 0x133020b04013402]⟩,⟨2,0xaba8210bb2fec4f4,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x13102012f020b04]⟩,⟨2,0x7c7fd46716b3df78,0x1001011020011,[.raw 2 0x1f75ff5 19 0x131020530052d0420021d021802100a030a0f]⟩,⟨2,0x6242da0c1bf71a24,0x1101021010011,[.raw 2 0x177ddf5 8 0x131020b04012f02]⟩,⟨2,0xecd6d13149565b20,0x1001100111200,[.raw 2 0x1f5f57f 10 0x134020904012d020604]⟩,⟨2,0x8df6800ae6120070,0x1021011000011,[.raw 2 0x1f75ff5 19 0x133020530052d0420021d021802100a030a0f]⟩,⟨2,0xa6b1eec397f09d38,0x10110200110,[.raw 2 0x3dd7fd7 10 0x132020104012e020b04]⟩,⟨2,0x80556ceb2d1ba5ca,0x110010000211,[.raw 2 0x35f7ff5 10 0x12d0201340209020606]⟩,⟨2,0x4ac8970997f6da56,0x110010001112,[.raw 2 0x35f7f57 31 0x12d02030405340a330f3205310f30142e1e24041d041b0217041306112819]⟩,⟨2,0x16cd7501598e3542,0x1001000210001,[.raw 2 0x1f7fdfd 22 0x13002012902260a210a1f421e0a1a0a160a1301a511]⟩,⟨2,0x6417f1ac2612b886,0x1001000110002,[.raw 2 0x1f7f5ff 20 0x13002012902260a214c1f0a1a0a160a1301a50f]⟩,⟨2,0x621aa24c707cb448,0x1001000111002,[.raw 2 0x1f7f57f 31 0x1300203044b314b2d022b052a022601962414210a201e1f141e1e1b029317]⟩,⟨2,0x28c6305c21563a14,0x2000100111100,[.raw 2 0x3fdf55f 8 0x134020133020b04]⟩,⟨2,0x2e00fbe826c5150,0x1001000210011,[.raw 2 0x1f7fdf5 12 0x130020104012f020b020606]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t510.length) := [(0x21faba9b7883dbf60,1,17),(0x1b48793de5e083820,1,21),(0x32d2cbaa9536fd60,1,25),(0xdd21493aebdea30,1,42),(0x60b2b6cbfd7439f64,3,15),(0x24521d6879ce43b4,3,38),(0x3365a501ddc0f75c,3,40),(0x3b60341ac71babf0,3,41),(0x6fbc1ca68f826b70,3,42),(0xea87b8a5d4c51b24,3,43),(0x29bb71a49c3e11730,9,25),(0x4456bcdce0d37920,13,16),(0x821497f197a191b0,13,24),(0x14864d6493cb1cdd0,13,44),(0xfb544d3fd7aa1a90,13,49),(0xee8425c7f0aceb84,13,51),(0xdee5ddc64c4f028,14,14),(0xb7617bcbb5f750e2,15,48),(0x70ef4cff17683120,16,16),(0x28317825784baa40,16,24),(0x64837a21d3f6890,16,43),(0x1630a9af7a4433208,16,45),(0x6f32afbfaf3dee90,16,47),(0x9533e1fe6809199e,16,52),(0xa11134a3546a5e58,17,17),(0x72cc50538040f7f0,17,25),(0x2d3b7ca9ad9e561f0,17,35),(0x7a3d62c816d3403e,17,45),(0x1a2a8b494b82b1012,18,45),(0x8494daccdcd9a42a,18,48),(0x3904c68d4a5e14c0,20,20),(0xf79abf8f1c8dc8d8,20,39),(0xd7c69c6988c50bfc,20,51),(0xffff6d6aea235c4a,22,49),(0xcc46476f6eff2930,24,24),(0x6ce2dc3221279be0,24,44),(0x11fef6cdea4e7fe32,24,48),(0x1a20f7681e881ebf4,24,51),(0x2cf8a9895f69c7c56,24,52),(0x27a3c887d5ebd200,25,25),(0x8c7be8472608932e,25,51),(0x108852235b7012a6e,26,48),(0xaef3759adc20c2a6,26,49),(0x118888bdf08e3bb3c,26,51),(0x125cab5475b8bcd8,27,51),(0xf0e1acbe8430a30,29,29),(0xb671ec0e839248b0,29,32),(0x688bdae8cc428310,29,33),(0x2bbb7044738a606a0,29,36),(0x298b6adde815fe98,29,38),(0x59839b04a6b0118,29,41),(0x1f2c37ef5253edf8,29,42),(0x89f8f153c185a10,29,43),(0x396a125eccc3eb8a8,29,49),(0x5cd6046b398531b8,29,50),(0x7751e3564ae22a96,29,52),(0x1e0a9d7b9c2b24faa,30,51),(0x157e1c15bca27bd8,31,48),(0x46350b39d5233f08,33,45),(0x2b2a0fb4d4026d70,36,43),(0x44daa7bae0dc1b0f,38,48),(0x118b0dccb0b10cde,38,51),(0x30779cbe8964b874,40,45),(0xa168db44e42426b,40,48),(0x1663498a94b78e8c,40,52),(0x71b50d16cc593ac3,41,48),(0x3e8483c13d7650bc,42,45),(0x137a75165cbdfcc0,42,48),(0x13dbe7bd8f062975,43,48),(0xeeeb9f29f1b7652,43,52),(0x6fba6a5080f6e2b6a,44,45),(0x3047d1443541f123f,45,52),(0x27276017dbf86f55,47,47),(0x32ef107e6c1b559,49,49),(0x3213088ccdd7fb93f,50,50)]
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
theorem conclusion : AffineWireTree.Solves t510 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N510

namespace W113Vega13.C08.N512
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t512.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,47480,0x1101001210001,[.raw 2 0x177ddfd 10 0x130020b020606012702]⟩,⟨2,83744,0x1000110120100,[.raw 2 0x1fd77df 14 0x13301320131020c080134020104]⟩,⟨2,24927,0x1101001211001,[.raw 2 0x177dd7d 10 0x12e020b040132020104]⟩,⟨2,812,0x1101000211001,[.raw 2 0x177fd7d 14 0x130020b02030601320206020106]⟩,⟨2,0x22bb5,0x1101021010011,[.raw 2 0x177ddf5 8 0x131020b04012f02]⟩,⟨2,49030,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020130020b020606]⟩,⟨2,86602,0x1020110100100,[.raw 2 0x1fd77df 10 0x132020c040134020104]⟩,⟨2,51805,0x1011011000211,[.raw 2 0x1d75ff5 10 0x12c0209020606013302]⟩,⟨2,0x192ae,0x1011011020011,[.raw 2 0x1d75ff5 21 0xa31052f052e052c0220021d0214040d0f11013302]⟩,⟨2,60222,0x1001000110002,[.raw 2 0x1f7f5ff 20 0x13002012902260a214c1f0a1a0a160a1301a50f]⟩,⟨2,28761,0x1001101111002,[.raw 2 0x1f5d57f 21 0x5300a2e0a24021f021d0217021402110f11012d02]⟩,⟨2,36417,0x1001100111002,[.raw 2 0x1f5f57f 23 0xf300a24021f021d02180214021214030f11012d020604]⟩,⟨2,9608,0x1001021010011,[.raw 2 0x1f7ddf5 15 0x131020133012f012d01250203020b]⟩,⟨2,25875,0x1010011000211,[.raw 2 0x1df5ff5 10 0x12c0206040133020904]⟩,⟨2,46107,0x100100111200,[.raw 2 0x37df57f 10 0x13302012c0209020606]⟩,⟨2,2014,0x101100111200,[.raw 2 0x375f57f 10 0x133020904012c020604]⟩,⟨2,0x1b751,0x110010000112,[.raw 2 0x35f7fd7 21 0x12d0205300a2e0a24021f021d0217021402110f11]⟩,⟨2,59432,0x110010001112,[.raw 2 0x35f7f57 29 0x12d020304053205310f30052e1424021d021b02140212021114061417]⟩,⟨2,29351,0x1001011020011,[.raw 2 0x1f75ff5 28 0x13102193437331930192d012b20200c1d021614140a100c0f018717]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t512.length) := [(15000,0,0),(30227,0,1),(30177,0,2),(29908,0,3),(29816,0,4),(30149,0,5),(30172,0,6),(29943,0,7),(30109,0,8),(30075,0,9),(29972,0,10),(30075,0,11),(29960,0,12),(14563,1,1),(29822,1,2),(30239,1,3),(30208,1,4),(29708,1,5),(30077,1,6),(30624,1,7),(29728,1,8),(29972,1,9),(30507,1,10),(29848,1,11),(78707,1,12),(0xc977c,1,14),(0x64967,1,24),(0x4e896,1,29),(0x21ad5,1,36),(0xf352b,1,37),(14786,2,2),(30713,2,3),(30652,2,4),(29504,2,5),(29431,2,6),(30314,2,7),(30074,2,8),(29620,2,9),(30373,2,10),(29835,2,11),(30054,2,12),(0x18ea0,2,37),(0x684cbf,3,3),(29109,3,4),(30709,3,5),(30832,3,6),(29805,3,7),(29809,3,8),(30593,3,9),(29600,3,10),(30278,3,11),(0x3bdc0b,3,12),(0xc748c,3,37),(0x2d98e2,3,44),(14583,4,4),(30726,4,5),(30834,4,6),(29794,4,7),(29871,4,8),(30591,4,9),(29644,4,10),(30241,4,11),(29973,4,12),(14714,5,5),(29413,5,6),(30394,5,7),(30050,5,8),(29598,5,9),(30469,5,10),(29835,5,11),(30046,5,12),(14630,6,6),(30137,6,7),(30237,6,8),(0x17214b,6,9),(30346,6,10),(29829,6,11),(30212,6,12),(0xf3f41,6,29),(0x1a59ce,6,45),(17656,6,50),(14779,7,7),(30248,7,8),(30118,7,9),(29621,7,10),(30209,7,11),(30300,7,12),(14892,8,8),(30170,8,9),(30127,8,10),(30018,8,11),(29829,8,12),(14878,9,9),(30247,9,10),(29920,9,11),(30121,9,12),(14797,10,10),(30271,10,11),(30194,10,12),(14926,11,11),(29972,11,12),(5036,11,52),(14933,12,12),(0x1ae20e,12,45),(0x41e7e,12,48),(0x112b50,12,49),(0x35950b,12,51),(70934,13,48),(0x5237b,13,49),(8496,14,17),(0x219b6,14,48),(0x1d511,14,49),(0x6a977,15,48),(7191,16,48),(61710,17,35),(0x388b3,17,45),(0x2620f,18,48),(29190,18,49),(45633,19,29),(96300,19,48),(91770,20,20),(0x39f13,20,44),(0x2de32,20,47),(0x26d4a,20,48),(0x344ae,20,49),(0x6eb23,20,50),(0x4ce81,21,49),(0x4877a,22,49),(0x3da9b,23,48),(96148,23,49),(25082,24,48),(32510,25,29),(58411,25,44),(19015,29,29),(17267,29,30),(0x19391,29,31),(0x3b83f,29,36),(41643,29,45),(0x63556,29,52),(90438,30,52),(7904,31,38),(40877,31,52),(0xd0f23,36,48),(12356,37,39),(0xd1fac,37,44),(0x7de94,37,46),(0x2ea0e,37,48),(0x2a8a1,37,51),(3368,40,49),(0x218921,44,45),(0x522ce,44,47),(0x4ea4d,45,52),(0x2b939,46,49),(91360,48,48),(86786,50,50),(50081,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(385,![8,-16,-30,40,39,-34,-34,17,3,-23,23,-13,-1]),(95170,![1,2,-4,1,-3,2,1,0,2,1,3,-4,0]),(916,![2,-40,2,-9,-9,0,16,25,-20,9,15,-7,-21])]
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
theorem conclusion : AffineWireTree.Solves t512 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N512

namespace W113Vega13.C08.N513
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t513
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t513.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x3cfba,0x1101021010011,[.raw 2 0x177ddf5 8 0x131020b04012f02]⟩,⟨2,67121,0x1011011000211,[.raw 2 0x1d75ff5 10 0x12c0209020606013302]⟩,⟨2,88041,0x1011011020011,[.raw 2 0x1d75ff5 21 0xa31052f052e052c0220021d0214040d0f11013302]⟩,⟨2,67848,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12c0209040133020604]⟩,⟨2,1469,0x100100121100,[.raw 2 0x37df75f 21 0x133020a31052f052e052c0220021d0214040d0f11]⟩,⟨2,0x1ff9b,0x100100111200,[.raw 2 0x37df57f 10 0x13302012c0209020606]⟩,⟨2,10813,0x10110200110,[.raw 2 0x3dd7fd7 10 0x132020104012e020b04]⟩,⟨2,12660,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020130020b0206020108]⟩,⟨2,0x1c4e8,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020130020b020606]⟩,⟨2,8784,0x1001000111002,[.raw 2 0x1f7f57f 21 0x1300203041934012b01290a20141f0a1b0a0e4b0f]⟩,⟨2,3390,0x10120100100,[.raw 2 0x3ddf7df 10 0x132020131020b020306]⟩,⟨2,24390,0x1001101111002,[.raw 2 0x1f5d57f 21 0x5300a2e0a24021f021d0217021402110f11012d02]⟩,⟨2,9498,0x10111200110,[.raw 2 0x3dd5fd7 14 0x13202060201060130020b020306]⟩,⟨2,1317,0x1001011021011,[.raw 2 0x1f75f75 33 0x13102030414341433053223301e2d052c012612200e1d04140210020f020d3c1b]⟩,⟨2,1736,0x1010011000211,[.raw 2 0x1df5ff5 10 0x12c0206040133020904]⟩,⟨2,8634,0x1001021010011,[.raw 2 0x1f7ddf5 15 0x131020133012f012d01250203020b]⟩,⟨2,2702,0x1001021011011,[.raw 2 0x1f7dd75 15 0x13102030401330132012d01250209]⟩,⟨2,6047,0x110111000112,[.raw 2 0x35d5fd7 21 0x1934012b01290a20141f0a1b0a0e4b0f0130020304]⟩,⟨2,26803,0x110010000112,[.raw 2 0x35f7fd7 21 0x12d0205300a2e0a24021f021d0217021402110f11]⟩,⟨2,62466,0x110010001112,[.raw 2 0x35f7f57 25 0x12d0203040534053205300a2e0a24041d02170211020e0f13]⟩,⟨2,20749,0x1001100110002,[.raw 2 0x1f5f5ff 29 0x53405321930052c0a24021f061d0418021406121e15012d0206020306]⟩,⟨2,78832,0x1001100111002,[.raw 2 0x1f5f57f 23 0xf300a24021f021d02180214021214030f11012d020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t513.length) := [(1245,0,0),(2473,0,1),(2808,0,2),(2638,0,3),(2653,0,4),(2556,0,5),(2467,0,6),(2669,0,7),(2202,0,8),(2581,0,9),(2555,0,10),(2781,0,11),(2643,0,12),(1170,1,1),(2511,1,2),(2548,1,3),(3032,1,4),(2509,1,5),(2548,1,6),(2574,1,7),(2661,1,8),(2146,1,9),(2332,1,10),(2766,1,11),(2750,1,12),(1197,2,2),(2523,2,3),(2518,2,4),(2565,2,5),(2620,2,6),(2624,2,7),(2505,2,8),(2526,2,9),(2757,2,10),(2473,2,11),(2520,2,12),(1301,3,3),(2665,3,4),(2550,3,5),(2609,3,6),(2526,3,7),(2601,3,8),(2569,3,9),(2569,3,10),(2586,3,11),(2539,3,12),(0x1ce70c,3,15),(0x359dc,3,16),(0x7d8cd,3,17),(0xa26e4,3,18),(0x5f151,3,23),(0x7848c,3,31),(30102,3,42),(0x53dc66,3,44),(623,4,4),(3231,4,5),(2742,4,6),(2638,4,7),(2870,4,8),(3678,4,9),(3225,4,10),(1615,4,11),(2548,4,12),(1141,5,5),(2518,5,6),(2502,5,7),(2637,5,8),(2046,5,9),(2184,5,10),(2938,5,11),(2620,5,12),(1311,6,6),(2559,6,7),(2693,6,8),(0x5495c,6,9),(2508,6,10),(2716,6,11),(2577,6,12),(0x1f83e7,6,29),(0x153f51,6,45),(1281,7,7),(2481,7,8),(2619,7,9),(2616,7,10),(2660,7,11),(2528,7,12),(1739,8,8),(2341,8,9),(2122,8,10),(2482,8,11),(2789,8,12),(0xda6d7,8,48),(668,9,9),(2086,9,10),(3362,9,11),(2653,9,12),(0x1b754e,9,44),(0x10bc87,9,49),(1162,10,10),(3316,10,11),(2540,10,12),(1029,11,11),(2398,11,12),(0x1cbcda,11,29),(1291,12,12),(0x1a132b,12,45),(0x122d15,12,47),(0x1bcb1d,12,51),(0xc93b4,12,52),(28299,13,29),(42518,13,31),(0x1a0e9,13,48),(0x66df5,13,49),(44109,14,25),(8284,14,29),(0x193ad,14,48),(0xa3e4f,14,49),(0x67379,15,48),(6509,16,48),(80268,17,45),(0x6adce,18,48),(0x83ea4,18,49),(94694,20,31),(0x4d6dc,20,49),(0x1bf4c,20,52),(0x6ce59,24,48),(0x20524,28,49),(0xacf35,29,36),(8253,29,38),(8325,29,43),(0x7a603,29,44),(0x25344,29,45),(0x1c6ca,29,46),(95057,29,49),(0x34803,29,51),(6541,31,38),(0x1f2d61,35,49),(0x1915a0,36,48),(0xbf360,37,44),(0x246f2,37,49),(0xff72f,37,51),(33320,37,52),(5384,38,45),(23248,38,52),(7526,40,48),(0x1ec90b,44,45),(0x5bbde,44,47),(0x22c73,44,48),(0x138c5d,44,52),(21238,45,46),(0x6aff5,46,49),(0x5f7ea,48,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(30329,![0,2,0,0,-4,3,1,-1,-1,3,1,-1,-1]),(1860,![11,6,-14,0,-40,19,8,4,8,20,27,-33,-3]),(0x22d1d,![2,-1,1,0,-1,-1,-1,1,-4,0,2,1,-1]),(839,![1,-13,-9,0,28,-10,2,1,5,-40,-15,12,5]),(816,![2,-9,-22,0,8,-12,-30,26,14,-11,40,-40,-9]),(2101,![2,-11,13,0,22,-10,13,-12,-20,-25,-29,40,4]),(383,![10,-6,9,0,-13,-4,-3,5,-40,17,22,12,-11])]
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
theorem conclusion : AffineWireTree.Solves t513 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N513

namespace W113Vega13.C08.N522
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t522
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t522.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x406010956061a1b0668,0x1000100121100,[.raw 2 0x1fdf75f 23 0x1390219361935192d012b01260a1e141d0a190a0d4b13]⟩,⟨2,0x206734d23f86240e682,0x111011020011,[.raw 2 0x3575ff5 23 0x19361935192d012b01260a1e141d0a190a0d4b13013902]⟩,⟨2,0x31f3c335d240a6439e,0x111211000011,[.raw 2 0x3575ff5 25 0xf3505340a320530052d052c05250a24081d02181415013902]⟩,⟨2,0xd5ccd5e7224a02ceee,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0206040139020904]⟩,⟨2,0xdb992bc1e5d5d4a4f4,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013102]⟩,⟨2,0x25f74870073f23e39e2,0x1021011010011,[.raw 2 0x1f75df5 34 0x1c83802c533322f322e01af2c032b03280a2601961d14191e15140d03f419013102]⟩,⟨2,0x81b943b4767c26afb8,0x1001100111200,[.raw 2 0x1f5f57f 10 0x139020904012d020604]⟩,⟨2,0xd28f76c07f4a1d76ae,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13002070401310206020106]⟩,⟨2,0x5adf04cd79d704abc,0x1101001210001,[.raw 2 0x177ddfd 10 0x130020b020606012702]⟩,⟨2,0xa6436361f142bec1ba,0x1001011210001,[.raw 2 0x1f75dfd 34 0x643501963201af30192d082b022a022809260a20141b78190a0e03a9190131020104]⟩,⟨2,0xb2ef601c5622e253a0,0x1010010000112,[.raw 2 0x1df7fd7 31 0x12c02143514340a330f32143105300a2e012b0620081d021902180a122d1b]⟩,⟨2,0x7123fdc33cfc70c058,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020130020b0206020108]⟩,⟨2,0x334b24e94c7c8dc8fc2,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020130020b020606]⟩,⟨2,0xa8469095c118e86752,0x110010000211,[.raw 2 0x35f7ff5 10 0x12d0201390209020606]⟩,⟨2,0x20e88265bff4a4efcfa,0x110010000112,[.raw 2 0x35f7fd7 28 0x12d02193901963201c82e062b012a0a21461d141746144612039015]⟩,⟨2,0xf41539b0e28787709a,0x1001101111002,[.raw 2 0x1f5d57f 28 0x193901963201c82e062b012a0a21461d141746144612039015012d02]⟩,⟨2,0x93a3d5fc3568598204,0x1001000110002,[.raw 2 0x1f7f5ff 26 0x13002012a012801260f21421f051e0f1a05140513050d01a515]⟩,⟨2,0x12f64a0f56bb85aa38,0x1001000111002,[.raw 2 0x1f7f57f 21 0x13301310130061e321e2d01290a21021d0a1b370d]⟩,⟨2,0x77adeb2789e279b1bc,0x101101210001,[.raw 2 0x375ddfd 40 0x1963501af3402ac3202ac30322d062b0126462001821d0a191e1201c80b02de1901380133013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t522.length) := [(0x8e53ce21f58b72b17e,3,38),(0xcfe36a0d0a1558a404,3,43),(0x3204e791102d4148b24,12,43),(0x9a0c1589bf594f406c,13,20),(0x3d7e07e73fc87880bf8,13,44),(0x2681e14cae35661382e,13,51),(0x192ecb9c4185b2374c8,13,55),(0xcefc66d5be0ae16e48,14,44),(0x2077bd1aefca87628ac,14,45),(0x4531e4c8e04e830fd12,14,55),(0xd0f2ecc0ee1a6f3705c,15,49),(0x133bb73d7a132136d2,15,53),(0x429bd896a70c83b0fd4,16,56),(0x1a4d90077ad4500a6b0,17,17),(0xfbe216b1f56726a454,17,18),(0x657acb6b4640b0efe4,17,57),(0x483e06cdc5abaa4738,18,57),(0x7941ede0b1e9b35e96,19,48),(0x2476710dcec12a352f4,20,24),(0x2836ecadc36b110d12c,20,30),(0x32bc73b2ad8f62b9500,20,45),(0x9f34cd74389b81b372,20,47),(0x8045cc4427ac818b8ea,20,51),(0xa0e2cebf50acdc97f4,20,52),(0x100c58a84efb758a228,20,53),(0x663ff589cbd3b112f90,20,56),(0x10e94f523c392f13e8,21,29),(0x9c0d4a2c374a00115b6,22,51),(0x476509ffd462c2c4658,24,48),(0x1431981643df2f9220c,25,29),(0x2d8ec7bff3021155a6a,26,44),(0x4692ad2e69660b035c2,27,44),(0x24879377d619074515c,28,50),(0x3a548ee66e51bea4768,29,29),(0x34b1bd7925ceebe4564,29,30),(0x98aabd9c159bd43e44,29,31),(0x61371e212fd803d3a8,29,33),(0xa743efef781fdf6d8a,29,38),(0xd37f91a8fd9dd43e06e,29,39),(0x4ba3949bcdfb24ed62,29,43),(0x1d5f13b74dcdb66d86c,29,50),(0x2ed8a0cd69daf8f8946,30,44),(0x146cab71d6a81a6b8be,30,53),(0x4fae14f587c45a57b44,31,48),(0xfa802d893e0d95de04,31,49),(0x5d9007e6069eb57f7f2,31,53),(0xd47cd6eb56aa4372e4,32,36),(0x61cf824707e6d38cfac,32,50),(0x3edeeb32b91e6dfef8,36,38),(0x16177e1f730d3fc51ea,36,43),(0xa5f723f64b7dd10f49,38,44),(0xff05dd6089104e298d,38,48),(0x11b18a57fccff84eb28,38,51),(0x45a383cdccbed6f8dd,38,56),(0x8b5df588eef840b8d,38,57),(0x32a15f977f16c43f0f,40,48),(0x5c629b32a883e1415b,40,51),(0x6d15d37ce9ddf5865c,40,53),(0x1511a1941e19d1610de,41,48),(0x53f27a632d3f119000,41,51),(0x1791b46356ee65a51c0,41,53),(0x2bd460a1aa0e578671,42,52),(0x1539786fdf631bc65c2,43,48),(0x47467809e2d76ac619,43,50),(0xa101243e4d13f5db8c,43,51),(0x8757b680976b030728,43,53),(0x9c78dfc7850d6e311bf,44,45),(0xeeba93ddd033074576,44,52),(0x57f7a6c0e5b15773a1e,46,52),(0x144450da4878f7fd321b,47,47),(0x1ba7ea907f30e26692e,48,50),(0xbae1b1239a89bb57a11,48,52),(0x84f3594d6d858b6db49,50,52)]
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
theorem conclusion : AffineWireTree.Solves t522 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N522

namespace W113Vega13.C08.N523
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t523
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t523.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x33c139bb8729e2d330d44,0x111021000011,[.raw 2 0x357dff5 8 0x139020136022404]⟩,⟨2,0x22e1996adc8161c1a572e,0x121011000011,[.raw 2 0x3775ff5 29 0x1390205380f37193305321e311430052f142c01260a240420081d1e19]⟩,⟨2,0x50b8671f756dcd8c27dae,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013902]⟩,⟨2,0x263eef8573dad23da4c8a,0x1000100111102,[.raw 2 0x1fdf55f 37 0x2de3702de3202de317d3002de2c302b032a501f1e16018c1401aa12018c11089a19013902]⟩,⟨2,0x276832c374852cf12d8a,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013102]⟩,⟨2,0x22c2187be104cdf5ad35a,0x1021011010011,[.raw 2 0x1f75df5 34 0x1c83802c533322f322e01af2c032b03280a2601961d14191e15140d03f419013102]⟩,⟨2,0x132aa160e1925180c942a,0x1001211010011,[.raw 2 0x1f75df5 23 0x5340a330a320530052c0a24061d0218020d0f13013102]⟩,⟨2,0x26ab5313147129cd677be,0x1010010001112,[.raw 2 0x1df7f57 43 0x1330131012c0605d53906a03405d53205ee30202b012a012802ca2002ac1d0a1c1e1b1e1902d4120cf21b]⟩,⟨2,0x5dc96a5ac77697be470f6,0x1001011210001,[.raw 2 0x1f75dfd 32 0x2ac397d3602ac3201af307d2e162b0a2a0528112601dc1907cf150131020104]⟩,⟨2,0x22a6bb201413b388e768c,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020130020b0206020108]⟩,⟨2,0x72e69974393ce5fcb8bf4,0x110010000112,[.raw 2 0x35f7fd7 35 0x12d02193704a63204f12e172b022a0128142101e61d1e1701f01401e6120a1109e219]⟩,⟨2,0x219992356ec8a80db12a,0x1001101111002,[.raw 2 0x1f5d57f 35 0x193704a63204f12e172b022a0128142101e61d1e1701f01401e6120a1109e219012d02]⟩,⟨2,0x2ac4cf474d9d91b633bd8,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020130020b020606]⟩,⟨2,0xaa66f3075c770f89de8,0x101101110002,[.raw 2 0x375d5ff 43 0x5d53906a03405d53205ee30202b012a012802ca2002ac1d0a1c1e1b1e1902d4120cf21b01330131012c06]⟩,⟨2,0x8aeda13d7446caeba3ca,0x101101210001,[.raw 2 0x375ddfd 43 0x5d53906a03405d53205ee30202b012a012802ca2002ac1d0a1c1e1b1e1902d4120cf21b01380133013106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t523.length) := [(0x61fbbf56ea2d95deb8d3a,3,38),(0x1c0d7df612db772ee0606,3,41),(0x2ba7a3dcfd2da40cb8b08,3,43),(0x4ce428daf6adc9bd02f3e,12,43),(0x1abf09f3dbf68098ee9e0,13,49),(0x10346e4edaff51cb9dd872,13,55),(0x1407d44d714ef183d6d68,14,14),(0x1a3638a3a2550b17d73d4,14,45),(0x1703ff00eadc29643bcb2,14,53),(0x1eea10d35af1ced61df36,14,55),(0x16efeeb6cec063b7a5c110,14,57),(0x3fa9d402da61513b2a91c,15,44),(0x4d460213cbd7fdab2bd18,15,48),(0x1b71fad5443a46611908c4,15,49),(0xc8ec68bd64a493610bfe8,16,55),(0x954608a9160915f159c0,16,56),(0x1cd90cb1d7e7a723216b8,17,17),(0x2987a2d04bf990b7dfe06,17,50),(0x26aa90e1a624fc42e0536,17,52),(0x20c6edd6787cbd970fc44,20,24),(0xe97faa2ef42fe3c1a948c,20,36),(0x166b50eacc7e5adea80e8,20,39),(0x19024de23348992b1ebc8,20,44),(0x3b4d607e2b0b3403a8b68,20,45),(0x118ad80f975669fd9a1c20,20,51),(0x6908f2f36779de529c86e,20,52),(0x2fbccb9dee898d84b8030,20,55),(0x634cf2dc2565fc83d3b32,20,56),(0x36f96bea51c025637ab86,21,50),(0xe7a940dc28ab628002f2a,22,51),(0xf8ae62d03e8a36db1da0,23,29),(0x1292962d5ba23f80077a8,24,29),(0xad2778a9f14a921a43604,24,44),(0x132b95c8c112e6f506688,24,47),(0x446808995a62ce835d2b6,24,48),(0xb53e6ee9c5b4b0e67b134,24,55),(0x33e95faf5709510e035d4,25,50),(0x5cdf8308c2b82e0c59844,26,44),(0x2e0d6b9f90bfaf15bea90,26,50),(0x23bc9aa22008f1740eed8,26,55),(0x3f4da2b7d67c086a9d948,28,50),(0x43dcaf9d3411cf65d5ce0,29,29),(0x6a73a3ebf25c528187a74,29,30),(0x1542026f37c2b82860ee8,29,32),(0x1148e16439ee872f48ea4,29,38),(0xb6012933660318bb136e0,29,39),(0x21025f5b7b25a6797236,29,41),(0x14216cd6fc37b7417b194,29,43),(0x8d19dd3abadcc386bcc28,29,50),(0x55d5adf26f5a9cfa726c8,30,44),(0x396ba21f849c6918508d0,30,49),(0xa9a7b709022c867e96830,31,48),(0xd4b88699daa96fd89900,31,49),(0x5bf1679686b21f12a28f4,33,44),(0xbc18f96441886d92fb214,33,55),(0x4ae559d64ab7005ca096,36,38),(0x12039487b46ce4d02f69a,36,40),(0x9a4a5a6f76776a89cbe4,36,43),(0x1e441e6efaa082ceea2e1,38,44),(0x4a7a988ca2244e2d24b4,38,47),(0x17300cbce423b633993ed,38,48),(0xdd2ff51680a676abc988,38,50),(0xd45774cb7daabebaf588,38,51),(0x9b047ff021afea733810,38,56),(0x400bff51ec9f6f37859b,40,48),(0x26886719bbe6b05343a5a,40,51),(0x30124a1a4e146f854fa99,41,48),(0x73efc79b2ece9dcd9adb,41,49),(0xb98754beb6553b02053a,42,51),(0xcd7e8e284b36b59deba,42,55),(0x225342399fa7ba8f528f0,43,48),(0x1c652106a9441a14a9735,43,50),(0x21c83acbb8ca6aa4e9836,43,51),(0x28fe55c525e88587a41638,44,45),(0x2b716e1b248fb3746aeb98,47,47),(0x16295bd3f299744fe96817,48,52),(0xa1e7153b5ec03360c0c0b,50,52)]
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
theorem conclusion : AffineWireTree.Solves t523 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N523

namespace W113Vega13.C08.N525
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t525
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t525.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x342e8,0x1101021010011,[.raw 2 0x177ddf5 6 0x13902012f02]⟩,⟨2,93579,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013102]⟩,⟨2,0x1fe74,0x1201011010011,[.raw 2 0x1f75df5 6 0x13902013102]⟩,⟨2,84529,0x111011001012,[.raw 2 0x3575f77 37 0x1350201823723340191326e3101c83001c82c112b092a01dc241620241d1e18421103cc1b]⟩,⟨2,0x29362,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020130020b0206020108]⟩,⟨2,13971,0x1000211101100,[.raw 2 0x1ff575f 19 0x13202053305310530052d061d021802100a0f]⟩,⟨2,0x1c9ec,0x110010000112,[.raw 2 0x35f7fd7 35 0x12d02193704a63204f12e172b022a0128142101e61d1e1701f01401e6120a1109e219]⟩,⟨2,42718,0x1000100110102,[.raw 2 0x1fdf5df 37 0x1823723340191326e3101c83001c82c112b092a01dc241620241d1e18421103cc1b013502]⟩,⟨2,0x20e69,0x1010010000112,[.raw 2 0x1df7fd7 34 0x12c0204a63803f43403db2e152b012a01dc1e01e61c141a0a1901dc120a110cd917]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t525.length) := [(10219,0,0),(20400,0,1),(20353,0,2),(20652,0,3),(20590,0,4),(20253,0,5),(20316,0,6),(20367,0,7),(20316,0,8),(20316,0,9),(20403,0,10),(20532,0,11),(20544,0,12),(10234,1,1),(20418,1,2),(20233,1,3),(20263,1,4),(20492,1,5),(20496,1,6),(20406,1,7),(20451,1,8),(20451,1,9),(20379,1,10),(20314,1,11),(20317,1,12),(38987,1,24),(0x238ece,1,44),(0x159c69,1,47),(0x36bbbd,1,50),(0x4453c,1,51),(0x1e5231,1,52),(10225,2,2),(20150,2,3),(20225,2,4),(20523,2,5),(20488,2,6),(20443,2,7),(20456,2,8),(20499,2,9),(20373,2,10),(20251,2,11),(20287,2,12),(10792,3,3),(21289,3,4),(19621,3,5),(19759,3,6),(20255,3,7),(19922,3,8),(19891,3,9),(20574,3,10),(21066,3,11),(20975,3,12),(10565,4,4),(19785,4,5),(19982,4,6),(20228,4,7),(20035,4,8),(20029,4,9),(20516,4,10),(20931,4,11),(20811,4,12),(0x6b265,4,44),(0x58a05,4,48),(10447,5,5),(20751,5,6),(20507,5,7),(20700,5,8),(20721,5,9),(20303,5,10),(19954,5,11),(20006,5,12),(10355,6,6),(20469,6,7),(20621,6,8),(20664,6,9),(20314,6,10),(20049,6,11),(20088,6,12),(10230,7,7),(20450,7,8),(20444,7,9),(20382,7,10),(20305,7,11),(20335,7,12),(10297,8,8),(20602,8,9),(20320,8,10),(20136,8,11),(20156,8,12),(10298,9,9),(20362,9,10),(20117,9,11),(20117,9,12),(10211,10,10),(20502,10,11),(20496,10,12),(10409,11,11),(20719,11,12),(10318,12,12),(24144,12,43),(0x3bca79,12,45),(0x32c06f,12,55),(0x69f15,13,44),(0x2573e,13,48),(0xd53c7,13,56),(0x2c54b,14,24),(0x2c8f0,14,25),(0x2b696,14,51),(0x40122,15,48),(14496,16,51),(0x21ff9,17,25),(0x348e2,17,29),(6837,17,43),(14063,17,48),(63234,17,51),(0x255ac,19,29),(0x26368,19,48),(0x6d1a3,19,51),(23636,20,24),(57986,20,52),(0x24a3a,20,55),(0x1f726,21,29),(0x45e74,24,44),(0xd3abf,24,48),(0x761e6,24,50),(0x1b500,25,29),(0x4ef4c,25,44),(0xb1e30,25,48),(21275,25,49),(0x7f3dd,25,53),(49762,25,56),(651,26,51),(0x80618,27,44),(62604,29,29),(63428,29,32),(67555,29,33),(21176,29,44),(0x5a458,29,45),(0x40496,29,50),(0x1c3ad,29,52),(65284,29,55),(0x42726,30,48),(0x20ffb,32,44),(0x283c0,32,56),(0x867f6,35,51),(0x7df6c,36,46),(0x2c0910,36,48),(0x253ad,36,49),(0x339bc,36,53),(0x1e345,36,56),(0x78683,37,55),(17556,38,55),(0x96ef1,39,44),(0x3ad3c,39,50),(3829,43,49),(0xb2799,44,44),(0x1c059,44,45),(0xd359d,44,54),(0x19562,45,46),(0x136a09,45,49),(85927,45,50),(0x2f54e,48,51),(0x1def7,48,55),(28062,48,57),(0x3b4c1,50,52),(0x3c72e,51,52),(0xbf330,51,53),(0x68b19,51,57),(0x2c894,53,55),(0xfc1ed,55,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(78440,![3,2,-4,1,-3,2,-1,0,2,-2,-2,1,0]),(0x42cc9,![0,2,2,-3,1,1,2,-2,-2,-2,-3,4,1]),(681,![8,-5,-8,40,30,-26,-20,-5,-16,-17,6,23,19])]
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
theorem conclusion : AffineWireTree.Solves t525 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N525

namespace W113Vega13.C08.N526
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t526.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x200cf7579bd3b943be6b2,0x1021011010011,[.raw 2 0x1f75df5 36 0x2933902c53302c52c022b02280f26282101821d0196191415281401960d05ee19013102]⟩,⟨2,0xa8371ada0e9285a5d3cc,0x1121011010001,[.raw 2 0x1775dfd 28 0x1939193819321930192d042b04280526280e460d01fa150139020104]⟩,⟨2,0x1737a0f1dd75b734367ac,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020130020b0206020108]⟩,⟨2,0x78faae3709eb065b6aae,0x110110201110,[.raw 2 0x35d7f57 29 0x193519340531012b19270820041e021d021a1410020f55170130020604]⟩,⟨2,0x2a35f673d4d85b734c04,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020130020b020606]⟩,⟨2,0xd8c9553de12e8124647e,0x10100201100,[.raw 2 0x3ddff5f 32 0x139023c347d2d012b3c23321e1a1a62190e134a1224110a100e0f560d02f21b]⟩,⟨2,0x98ac3b0ae165ca08ee30,0x1020100101100,[.raw 2 0x1fdf75f 25 0x139020c0419361935192d012b01260a1e141d0a190a0d4b13]⟩,⟨2,0x1aa384c50adb4ee1a32,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013102]⟩,⟨2,0xfd481405e5a1b7a6f682,0x20100101110,[.raw 2 0x3fdf757 28 0x1390201041939193819321930192d042b04280526280e460d01fa15]⟩,⟨2,0xe6d16152dde3e77325ce,0x1001011210001,[.raw 2 0x1f75dfd 32 0x193919384b3564326430192d072b032a0128082664190a0e02c5190131020104]⟩,⟨2,0xd5784ae2b1f86e8bd4d8,0x110011000211,[.raw 2 0x35f5ff5 27 0x12d02060405390538053705360530052c021d0218021404111415]⟩,⟨2,0x149abd08807164d51eb22,0x1110010000112,[.raw 2 0x15f7fd7 31 0x12c020b0441393c380521011e071c031b041a1c1906170214011303115519]⟩,⟨2,0x775b181bb5f625cdbd9c,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13002070401310206020106]⟩,⟨2,0x21a5b35857b08d9e4351a,0x1001100111200,[.raw 2 0x1f5f57f 27 0x5390538053705360530052c021d0218021404111415012d020604]⟩,⟨2,0x96538c65a12b6a92ddc2,0x110010000112,[.raw 2 0x35f7fd7 34 0x12d021939193701963201e12e192c062b012a0a21501d2817461450120a1103db1b]⟩,⟨2,0x43ce6c7ff521378f975a,0x101101111200,[.raw 2 0x375d57f 31 0xf390f380a3605350f340533052d02210820021d06190a11020e281b012c02]⟩,⟨2,0x4867a8aca51d119fdd22,0x1000100110102,[.raw 2 0x1fdf5df 38 0x1fa3902933764347d3202de3002de2c2a2b172a042605bc240a1801c8110a0f08811b013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t526.length) := [(0x200f44bfd014aebed1af8,12,43),(0x2c52d7ada50f050d1e1d4,13,14),(0x10f05574a606a9cbf02ac,13,17),(0x4a135cb5336f630b103e4,13,24),(0x14a2c60adaeceef2e1ab0,13,29),(0x23d1aa6da1c2d8954fda0,13,55),(0x33877ab5c783365b5871a,14,51),(0x1a88e37a1818915e1380,14,55),(0x880c651741238d9a5df0,16,16),(0x23e6170e72f0d4fb3d3c,16,43),(0x897e8848aca4f8a00582,16,45),(0x3cb72949382066680d7d6,16,49),(0x22a609a81550d5fc876b0,17,17),(0x12f65ac5b5fa8182fc34,17,25),(0x8886393d7838f5af5c4,17,43),(0x160890b72341a7c0f9578,17,52),(0x29424b29a30c9c24c15de,17,55),(0xbde0d927f8071b29a88c,18,52),(0x18e62e4c469a6cf1a1e4c,19,25),(0x202e0780f153988ceaa84,19,52),(0x2abd89166563f2c093c20,20,24),(0x735d68ef31625ec2d6f0,20,45),(0x35371c6769e342813af24,22,36),(0x97a44ad026446c9e6f14,22,44),(0x34dc2ce5db2fa18c2af9c,22,51),(0x66a4bc1ec66991d2d0f5a,24,48),(0x2d8ff9cfc4073562f5b56,24,54),(0xf9ceadad5725f74400f0,25,29),(0x64499084592fe645c74,25,42),(0x4307532223281f6937c38,25,48),(0x153e27ca8b4adc2e645b6,25,50),(0x425b592ae51c2cff33b36,25,56),(0x231f8a98f4218fc2bb3a0,26,44),(0xc96c353407d6107e9f36,26,51),(0x1b12e30526aa79e4da9e,26,55),(0xc5eea64afa74989e0a4,27,29),(0x3ce82d81a85efde641950,27,57),(0x9d36ffee11e72317849e,28,50),(0x1636ccc5f5d0606e3018c,29,29),(0x3000453910369f67c160,29,33),(0x533dab34da5d475bd190,29,38),(0x11adeee90eac024844e52,29,51),(0xe8039e3ea478a3cff696,30,44),(0xcbcb81edf1504932f69e,30,48),(0x197b0078402e2c46ee5fa,30,50),(0x670b1ee7572549a17d048,30,57),(0x63f2eaba601c5e756710,32,52),(0x49b93a07ed0d0d270dba6,32,56),(0xa67ddc6d033fa5673dc8,33,45),(0x1e62c535f183b35df4c2,33,51),(0xcfb086efa57123214824,33,55),(0x60d549586b8d9554639b,38,44),(0x7ef7f586fcb1b4616d03,38,48),(0x7a9350d73ba416573f39,38,51),(0x103eb6be003ba4b1cff94,38,57),(0x452c4c19f5bc3cca4b7e,40,45),(0xd93b0d33c69964acad4,40,50),(0x7f2d628d9e2508e2268a,40,51),(0x6e1c4b90611efd9021fb,40,56),(0x411bd61175a021032601,40,57),(0x55ae26515d466ef6af5d,41,48),(0x85fbeb1833cacda00492,41,51),(0x516a7a31c22910fa2c75,41,56),(0xfc620b8020ac34568c0e,41,57),(0xd8a153ae1a9dcb68e881,42,45),(0x397a1f669d2adae497f7,42,50),(0x4f20756277674627b4e,42,51),(0x6928d15fbf237cac7200,43,44),(0x1a696c26153ab6f0b57e,43,48),(0xe7434954afd6ff3d63f,43,51),(0x22739dd99cfc96793433,43,55),(0xfbe089c52ab89d3980f3,43,56),(0xd051d7595ddcc2f2dcad,43,57),(0x3617f5a7cd6717e04d40,46,52),(0x571bc86ca90aa6feded6d,47,57)]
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
theorem conclusion : AffineWireTree.Solves t526 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N526

namespace W113Vega13.C08.N527
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t527.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,7426,0x111021000001,[.raw 2 0x357dffd 10 0x1370201360224020106]⟩,⟨2,0x3d3ab,0x111021000011,[.raw 2 0x357dff5 10 0x1370201040136022404]⟩,⟨2,0x1a79f,0x1000120111100,[.raw 2 0x1fdf55f 10 0x1360224040137020104]⟩,⟨2,0x4b62e,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013102]⟩,⟨2,31317,0x1001010210001,[.raw 2 0x1f77dfd 25 0x19373230192d012b0128141914180a10641101310206020106]⟩,⟨2,16819,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020130020b020606]⟩,⟨2,47331,0x1101001210001,[.raw 2 0x177ddfd 10 0x130020b020606012702]⟩,⟨2,0x29d81,0x110010000112,[.raw 2 0x35f7fd7 33 0x12d0204f132058a2e1a2b0126142101fa1d14170a15028e140a13028e120ac617]⟩,⟨2,57690,0x1010010000112,[.raw 2 0x1df7fd7 31 0x12c02143514340a330f320f310a300a2e012b0620021e081d02180a122d1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t527.length) := [(15406,0,0),(31005,0,1),(30910,0,2),(30934,0,3),(30903,0,4),(30815,0,5),(30824,0,6),(30983,0,7),(31060,0,8),(30902,0,9),(30944,0,10),(30771,0,11),(30886,0,12),(15445,1,1),(30831,1,2),(30857,1,3),(30937,1,4),(30882,1,5),(30913,1,6),(30882,1,7),(30853,1,8),(30934,1,9),(30838,1,10),(30859,1,11),(30935,1,12),(0xd9960,1,14),(0x4faef,1,16),(67616,1,22),(0x2cbf0e,1,37),(0x2961b8,1,50),(0x271c46,1,52),(0x12b335,1,53),(0xc31fa,1,54),(0x19798b,1,55),(15428,2,2),(30884,2,3),(30961,2,4),(30887,2,5),(30817,2,6),(30897,2,7),(30951,2,8),(30919,2,9),(30880,2,10),(30827,2,11),(30914,2,12),(15443,3,3),(30891,3,4),(30929,3,5),(30961,3,6),(30863,3,7),(30815,3,8),(30881,3,9),(30868,3,10),(30967,3,11),(30886,3,12),(15380,4,4),(30956,4,5),(31073,4,6),(30844,4,7),(30684,4,8),(30822,4,9),(30898,4,10),(31074,4,11),(30881,4,12),(0x44e9a,4,51),(15427,5,5),(30730,5,6),(30936,5,7),(31118,5,8),(30924,5,9),(30913,5,10),(30778,5,11),(30889,5,12),(15279,6,6),(30992,6,7),(31352,6,8),(30950,6,9),(30942,6,10),(30573,6,11),(30871,6,12),(0x25e38e,6,29),(15412,7,7),(30748,7,8),(30872,7,9),(30867,7,10),(31010,7,11),(30871,7,12),(15138,8,8),(30804,8,9),(30837,8,10),(31315,8,11),(30878,8,12),(15434,9,9),(30893,9,10),(30937,9,11),(30870,9,12),(15441,10,10),(30971,10,11),(30900,10,12),(15294,11,11),(30899,11,12),(0x12c8bd,11,29),(0x17310d,11,55),(15448,12,12),(0x2a6f67,12,36),(0x26f676,12,45),(0x19b1f,13,29),(0x9b24f,13,44),(0x3ae1e,13,48),(0x13690b,13,49),(0x7e76e,13,50),(0xd779b,13,51),(19481,14,44),(95544,14,52),(0x2cffa,15,44),(0xf179a,15,48),(0x24f6a,15,51),(0x6ade1,16,49),(10601,17,17),(0x41a18,17,29),(0x25ef9,17,44),(0x31cdb,19,48),(0xce50b,19,51),(8645,20,24),(86864,20,39),(14011,20,43),(0x31bb1,20,51),(0x208e9,21,51),(0x1a35e,22,51),(29658,23,48),(0x52556,23,51),(0x658ba,24,44),(0x9ac10,24,49),(0x9871f,24,50),(0x8e07e,25,29),(0xafcc4,25,44),(0x7121c,25,48),(0xa9d67,25,49),(0xe54e0,25,50),(0x821df,25,51),(0x18aa2,26,44),(0x29b31,27,44),(0x3172a,28,51),(0x2c6ff,29,32),(0xb1ef5,29,36),(0x8b757,29,45),(0x7a560,29,48),(92180,29,50),(74587,30,44),(0x5999d,33,44),(0x46845,33,51),(0x219125,36,36),(0xebd6a,36,48),(0x61109d,36,49),(0x1d946d,36,53),(0x1f08b,38,49),(33031,40,48),(3420,43,48),(0x8ef6b,44,45),(0x7a917,44,50),(0x40023,44,52),(35438,45,55),(0x1a850,46,51),(0xe0ac8,48,52),(0x5607d,50,52),(0x9999f,50,54),(0xfa872,50,55),(94836,52,55),(0xda4a8,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(14485,![2,0,1,0,-2,-2,-2,0,2,2,-4,4,2]),(3804,![10,0,5,-6,-16,13,29,-10,-40,-5,-3,27,0]),(77884,![1,0,0,0,-4,1,0,2,0,4,0,-2,-3]),(14461,![1,0,0,4,1,-1,-3,-1,-2,0,2,1,-1])]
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
theorem conclusion : AffineWireTree.Solves t527 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N527

namespace W113Vega13.C08.N528
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t528.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1168ac432db79d20,0x1021011010011,[.raw 2 0x1f75df5 29 0x536053519330a30052f1e2c012606200a1d08190414040d2d19013102]⟩,⟨2,0x682588151b172a,0x1001011210001,[.raw 2 0x1f75dfd 32 0x193601fa3502933202ac30192d132b082a15260a1b01d2190687150131020104]⟩,⟨2,0x1041e126b11132a,0x110101010002,[.raw 2 0x35dddff 19 0x1936012b01261907013401330131012e012c0a]⟩,⟨2,0x123963a6980da4c,0x111011001012,[.raw 2 0x3575f77 29 0x135020a3605340a3205310a30142c012b042004180214041304111919]⟩,⟨2,0x44dee8d70bb712e,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013602]⟩,⟨2,0xd14f18a03b86a6,0x1001010111102,[.raw 2 0x1f7755f 39 0x3db3501963404f13203db3102c530442b2b2604b01a01be1801b416781201fa0e10ff19013602]⟩,⟨2,0x1883d7482cf7864,0x1101001210001,[.raw 2 0x177ddfd 29 0x3236193519324b30192d012b012632230a191e110a0d320b6419012702]⟩,⟨2,0xeafd13a506d632,0x10210101100,[.raw 2 0x3df775f 21 0x12f020f3605330530052d04180411020d0a010a11]⟩,⟨2,0xe4d975f1664dbe,0x10110201100,[.raw 2 0x3dd7f5f 23 0x12f02053605330530052d142304130411020d0a011413]⟩,⟨2,0x23fbab77eeb7224,0x1000100110102,[.raw 2 0x1fdf5df 29 0xa3605340a3205310a30142c012b042004180214041304111919013502]⟩,⟨2,0xb6879f3def3371c,0x110010000112,[.raw 2 0x35f7fd7 33 0x12d0204f136058a2e1a2b01281421028e170a15028e140a130a120284110ac617]⟩,⟨2,0x288f3e3617afc8,0x10110201110,[.raw 2 0x3dd7f57 29 0x127023236193519324b30192d012b012632230a191e110a0d320b6419]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t528.length) := [(0x454c9883352af9a8,1,14),(0x3981904589311bf8,1,17),(0xc2fd41e0a97adf0,1,25),(0x15989c585127b656,1,50),(0xf20f30a262bd22c,6,32),(0x37d7e41f59a804,9,13),(0x3085cd183ee29f30,9,25),(0x12813e21e196f030,12,24),(0x28f96d87e9e0488,13,14),(0x109f375aa978cb24,13,17),(0x8004c34784dd840,13,20),(0x3dbeedcb99d4fe0,13,24),(0x218dc653ca351766,13,44),(0x2c0bd29c0ed5bf10,13,48),(0x2559611b9e74d7ec,13,51),(0x73371be6cafdb98,13,54),(0x6dc538fd6c6ad08,14,24),(0x1db5368ce821f826,14,45),(0x104fdbfb36ebc46e,15,48),(0x8007fbbe7fc63ce,15,54),(0x15c39f08ac950bc,16,16),(0xccf4be95e141308,16,24),(0xe921d83fcb2e27c,16,44),(0x6048f5b13f0d464,16,45),(0x76573d02a472dba,16,48),(0x2d5050968628194c,16,49),(0x26d315950c28e924,16,51),(0x9f7de9259cb1738,16,53),(0x1fcfa0777220a4b2,16,54),(0x38d0eeea350c890,17,17),(0x5bf911e1acbcd28,17,25),(0x17293595dcddf2c,17,29),(0x818c577bf816e6,17,43),(0x29dc65b3d00c3c4,17,45),(0xbf65118720ed61a,19,48),(0xf6781a3e1c01828,20,24),(0x10a280f2cd105a98,20,25),(0x253834032ea11a4,20,44),(0x1162c00173c91212,20,45),(0xea90cf7df519c94,20,51),(0x5be062c49c14e4c,20,54),(0x8e48fb4ace8d35c,24,24),(0x8bb6095e46b77e,24,38),(0x17fe6b4312c1365e,24,44),(0x1110806cfe28c88e,24,48),(0xd405a32bc55e5e2,25,49),(0xa12a67464ff6cac,26,51),(0x184031b9e0282822,26,54),(0x2074052a7d0230e,29,38),(0x378da9cd58a8a7c,29,44),(0x1d801d6be81910a4,29,51),(0x338d04b660948910,29,54),(0xaaecebeaa63727a,30,48),(0x1203b746144e653e,30,49),(0x112ec7800e6239c4,31,48),(0x10d35700b509b37a,32,44),(0x4be903a1fb7be82,36,48),(0x317f605fccfc21e,36,49),(0x6357bca8026244,38,44),(0x134e3b40f851ef7,38,49),(0xffe929c1b241f0,38,53),(0x53122be9812ed7d,39,44),(0x373ba568797b7dfd,39,54),(0x2522f532b7ff47e,40,51),(0x2746dbde1606c6e,41,48),(0x777fa5dfe7cd20,41,54),(0x2843e15f32ca84e,43,48),(0x8f76eb5a90a6da,43,51),(0x59b59787863a5e,43,54),(0x14035c8022f126ea,44,45),(0x52e2f0909be510d,44,52),(0x76416ba5b5d4aac,45,50),(0x44943d2c67193df,47,47),(0x1f4b171314f5fcd2,47,53),(0x216e50e7adf709cf,48,51),(0xf7a95edbccd373b,49,50),(0x625b5ea5b15097e,50,52),(0x1b76352f8ba6a7b2,51,51),(0x67535fb03eeb5e7,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t528 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N528

namespace W113Vega13.C08.N529
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t529
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t529.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1c40e,0x1000100111200,[.raw 2 0x1fdf57f 12 0x135020304012d0209020606]⟩,⟨2,0x2f7d6,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013102]⟩,⟨2,0x1b0f7,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020130020b0206020108]⟩,⟨2,0x27e6c,0x1001100111200,[.raw 2 0x1f5f57f 12 0x1350209020306012d020604]⟩,⟨2,0x19cf1,0x111011000211,[.raw 2 0x3575ff5 12 0x12d02090206060135020304]⟩,⟨2,42470,0x1101001210011,[.raw 2 0x177ddf5 12 0x130020b0206020108012f02]⟩,⟨2,97306,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020130020b020606]⟩,⟨2,40445,0x1001001210001,[.raw 2 0x1f7ddfd 34 0x13002060437343231052d022b3727181e021d021c021a1810020f140d6e0301af1b]⟩,⟨2,0x1d1ad,0x110010000112,[.raw 2 0x35f7fd7 30 0x12d02193502933202de2e0b2b012a1421781d1e1701821401821205bc15]⟩,⟨2,6960,0x110010001112,[.raw 2 0x35f7f57 21 0x12d020304193505320530192e012a0c1d0a17370f]⟩,⟨2,3376,0x1001101111002,[.raw 2 0x1f5d57f 30 0x193502933202de2e0b2b012a1421781d1e1701821401821205bc15012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t529.length) := [(8315,0,0),(15450,0,1),(15153,0,2),(15285,0,3),(13824,0,4),(16133,0,5),(16135,0,6),(15542,0,7),(15086,0,8),(15567,0,9),(14632,0,10),(15950,0,11),(14867,0,12),(7400,1,1),(15472,1,2),(14978,1,3),(14348,1,4),(15286,1,5),(15861,1,6),(16241,1,7),(15314,1,8),(16426,1,9),(16510,1,10),(14536,1,11),(15078,1,12),(0x6c460,1,14),(0xa5d48,1,24),(20729,1,40),(99366,1,44),(7749,2,2),(15379,2,3),(15630,2,4),(15228,2,5),(15247,2,6),(15349,2,7),(15355,2,8),(15326,2,9),(15578,2,10),(15371,2,11),(15505,2,12),(0x3ed3dd,3,3),(15124,3,4),(15315,3,5),(15615,3,6),(15790,3,7),(15535,3,8),(15820,3,9),(15944,3,10),(14859,3,11),(15300,3,12),(0x405320,3,13),(79201,3,43),(0x396646,3,47),(0x1c4aae,3,49),(0x3b5587,3,53),(8466,4,4),(14106,4,5),(14947,4,6),(16043,4,7),(15978,4,8),(15849,4,9),(17372,4,10),(13568,4,11),(15881,4,12),(8031,5,5),(16077,5,6),(15619,5,7),(15251,5,8),(15840,5,9),(14924,5,10),(15681,5,11),(15002,5,12),(7888,6,6),(14772,6,7),(15201,6,8),(14772,6,9),(13895,6,10),(16633,6,11),(0x14049e,6,12),(0x1d52ab,6,29),(0x1400f6,6,52),(7293,7,7),(15260,7,8),(14497,7,9),(14359,7,10),(16298,7,11),(15565,7,12),(7863,8,8),(15148,8,9),(15384,8,10),(15228,8,11),(15477,8,12),(7385,9,9),(14154,9,10),(16577,9,11),(15548,9,12),(0x1c631,9,20),(0x69f2e,9,37),(7480,10,10),(16046,10,11),(16015,10,12),(7414,11,11),(14880,11,12),(0x2b5e93,11,48),(7782,12,12),(0x69373,12,32),(0x1e4adb,12,35),(0x18fcec,12,45),(0x88a06,12,53),(0x57a77,13,44),(0x4c3b4,13,48),(0x96f23,13,49),(51971,13,52),(6099,14,14),(27190,14,29),(0x384dc,14,45),(0x1e1e1,14,51),(77339,16,51),(71127,16,53),(0x23b23,18,29),(0xd02ab,18,51),(34516,19,29),(79593,20,45),(0x31d1f,20,47),(0x5ffe1,21,51),(0x28753,24,48),(0x39e14,24,49),(0x5c980,25,29),(0x77130,25,44),(0x5e5f1,25,48),(0x989d4,25,51),(25223,26,51),(99459,29,31),(0x8f0ed,29,45),(0x1b2da,29,46),(19277,29,48),(67980,29,50),(0x21c45,31,51),(0x213ff,35,44),(0x30c64d,35,50),(0xa729d,35,52),(0x8b6ec,36,48),(0x24eccf,36,49),(0x5a472,36,53),(0x1b18a,37,44),(0x46578,37,45),(0x24d72,37,47),(0x82603,37,53),(81469,38,48),(41854,38,49),(9314,40,48),(55508,43,48),(43870,43,49),(0xee389,44,45),(0x565d8,44,51),(0x2b3a2,44,52),(0x170e0d,45,50),(0x3a644,47,49),(0x94be2,48,52),(0x67912,48,53),(0x12b50e,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(472,![32,0,-8,0,-40,23,21,3,-1,3,-26,15,-15]),(618,![6,-23,-23,0,-4,5,4,24,16,-5,21,-40,-23]),(1303,![26,29,1,0,-17,-6,-40,5,-20,-4,23,-6,-7]),(0x22c0a,![2,1,0,0,-4,2,2,0,-3,1,-1,3,-1]),(639,![18,12,3,-5,-40,19,18,-3,-26,15,-12,26,-6]),(6197,![0,3,0,2,3,1,-2,-3,0,-3,-4,4,1]),(559,![2,33,-1,16,29,7,-24,-32,-4,-34,-40,37,9]),(995,![18,-28,3,-11,3,-14,32,0,-7,-40,-8,2,2])]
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
theorem conclusion : AffineWireTree.Solves t529 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N529

namespace W113Vega13.C08.N531
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t531
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t531.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x4dc1fe949fd144,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013102]⟩,⟨2,0xa90daa9ff50710,0x1021011010011,[.raw 2 0x1f75df5 33 0x7d3401c833322d01c82c032b4b270d2601821d64191e1532143c0d04d819013102]⟩,⟨2,0xc890386ae5acc,0x1000210101100,[.raw 2 0x1ff775f 26 0x13502012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x20519c22a59b3c,0x1001210101100,[.raw 2 0x1f7775f 23 0x1350209040534052d14240220061d02190a0b0a011411]⟩,⟨2,0xbaab19b6a14bf8,0x2000110101100,[.raw 2 0x3fd775f 21 0x13502053405310530021d0211020e040d14010f11]⟩,⟨2,0x10614f1237948c,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13002070401310206020106]⟩,⟨2,0x3abacd5e6ef638,0x1001010101102,[.raw 2 0x1f7775f 27 0x135012e012d0209080534052d14240220061d02190a0b0a011411]⟩,⟨2,0x273ff73959e798,0x1101001210001,[.raw 2 0x177ddfd 10 0x130020b020606012702]⟩,⟨2,0x45ef23b6a96cd8,0x1001101111002,[.raw 2 0x1f5d57f 37 0x193408e53209e22e302b032a28210a2003cc1d461703fe14141303e0121411148f1b012d02]⟩,⟨2,0x643cfa8fab1cc,0x1001000210001,[.raw 2 0x1f7fdfd 27 0x13002012a0129022802261e21018e1e1e1a0a140a130a0e02ca15]⟩,⟨2,0x4209be89febd9c,0x1001000110002,[.raw 2 0x1f7f5ff 29 0x13002012a0229012802261e2101841f0a1e1e1a0a140a120a0e02ca17]⟩,⟨2,0x7da29cb266d24,0x1001100111002,[.raw 2 0x1f5f57f 21 0x14351430012b081d0a140a1228032d0f012d020604]⟩,⟨2,0x34bc85f633ddf4,0x110201010011,[.raw 2 0x35fddf5 23 0x534052d14240220061d02190a0b0a0114110135020904]⟩,⟨2,0x8e5255657c3344,0x110010000112,[.raw 2 0x35f7fd7 37 0x12d02193408e53209e22e302b032a28210a2003cc1d461703fe14141303e0121411148f1b]⟩,⟨2,0x8071ca684cdd4,0x110010001112,[.raw 2 0x35f7f57 34 0x12d02030419347d327d30022b022a0a203c1d0a1814170a150a1414130a1101e11b]⟩,⟨2,0x380d6d5ba25c5c,0x2111001010011,[.raw 2 0x357ddf5 21 0x53405310530021d0211020e040d14010f11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t531.length) := [(0x860a3b7b776a40,1,13),(0x5b0afb5c8fc2450,1,14),(0x1b06b7e5b47c3a8,1,16),(0x33fd178ad91de0,1,19),(0x4c531b4eed379f0,1,37),(0xe3d5acb9231674,3,16),(0x5fb597c0247f08,3,18),(0x10d969d4b17042,3,40),(0x12101f8cd6fe2c8,6,29),(0xb4895dc264bc8,6,38),(0xc8b02ce9f9aaf8,9,20),(0x6e05995ba90890,9,24),(0x69592d3e381b510,9,25),(0x89323e260ea4c8,9,38),(0x14aac9ddd4eb10,11,17),(0x161fd65aa89f268,11,52),(0xcb66c6a3c88270,13,14),(0x33dcd7db3797d0,13,17),(0x1483415d5693558,13,48),(0x5052e7a7e6dfe8,13,49),(0x37cf17892b19be,13,51),(0x87479f90e613c,13,52),(0xeb867c1381f090,14,24),(0x265cdf625bf258,14,29),(0x1586c074dbc8350,14,35),(0x1e1b6b5b0b6a710,14,45),(0x2388204ec0f9e4,14,49),(0xa42f44ea4c9a98,14,51),(0x2551d6e1b1c6a94,15,48),(0x1a10d45f2f9db4c,15,51),(0x1f48db8355d4316,16,49),(0x11cff807792aae4,16,53),(0x468fc6da03ca90,17,17),(0x443fd83102bdf0,17,29),(0xfc1edec77a03c8,17,32),(0x296d8bb5ddf478,17,35),(0x31981d082118424,17,45),(0x104f70a2ab3fbc4,17,48),(0x53541381aa0c9e,17,51),(0x7df2e87a959880,18,51),(0x1179a82c856f074,19,48),(0x27a03fc66e48404,19,51),(0xa8f6e3484034a6,20,51),(0x3ff6a53919a8b0,20,53),(0xe439f1f0933f40,21,35),(0x839faa405e1bf0,22,48),(0xadf93b87a6fed6,22,51),(0x2f08d364a9c120,24,45),(0x2850f04b316258,24,50),(0x2e872a9c586b8a8,24,53),(0xa163097334510,25,29),(0xc9c16b985483c,25,52),(0xe4f2e02cdac200,26,51),(0x1ca698c42fa308,27,35),(0x59b040b6ebe2b0,29,29),(0x477b4016bc84d8,29,31),(0x53425d91db3b4,29,43),(0x17f192ce956eadc,29,50),(0x3f71e3b621b0c4,29,52),(0x3b9e3ec4f28ba4,33,45),(0x5511906ac20b30,33,48),(0x8abd6ea4b6f66,33,51),(0xa69c9618b6deb4,35,50),(0xffe5307120aff8,35,52),(0x27b43543e42cf4,38,45),(0x27662d543f72ea,38,52),(0x6ab04ea2581e7,40,49),(0x265b3a11e15356,41,48),(0x3162a8acc0b850,41,49),(0x333927015c81e,43,48),(0x61fff059feb78,43,52),(0x193b6a1f492f63a,44,45),(0x3ad39617c5acefa,45,45),(0x3b6a98163a8f578,45,52),(0xc8c62dfa46f048,47,47),(0x396206a889b1f75,51,52)]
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
theorem conclusion : AffineWireTree.Solves t531 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N531

namespace W113Vega13.C08.N532
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t532
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t532.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x189dab9,0x1001001210001,[.raw 2 0x1f7ddfd 23 0x1350132013006052d0a22041e021d021802100a030f0f]⟩,⟨2,0x8d109,0x1101001210001,[.raw 2 0x177ddfd 12 0x13501320130020b08012702]⟩,⟨2,0x8df9c7b,0x1121001010011,[.raw 2 0x177ddf5 23 0x53505340530021d02110210020e020d0a010f13012f02]⟩,⟨2,0x73d9d83,0x1021011010011,[.raw 2 0x1f75df5 39 0x323501e13403c233322f03f42c072b01af271b26028e1d01c81946155a1401a00d0ac61b013102]⟩,⟨2,0xe889fc6,0x1020110101100,[.raw 2 0x1fd775f 38 0x784347d32019631323007b62f01c82c1d2a01287d25642402f218281402de1010e61b013502]⟩,⟨2,0xaa4568f,0x110010000112,[.raw 2 0x35f7fd7 37 0x12d02193408e53209e22e302b032a28210a2003cc1d461703fe14141303e0121411148f1b]⟩,⟨2,0x6c0585a,0x110010001112,[.raw 2 0x35f7f57 34 0x12d02030419347d327d30022b022a0a203c1d0a1814170a150a1414130a1101e11b]⟩,⟨2,0x405379c,0x121001010011,[.raw 2 0x377ddf5 38 0x135020784347d32019631323007b62f01c82c1d2a01287d25642402f218281402de1010e61b]⟩,⟨2,0x1bd7a01,0x1001000210001,[.raw 2 0x1f7fdfd 27 0x13002012a0129022802261e21018e1e1e1a0a140a130a0e02ca15]⟩,⟨2,0x43ae3f3,0x1001000110002,[.raw 2 0x1f7f5ff 29 0x13002012a0229012802261e2101841f0a1e1e1a0a140a120a0e02ca17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t532.length) := [(0x65315,0,0),(0xca3b7,0,1),(0xca45b,0,2),(0xca530,0,3),(0xca56c,0,4),(0xca590,0,5),(0xca5a9,0,6),(0xca617,0,7),(0xca616,0,8),(0xca4ab,0,9),(0xca419,0,10),(0xca47a,0,11),(0xca23a,0,12),(0x6539b,1,1),(0xca532,1,2),(0xca504,1,3),(0xca384,1,4),(0xca78c,1,5),(0xca562,1,6),(0xca52c,1,7),(0xca3c8,1,8),(0xca4c8,1,9),(0xca456,1,10),(0x18ee417cd,1,11),(0xca66b,1,12),(0x6b11eb23,1,14),(0x5e943fe4,1,24),(0x4b87e74d,1,37),(0x28ea09f8,1,45),(0x652bf,2,2),(0xca505,2,3),(0xca559,2,4),(0xca403,2,5),(0xca4c0,2,6),(0xca426,2,7),(0xca4c1,2,8),(0xca597,2,9),(0xca610,2,10),(0xb2472f81,2,11),(0xca6eb,2,12),(0x65277,3,3),(0xca51e,3,4),(0xca53f,3,5),(0xca543,3,6),(0xca531,3,7),(0xca4e7,3,8),(0xca50a,3,9),(0xca4d5,3,10),(0xca50a,3,11),(0xca4de,3,12),(0x306a62d4,3,52),(0x6531d,4,4),(0xca2f1,4,5),(0xca4c7,4,6),(0xca497,4,7),(0xca595,4,8),(0xca567,4,9),(0xca5ef,4,10),(0xca528,4,11),(0xca4de,4,12),(0x65412,5,5),(0xca4bb,5,6),(0xca5c1,5,7),(0xca582,5,8),(0xca42f,5,9),(0xca355,5,10),(0xca447,5,11),(0xca48e,5,12),(0x65232,6,6),(0xca4ec,6,7),(0xca5f5,6,8),(0xca4ea,6,9),(0xca50a,6,10),(0xca499,6,11),(0xca4bf,6,12),(0x652cf,7,7),(0xca61b,7,8),(0xca4ae,7,9),(0xca454,7,10),(0xca4b2,7,11),(0xca38b,7,12),(0x8acaa2c5,7,49),(0x65280,8,8),(0xca4a2,8,9),(0xca41b,8,10),(0xca4e2,8,11),(0xca28e,8,12),(0x652a4,9,9),(0xca5a7,9,10),(0xca561,9,11),(0xca5cd,9,12),(0x1a96ddef,9,25),(0x1b5b985e,9,47),(0xa945e50,9,51),(0x250b6445,9,52),(0x57a70cb9,9,53),(0x65329,10,10),(0xca5c5,10,11),(0xca6a9,10,12),(0x65298,11,11),(0xca633,11,12),(0x368becf4,11,17),(0xf7deb53,11,33),(0x1d4fac47,11,48),(0x9e90ef91,11,52),(0x654c4,12,12),(0x35fbd3fe,12,48),(0xe3f699d,13,44),(0x2977ef3d,13,48),(0x3137803b,13,50),(0x1f9255bb,13,51),(0x163e4c,14,20),(0xe34c1ee,14,24),(0x2782bf1,14,35),(0x5708c57,14,39),(0x86373b0,14,45),(0x815a46e,15,48),(0xe225ff9,15,51),(0x5daebd9,16,44),(0x14f0a375,16,48),(0x1aade9e6,16,49),(0x1f24f66,17,24),(0x181f2afc,17,45),(0x312e587,17,51),(0x6fd4d9,17,53),(0x19351e1b,20,45),(0x4e1df53,20,50),(0x495849a,20,51),(0x12839d3a,22,51),(0x1dd538,24,45),(0x1d499a54,24,48),(0x1b25e98,24,50),(0x6a16681,24,51),(0x2d2471,24,52),(0x14d7568c,24,53),(0x77a92ac,25,48),(0x685823e,25,49),(0x1d1ce85,25,50),(0xa519195,26,51),(0x95f20ff,27,53),(0x5660219,29,29),(0xdfcf96,29,32),(0x294b2d,29,38),(0x20412ce,29,47),(0x19c71ba8,29,51),(0x892b3,29,52),(0x2dc849fa,29,53),(0x9b73a3d,30,49),(0x315ff2b,33,51),(0xa2d0168,35,45),(0x3945315,35,50),(0x6dc67c4e,36,48),(0x2f1a94e5,36,49),(0x153381ed,37,48),(0x166e6fd,38,45),(0x1006e7c,38,51),(0x584a101c,39,50),(0x80c233,40,48),(0x693b873b,45,45),(0x2ef8ff5a,45,52),(0x39ad0554,45,53),(0x17f55b5c,47,49),(0x73cb341,47,50),(0x29027a15,48,48),(0x2041c46f,48,50),(0x9b554c8,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1046e1,![10,40,-17,7,-27,13,-25,-10,27,-4,-5,-13,15]),(0xc55482,![2,-3,-4,1,-4,3,2,3,0,1,3,-4,-4]),(0x7632e,![21,-27,-9,0,13,-7,8,13,14,-3,-8,-5,-40]),(0xa4c01,![12,33,-19,4,-29,40,-7,10,15,-12,-24,-14,-13])]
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
theorem conclusion : AffineWireTree.Solves t532 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N532

namespace W113Vega13.C08.N536
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t536.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x6d2a96f5eb51282,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13602012d0209020606]⟩,⟨2,0x1bab5e0b2941bbc4,0x2111011000011,[.raw 2 0x3575ff5 8 0x135020b04013602]⟩,⟨2,0x22f1dbf81fdc66c6,0x2000100111100,[.raw 2 0x3fdf55f 8 0x136020135020b04]⟩,⟨2,0x1ed66d9abd163b94,0x1021011000011,[.raw 2 0x1f75ff5 23 0x135023231012b0c20021d021a0a1802100a0d28013713]⟩,⟨2,0x35b6bf1012490a94,0x1001100111200,[.raw 2 0x1f5f57f 10 0x136020904012d020604]⟩,⟨2,0x25ba861c9afae478,0x110011000211,[.raw 2 0x35f5ff5 10 0x12d0206040136020904]⟩,⟨2,0x1219ec1cc9086642,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13002070401310206020106]⟩,⟨2,0xb1406482725292e,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013102]⟩,⟨2,0x1b832f0027a9ecfe,0x1021011010011,[.raw 2 0x1f75df5 29 0x5364135012b052702210c20021d021a02190c18100d28014619013102]⟩,⟨2,0xf8ead477a757dc,0x120100110100,[.raw 2 0x37df5df 31 0x5363c33052d012b0e20041d021a02190c1802100c0d280141190135020304]⟩,⟨2,0x1ba4344cd4fa76a2,0x120100111100,[.raw 2 0x37df55f 23 0x3231012b0c20021d021a0a1802100a0d28013713013502]⟩,⟨2,0x1528cf186448b7c2,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020130020b020606]⟩,⟨2,0x158bc582ec16e6ca,0x1021011010001,[.raw 2 0x1f75dfd 13 0x1935012b012619070131020104]⟩,⟨2,0x141f6b2b0177882c,0x1001010210011,[.raw 2 0x1f77df5 25 0x5340530052d0a22021d02190418020d0a010f130131020604]⟩,⟨2,0xc264cee226d894c,0x110111000112,[.raw 2 0x35d5fd7 19 0x1e321e2d01290a21021d0a1b370d0130020304]⟩,⟨2,0xefe10deaeca061a,0x110110000112,[.raw 2 0x35d7fd7 21 0x5300a2d0a24021f021d021b021802100f11012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t536.length) := [(0xfacacf53801fba8,1,13),(0x8f1f367e697b4dec,1,16),(0x2e19f375b9a3d29c,1,24),(0x3584d562d39904a38,3,13),(0x2e712e4ad90f5edc,3,15),(0x6331d7e65e206c6c,3,33),(0xd37a2d45e53ce5e,3,38),(0x1cc01fab23ab6a9a,3,41),(0x253307eb85cf20dc,3,43),(0x15782734c14ffcfe0,9,14),(0x6742a5d568bc4d7c,9,17),(0x5287a90c5fdb4b8,9,25),(0x140ffdc56ff798dc,11,43),(0x102269e9585d6c1b6,11,54),(0x333505475682ff8,13,13),(0x134a161bb208bbf0,13,16),(0x8ba8c2b87ae5a50e,13,44),(0x152273c51ef61dd46,13,48),(0xe6387b71dcf0184,13,53),(0x4d948d3605940a8,14,25),(0xe95d0e54412e97e,14,53),(0x12eb2d83398fd034,16,24),(0xe266f6e197edeb4,17,17),(0x12fc1872b120784c,17,25),(0x16fe01255d3398fa,17,48),(0x64cfd30a47e57afa,18,45),(0x428439fd5e296f6,18,48),(0x9fdd28701bab5b04,20,24),(0x18078c1dd9249b74,20,29),(0xf1adf17f75726c4,20,30),(0x210de12d2f5111c2,20,45),(0x38502d8d1b2c7814,21,29),(0x52f06d05311ab698,21,52),(0x75eae32631affa3c,22,52),(0x199d86a2ff6073f6,23,45),(0xaca927beb15c3c,24,24),(0x1aa3f3d7f845cd8,24,26),(0x1259d4b3d674ee22,24,43),(0x2a5001f726d44196,24,45),(0xeed22d610a16d50a,24,48),(0x59b743179fe7d150,25,29),(0x6304488ad98d9618,25,48),(0x4b496536b7e2094,25,53),(0x55af65177643de4a,26,52),(0x9288db56c4acd20,27,29),(0x2de236debc1c963e,27,52),(0x931eea3abc0a22c,29,29),(0x8b45e03e76eb9c4,29,30),(0x12f2f5d13e2ace50,29,32),(0x2470eaf131ccf3d8,29,33),(0x5f664c336cb45a4,29,38),(0x20e14ff9c105458,29,41),(0xc6fc185aa1ed5fa,29,43),(0x12efe6d41e790a438,30,49),(0x2e5eaf979d91206e,30,53),(0x120c9241dafc3a6a,30,54),(0x23e41fe973025ab0,31,53),(0x26de6f8291625f74,32,51),(0x35e27fb1e1a10e2a,32,52),(0x5cf8b0a836cf3c,33,52),(0x1a306b788ac955a0,36,43),(0xc9f9a5169949fd9,38,48),(0x2e66270654c64a6,38,49),(0x48af558debc4b87,38,53),(0x2ee1cdf5d315b73,40,45),(0x15f1d0a201737be,40,54),(0x115ce10b13f21847,42,45),(0x84842be4af5f253,43,48),(0x25d30362934d97b5,43,49),(0xef44b3bd8284788,43,52),(0x22b5f1accaa662501,44,45),(0x4fb3800b5fd85462,45,53),(0x3d364b59b7370035,46,52),(0x8cd718e13823ddbd,47,47),(0x2151ffee052b4c72,49,50),(0x2336cb5f8e102b57,53,53)]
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
theorem conclusion : AffineWireTree.Solves t536 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N536

namespace W113Vega13.C08.N538
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t538
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t538.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3d517,0x1021011000011,[.raw 2 0x1f75ff5 23 0x135023231012b0c20021d021a0a1802100a0d28013713]⟩,⟨2,3502,0x1021011001011,[.raw 2 0x1f75f75 36 0x13502030401cd33052d052c042b2e20081d041a04192a1802110610280d01aa0101d71b]⟩,⟨2,38945,0x111011000012,[.raw 2 0x3575ff7 29 0x136020f340f321e3119301e2c012b1021101802140613061202113c19]⟩,⟨2,38652,0x1001011210001,[.raw 2 0x1f75dfd 32 0x3c23603c23202c5307d2e1c2b0a2a05281c26321a02981909fb150131020104]⟩,⟨2,59370,0x1201011010011,[.raw 2 0x1f75df5 6 0x13702013102]⟩,⟨2,0x27f7c,0x1101021010011,[.raw 2 0x177ddf5 6 0x13702012f02]⟩,⟨2,44024,0x1001010210011,[.raw 2 0x1f77df5 25 0x19361930012b021d021a0c190a180c10280137130131020604]⟩,⟨2,0x1a215,0x1000100111102,[.raw 2 0x1fdf55f 29 0xf340f321e3119301e2c012b1021101802140613061202113c19013602]⟩,⟨2,0x2828f,0x110010000112,[.raw 2 0x35f7fd7 34 0x12d020535018c3201912e062b04210220381d061702153e1402133e12021102b61b]⟩,⟨2,0x1f85d,0x110010001112,[.raw 2 0x35f7f57 25 0x12d0203044b323230192e022b012a01261e1d0a140a136413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t538.length) := [(2086,0,0),(3169,0,1),(2647,0,2),(3128,0,3),(3534,0,4),(2923,0,5),(3024,0,6),(3552,0,7),(3768,0,8),(3263,0,9),(3322,0,10),(2792,0,11),(3692,0,12),(1698,1,1),(3393,1,2),(3369,1,3),(3147,1,4),(3387,1,5),(3349,1,6),(3430,1,7),(3330,1,8),(3389,1,9),(3375,1,10),(3351,1,11),(3432,1,12),(0x1ed5a0,1,14),(0x45ad8,1,15),(0x40802,1,16),(0x3aced,1,17),(0x18fb65,1,18),(0x40fd3,1,26),(0xc34cc,1,30),(0x321b1,1,33),(0x1afffa,1,35),(7861,1,42),(0x26a492,1,45),(0xa427e,1,52),(2204,2,2),(3408,2,3),(4006,2,4),(4058,2,5),(3667,2,6),(2395,2,7),(2403,2,8),(3042,2,9),(3016,2,10),(4185,2,11),(2425,2,12),(1717,3,3),(3136,3,4),(3404,3,5),(3365,3,6),(0x3effbb,3,7),(3410,3,8),(3363,3,9),(3391,3,10),(3390,3,11),(3395,3,12),(0x7855c,3,13),(0xcf7e1,3,15),(0x4379d,3,26),(1011,3,39),(10905,3,40),(43065,3,43),(0x5b68d,3,44),(0x172624,3,52),(0x34c063,3,53),(2323,4,4),(3586,4,5),(3472,4,6),(2473,4,7),(2295,4,8),(3162,4,9),(2915,4,10),(3730,4,11),(2349,4,12),(1625,5,5),(3679,5,6),(3491,5,7),(2375,5,8),(3988,5,9),(3232,5,10),(3617,5,11),(2871,5,12),(1703,6,6),(2942,6,7),(3184,6,8),(3097,6,9),(3240,6,10),(3664,6,11),(3124,6,12),(1665,7,7),(4838,7,8),(2597,7,9),(3591,7,10),(3126,7,11),(4210,7,12),(2043,8,8),(4255,8,9),(3813,8,10),(2312,8,11),(4294,8,12),(1099,9,9),(3284,9,10),(3679,9,11),(3671,9,12),(1730,10,10),(3252,10,11),(3783,10,12),(1809,11,11),(2556,11,12),(0x2c914,11,43),(2069,12,12),(0x30516,13,29),(0x432a5,13,44),(0xe74ce,13,48),(0x43a8c,13,50),(50001,13,52),(0x2e9a0,16,44),(65848,16,48),(12278,17,43),(21037,17,52),(0x2cbcd,20,24),(0x694e2,24,24),(0x84992,24,29),(21456,24,31),(0x16c271,24,44),(0xc4889,24,48),(0x11e639,24,52),(0x3bf0d,24,53),(0x767a5,24,54),(0x33a7c,25,29),(0x29cab,29,29),(2859,29,38),(5830,29,40),(3662,29,43),(31674,29,50),(0x5ae2e,29,52),(0xfa09d,29,53),(0x6d135,29,55),(12497,32,43),(0x34720,32,45),(0x39086e,36,39),(30680,36,43),(0x165710,36,48),(0x4be5c,36,49),(0x2513f,39,45),(0x79cdd,39,49),(49797,41,48),(2128,43,43),(71216,43,49),(3495,43,52),(0x143165,44,45),(0xc17a7,44,48),(0x1cc07,44,52),(0xdac76,44,53),(0xbdfdb,44,54),(0x66255,44,55),(0x1a52a0,45,53),(0xe022a,48,50),(0x163986,48,52),(0x82e3c,48,53),(0xba584,48,54),(89576,48,55),(0xfc420,50,54),(0x49d72,50,55),(0x162f00,52,53),(48194,52,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1424,![4,0,3,0,13,-23,-1,8,-2,-1,-22,40,33]),(349,![18,0,-37,0,-29,-18,-11,27,40,3,12,-25,33]),(1260,![0,0,8,0,-1,-22,9,29,-27,40,4,-12,-6])]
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
theorem conclusion : AffineWireTree.Solves t538 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N538

namespace W113Vega13.C08.N539
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t539
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t539.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xa79f99cd29c3a614cb74,0x112011000011,[.raw 2 0x35f5ff5 21 0x1360205370530052c021d041804110a030a010f11]⟩,⟨2,0xe6eed87f7e4d2e97ce8,0x1020100111100,[.raw 2 0x1fdf55f 21 0x2837012b0a2008180214080d5a0c28012d11013602]⟩,⟨2,0x1d1ac6f28f5fa567bcc68,0x1002100111100,[.raw 2 0x1fdf55f 21 0x5370530052c021d041804110a030a010f11013602]⟩,⟨2,0xc6ac1b566dea47360fe0,0x1021011000011,[.raw 2 0x1f75ff5 23 0x135023231012b0c20021d021a0a1802100a0d28013713]⟩,⟨2,0x1afd0c31f69d8c55dd88,0x1001010110002,[.raw 2 0x1f775ff 40 0x1936193419333230192d012b01280a191e180a0d641505370534052d052c021f041d04110a030a11]⟩,⟨2,0x7a642fec1f50228b4bec,0x1001010111002,[.raw 2 0x1f7757f 50 0x3c23602ac3404d83001962d122b0d2802ac230a1a02e8183c103c0d0bdc0309c9190537053405320a2d052c061d04110a0f]⟩,⟨2,0x9c508d06a9111aa36a9c,0x110211000011,[.raw 2 0x35f5ff5 23 0x13602240405370530052c021d041804110a030a010f11]⟩,⟨2,0xcc78f057e087e3a5b37c,0x110011000211,[.raw 2 0x35f5ff5 23 0x12d02060405370530052c021d041804110a030a010f11]⟩,⟨2,0x5a2a83485afa7b6b75e4,0x1001100111200,[.raw 2 0x1f5f57f 23 0x5370530052c021d041804110a030a010f11012d020604]⟩,⟨2,0x24d583ab1c16aff409ba,0x110110001112,[.raw 2 0x35d7f57 21 0x530052d041f021d021802100a030a0f0130020604]⟩,⟨2,0x35b773ea963345f47220,0x1101011210001,[.raw 2 0x1775dfd 26 0x1936193219307d2d012b06263c193212640b01af130137020104]⟩,⟨2,0x1de3f985516469ecb41e,0x110110000112,[.raw 2 0x35d7fd7 21 0x5300a2d0a24021f021d021b021802100f11012e02]⟩,⟨2,0x650c4de136bb1458964c,0x10110201110,[.raw 2 0x3dd7f57 27 0x127022d362d3432332d30022b0a23021904122611020e140d6917]⟩,⟨2,0x511a3d7ffcbcadc21070,0x110110200110,[.raw 2 0x35d7fd7 19 0x533052d021e021d0219021802100a0f012e02]⟩,⟨2,0xbf4e89dbe13bec643a98,0x1021011010001,[.raw 2 0x1f75dfd 13 0x1935012b012619070131020104]⟩,⟨2,0x5a2e3ca93bb79d8c2f2c,0x1001010210011,[.raw 2 0x1f77df5 40 0x19361930012b021d021a0c190a180c102801371305370536053405320a310420021d0211020e1413]⟩,⟨2,0x254da09ea2c6d4d6598a,0x110010000211,[.raw 2 0x35f7ff5 17 0x12d020537053502210219021804110a0d]⟩,⟨2,0xc596252a9ca6317a484,0x110010001112,[.raw 2 0x35f7f57 35 0x12d02030432373235018c327330052b012a0226381d14170a150a142813141102891b]⟩,⟨2,0xb46ae087d6ce2f1fcd0c,0x110010000112,[.raw 2 0x35f7fd7 29 0x12d02053705351432192e012b0221081d04170a1402130a1202113c19]⟩,⟨2,0x6816e2bfb740ee19a264,0x10100201100,[.raw 2 0x3ddff5f 23 0x13702192d01260a1e0a1a16190a130a120a0d3c0b5013]⟩,⟨2,0x2108502852eb6f18f278,0x110100200100,[.raw 2 0x35dffdf 17 0x13302193401260a1d0a1a02190a031e0d]⟩,⟨2,0x3d8ff0dbd4c942c4d694,0x1020100101110,[.raw 2 0x1fdf757 15 0x137020c0201061936012b01261907]⟩,⟨2,0x4244404c947ccadb76d2,0x120010000111,[.raw 2 0x37f7fd5 17 0x12d020a370534021d02180211040d050d]⟩,⟨2,0x26a8477c4441906cc480,0x1011011000012,[.raw 2 0x1d75ff7 29 0x1350223342d31282d022b021f021e0e1d021a10180213021210113219]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t539.length) := [(0x27d5ac4637d6508af9c8,1,41),(0x2e0a4fe0988d715ecfa4,1,42),(0x13eb6eb678b2226cadba0,3,13),(0x1304da676d78dd4c07a8a,3,38),(0x4b362ec077afaaadfd8,3,40),(0x4cb0282a35fedf861c9a,3,41),(0x12a412878df76326abc16,3,43),(0xf0f2c6e51f1b587ada0,11,43),(0x7264b910762572f70978,13,13),(0xdeb5d42da1650c00d8,13,16),(0x68d3d7acf08d592bdac0,13,20),(0x1255f0ee60a4ae1ed2410,13,22),(0xa4376869354c4a532d88,13,44),(0x9911263de9ce5cfb130,13,53),(0x71c7eaf905a160ad258,14,14),(0x3c32ed7345954440803c,14,45),(0xe4451b509f5039b605d0,16,16),(0x438a6c42ed48af083588,16,26),(0x180d2fd7ea9916a31148,16,30),(0x7c4b243f85e7a177c628,16,32),(0x14b9173b36fcbbe271d30,16,33),(0x1325929d0cdab7dfe806,16,43),(0x19f90ba1c6903c0a71c20,17,17),(0x66248efa9f5ad0263980,17,19),(0x6dc893248b49655abdd8,17,51),(0x352698fd36dc1911aaa08,20,24),(0x2ad34a6590400ca98910,21,29),(0xd8d8cd2273e985029480,22,45),(0x6b1039fde8a01fa7d6a8,22,52),(0x99ada007a0f6333c1270,24,24),(0xf720a3cc4ae860402e4,24,41),(0x4cd4004b6c1e9e2df6fa,24,43),(0x336f31b1cec7825e8d7dc,24,55),(0x104cdd0f5e22345bfc720,25,29),(0x1990fb11bd5e0b2b50f10,26,36),(0x101f8d573e6dcecd05a94,26,44),(0x45915fb2b94aa1f3f86ec,26,52),(0x30a3154386fdbb9b1470,27,29),(0x5eff97d4fa5ca08527e0,27,48),(0x1d8082119808223a9f78,28,29),(0x238e0c2dc3f0944503ba0,28,36),(0x1ff579606157dc3541ff0,28,52),(0xa3e506b6bd070935d2c0,29,29),(0x1084a5778c9443ce15fb0,29,30),(0x6a4efdf07b0efed01120,29,32),(0x30c59eacd88d1e63cd80,29,38),(0x42b5d14ba70dc04cca8e,29,43),(0x5c059b3ce6796fb5bf018,30,55),(0x13e10e0e9cbe1246459d8,31,44),(0x25b885d04dd3d7e377b8,31,48),(0x3c597e7aec0e7d4a71c2c,31,55),(0xaa258c021785f37421d0,33,33),(0x7c7a038591df156012b4,36,43),(0x1ab2dc81eb39c3606e5e,38,44),(0x6bc804aeead16fc37a2c,38,48),(0x1c992e441d895cbdc25e,38,52),(0x63563f8e2d444ede5728,38,55),(0x23c1fa5599f0dbee4bc,40,43),(0x487a9eeb71603fc0374,40,45),(0x1142fd385fe6fdf256ac,40,52),(0x25aa5127ae58d82d8ae8,41,48),(0x22090316f764e09dd506,41,52),(0x870c0ed6966b2b5e16e0,41,54),(0x3e4fae344cda890ddd9e,41,55),(0x5c55ed04f06746a1c533,42,45),(0x2ed9443ea1f5a3fcb45b,43,48),(0x422a96c4e73706380580,43,49)]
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
theorem conclusion : AffineWireTree.Solves t539 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N539

namespace W113Vega13.C08.N541
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t541.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0xc9af1ea574e77a,0x100100111200,[.raw 2 0x37df57f 10 0x13502012c0209020606]⟩,⟨2,0xbc43403f4c4b84,0x100100211100,[.raw 2 0x37dfd5f 31 0x13502463405332330232f01260a251e231c1d021910150e140a0e0c0d6e1b]⟩,⟨2,0x1fc4389a568b350,0x1000210101100,[.raw 2 0x1ff775f 26 0x13602012901261421401d0a1c0a1b0a1a0a140a130a0d01d215]⟩,⟨2,0x1f3f2474c203d4,0x1001210101100,[.raw 2 0x1f7775f 21 0x13602090405350534052c0a240220061d020d0f0f]⟩,⟨2,0x79ac31c56d9436,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12c0209040135020604]⟩,⟨2,0x4c54d593a2d320,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13002070401310206020106]⟩,⟨2,0x4337944ebfeb6a,0x1001010211001,[.raw 2 0x1f77d7d 14 0x130020702030601330206020106]⟩,⟨2,0x3e825b6f01fa,0x100101111200,[.raw 2 0x37dd57f 10 0x135020604012c020904]⟩,⟨2,0xd033cf0a3143d0,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013102]⟩,⟨2,0x5c08f680c4866a,0x1001010101102,[.raw 2 0x1f7775f 25 0x136012e012d02090805350534052c0a240220061d020d0f0f]⟩,⟨2,0x416afa6afe6a80,0x1001010100102,[.raw 2 0x1f777df 27 0x1320130012d02090805350534052c0a240220061d020d1e030f11]⟩,⟨2,0xf9d7aff5530f8a,0x110010000112,[.raw 2 0x35f7fd7 35 0x12d0204f132058a2e1a2b0128142101fa1d14170a15028e140a130284120a110ac619]⟩,⟨2,0x431cb85f1cd96,0x1101001210001,[.raw 2 0x177ddfd 10 0x130020b020606012702]⟩,⟨2,0x114450903ca0bf0,0x110201010011,[.raw 2 0x35fddf5 21 0x5350534052c0a240220061d020d0f0f0136020904]⟩,⟨2,0x1023ae837b894,0x1001101110002,[.raw 2 0x1f5d5ff 25 0x4b323230192e022b012a01261e1d0a140a136413012d020304]⟩,⟨2,0x204af505487c4e,0x1001101111002,[.raw 2 0x1f5d57f 35 0x4f132058a2e1a2b0128142101fa1d14170a15028e140a130284120a110ac619012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t541.length) := [(0x157b72bc628d64,1,16),(0x33011ba0e74fd58,1,17),(0xb6b7a0d3bf7380,3,15),(0xe7a2e741f3c164,3,16),(0x3466bbc21aab9b8,3,18),(0x6bbad0402f53c8,3,26),(0x4efe3471805e740,3,33),(0xb17d03386c7854,3,40),(0x8c650ca7911ad4,3,41),(0x5b871255222b84,3,42),(0x8d8870997c6e9e,3,43),(0x280285871478668,9,13),(0x3c047db9c8637dc,9,20),(0x2e8746fba6a087c,9,21),(0x80446a38e403d8,9,29),(0x1097491404988ce,9,38),(0x992058bd521eb0,13,14),(0x78e4f737125e30,13,45),(0x4e250215d1980f6,13,46),(0x639d637ec844696,13,53),(0x44411c20ba9bd26,13,54),(0x48466f6c4bd81c,14,14),(0xab6381d6aab650,14,20),(0x993cf399ad83fc,14,25),(0x40047c84e07d20,14,26),(0x5b1aa7d86880b2,14,44),(0x1d621a7a591bf22,14,45),(0x43a5115b9099a8,15,54),(0x52ca6eff69ee3a,16,54),(0x8eb34023734e20,17,45),(0x2c1d2c46e5d9912,17,53),(0x1c8874578dcd188,18,44),(0x36e1319b1b9df8,20,20),(0x221e7a436a22890,20,35),(0x26f7e6efb0f7738,20,52),(0x891b85a775dad8,21,47),(0x2be6c2d4ef5cffa,24,45),(0x34d6731dc65e95e,24,48),(0x2e84a93b133eb7a,24,49),(0x24d51319829ae68,24,52),(0x467b9cf1873a84a,24,54),(0xe4dcc5f52af404,25,27),(0x16805dabece39e0,25,29),(0x24b30557307fda,25,44),(0x2f3ca6807616130,25,46),(0x1d6af9beccc628e,25,47),(0x1757009df0cc3d8,25,50),(0xb1f3f27868052c,25,51),(0x380d551ee23131c,25,52),(0x2183565b1762da,26,52),(0x8979fb14542ac8,27,29),(0x25a29733059f21c,29,29),(0x225309cf635d154,29,35),(0x250c71af59d1a0,29,46),(0x1909d63c9ca191a,29,47),(0x8c1e38ce065aca,29,48),(0x2a79f1711514e8,30,44),(0x8f09b26a8330aa,30,46),(0x21f0552e3ab219a,32,51),(0xb94b6a18cdd76e,33,45),(0x22566162bfb7a56,33,52),(0x294b5c3d715ea4,33,53),(0xcaa167144c649e,35,50),(0x4702377e5c223f2,37,44),(0x237a60cc89272f,38,50),(0x8d18345e44ebb,38,52),(0x6ff2fe61834de4,38,54),(0xa48584efd7df4,40,48),(0x442f4e5ab6cf08,41,48),(0x9fb6198c6f373,42,44),(0x3f1942193ade6a,43,48),(0x994fa82918a32aa,44,45),(0x4aa2281bbcd3454,44,52),(0x2f92b5ddf788854,47,47),(0x2ed2ff7c904b5b,47,48),(0x14f8ab3b03a802e,53,53)]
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
theorem conclusion : AffineWireTree.Solves t541 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N541

namespace W113Vega13.C08.N542
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t542
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t542.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1a94a8e9402a14cc,0x1011011000211,[.raw 2 0x1d75ff5 10 0x12c0209020606013502]⟩,⟨2,0x2116b31bcad84c32,0x100100111200,[.raw 2 0x37df57f 10 0x13502012c0209020606]⟩,⟨2,0xb30e19ea9b06ef44,0x1000110121100,[.raw 2 0x1fd775f 19 0x5350534052c0a2402200618020d0f0f013602]⟩,⟨2,0x32e8d02de0705d1a,0x1020110101100,[.raw 2 0x1fd775f 8 0x12f020c04013602]⟩,⟨2,0x2405a720c6e2dfa8,0x1121001010011,[.raw 2 0x177ddf5 8 0x136020c04012f02]⟩,⟨2,0x1518a7f66ed540aa,0x111001020011,[.raw 2 0x357dff5 19 0x1360205350534052c0a2402200618020d0f0f]⟩,⟨2,0xa576d73d06cff30,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13002070401310206020106]⟩,⟨2,0x12f5ed4e9b980b18,0x1001010211001,[.raw 2 0x1f77d7d 14 0x130020702030601330206020106]⟩,⟨2,0x7359256305840b34,0x121001010011,[.raw 2 0x377ddf5 8 0x13602012f020c04]⟩,⟨2,0x1f7f4f25a8d90cf4,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013102]⟩,⟨2,0x56b8fa3c3fa49e8c,0x1010011000211,[.raw 2 0x1df5ff5 10 0x12c0206040135020904]⟩,⟨2,0x16dd3d90d623bc3c,0x1101001210001,[.raw 2 0x177ddfd 10 0x130020b020606012702]⟩,⟨2,0x26ff6e2d33ca2b6a,0x1011010000211,[.raw 2 0x1d77ff5 10 0x12c0209040135020604]⟩,⟨2,0x6d08efe4760aeb8,0x1001010101102,[.raw 2 0x1f7775f 27 0x1320130012d020902030a05350534052c0a240220061d020d0f0f]⟩,⟨2,0xcf8f3cfd8abade6,0x1001100111002,[.raw 2 0x1f5f57f 23 0xf300a24021f021d02180214021214030f11012d020604]⟩,⟨2,0x53b701fdf7ff29c,0x1001100110002,[.raw 2 0x1f5f5ff 23 0xa300a24011d011b0118011401120a0f012d0206020306]⟩,⟨2,0x6f93501e03d2f40,0x1011011200011,[.raw 2 0x1d75ff5 23 0x5360a340530052f0525021d04150214020d1413013502]⟩,⟨2,0x6c23dfaa1550b930,0x110010000112,[.raw 2 0x35f7fd7 35 0x12d0204f132058a2e1a2b0128142101fa1d14170a15028e140a130284120a110ac619]⟩,⟨2,0x18eefa3f54c972ba,0x110010001112,[.raw 2 0x35f7f57 25 0x12d0203044b323230192e022b012a01261e1d0a140a136413]⟩,⟨2,0x1d09a71ce46e0fb8,0x1001000111002,[.raw 2 0x1f7f57f 19 0x1300203041e321e2d01290a21021d0a1b370d]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t542.length) := [(0x34a5b222f60065b94,1,14),(0xb43bff8589952398,1,20),(0x41b96065f976c72,1,42),(0x2133ae3b8b89edf00,3,13),(0x19259f49f42bfc9f8,3,33),(0xc58bf55b97f1f6,3,40),(0x3d3edd7a01bbc888,3,41),(0x421b09e689626ee4,3,43),(0x294dc54e70f67e170,9,20),(0x203a19a19792fc3c,9,24),(0x1fe51991178db74f4,11,44),(0x89a7b4dd5bfc6ace,13,45),(0x21a02eabcc84644d2,13,46),(0x8b2ef11f935ef8cc,13,48),(0x29826d35f1f007b8,13,49),(0x10f2379328a91d0d4,13,53),(0xa97e0d17950f0f0,14,14),(0x5354a73d3bd5c7b8,14,24),(0x757eb2d1a33c3e32,14,44),(0x7fa0ea00ad061aae,14,52),(0x40c08b1b671e2652,15,53),(0x27b036f4151fb89c,16,48),(0x2225542d4ee088b24,16,53),(0x1e7e83711b49cc9c,17,24),(0x677f521d9f327cb0,17,45),(0x3810aadc1750cc7e,17,53),(0xa0173d505990434c,18,44),(0x1cab048d0b2751dc,20,20),(0xf46c5574493ab0a,20,45),(0xe2aae6d5c7bb353e,20,52),(0x355ee57fb6986b9c,21,52),(0x10bf2c8a432361b88,22,52),(0x3e4aec83c6a71c40,24,26),(0x4471d146ec4e7374,24,27),(0xc1b22c03f96c2ecc,24,45),(0x18edb2bd9d5b9ac3a,24,48),(0x2a0556d429513578,25,27),(0x2f6981a1f3771190,25,29),(0xa26d47b10dca435e,25,50),(0x986c369ce0e30734,27,29),(0x10892503975bbcbc4,27,44),(0x53e309edebcc67ac,29,29),(0xdeeeb5a4700d3c,29,43),(0xcbe3996f93e8ddd8,29,47),(0x4977e29e92c5072c,29,48),(0xe7869453b0f8139c,29,51),(0x8d1c859c5b859b12,29,52),(0x23047ac14fffc70f8,29,54),(0x2f738a8a7df09594,30,50),(0x4a5c89d89529a90c,31,52),(0x412c2f6d8ac8c352,32,51),(0x7c748c8d1a2c1e72,33,52),(0x1df42b9ebc77f6c24,36,48),(0x19d9bbedb678fb871,37,44),(0x1d277ab5bbe81a649,37,54),(0x3b0fa0662f59dd34,38,45),(0x1a42c48e664c8450,38,50),(0x60d2d4c3ecf808,38,53),(0x5fd5a21fc27bc69,40,44),(0x3164211c451a4b,40,48),(0x13211f58466ad627,40,52),(0x99f3aa3bb214a43,40,54),(0x19968ae4a4790009,41,48),(0xc750985b870cdc4,41,52),(0x12d31d2bf0fb8d02,42,52),(0xdae2c6a30745ec8,43,48),(0xcbdf571b0b471a5,43,52),(0x807802bc23fecc4e6,44,45),(0xd6cb1291c6530982,44,52),(0xaa08088fd0a9bec2,45,50),(0x2c504f663c412236c,47,47),(0x1ac1987ddae88b6f4,47,50)]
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
theorem conclusion : AffineWireTree.Solves t542 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N542

namespace W113Vega13.C08.N545
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t545
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t545.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xfd64f5,0x1101021010011,[.raw 2 0x177ddf5 6 0x13502012f02]⟩,⟨2,0xe0cfa0,0x1001011210001,[.raw 2 0x1f75dfd 14 0x1350130012f0206080131020104]⟩,⟨2,0x7fdb9b5,0x1201011010011,[.raw 2 0x1f75df5 6 0x13502013102]⟩,⟨2,0x15409c7,0x1001010210001,[.raw 2 0x1f77dfd 14 0x1350130012f0601310206020106]⟩,⟨2,0x10f56eff,0x1001100110200,[.raw 2 0x1f5f5ff 16 0x13601340130020608012d0206020306]⟩,⟨2,0x7ed984c,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f0201350133012e020108]⟩,⟨2,0x1e57c4d,0x10110201110,[.raw 2 0x3dd7f57 10 0x1270201350133012e06]⟩,⟨2,0x5defca6,0x110011000211,[.raw 2 0x35f5ff5 12 0x12d02060401360134012e06]⟩,⟨2,0x82ea78b,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013102]⟩,⟨2,0xcf1fa1,0x110110200110,[.raw 2 0x35d7fd7 19 0x533052d021e021d0219021802100a0f012e02]⟩,⟨2,0x1040426,0x10120101100,[.raw 2 0x3ddf75f 6 0x12f02013502]⟩,⟨2,0xa8db3b,0x110010000112,[.raw 2 0x35f7fd7 35 0x12d0204f132058a2e1a2b0128142101fa1d14170a15028e140a130284120a110ac619]⟩,⟨2,0x27be84f,0x110010001112,[.raw 2 0x35f7f57 25 0x12d0203044b323230192e022b012a01261e1d0a140a136413]⟩,⟨2,0x29cc2d4,0x1000110101210,[.raw 2 0x1fd7777 12 0x136020134012e012d020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t545.length) := [(0x35457,0,0),(0x6ade4,0,1),(0x6af29,0,2),(0x6aaec,0,3),(0x6a695,0,4),(0x6abe2,0,5),(0x6a8f4,0,6),(0x6b0b6,0,7),(0x6a8f7,0,8),(0x6aa34,0,9),(0x6ac40,0,10),(0x6aaaa,0,11),(0x6ae7f,0,12),(0x354fc,1,1),(0x6ab63,1,2),(0x6ab4a,1,3),(0x6a78b,1,4),(0x6ac4e,1,5),(0x6aa46,1,6),(0x6ae8e,1,7),(0x6a8f1,1,8),(0x6a78e,1,9),(0x6ac34,1,10),(0x6aa22,1,11),(0x6aa47,1,12),(0x1b2a58dc,1,14),(0x18719d66,1,29),(0x238d7336,1,37),(0x4ce2c3,1,40),(0x74cb1b66,1,48),(0x99202530,1,50),(0x9488a696,1,52),(0x487c0f9d,1,53),(0x351cf,2,2),(0x6ab1a,2,3),(0x6b0b5,2,4),(0x6ae54,2,5),(0x6af22,2,6),(0x6a52f,2,7),(0x6aed9,2,8),(0x6ada7,2,9),(0x6a3f1,2,10),(0x6ab3d,2,11),(0x6a6ac,2,12),(0x35597,3,3),(0x6ab28,3,4),(0x6ab60,3,5),(0x6ab6e,3,6),(0x6ab43,3,7),(0x6ab69,3,8),(0x6ab5c,3,9),(0x6ab34,3,10),(0x6ab46,3,11),(0x6ab56,3,12),(0x2c68ec95,3,13),(0x274cbaaf,3,15),(0x221def14,3,21),(0x1036ef07,3,25),(0x884a453,3,32),(0x5a91469,3,38),(0x2fedc56,3,41),(0x94c694,3,43),(0xf479b339,3,44),(0xcb4da31,3,46),(0x58407cd0,3,48),(0x5246c126,3,53),(0x354f9,4,4),(0x6aa3d,4,5),(0x6a9e5,4,6),(0x6a8ed,4,7),(0x6ad6d,4,8),(0x6a803,4,9),(0x6af7c,4,10),(0x6af2a,4,11),(0x6aa90,4,12),(0x3536a,5,5),(0x6ad21,5,6),(0x6b0e8,5,7),(0x6a8d8,5,8),(0x6aa12,5,9),(0x6abd5,5,10),(0x6a91d,5,11),(0x6afa5,5,12),(0x351cb,6,6),(0x6a40d,6,7),(0x6a8fd,6,8),(0x6a91a,6,9),(0x6aff2,6,10),(0x6b10c,6,11),(0x6ab80,6,12),(0x43d188e3,6,29),(0x3574f,7,7),(0x6a4b1,7,8),(0x6add6,7,9),(0x6a944,7,10),(0x6a61c,7,11),(0x6ac3d,7,12),(0x35574,8,8),(0x6aaad,8,9),(0x6aee0,8,10),(0x6b0f6,8,11),(0x6abe0,8,12),(0x3543b,9,9),(0x6b19c,9,10),(0x6a9f0,9,11),(0x6a9fb,9,12),(0x1861080c,9,13),(0x35476,10,10),(0x6a894,10,11),(0x6a791,10,12),(0x356b5,11,11),(0x6a905,11,12),(0x353a2,12,12),(0x6986f2,12,43),(0x38a1d0f2,12,45),(0x1b0653e1,12,52),(0x149190d3,13,44),(0x5481468f,13,48),(0xa7e75aa,13,50),(0xcc543b4,13,52),(0x2b63c8b,13,54),(0x162601a3,14,25),(0x5b1d89,14,43),(0x8c7ceb,16,52),(0x3ce2747a,24,48),(0x1528c726,25,29),(0x292cd50,25,37),(0x321faef0,25,48),(0x181c92fb,25,50),(0xe92cd8e,25,54),(0x9210354,29,32),(0x250b52f,29,43),(0x20964ef7,29,45),(0x6477ffe,30,44),(0x1e141de,32,44),(0x298ff537,32,48),(0x2321b9,32,52),(0xd66bd9f,35,37),(0x25a05219,35,48),(0x8878edfb,35,50),(0xad40b20,35,52),(0x6841d23c,35,54),(0x1bb10f84,36,44),(0x5fe195,37,43),(0x1980fc2a,37,45),(0xce4770,38,44),(0x40ee2fb,38,52),(0x2ca6d66,43,48),(0x3d2912a,43,49),(0x554ff0a,43,50),(0x13b4954,43,54),(0x702a9980,44,45),(0x21aceb49,44,50),(0x1030a94a,44,52),(0x8beb3f4,44,53),(0x1e337276,45,48),(0xcea2b9c,47,51),(0x7982740d,48,52),(0x1fcec7c1,48,53),(0x2f57b89f,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xab0f6,![11,6,17,0,3,2,4,-25,-13,-25,-28,40,8]),(0x5a4e6,![20,25,-2,0,-38,-10,38,40,-39,2,10,12,1]),(0x15b390,![40,20,-32,0,28,-3,-8,-6,-21,21,-33,-27,22]),(0xadf78,![23,-40,-4,0,-11,-2,-5,8,7,-37,22,-24,-23]),(0x150fcd,![35,-3,-6,0,-5,-7,32,-3,-35,-13,-16,40,-9]),(0x7ec70,![8,-4,-19,0,4,38,-40,-39,-6,1,-9,14,-17]),(0x1ccd6,![7,1,-40,0,15,13,36,4,31,19,-28,-22,-28]),(0x16a28d,![32,21,-18,0,-13,15,-25,40,-35,2,-24,-37,24])]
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
theorem conclusion : AffineWireTree.Solves t545 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N545

namespace W113Vega13.C08.N546
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t546
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t546.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x21675,0x1020110101100,[.raw 2 0x1fd775f 10 0x12f020c040136020104]⟩,⟨2,37996,0x1020110101110,[.raw 2 0x1fd7757 19 0x52c0a2402200219041402100a030f0f013602]⟩,⟨2,57596,0x1001010210001,[.raw 2 0x1f77dfd 14 0x1350130012f0601310206020106]⟩,⟨2,91211,0x1001100110200,[.raw 2 0x1f5f5ff 16 0x13401320130020108012d0206020306]⟩,⟨2,8573,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013102]⟩,⟨2,71980,0x1201011010011,[.raw 2 0x1f75df5 6 0x13502013102]⟩,⟨2,39111,0x1201011011011,[.raw 2 0x1f75d75 8 0x135020304013302]⟩,⟨2,10169,0x1121001010011,[.raw 2 0x177ddf5 10 0x136020c020106012f02]⟩,⟨2,64871,0x20110101100,[.raw 2 0x3fd775f 10 0x12f020136020c020106]⟩,⟨2,72732,0x110011000211,[.raw 2 0x35f5ff5 16 0x12d020604013401320130020302010a]⟩,⟨2,94888,0x110011001211,[.raw 2 0x35f5f75 16 0x12d0206020306013401320130020108]⟩,⟨2,89453,0x1001000210001,[.raw 2 0x1f7fdfd 27 0x13002012a0129022802261e21018e1e1e1a0a140a130a0e02ca15]⟩,⟨2,23364,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x130020604052d0a22041e021d021802100a030f0f]⟩,⟨2,88282,0x121001010001,[.raw 2 0x377ddfd 19 0x13602052c0a2402200219041402100a030f0f]⟩,⟨2,27382,0x121001010011,[.raw 2 0x377ddf5 10 0x136020104012f020c04]⟩,⟨2,78483,0x110010000112,[.raw 2 0x35f7fd7 35 0x12d0204f132058a2e1a2b0128142101fa1d14170a15028e140a130284120a110ac619]⟩,⟨2,7087,0x110010001112,[.raw 2 0x35f7f57 25 0x12d0203044b323230192e022b012a01261e1d0a140a136413]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t546.length) := [(10138,0,0),(20820,0,1),(20796,0,2),(20787,0,3),(20499,0,4),(20844,0,5),(20497,0,6),(21237,0,7),(20649,0,8),(21461,0,9),(20848,0,10),(20521,0,11),(20593,0,12),(10379,1,1),(20573,1,2),(20716,1,3),(20590,1,4),(20755,1,5),(20778,1,6),(20807,1,7),(20798,1,8),(20776,1,9),(20740,1,10),(0x591826,1,11),(20576,1,12),(0x159731,1,37),(0x105b02,1,52),(0x1c62c5,1,53),(10548,2,2),(20684,2,3),(21296,2,4),(20468,2,5),(20848,2,6),(19972,2,7),(20543,2,8),(19912,2,9),(20503,2,10),(21377,2,11),(21401,2,12),(10349,3,3),(20778,3,4),(20682,3,5),(20703,3,6),(20680,3,7),(20713,3,8),(20715,3,9),(20719,3,10),(20721,3,11),(20683,3,12),(0xe1f1f,3,15),(0x1c63b8,3,37),(26816,3,40),(0x3f55e4,3,44),(0x4e4e8,3,46),(0x1affad,3,53),(10587,4,4),(20502,4,5),(20798,4,6),(20163,4,7),(20469,4,8),(20088,4,9),(20558,4,10),(21423,4,11),(21519,4,12),(10409,5,5),(20646,5,6),(20968,5,7),(20809,5,8),(20976,5,9),(20793,5,10),(20413,5,11),(20315,5,12),(10329,6,6),(20771,6,7),(20611,6,8),(21018,6,9),(20764,6,10),(20819,6,11),(20821,6,12),(10616,7,7),(21091,7,8),(21061,7,9),(20839,7,10),(19871,7,11),(19777,7,12),(0x8f9fc,7,48),(10373,8,8),(21209,8,9),(20812,8,10),(20420,8,11),(20440,8,12),(10326,9,9),(20820,9,10),(19859,9,11),(19771,9,12),(0x7e538,9,25),(78654,9,43),(10374,10,10),(20490,10,11),(20490,10,12),(10839,11,11),(21732,11,12),(10873,12,12),(0x10935f,12,45),(0x25578,12,52),(0xc186f,13,48),(0x915e4,13,50),(79001,13,52),(4008,14,25),(0x1de5d,15,48),(20491,16,17),(0x1fd15,16,44),(0x2cf8a,16,48),(0x5a06b,16,50),(10228,17,36),(37088,17,51),(7202,17,53),(0x1b668,24,44),(0x916a8,24,48),(0x1a708,25,27),(71478,25,29),(22724,25,31),(0x6a3ad,25,44),(76295,25,48),(0x2ee03,25,50),(2588,29,31),(3073,29,43),(0x45200,29,45),(25990,29,50),(0x55686,29,54),(45499,30,45),(0x40685,30,50),(24463,31,45),(0x631fb,31,54),(77715,32,49),(0x3c4b9,32,51),(82447,32,52),(0x24cf7,33,53),(0x36b77,35,37),(0x80657,35,50),(0x7cb2e,36,45),(0x1885b9,36,48),(0xb01c7,36,49),(0x8c21d,37,44),(0x25548,37,45),(9392,38,48),(15536,43,49),(0x2015b9,44,45),(0x8ea8b,44,53),(0x2f675,45,46),(0x5ea4c,45,49),(0x72688,45,50),(0x5471b,48,48),(0x5ab05,48,50),(0x52ec7,48,53),(76634,49,53),(0x4425c,52,52),(91356,52,53),(0x104f48,53,54),(0x47205,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(482,![11,5,-28,0,-28,13,-2,31,13,29,8,-38,-40]),(1817,![33,-4,-16,0,-4,2,18,-17,13,-40,-5,-7,-10]),(1225,![5,7,-7,0,14,-40,30,-2,4,17,17,-6,3]),(0x23f90,![3,-3,-2,0,2,0,0,1,-4,2,-2,0,1])]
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
theorem conclusion : AffineWireTree.Solves t546 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N546

namespace W113Vega13.C08.N548
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t548
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t548.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x3771141613ce94012c,0x110110201110,[.raw 2 0x35d7f57 21 0x52d0a22041e021d021802100a030f0f0130020604]⟩,⟨2,0x8ccd3229af43588ec,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020130020b0206020108]⟩,⟨2,0x5503784b7b4f3f0b4e,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020130020b020606]⟩,⟨2,0x39a153f8df4d587710,0x110011000211,[.raw 2 0x35f5ff5 23 0x12d02060405350530052c021d041804110a030a010f11]⟩,⟨2,0x236a8593cdc93889be,0x110110000112,[.raw 2 0x35d7fd7 21 0x5300a2d0a24021f021d021b021802100f11012e02]⟩,⟨2,0x112b0d94c0149be064,0x1001011210001,[.raw 2 0x1f75dfd 12 0x13002070206060131020104]⟩,⟨2,0x18c1b6c2a85c696348,0x1111010000211,[.raw 2 0x1577ff5 19 0x530052d021d02180210040e0a030a0f013602]⟩,⟨2,0x18ef5de898918183a0,0x1001100110200,[.raw 2 0x1f5f5ff 16 0x13401320130020108012d0206020306]⟩,⟨2,0x6f41154dfa7b633926,0x1001100111200,[.raw 2 0x1f5f57f 23 0x5350530052c021d041804110a030a010f11012d020604]⟩,⟨2,0x1d2aaebf4d63dedd6a,0x1021011010011,[.raw 2 0x1f75df5 25 0x5360f3505320a2c061d06190418020e0c0d1e031915013102]⟩,⟨2,0x2c32abbc576fba4680,0x1121011010011,[.raw 2 0x1775df5 26 0x129012801260f21051e0f1a051405130a0e3d0d01a515013502]⟩,⟨2,0x37f1faeab75670fb2,0x1101001210011,[.raw 2 0x177ddf5 12 0x130020b0206020108012f02]⟩,⟨2,0x417897f3cd2667332,0x1001001210011,[.raw 2 0x1f7ddf5 12 0x1300206020106012f020b04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t548.length) := [(0x1306f47b862d85819a8,1,13),(0x13dc0e130d102f6ee08,1,16),(0x4dde9f162f8dce8f08,1,20),(0x1077046ad60cc56d508,1,24),(0xd1da3b5f9d6612386,1,40),(0x1fb4456c94e583f9b04,3,13),(0x30fa6dbe9630801f2e0,3,15),(0x996e099712bffaf544,3,20),(0x4f64ab3bb81a1926bc,3,24),(0xa2ef006c13ecdaf300,3,31),(0x251ef10c33cbaf13b6,3,38),(0xf7af253b62caa46ba,3,40),(0x1ae9f9eb5cd49f8f16,3,41),(0x1f5cc5d640b184a1fc,3,43),(0x3c4b48db2e82a58bce8,3,44),(0x42bb22ec63880ce7504,7,44),(0x122e85f15e0c55ffec,7,48),(0xce7597bacb8114819a,7,53),(0x5bce74af706785d0d8,11,17),(0x5badddf4d790c466f04,11,48),(0x234615624c2fe3a13f2,12,45),(0x2d12f7a8c0a768b664,13,20),(0xa913b38e3739b8e420,13,24),(0x40c965d8c7afc142a4,13,29),(0x4679cf46ef9742a6c0,13,31),(0xef694bb628ab6be78c,13,36),(0xa0e8e1ea44d7657ada,13,44),(0x1cd69bc53f84d591fd0,13,48),(0x427987f0bb1df2062c,13,50),(0x235a608d373f6c1530,14,25),(0xafa41aa5b8f57b940,14,29),(0x2d21a1d4466abd1a30,14,36),(0xc388da6caabc719486,14,45),(0x1ab33cdb7451089336a,16,45),(0xb7d773af24a6c896f0,16,53),(0xdf29c6312a88c717ae,16,54),(0x2cd96eb61f67ba06ba,19,45),(0xa4fb8ecb5f57d3544,20,25),(0x1645f36efbf59ee28,20,30),(0x65359bd090a8a044a8,20,45),(0x1a03b8d8063f2f7558,20,54),(0x1a9e274247944f5e20,24,24),(0x1e6552579a4094987c,24,25),(0x2b0057f655b46fa69b2,24,48),(0x738f50f263b3f638a0,24,52),(0x152cdb42f7be63a3240,24,53),(0x6ffe46ace48afbaf38,24,54),(0x930d0b049a4914ea04,25,44),(0x106ae283f977d5f51e,25,48),(0x532b02debfc6b1be0,29,29),(0x697e51472c72f339fc,29,32),(0x3fae91879bd1a0fea,29,43),(0xcda1ae884392c608,29,44),(0xbedfc82b65b75d60d8,29,45),(0xaa0a7d77c43d35da76,29,48),(0x23d1fe028fe36f79a8,29,51),(0x21a2c89b8ffde8726c,29,52),(0x15b51b79f270a9f912,29,54),(0x2b2fd73bf7eeebab82,31,44),(0xa60d4a74dec6970366,31,53),(0x216b00fdae38642be0,32,36),(0x1c0b26a50a98599d64,35,36),(0xfea58f0b3152f4af34,35,50),(0xca0b43c7f59c06818c,36,48),(0x3fc1d9ef7a0b4857cc2,36,52),(0x51ecc7305b27b024234,36,53),(0x52eaf69128383c3d1f,37,53),(0x4d5d5a521866ee57ac,37,54),(0x1015771aaaa2c5cfc,40,48),(0x98a567892465f4bc4,43,50),(0x92e523e8da26536daf,44,45),(0x254e5bf94cd3c40164b,45,53),(0x45f0e8ef35ea72ed8e,50,52),(0x4f2b7e5996a7a865d9,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7318acf62b5606c060,![4,-2,-1,0,-1,0,2,0,0,-4,-1,1,-1]),(0x43888cebcd15ef5b74,![4,0,-1,0,-1,1,2,-2,-1,-2,-2,-1,-3]),(0xe822f4d879c26d8c,![1,-3,-13,0,-20,11,-7,18,-5,9,25,-40,-19]),(0x2f66788378256c9f60,![1,-4,-1,0,2,2,-1,-1,-2,2,-3,-2,1])]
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
theorem conclusion : AffineWireTree.Solves t548 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N548

namespace W113Vega13.C08.N549
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t549
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t549.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x56941e7a6504,0x110110201100,[.raw 2 0x35d7f5f 12 0x12f020b0401300206020106]⟩,⟨2,0x15c71135af78,0x110111000112,[.raw 2 0x35d5fd7 19 0x1e321e2d01290a21021d0a1b370d0130020304]⟩,⟨2,0x166c790c9a78,0x110111201110,[.raw 2 0x35d5f57 27 0x12a0129022802261e21018e1e1e1a0a140a130a0e02ca15013002]⟩,⟨2,0x275faecde5d8,0x110011000211,[.raw 2 0x35f5ff5 23 0x12d02060405350530052c021d041804110a030a010f11]⟩,⟨2,0xaaacde64698,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020130020b0206020108]⟩,⟨2,0x346d48812ee4,0x1001100110200,[.raw 2 0x1f5f5ff 16 0x13401320130020108012d0206020306]⟩,⟨2,0x4e69706ca548,0x1001100111200,[.raw 2 0x1f5f57f 23 0x5350530052c021d041804110a030a010f11012d020604]⟩,⟨2,0x3291b938c564,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13002070401310206020106]⟩,⟨2,0xa2c5b250c9c,0x1001010210011,[.raw 2 0x1f77df5 25 0x1936012b3222021d021a16190a180210280150130131020604]⟩,⟨2,0x48179a44ea8,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013102]⟩,⟨2,0x9ef1242c9a8,0x110010000112,[.raw 2 0x35f7fd7 29 0x12d0205351932232e052c012b02210c1d06170c1402130c1202114b19]⟩,⟨2,0x3c36c23e04fc,0x1021011010011,[.raw 2 0x1f75df5 21 0x535052c021d02190218040d0a060a030a11013102]⟩,⟨2,0x12823aa0ddf8,0x1121011000011,[.raw 2 0x1775ff5 21 0x1360206042835012b0a2008180214080d28012d0f]⟩,⟨2,0x189635ae3df4,0x20100111100,[.raw 2 0x3fdf55f 21 0x2835012b0a2008180214080d28012d0f0136020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t549.length) := [(0x2434bb56380d0,1,17),(0x47f669fcce0,1,20),(0x1d06a59542f50,1,24),(0x13b557d726960,1,26),(0x13cccc00b06d8,3,13),(0x2ffb114b1360,3,14),(0x1bd9688679340,3,15),(0x683441de3608,3,20),(0xc719ffb218b8,3,24),(0x6ec3c9a45d70,3,31),(0x1b4aa8b4bd58,3,38),(0x105a0b0814a8,3,40),(0x27de9c9d5d84,3,41),(0x429ca39055b8,3,43),(0x2ddba6489edb6,3,44),(0xfa2f62c605d4,6,54),(0x1d3c44359494e,7,44),(0x5ac2387959bb8,7,53),(0x198c2d08dc98,11,17),(0x33e83e27e9e0,13,17),(0xa8ffc5e44220,13,24),(0x22450cab0a08,13,29),(0xb6c4fa4f2f38,13,44),(0x3d1a2db37b74,13,52),(0x92c3be55d8c6,13,53),(0xc1d24ecdca98,13,54),(0x1d7089214ac8,16,45),(0x3278138a0486,16,52),(0x103992cac778,17,17),(0x1d9286eab910,17,32),(0x3bbb09ce2a48,17,36),(0x7207e8b98c0c,18,45),(0x536d0bea8068,24,24),(0x54a7e44b90e0,24,25),(0x2c3c63c03ad4,24,44),(0x1fc46d73fb6c0,24,48),(0x153034153a0,24,52),(0x1432e89037da6,24,53),(0x399610e6a858,25,25),(0xb25ba40f6110,25,29),(0xc9f2d423b2de,25,44),(0x8b2b023f4a90,25,50),(0x6190b6e0263c,25,54),(0x97505f322a8,29,29),(0x52d8eb109e0,29,30),(0x1f7c5bdcd738,29,32),(0x8863dac9d710,29,36),(0x8664f723716,29,43),(0x6f36f7b6e318,29,53),(0x20f1d4afb112,30,44),(0x11835704348ba,30,53),(0x2a0603db52bc,31,44),(0x11d835b54158,31,45),(0xe69d3f04358,31,53),(0x12eec9e9f07d0,32,36),(0xf06f10bd2ac0,33,36),(0x41b39dec8fa0,33,54),(0x82ad193e104,36,43),(0x2d8ec06413ffc,36,45),(0x16a657af4326a,36,52),(0x24b7dcb266f06,36,53),(0xcbcbadd8bea,38,48),(0x1e45c83858c,38,52),(0x983e74df0f3,38,53),(0x244587344c16,43,48),(0xfa1d16c444f,43,50),(0x2934fc1b662,43,53),(0x3223668f050,43,54),(0xddfd4a1d7d26,44,45),(0x3af451f7b513,44,50),(0x62a418014d97,44,54),(0x14220ac69f43c,45,45),(0xb71142529828,45,48),(0x2691189ba8492,45,50),(0x23035004d1b5d,45,53),(0x2171945cf7840,45,54),(0x2c16a2dd03e4,48,52),(0x167cc08a823ab,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t549 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N549

namespace W113Vega13.C08.N552
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t552.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3210fa0,0x1101001210011,[.raw 2 0x177ddf5 12 0x130020b0206020108012f02]⟩,⟨2,0x1cb752b,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x13002060405320a22021f041e021802100f0d]⟩,⟨2,0xfb69091,0x110010000112,[.raw 2 0x35f7fd7 21 0x12d0205300a2e0a24021f021d0217021402110f11]⟩,⟨2,0x42edb9d,0x110010001112,[.raw 2 0x35f7f57 23 0x12d0203040a300a24011d011b0117011401110f060a11]⟩,⟨2,0x17a2741,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13002070401310206020106]⟩,⟨2,0x48859cb,0x1001011210001,[.raw 2 0x1f75dfd 12 0x13002070206060131020104]⟩,⟨2,0xcca29a8,0x1121001010011,[.raw 2 0x177ddf5 10 0x132020c020606012f02]⟩,⟨2,0x258f94e,0x1001100111002,[.raw 2 0x1f5f57f 23 0xf300a24021f021d02180214021214030f11012d020604]⟩,⟨2,0xd0b546e,0x1020110101100,[.raw 2 0x1fd775f 10 0x12f020c040132020604]⟩,⟨2,0x10a425,0x1001011210011,[.raw 2 0x1f75df5 26 0x19340329022614210a1e1e1a6e190a1714150a1302de15013102]⟩,⟨2,0x873c72,0x110111201110,[.raw 2 0x35d5f57 29 0x1934032a022902280426322101de1e281a0a160a140a13049217013002]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t552.length) := [(0xe1d66,0,0),(0x1c3f7d,0,1),(0x1c3eb8,0,2),(0x1c3f11,0,3),(0x1c3c21,0,4),(0x1c3f5d,0,5),(0x1c3c69,0,6),(0x1c3987,0,7),(0x1c4087,0,8),(0x1c3a92,0,9),(0x1c3c2d,0,10),(0x1c416e,0,11),(0x1c3d2e,0,12),(0xe1e7a,1,1),(0x1c380d,1,2),(0x1c40ad,1,3),(0x1c3e09,1,4),(0x1c374b,1,5),(0x1c458e,1,6),(0x1c4434,1,7),(0x1c3b55,1,8),(0x1c44bd,1,9),(0x1c42c2,1,10),(0x1c3a27,1,11),(0x1c36d7,1,12),(0x5ec112b,1,14),(0x229c8178,1,24),(0x1f0b8dc,1,31),(0x2b6ba34,1,44),(0xe20cd,2,2),(0x1c3c1a,2,3),(0x1c408e,2,4),(0x1c38ab,2,5),(0x1c3b4c,2,6),(0x1c41ef,2,7),(0x1c3646,2,8),(0x1c3dcb,2,9),(0x1c3f27,2,10),(0x1c3c02,2,11),(0x1c3d7d,2,12),(0xe1d67,3,3),(0x1c3e99,3,4),(0x1c3b55,3,5),(0x1c3d79,3,6),(0xe7b75610,3,7),(0x1c3d75,3,8),(0x1c3ebd,3,9),(0x1c3c36,3,10),(0x151ad4dd,3,11),(0x1c3f1c,3,12),(0x6306f8b,3,13),(0x33771e4c,3,16),(0xdf7a5455,3,36),(0x31eeeb3d,3,37),(0xfee4d6,3,40),(0x3c988c2,3,48),(0xe0e440e,3,50),(0x4720e80,3,52),(0xe1e24,4,4),(0x1c3e4d,4,5),(0x1c396f,4,6),(0x1c3c1a,4,7),(0x1c3b3e,4,8),(0x1c3bc5,4,9),(0x1c3c79,4,10),(0x1c3fda,4,11),(0x1c4025,4,12),(0xe1f9d,5,5),(0x1c3faf,5,6),(0x1c3dc5,5,7),(0x1c3efb,5,8),(0x1c3e0a,5,9),(0x1c3e79,5,10),(0x1c3798,5,11),(0x1c3aa2,5,12),(0xe1e7f,6,6),(0x1c3ac5,6,7),(0x1c40ff,6,8),(0x1c3f02,6,9),(0x1c3bba,6,10),(0x1c3e0f,6,11),(0x1c4054,6,12),(0x425ab89f,6,24),(0x1255914c,6,29),(0x178bb5aa,6,37),(0x2842b741,6,45),(0xabecfe1f,6,52),(0xe1cee,7,7),(0x1c4083,7,8),(0x1c3b45,7,9),(0x1c3a7e,7,10),(0x1c428d,7,11),(0x1c4173,7,12),(0xe1da6,8,8),(0x1c4275,8,9),(0x1c3f20,8,10),(0x1c3789,8,11),(0x1c3ce1,8,12),(0xe1e42,9,9),(0x1c3ad2,9,10),(0x1c4171,9,11),(0x1c3cb4,9,12),(0xb2e7798,9,13),(0xe1d0e,10,10),(0x1c413f,10,11),(0x1c3fc6,10,12),(0xe1c55,11,11),(0x1c3aaf,11,12),(0x854768f,11,44),(0xb4ed4014,11,51),(0xe1c56,12,12),(0x78a45f8,12,48),(0xf238fc,13,17),(0x80d1f44,13,31),(0x3fd5a2b2,13,48),(0xa526b72,14,25),(0x145a8e4,14,44),(0x1e7cc92a,14,50),(0xd9baaf3,14,51),(0x21db0e8,16,17),(0xdc492a4,16,44),(0x72f101,16,51),(0x3413d16,17,25),(0x28999d8,17,36),(0x4890d67,17,44),(0x119a1406,17,45),(0x11c35adb,17,50),(0x1ef33c63,24,35),(0x111f9ae5,24,44),(0xa9230a6,24,46),(0x96859d2,24,48),(0x30d699d,24,50),(0x7d914c0,25,29),(0x40583d3,25,31),(0x1d96812,25,48),(0x37ad87,25,49),(0x4142d80,29,29),(0xe47e661,29,52),(0x781572,30,31),(0xa4d42cd,30,44),(0x2f03a24,30,49),(0x21d21354,31,50),(0x1bc26ab,36,46),(0x9842af41,36,48),(0xf1628d,37,46),(0x204c9856,37,51),(0x60c5d3,38,44),(0x5beb23,38,45),(0x7a24b9,38,48),(0x186b7e9,40,48),(0x3a9c59eb,44,45),(0x27f72ebb,44,52),(0x412ffde,45,51),(0x5410845a,46,52),(0x5381d02,49,51),(0x11ef219f,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x244f1,![8,0,-24,1,-8,0,6,12,15,21,16,-40,-11]),(0x16e183,![3,7,3,-2,21,-40,6,-10,-7,26,18,10,6]),(0x1220ac60,![0,0,2,-1,-3,-2,4,3,0,-2,3,2,-3]),(0x132981,![7,-3,21,-1,22,-33,-2,-6,-31,-4,10,40,-17]),(0x102e06,![23,-20,-40,3,32,-10,12,-29,17,0,0,-8,-17]),(0x36670,![17,-22,-15,0,-6,-3,5,26,-40,28,15,-21,3]),(0x23982,![19,40,-6,-37,15,-20,-8,-3,-5,16,-19,-10,28]),(0x9ba02,![8,20,-18,-5,4,-15,18,11,1,40,2,-11,-13]),(0x2e1141,![12,5,2,-2,-12,8,-21,25,-23,2,-7,-40,32]),(0x22c8d,![19,-37,-16,-4,33,-31,30,23,-11,8,14,-17,-40]),(0x138747,![1,-25,-20,0,-18,40,2,-9,14,-12,0,-13,-18]),(0x24bfd,![4,40,-31,7,-15,-5,25,0,23,23,10,-7,-8]),(0x1421b3a,![1,-1,-3,2,4,1,-1,-3,0,3,-3,0,1])]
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
theorem conclusion : AffineWireTree.Solves t552 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N552

namespace W113Vega13.C08.N553
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t553
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t553.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x23415e9d54ea618fb27c7610,0x1001100111200,[.raw 2 0x1f5f57f 25 0x53405330530052c021d041804110a0914031413012d020604]⟩,⟨2,0x197e11c6a2e0648ac941400e,0x110011000211,[.raw 2 0x35f5ff5 25 0x12d020604053405330530052c021d041804110a0914031413]⟩,⟨2,0x8ea01cfaa6cb2ebbdea09d2,0x110110201110,[.raw 2 0x35d7f57 19 0x5320a22021f041e021802100f0d0130020604]⟩,⟨2,0x17e7da24b3e5f59123cf448,0x110110001112,[.raw 2 0x35d7f57 17 0x5320530061f021802100a0b0130020604]⟩,⟨2,0x247a0276832573805d9db62,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020130020b0206020108]⟩,⟨2,0x86fce4ef2179114b648fcda,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020130020b020606]⟩,⟨2,0x18cd26daeac7de63d8ba94aa,0x110010000112,[.raw 2 0x35f7fd7 25 0x12d02053405330f2e052c021f041d06170214041202111e15]⟩,⟨2,0x12ea4884c623485fab30c62,0x110010001112,[.raw 2 0x35f7f57 21 0x12d0203040534052c021d02190217021202110a0f]⟩,⟨2,0x1373b503bc9eadf411b2dc22,0x20110101100,[.raw 2 0x3fd775f 10 0x12f020132020c020606]⟩,⟨2,0x2105b33b7cc574464e5706dc,0x1020110101100,[.raw 2 0x1fd775f 10 0x12f020c040132020604]⟩,⟨2,0x513cac42e038266561f2d84,0x1101011210011,[.raw 2 0x1775df5 25 0x192d01260a1e0a1a16190a130a120a0d3c0b50130134020304]⟩,⟨2,0xe10f1345a8fc8f6526c161e,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x13002060405320a22021f041e021802100f0d]⟩,⟨2,0x7e2f711cd707e2f2b22c402,0x1001000110002,[.raw 2 0x1f7f5ff 20 0x13002012902260a214c1f0a1a0a160a1301a50f]⟩,⟨2,0x9e698b8b65f093f72d10df6,0x1001000111002,[.raw 2 0x1f7f57f 29 0x13002030419330d2b012a0129012604a624141f781e781b780e04f115]⟩,⟨2,0xfea29c801ab3c1863f1b88,0x1020110100100,[.raw 2 0x1fd77df 14 0x134020c02070601320206020306]⟩,⟨2,0x74bb813d641b025dae9897e,0x1021011010011,[.raw 2 0x1f75df5 21 0x534052c021d02190218040d0a0614030a11013102]⟩,⟨2,0x1147964a55d5c3156053d02,0x1101001210011,[.raw 2 0x177ddf5 12 0x130020b0206020108012f02]⟩,⟨2,0x57c1857972b21a2df9b1ca2,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013102]⟩,⟨2,0xd281971ea80736cd155be5e,0x1121001010011,[.raw 2 0x177ddf5 10 0x132020c020606012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t553.length) := [(0x1193c8f6e07bc09f349ca5158,3,13),(0xedddd8b198a511d87ca77c90,3,15),(0x14198e428159b1839ae7fb2f8,3,16),(0xb742f7613824c1e8c3cac9ac,3,23),(0xad6b9ee846f9dc44aaac448,3,25),(0x570e52360e9ffae26973aac,3,41),(0x12038e68d0db7628f80f4e3c,3,43),(0x48fb5af7e975d28a9541a77e,3,44),(0x2e1ad1454b108f3f66e4abc0,6,29),(0x41b641f535f4523b40636d58,6,31),(0x2367009a86164f5fbf2da320c,7,48),(0x104332c44768b769c8e441136,7,52),(0x703cdb891773bece272ab178,11,44),(0xdb345a139666d8241054ae20,11,51),(0x144a57c9a09edc06e4291c976,11,52),(0x50dccc3d38a79a75357452c8,12,24),(0xa0b4143b5ee04cbe0e101e2,12,43),(0x36be1dd7b62b682598c131f4,13,14),(0x1bd9b99f73620a0dee9914c0,13,24),(0xe6f031ad59894c853453e86,13,44),(0x16569159b7183615b418d7c,13,48),(0x33dbd125de6ff973552a3a66,13,50),(0x246face240aea2a3d9925f72,13,51),(0xb45018d538941b17e16e70,14,17),(0x13e0b4d37de25654db91f6c0,14,24),(0x3a77ae6d319186814c1f704,14,45),(0x29d8503a900b0541fb54e47a,14,51),(0x1375d8dbae2f10ba3ecd6,16,43),(0x10fd313272ec88f600fe8f8,16,44),(0x2cd8d6c6bb3280480f0b3b74,16,45),(0x379f7d17a2ac1c2db6f876d0,16,51),(0x29fff10729e9977ec017baa4,16,52),(0x1ae8d984593e99bb4a01514,17,24),(0x4ab19490a0a671af86ac530e,17,50),(0x9e1324158224d0f46a27660,20,24),(0x17f6ff3a9b2af8289773c08c,23,25),(0xe2ec9a51734e769bba217650,24,35),(0x329622946d3b91b5fc0bdca,24,38),(0x10725beaae1ccd2739fd1c92,24,48),(0x552744469c08e3316570a4ec,24,50),(0x91854a1834a3d22c38e46f32,24,51),(0x1c1a1df049078ce44a576f48,24,52),(0x40b3829ab409e984b918358,25,31),(0x1bf63c8c35a1c8cbfa897a2,25,40),(0x2b9bba74fd35b97a63121b44,25,44),(0x147a55bf13a9a9e84d78dc6a,25,48),(0x2344618579e20952993c614,29,29),(0x492d51c38ae49943708b87f4,29,50),(0x2e8ad9cf08ac73c0074feb9a,29,51),(0x7bfd2b4d5349913ee711414,30,31),(0xcb16336ec25e354d6313be8,31,32),(0x31a48315c8a515cf9d1f034c,31,35),(0x2d6ace00b56650efe8fb0328,31,45),(0x24e591bdf02a6f6e7b52486,31,52),(0xd2d66aa325afa43d22bc31e,32,37),(0xbc86c13fe49fe0587e37d5f4,35,36),(0x24c41df712260073087e055c,35,37),(0x23d567bf73944dc19fa606e,36,43),(0x535f032238d863ae38cfb678,36,46),(0x72966bc4fb9654dba31110c6,36,50),(0x125135f4873ec0452c404b422,36,52),(0xc9e8102e12c36daf46d3d9,37,43),(0x204dd0b43c08dde9318cf18d,37,45),(0x1006e55915c976c73ff8c13e,37,51),(0x1c788eef1920992ed5712c37,37,52),(0x1d3a6d126e9e92687cec7e7,42,45),(0x943f53598266780f34417312,44,45)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6c2c5cbea1b5bc6004655dc,![2,-4,-1,0,2,-2,0,-3,1,-3,0,4,3]),(0x2c689f2b9fc2287e2fb594,![6,26,3,0,0,-2,40,-10,9,2,-24,29,-9]),(0x5b652bdd4b847522cfa7e8,![24,-14,-16,0,30,-40,22,-17,26,1,3,8,-32]),(0x1575f9a874a6e4a43ba6c5f4,![2,0,-1,0,1,1,2,-2,-2,-1,-3,4,3]),(0x5053074673162bc7859cac,![22,40,10,0,-25,-29,24,26,-22,-16,21,7,-4])]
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
theorem conclusion : AffineWireTree.Solves t553 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N553

namespace W113Vega13.C08.N556
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t556
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t556.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x9807038326e298c360,0x1101021010011,[.raw 2 0x177ddf5 6 0x13402012f02]⟩,⟨2,0x1a54efd9a285c266cd0,0x1121001010011,[.raw 2 0x177ddf5 10 0x132020c020606012f02]⟩,⟨2,0x1f629653f2769767638,0x1001010210001,[.raw 2 0x1f77dfd 25 0x19333230192d012b0128141914180a10641101310206020106]⟩,⟨2,0x43e18a96fb6949d748,0x121001010011,[.raw 2 0x377ddf5 10 0x132020604012f020c04]⟩,⟨2,0x9d7e005f9a5537bc4,0x1121000010011,[.raw 2 0x177fdf5 10 0x132020c04012f020604]⟩,⟨2,0x8120274bf46623248c,0x110010001112,[.raw 2 0x35f7f57 23 0x12d0203040a300a24011d011b0117011401110f060a11]⟩,⟨2,0x4d4c74e577436c1878,0x1000100111102,[.raw 2 0x1fdf55f 27 0x5310a30052e052c14240221021f021a021802110f150133020104]⟩,⟨2,0x4cfc9514a0b2022834,0x1001000210001,[.raw 2 0x1f7fdfd 25 0x130021935032a022902280326282101b41e281a0a1403a913]⟩,⟨2,0x255d51bc4872973090,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x1300206040532052d0527041e0218021202100f0f]⟩,⟨2,0x4cfb983e066938cbf8,0x110011001112,[.raw 2 0x35f5f57 23 0x12d02060203060a300a24011d011b0118011401120a0f]⟩,⟨2,0xdb502fd1d0b9740e8c,0x1020110101100,[.raw 2 0x1fd775f 10 0x12f020c040132020604]⟩,⟨2,0x42cd729f6b868bff88,0x110110201110,[.raw 2 0x35d7f57 21 0x532052d0527041e0218021202100f0f0130020604]⟩,⟨2,0x7a829a2f58b8de82bc,0x1001000111102,[.raw 2 0x1f7f55f 14 0x130020302020601330224020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t556.length) := [(0x5e630f9814638de6e88,1,17),(0x95dac80b0a0b2d80288,6,25),(0x33f23e3777ac664a08,6,27),(0x69bba0bfbbc51e235a8,6,29),(0x2acca7f6e9068c862ec,6,50),(0x12f3939b4017d2fe9fe8,6,51),(0x3362916af5db10aa14,13,44),(0x2a439d65a93ff217b28,13,48),(0x3917a56e25adfe85792,13,53),(0x2fa7f140e2f8ec8e72,14,44),(0xd3131fd90d7427b418,16,36),(0x5d931197286fa7acd8,17,17),(0x20a76f308bca2f3315c,17,24),(0x1a04a8599e2b5af9fb8,17,25),(0x30816d08a692cae718,17,29),(0x224f7387bf7cc2797e0,17,32),(0xd6fc9519c2e9349e0,17,43),(0x3ec961830119b73967a,17,44),(0x46eb206c09301a0f4d0,17,50),(0x33d6d44c3d52dcfd498,17,53),(0x1f5b4897671d554d0b0,19,36),(0x54d814eb19f9b85200,20,20),(0x61301cdf4d63bc0ff8,20,25),(0x3fa4857493f758a0246,20,44),(0x9a3a54cc805e2ed450,20,48),(0x186a6ac1ece398581c,21,53),(0x1567d5b139d23979a6,22,44),(0x3481ceecc4ff68761ee,22,53),(0xe372c095e3e537884,23,24),(0x24660bd877d73995168,23,48),(0x1b22ec643dbb0154dc0,24,29),(0x1df0f72fdd21f4ffa00,24,31),(0x15cfdd4c147ec968d88,24,36),(0x2140d20947c8d29012,24,42),(0x774c54008e6ab1740f0,24,46),(0x2615f2453fd6fe6cba,24,47),(0x52965980edacc52c290,24,48),(0x10680017b0e8757fa6e,24,49),(0x54d557b1d43910ce76,24,51),(0x7c62c0ba8d8c385cf8,25,27),(0x847e5d427b40af61d8,25,29),(0x94cc858f34c47b7f7c,25,48),(0x21d0b1dde160060c9d0,25,49),(0x242c621a72ba886c2aa,26,44),(0x21e37e6b6e3565b0f90,29,29),(0x6beabc2f6c7fe3ac,29,38),(0x1119467412bb00e21dc,29,44),(0x782e8df4c75f84c164,29,48),(0x18055a8f2159859eeb0,29,51),(0xb2e213521b7b4047aa,29,53),(0xb49a611d77d631c1c,31,38),(0x33d26494859edf02708,32,49),(0x163246f1cef90678e0,33,38),(0x488ea28fe2358d7694,33,48),(0x2767591da032939c0e8,33,53),(0x139657e1c3748215fe8,36,36),(0x7d930244bc36690a38,36,43),(0x1b8fb26b6553985c28c,36,48),(0x6e7b316792fa8ae98b4,36,49),(0x2d79d9431b7daaf0a7,38,44),(0x223acf69d26d14ebc,38,48),(0x487dd5410209a5ba0b,38,53),(0x4c71bbd3ffa666f8e6c,39,51),(0x24e3df534644e794a1,40,44),(0x10a264a7fe3c2ca3cd,40,53),(0x6469c7195529b1a674,41,48),(0xaac43bf5b97a8dd06,41,53),(0x48d8ab691c79687b23,42,44),(0x36ea24975372cf8fbe,42,53),(0x27ffde469fc8b4666,43,43),(0xc6a3688028f8ce127e,43,44),(0x555cca925289c10084,43,48),(0x29af67329537c1c548,43,49),(0xa429af4071ea18aa0a,43,51),(0xc34893c4de152ca62d,43,53),(0x30d4df76e7a0ae34552,44,50),(0x31139fb3946fddd916a,47,47),(0x1675dfbf958884ecbe4,47,51),(0x16b49c404bd797863be,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t556 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N556

namespace W113Vega13.C08.N560
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t560.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x7ef0486735b681311b38e4,0x12011000011,[.raw 2 0x3df5ff5 17 0x1380205320530021f0218041102100a0d]⟩,⟨2,0x14e05d79bdc7fd184b48d48,0x110010000211,[.raw 2 0x35f7ff5 23 0x12d020a380530052c0a240220021806110a030a010a13]⟩,⟨2,0x17b507e96d8145e7966d392,0x11011000012,[.raw 2 0x3d75ff7 27 0x138021931019630192c0b2b012a461f0a1a14125a115a1001fa15]⟩,⟨2,0x982a72bced7f6a23c63684,0x110010000201,[.raw 2 0x35f7ffd 23 0x136020a380530052c0a240220021806110a031e010a13]⟩,⟨2,0x60141aa2e2c1870676bafc,0x110010000102,[.raw 2 0x35f7fdf 23 0x1360205380a2e0a240221021802140213021214010f13]⟩,⟨2,0xdfbea10282065bbbff1b8,0x110010001102,[.raw 2 0x35f7f5f 23 0x136020304053805300a24022102190214021302110a11]⟩,⟨2,0xaf7143f840010b24a37424,0x1010010000112,[.raw 2 0x1df7fd7 27 0x12c02193814371931012b0f27041e021d021a0218141208113217]⟩,⟨2,0x207c0b67883aac91fc8f7c,0x110110200110,[.raw 2 0x35d7fd7 23 0x5370f350532052d021e0213021104100a011413012e02]⟩,⟨2,0x99d7141d204d08aaeb2ae,0x110110201110,[.raw 2 0x35d7f57 30 0x463719324631012b46271e1e0a1c0a1b0a1a0a183a1001f0170130020604]⟩,⟨2,0x29f7150c4b5862c4ac9e3e,0x11011001012,[.raw 2 0x3d75f77 21 0x1380203041430142d022b012a282412110a102d0f]⟩,⟨2,0x14639f976037e210696fa98,0x121001010011,[.raw 2 0x377ddf5 10 0x132020604012f020c04]⟩,⟨2,0x91b443a07082de2eff90e,0x1120100110100,[.raw 2 0x17df5df 25 0x53505320530052c0a24022004110210020d0a130138020304]⟩,⟨2,0x455955e709731ba6fa50b8,0x1101021010011,[.raw 2 0x177ddf5 6 0x13402012f02]⟩,⟨2,0x66ff509cb1eba067b4ac00,0x1121001010011,[.raw 2 0x177ddf5 10 0x132020c020606012f02]⟩,⟨2,0x36fb972a28cd4d8a40a134,0x121001011011,[.raw 2 0x377dd75 12 0x13202060203060135020c04]⟩,⟨2,0x9d40c6a23c212c2786900,0x1101021011011,[.raw 2 0x177dd75 8 0x134020304013502]⟩,⟨2,0x7594097790c931c1cb5e3a,0x1001011210001,[.raw 2 0x1f75dfd 38 0x3a93632356433323003a92e322c0f2b0d2a2026642404a61901aa1728110e881b0131020104]⟩,⟨2,0xa56ad103504f4aaaf160d4,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020130020b020606]⟩,⟨2,0x3221c076d09f5a5f5492fa,0x1011210011,[.raw 2 0x3f75df5 29 0x193814371930012b0f270e1e021d021a0a190218081132170131020c04]⟩,⟨2,0x5a447cc05ec7924aff292,0x1101001210001,[.raw 2 0x177ddfd 10 0x130020b020606012702]⟩,⟨2,0x377a1c082a2e8fb2ffc07e,0x10211000011,[.raw 2 0x3df5ff5 19 0x13802240405320530021f0218041102100a0d]⟩,⟨2,0x13581aebcf80d1a07c6206,0x120100110100,[.raw 2 0x37df5df 27 0x5370a350a320530052c0a240420041102100f130138020c020306]⟩,⟨2,0x61fead470cf225972aed7c,0x120100111100,[.raw 2 0x37df55f 26 0x19323731012b20200c1d0c1a0a180a100c0f0187130138020c04]⟩,⟨2,0x88366cb7f380f554c78534,0x1100100111102,[.raw 2 0x17df55f 27 0x1931019630192c0b2b012a461f0a1a14125a115a1001fa15013802]⟩,⟨2,0x651cd8f6ca864bfbe4c138,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x130020604463719324631012b46271e1e0a1c0a1b0a1a0a183a1001f017]⟩,⟨2,0x96655b20b9158f92d15b06,0x1001000210001,[.raw 2 0x1f7fdfd 27 0x13002012a0229012802261e21018e1e1e1a0a140a120a0e02ca15]⟩,⟨2,0x5a6dce848bfbb93537a564,0x1001000110012,[.raw 2 0x1f7f5f7 23 0x1300201041933192f192c012b01261e1f0a120a114b11]⟩,⟨2,0x26ead97cd575d0ac141b46,0x1001000111012,[.raw 2 0x1f7f577 31 0x1300203020106019635019633072b012a012602ac24461f3c113c0e02c513]⟩,⟨2,0x9ca0fb1ce2106548d774e,0x1020110100100,[.raw 2 0x1fd77df 12 0x135020c0401320206020306]⟩,⟨2,0x378031962878b113825a2,0x110100201110,[.raw 2 0x35dff57 38 0x13102010403a93632356433323003a92e322c0f2b0d2a2026642404a61901aa1728110e881b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t560.length) := [(0x739e87c1a4925a775ade1c,1,38),(0x595c0b592227f77f05ce38,1,41),(0xf623a637e82245405848ea,3,40),(0x3aa95ca00a24fbbfae0eaa,3,41),(0x9f8c72e80295e6d05e8680,13,14),(0x13cf7d4994bf6de8d59bbac,13,17),(0xfa7e92e0744daac7f13ea4,13,33),(0xd647937e2ce36c507670a,13,43),(0x2ce2aacc8e2ef01eae7412,14,44),(0xd10fbb86c86e39cefeda8,15,43),(0xaad4b71d16c5433c3c1036,15,49),(0x1b226a461e2603a8adee8b4,16,16),(0x35d7ce3d10f2299b0ff134,16,43),(0x1fe3b687aaabf876ba989ce,16,49),(0x1760339e5866b66e62daa68,17,17),(0x14dd3506c29441ced1d82b4,17,19),(0xa00b615c34553fd240898,17,43),(0x8ee8f3fa3d247b476eaade,17,50),(0x200da962df8754f5210134a,17,55),(0x1703e75f3f9acb6fb4afd0,18,43),(0xbe389a1ba3157b3feff19e,18,55),(0xa7dcd8ab158175dd385886,19,50),(0x15356e8e6140a6db1a7a28,20,24),(0x72d97d333b28904e4be3f0,20,30),(0x319f990271686db0e98f4,20,31),(0x2b426dc007acbcad7b3a40,22,24),(0x25315df96c0d3799fccf90,22,25),(0x1558b39599fe7e783538fc4,22,44),(0x1f0f73417a5375073d06080,22,52),(0x1af5fbdb12facea1ed2c6e8,22,55),(0x2dd41f6f64414057cc330a,23,48),(0x1bcc6115f9f01c66012432,23,50),(0x7e476e577229623bd9f50c,24,26),(0x5f203f193ef91e943d51e0,25,48),(0x18d9fde9e1dc168f6724aa4,25,50),(0xe6f0326f2bc989cfe91228,25,56),(0x33f5f4c122d659d9d8c28,26,48),(0x1d0f813b9151f91beb115e0,28,36),(0x408f79b8697ab4f3f5e84c,29,29),(0x4b0a260664f389e6aa6f8c,29,30),(0x1abf314008aeaad6269840,29,33),(0x3da3b3556d433a00bedbd38,29,55),(0xe49db5282c00290a05f022,30,48),(0x35da01fd6c7713b58ac0a62,31,44),(0x349a7811c320468c6de4daa,31,50),(0x1072b7a6547ae1b9546dbb0,32,32),(0x5ad7d481f769e11759d868,33,33),(0x2d5ea9c9e848e2d46c0b1e,36,38),(0x945699d7e5206134c7ceee,36,40),(0x793f785d1e563a7233c5c0,36,42),(0x1bf4c1649e03dda779381e,38,48),(0x529e94d8489d8c0b3b373,40,43),(0x972b86b138e0b8a7d5f65,40,44),(0x25555de8306cb0dc8f9225,40,56),(0x596a9de952fb2cb8630ce9,41,48),(0x2e8fe81c97f9553e90b7c5,41,56),(0x3a177acccca70081fa0a0d,42,44),(0x2ad795e21d17792e587fe,42,56),(0x5652debe4fab4a8d219657,43,48),(0x10b025e9826129a7e3aeb6,43,50),(0x578f9d2e80b9e7a6324d2d,43,52),(0x6f9f11a9badd7c55574ff2,43,54)]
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
theorem conclusion : AffineWireTree.Solves t560 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N560

namespace W113Vega13.C08.N561
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t561.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,12394,0x1200100111100,[.raw 2 0x1fdf55f 8 0x138020133020104]⟩,⟨2,0x2aa34,0x211011000011,[.raw 2 0x3d75ff5 8 0x133020104013802]⟩,⟨2,78366,0x110010000112,[.raw 2 0x35f7fd7 21 0x12d0205300a2e0a24021f021d0217021402110f11]⟩,⟨2,0x206d5,0x110010001112,[.raw 2 0x35f7f57 23 0x12d0203040a300a24011d011b0117011401110f060a11]⟩,⟨2,0x1c01b,0x1121001010011,[.raw 2 0x177ddf5 10 0x132020c020606012f02]⟩,⟨2,22486,0x1001010210011,[.raw 2 0x1f77df5 26 0x19637019630062b01290a1a3c193c143c1002c5110131020604]⟩,⟨2,70846,0x1001011210001,[.raw 2 0x1f75dfd 38 0x3a93632356433323003a92e322c0f2b0d2a2026642404a61901aa1728110e881b0131020104]⟩,⟨2,53722,0x1001011210011,[.raw 2 0x1f75df5 23 0x1290521051e0a1a2019051705150511050d6913013102]⟩,⟨2,56013,0x1101021010011,[.raw 2 0x177ddf5 6 0x13402012f02]⟩,⟨2,65136,0x1020110100100,[.raw 2 0x1fd77df 12 0x135020c0401320206020306]⟩,⟨2,98087,0x1020110101100,[.raw 2 0x1fd775f 10 0x12f020c040132020604]⟩,⟨2,43606,0x1001001210001,[.raw 2 0x1f7ddfd 30 0x130020604463719324631012b46271e1e0a1c0a1b0a1a0a183a1001f017]⟩,⟨2,37628,0x1001000210001,[.raw 2 0x1f7fdfd 27 0x13002012a0229012802261e21018e1e1e1a0a140a120a0e02ca15]⟩,⟨2,39536,0x1010010000112,[.raw 2 0x1df7fd7 25 0x12c020a3705310530052f052e0527021f021d041202110f15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t561.length) := [(2690,0,0),(5749,0,1),(5295,0,2),(5513,0,3),(5008,0,4),(5610,0,5),(5482,0,6),(5873,0,7),(6086,0,8),(6076,0,9),(5473,0,10),(5013,0,11),(5411,0,12),(2564,1,1),(5326,1,2),(5462,1,3),(5495,1,4),(5263,1,5),(5560,1,6),(5419,1,7),(5381,1,8),(5583,1,9),(5510,1,10),(5365,1,11),(0x6f3b60,1,12),(0x13d2f7,1,17),(0x59498,1,20),(0x1c48ff,1,24),(0xc3af4,1,25),(0x287a15,1,51),(3013,2,2),(5499,2,3),(6277,2,4),(5341,2,5),(5421,2,6),(4802,2,7),(4837,2,8),(4575,2,9),(5257,2,10),(6294,2,11),(5931,2,12),(2744,3,3),(5529,3,4),(5461,3,5),(5469,3,6),(5450,3,7),(5469,3,8),(5424,3,9),(5496,3,10),(5493,3,11),(5447,3,12),(0x7c964,3,13),(35488,3,25),(15626,3,27),(0x3b454,3,30),(0x1adf80,3,31),(0x1dcbc,3,33),(1677,3,36),(97652,3,38),(3238,4,4),(5280,4,5),(5342,4,6),(4611,4,7),(5310,4,8),(4713,4,9),(5058,4,10),(6235,4,11),(6520,4,12),(2895,5,5),(5478,5,6),(5719,5,7),(4814,5,8),(5274,5,9),(5663,5,10),(5637,5,11),(4689,5,12),(0x4f2a89,6,6),(5575,6,7),(5670,6,8),(5631,6,9),(5548,6,10),(5327,6,11),(5374,6,12),(0x23572,6,14),(0x32450,6,24),(0x1583cc,6,29),(0x1757aa,6,51),(0x2eeb7b,6,55),(3088,7,7),(5567,7,8),(6130,7,9),(5811,7,10),(4836,7,11),(4587,7,12),(3440,8,8),(6660,8,9),(5496,8,10),(4263,8,11),(6212,8,12),(3415,9,9),(5702,9,10),(4127,9,11),(5297,9,12),(0xb080b,9,55),(2822,10,10),(5333,10,11),(5052,10,12),(3384,11,11),(5569,11,12),(3527,12,12),(0xeb322,12,33),(0x5206c0,12,48),(11632,13,31),(0x60b09,13,44),(0xbf083,13,48),(0x49876,14,44),(21457,15,44),(0x1bdfd,17,32),(18147,17,33),(0x6cc42,17,36),(1304,17,43),(65183,17,44),(0x1ac90,20,25),(0x25bfb,20,44),(95148,20,55),(0xaa649,24,44),(0x91a90,24,46),(0x29ab2,24,48),(56990,24,49),(0x943a8,24,51),(18557,25,27),(0x5fdf5,25,31),(0xc32b6,25,48),(53703,25,51),(51406,26,44),(27908,27,44),(82621,29,29),(7816,29,43),(46276,29,51),(0x89576,29,55),(0x9d869,30,44),(815,31,38),(0x702ab,31,44),(0x8d673,31,50),(26337,32,33),(8246,32,49),(452,33,38),(0x3cdef,33,44),(0x3682e,33,50),(0xc4381,36,36),(0x166145,36,48),(0x119f65,36,49),(0x667ba,36,56),(0x5df12,39,51),(7194,43,48),(0x3080e,44,52),(0x624de,44,55),(0xcbb48,46,55),(0x1d90f,47,53),(0x366ee,51,55),(0x31683,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1066,![16,0,-28,0,-29,0,5,24,30,40,9,-39,-15]),(0x20bbe,![0,0,2,0,1,-3,0,1,-2,4,-1,2,-1]),(365,![2,5,4,0,17,-21,0,-16,30,9,-9,-10,40]),(12,![7,4,-13,0,6,9,-40,-10,-6,9,-8,1,-1]),(2514,![28,-40,-14,0,8,-11,8,-8,-22,1,4,-7,8])]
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
theorem conclusion : AffineWireTree.Solves t561 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N561

namespace W113Vega13.C08.N562
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t562
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t562.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,58445,0x121011000011,[.raw 2 0x3775ff5 27 0x13302010441370532012b04210c2004190e1802100c0d28014115]⟩,⟨2,0x46220,0x110010000112,[.raw 2 0x35f7fd7 19 0x12d0205370a2e021f021d0218021702130f0f]⟩,⟨2,57772,0x110010001112,[.raw 2 0x35f7f57 25 0x12d02030405370a300a24021d021b0219021702110a060f13]⟩,⟨2,73502,0x1001011210001,[.raw 2 0x1f75dfd 30 0x323701af3632337d2e072b052a0c2601e6194617141105bc150131020104]⟩,⟨2,0x289b2,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013102]⟩,⟨2,18549,0x110111201110,[.raw 2 0x35d5f57 22 0x12902260a210a1f421e0a1a0a160a1301a511013002]⟩,⟨2,25156,0x1121001010011,[.raw 2 0x177ddf5 12 0x13701340132020608012f02]⟩,⟨2,0x18ed9,0x121001010011,[.raw 2 0x377ddf5 29 0x1320206041e370533192f192c01260a240219021808170a100a035017]⟩,⟨2,8102,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x13002060405320a22021f041e021802100f0d]⟩,⟨2,49016,0x1000100111102,[.raw 2 0x1fdf55f 29 0x1fa3701af300b2b012a03c224501f641a0a125a1103db130133020104]⟩,⟨2,9994,0x1020110100100,[.raw 2 0x1fd77df 14 0x137013501340601320206020306]⟩,⟨2,0x2319c,0x1020110101100,[.raw 2 0x1fd775f 29 0x1e370533192f192c01260a240219021808170a100a0350170132020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t562.length) := [(4193,0,0),(7498,0,1),(6244,0,2),(7493,0,3),(7644,0,4),(7157,0,5),(8078,0,6),(7528,0,7),(7205,0,8),(8429,0,9),(7768,0,10),(6966,0,11),(7406,0,12),(0x75d0b8,1,1),(7523,1,2),(7558,1,3),(7518,1,4),(7542,1,5),(0x2dc5fe,1,6),(7522,1,7),(7539,1,8),(7505,1,9),(7519,1,10),(7525,1,11),(7513,1,12),(0x23f57a,1,24),(0x1622c5,1,25),(0x1160af,1,29),(0x14d437,1,31),(5563,1,43),(0x1ea0f1,1,44),(0x1089bb,1,45),(0x6f650,1,50),(0x4b2769,1,51),(0x2f3d8e,1,52),(5005,2,2),(7513,2,3),(7538,2,4),(7555,2,5),(7250,2,6),(7522,2,7),(7830,2,8),(6032,2,9),(7103,2,10),(9014,2,11),(7620,2,12),(3751,3,3),(7503,3,4),(7540,3,5),(7528,3,6),(7533,3,7),(7521,3,8),(7546,3,9),(7515,3,10),(7508,3,11),(0x4df325,3,12),(0x64302,3,15),(0x9bd16,3,16),(0x4dd64,3,17),(0x8f1d1,3,26),(29301,3,36),(47760,3,43),(0xaa1f3,3,46),(0x1a4afb,3,48),(0x31f71,3,55),(3843,4,4),(7437,4,5),(7823,4,6),(7020,4,7),(7574,4,8),(7056,4,9),(7628,4,10),(7642,4,11),(7912,4,12),(3842,5,5),(6437,5,6),(7444,5,7),(7790,5,8),(7892,5,9),(7957,5,10),(7192,5,11),(7117,5,12),(4144,6,6),(8275,6,7),(7203,6,8),(8698,6,9),(7548,6,10),(7600,6,11),(6885,6,12),(0x99666,6,45),(0x97c4d,6,50),(0x144f61,6,52),(5208,7,7),(7105,7,8),(9347,7,9),(6237,7,10),(7135,7,11),(6680,7,12),(4299,8,8),(6183,8,9),(7512,8,10),(7669,8,11),(7611,8,12),(4827,9,9),(6559,9,10),(6285,9,11),(7735,9,12),(3827,10,10),(7656,10,11),(8332,10,12),(4456,11,11),(7130,11,12),(3947,12,12),(3749,13,17),(0x422b2,13,31),(0x14c20d,13,48),(20304,13,55),(0x3a353,16,44),(0x75c3f,16,55),(0x362a2,17,25),(43396,17,30),(0xac1ac,17,50),(18305,24,30),(0x204a5,24,31),(0x2be64,24,35),(0x67d71,24,36),(0x782f2,24,45),(0xd76d6,24,48),(25691,24,49),(0x1edd6,24,51),(0x8f974,24,55),(0x22fdf,25,31),(0x20de9,25,44),(83537,25,46),(0x96e23,25,48),(0x3a553,25,55),(0x27f94,29,36),(5651,29,43),(11974,30,44),(0x6f9aa,30,55),(94017,31,50),(0x1dfbf,31,52),(0x7567d,33,36),(21524,33,52),(0xe33b6,35,44),(0x1d5500,36,46),(0x2b4db4,36,48),(0x117063,36,55),(85721,39,44),(49178,43,51),(0x146da2,44,45),(0x42e14,44,48),(90527,44,50),(0x59634,44,51),(0x19f2a,46,52),(0x189f5,50,55),(0x10a9c1,52,55),(0x41fa1,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2061,![13,0,-40,0,-13,22,-1,13,12,3,-10,-25,-2]),(1414,![10,0,2,0,1,-29,40,37,-11,23,14,-13,-29]),(37610,![0,0,0,0,1,0,3,0,4,-4,-1,0,-1]),(1301,![18,0,-31,0,7,-10,-3,-40,1,0,31,17,-34]),(260,![2,0,-15,0,-17,40,16,14,-2,-20,-32,-17,30]),(196,![6,0,-5,0,-10,-2,13,35,-30,40,-10,-2,-16]),(2064,![26,0,-38,0,6,-15,29,18,-13,40,0,-32,7]),(642,![17,0,-1,0,16,-40,18,-32,-5,-7,31,25,-11]),(38,![4,0,-20,0,1,18,-24,-40,-12,0,13,-15,28])]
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
theorem conclusion : AffineWireTree.Solves t562 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N562

namespace W113Vega13.C08.N563
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t563
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t563.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x4e010122ec33c6b7833fe,0x110010000112,[.raw 2 0x35f7fd7 21 0x12d0205300a2e0a24021f021d0217021402110f11]⟩,⟨2,0x1ca9d232f6d5abe89f188,0x1021011000011,[.raw 2 0x1f75ff5 28 0x1360133012c0619323731012b20200c1d0c1a0a180a100c0f018713]⟩,⟨2,0x36587b6099bd1003bb51a,0x1101021010011,[.raw 2 0x177ddf5 6 0x13402012f02]⟩,⟨2,0xd1fee3037785a9e439ba,0x1001010210011,[.raw 2 0x1f77df5 19 0x5320530021f0419021802100a0d0131020604]⟩,⟨2,0xac5e67297f059667c918,0x1001011210001,[.raw 2 0x1f75dfd 30 0x19353233322c022b012801263223321914171e1101af1501360131012d06]⟩,⟨2,0x1429352b0aa6cb5e84828,0x1201011010011,[.raw 2 0x1f75df5 6 0x13402013102]⟩,⟨2,0x2ab67b997622b9d18d35a,0x110210000101,[.raw 2 0x35f7fdd 25 0xa33053105300a2d052c1424021f021d041802110f15013602]⟩,⟨2,0x24ff0e4d32ccf44152800,0x1000100111102,[.raw 2 0x1fdf55f 40 0x7d3601fa3101af307d2e01fa2c0b2b012a03c224501f321a32180a125a1103db1b01360133012d06]⟩,⟨2,0x14702cec46576d466f54c,0x1121001010011,[.raw 2 0x177ddf5 10 0x132020c020606012f02]⟩,⟨2,0x5248551c73aa03209d6a,0x20110100100,[.raw 2 0x3fd77df 12 0x135020132020c0206020308]⟩,⟨2,0x1da3f8f4fd355fbb902a2,0x1001000210001,[.raw 2 0x1f7fdfd 27 0x13002012a0129022802261e21018e1e1e1a0a140a130a0e02ca15]⟩,⟨2,0xf2032cc28be91ce74ed0,0x1001001210001,[.raw 2 0x1f7ddfd 21 0x1300206040532052d0527041e0218021202100f0f]⟩,⟨2,0x758d6769dba8673ca0ae,0x110111001112,[.raw 2 0x35d5f57 26 0x12a012801260f21421f051e0f1a05140513050d01a515013002]⟩,⟨2,0x368db8dc4ba673cc0d1c,0x110110200110,[.raw 2 0x35d7fd7 14 0x136013501340131012d0a012e02]⟩,⟨2,0x1cae1baa6f9b5309706,0x1020100111100,[.raw 2 0x1fdf55f 19 0x19361931192c012b0126190b01360133012d06]⟩,⟨2,0x5a78065b00a9a525c168,0x110111200100,[.raw 2 0x35d5fdf 31 0xf350a330a2d052514240420041e04190611020e1e1501360130012d020308]⟩,⟨2,0xb61c8bb208ca99c60fb6,0x1020110100100,[.raw 2 0x1fd77df 12 0x135020c0401320206020306]⟩,⟨2,0x23625948680778b814a88,0x1020110101100,[.raw 2 0x1fd775f 10 0x12f020c040132020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t563.length) := [(0x8787ec88fe0eb1ad8bb0,3,16),(0x485ee0cc166b9e06903ec,3,26),(0x33fc1a5a6b6770d3b5cfa,3,40),(0x7df9dc8eadbab24351fe,3,41),(0xd44919849932a319c6a4,3,43),(0x6b4a6d9770a9db2f11852,13,44),(0xf8c59e05e5755498cf4e,13,50),(0x32b9e209dd1c564ad257e,13,54),(0x530fdf01d06aa925c6384,14,50),(0x2245b8c48a4810492ca22,14,52),(0x200770b9ab84ea8f5f41e,16,44),(0x7ba258fdfe59832a8f5aa,16,45),(0x11e18f2eb6463892d71d1a,16,48),(0x62434e6e1410758753880,17,32),(0x21d7e16f900dde2de3578,17,36),(0x34705014f87e31339e90,17,43),(0x8ab8fa0b97cf96b38ca32,17,45),(0x71c686c9807abf1bf5f42,17,50),(0xf61bf64441ee8691cc2b4,17,52),(0x833e94915f95c14a90806,18,54),(0x2af67edfcb8484600bfc2,19,54),(0x4c3be8bbff484ab01f634,20,24),(0x4aee8f62be7ecf40f5adc,20,44),(0x4f5fd5b220823a37bbd0,21,24),(0x410e78e03c4b1bb3bd0e8,22,36),(0x16e86f009cb5190dec36a,23,54),(0x7bf75d45403dd4c40a14,24,27),(0xbe3575a551786e45fe24,24,29),(0x14a0be4324da15d9646a0,24,31),(0x626c15121bda2f4668e,24,42),(0x2a11125b3f7f7dd8735a6,24,44),(0xd97bd3e4d343087333450,24,46),(0x1c128e23603fd00562796,24,48),(0x2b6bded55023e9d95d02,24,51),(0x14f105d558a9fe1ae420e,24,53),(0x3ea63cd9840bb0f2fa7c,25,29),(0x1426d25ba85d2f0f800d2,25,48),(0x94702ed1d90ddb6372332,25,51),(0x19951ea25366f3e364040,26,36),(0xb741d9f721bc9a273644c,26,44),(0x46a5adaf25c2da69a556c,27,44),(0xf081b87cccbf44bc55de,27,54),(0xc84c3508ce90ec67a527a,29,51),(0xb723f91d9f8194020d58a,29,54),(0x1ed0fe5649a11946bc1e0,30,49),(0x2385f2d3a28aef870dcaa,31,44),(0x10b209babfab78bafe16c,31,45),(0x42f31d8ddfde85ad64e56,31,50),(0x7d9136231eb0ba3e3ae0,32,33),(0x2d5cc9171de53d79d204,32,49),(0x35fa8aa005b75542e192e,33,45),(0x75dbe0b417f4acc827124,33,50),(0x44e59dd720e3110106dbe,36,43),(0x5be6fc2a1cdfd0075e118,36,48),(0x4995c7d5c3cf2a106646d6,36,49),(0x5b14f940aad74037ca9,38,43),(0x216c6e8d035161c11e27,38,45),(0x523e05e268d84d6c8cb4,38,50),(0x10b30eea410ce472166dc,40,44),(0x893e04f3e398772b598b,40,48),(0x3e1ce819707edb205469,40,54),(0x5a669510f0e57cf662f,43,43),(0x15a85f374ed018ba36aa6,43,48),(0xcbfb085c6bf280fa2ceb,43,50),(0x2721f47ec9edf177b87a4,43,51),(0x11f8d8f1c23962a36c382,43,52),(0x6a959de60969830c77db3,44,51),(0x133a7be6fb9b81621762a1,44,52),(0x3f1e5dd22b101e87e9f0c,47,47),(0xe12e5622c855a7a01f9f7,48,48),(0x99b3525608487ba0f7b3b,48,52),(0x1205cdb3bb448ce58bea97,51,51),(0x73a777a9a42bddf5d11e3,52,54),(0x794118b38f51e9394d172,53,53)]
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
theorem conclusion : AffineWireTree.Solves t563 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N563

namespace W113Vega13.C08.N564
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t564.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x18740fd2cc2c79e8f888,0x112011000011,[.raw 2 0x35f5ff5 23 0x13302010405340530052c021d041804110a030a010f11]⟩,⟨2,0x1e64b68c987795762684,0x110011000211,[.raw 2 0x35f5ff5 23 0x12d02060405340530052c021d041804110a030a010f11]⟩,⟨2,0x633cf68ebe23b6ac9848,0x1002100111100,[.raw 2 0x1fdf55f 23 0x5340530052c021d041804110a030a010f110133020104]⟩,⟨2,0x25e2bf384f6bde74daee,0x20110101100,[.raw 2 0x3fd775f 10 0x12f020132020c020606]⟩,⟨2,0x2c63777f90de9aca7c05,0x110010000112,[.raw 2 0x35f7fd7 29 0x12d020534142e052c0a24021f041d0218041702140213021202111e19]⟩,⟨2,0x1bb3e8005c5cf78d7715,0x110010001112,[.raw 2 0x35f7f57 23 0x12d020304053405300a24021d021902170211020e0a11]⟩,⟨2,0x85d5a86a2ea852702a,0x1002100111110,[.raw 2 0x1fdf557 21 0x5340530052c021d041804110a0328010f11013302]⟩,⟨2,0x98eece749363de8d55e,0x1020100111110,[.raw 2 0x1fdf557 22 0x2834012b0a2008180214080d5a0c0182012d11013302]⟩,⟨2,0x1fba8efc0294f9c74a66,0x10110201100,[.raw 2 0x3dd7f5f 12 0x12f020130020b0206020108]⟩,⟨2,0x15dbe8783db0d92a7d2a,0x10110201110,[.raw 2 0x3dd7f57 10 0x127020130020b020606]⟩,⟨2,0x1051d50ca4c292bfd0a,0x110110201110,[.raw 2 0x35d7f57 19 0x5320a22021f041e021802100f0d0130020604]⟩,⟨2,0x97b556a0aad62ed0e19,0x110110001102,[.raw 2 0x35d7f5f 31 0xa33053205310530052d052c1424041f0418021114030f1701300206020106]⟩,⟨2,0x40cd6f5057511e0d1f3,0x110110000102,[.raw 2 0x35d7fdf 27 0xa33053105300a2d052c1424021f021d041802110f15012e020104]⟩,⟨2,0x28868629421357c6808,0x110110000112,[.raw 2 0x35d7fd7 21 0x5300a2d0a24021f021d021b021802100f11012e02]⟩,⟨2,0x1a0d14f205c6d3503377,0x1001010210001,[.raw 2 0x1f77dfd 25 0x19333230192d012b0128141914180a10641101310206020106]⟩,⟨2,0x110d40330058ad9129c1,0x1001010210011,[.raw 2 0x1f77df5 19 0x5320530021f0419021802100a0d0131020604]⟩,⟨2,0x204bffea3c0b30442703,0x1001011210001,[.raw 2 0x1f75dfd 25 0x19331930192c012b01260a1e14190a170a114b130131020104]⟩,⟨2,0xc698cb7c129e47569ab,0x1001011210011,[.raw 2 0x1f75df5 26 0x12901260a210a1e141a40190a170a150a130a0d01d215013102]⟩,⟨2,0x26336cf70c19f958ca0,0x110211000001,[.raw 2 0x35f5ffd 23 0x13302240405340530052c021d041804110a0328010f11]⟩,⟨2,0x2e4ed1e65f40315e744a,0x110211000011,[.raw 2 0x35f5ff5 25 0x133022402010605340530052c021d041804110a030a010f11]⟩,⟨2,0x12e4ad3e0def86e5764c,0x1001000111012,[.raw 2 0x1f7f577 41 0x13002030201067d3406873301c82d03a92c092b042a09e2247820781f6e1b50195a1801dc1107e81b]⟩,⟨2,0x2d6d756f4096831255be,0x121001010011,[.raw 2 0x377ddf5 29 0x1320206041e340533192c01260a240219021808170a100a0c0a033717]⟩,⟨2,0x1d87f509f39def2abfa,0x1121001010011,[.raw 2 0x177ddf5 10 0x132020c020606012f02]⟩,⟨2,0xb0be30a3210e1a8ff98,0x10100201110,[.raw 2 0x3ddff57 19 0x1340201040533052d041902120211020f0a0d]⟩,⟨2,0x2bdd4fbf1bce8b38e9a,0x1001000110102,[.raw 2 0x1f7f5df 38 0x553419326430322d322c032b0a1b0a1a18190a1806153c110e0e01af1b013302240203020108]⟩,⟨2,0x3009b467f7d6bae53b0,0x1001000110112,[.raw 2 0x1f7f5d7 27 0x5340530052d052c021d021a021904110a010a1301330224020306]⟩,⟨2,0x13c8c24249706ad128a6,0x20100111110,[.raw 2 0x3fdf557 22 0x2834012b0a2008180214080d0182012d0f0133020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t564.length) := [(0xbfbdad77e308d60be7ac,3,22),(0x3b1f5e33a258ee93d124,3,26),(0x8aaa2ab831f2fcbe8eec,3,33),(0x64baee8eb566049ec57a,3,38),(0x2fb4bbf566346913feb8,3,40),(0x354328663bd593edf8a4,3,43),(0x7bf31c1d85f0722f30a,12,38),(0xa1819366a9417c640c6,12,43),(0x7292c92de9490aca40c,13,14),(0x5985ce0559c60d24d38c,13,44),(0x8e4f0508af1ebf64b630,13,46),(0x5601fb853280de692660,13,50),(0x3250bc3f1c37a2911648,14,44),(0x1b0cb0b6e563f4b813bc,16,16),(0x28009cc93697aa973a2c,16,17),(0x15b34d2a87e1c48a5714,16,26),(0x38f5fe4172eada6fc740,16,35),(0x10c210528267e3e9b8,16,43),(0x77c370ff2b54c0745ec8,16,44),(0x4db3fe585ff8147bc18a,16,46),(0x7d8ef9b43cd7f8e3e488,17,17),(0x3b5bb48a7d57051a9c8,17,18),(0x1b4be44c47faa46650ac,17,36),(0x1aadce2f5b27e1fec5c,18,25),(0x6a6d86b347ae861d366,18,43),(0x8aec3a74b186c87c1a6,19,25),(0x214d22575d4d0ebc1240,20,24),(0x20c3e6a9fc3806827bca,20,25),(0x61bf6e1fedc43c72504,21,51),(0x2447c64731b72fa8b51a,22,45),(0x2fc5b0aa2bed668329ec,23,25),(0x421f65993d25f2121dc,24,24),(0x1a9a3f7aa837a680526,24,25),(0x5a1d353055dcbd45020,24,43),(0x49b9795f4ae30730542e,24,44),(0x4a2148fcfb1fdf6bd3b0,24,48),(0x16a11aed2521c50584e42,24,52),(0x3170f58d8ea6bea48a4e,25,25),(0x973285523237cc0df02,25,26),(0x44f093e4a6df6b7edc5,25,50),(0x1102fa08fc180a3a8c94b,25,51),(0xa1a823f415fad5204a2,26,44),(0x13006d1dbf0840ea8e518,28,36),(0x382f73a3537ecab39028,29,29),(0x6c9dd3eaec5f1874352,29,38),(0x2595940d351b1bccddba,29,51),(0x22fb685af5417240eb58,30,50),(0x8bd68a4475fdafb5e9d4,30,52),(0x12c342ade68977af537de,31,44),(0x542e70845c12f3664c5a,31,46),(0x8d90da818b2a3fae172,31,50),(0x66c1bd4e8d07d138db56,31,52),(0x382a001564b71eeb6ed0,32,36),(0x139e18a467c8c678d79a,36,38),(0x1ef63ee24ff0935f0122,36,43),(0xe14215063b012b6de6f,38,44),(0x757528aedd929b08494,38,48),(0x4e6a7bd298c1ef05da6,38,50),(0xb1e13371be98b8fb6f1,38,51),(0x17a740567acd522e9c2c,38,52),(0xbf654502249bddab67b,41,52),(0x8eb795e054933856c1b,42,45),(0xf57a4866259c6167b19,43,48),(0xa612c38e96d3f639663,43,51),(0x99c4e3b9d283ab92e1a6,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t564 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N564

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve564 : AffineWireTree.Solves t564 goal := N564.conclusion
theorem solve563 : AffineWireTree.Solves t563 goal := N563.conclusion
theorem solve562 : AffineWireTree.Solves t562 goal := N562.conclusion
theorem solve561 : AffineWireTree.Solves t561 goal := N561.conclusion
theorem solve560 : AffineWireTree.Solves t560 goal := N560.conclusion
theorem solve559 : AffineWireTree.Solves t559 goal := AffineWireTree.combine t559 l559 goal solve560 solve561
theorem solve558 : AffineWireTree.Solves t558 goal := AffineWireTree.combine t558 l558 goal solve559 solve562
theorem solve557 : AffineWireTree.Solves t557 goal := AffineWireTree.combine t557 l557 goal solve558 solve563
theorem solve556 : AffineWireTree.Solves t556 goal := N556.conclusion
theorem solve555 : AffineWireTree.Solves t555 goal := AffineWireTree.combine t555 l555 goal solve556 solve557
theorem solve554 : AffineWireTree.Solves t554 goal := AffineWireTree.combine t554 l554 goal solve555 solve564
theorem solve553 : AffineWireTree.Solves t553 goal := N553.conclusion
theorem solve552 : AffineWireTree.Solves t552 goal := N552.conclusion
theorem solve551 : AffineWireTree.Solves t551 goal := AffineWireTree.combine t551 l551 goal solve552 solve553
theorem solve550 : AffineWireTree.Solves t550 goal := AffineWireTree.combine t550 l550 goal solve551 solve554
theorem solve549 : AffineWireTree.Solves t549 goal := N549.conclusion
theorem solve548 : AffineWireTree.Solves t548 goal := N548.conclusion
theorem solve547 : AffineWireTree.Solves t547 goal := AffineWireTree.combine t547 l547 goal solve548 solve549
theorem solve546 : AffineWireTree.Solves t546 goal := N546.conclusion
theorem solve545 : AffineWireTree.Solves t545 goal := N545.conclusion
theorem solve544 : AffineWireTree.Solves t544 goal := AffineWireTree.combine t544 l544 goal solve545 solve546
theorem solve543 : AffineWireTree.Solves t543 goal := AffineWireTree.combine t543 l543 goal solve544 solve547
theorem solve542 : AffineWireTree.Solves t542 goal := N542.conclusion
theorem solve541 : AffineWireTree.Solves t541 goal := N541.conclusion
theorem solve540 : AffineWireTree.Solves t540 goal := AffineWireTree.combine t540 l540 goal solve541 solve542
theorem solve539 : AffineWireTree.Solves t539 goal := N539.conclusion
theorem solve538 : AffineWireTree.Solves t538 goal := N538.conclusion
theorem solve537 : AffineWireTree.Solves t537 goal := AffineWireTree.combine t537 l537 goal solve538 solve539
theorem solve536 : AffineWireTree.Solves t536 goal := N536.conclusion
theorem solve535 : AffineWireTree.Solves t535 goal := AffineWireTree.combine t535 l535 goal solve536 solve537
theorem solve534 : AffineWireTree.Solves t534 goal := AffineWireTree.combine t534 l534 goal solve535 solve540
theorem solve533 : AffineWireTree.Solves t533 goal := AffineWireTree.combine t533 l533 goal solve534 solve543
theorem solve532 : AffineWireTree.Solves t532 goal := N532.conclusion
theorem solve531 : AffineWireTree.Solves t531 goal := N531.conclusion
theorem solve530 : AffineWireTree.Solves t530 goal := AffineWireTree.combine t530 l530 goal solve531 solve532
theorem solve529 : AffineWireTree.Solves t529 goal := N529.conclusion
theorem solve528 : AffineWireTree.Solves t528 goal := N528.conclusion
theorem solve527 : AffineWireTree.Solves t527 goal := N527.conclusion
theorem solve526 : AffineWireTree.Solves t526 goal := N526.conclusion
theorem solve525 : AffineWireTree.Solves t525 goal := N525.conclusion
theorem solve524 : AffineWireTree.Solves t524 goal := AffineWireTree.combine t524 l524 goal solve525 solve526
theorem solve523 : AffineWireTree.Solves t523 goal := N523.conclusion
theorem solve522 : AffineWireTree.Solves t522 goal := N522.conclusion
theorem solve521 : AffineWireTree.Solves t521 goal := AffineWireTree.combine t521 l521 goal solve522 solve523
theorem solve520 : AffineWireTree.Solves t520 goal := AffineWireTree.combine t520 l520 goal solve521 solve524
theorem solve519 : AffineWireTree.Solves t519 goal := AffineWireTree.combine t519 l519 goal solve520 solve527
theorem solve518 : AffineWireTree.Solves t518 goal := AffineWireTree.combine t518 l518 goal solve519 solve528
theorem solve517 : AffineWireTree.Solves t517 goal := AffineWireTree.combine t517 l517 goal solve518 solve529
theorem solve516 : AffineWireTree.Solves t516 goal := AffineWireTree.combine t516 l516 goal solve517 solve530
theorem solve515 : AffineWireTree.Solves t515 goal := AffineWireTree.combine t515 l515 goal solve516 solve533
theorem solve514 : AffineWireTree.Solves t514 goal := AffineWireTree.combine t514 l514 goal solve515 solve550
theorem solve513 : AffineWireTree.Solves t513 goal := N513.conclusion
theorem solve512 : AffineWireTree.Solves t512 goal := N512.conclusion
theorem solve511 : AffineWireTree.Solves t511 goal := AffineWireTree.combine t511 l511 goal solve512 solve513
theorem solve510 : AffineWireTree.Solves t510 goal := N510.conclusion
theorem solve509 : AffineWireTree.Solves t509 goal := N509.conclusion
theorem solve508 : AffineWireTree.Solves t508 goal := AffineWireTree.combine t508 l508 goal solve509 solve510
theorem solve507 : AffineWireTree.Solves t507 goal := AffineWireTree.combine t507 l507 goal solve508 solve511
theorem solve506 : AffineWireTree.Solves t506 goal := N506.conclusion
theorem solve505 : AffineWireTree.Solves t505 goal := N505.conclusion
theorem solve504 : AffineWireTree.Solves t504 goal := AffineWireTree.combine t504 l504 goal solve505 solve506
theorem solve503 : AffineWireTree.Solves t503 goal := N503.conclusion
theorem solve502 : AffineWireTree.Solves t502 goal := AffineWireTree.combine t502 l502 goal solve503 solve504
theorem solve501 : AffineWireTree.Solves t501 goal := AffineWireTree.combine t501 l501 goal solve502 solve507
theorem solve500 : AffineWireTree.Solves t500 goal := AffineWireTree.combine t500 l500 goal solve501 solve514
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
    have v1 : Valid t1 x := by
      refine push_valid 38 t0 ⟨l0, false⟩ x v0 ?_
      change 0 ≤ evalLinear l0 x
      rw [e0]
      exact hpos 5255 (by decide)
    have e1 : evalLinear l1 x = signedMass w 3207 := eval_mask w 3207 l1 (by decide +kernel)
    have v2 : Valid t2 x := by
      refine push_valid 38 t1 ⟨l1, false⟩ x v1 ?_
      change 0 ≤ evalLinear l1 x
      rw [e1]
      exact hpos 3207 (by decide)
    have e2 : evalLinear l2 x = signedMass w 3462 := eval_mask w 3462 l2 (by decide +kernel)
    have v306 : Valid t306 x := by
      refine push_valid 38 t2 ⟨negLinear l2, true⟩ x v2 ?_
      change 0 < evalLinear (negLinear l2) x
      rw [evalLinear_neg, e2]
      exact neg_pos.mpr (hneg 3462 (by decide))
    have e306 : evalLinear l306 x = signedMass w 6739 := eval_mask w 6739 l306 (by decide +kernel)
    have v328 : Valid t328 x := by
      refine push_valid 38 t306 ⟨negLinear l306, true⟩ x v306 ?_
      change 0 < evalLinear (negLinear l306) x
      rw [evalLinear_neg, e306]
      exact neg_pos.mpr (hneg 6739 (by decide))
    have e328 : evalLinear l328 x = signedMass w 3534 := eval_mask w 3534 l328 (by decide +kernel)
    have v500 : Valid t500 x := by
      refine push_valid 38 t328 ⟨negLinear l328, true⟩ x v328 ?_
      change 0 < evalLinear (negLinear l328) x
      rw [evalLinear_neg, e328]
      exact neg_pos.mpr (hneg 3534 (by decide))
    exact solve500 x (fun j => hw.nonneg _) (weights_mass w hw) v500
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := W113Vega13.PhysicalCase.solution
