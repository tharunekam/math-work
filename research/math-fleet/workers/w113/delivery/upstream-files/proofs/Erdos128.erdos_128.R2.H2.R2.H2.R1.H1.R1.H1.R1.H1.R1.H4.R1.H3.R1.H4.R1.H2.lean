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
def t11476 := AffineClosure.negative t11410 l11410
def l11476 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t11477 := AffineClosure.positive t11476 l11476
def l11477 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11478 := AffineClosure.positive t11477 l11477
def l11478 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11479 := AffineClosure.positive t11478 l11478
def t11480 := AffineClosure.negative t11478 l11478
def l11480 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t11481 := AffineClosure.positive t11480 l11480
def t11482 := AffineClosure.negative t11480 l11480
def l11482 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,1,-1,-1,1,-1]
def t11483 := AffineClosure.positive t11482 l11482
def t11484 := AffineClosure.negative t11482 l11482
def l11484 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t11485 := AffineClosure.positive t11484 l11484
def l11485 : Linear 13 := ![1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11486 := AffineClosure.positive t11485 l11485
def t11487 := AffineClosure.negative t11485 l11485
def t11488 := AffineClosure.negative t11484 l11484
def t11489 := AffineClosure.negative t11477 l11477
def l11489 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t11490 := AffineClosure.positive t11489 l11489
def l11490 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11491 := AffineClosure.positive t11490 l11490
def l11491 : Linear 13 := ![1,-1,1,-1,1,-1,1,1,-1,1,-1,1,1]
def t11492 := AffineClosure.positive t11491 l11491
def t11493 := AffineClosure.negative t11491 l11491
def l11493 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t11494 := AffineClosure.positive t11493 l11493
def t11495 := AffineClosure.negative t11493 l11493
def l11495 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t11496 := AffineClosure.positive t11495 l11495
def t11497 := AffineClosure.negative t11495 l11495
def t11498 := AffineClosure.negative t11490 l11490
def l11498 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t11499 := AffineClosure.positive t11498 l11498
def l11499 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t11500 := AffineClosure.positive t11499 l11499
def t11501 := AffineClosure.negative t11499 l11499
def t11502 := AffineClosure.negative t11498 l11498
def t11503 := AffineClosure.negative t11489 l11489
def l11503 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t11504 := AffineClosure.positive t11503 l11503
def t11505 := AffineClosure.negative t11503 l11503
def l11505 : Linear 13 := ![1,1,1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t11506 := AffineClosure.positive t11505 l11505
def t11507 := AffineClosure.negative t11505 l11505
def t11508 := AffineClosure.negative t11476 l11476
def l11508 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11509 := AffineClosure.positive t11508 l11508
def l11509 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,1,1]
def t11510 := AffineClosure.positive t11509 l11509
def t11511 := AffineClosure.negative t11509 l11509
def l11511 : Linear 13 := ![1,1,1,1,-1,-1,1,1,-1,-1,1,1,-1]
def t11512 := AffineClosure.positive t11511 l11511
def t11513 := AffineClosure.negative t11511 l11511
def l11513 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11514 := AffineClosure.positive t11513 l11513
def t11515 := AffineClosure.negative t11513 l11513
def t11516 := AffineClosure.negative t11508 l11508
def l11516 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t11517 := AffineClosure.positive t11516 l11516
def l11517 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,1,1]
def t11518 := AffineClosure.positive t11517 l11517
def l11518 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t11519 := AffineClosure.positive t11518 l11518
def t11520 := AffineClosure.negative t11518 l11518
def l11520 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11521 := AffineClosure.positive t11520 l11520
def t11522 := AffineClosure.negative t11520 l11520
def t11523 := AffineClosure.negative t11517 l11517
def l11523 : Linear 13 := ![1,1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1]
def t11524 := AffineClosure.positive t11523 l11523
def l11524 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11525 := AffineClosure.positive t11524 l11524
def t11526 := AffineClosure.negative t11524 l11524
def l11526 : Linear 13 := ![1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t11527 := AffineClosure.positive t11526 l11526
def t11528 := AffineClosure.negative t11526 l11526
def t11529 := AffineClosure.negative t11523 l11523
def l11529 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t11530 := AffineClosure.positive t11529 l11529
def t11531 := AffineClosure.negative t11529 l11529
def l11531 : Linear 13 := ![-1,1,-1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t11532 := AffineClosure.positive t11531 l11531
def t11533 := AffineClosure.negative t11531 l11531
def t11534 := AffineClosure.negative t11516 l11516
def l11534 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t11535 := AffineClosure.positive t11534 l11534
def t11536 := AffineClosure.negative t11534 l11534
def l11536 : Linear 13 := ![-1,-1,1,-1,1,1,-1,1,-1,1,-1,1,1]
def t11537 := AffineClosure.positive t11536 l11536
def l11537 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11538 := AffineClosure.positive t11537 l11537
def l11538 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11539 := AffineClosure.positive t11538 l11538
def t11540 := AffineClosure.negative t11538 l11538
def t11541 := AffineClosure.negative t11537 l11537
def t11542 := AffineClosure.negative t11536 l11536
def l11542 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t11543 := AffineClosure.positive t11542 l11542
def l11543 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,-1]
def t11544 := AffineClosure.positive t11543 l11543
def l11544 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11545 := AffineClosure.positive t11544 l11544
def t11546 := AffineClosure.negative t11544 l11544
def t11547 := AffineClosure.negative t11543 l11543
def t11548 := AffineClosure.negative t11542 l11542
def l11548 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t11549 := AffineClosure.positive t11548 l11548
def t11550 := AffineClosure.negative t11548 l11548
end W113Vega13.C00

namespace W113Vega13.C00.N11479
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11479
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11479.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x29fa678be8a46bc,0x1001010111201,[.raw 2 0x1f7757d 10 0x1330131012b06012d02]⟩,⟨2,0x2702a9c6396035a4,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202012f012d012b06]⟩,⟨2,0x6d962a1ed3fb160,0x1001210111001,[.raw 2 0x1f7757d 26 0x7d31192e7d2c0329022832240a1b141932181e1701fa15012d02]⟩,⟨2,0x70ce254aa4663d4,0x1001200111000,[.raw 2 0x1f7f57f 12 0x12e020131012d012b020708]⟩,⟨2,0x7c569401b05346,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e0207040131012d012b06]⟩,⟨2,0xdfbf4fddfa98280,0x1001010111200,[.raw 2 0x1f7757f 10 0x133020131012d012b06]⟩,⟨2,0x699bac7b0e1c668,0x110101000210,[.raw 2 0x35ddff7 10 0x12d0201330131012b06]⟩,⟨2,0x60bf81308d51b78,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x6db5a222e1c2148,0x110201000111,[.raw 2 0x35fdfd5 12 0x131012d012b06012e020704]⟩,⟨2,0x6c3dc52b5ccb708,0x110211000111,[.raw 2 0x35f5fd5 12 0x131012d012b020708012e02]⟩,⟨2,0x357685306666812,0x1201010111001,[.raw 2 0x1f7757d 6 0x12f02012d02]⟩,⟨2,0x154720e399bd71a,0x2111011000011,[.raw 2 0x3575ff5 10 0x12f012d012b06013202]⟩,⟨2,0x20168a2d0477df2,0x2011011000011,[.raw 2 0x3d75ff5 10 0x12b020132012f012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11479.length) := [(0x1d265f93123bb56c,3,13),(0x4941dfbc4ad9da70,7,28),(0x909eb3bc5555a10,7,31),(0x3b6d19abb1b73e4,13,18),(0x98b5ce5e1c3847c,13,29),(0xadd4e6227fc8ef14,13,35),(0x27e5f9791d153414,13,44),(0x104cd7b1b3cfed30,13,45),(0x3fb13a9b2d1b12ca,13,46),(0x264402914a4ab4ae,13,47),(0x19f22b6f3fb45696,13,48),(0x9e757ad4bd7dc50,14,35),(0x9a60d7c2f1079c2,14,44),(0x1a1eea869277ecc8,14,47),(0x3830aca02c408cc,15,31),(0x15beed1e53edada4,15,44),(0xc89f1d4c0891ada,15,45),(0x1038158b2ca2ecec,16,35),(0x25cfb46be0724840,18,35),(0x41caede13edaa24,18,50),(0x391ab9f257cf538,19,35),(0x2f76a2191e409000,21,34),(0x80d0a38feadd3d2,21,44),(0x549ac3015299f38,22,35),(0x15e7d8440a61258c,23,34),(0x65612b331a5dd78,24,27),(0x41cf67db68b27570,24,34),(0x1d3d10b90a0ce9cc,24,36),(0x877d5e93bfdb90,24,40),(0x4e1aab89fe113d24,24,46),(0x432a0505e2064b8,25,29),(0x2cbd3d47553f048,25,32),(0x1f418b40732254ee,25,44),(0x58f23b1f9c9ada2,25,47),(0x6b453f6a79f7dc,27,40),(0x2bde788145adaa90,28,36),(0xc60e52d1ef17d50,29,29),(0x724dd34c051f434,29,32),(0x29ea45ee60b586,29,40),(0x1d798af44eea1e10,29,48),(0x2b50df23e9c4f98,30,32),(0x1296d5fac08a07e8,30,35),(0xba5924c86ddcfc8,30,48),(0x4d6afd11dd4d168,31,31),(0xf45c7d850da34c,31,32),(0x310fba6bde822b80,31,35),(0x8e98c0a24e3d81f4,31,36),(0x854c6ffe1abd7ea,31,44),(0x229fbadcf0259866,31,45),(0x24b1a77bcc75d4fe,31,51),(0xcf35802664aa8d8,32,34),(0xa0683b411612b92,32,44),(0x522fe04856f800d8,32,46),(0xac44c0ef7aa870d4,33,35),(0x571c3567a259abe8,33,36),(0x3a74faeadd3d5fb4,33,44),(0x49f04f2a513936b8,33,45),(0x40e6454d2f3b12d8,33,47),(0x17e893858cf02102,33,48),(0x8b28642b09efaad2,34,49),(0x18fc487da06ca702,34,51),(0xee4837d2f081eb0,35,39),(0x91d3d5de3ceb03c,35,41),(0x1bcca24400aca5c,39,50),(0x40ab6f3eba2627b,39,51),(0x72884af40d6e2,40,40),(0x17bdbea6b5d5030,40,43),(0x116a886346bc968,40,49),(0x2a8cec4266e286,41,49),(0x5860ffd4de083ef,41,51),(0x3e4795cb0480b787,44,51),(0x44c78e5db8be3fb0,45,45),(0x1ac666711b9597e,45,48),(0x33102d635618c917,46,49),(0x62d4fd30442d4f52,46,50),(0x2c159ba0a00008c0,47,50),(0x2972519a5048625a,47,51),(0x332859aa5afd1128,48,48),(0x4f10264aecb14c4,49,49)]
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
theorem conclusion : AffineWireTree.Solves t11479 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11479

namespace W113Vega13.C00.N11481
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11481
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11481.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x5c79ef584b55d174488,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202012f012d012b06]⟩,⟨2,0x17a19d0cc471404172,0x1000200111100,[.raw 2 0x1fff55f 10 0x1320201330209020706]⟩,⟨2,0x184d7ca344336ecea70,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x153ca3141d76ae2e748,0x1000210111100,[.raw 2 0x1ff755f 10 0x1320207040133020904]⟩,⟨2,0x62ac7d4767e23ec40c,0x111211000011,[.raw 2 0x3575ff5 10 0x1330209020706013202]⟩,⟨2,0x182ce9f0047d2c7fb9e,0x1001210111001,[.raw 2 0x1f7757d 22 0x19337d317d2c042901280a193c18281701fa11012d02]⟩,⟨2,0x18ee177e99ac92eea1e,0x2111011000011,[.raw 2 0x3575ff5 10 0x12f012d012b06013202]⟩,⟨2,0x3051837c990e2b97276,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x28b76d178b8d86f7856,0x110201000111,[.raw 2 0x35fdfd5 12 0x131012d012b06012e020704]⟩,⟨2,0x2f1441e8d91a46775e,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e0207040131012d012b06]⟩,⟨2,0x5a3e1c245344b169ba,0x1201010111001,[.raw 2 0x1f7757d 6 0x12f02012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11481.length) := [(0x66036ba31d879174dc,2,39),(0x12fede08025503d398,4,39),(0xc9bc25496bffbed25e,7,40),(0x4c4926141bc1eb436dc,11,33),(0x1341cc67328bf4ea46c,13,13),(0x12f700e5c806da0ac28,13,17),(0x4f6e863b33514ad7c0,13,18),(0x1d342a18b5be6776128,13,32),(0x19dff66710d1662aa720,13,35),(0x9c9a93758ffd41dc2bc,13,44),(0x7292c8028a3a207a3d2,13,46),(0x4946162e632958d3762,13,47),(0x4c2332fb7b30cebe2f4,13,48),(0x56b70b5ec9e9e9a3272,13,52),(0x20bb5b83413222742c,14,14),(0x449ac5681aa2e59c720,14,47),(0x40e0198ddaaf375d5fa,15,44),(0x259c42fb74ca10f9e8,15,49),(0x13a1f3c6d3814ad0070,16,32),(0x195f0afedaaacdba48,16,49),(0x32d3efcd05b220990de,16,50),(0x1a6919f162e3731f6d8,16,52),(0xd9fe0d264c7fd43f0,17,17),(0x365d1ac9bcc4f6e73c,17,25),(0x1596c55b84dad06b24,18,25),(0xc20a30557b58b750cc,18,52),(0xc2bdca9470fe5a3c934,19,35),(0x19bc29839b77238bade,21,44),(0x17a3f8b9ff01505c648,22,49),(0x666aa4b4b354b524224,22,52),(0x3cf6ed585fb540347b4,23,35),(0x3183adf2b01b42d2628,24,24),(0x527bcaef5a6b867050,24,39),(0x8188954e7ff8f6c576,24,40),(0x51e82419b21b0cb42,24,42),(0xb12ebc6214ae2c722a2,24,46),(0x1a2c126e7e99ae3e0b6,24,49),(0x9cbd585ac2e7a9f058,25,28),(0x61de56280cccfe760c,25,29),(0x4edf2fb48caf6e14dc2,25,44),(0x67d6348339a2f85ef90,25,46),(0x202688a3b772ed152c2,25,47),(0x1e5914ff335d58981b0,25,52),(0x9fde930054696c533a4,26,35),(0x485b36a904a7a50c560,26,44),(0xbedaaedd104e58abfa4,26,45),(0x680d07aeb41577f1060,26,51),(0x18590fdae087288a98,27,27),(0x42a030008ba4052f22c,27,35),(0x22ee8429358cc2e09b4,27,43),(0x23e8b22310281977b68,29,29),(0xae08f5d268405a56a4,29,32),(0x14e25a68608fac1c498,29,45),(0x6adac8ad0a974a660f6,29,51),(0x31b4bbe7e443a9577dc,30,32),(0xdd748e3c1b55596b8,32,40),(0x31e4e6270217dc246fc,32,44),(0xb5b5ba1384a2b040d4c,32,46),(0x3f93740c771d2bb032,32,47),(0x667207fb97002fb4418,32,51),(0xeb5ffe2384cecb58070,33,35),(0xd741141a9de8e5e160,33,44),(0x1930f5e1826b5ea30da,33,46),(0x5fadd9779e6fb3c31d4,33,47),(0x78ec1f809577ce99ddc,33,48),(0xf02f73a30bc2ed90d10,33,51),(0x8d3b093a464f73f82e,33,52),(0x162ea7be5c83b3bfae8,35,39),(0x11c61b8dff2f81fb136,35,40),(0xa3d304fa6f66bee8f2,35,41),(0x105bf7524411b37ffee,35,42),(0x7a4e1a542c537f057e,39,52),(0x2eeccb69754d9eda,40,40),(0xc25e4a42a3d6fe66e,40,43),(0xe1fe724b4795799ac,40,49),(0x493e0b5e5c51bd409,40,52),(0x5117ff3464b9bccd880,44,49),(0xce645992ba9e8d8ba78,45,45),(0x6f095e1b6ed42d1c3d3,46,50),(0x4104b14c806be06bc37,47,50),(0x4689116a2e350de8c6d,49,49)]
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
theorem conclusion : AffineWireTree.Solves t11481 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11481

namespace W113Vega13.C00.N11483
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11483
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11483.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xc1b4f428e2318,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1737ecce59524,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x369fad71b40ec,0x2111011000011,[.raw 2 0x3575ff5 8 0x12b020b04013202]⟩,⟨2,0xccfd3a4cda38,0x110201000111,[.raw 2 0x35fdfd5 14 0x131012d012b060135012e012b06]⟩,⟨2,0x56ef5d5d6475c,0x1001010111021,[.raw 2 0x1f7757d 31 0x14350a330f300f2f0a2e232c1423021e081d121a0a1902100a014b1b012d02]⟩,⟨2,0x966da9e46dbe,0x110101000120,[.raw 2 0x35ddfdf 31 0x12d0214350a330f300f2f0a2e232c1423021e081d121a0a1902100a014b1b]⟩,⟨2,0x7ca71517602e8,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x1915f887a5a88,0x110211001111,[.raw 2 0x35f5f55 22 0x12a01290128012701261421461f141a01af11013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11483.length) := [(0x74e5226e093cc,2,28),(0xf50fc19a788a,2,39),(0x346917ef29dfa2,2,51),(0x2cd59cdbb96214,3,13),(0x8fbe425f4d68,3,38),(0x1715fa06d87462,3,48),(0x32ca93590a0354,3,50),(0xa4f7935709498,4,29),(0x2e398e7c95340,4,40),(0x13435e7832c350,4,51),(0x3364412c2f350,13,29),(0x16ac9e5884e2c,13,33),(0x310fdb8da11860,13,35),(0xe233bf5af634e,13,44),(0xab5aa194ff6f4,13,47),(0xa9b887c43856e,13,48),(0x5dfc3d7bd7434,14,14),(0x6d56d1ca84ac,14,17),(0x844841ccbc4,14,31),(0xe2441a4f3b19c,14,35),(0xab5aa194ff6f4,14,45),(0x6519e399f40dc,15,44),(0x527bc9ab84a4c,16,35),(0x102ca9e499898,17,25),(0x8ab1e534298a,17,53),(0x1b81aba1c3c78,18,53),(0x1e94c6e7a940,21,35),(0x8e35b4ec313e8,22,53),(0x30ad813527d14,23,32),(0x8e43ddfbc8ec8,24,24),(0x2f3a2f2ed04f0,24,31),(0x4bba39acee0a,24,38),(0x53cfc270a326,24,40),(0x3d481648ecbce,24,46),(0x527bc9ab84a4c,24,48),(0x3551b82a005c8,25,29),(0xec1df3500ab74,25,35),(0x9a77c8322091a,25,44),(0x211dc6c84ece6,25,45),(0x1ac59e5583648,25,46),(0x211dc6c84ece6,25,47),(0x8c98ec902565a,25,51),(0x39e1391a3b383c,26,35),(0xa3075ca9e1c16,26,44),(0x82f49fcffeeb6,26,45),(0x854c4c6900e74,26,48),(0x1942a83c1123e,26,51),(0x6b9fae0076890,27,43),(0x203268cf0cd98,28,43),(0x20822fb7aaae4,30,32),(0x2f407dcc6feb4,31,31),(0x13fa1f3cfe93e0,31,35),(0x108063f0c21ce6,31,44),(0x203268cf0cd98,31,45),(0x2b796a1c2ade8,31,53),(0x6daeab396b5e,32,39),(0x4e53174ca0bc,32,41),(0xa45b0f2271116,32,44),(0xa279d360bbf30,32,46),(0xa778f87ea5f40,32,51),(0x195255056930a,32,52),(0x35b5a6333e4bc,32,53),(0x156d9fc38c47f0,33,35),(0xa327089f0bc4e,33,47),(0x527bc9ab84a4c,33,50),(0x1a7001ce6eb018,33,51),(0x1d7c9672b1042,33,52),(0x3d602d76e4b1a,33,53),(0x32d0ab01074e0,35,39),(0x55412beefac0c,35,40),(0x383379ffe80,35,41),(0x2d7b4291a2c7,39,53),(0x95f844cd7679b,43,44),(0x205395a7afae5,44,44),(0x60cc8005e653e,44,50),(0x52ca70f4c503f,49,53)]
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
theorem conclusion : AffineWireTree.Solves t11483 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11483

namespace W113Vega13.C00.N11486
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11486
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11486.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x152a89eb6ea2,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202012f012d012b06]⟩,⟨2,0x5b228c66ed6,0x1001010111201,[.raw 2 0x1f7757d 6 0x13702012d02]⟩,⟨2,0x3bd58249a6a,0x1001010111102,[.raw 2 0x1f7755f 6 0x13702013302]⟩,⟨2,0xb15a97705da,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x7985cece6,0x110101000210,[.raw 2 0x35ddff7 6 0x12d02013702]⟩,⟨2,0x40e26df6f6,0x110101000012,[.raw 2 0x35ddff7 6 0x13302013702]⟩,⟨2,0x16f1d9024d6,0x2111001000011,[.raw 2 0x357dff5 12 0x135012f012d060132020704]⟩,⟨2,0x28780dd8632,0x2111011000011,[.raw 2 0x3575ff5 10 0x12f012d012b06013202]⟩,⟨2,0x1f6a02f3406,0x1001210110001,[.raw 2 0x1f775fd 14 0x1340131012b020708012d020304]⟩,⟨2,0x22039b8b594,0x110201000111,[.raw 2 0x35fdfd5 27 0x53605350a330a310a2d0221021f021b0215020e1e15012e020704]⟩,⟨2,0x32b68cd8288,0x110211000111,[.raw 2 0x35f5fd5 21 0xa3605330a23081f061b0219020f020d1911012e02]⟩,⟨2,0xfe268e02ce,0x110201001111,[.raw 2 0x35fdf55 21 0x1e351e31052d01270a210c1f0a033c0f0134020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11486.length) := [(0x51327ef79548,3,13),(0x66e984dde44,3,17),(0x23d97fd19684,3,25),(0x678f31262f0,3,26),(0x7be4179395a,3,48),(0x86a7b9e7998c,3,50),(0x34fefea13f6,4,40),(0x341373852388,4,46),(0xb2fba453edc,4,48),(0x12a254e9094b4,4,51),(0x194b08a73df4,7,22),(0x194e782e22c0,7,32),(0xc0f64761edc,7,44),(0xf1acdbeae8c,11,26),(0xfd185eea460,11,33),(0x674d430c5f0,13,13),(0x1877ca60ef4,13,29),(0x574210fb10e0,13,35),(0xa8a8061e8a0,13,44),(0xcdbfa860604,13,46),(0x9af44f059e,13,47),(0x2b45831d24c,13,48),(0x48b94bb458,13,53),(0x3b27ab71818,14,14),(0x14c51470270c,14,35),(0x6c81f863f8,14,38),(0x700f937a838,14,47),(0x6185089530,15,26),(0x6185089530,15,32),(0x1979cf37204,15,33),(0xa32cf9be040,15,35),(0x487e2c2f90,16,32),(0xfe293363f64,23,35),(0x1991d784fe08,24,24),(0x1979cf37204,24,31),(0x17b13165b04,24,32),(0x7ae2892254,24,40),(0x8f94ec383cc,24,44),(0x5c2029c94aa,24,47),(0x3fb08609d0a,24,48),(0x7ed3cdb5610,25,29),(0x52e476e431b4,26,35),(0xac4b3064668,26,44),(0x4dbeb199184,26,45),(0x10a759e757a,26,48),(0xb9b0eb52980,26,50),(0x326b94c793c,29,32),(0xabad57f1260,30,32),(0x656d19b0510,31,31),(0x1fb218071950,31,35),(0xd6f9185867c,31,44),(0x1c7acbe02a2e,31,45),(0x90501f95a06,32,44),(0x37535dd84bf8,32,46),(0x5cdb5d26ae4,32,47),(0x2524fb99d5a0,33,35),(0x764c4a11a64,33,44),(0x9b447085f8e,33,47),(0xb129e48d922,33,51),(0x37bc9e79288,35,38),(0x5505dba0ec4,35,39),(0x3222e4fd10a,35,42),(0x220b9df8a23,39,45),(0x1afde6cd0d8,40,55),(0x97830a9ceb7,44,45),(0x9d721335ff2,44,55),(0x4732fdb06973,45,50),(0x5ef089913b,47,55),(0x26237a495250,51,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11486 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11486

namespace W113Vega13.C00.N11487
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11487
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11487.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x4e8ce21b34a7,0x110201000111,[.raw 2 0x35fdfd5 42 0x53605350a330a310a2d0221021f021b0215020e1e1523370531052f0a2c01280220081a041912182813]⟩,⟨2,0x4fc3d031af94b,0x1001010111120,[.raw 2 0x1f7755f 21 0xf370a230220081a0618020e020d0a030f11013302]⟩,⟨2,0x6cecadb9b89b9,0x1001010110121,[.raw 2 0x1f775dd 24 0x413601293c230a221a1b321a02190e0d0182110137020304]⟩,⟨2,0x2ab7f2b586dd2,0x1001010111021,[.raw 2 0x1f7757d 23 0x23370531052f0a2c01280220181a041902182813012d02]⟩,⟨2,0x9e8bb29a87f79,0x2111011000011,[.raw 2 0x3575ff5 24 0x19374b33322f322c0228032714193c0e1e0d029313013202]⟩,⟨2,0x81e0839e46387,0x110101000120,[.raw 2 0x35ddfdf 23 0x12d0223370531052f0a2c01280220181a041902182813]⟩,⟨2,0x2c1918b83dabc4,0x2000100111100,[.raw 2 0x3fdf55f 24 0x1320219374b33322f322c0228032714193c0e1e0d029313]⟩,⟨2,0x11e6a66458f36a,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x35146f294a2e0,0x1001210111000,[.raw 2 0x1f7757f 42 0x23370531052f0a2c01280220081a041912182813053605350a330a310a2d0221021f021b0215020e1e15]⟩,⟨2,0x40c91e7f43e7f,0x110201001111,[.raw 2 0x35fdf55 21 0x1e351e31052d01270a210c1f0a033c0f0134020704]⟩,⟨2,0x1e24cb50e038b,0x2111001000011,[.raw 2 0x357dff5 12 0x135012f012d060132020704]⟩,⟨2,0xb45ea97037537,0x110101001020,[.raw 2 0x35ddf7f 24 0x137020304413601293c230a221a1b321a02190e0d018211]⟩,⟨2,0xd204bdae7907,0x1001200111000,[.raw 2 0x1f7f57f 21 0x12e020a3605330a23081f061b0219020f020d1911]⟩,⟨2,0x3a356a1d3f15,0x120101110100,[.raw 2 0x37dd5df 30 0x193704bf360929012804d82303ae200a1d01dc1b6e0d320708cc15012c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11487.length) := [(0x429411b83ef58,2,42),(0x19ec4722e28,3,17),(0xad26a65f388e0,3,38),(0x50aa4da66afa88,3,47),(0x7fe69b2b1fa04,4,40),(0x3e01577dace5e,13,13),(0x8da3424b0b6a8,13,25),(0x706d52542c610c,13,35),(0x34e40895f3000a,13,44),(0x33c648da729611,13,47),(0x1f27fe184fc1ff,13,53),(0x1c38d7ad79a386,13,55),(0xd1c4b1769e7d2,14,14),(0x21e10214f0f96,14,17),(0x32082f495025a,14,25),(0x601a6720b43fa,14,30),(0x4c9d061fb16e9e,14,35),(0x1ab89aa7fda1,14,39),(0xad7b696a26f05,14,49),(0x20e71013c671ce,14,55),(0x9fc8bae62dde8,15,26),(0x135c61478c3a8,16,32),(0x6fa6378dac17c,18,32),(0x4a30a8ff92ad6,18,33),(0xe491c708431c0,18,35),(0xe4a97e4d8e882,20,32),(0x11919689dae694,22,31),(0x18d90ffa31b842,24,24),(0x17bb2c6a9a2ae,24,40),(0x8fe50b1a5fd1c,24,44),(0x1c939486bb57e5,24,52),(0x4900ff68bcc0df,24,55),(0x17960fbd6d0608,25,29),(0x3066f332de924,25,35),(0xa31c85eb0dbd0e,26,35),(0xe6f405059c8b1,26,44),(0x3a86af2cde011,26,47),(0xd18c12ef8db75,26,48),(0x14e708f6a088db,26,50),(0xc8097c49e463c,26,53),(0x135c61478c3a8,29,32),(0x1a4097b5cf20e,31,31),(0x526e98197bca6,31,32),(0x4deb270c9328,31,38),(0x59faf77a73ceb,31,44),(0xffa791704964,32,40),(0x36d0f36aaa241,32,41),(0x4feea142ecd4d,32,44),(0x55a02136871d4,33,33),(0x1e016aa2daf9ea,33,44),(0x5f4edcc85297e,33,46),(0x19055d42a97d02,33,47),(0x255cdf98f3f67a,33,49),(0x36b15820ce468,33,53),(0x6de66145b83c74,33,55),(0x6a1160f960335,35,39),(0x13e14523c9e70,35,40),(0x7623b2487b699,35,41)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11487 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11487

namespace W113Vega13.C00.N11488
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11488.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x56213496,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013302]⟩,⟨2,0x311ecf1a,0x2111011000011,[.raw 2 0x3575ff5 29 0xf3614342d330f30192f0f2c0a2b012714231c0e0e0d28077819013202]⟩,⟨2,0xa367b2b4,0x2000100111100,[.raw 2 0x3fdf55f 29 0x132020f3614342d330f30192f0f2c0a2b012714231c0e0e0d28077819]⟩,⟨2,0x46de8750,0x2111001000011,[.raw 2 0x357dff5 12 0x135012f012d060132020704]⟩,⟨2,0x6ea0b9c4,0x110201000011,[.raw 2 0x35fdff5 22 0x13302012a01290128012701261421141a461801af11]⟩,⟨2,0x340ff644,0x110201000111,[.raw 2 0x35fdfd5 12 0x131012d012b06012e020704]⟩,⟨2,0x2190e7c,0x110211000111,[.raw 2 0x35f5fd5 12 0x131012d012b020708012e02]⟩,⟨2,0x28274d48,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e0207040131012d012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11488.length) := [(0xbac18e4,2,39),(0x40b96be32,2,45),(0x477322f0,3,26),(0xaa4ea84,4,16),(0x3b76421ec,4,44),(0x1dfeac4ba,4,46),(0x331a2f740,4,52),(0x1491081ba,7,53),(0x62b69f68,13,13),(0x1cf2aa0a0,13,35),(0x518df6,13,38),(0x5527542,13,44),(0x5527542,13,47),(0x273623ba6,13,50),(0x23e7fa6c6,13,54),(0x2d21e424,14,14),(0x66387e4,14,24),(0x1aca04d28,14,35),(0x5527542,14,45),(0x5b45a1cc,14,48),(0x77852ab0,14,50),(0x141e26b7e,14,54),(0x1bdd5dcac,16,35),(0x9fad8bfc,24,24),(0x96e4195c,24,31),(0x4e91fa4,24,38),(0xd2d91c00,24,48),(0x2e2337cc,24,54),(0x4529268,25,27),(0x1e0eb29c,25,29),(0x206249e8,25,32),(0x4b6dfc90,25,35),(0x8d1e5bf8,25,45),(0x8d1e5bf8,25,49),(0xa8fb838c,25,51),(0xcbe5a404,25,52),(0x8d1e5bf8,25,53),(0x1aa1ccbe4,25,54),(0x19906cc8,26,31),(0x204659798,26,35),(0x10f271c98,26,48),(0x28371ca2,26,54),(0x1e0eb29c,29,32),(0x206249e8,30,32),(0x1e855a8c,31,31),(0x1349ea220,31,35),(0x1b3e1457e,31,44),(0xf59a0b82,31,45),(0xf59a0b82,31,49),(0xf7e43e30,32,36),(0x33d0764,32,40),(0x64cf0ae4,32,46),(0xbe3163d4,32,48),(0xc3d73fac,32,51),(0x9616f9ea,32,52),(0x2081ebcde,32,54),(0x46dde625c,33,35),(0x3b6c8a14,33,44),(0xf9b3c410,33,45),(0xb6a7039e,33,47),(0x430cc072,33,49),(0xa4b5e434,33,50),(0x399ab5e04,33,51),(0x2c9562de,35,40),(0x42d3e52e,35,42),(0xdbb6cb1a,48,54),(0x1bbe70399,50,50),(0xe030387f,50,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t11488 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11488

namespace W113Vega13.C00.N11492
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11492
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11492.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x26d075817a,0x110101000120,[.raw 2 0x35ddfdf 30 0x12d024b33052f502c02290a241422041d381a081902180210020d01a019]⟩,⟨2,0x8aa20208,0x110201000111,[.raw 2 0x35fdfd5 25 0x1340132012d0605330a320a2e052c0a2402190618020f1411]⟩,⟨2,0x11a7636aca,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0xd9eb3ff20,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩,⟨2,0x47c2b106c,0x100102111100,[.raw 2 0x37df55f 8 0x133020204012b02]⟩,⟨2,0x9f6ab2b42,0x1001210111000,[.raw 2 0x1f7757f 25 0x5330a320a2e052c0a2402190618020f141101340132012d06]⟩,⟨2,0x7ac1b02d0,0x1001010111021,[.raw 2 0x1f7757d 30 0x4b33052f502c02290a241422041d381a081902180210020d01a019012d02]⟩,⟨2,0x14b91aa7dc,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020133020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11492.length) := [(0x3f7ad4062,2,46),(0x678c992494,4,4),(0x13fee32328,4,26),(0x92b24ebfb6,4,44),(0x7ae9ec1d5a,4,49),(0xbed5c6658,7,15),(0xac84b18b78,7,34),(0x2d0a2305e60,10,36),(0x6550297c36,11,53),(0x127f025dbc,13,25),(0x13b294ec8,13,26),(0x2dc445f38,13,31),(0x5b7b0e118c,13,35),(0x3e63b96bc,13,36),(0x5b5fc801d0,13,44),(0x296bf653d0,13,45),(0x59c1509e,13,49),(0xb09311e9c,13,51),(0x3204a0ecbe,13,53),(0x3924dd448,15,31),(0x2f4542c560,15,35),(0x3836d29fce,15,44),(0xe8c2b9d1a,15,49),(0x2268af044e,16,45),(0x85c51987a,19,45),(0x4f2213ad0,21,34),(0x161ca5239c,24,24),(0xe1284450c,24,34),(0xdf08e8354,24,46),(0x2cf22a58d6,24,52),(0x39480c058,25,29),(0x17cf5e8b5c,25,35),(0xca4d4b290,25,45),(0x49c0651666,25,46),(0x3190cb0ef0,25,53),(0x1251b07a508,26,35),(0x6dfa133860,26,44),(0x595a4c64d2,26,45),(0x335b9bf0bc,26,46),(0x2866cf11cc,26,49),(0x22f0042c3a,26,52),(0x1d32f8aab8,29,32),(0x1088334a94,29,36),(0x2240dbf0a8,29,50),(0xba9850598,30,35),(0xca4542b98,31,34),(0x6a0572096,31,46),(0x33b546e964,32,34),(0x55de8cf058,32,35),(0x57bbf0a178,32,36),(0x10f2006402,32,50),(0x15a82deb10,32,51),(0x32ec28202a,33,51),(0x2811ad80c,34,43),(0xee5d5d6d70,34,50),(0x72aeeda726,34,53),(0x43d6ec08e,35,40),(0x4ad6bf87c,35,41),(0xcb8943885c,35,44),(0x1a68144a718,35,51),(0xbedef22bbc,36,43),(0x81efcb78d6,36,50),(0x172865a0e7,44,44),(0x5e85f40afe,44,48),(0x8e0ef6adaf,44,51),(0x32d8ce3988,44,52),(0x7451c6a3bb,44,53),(0x371d85f8ff,45,45),(0xc7c3145a10,45,46),(0x40bfbf1b0c,45,48),(0xf86d1e42f7,45,49),(0x29788e74a1,45,52),(0x61cfc8de90,45,53),(0x172d6a2e37,46,49),(0xcc8b906359,46,51),(0x1090d9d177,46,52),(0x834453d591,46,53),(0x1cef361337,48,49),(0x39b44f7bbf,48,51),(0x7ef05ffe78,49,52),(0x77a1da13ee,49,53),(0x3483b63912,51,52),(0x40ee68de7a,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t11492 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11492

namespace W113Vega13.C00.N11494
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11494
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11494.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2e224f2e5118,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0x159415f5c2ec,0x12011000011,[.raw 2 0x3df5ff5 21 0x1360205310a2f0f2e0f2d0220021a0218040e0f11]⟩,⟨2,0xa3077a5818d0,0x21011000011,[.raw 2 0x3f75ff5 25 0x13602053405310a2e0a2d052c0a230220040f020e020d0f15]⟩,⟨2,0x412f78c21654,0x1120100111100,[.raw 2 0x17df55f 25 0x53405310a2e0a2d052c0a230220040f020e020d0f15013602]⟩,⟨2,0x65820312c139,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩,⟨2,0x43578f7549eb,0x100102111100,[.raw 2 0x37df55f 8 0x133020204012b02]⟩,⟨2,0x42ac7b142304,0x1001210111000,[.raw 2 0x1f7757f 33 0x5360a350f330a320a2f0f2e0a2c05251e2402191618060d3c190131012d012b06]⟩,⟨2,0x8d7662a6340,0x1102100111000,[.raw 2 0x17df57f 12 0x12f012e012d060136020204]⟩,⟨2,0x239c14b852f8,0x110201000110,[.raw 2 0x35fdfd7 34 0x12d02193601fa31192f192e01fa2c012a0729022864240a1d14196e185017048d1b]⟩,⟨2,0x425b20ab7ef4,0x110101000120,[.raw 2 0x35ddfdf 30 0x12d020a3541330f2f462c02290a24041d381a081902180210020d01a019]⟩,⟨2,0x526398911198,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x59e1cb8909a0,0x110211000011,[.raw 2 0x35f5ff5 10 0x132022404012e020204]⟩,⟨2,0x229310097ea4,0x11012000111,[.raw 2 0x3d77fd5 12 0x1360202040130012f012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11494.length) := [(0x96ba9699fd8,2,19),(0xd3503c25f7cbc,2,46),(0x3921870c6785c,2,53),(0x29f4ebeddae88,4,16),(0x31abfb045a00,4,18),(0xdbc853c05ad8,4,19),(0x3043780eca090,4,53),(0x66e106766260,7,29),(0xb772564ed82e2,7,44),(0x2ab9af968fdd4,7,53),(0xa613f79c8e10,13,13),(0x2110ec5c60cc,13,14),(0x10e5d7b23134,13,17),(0x331f04b5c28,13,32),(0x3be2921df000,13,33),(0x87905a39e992,13,35),(0xb0882467c3c2,13,44),(0x236dde607736,13,47),(0xdc90d79fce33,13,48),(0x7ef0a98ef1ed,13,51),(0xff4fedb6360,14,26),(0x25df9cbabfcc8,14,35),(0x72889b7b5f48,14,45),(0x19ff6d7246584,14,46),(0x19968563d6f90,14,48),(0x3fae86928248,15,15),(0x2ab4a58f43738,15,36),(0xb90ecd719ae,15,44),(0x85f20fb3ce0a,15,49),(0x30764bfa05b08,16,35),(0x4a822f00423a,16,52),(0x973e08c70424,17,45),(0xc6e1f537ec42,18,35),(0xe7e87ed439e8,23,49),(0x5a5d05f68a80,24,24),(0xf47575f26ff4,24,54),(0x3fae86928248,25,32),(0xadb35ce5ee54,25,35),(0x7f6a81184dac,25,45),(0x14921fb2b679c,25,49),(0x9e093559fa74,26,35),(0x353a91ddbe9e,26,44),(0xc78876cebeec,26,47),(0x178b54bb2d480,29,51),(0xddd1e4f0f0fc,29,54),(0xed0713e4efe6,30,35),(0x8d8aef1e5dc2,31,44),(0x23bb2375f1604,31,45),(0x15cb8882c3460,31,49),(0x7fedeff85ab8,32,35),(0x1b23bcd310468,32,36),(0x62f6a451239c,32,44),(0xd8814fb8c460,32,48),(0x54802695227a,32,49),(0xb418ca26ae2,32,52),(0x4027a6ab38284,33,35),(0x11cd897c86c56,33,44),(0x292b987a4ffbc,33,45),(0x1140438ed7280,33,47),(0xc3c27b6782a,33,49),(0xf6050189f812,33,51),(0x2511ae39dc8de,33,52),(0x5d1e838866b4d,35,48),(0x6d306c13f88,38,45),(0x27b813557e72,38,49),(0x2109bfa2a51,40,52),(0xdc1986a6770,40,54),(0x7f700f22e1a,41,49),(0x2faca3df9e62,41,54),(0xc818c1a5c41,42,52),(0x2d14770e1e25a,44,48),(0x106de0c1bff2,45,48),(0x5e6c9297a6479,46,48),(0x5b597171bb2d2,46,51),(0x21e3ce96cf16f,48,48),(0x4f7e36eb9ee4,48,52),(0xf7e291b87d8a,48,53),(0x8e3dbb431386,53,54),(0xee01d44ec9a0,54,54)]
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
theorem conclusion : AffineWireTree.Solves t11494 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11494

namespace W113Vega13.C00.N11496
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11496.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x321f8a870cf2ae13e4ad300,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0x545e3f68bf1ca494c87dfe0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩,⟨2,0x2051da242273c51cd6c2272,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,0xb879b2d7d505fdac4bc0200,0x120100111100,[.raw 2 0x37df55f 8 0x137022204012b02]⟩,⟨2,0x582f8cfd6e51cca948cb7c4,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x7c0fcd9bbbceffcc6cdb2a0,0x110101000120,[.raw 2 0x35ddfdf 30 0x12d020a3541330f2f462c02290a24041d381a081902180210020d01a019]⟩,⟨2,0x6788e7bab999d182c08e616,0x110201000111,[.raw 2 0x35fdfd5 25 0x1340132012d0605350a320530052f052e0a240818020d1411]⟩,⟨2,0x8c9487ef13b3ad22ea53e2,0x1001210111000,[.raw 2 0x1f7757f 25 0x5350a320530052f052e0a240818020d141101340132012d06]⟩,⟨2,0x32ca94ff36f97f8b60e2b4e,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x17c0abe00cc8e9a5c3d95d0,0x1021011000011,[.raw 2 0x1f75ff5 8 0x12b020137022204]⟩,⟨2,0x688bcc7262aef1cfbf4e64,0x100101211000,[.raw 2 0x37ddd7f 10 0x13302012b0222020206]⟩,⟨2,0x1877ed23bfdf571e98d93c,0x120101011100,[.raw 2 0x37ddd5f 8 0x13702012b022204]⟩,⟨2,0x15eca83bcf35590c8178ed4,0x100102111000,[.raw 2 0x37df57f 8 0x13302012b020204]⟩,⟨2,0x228454ab51ec0cebacee3de,0x1001010111021,[.raw 2 0x1f7757d 30 0xa3541330f2f462c02290a24041d381a081902180210020d01a019012d02]⟩,⟨2,0x20310e1c6801dab0b055b4c,0x1001210111001,[.raw 2 0x1f7757d 32 0x193201fa31192e01fa2c012a0629032864240a1d1e196e18461703f419012d02]⟩,⟨2,0x16bef9cdbe64ac1470a5a14,0x110211000011,[.raw 2 0x35f5ff5 10 0x132022404012e020204]⟩,⟨2,0x1f1825e921da1e04429f3e8,0x1021010100011,[.raw 2 0x1f777f5 8 0x12b022204013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11496.length) := [(0x7b8b61865bd5724e35d1f18,13,13),(0x13081440e62a8be6cb6e62d4,13,44),(0xe581293a8466e5521c9b5a,13,47),(0x21e312a1281c6f56aa485482,13,51),(0x2c9952a613406edacef1f2,13,55),(0x6b1fe88d96f04b98cb4f85c,14,14),(0x16abee6ec8a0767bd2bdfe8c,14,44),(0x163a5504d96841be924f424,15,15),(0x3957213f5142cf0204e4084,15,44),(0xee645612de093b675f06108,15,49),(0x4be665066f813a87c06f05c,15,50),(0x6db2515774a80f7186ef2a8,15,53),(0xac59139f729527bc6886f8,16,35),(0x2142164fd22176f2cc7a943a,16,55),(0x1732cf9dc63e67d8e02f940,17,46),(0x3b8ac19286b8cc7c3664e64,17,54),(0x2d9efc34ed37e216af45388,18,48),(0x772fcb839b4c96bf1167eae,18,55),(0x65a3cab3ed0b51f5cc1c98c,19,55),(0x124fc0a8bf1bef793c180f88,21,44),(0x37579146eff221a6b5fe4b8,21,53),(0x2e77837e68df5853758ca58,22,25),(0x1f1cdc7a8d9553482ed78,22,31),(0x1886f0fe457377cd8b917644,23,35),(0x507d8e83e7388edb999f7c8,24,24),(0x6f2a59be81045011cea480,24,29),(0x11bce9060cd988ff3ece1ea,24,38),(0xe20cb29ae123937b902e2a,24,40),(0x217e11a2b80499f83131d4,24,41),(0x11cc5821ac44c88ac97c9f0,24,42),(0xa1ab1215125cc329bd4e0c4,24,50),(0x9cdcd8c444fd9643e1b6188,24,53),(0x452ba694a845428a4adb140,25,28),(0x8800f4465a29558758512,25,39),(0x4f65505751e27d4bf6edf6,25,40),(0x2a75690ecc0054d4e83cbb8,25,46),(0xc8a04d9ab9a7b6e70c85e8c,25,53),(0x36e90a2bbb16b008c0eb80c,26,26),(0x1da4a2edc1e0bbecc2e96f00,26,35),(0x32bbaef876aff0ae3535ce2,26,47),(0x135b3ba112315344c7939f48,26,53),(0x2c880af22a69dfb1474e9ada,26,54),(0xe9ee286982aa27369231484,27,49),(0x17b0f2bd162ee18690862d0,28,36),(0x3256408733670f007626eb0,28,49),(0x12b915b08bb7e6c81237014,29,29),(0xc84176500417f0bc2cc9e8,29,49),(0xb3247d0d1c7e0954173af4,29,51),(0xee8d8e3262988ad34cd3bc0,29,55),(0x1020cd558f57a6465541920,31,35),(0xc8eb59e1cb3978c9d0f9b34,31,44),(0x4db0262dc0d00eace766730,31,53),(0x18eb1a820f7d6a7579e20b04,32,53),(0x30a39511ee84affe4992a14,33,44),(0xe69fc44d3b982c76792eb02,33,49),(0x10f73abfed8d301e5e480998,33,51),(0x581dbcb203745dbe244f53c,33,53),(0x2708a98626c482684539790,33,54),(0x62f49d03a9f989ed42c706,34,42),(0x12f0d9cc2d7d17f3ac2c8d8,35,39),(0x37891eb0b02c1c93279668e,35,41),(0xd7ca51f6394f3bc12d3b90,38,49),(0x18a84f47a0a2548219271d9,38,51),(0x123013a910bbedd2f6d8ebe,38,53),(0x8d44ba481eb3918fccdd92,39,52),(0xa9161c7d055b810b79d524,40,43),(0x13e432a530c83e8ae2c19c0,40,52),(0x1493e11241714cc3974ceb9,40,55),(0x176bda90ae553f82ac8e606,41,49),(0x1bbe9026af7fb689b6cb26c,41,50),(0x3bdc6b1426475a229773f41,42,45),(0x13b8d404eed9c779a140e34,42,52),(0xf792cef5fd390d3a247318a,47,55),(0xcb174736ae0d61f4e546a43,48,48),(0xa453b09bbb0e6ce5a8aa65a,54,54)]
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
theorem conclusion : AffineWireTree.Solves t11496 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11496

namespace W113Vega13.C00.N11497
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11497
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11497.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x1952440,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0x91f820,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩,⟨2,0xbc9c06,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13602013202]⟩,⟨2,0x1d238c,0x2100100111100,[.raw 2 0x37df55f 6 0x13602012b02]⟩,⟨2,0x3753a0,0x100102111100,[.raw 2 0x37df55f 8 0x133020204012b02]⟩,⟨2,0x153f71e,0x1001210111000,[.raw 2 0x1f7757f 35 0x4b37323502ac33192d01fa2c0729032832240a1d028e18280d058a1701340132012d06]⟩,⟨2,0x4bc3f0,0x1001010200111,[.raw 2 0x1f77fd5 29 0x13702020401e13501e13302290b280227142101c820141a5a0d05d513]⟩,⟨2,0xc4deb6,0x110201000111,[.raw 2 0x35fdfd5 35 0x1340132012d064b37323502ac33192d01fa2c0729032832240a1d028e18280d058a17]⟩,⟨2,0x929ff2,0x110101011120,[.raw 2 0x35ddd5f 21 0x5330a2d052c02210220021a0218020d0a11013702]⟩,⟨2,0x208716,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013702]⟩,⟨2,0x67f576,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b020133020204]⟩,⟨2,0xe8f4a6,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13702012a012901280127012614214620141a01af11]⟩,⟨2,0x6b24d4,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0203040137020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11497.length) := [(0xa46394e,2,45),(0x8e195e4,2,46),(0x1059a8e8,2,53),(0xd3e1586,2,55),(0x70a2e20,4,14),(0x102f674,4,29),(0x12c7a59e,4,44),(0x8eeb382,4,46),(0xe73d8be,4,50),(0xb5cecc4,4,51),(0x558f20,4,55),(0x1540931c,7,10),(0x13024e38,7,34),(0xbc50408,7,44),(0x428130,13,13),(0x646d54,13,14),(0x101c00,13,32),(0x4dabb4c,13,35),(0x2fe4884,13,44),(0x21f721c,13,48),(0x2e04424,13,51),(0x95d7d8,13,54),(0x764c14,14,24),(0x46ac300,14,35),(0xa0cf12,14,44),(0x3d47724,14,54),(0x1509900,15,32),(0x184368,15,35),(0x18a36e8,15,44),(0x2b861d8,24,24),(0x461b84,24,25),(0x6395548,24,35),(0x430f648,24,48),(0x3cb5c8,25,25),(0x176c95c,25,29),(0x1333c08,25,35),(0xb4168a,26,44),(0x17cb4aa,26,45),(0x17cb4aa,26,52),(0x4790b68,26,54),(0x33be1bc,31,34),(0x362ea6e,31,44),(0xb009dc,31,45),(0xbc2b90,31,52),(0xc21b4,31,53),(0x7f2f94,32,32),(0x1bdf7e4,32,36),(0xfcce6,32,40),(0x18b0276,32,45),(0x1dbb1c6,32,50),(0x54f2bc6,32,51),(0x3af3888,33,45),(0xbc2b90,33,46),(0x2477046,33,49),(0x167c842,33,52),(0x988dc0,33,54),(0xbdb64f0,35,35),(0xb0ae9d8,35,44),(0xd0d85b0,35,45),(0xbb1ed50,35,48),(0xd0d85b0,35,52),(0xf15988e,35,55),(0x72b664e,44,48),(0x57990af,45,48),(0x29f9645,45,51),(0x1d66ce8,46,48),(0x64d6f42,46,51),(0x1d66ce8,48,48),(0x57990af,48,52),(0x1e5a0b4,48,54),(0x29f9645,51,52),(0x16c3c56,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11497 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11497

namespace W113Vega13.C00.N11500
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11500
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11500.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x23e86207756f2d0ce,0x1001010100120,[.raw 2 0x1f777df 22 0x136024133412c022914240a233021041d020d018211]⟩,⟨2,0x1597c3416f6cbd8b8,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013502]⟩,⟨2,0x3d6ed7eba2688dbb4,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0x14e6fb5fc4370797c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x305b761fbf89dcb16,0x1001010200111,[.raw 2 0x1f77fd5 37 0x1360131012b063234029333323002932c0829022864243223642201f020141d0a0d058a19]⟩,⟨2,0x376083dc9734a194a,0x110101000120,[.raw 2 0x35ddfdf 30 0x12d0205345f33052f052e642c032914241422021d4c1a0619020d01cd19]⟩,⟨2,0x3eeb636504ee18d1e,0x100102111100,[.raw 2 0x37df55f 8 0x133020204012b02]⟩,⟨2,0x1722e9f8ab1aa93d0,0x110201000111,[.raw 2 0x35fdfd5 42 0x131012d012b06019634048d33322f01962e04bf2c1029042802de246422141d321903fe180a0f0af81b]⟩,⟨2,0x4781652b088f529a,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013202]⟩,⟨2,0x1dd5b9e8cd0b81020,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x4214a2686fd032a52,0x1001210111000,[.raw 2 0x1f7757f 42 0x19634048d33322f01962e04bf2c1029042802de246422141d321903fe180a0f0af81b0131012d012b06]⟩,⟨2,0x1421d6f3a4ea70c94,0x110101211000,[.raw 2 0x35ddd7f 37 0x3234029333323002932c0829022864243223642201f020141d0a0d058a1901360131012b06]⟩,⟨2,0x19fd28e4a890c30a,0x1001010110120,[.raw 2 0x1f775df 16 0x13602040401330131012d012c012b0a]⟩,⟨2,0x9c289d270a8d1378,0x110101010120,[.raw 2 0x35ddddf 16 0x12d020404013601330131012c012b0a]⟩,⟨2,0xa875aed34686dd74,0x110101011021,[.raw 2 0x35ddd7d 22 0x4133412c022914240a233021041d020d018211013602]⟩,⟨2,0xa4a7316fd6f594e6,0x110101001020,[.raw 2 0x35ddf7f 16 0x133012d012c0601360131012b020408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11500.length) := [(0xa56a397ec208c7d0c,2,15),(0xb298ba80b73438ff28,2,34),(0xc66cef19ba117aa50,2,36),(0x42ce5dca780823a,2,41),(0x13677dd7c080d3d55e,2,45),(0x97f4e378444c85dda,2,53),(0x28cd50a50e08f7b8c,4,13),(0x1282bdc67c47055938,4,18),(0x640f738549b9e782,4,39),(0x663ed31b3d8a976,4,40),(0x86ed295cb830cfaac,7,15),(0x1970a507b6aea6b2c4,7,34),(0x5bdf10df692100f1da,7,44),(0x298f8373a2e529e7c0,7,46),(0x1954e1cad192e9594,13,13),(0x288236bdc7fb65090,13,25),(0x772a07cb8769ffa4,13,29),(0x16e474fb05831d230,13,33),(0xcb279f2502aefb848,13,44),(0x224f10558093b9630,14,29),(0x22d5dfca00b0d3380,14,34),(0xee461ff41de168af4,14,36),(0x13f849f8b8d4abb18,14,45),(0x1f392a81cdaeef166,14,46),(0xe2ef7be8de02242b2,14,48),(0x412d468a6308c46bc,14,51),(0xdb6e24d5a24ff2a4a,14,52),(0xe054aee92d37f38c,15,24),(0x181d9dd5a40c68028,15,31),(0x2072f07df33ad24e8,15,32),(0x35a162d92eaf7aa94,15,35),(0x72682422b965d4766,17,49),(0x11e1cd6dfd0cc4814,21,52),(0x4440892befd939dc0,24,44),(0x162ff4ece9ac5c84c,24,46),(0x18b1bd1c9e894de2e,24,48),(0x11b49f74f6d6ff402c,24,51),(0x2e0096d154c2f87d4,24,52),(0x505b71b431895ad2,24,53),(0xf8a25f7db995a416a,24,54),(0x28f594e4031910d8,25,29),(0x19c8c9cd02d4f4010,25,35),(0x680cd463f9c900ac6,25,46),(0x1931f2c91ddf8a800,25,54),(0x43b35f428b3887ff8,26,35),(0x897ee767e7febca0,29,33),(0x8e02338aa20f98580,29,48),(0x43718659c6fadc84c,29,51),(0xa85c36a3124509fac,29,52),(0x93dbc06f645739764,31,34),(0x1d0eab8eeea8d1ea0,31,44),(0x1da0a91b35092a4b6,31,45),(0x201d01f55c6def5508,32,36),(0x18462fbcdc2b96f4,32,40),(0xb4531575672c7f104,32,44),(0x1188892a69658ab274,32,48),(0x75709523db819ede4,32,51),(0x11d412228532919f5c,32,52),(0x1b81f169d6e7762a8,33,36),(0x8edb43397fec336,33,44),(0x8cd307d6ecb13fd40,33,45),(0xe37dcd96556ad7aca,33,49),(0x34caafff173fdb03f8,35,35),(0x3fa5cfe312cbb88,35,38),(0x270fd9658e86b439a,35,52),(0x650da0f304fa7661e,43,48),(0x30be3fc2eb7a992ee,44,44),(0x67513d554888d1fee,44,48),(0x6c2fbbbe8d26fab17,44,49),(0x1b45ba90ba0a4c1321,46,48),(0xb98742030d5dd19e3,49,52),(0xb396afd3d6cdf10e1,49,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x327f89cd21a4f24a8,![1,-2,-1,-4,0,2,1,1,2,1,1,-3,-3]),(0x85a2a93ce8c75b4,![17,40,29,-6,-14,8,6,-11,-16,-21,-14,-28,-1]),(0x613131b0faef8c,![0,22,5,-11,-17,-40,-13,26,8,23,7,-2,-8])]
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
theorem conclusion : AffineWireTree.Solves t11500 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11500

namespace W113Vega13.C00.N11501
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11501
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11501.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x52aa72474e75a,0x110201000111,[.raw 2 0x35fdfd5 38 0x131012d012b0619364b3401fa33192f4b2e02932c092901280196243222141901fa1805a319]⟩,⟨2,0x128065a94aa7e,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x199d799605c8c,0x110101000120,[.raw 2 0x35ddfdf 30 0x12d0205345f33052f052e642c032914241422021d4c1a0619020d01cd19]⟩,⟨2,0x85add4a3350a,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013502]⟩,⟨2,0x1544e204ba542,0x1001210111000,[.raw 2 0x1f7757f 38 0x19364b3401fa33192f4b2e02932c092901280196243222141901fa1805a3190131012d012b06]⟩,⟨2,0xc8690a0666c,0x100102111100,[.raw 2 0x37df55f 8 0x133020204012b02]⟩,⟨2,0x8e82bbb7a02,0x1001210111001,[.raw 2 0x1f7757d 26 0x7d31192e7d2c0329022832240a1b141932181e1701fa15012d02]⟩,⟨2,0x1f74a89177d4a,0x2100100111100,[.raw 2 0x37df55f 6 0x13502012b02]⟩,⟨2,0x20029fbc445c8,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13502013202]⟩,⟨2,0xc942d5658620,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013502]⟩,⟨2,0x15102e3f65836,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11501.length) := [(0xcb5e00a397e1f4,2,34),(0x7fe3fd1ad4fa,2,41),(0x25cad7e544757a,2,44),(0x561af1e5ec0778,2,46),(0x1393e878891c16,2,51),(0xf0390fe29ff8,4,14),(0x1a82a226f9f28,4,16),(0x29c625298f9a97,4,44),(0x2685b2dd05bc2,4,47),(0x2c436b1f4f9f8,4,51),(0x9d3c2dadb45af,7,44),(0x830339031d638,10,36),(0x3cc6d47d98a8,13,31),(0x9e4c57fd9a9a,13,33),(0x5472f2566c380,13,35),(0x19639affd291c,13,48),(0x19b9d978452a2,13,53),(0x41f76b36507c4,14,26),(0x26143be808654,14,33),(0x24fde1d73748e,14,44),(0x4cb2917d8b3e,14,45),(0x1ff5a0ec6d4a,14,48),(0x1db190ade3b9a,14,52),(0x206263b6a1b02,14,53),(0x470c8152fdc8,15,15),(0x17779675c2c5a,17,48),(0x1b4f1c59c152c,17,52),(0x129f28a3a6f54,19,54),(0xaa465d5953758,20,35),(0x5761f769bd898,21,36),(0x285558bc6a378,22,35),(0x6ec69efec4fe,22,52),(0x111b8791e889c,22,54),(0x485eb2bf47a50,24,24),(0x32b4dafb98f04,24,34),(0x29320ad12f030,24,36),(0x63615ea40e30,24,40),(0x8a1c3b8501d4e,24,52),(0x24f0c46ccf23c,25,29),(0x199fae42459008,25,35),(0x2d4dc6e75bf30,25,44),(0x12ee6990b93de,25,46),(0x15d63071992d6,25,49),(0x54e8fb1db8852,25,54),(0x2b38dd7f0c740,26,35),(0xa21d6cade3ee8,26,45),(0x12abe267baef2,26,48),(0x7f04f36f23c44,27,45),(0x5c6e2f8c67d32,28,54),(0x1633e869ef4e8,29,36),(0x190d2140ccd8,29,51),(0x632c3062ac982,29,52),(0xbc305a69f4d2,30,54),(0x6d6181d6a4dbd,31,44),(0x1fb2f99d8f28c,31,45),(0x5f4fc1bdb15c,32,34),(0x145608b891b998,32,36),(0x1ec3e877ae318,33,33),(0x1364121c434dba,33,35),(0x623c97080da6e,33,45),(0x34eccadbf268a,33,49),(0x251099cac38e5,33,51),(0x1816936c154d6,33,53),(0x14fb08acb11b8,35,39),(0x3c8d44215d60,35,40),(0xe4e354db9f40,35,41),(0x23a6d8f3adb236,35,44),(0x9c3362bdb2f8a,35,48),(0x35fe359179130,36,43),(0xdbf29b1ba7f0,38,52),(0x73ce1b2c8443,39,54),(0xd438c1516673,41,54),(0x6c5fde476675,42,45),(0xdbb0418a13c3d,44,54),(0x10cce463b15abf,46,48),(0xb44fe8a69ced,46,52),(0x1ad6969793cf5,48,48),(0x12ca2a7c9e8cab,49,49),(0x13a6723e8581f7,49,52),(0x14003ec52d37b,52,53),(0xf9cbca07c1e02,53,53)]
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
theorem conclusion : AffineWireTree.Solves t11501 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11501

namespace W113Vega13.C00.N11502
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11502
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11502.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x325be4a620,0x12011000011,[.raw 2 0x3df5ff5 21 0x1350205340a310f2e052d021a0211020f040e0f11]⟩,⟨2,0x435c7ee0e0,0x11012000011,[.raw 2 0x3d77ff5 21 0x13502053305310a30052d021a0211020f040e0f11]⟩,⟨2,0x319b6e6a1a,0x100102111100,[.raw 2 0x37df55f 8 0x133020204012b02]⟩,⟨2,0x20cc70d05c,0x1001210111000,[.raw 2 0x1f7757f 32 0xa350a3437330a2f142e372c02291e2402193218020f018c170131012d012b06]⟩,⟨2,0x13ddfec1be,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩,⟨2,0x128d732b1c,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x1e2fd5dd6c,0x110201000110,[.raw 2 0x35fdfd7 34 0x12d02193501fa31192f192e01fa2c012a0729022864240a1d14196e185017048d1b]⟩,⟨2,0x351e3fe3b0,0x110101000120,[.raw 2 0x35ddfdf 30 0x12d0205345f33052f052e642c032914241422021d4c1a0619020d01cd19]⟩,⟨2,0x9a5a07024,0x110201000111,[.raw 2 0x35fdfd5 32 0x131012d012b060a350a3437330a2f142e372c02291e2402193218020f018c17]⟩,⟨2,0x1007fe2708,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0xdfc49b5b4,0x110211000011,[.raw 2 0x35f5ff5 10 0x132022404012e020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11502.length) := [(0x1524fa035a0,2,16),(0x17f0f5c3f66,2,44),(0xb5f312ef298,2,46),(0x2b31b292eb4,4,44),(0xe5569c983e,7,44),(0x2831a5b6fa4,7,46),(0x2baebbb99c,13,13),(0xfee9562c4,13,14),(0x14c9ecaa28,13,18),(0x3e55d486c0,13,22),(0x16df7cb438,13,26),(0x7901e0608,13,31),(0xb16991e98,13,32),(0x335cd0a0cc,13,33),(0x33e83abec,13,40),(0x7b60fe2a0,13,47),(0x4b3c692f6c,13,51),(0x4fe674dba6,13,52),(0x6d8e74670,14,16),(0x10d8fb76a8,14,19),(0xe035b9178,14,26),(0x24b6b0498,14,44),(0x1ba6f7c8dc,14,45),(0x8f3a1a5fd0,14,46),(0x2c15af3a34,14,48),(0x6eb082ed66,14,51),(0x24793cb70,15,15),(0x3929c8810,15,26),(0x71040c07f4,15,35),(0x2130d4c6a68,15,36),(0x6116f1b6d0,15,44),(0xabdf152bd4,15,53),(0x82262d7e88,17,45),(0x5cc9177a34,17,49),(0x4c050bf47c,18,48),(0x511e6d86a6,23,49),(0x1aee1d8740,24,24),(0x9be664fd20,24,52),(0x15a4cc3068,25,29),(0x4e6aad170,25,32),(0x9e71214d18,25,35),(0x851c9632a4,25,45),(0x14e16fa9b4,25,46),(0x631b38e10,26,26),(0x3caf2e140,26,33),(0xb440286028,26,35),(0x574da25040,26,44),(0xcf6bf25f36,26,49),(0x95818967c,26,52),(0x7382f35f20,27,49),(0x915a901de8,29,36),(0x64e89e23f0,29,48),(0x118efd91a80,30,35),(0xd4209ea6c,31,35),(0x95a6ac6d0e,31,44),(0xcdc68f87a4,31,45),(0xa869798350,31,49),(0xc9c7c7f4fc,32,35),(0x1ffb20fb960,32,36),(0x289b51d42a,32,49),(0x8bcc3118,33,33),(0x1bf376d3240,33,35),(0x120c5c9cc28,33,45),(0xc3c0b08a4,33,48),(0x576a96c47e,33,49),(0x844af2a232,33,51),(0xf70f4fcb88,35,48),(0x12ed810e78c,35,51),(0x4be5fa2ab1c,36,53),(0x1187831bb4,38,49),(0x7dc8e856c,40,53),(0x3cb8e0a98,41,53),(0x1facf66bdb5,44,48),(0x50753560d6,44,51),(0x57269041bf,44,52),(0x35cf116c28,45,48),(0x1639210a8fa,46,48),(0x45568a5877a,46,51),(0x8c3f463ad1,48,48),(0xae89df7f27,52,52),(0x1ddfb24cbe4,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11502 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11502

namespace W113Vega13.C00.N11504
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11504.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x8fb75ee,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩,⟨2,0x155abe4a,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0x12dd450a,0x110201000110,[.raw 2 0x35fdfd7 26 0x12d027d31192e7d2c0329022832240a1b141932181e1701fa15]⟩,⟨2,0x76c64c1,0x1001210111001,[.raw 2 0x1f7757d 26 0x7d31192e7d2c0329022832240a1b141932181e1701fa15012d02]⟩,⟨2,0x2faebfd,0x2011010000111,[.raw 2 0x3d77fd5 10 0x133020130012f012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11504.length) := [(0x26cc9,0,0),(0x4d85f,0,1),(0x4d484,0,2),(0x4d859,0,3),(0x4da08,0,4),(0x4d59e,0,5),(0x4daf9,0,6),(0x4d2cf,0,7),(0x4d599,0,8),(0x4d540,0,9),(0x4d594,0,10),(0x4da87,0,11),(0x4de04,0,12),(0x26a7b,1,1),(0x4d70f,1,2),(0x4d800,1,3),(0x4d725,1,4),(0x4d98c,1,5),(0x4d844,1,6),(0x4d9d6,1,7),(0x4d983,1,8),(0x4d4d5,1,9),(0x4da23,1,10),(0x4d14c,1,11),(0x4d625,1,12),(0x26b8a,2,2),(0x4dac0,2,3),(0x4d8dc,2,4),(0x4d88b,2,5),(0x4d8ca,2,6),(0x4d8e1,2,7),(0x4d894,2,8),(0x4d550,2,9),(0x4d734,2,10),(0x4d31d,2,11),(0x4d66a,2,12),(0x4aafee54,2,44),(0x26ad443b,2,48),(0x3dec04f2,2,49),(0x26c35,3,3),(0x4d601,3,4),(0x4d75c,3,5),(0x4d5ad,3,6),(0x4d985,3,7),(0x4d762,3,8),(0x4d62f,3,9),(0x4d985,3,10),(0x4d4d4,3,11),(0x4d5be,3,12),(0x391f4481,3,48),(0x26af6,4,4),(0x4d73e,4,5),(0x4d629,4,6),(0x4d7cc,4,7),(0x4d74f,4,8),(0x4d76e,4,9),(0x4d924,4,10),(0x4d787,4,11),(0x4d77f,4,12),(0x122916,4,15),(0x2dd05fc,4,16),(0x11d1cb89,4,24),(0xad9ec24,4,36),(0x93f0b716,4,45),(0x22130b7b,4,52),(0x26b13,5,5),(0x4d626,5,6),(0x4d698,5,7),(0x4d62e,5,8),(0x4d9d2,5,9),(0x4d569,5,10),(0x4db39,5,11),(0x4d6ed,5,12),(0x26b3b,6,6),(0x4d732,6,7),(0x4d61c,6,8),(0x4d78b,6,9),(0x4d904,6,10),(0x4d98f,6,11),(0x4d7d1,6,12),(0x26a0b,7,7),(0x4d69f,7,8),(0x4d88c,7,9),(0x4d2d5,7,10),(0x4d8b6,7,11),(0x4db25,7,12),(0xf8c6592,7,29),(0xc7d6120,7,35),(0x5e713a2a,7,44),(0x9ade92e7,7,51),(0x26b17,8,8),(0x4d9d1,8,9),(0x4d56f,8,10),(0x4db3f,8,11),(0x4d6f0,8,12),(0x26c85,9,9),(0x4d70b,9,10),(0x4d5b8,9,11),(0x4d569,9,12),(0x269bd,10,10),(0x4daa9,10,11),(0x4dcf8,10,12),(0x2692f,11,11),(0x4d757,11,12),(0x9e5d9324,11,35),(0x269ef,12,12),(0xe6f5df,13,13),(0x34eb518,13,29),(0x74bb8a2,13,33),(0x82791427,13,35),(0x21ebb73f,13,36),(0xe81660b,13,44),(0x1274135b,13,45),(0x1c2177ae,13,48),(0x149832a8,13,49),(0x50b3e2b0,13,50),(0x4d345f7,14,29),(0xc3b6ddb,14,35),(0x15aa4163,14,44),(0x12a415d,15,25),(0x1abe99,15,33),(0x5661401,15,44),(0x181590f8,17,48),(0xdcb9b8e,17,49),(0x12e724f,19,35),(0x3a3df70,21,49),(0x819b6b1,23,49),(0x2517d670,24,48),(0xce4c65a,24,49),(0x29673b8c,24,51),(0x9d5d609,25,32),(0x2fe3c2a4,25,35),(0x6de2648,25,45),(0x547b1481,25,46),(0xf54172f,25,49),(0x3f5f77ad,25,51),(0x20469379,26,45),(0x1a0c219a,26,48),(0xf69c560,26,49),(0x3be1d9f,26,51),(0x603ea9,28,48),(0x67d46b2,28,49),(0xb484143,29,52),(0x300548f1,30,35),(0x25fffcc2,32,34),(0x489fc25c,32,36),(0x2df2df67,32,44),(0xe5d638b,32,46),(0x7c92677,32,48),(0x199ba1fd,33,45),(0x3d0fd09,33,48),(0x1ad2d32,33,49),(0xd1fb57c7,34,52),(0x12a7a4c23,35,45),(0x24ed553c,35,50),(0x4e75d811,35,52),(0x6d28d200,36,36),(0x23112dd8,36,44),(0x27b76805,36,50),(0x1451f9f0,36,51),(0x1cfa646,38,49),(0x398f8302,44,45),(0x2ef6a759,44,51),(0x184f8de2,44,52),(0xb94d6c74,45,45),(0xa4edaa7,46,52),(0x9713d87,47,48),(0x515d6e00,47,51),(0x83a3a320,48,50),(0x369f8d3a,48,52),(0xc1a5bc6,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x37220,![21,-40,-21,-21,-5,26,1,35,26,-3,35,-35,-37]),(0x57a28,![6,5,-40,7,33,-12,25,12,-12,-2,2,35,-24]),(0x18e813,![40,-12,-31,-17,12,-5,19,-9,-5,-8,13,24,14]),(0x9b4ad,![13,40,32,35,5,-30,7,-22,-30,-35,-4,2,40]),(0xbf8f6,![20,-21,0,21,12,-1,-23,40,-1,-4,16,-24,19]),(0xdf142,![36,24,38,-23,-25,-23,-36,25,-23,19,28,40,-40])]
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
theorem conclusion : AffineWireTree.Solves t11504 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11504

namespace W113Vega13.C00.N11506
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11506
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11506.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x426d2,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0x389bc,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩,⟨2,12937,0x1001200111100,[.raw 2 0x1f7f55f 10 0x12e0202040132022404]⟩,⟨2,0x4df1d,0x110201000110,[.raw 2 0x35fdfd7 24 0x12d0219347d317d2c042901280a1f0a193218281701fa13]⟩,⟨2,40764,0x110201000111,[.raw 2 0x35fdfd5 12 0x131012d012b06012e020704]⟩,⟨2,31505,0x1001210111001,[.raw 2 0x1f7757d 24 0x19347d317d2c042901280a1f0a193218281701fa13012d02]⟩,⟨2,91583,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e0207040131012d012b06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11506.length) := [(6039,0,0),(14999,0,1),(14821,0,2),(14586,0,3),(13420,0,4),(13354,0,5),(13180,0,6),(13887,0,7),(13319,0,8),(13649,0,9),(12334,0,10),(14074,0,11),(14127,0,12),(6141,1,1),(12832,1,2),(12745,1,3),(13939,1,4),(14232,1,5),(14035,1,6),(13826,1,7),(14187,1,8),(14006,1,9),(14861,1,10),(12535,1,11),(12638,1,12),(0x106bae,1,35),(6434,2,2),(13076,2,3),(13857,2,4),(13820,2,5),(13983,2,6),(13362,2,7),(13819,2,8),(13589,2,9),(14548,2,10),(13648,2,11),(13562,2,12),(6523,3,3),(13841,3,4),(13985,3,5),(13944,3,6),(13695,3,7),(14007,3,8),(13828,3,9),(14528,3,10),(13012,3,11),(13063,3,12),(0x19441b,3,48),(0x237f50,3,49),(6810,4,4),(13565,4,5),(13593,4,6),(13644,4,7),(13565,4,8),(13605,4,9),(13424,4,10),(13856,4,11),(13858,4,12),(0x74d6f,4,14),(459,4,53),(6657,5,5),(13596,5,6),(13413,5,7),(13365,5,8),(13385,5,9),(13301,5,10),(14472,5,11),(14346,5,12),(6763,6,6),(13779,6,7),(13586,6,8),(13702,6,9),(13280,6,10),(13744,6,11),(13779,6,12),(6656,7,7),(13413,7,8),(13389,7,9),(13688,7,10),(14484,7,11),(14340,7,12),(0x8af0a,7,32),(6692,8,8),(13404,8,9),(13294,8,10),(14471,8,11),(14360,8,12),(6714,9,9),(13493,9,10),(14403,9,11),(14285,9,12),(0x118ea6,9,48),(5726,9,49),(6274,10,10),(14414,10,11),(14352,10,12),(5730,11,11),(11806,11,12),(0x154d8f,11,51),(6048,12,12),(62240,13,13),(61219,13,25),(44355,13,33),(0x6478b,13,35),(0x72ae2,13,44),(0x4d91f,13,48),(0x12184c,13,50),(39253,14,25),(0xbb088,14,35),(0x1b8ef,14,49),(0x22caf,15,33),(0x201b4,15,44),(19958,15,53),(71188,16,32),(0xb8b9f,16,35),(37362,16,51),(0x35791,17,48),(0x59665,19,35),(93091,23,49),(0x2bd1a,24,24),(64996,24,36),(0x3e0e4,24,48),(0x408ff,24,49),(0xe0042,24,51),(0x3230f,25,32),(0x3726e,25,35),(0x8c862,26,45),(0x3089a,26,53),(40994,28,49),(0x5e39e,31,36),(0xa75ed,31,44),(0x563fd,31,51),(0x36a8a,31,52),(0x34f53,32,34),(0x129423,32,36),(0x730c6,32,44),(0x82320,32,46),(0x6ce24,32,47),(0x8438a,32,48),(0x8abe0,32,50),(2011,32,52),(37022,33,33),(0x1babb5,33,35),(0x1455b7,33,45),(0x49a95,33,49),(60770,35,39),(0x38149,35,44),(0x67753,35,45),(0xd5a4f,35,50),(0x1ad77c,35,51),(27028,36,40),(0x64bf7,36,44),(31885,36,50),(0x4d263,36,52),(42015,40,49),(1961,40,50),(0x10f627,44,48),(0xa1e4d,44,51),(0x257451,44,53),(0x1b40d3,45,45),(0x11a308,45,53),(0x88002,46,48),(0x532c5,47,48),(0xee386,47,51),(0x1ac706,48,53),(0x549c5,49,49),(34381,49,50),(50012,49,51),(0x1dd89b,49,53),(3584,50,50),(0xf9d1a,50,52),(0x16caf5,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(524,![32,-38,-19,-25,7,17,9,9,17,12,32,-40,-35]),(365,![38,-11,-34,-13,2,-10,13,-25,-10,-16,22,40,31]),(24276,![2,1,2,0,3,-2,2,-4,-2,4,-3,-2,0])]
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
theorem conclusion : AffineWireTree.Solves t11506 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11506

namespace W113Vega13.C00.N11507
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11507
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11507.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xd6d58d02ee,0x110201000111,[.raw 2 0x35fdfd5 21 0x131012d012b060535052e021f02190418020d0a0d]⟩,⟨2,0x4e0da22ee0,0x110211000011,[.raw 2 0x35f5ff5 10 0x132022404012e020204]⟩,⟨2,0x1340cfb3656,0x120100111100,[.raw 2 0x37df55f 23 0xa3505330531052d0420021a0218020d0a040f13012b02]⟩,⟨2,0xf3af825372,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩,⟨2,0xc73a4db5ac,0x110101000120,[.raw 2 0x35ddfdf 17 0x12d020535052e021f041a0219020d0a0d]⟩,⟨2,0x83ec19f74c,0x110201001011,[.raw 2 0x35fdf75 31 0x13201310130012d012c0a0a3405330531052d022002190418020e14070f13]⟩,⟨2,0xdd3c9cb63c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0xe260333ef4,0x1001210111000,[.raw 2 0x1f7757f 21 0x535052e021f02190418020d0a0d0131012d012b06]⟩,⟨2,0xbf53a15a57,0x1001010111021,[.raw 2 0x1f7757d 17 0x535052e021f041a0219020d0a0d012d02]⟩,⟨2,0x5860a21d97,0x110101201000,[.raw 2 0x35ddf7f 29 0x13502060405340a330a310a2d0a23021b061a06190218020f020d1917]⟩,⟨2,0x1241172c09e,0x1021011000011,[.raw 2 0x1f75ff5 23 0x12b020a3505330531052d0420021a0218020d0a040f13]⟩,⟨2,0x3d71f44e66,0x1001010210111,[.raw 2 0x1f77dd5 29 0x5340a330a310a2d0a23021b061a06190218020f020d19170135020604]⟩,⟨2,0x1d3d234d56,0x1001011210011,[.raw 2 0x1f75df5 24 0x12a01290128012701261421141a461901af110135020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11507.length) := [(0x582b8a93ea,2,39),(0x51cdffa7a07,2,53),(0x3b792d4c0a4,3,13),(0x192ee859ae4,3,15),(0xcccb96311fd,3,48),(0xf3cb4718e,4,40),(0x38e3f1c1b70,4,49),(0x192ab251879,6,45),(0x5db0b802d52,7,32),(0xa0a7a5369,7,40),(0x2b33ab82cc6,7,44),(0x21b6e25cbcbd,7,53),(0x1c1c9345ac,13,14),(0xdad2359750,13,33),(0x3fd1472b7f7,13,44),(0x3fd1472b7f7,13,47),(0x130026abd2,14,25),(0x6a9e6e2ac,14,26),(0x3ac8bd1b312,14,45),(0x2d62ed1aa77,14,46),(0x1ad94e21fa6,14,50),(0xf7b8212f90,15,26),(0x5c1215ddc0,15,31),(0x2b0cf6ceef4,15,35),(0xda6867ffc,17,25),(0xca8194806c,17,48),(0x23c086b4e6e,24,24),(0x6eb6842770,24,32),(0x42b1c5611c,24,36),(0x5088a104e5,24,49),(0xa1114209ca,24,51),(0xb8f2c7392b,24,52),(0xb73dc68947,24,53),(0x5b58488fc0,25,27),(0xf3ab0d5578,25,28),(0x148641c0e78,25,29),(0x99e5f2a1ee,25,32),(0x77c6d59e6e,25,33),(0x2220503ff6,25,44),(0x210a30050c7,25,45),(0xf069b269e8,25,50),(0x11b19b77420,26,26),(0x14e1eeb8074,26,31),(0x9ba0ac15b7e,26,35),(0x5088a104e5,26,45),(0x3fb33cc0470,26,48),(0x5088a104e5,26,49),(0x6c771a0ee9,26,53),(0x1da9c753de0,29,32),(0x40092e8000,31,31),(0x1f6e20da4e,31,33),(0x323463a10d,31,45),(0x54e3448d6fe,31,51),(0x225ecf2f413,31,53),(0xe25f6a4b6,32,32),(0x5e3638d698,32,36),(0x237f10498b0,32,48),(0x5088a104e5,32,49),(0x751dd5a50d8,32,53),(0x5f60799ea6,33,33),(0x7e02de3ae8,33,35),(0x47aeea32c27,33,45),(0x15867b6777a,33,48),(0x4fdaba7d219,33,49),(0x2d27d46e973,33,53),(0x192ab251879,35,44),(0x2daf8728d66,36,50),(0x1f1b152d7e,38,48),(0x1fa43f3410e,44,48),(0x16d7c3946b3,48,48),(0x1284f23ddd1,50,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11507 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11507

namespace W113Vega13.C00.N11510
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11510
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11510.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x6ab32ceb0,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e02012d0207020006]⟩,⟨2,0x708034830,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012d020004]⟩,⟨2,0x11eec2369a,0x1001010111021,[.raw 2 0x1f7757d 21 0x533052e052c0a220221021f021a04190f11012d02]⟩,⟨2,0x89247a2de,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x221b7af30,0x110211000111,[.raw 2 0x35f5fd5 10 0x12d0207020006012e02]⟩,⟨2,0x15eb580940,0x110101000120,[.raw 2 0x35ddfdf 21 0x12d020533052e052c0a220221021f021a04190f11]⟩,⟨2,0x27672034da,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202012f012d012b06]⟩,⟨2,0x918f2a73e,0x2111011000011,[.raw 2 0x3575ff5 10 0x12f012d012b06013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11510.length) := [(0xf628b9d74,0,33),(0x11b2669d38,2,19),(0x1764f6db6d8,2,34),(0x5070be896,2,42),(0x17cab8b4ea2,2,45),(0x389b983ca2,2,46),(0x19f2c7002c,3,13),(0xdbdb93f7f8,3,50),(0x4090cdd6a8,4,18),(0x4c6188ed18,4,29),(0x18497e758c,7,28),(0x573c3f2d00,7,31),(0x3900f31f2c,7,44),(0x9886c9a04,13,18),(0x75926f1b4,13,29),(0x5044de8,13,33),(0xe5f4ee42e4,13,35),(0x5c6e182138,13,44),(0xa186c2f24,13,47),(0xdda9cf3b4,13,51),(0x56c5f2e64,14,29),(0xfe079d3fe,14,44),(0x276e7488b8,14,51),(0x3aa3252a0,16,35),(0x54fac9e6c,18,32),(0xb4f293aba,23,49),(0x154f10e104,24,24),(0x6091cfbbdc,24,34),(0x2870c80ff8,24,36),(0x1d6a26ec2,24,40),(0x1498a89146,24,46),(0xb937e60a,24,49),(0x486107de4,25,28),(0x7502c9fe8,25,29),(0xeb697a088,25,32),(0x6b486b8c,25,33),(0x1ab68a84d4,25,44),(0xfe52479b8,25,46),(0x1ab68a84d4,25,48),(0x7b56b305c,25,50),(0x7545b604,26,31),(0xc56bdddbd8,26,35),(0x2c9eb58b4e,26,44),(0xbb9d4caaa,26,50),(0x1de4785062,26,51),(0xccc8cc7b8,29,32),(0x41ef1232a8,30,35),(0x502e1a3dc,31,31),(0x141d363ffc,31,32),(0x292bf00ab0,31,35),(0x2cbebca9ea,31,44),(0xc24bf3ac6,31,49),(0xc24bf3ac6,31,50),(0xc24bf3ac6,31,51),(0x5cca5c7df4,32,34),(0x304be2cc98,32,36),(0x1ec77363e,32,40),(0x53fffb66cc,32,44),(0x320faa9d62,32,45),(0x32d090e694,32,46),(0x1867a0425c,32,48),(0x1d48041afe,32,51),(0x12da5a7c,33,33),(0x1238b61d78,33,35),(0x567bb61a6c,33,36),(0x1b11cbe180,33,47),(0xf26e3eee8,33,48),(0x67fc5e45a,35,39),(0xcff18cdec,35,40),(0x441be0a394,35,47),(0x5691fe9e2,35,51),(0x7dcac17544,44,50),(0xe2a7fefb2,44,51),(0x6d38c14e95,48,51),(0x1c45e712d1,49,49),(0x1c45e712d1,49,51),(0x10920026af,50,51),(0xe2a7fefb2,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t11510 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11510

namespace W113Vega13.C00.N11512
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11512.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x4d94f,0x2000100111100,[.raw 2 0x3fdf55f 10 0x13202012f012d012b06]⟩,⟨2,0x3aeda,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d0205330a2f052c0a240a22021d041804171411]⟩,⟨2,0x22c7a,0x1001210111001,[.raw 2 0x1f7757d 21 0x5330a2f052c0a240a22021d041804171411012d02]⟩,⟨2,0x1dc69,0x110211000111,[.raw 2 0x35f5fd5 12 0x133012f012d020708012e02]⟩,⟨2,22124,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e0207040133012f012d06]⟩,⟨2,0x1fde4,0x2111011000011,[.raw 2 0x3575ff5 10 0x12f012d012b06013202]⟩,⟨2,23779,0x110011002111,[.raw 2 0x35f5fd5 6 0x13402012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11512.length) := [(8728,0,0),(15382,0,1),(15812,0,2),(15017,0,3),(14877,0,4),(15481,0,5),(15286,0,6),(16785,0,7),(15486,0,8),(15370,0,9),(15556,0,10),(13631,0,11),(15567,0,12),(0x3d8312,0,47),(8841,1,1),(16368,1,2),(15933,1,3),(14731,1,4),(14555,1,5),(14984,1,6),(15829,1,7),(14580,1,8),(16088,1,9),(14232,1,10),(15191,1,11),(16697,1,12),(8087,2,2),(15570,2,3),(14963,2,4),(15148,2,5),(15298,2,6),(16038,2,7),(15135,2,8),(15866,2,9),(14987,2,10),(14956,2,11),(15810,2,12),(0x338691,2,34),(7865,3,3),(15578,3,4),(15412,3,5),(15490,3,6),(15219,3,7),(15389,3,8),(15653,3,9),(15319,3,10),(15946,3,11),(15719,3,12),(8104,4,4),(15949,4,5),(15850,4,6),(14787,4,7),(15944,4,8),(15172,4,9),(16090,4,10),(16455,4,11),(15146,4,12),(0x128341,4,31),(0x1404d9,4,34),(11263,4,40),(0x304a11,4,45),(7994,5,5),(15787,5,6),(15301,5,7),(15988,5,8),(15277,5,9),(16119,5,10),(15823,5,11),(14989,5,12),(7863,6,6),(15260,6,7),(15773,6,8),(15388,6,9),(15850,6,10),(15883,6,11),(15246,6,12),(8357,7,7),(15330,7,8),(15887,7,9),(15210,7,10),(14027,7,11),(15630,7,12),(0x2243e6,7,44),(0x284b05,7,51),(7986,8,8),(15294,8,9),(16109,8,10),(15811,8,11),(15018,8,12),(8062,9,9),(15098,9,10),(15363,9,11),(15687,9,12),(8162,10,10),(15855,10,11),(14888,10,12),(8784,11,11),(15317,11,12),(0x4e731f,11,35),(0x149273,11,52),(8142,12,12),(0x1d048,13,25),(0x322b6,13,29),(11144,13,31),(0xe5cc5,13,35),(0x6e8b6,13,44),(0x38353,13,46),(0xb6e03,13,47),(55581,13,48),(1545,14,25),(0x72f61,14,44),(0x1ac35,14,46),(58361,14,47),(94338,14,52),(0xbd9b0,19,35),(21018,24,25),(0x1bd7b0,24,34),(11358,24,40),(0x48150,24,47),(0x289bc,24,49),(0x273b4,25,32),(42914,25,35),(2394,25,40),(0x688bb,25,44),(15913,26,45),(29408,29,29),(53181,29,32),(0xbc324,29,35),(6367,29,40),(0x54945,29,45),(0x4c3bb,29,48),(20510,29,50),(0x46f74,29,51),(58682,30,35),(0x2ead8,31,32),(0xb002c,32,34),(2025,32,40),(0x9e196,32,44),(0x6e5df,32,46),(0xb783f,32,47),(0x71732,32,48),(0x2b08f,32,49),(0x9bafd,33,45),(0x2267d3,34,35),(0x61174,34,49),(0xf4d14,34,50),(0xf5f24,34,51),(0x2063ea,34,52),(0xed264,35,35),(52444,35,41),(0x4281d7,35,45),(0x48933,35,48),(0x25fceb,35,49),(0x3f7123,35,52),(14237,36,44),(0x20909a,36,52),(4136,40,44),(4698,40,52),(0x19113,43,47),(83069,44,48),(0x4bd09,44,50),(0x1db2f,44,51),(0x15c536,44,52),(0x1ac1af,45,45),(0x105403,45,52),(35259,46,49),(0xdcc5c,46,50),(0x7a5a5,47,51),(0x65588,49,50),(0x5b416,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(670,![40,-37,-5,-16,-1,14,4,22,14,-10,20,-32,-19]),(1450,![2,7,9,-11,-3,6,-40,1,6,-5,15,13,-6]),(30948,![2,1,-2,0,1,-1,0,-2,-1,-4,0,0,3]),(229,![21,10,-16,-1,9,-6,-3,-19,-6,-40,4,-2,26]),(453,![28,38,23,-2,-28,-19,-15,30,-19,13,-25,-40,20])]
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
theorem conclusion : AffineWireTree.Solves t11512 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11512

namespace W113Vega13.C00.N11514
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11514
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11514.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x22be4c27a5f4802292f4,0x1001010111200,[.raw 2 0x1f7757f 8 0x135020133020b04]⟩,⟨2,0x1032247e09a47c2815c8,0x1001010111201,[.raw 2 0x1f7757d 10 0x1350133012f06012d02]⟩,⟨2,0x59f96951795042d7194c,0x2000100111100,[.raw 2 0x3fdf55f 8 0x13202012b020b04]⟩,⟨2,0x1553aed23aabfaa1e70,0x1000200111100,[.raw 2 0x1fff55f 19 0x132020a340531052f0a23061f021d021b0a0f]⟩,⟨2,0x54120fe35382c11a3c4,0x110101000210,[.raw 2 0x35ddff7 10 0x12d0201350133012f06]⟩,⟨2,0xa64d0ce3b46bdba9c54,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x16dcb5d53aff710b038,0x111211000011,[.raw 2 0x3575ff5 19 0xa340531052f0a23061f021d021b0a0f013202]⟩,⟨2,0x10af28392631fee36d78,0x2011011000011,[.raw 2 0x3d75ff5 8 0x12b020132020b04]⟩,⟨2,0x91bdb5ebeb61dba117c,0x10101000112,[.raw 2 0x3dddfd7 6 0x13302012f02]⟩,⟨2,0xbcdd41831e9a9a98d58,0x1001210111001,[.raw 2 0x1f7757d 21 0x5330a2f052c0a240a22021d041804171411012d02]⟩,⟨2,0xcf2bbf5bae685cd1334,0x110101000211,[.raw 2 0x35ddff5 8 0x133020b04013502]⟩,⟨2,0xcb0f497d8c6c9e45ae8,0x1001200111000,[.raw 2 0x1f7f57f 10 0x12e020133020b020706]⟩,⟨2,0x6e4639c4a95a82713c8,0x110201000111,[.raw 2 0x35fdfd5 10 0x133020b04012e020704]⟩,⟨2,0xdc8c40c9b6bc8a7fb94,0x110211000111,[.raw 2 0x35f5fd5 10 0x133020b020706012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11514.length) := [(0xf8e941f2151d1eae0170,3,13),(0xd5faec92c86919987ab0,7,28),(0x20acb87587b20cc61f0,7,40),(0x6dedad83dbdb1ee4620,13,18),(0x1a1429cbe6a59d2e1fb0,13,29),(0x38985f3993af41ef8d8,13,35),(0x31137437bd579bce3f74,13,44),(0x2c9722e5716879c12e50,13,46),(0x507ffe090920e61ac5d8,13,47),(0x27ef5786b6de0bf1e858,13,49),(0xc3a28bc93246d5bc28,14,14),(0xae406e030c9fef71bac8,14,35),(0x14a460421ca09ae61d44,14,44),(0x196f8bafbc3a05f5d5e0,15,31),(0x3a9e153229d42c24125c,15,44),(0xf20ab37e26cd6b14c74,15,47),(0x2ac8d8bf54c9453f2c8,16,32),(0x7709c3f6cb28206b510,16,33),(0xb5f52f0352391eb156c,16,50),(0x124e7fce8c1ef006ebc8,17,35),(0x28960bd1057dc4aa9ff0,17,47),(0x143114b50b280e39af80,19,50),(0xa5d0bd8f0b353ba83b0,21,35),(0x37d8f119026f409deb0,24,24),(0x46bbd3b39856fd7f4c40,24,31),(0xbd06194845d95ffbb258,24,34),(0x15340a334e1fbfc630118,24,52),(0x18a028aead0060b09608,25,29),(0x2f2453dfdd09bb1b278,25,32),(0x4f56f84615f32145f2b8,25,44),(0x3b7916787d0ae54a9d30,25,46),(0x25e4202315d0289a75f8,25,49),(0x77de71def2071cf252a8,26,35),(0x156a25b863acf033a28a,26,44),(0x3603a763930ff816aab4,26,47),(0x174c55453c3f47391668,27,51),(0x945bd1e941647d97238,28,36),(0x364dd3932ff12cd1a398,28,52),(0x2cca2c8adf54ecc7a90,29,29),(0x23b4d8c079052ec8e9f0,29,32),(0x6cabc8d9ef1300a01a8,29,33),(0x14a5cef63557167965cc,29,48),(0x2b8f1d6fe5d5f170bd70,30,31),(0xe7217197fdc40ace8b0,30,32),(0xdd6e56d1759a1b71058,30,48),(0x41dcc5798a1c3bb1855c,30,53),(0x415f2af97b27a0ef370,31,31),(0x1228da785e565a74ee8,31,42),(0x4b6920641d9f9eef187c,31,51),(0x44769cd14f2b29a807ec,32,44),(0x737d5b08d3d9a8f7e658,32,46),(0x32dc7e199ec9215ecb64,32,48),(0xe551efae105e7da073e8,33,34),(0x9a55d5b7b779bfd11d20,33,35),(0x33ba983998e0a283c814,33,44),(0x1f53089553cb9d48a7c,33,46),(0x1a12341d216636f189e4,33,47),(0x9dab5873cb5c96e70030,33,48),(0x1e2493c14f556b5a1e08,33,52),(0x8f7aab2dd3b7f70c47c,35,38),(0x17915cb50e3662c9a6cc,35,39),(0x34830e3ea9a09f083a48,35,41),(0x2d4ce3cb4a75bd218e0,36,39),(0x2858554f87864bf108f,38,44),(0x2e802f1a11099e20e76,38,47),(0x6db1a881a4d29ca51d8,38,52),(0x3caeddfdbaa6b81e740,39,45),(0x6233344da7e0a7761a2,39,50),(0xba78a423366c8ac62c6,39,53),(0x78aeeb32d9b282d4e,40,40),(0x5fea01e45df61ab5ce8,40,51),(0xa07153172417a827e6,41,53),(0x218adab3564464103b0,42,51),(0x52e3168aad2b7767871c,44,51),(0xbdb0476e83fd1d93e005,44,53),(0xd490f500dfe97ced84fa,45,45),(0x33ce37b1ce4d64d4b0e6,48,48),(0x183342b5228b0f08c168,49,49)]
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
theorem conclusion : AffineWireTree.Solves t11514 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11514

namespace W113Vega13.C00.N11515
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11515
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11515.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x37512c0,0x2000100111100,[.raw 2 0x3fdf55f 24 0x1320241350f31282f192c012802270a19240e140d01b413]⟩,⟨2,0x151ca7e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x9f1776,0x110211000111,[.raw 2 0x35f5fd5 10 0x1350207020206012e02]⟩,⟨2,0x151ca7e,0x2111011000011,[.raw 2 0x3575ff5 24 0x41350f31282f192c012802270a19240e140d01b413013202]⟩,⟨2,0x10478f0,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e0207040135020204]⟩,⟨2,0x21d5d92,0x110201000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x322b0c,0x110201001011,[.raw 2 0x35fdf75 12 0x13502030401340207020206]⟩,⟨2,0x8672ac,0x110201001111,[.raw 2 0x35fdf55 12 0x133020b0203060134020704]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11515.length) := [(0x636ea9c,2,31),(0x1caa7d52,2,45),(0x33aade2,2,53),(0xf211948,3,13),(0x217f384,3,14),(0x286b88c,3,25),(0x196fcf70,3,50),(0x1e4c8eb6,4,44),(0x62eed7e,4,46),(0x1b855578,4,53),(0x311616c,7,32),(0x114923f0,7,34),(0x1239821e,7,44),(0x2775612,7,46),(0x4f7d8c6,7,52),(0x15ee966,13,32),(0x3b0d10c,13,47),(0x3b0d10c,13,49),(0xd433e08,14,35),(0x4afb8e8,14,47),(0x4afb8e8,14,49),(0x87c652,15,32),(0x2cdcd08,16,35),(0xe427d0,19,35),(0x273724,22,31),(0x1da3288,22,35),(0x2fd4de4,24,24),(0x18a4f84,24,31),(0x3a40bc,24,38),(0x166e684,24,48),(0x7b055c,24,49),(0x2a394fc,25,29),(0x133eb58,25,32),(0x4d72130,25,35),(0xdd41cc,25,47),(0xdd41cc,25,49),(0x8467adc,26,35),(0x4d72130,26,47),(0x539d14,26,48),(0x45c1bd4,26,49),(0x4de70de,26,50),(0x3f31904,26,53),(0x15793f0,29,32),(0x177163a,30,32),(0x1d6701c,31,31),(0x1454074,31,34),(0xd7d75f0,31,35),(0x3502212,31,44),(0x25d23d2,31,51),(0x1136e7,32,40),(0xc2f90,32,41),(0x1fb5b02,32,44),(0x6465b8a,32,46),(0x276605e,32,47),(0xa09b87,32,48),(0xf46e4ac,33,35),(0x60f4fbe,33,45),(0x5944a62,33,47),(0x166e684,33,50),(0xc389f26,33,53),(0x854f9e,35,39),(0xb47ca6,35,40),(0x8f7ae6,35,41),(0x8a9418,35,42)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11515 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11515

namespace W113Vega13.C00.N11519
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11519
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11519.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x385e929eb366,0x21011000011,[.raw 2 0x3f75ff5 12 0x13302013501340131022208]⟩,⟨2,0xa5e5a7b9e1f8,0x12011000011,[.raw 2 0x3df5ff5 10 0x13302012e020b020206]⟩,⟨2,0x160a952deedfa,0x1120100111100,[.raw 2 0x17df55f 12 0x13501340131022208013302]⟩,⟨2,0x13af75ce27d8e,0x1001210111001,[.raw 2 0x1f7757d 21 0x52f052c0a240a22021d041804170a001411012d02]⟩,⟨2,0xc0d241cd6a82,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02052f052c0a240a22021d041804170a001411]⟩,⟨2,0x95a892e04e20,0x110102000110,[.raw 2 0x35dffd7 12 0x12d0201330130012f020208]⟩,⟨2,0x16c834c4632a,0x1001012111001,[.raw 2 0x1f7757d 12 0x1330130012f020208012d02]⟩,⟨2,0x1a9fb6fdee9c6,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x350ff9ae1ad4,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012d020004]⟩,⟨2,0x1dbf5b30ee5a,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩,⟨2,0x1c6292363da2c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0x6b42efcef028,0x120100111100,[.raw 2 0x37df55f 8 0x135022204012b02]⟩,⟨2,0x2464c10312c8,0x120101011100,[.raw 2 0x37ddd5f 8 0x13502012b022204]⟩,⟨2,0x184d4d054c64,0x12101000110,[.raw 2 0x3dddfd7 12 0x133012e012d020208012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11519.length) := [(0x3aed4114b61ca,4,52),(0x3642f9b691414,11,33),(0xb3919d0683ac,13,33),(0xb4e60a5c777e8,13,35),(0x883bcb4c2e32,13,44),(0x28c77eec4d8b8,13,47),(0xea091e277010,13,48),(0x1d79d2e25f86,13,52),(0x109e1851a2b6c,14,34),(0x2f7a0ae9035b4,14,36),(0x4ee1fbca882ce,14,44),(0x2ef2a47e22756,14,46),(0x6e3e328a8fac,14,47),(0x460712cc4e7d8,15,36),(0x183bfd8304f68,15,44),(0x6fcb5841a8a64,16,35),(0x245af032b7c4a,16,53),(0x98ac8b7ed80a,17,46),(0x22ff71638488,18,25),(0xfd117522e64a,18,53),(0x31a2b52b0bf90,19,35),(0x223be7230c964,20,35),(0x68cda60223c24,22,36),(0x8697de5007b0,23,46),(0x1ee4fb505f138,24,24),(0x50a86a0c8def4,24,34),(0x25c2594171732,24,46),(0x196fc6350cdbc,24,47),(0xd73bdd5cc900,25,29),(0x1cf09f412a768,25,35),(0x3be75ef47ae4c,25,44),(0x5a4d5eb70374c,25,45),(0x65e9e9fa4ffc2,25,46),(0x64d947b3dcb98,25,52),(0x7a9b3129002d8,26,35),(0x3c024e36f54e8,26,44),(0x5671e5ce9e4f4,26,45),(0xc590b453a36c,26,48),(0x11f0901d0c9c2,26,52),(0x1ad95f2597a18,29,36),(0xe9e37080f5c8,29,47),(0x241f090402eb8,29,50),(0x15cec4ce7810a,29,52),(0x2d4e6209d5c50,29,53),(0x52382ea9a9bc0,31,34),(0x22c9c112be5fe,31,44),(0x1f21a28b48eea,31,46),(0x71355626800c0,32,34),(0xb3919d0683ac,33,33),(0x699f9af33cb80,33,35),(0xb468ac0c4170,33,36),(0x61adf12e4593c,33,45),(0x6df6ebfae164,33,48),(0x60896ad7e1646,34,53),(0x72c157774d14,35,39),(0xee8e2871e23ee,35,48),(0x3a9f04761eaa6,35,49),(0xa64353e94944,36,40),(0xb5e16ea4033e0,36,44),(0xb17cd7a6cedc2,36,53),(0x18cbd0eca301,40,47),(0x8cc5db20ad9a,40,51),(0x3f9aa3ce890ed,43,47),(0x150d2a96db42e,44,47),(0x6f98e24a9468,44,48),(0xb17f71469894d,44,53),(0xd7899c4642538,45,45),(0xe4fd84e230fcb,45,53),(0x63b1091aa8218,46,48),(0x445308737ae73,46,53),(0x55ed76dc4a81c,47,52),(0xf205c46533f3c,47,53),(0x527a397570550,48,48),(0xdff79de6e5fc2,48,53),(0x5ad22c5954422,51,51),(0x387ffa6521c5b,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t11519 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11519

namespace W113Vega13.C00.N11521
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11521.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x29dddad559b0d9be9a8,0x1001010111200,[.raw 2 0x1f7757f 10 0x1360201340133012d06]⟩,⟨2,0x3dcd13e07aba4640720,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201360224020b06]⟩,⟨2,0x3684d3c0e972b5a7da4,0x111201000011,[.raw 2 0x357dff5 16 0x13401330132012e012d0a0136022404]⟩,⟨2,0x493a7ae927615ee21da,0x12011000011,[.raw 2 0x3df5ff5 17 0x1330201360134012f012e022d0209020d]⟩,⟨2,0x1290a93ffd059483026,0x1001010200110,[.raw 2 0x1f77fd7 31 0x1360135012d060a340a3305320530052f052c14240a230620021d021c1417]⟩,⟨2,0x6240d540d50d9ccbb84,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x1041fe8fd0f63d6cd6ca,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x466c127c23812ccead0,0x1001010100021,[.raw 2 0x1f777fd 10 0x13502012d0204020306]⟩,⟨2,0x2cc0f15e06c6a45edfa,0x1001010111201,[.raw 2 0x1f7757d 10 0x1360134013306012d02]⟩,⟨2,0x36b1fedd33561135d88,0x1001010111021,[.raw 2 0x1f7757d 10 0x1350204020306012d02]⟩,⟨2,0x88f4392bd595f77469a,0x110201000111,[.raw 2 0x35fdfd5 12 0x1340133012d06012e020704]⟩,⟨2,0x153cbabe6432359ed92a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0x6e45ba23b8b47a47d02,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e02070401340133012d06]⟩,⟨2,0x572c36c5ad27d3b45c0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩,⟨2,0x7ecf7bd323aadc28e7e,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0x32b18d6468c64d43700,0x110211000111,[.raw 2 0x35f5fd5 10 0x1320224020206012e02]⟩,⟨2,0x46c9ddf88b26e1ea5d4,0x110101211001,[.raw 2 0x35ddd7d 31 0xa340a3305320530052f052c14240a230620021d021c141701360135012d06]⟩,⟨2,0x12e82b97a995ed2cb8,0x10211000111,[.raw 2 0x3df5fd5 14 0x1330224020206012f012e012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11521.length) := [(0x3f21d77bcdd23aa3088,13,13),(0x703eab2eb5da6b61770,13,18),(0x608cda0a2f5a5ee4f90,13,26),(0x743f1bc3c6b6f398a0c,13,33),(0x7b699249c5bc2222ed30,13,35),(0x264ed69f08dc42a697fa,13,44),(0x8bd73e3eb32ac4ef54c,13,46),(0x1a74a40774322ecc0678,13,48),(0xc986783b88724b850a8,13,52),(0x1e26945d3497939fb5c,14,14),(0xf74ba9476144bac7d0,14,35),(0x94e47809551e88dd4cc,14,44),(0x869678f08b741abf0ea,14,47),(0x270d0b8b2cb953845720,14,50),(0x5e00efbc56b08613f00,15,15),(0x3c82a04dfae983b6640,15,31),(0x1769c3ab212afeb918,15,32),(0x48d2813baccba5f5ed8,15,34),(0x10b118cb54176b3f4928,15,44),(0x10d134fdbacc450df3c,16,32),(0x2595cb6db6843d156b4,16,52),(0x194fdfa86c451521492e,16,54),(0x12ca03e496dec93388d6,17,45),(0x91af8b40341ad03c9ac,17,46),(0x2e782d879b03aaea700,17,48),(0x12121db09c85e87af7cc,18,47),(0x3231d6e5248e1fdcd6,18,54),(0x4d028b83fc8852bb176,19,52),(0x62dd88e07758b4828b0,19,54),(0xed99575c90c616a3b30,21,35),(0x8c22e05d733a7041270,21,53),(0x62144705a8d15b01f6c,22,31),(0x482b19c2357f4d6051c,22,35),(0xcb005b26723ce6089a2,22,48),(0x5439ffd2d7c22d9e66,22,54),(0x14ac8718d73a0c940968,24,24),(0xd6112cc15a456543d14,24,32),(0x2056e0c75730cddeb704,24,46),(0x17df4f70b195c9b03372,25,44),(0x34807661929f5de9aaf4,25,46),(0x15cbef59c3d0a4968602,25,53),(0x5ff3fbad5bfd79a664,26,26),(0x30b5574ecc4104b61c,26,33),(0xcd7f94691d5bbd253b0,26,44),(0x1b478e85cbdcfa1ad6a4,26,52),(0xb0c24358c6fa283dbdc,26,53),(0x17da4653fb2c5d8116c0,27,53),(0x9c9f3b65ac87172f8a,30,52),(0x2c8b7d71dbf3cf4ee120,31,34),(0x24fdb14b7fe87cf5038a,31,44),(0x146da2b96c39d033f10e,31,45),(0x6d1c57594cae9ec7f82,31,53),(0x2c8f26331bd3b065502,32,40),(0xaf2acd54001b0b16d60,32,48),(0x1425cc6d578d53d8ad8c,32,53),(0x192fd90c0c23faca2256,33,45),(0x5a687abddbff0ee5cec,33,46),(0x30226b3799a595aabb70,33,48),(0xd2e8d22c6cb22753d3a,33,52),(0x77304abc9df09241b20,35,39),(0xf2cb094369429b8d62,36,38),(0x183ec5f9c7e1e136112,36,40),(0x4fb388326bd990a88f,38,45),(0x28884396965ebe64697,38,48),(0x19575771b12817a2b5,38,53),(0x17a2102b663a3797881,39,45),(0x2cb0948a9a5676942c,39,48),(0x19b77b84d36789b5d07,39,54),(0xc511036da75375ace,40,40),(0x1eba3a04349ad008e99,40,51),(0x29e24c3c6de5ce566e,42,51),(0x11441967bf627c62c351,44,54),(0x29b49a49b2026db0117d,46,54)]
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
theorem conclusion : AffineWireTree.Solves t11521 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11521

namespace W113Vega13.C00.N11522
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11522
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11522.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x59d52510700ca34acfe7dc,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,0xaebdf98ce19bd672fb713c,0x12011000011,[.raw 2 0x3df5ff5 12 0x13302012f012e012d020208]⟩,⟨2,0x12da5eb7ef88ff819cda70,0x11012000011,[.raw 2 0x3d77ff5 12 0x133020130012f012d020208]⟩,⟨2,0x13df6cea556f623ee621d2,0x1001210111001,[.raw 2 0x1f7757d 23 0x193505340a33052f052e01280a240a210c182313012d02]⟩,⟨2,0x205ee841e170a70760bc5d,0x1001010111021,[.raw 2 0x1f7757d 10 0x1350204020306012d02]⟩,⟨2,0x52bff7f6aea257ba9be30a,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0x3adc8366a1939bffb58ca3,0x1001010200011,[.raw 2 0x1f77ff5 22 0x13502012a012901280127012614214620141a01af11]⟩,⟨2,0x2c1bbff4f78b147f8b160,0x1001010100021,[.raw 2 0x1f777fd 10 0x13502012d0204020306]⟩,⟨2,0x52abf73b8ffb65ba9b4f41,0x110101001120,[.raw 2 0x35ddf5f 10 0x12d0203040135020404]⟩,⟨2,0x50dd375d698a23f94d3447,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e02070401340133012d06]⟩,⟨2,0x1283eb8a2693a8fe32efd6,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩,⟨2,0x24c0db36b1cabcdaf874df,0x110101011120,[.raw 2 0x35ddd5f 10 0x12d0204020306013502]⟩,⟨2,0x43098534ce998473fe898b,0x110101211100,[.raw 2 0x35ddd5f 22 0x12a012901280127012614214620141a01af11013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11522.length) := [(0x291369efa33a695b9a8967a,2,46),(0x8ecf161f336725397b3676,2,48),(0x102a73d92b0c7132a32eb4ad,2,53),(0x3f4a80df37ca3369b5e68e1,2,54),(0x57330b89e814d58375b7a8,3,52),(0x5a651362dd2323358859c6,4,14),(0xc9f100dfbd65ea5fa6e948,4,18),(0x17224c9c9f30616d015d1d,4,40),(0x31ad1b45171c453496e385a,4,46),(0x1bb6d208a13bf472748f470,4,47),(0xf19c0a3afc935be98e87e6,7,14),(0x4e1d3dd6bd1ba424a754ad8,7,34),(0x5bbcfc1ef36bffdc0ebc854,7,44),(0x15ef6079f178f90308bbbb76,7,46),(0xcd207061edffa873675eac,11,13),(0x466e9a2c66979b9e47250c,13,29),(0xfe41a1a23fda53862ff1c,13,32),(0x258564f893c9878917082e,13,34),(0x274ba02720e9f43c6b3f3a0,13,35),(0x135e489cd97bc68633aa1,13,39),(0x6dbd1a1c9693b4f54a1f60,13,44),(0x162664f37dd4bc15f3b56b,13,45),(0x74d02486184ff4da04dd4c,13,50),(0x2eec46759fd1b0b2ad727c,14,15),(0x63edd2283aa6099e6535b6,14,24),(0x7141157ee05931d4be088a,14,25),(0x30574bf8de8923193e25be,14,29),(0x79d0b10f45ce496065e9f0,14,32),(0x4b49b0c401b7bf3410c974,14,36),(0x4ffb73b5a4b37f61250ac3,14,48),(0xda2ed5b77e38460acb4290,14,51),(0x13cd7553ded8670173f05c0,15,31),(0xef521b214dbd703cf0,15,32),(0x25f13c80f7bfe2385eff4c,15,33),(0x11940d8be04893f9e5ee108,15,51),(0x133574dd3f12e231b7aa962,16,35),(0x23ab92149699ed1232b22,23,35),(0x4b56f3337a6353774942c6,24,24),(0x1295dda0b5fc2886ca8e92a,24,35),(0x5e2c38089de436d02c219a,24,47),(0xa6d145d587bf08c8bd7800,25,34),(0x4a1c21783ddfd585fa6392,25,44),(0x25e6019aececeb93993e36,25,45),(0x279ea28ab724b49932b906,25,46),(0xcfde16620b505beab2f61,26,53),(0x18e2546e65172ccffe6d80a,29,48),(0xfe76ae556bbdec941a6b6a,31,35),(0x98bfb8816f586444097bd2,31,44),(0xa9990d2705e428a50162b8,31,45),(0x97fea9410921d889103930,31,52),(0x4f4dc63ed4f9b969a8d062,32,32),(0x1354cf5a16d7102d177c730,32,45),(0xa8bc9ac4b81fca516f3746,32,48),(0x3186a0164d68cfffca6fc2,32,52),(0x6168a52f003385fe606c19,32,54),(0xc9d1d0ee18c446648abec4,34,48),(0x4d52b0aa9d6eaf56af1fb64,35,36),(0x204810b0ffe781bb5b1fc6,35,40),(0xcde9fe6bcf3523e3ba52d,35,41),(0x6ec6dad32e57838b4bea9c,35,44),(0x100c4de9ac804c53950a603,35,48),(0x23c3d3dea0abcef30d088d0,36,51),(0x6509e83464bbae8ee1e0,38,45),(0x2c10ccc675ed01875b3d0,40,45),(0x12ab7fe2f52eef3a29ce71a,45,47),(0x19ba1e20a2040d8baa53344,45,48),(0x4b19a52a1257c118bf70c5b,46,48),(0x2881ecb8e3cf60e6313b96d,47,52),(0x162287d7b7b717359feed2f,48,52),(0x13b1d489fedf1b50a4196ec,49,52),(0x107a6ac093fadba2812a910,51,51),(0x50c5dd584103a417d9b087b,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7567e5db70dd8cefb772a8,![3,2,-3,-1,1,0,2,-2,-1,-1,1,-1,-4]),(0x9ae218ad385430454890,![3,-27,6,25,-12,-9,20,21,-9,-26,40,-29,6]),(0xc283709831bbfbfc79b7e4,![1,1,2,1,1,-2,1,-4,3,-2,-1,2,0]),(0x6cf877c3e9bb16b6c734,![3,-29,-3,-37,8,13,11,-4,18,40,-25,29,-26]),(0x3c9f3708fd9390e300fc,![9,21,23,-7,-26,6,-40,30,6,13,-19,-25,-29]),(0xb9443ad1171ab00e53dca8,![1,1,2,0,-2,-3,1,-1,3,-2,2,2,-4])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t11522 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11522

namespace W113Vega13.C00.N11525
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11525
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11525.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x118e391a77ae05f76,0x1001210111000,[.raw 2 0x1f7757f 28 0x3734372f692e01293c24141f0a1920180a0f01a0130135012f012d06]⟩,⟨2,0x58ddd7f2632da5184,0x110101000120,[.raw 2 0x35ddfdf 27 0x12d020a340f30142f0a2c0a241422021f041d0c1a021914012d17]⟩,⟨2,0x1e9149c03e4c62788,0x1001010111021,[.raw 2 0x1f7757d 27 0xa340f30142f0a2c0a241422021f041d0c1a021914012d17012d02]⟩,⟨2,0x141aed3bcbbd4e4ce,0x110102000110,[.raw 2 0x35dffd7 25 0x12d020f360a350f330f30142f0220021f02190212020e1915]⟩,⟨2,0x63495134ecfc96cb2,0x1001010111200,[.raw 2 0x1f7757f 10 0x136020135012f012d06]⟩,⟨2,0x1655ccb1864ade238,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩,⟨2,0x67b838d88af34db6e,0x1000120111100,[.raw 2 0x1fdf55f 8 0x136022404013202]⟩,⟨2,0xf69e92aafbb39e7c,0x1100120111100,[.raw 2 0x17df55f 12 0x136012f012d022408013302]⟩,⟨2,0xf004d5bae120c910,0x112011000111,[.raw 2 0x35f5fd5 8 0x132020204012e02]⟩,⟨2,0x26824f98aaa0b20e,0x110211000111,[.raw 2 0x35f5fd5 10 0x1320224020206012e02]⟩,⟨2,0xf21a72f9238b8a2e,0x12011000111,[.raw 2 0x3df5fd5 12 0x133020204012f012e012d06]⟩,⟨2,0x637222251d9f78910,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0x1ab015e6386ddf1e,0x10211000011,[.raw 2 0x3df5ff5 14 0x133022404012f012e012d020208]⟩,⟨2,0x207fe39bff508b522,0x11021000011,[.raw 2 0x3d7dff5 12 0x133020136012f012d022408]⟩,⟨2,0xd019b3bb26749bea,0x11012000011,[.raw 2 0x3d77ff5 12 0x133020130012f012d020208]⟩,⟨2,0x35c7c559a9fecd50,0x1100102111100,[.raw 2 0x17df55f 12 0x130012f012d020208013302]⟩,⟨2,0x2ed97c1924998d9be,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020132020204]⟩,⟨2,0xe50cce3429436622,0x11201000011,[.raw 2 0x3d7dff5 16 0x1350132012e060136012f012d022408]⟩,⟨2,0x9d3b6a24f6e8e20c,0x111201000011,[.raw 2 0x357dff5 16 0x1350132012f012e012d0a0136022404]⟩,⟨2,0x19b4e3d16ede9622,0x1000102111100,[.raw 2 0x1fdf55f 8 0x130020204013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11525.length) := [(0x5f86ec721821910c,0,42),(0x217a69ffae2a22fe60,12,33),(0x1fc2f45e03398fec8,13,13),(0x2ed9127bc40c078d0,13,33),(0x504192f4c5517c87a8,13,35),(0x133350fcffa9fde69c,13,44),(0x372060d1a1e9d176c,13,47),(0x2990d1d7263a2cbbc,14,14),(0x9a97b493c107d098,14,25),(0xa3569a860495f54b0,14,35),(0x218fdabc3cba3898,15,15),(0x1d60fcfee1a59248,15,33),(0xd17e6a9326a4f2d00,15,36),(0xe9a21065203f5c60,15,44),(0x36e0efd1d563c0096,16,54),(0x3bb95e2c06f475344,17,45),(0x2b9643e0c187e81be,17,48),(0xc7040be9b478711c,18,18),(0x538af502fd66494fa,19,47),(0x110f8e66845498da44,21,35),(0x4d1d510d936c0550,21,47),(0x246b29bc90595c1f20,22,35),(0x2fd2af115f53228150,22,36),(0x5be7e045625dfcd4a,22,47),(0x46e79971ecabf6250,24,24),(0x193f285e2f42e42f14,24,34),(0x9b82cadd34f40aeac,24,46),(0x6a425ef7f7a6cb51a,24,53),(0x347b32a9f7bed2d8,25,32),(0x1bf6f4c2cff72581f4,25,35),(0x110fab654e6269532,25,44),(0x384e9043901013f24,25,45),(0x3400b56c0d0168e8fe,25,46),(0x44c493888231af59a,25,53),(0x12eb57edbb049a40,26,26),(0x4f024c3eb32fbd30,26,33),(0x37c77c529d5cafefc,26,35),(0xa02e38c53190c74b4,26,54),(0x8b5df9feba10fcbfa,27,53),(0x7e754973ba02d5530,28,35),(0x23146230a37590cc6,28,47),(0x189a45d931eede2d48,31,34),(0x1c2ec9276aa0c806e0,31,35),(0xf4dd584a40f25feda,31,44),(0x2dab9d92cb4715556,31,45),(0x89f626c23a5275102,31,53),(0x1693f1647f15105538,32,34),(0xd76bb3523e09cf284,32,36),(0xaa8ca498b14447ee,32,44),(0xcf4c33a3938a58d84,32,46),(0x97557a3334584e8aa,32,47),(0x532698a517dd4b508,32,48),(0x4a44d75a2b575e36c,33,33),(0x2d4feea80d8a344a08,33,34),(0xb1a0cb44f867eec6,33,44),(0x26bb1a67009d3ed310,33,48),(0x26e739a8d0944b4ec,35,39),(0x106776153bf984ca0,36,38),(0x215a2baa491d9f846,36,40),(0x46212cb1fb381362,38,48),(0x94cd85bed14ba59b,39,45),(0x315bb1c0512d28e,39,48),(0x3787572551fbf9d1,40,47),(0x669b77dd8ad094ac,40,48),(0x136367cf92f883cfa,40,52),(0x25ef2a1260d5a26e,41,47),(0x89efac2b5f8306df,42,53),(0x11a932f6313a80e24d,44,48),(0x2cddeafc214c89e383,44,54),(0x2a62c8d27c1a15f18f,46,54),(0x58e79985d488a075a,48,48),(0x15107d891095e6d36e,52,53)]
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
theorem conclusion : AffineWireTree.Solves t11525 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11525

namespace W113Vega13.C00.N11527
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11527.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0x1d5f0,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0x423ec,0x12011000011,[.raw 2 0x3df5ff5 12 0x13302012f012e012d020208]⟩,⟨2,11475,0x110201000110,[.raw 2 0x35fdfd7 23 0x12d021936053505330a2f052e01280a240a1a0c182313]⟩,⟨2,0x457b6,0x110101000120,[.raw 2 0x35ddfdf 29 0x12d020f3619341e30282f0f2c14241422021e0a1d201a021904105519]⟩,⟨2,6288,0x110101000021,[.raw 2 0x35ddffd 21 0x136020f3405300a2f052e142d0e1a0211040f1911]⟩,⟨2,0x359f3,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,69390,0x120101011101,[.raw 2 0x37ddd5d 8 0x137020131022204]⟩,⟨2,16969,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11527.length) := [(9415,0,0),(18893,0,1),(18812,0,2),(19230,0,3),(19106,0,4),(18815,0,5),(19180,0,6),(19050,0,7),(18867,0,8),(18917,0,9),(19175,0,10),(18789,0,11),(19090,0,12),(9226,1,1),(18965,1,2),(18759,1,3),(18895,1,4),(19093,1,5),(19005,1,6),(19271,1,7),(19081,1,8),(19148,1,9),(19190,1,10),(18792,1,11),(18815,1,12),(9675,2,2),(19038,2,3),(18738,2,4),(19078,2,5),(18662,2,6),(19241,2,7),(19034,2,8),(18948,2,9),(18981,2,10),(19047,2,11),(0x83fc48,2,12),(0x5eff8,2,15),(0x72eca,2,44),(68977,2,47),(0x16f397,2,54),(9262,3,3),(18864,3,4),(19186,3,5),(18876,3,6),(18987,3,7),(19216,3,8),(19146,3,9),(18911,3,10),(19041,3,11),(18672,3,12),(0x18bc0,3,13),(9562,4,4),(18969,4,5),(19182,4,6),(18835,4,7),(18987,4,8),(19034,4,9),(19005,4,10),(18885,4,11),(18878,4,12),(0x9ac33,4,44),(0xe76e1,4,54),(9453,5,5),(18932,5,6),(19002,5,7),(18932,5,8),(18870,5,9),(18990,5,10),(18979,5,11),(19119,5,12),(9652,6,6),(18678,6,7),(18909,6,8),(19074,6,9),(18877,6,10),(18935,6,11),(18912,6,12),(9508,7,7),(19034,7,8),(18862,7,9),(18878,7,10),(19158,7,11),(18979,7,12),(0x3ceaa0,7,46),(9440,8,8),(18919,8,9),(18974,8,10),(18961,8,11),(19157,8,12),(9447,9,9),(18943,9,10),(19003,9,11),(19100,9,12),(9435,10,10),(19098,10,11),(18917,10,12),(9458,11,11),(19037,11,12),(0x61940,11,53),(9395,12,12),(0x29915,12,48),(0x1818fa,12,55),(0x1c4c6,13,31),(0x25189,13,35),(0x88217,13,47),(0x4ecec,13,52),(0x20c24,13,54),(86279,13,55),(0x34cd6,14,25),(0x15ee30,14,34),(0x1404bc,14,36),(0x4bbc6,14,44),(0x1c97f,14,46),(0x7170d,14,47),(0x49b37,14,49),(30547,14,51),(0x4e1ec,14,52),(0x1c669,15,25),(0x2ca53,15,31),(0x4d2eb,15,35),(0x3b03a,15,36),(0x75e72,15,52),(0xb958d,16,35),(0x8d284,18,45),(0x1d05f,22,35),(0x31b94,24,45),(0x183c5e,25,35),(0x19496,25,44),(0x3fcb8,25,45),(0xd5c66,25,46),(13615,25,54),(0x2b51d,25,55),(0x18c77,26,47),(6558,26,55),(0x7bf22,29,45),(0x2c8b5,29,47),(0x6844c,31,35),(74079,32,45),(0x13f0f6,33,35),(0x23c556,34,35),(0x46fe47,34,36),(0x179d66,34,48),(0x280176,34,52),(0x16751c,34,55),(57710,35,40),(0x15c20f,35,44),(0x2053d4,35,47),(0x15c5fd,35,51),(0x3188ac,35,54),(0x23e2a2,36,44),(0x2312ed,36,46),(0x36e50c,36,54),(0x2c46b6,36,55),(0x32626,44,48),(0x100742,44,52),(0xd0560,44,55),(73791,45,45),(0xed511,45,48),(0xbd15f,45,54),(0x211db2,46,47),(0xeddd4,46,48),(0x86d31,46,52),(93670,47,53),(0x66f6b,47,55),(0x35be6,52,52),(0x154370,52,53),(0x18f3f2,52,54),(0x1f5d3b,54,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(963,![17,-29,0,-40,-8,18,-4,5,18,18,-1,0,-27]),(480,![40,14,-13,5,18,-9,-27,29,-9,-28,37,-18,-27]),(848,![29,40,5,-12,0,4,-12,-26,4,-5,-26,24,-7]),(98794,![1,0,-4,-1,3,-1,4,-3,-1,1,0,-1,0]),(2869,![14,-4,-40,-5,27,-8,38,-27,-8,6,0,-12,-5])]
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
theorem conclusion : AffineWireTree.Solves t11527 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11527

namespace W113Vega13.C00.N11528
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11528.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,29961,0x1001210111000,[.raw 2 0x1f7757f 25 0x19370534052f052e01280a240a210c1823110135012f012d06]⟩,⟨2,0x41bd9,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013602]⟩,⟨2,4589,0x1001010200110,[.raw 2 0x1f77fd7 27 0x13702020419360535053305300a2f01280a2202210c20081a2315]⟩,⟨2,14055,0x1001010110120,[.raw 2 0x1f775df 12 0x13702040202060136020304]⟩,⟨2,31305,0x1001010110021,[.raw 2 0x1f775fd 14 0x1370135012f020408012d020304]⟩,⟨2,0x2f653,0x12011000011,[.raw 2 0x3df5ff5 12 0x13302012f012e012d020208]⟩,⟨2,0x1915c,0x1001010200111,[.raw 2 0x1f77fd5 33 0x1370135012f02020832370f360f340a300f2f052e02280a2216211e20020f5017]⟩,⟨2,66638,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,25175,0x110211000111,[.raw 2 0x35f5fd5 12 0x135012f012d020708012e02]⟩,⟨2,31642,0x11021000010,[.raw 2 0x3d7dff7 10 0x13402012f0224020206]⟩,⟨2,0x35cac,0x110101211100,[.raw 2 0x35ddd5f 26 0x12a012901280127012614214620141a01af1101370135012f06]⟩,⟨2,10152,0x110101211000,[.raw 2 0x35ddd7f 33 0x32370f360f340a300f2f052e02280a2216211e20020f501701370135012f020208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11528.length) := [(23618,0,0),(48391,0,1),(49022,0,2),(48567,0,3),(47930,0,4),(48031,0,5),(47029,0,6),(48940,0,7),(48980,0,8),(48741,0,9),(47596,0,10),(47747,0,11),(48806,0,12),(23501,1,1),(49138,1,2),(48423,1,3),(47938,1,4),(48615,1,5),(48172,1,6),(48881,1,7),(48868,1,8),(47806,1,9),(48911,1,10),(48526,1,11),(48179,1,12),(23496,2,2),(47860,2,3),(48240,2,4),(48230,2,5),(48651,2,6),(48273,2,7),(47319,2,8),(48534,2,9),(48462,2,10),(47496,2,11),(0x8722f6,2,12),(0x7ea73c,2,36),(0x21c021,2,44),(0x14d8dd,2,47),(0x7d529c,2,55),(23594,3,3),(48389,3,4),(48431,3,5),(48432,3,6),(48015,3,7),(48583,3,8),(49061,3,9),(47533,3,10),(48331,3,11),(47724,3,12),(0x791dd,3,13),(0x2ba20,3,14),(24038,4,4),(48249,4,5),(48048,4,6),(48801,4,7),(48303,4,8),(48390,4,9),(48576,4,10),(47844,4,11),(48364,4,12),(0x10022b,4,18),(0x2199af,4,47),(0x31101,4,48),(0x2cc1bc,4,54),(0xd7e70,4,55),(24061,5,5),(48015,5,6),(48333,5,7),(48215,5,8),(48410,5,9),(48094,5,10),(48082,5,11),(48460,5,12),(23728,6,6),(48905,6,7),(48744,6,8),(48830,6,9),(47911,6,10),(47686,6,11),(48774,6,12),(23510,7,7),(48213,7,8),(48115,7,9),(47681,7,10),(49382,7,11),(48219,7,12),(0xfc2c6,7,44),(0x2b987b,7,46),(23581,8,8),(47850,8,9),(49001,8,10),(47797,8,11),(48004,8,12),(23602,9,9),(49260,9,10),(48817,9,11),(48497,9,12),(23361,10,10),(48575,10,11),(48445,10,12),(23318,11,11),(48174,11,12),(23895,12,12),(17459,13,18),(0x563da,13,35),(0x293aa,13,48),(14739,13,52),(78896,14,24),(0x26989,14,26),(0x3b265,14,32),(8549,14,33),(0x469fe,14,34),(0x6902d,14,36),(55832,14,44),(0x60c4e,14,47),(0x7a739,14,51),(0x81623,14,52),(11179,15,24),(97844,15,26),(0x436ad,15,31),(20257,15,35),(74266,15,44),(0x3ea14,15,47),(0x20186,15,51),(0x5c76a,15,52),(43740,15,55),(0x2dcb9,24,24),(0x3e0ce,24,35),(22690,24,44),(0x2a088,24,47),(0x930dc,24,55),(10420,25,44),(0x5c3d3,25,46),(57830,26,44),(0x1e2f1,29,48),(16871,31,32),(0x40ff1,32,32),(35050,32,45),(0x12a8c7,34,36),(0x1aff59,34,47),(0x1891ea,34,48),(0x2833e7,34,52),(0x43b086,35,36),(0x78b29,35,44),(0x7bfd3,35,52),(0xae1d3,35,53),(0x6b521,35,55),(0x20e3b2,36,44),(0x191e26,36,45),(0x20c1cd,36,46),(0x9a832,36,53),(15416,40,52),(0x3d7e3,44,47),(0x1f617,44,48),(0x10ab20,46,47),(0xcf112,46,48),(0x70a81,46,52),(39734,47,53),(0x117cac,47,55),(0x2c619,48,53),(0x7f476,52,53),(0xc66c3,52,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(428,![16,-40,-4,-39,-8,18,8,18,20,17,5,-4,-30]),(90428,![0,2,0,-3,2,0,1,-3,1,2,-4,3,0]),(48,![5,20,-1,-26,15,0,8,-34,13,19,-40,26,-4]),(3138,![40,21,21,6,-17,8,-29,6,7,-14,-14,-7,-17]),(3636,![1,-30,39,15,4,7,5,-11,22,-25,7,40,12]),(12,![40,5,-22,1,9,7,34,-20,-28,-23,24,13,-15])]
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
theorem conclusion : AffineWireTree.Solves t11528 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11528

namespace W113Vega13.C00.N11530
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11530
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11530.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x82dd8ba86,0x110201000111,[.raw 2 0x35fdfd5 23 0x12d020004193605350533052e192c01290a2416183c11]⟩,⟨2,0x66e86a81a,0x12011000011,[.raw 2 0x3df5ff5 12 0x13302012f012e012d020208]⟩,⟨2,0x1a96ff54c4,0x1001210111000,[.raw 2 0x1f7757f 23 0x193605350533052e192c01290a2416183c11012d020004]⟩,⟨2,0x3066fa5bf0,0x110101000120,[.raw 2 0x35ddfdf 24 0x12d023c360535412c02290a240a22021d301a0419018213]⟩,⟨2,0x2c55a146f8,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201350224020206]⟩,⟨2,0x5c09799ac,0x11012000011,[.raw 2 0x3d77ff5 12 0x133020130012f012d020208]⟩,⟨2,0x41b556308,0x11012000111,[.raw 2 0x3d77fd5 12 0x1330202040130012f012d06]⟩,⟨2,0x225bb5fa,0x1100102111100,[.raw 2 0x17df55f 12 0x130012f012d020208013302]⟩,⟨2,0x1185ad2366,0x1100120111100,[.raw 2 0x17df55f 10 0x1350224020206013302]⟩,⟨2,0x27850bbea,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0x9c2f7dc26,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020132020204]⟩,⟨2,0xaabcdd5da,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩,⟨2,0x55f8be2c2,0x1102100111000,[.raw 2 0x17df57f 12 0x12f012e012d060133020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11530.length) := [(0x68b7eae564,0,13),(0x4f1f101530,0,25),(0x403492d758,2,19),(0x7482c75c0bc,2,34),(0x2d59b5a564,2,45),(0x4588cdd1bf0,2,46),(0xd22e2170f4,4,12),(0x1a6e2ec830,4,14),(0x9e52b063be,4,44),(0x105cbcb3d7a,4,45),(0xabafa63492,4,46),(0x18e84e2b634,7,34),(0xd19e06bec,12,13),(0x629741df08,12,33),(0xf3fed9ed0,13,13),(0x333f8aa8fa,13,35),(0x74fb4cade,13,44),(0x561007cb9e,13,46),(0x339a84e50,14,25),(0x48749d1c0,14,26),(0x255f087368,14,33),(0x9f2a72d98,14,44),(0x1d61af9e38,14,48),(0x2d823e7ae2,14,51),(0x345bf572b2,14,52),(0xb8e183f28,14,54),(0x5a4c96dc0,15,15),(0x4247c2a50,15,33),(0x25b8a45910,15,36),(0x2ca60d0926,15,44),(0x2335b28c04,15,53),(0x4c7f4f58,18,35),(0x1380a285bc,18,54),(0x48e296721c,22,35),(0xdef6c6248,22,36),(0x57359b98,25,29),(0x5a4c96dc0,25,32),(0xb75e09e456,25,35),(0x278f880a98,25,45),(0x307701426a,25,46),(0x9f91a290c,26,33),(0x1f641b7bc2,26,44),(0x4d857f1890,26,53),(0xf24621708,27,36),(0x9a9a51e34,28,35),(0x17691cd16e,28,54),(0x41f0937dd0,29,36),(0x630cb3c756,29,54),(0x1b629675b84,32,36),(0x3f4cc4e56,32,48),(0x24e54d9d58,33,33),(0x1999dfd01be,33,35),(0x4dece76938,33,36),(0x47893e398,33,44),(0x211fe805810,34,36),(0x480dc94906,34,54),(0x23bf3d1eb3e,35,35),(0x1494839eb,35,39),(0xe48ed1373,35,40),(0x453df74b53,35,43),(0xcbe736ccdf,35,44),(0x556303c092,35,48),(0x15dde745026,35,49),(0x183ad8d91b8,36,44),(0x107ef54e8a2,44,48),(0x6b485e59e9,45,54),(0x684f97ba00,46,48),(0x1422af8be17,46,54),(0x684f97ba00,48,48),(0x126eea20a33,48,51),(0xd339ff4fb2,51,51),(0x6a9b466431,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 63
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11530 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11530

namespace W113Vega13.C00.N11532
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11532
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11532.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xb14b39109e662ee366,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0x7791c67a36e5376e62,0x1001010200111,[.raw 2 0x1f77fd5 25 0x137020202000605350a320a30052c0a240a220820021d1411]⟩,⟨2,0xdc0e49301c514b4ae8,0x1001210111000,[.raw 2 0x1f7757f 32 0x28372d352d34552e02286424101f101d121a24180e170e0f01d719012d020004]⟩,⟨2,0xa7072911ffff6c461e,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201350224020206]⟩,⟨2,0x714a87f01b547f8c46,0x110201000111,[.raw 2 0x35fdfd5 32 0x12d02000428372d352d34552e02286424101f101d121a24180e170e0f01d719]⟩,⟨2,0x23e8461e5edefd7bb0,0x110211000111,[.raw 2 0x35f5fd5 10 0x12d0207020006012e02]⟩,⟨2,0x854c7f3433fc9a37dc,0x1001010200010,[.raw 2 0x1f77ff7 17 0x13702012a01280a2118200a1a46003c0d]⟩,⟨2,0x2bf412b12bb4e64d3a,0x1001010200011,[.raw 2 0x1f77ff5 24 0x137020004012a012901280127012614214620141a01af11]⟩,⟨2,0x9b8dda5303fcabadd6,0x1001010100020,[.raw 2 0x1f777ff 20 0x13702012a01290128012701265a21141a01af0f]⟩,⟨2,0x42973d7d35b6f6c82e,0x110101001120,[.raw 2 0x35ddf5f 12 0x12d02030401370204020006]⟩,⟨2,0x42c5679382144136f8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩,⟨2,0x2046e3b1297cf90be0,0x110101011120,[.raw 2 0x35ddd5f 23 0x1e3705350531052d01261c210220021828110137020004]⟩,⟨2,0x78bf416f3d848cf640,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020132020204]⟩,⟨2,0x3b2eea4926c2dd767a,0x110101211100,[.raw 2 0x35ddd5f 24 0x12a012901280127012614214620141a01af110137020004]⟩,⟨2,0xd33dbc1c29c5df11e,0x110101211000,[.raw 2 0x35ddd7f 25 0x5350a320a30052c0a240a220820021d141101370202020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11532.length) := [(0xaebadeaf9eed270270,4,18),(0xdadc73386be18e7a0,13,13),(0xde3e4e1f6fcb9ff716,13,14),(0x1697dd1a4ec53a5638,13,18),(0x3fd3cc3dabe532455c,13,44),(0x456404620e5336f972,13,47),(0x2fc21ec20e8f1432ee,13,48),(0xcc059faf87a037912,13,51),(0x52efe86961999ee014,14,15),(0xef3b241aa49bb8e788,14,29),(0x320390d6f098bd69bc,14,32),(0x6e5e17d8896bf371732,14,35),(0x134c91c79a102c76d29,14,44),(0x30939abf1a30ac7442c,14,46),(0x91f9dc257e74b123af,14,54),(0x11e83b6edc2b12b5cc6,14,55),(0x40ad1070429103a45c,15,15),(0x19881f514b217bc5cc,15,24),(0x3d4a2109a2e0fc9e84,15,31),(0x37967a114fc3330de4,15,35),(0x1f034eda832b7011a2,15,48),(0xf2c8eaf7650281b72,15,52),(0x4aba7b080459534ed2,15,53),(0x141762ae1ffca9b2082,15,54),(0xfe6c363c105fd15a2c,16,53),(0x33d7c1559f51af6730,17,45),(0x821732d4b0888c71a0,18,25),(0x1556256063abebe89e0,20,53),(0x1bec6823830b7f20d7c,21,35),(0x47c969d6e6179c27ccc,22,36),(0x4e62326816d14adc82,22,48),(0x692890a327b5fe9244,24,24),(0x35a7d29fe49a3129a22,24,46),(0x1179d6b9eea65b455d6,24,55),(0x8bb20526df926adf70,25,29),(0x13f1a14844b77259f44,25,46),(0x1768bded7917ec9cace,25,54),(0x286f2c8b8334fb05250,25,55),(0x5d1c6100e5be55be30,26,48),(0x115ce2326d4924ffd36,26,53),(0x2c618f490e848b6b600,26,54),(0x10c6efce4bb5d93a10e,26,55),(0xe23b309ed85e012ce,27,45),(0x2ca218fb71b4188f70c,28,36),(0x1f86ae4f9b039e5858,29,53),(0x1bb60558554bd6e7d8c,31,36),(0xd5880cdb8aebabc9a,31,44),(0x4fa7ec3230c862253b6,31,54),(0x12524a4130e905ae2f4,31,55),(0xa2d25c171fcae54ee,32,38),(0x274c329f543d8bc324,32,40),(0x19eaa829f9a26af1e,32,42),(0x9483f1e7b530e687b4,32,52),(0x1f1dad4f181cfd823e6,32,55),(0x110a0cdfcca76ccef80,33,33),(0x4ec860d52c1be6ddb0,33,36),(0x1147cf5ea425c3d2a6e,33,45),(0x2836a45f64bb951853e,33,48),(0x233e0cc82c937736b42,33,53),(0x1f6189688ca3593ab3c,35,54),(0x198870207c2e9d350,36,38),(0x141e447c8803969410,36,39),(0x289614af280e737581,38,48),(0x1eb07fdc3a335378,40,40),(0x1ddfe6a1c07379d1b9,40,47),(0x12dc5ee08e8cc3228a,40,48),(0x3f7213e470624a02af,40,51),(0x14208aa4bf79ba3645,40,53),(0x12774be438bae3ccb1,41,52),(0x402fe61ab39944fc2bd,44,48),(0x1015104409e3393e77a,44,53),(0x20f5f5cd679f132e957,47,47),(0x121e4a0ce967ab218c6,48,48),(0x49fcde85df0bdee258,48,54),(0x9ef2cbad0b68ae7152,52,52),(0x1a874b2ccabb68ee581,52,54),(0x9e1f9f948f1d721c8c,52,55)]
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
theorem conclusion : AffineWireTree.Solves t11532 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11532

namespace W113Vega13.C00.N11533
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11533
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11533.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5f168dd34208,0x1001010111020,[.raw 2 0x1f7757f 25 0xf350a340a300a2d052c0a240a22021d081a1413012d020004]⟩,⟨2,0x12fa8e5a3654,0x1001010111021,[.raw 2 0x1f7757d 21 0x5350530052c0a22021f021d041a02190f11012d02]⟩,⟨2,0x8d6edead9bb8,0x1001210111000,[.raw 2 0x1f7757f 34 0x283523343c2e052c0129012850240a220a1f021d0a1a1c180417018c1b012d020004]⟩,⟨2,0xe6ea30fe7050,0x110101000120,[.raw 2 0x35ddfdf 21 0x12d0205350530052c0a22021f021d041a02190f11]⟩,⟨2,0x12976af3ecfc,0x110211000111,[.raw 2 0x35f5fd5 10 0x12d0207020006012e02]⟩,⟨2,0x4f604aa15424,0x21011000011,[.raw 2 0x3f75ff5 16 0x133020137013601350130012d02220c]⟩,⟨2,0xb6d2c064e98,0x11021000011,[.raw 2 0x3d7dff5 10 0x1330201350224020206]⟩,⟨2,0x78de0957248,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩,⟨2,0x3767bebb398c,0x12011000011,[.raw 2 0x3df5ff5 12 0x13302012f012e012d020208]⟩,⟨2,0x74da8d289804,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0x86c1302f3758,0x1100120111100,[.raw 2 0x17df55f 10 0x1350224020206013302]⟩,⟨2,0x665f32a174b4,0x112011000111,[.raw 2 0x35f5fd5 8 0x132020204012e02]⟩,⟨2,0x1327d8b4d9c8,0x1002100111000,[.raw 2 0x1fdf57f 8 0x12e020132020204]⟩,⟨2,0x18e0dbcebf24,0x20101111000,[.raw 2 0x3fdd57f 16 0x137013401300222080136012f012d06]⟩,⟨2,0x1a4182aae044,0x1021010100010,[.raw 2 0x1f777f7 8 0x131022204013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11533.length) := [(0x4117701ce198,0,13),(0x339f87e8f5878,0,29),(0x9300a706f4b0,2,46),(0xa2e97c6a4fd8,12,33),(0x47fbe2c5a5c8,13,13),(0x5e000d240ad68,13,35),(0x49acd730084,13,47),(0x7c4ca2289360,13,54),(0x4f81566cbdc0,14,29),(0xec4ab4e06c58,14,44),(0x11400d7c33c2c,14,46),(0xe6204e0ce04,14,48),(0x4b5cd6f28ea0,14,54),(0xb9ea2d8741d8,15,36),(0x6980de11d8c,15,48),(0xd7ad96184ec8,15,53),(0x99945cd13078,15,54),(0xdd7ee0c47d30,16,53),(0x35d0d18aa710,18,25),(0x106aac7ac5afc,18,53),(0x9c2e16a74a28,18,55),(0x9616ccd9078c,19,45),(0x61567707d1c0,19,55),(0x65fe315b43a58,22,35),(0x5ff3b2457463a,22,36),(0x14ffd6a9b8fa8,22,52),(0x3d0c7aaf9a498,24,34),(0xd8383ef7b97c,24,45),(0x2627fe33eb1d4,24,46),(0x499bce20089e8,25,35),(0xb3f5b6ee1e74,25,44),(0xbf94b1aa20ac,25,45),(0x5e2b66a748728,25,46),(0x26ef62cfed80,26,26),(0x5c2b60017bf0,26,35),(0x9bb50b2b9a88,26,44),(0x10811579cbc8,26,45),(0x1c71334765538,26,53),(0x1df88d837354c,26,54),(0x19fdb8b6c0e0,28,35),(0x1b07d32634d70,29,45),(0x66bf79bafbe0,29,55),(0x2767e71057928,31,34),(0x2d6ca0969948c,31,54),(0x92574cd4e640,32,34),(0x13f97a95478b6,32,36),(0xc12bb963a538,33,33),(0x582e81730fd40,33,35),(0x4a1925b314474,33,36),(0xeb6c8e6aca20,33,45),(0x1e21f6c743d70,33,48),(0x2cf84ebf74774,33,53),(0x37b5b43a7cb60,34,55),(0x2515e23372cc,35,39),(0x4b2f6f6665ec,35,40),(0x2e26a4b060dc,35,52),(0x18e5804826a5,36,38),(0x11eff52203c4,36,39),(0x554a6f2b9ea9,36,40),(0x11a39e4119223,36,44),(0x2275064a8fb0f,36,55),(0x2460e9e3c448,40,52),(0xe5e504fe5e,42,52),(0x454eea334abbc,44,48),(0x2c622fec9d68e,44,52),(0x2cc1fd5269d28,44,53),(0x53b61bf275086,44,55),(0x1344079df2ae8,45,45),(0x1feee105bad48,46,52),(0x1ee3b7405d166,46,53),(0x3419fa42ab218,46,55),(0x77db0e31694,47,47),(0xcb4573d9b028,47,55),(0x1a33c4a5ac74e,48,48),(0x144167ee9f848,51,51),(0x76fb141c0328,52,54),(0x1b3c8bf326d1e,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 72
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11533 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11533

namespace W113Vega13.C00.N11535
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11535
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11535.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x43e69958797c2c0caa,0x1001210111001,[.raw 2 0x1f7757d 21 0x52f052c0a240a22021d041804170a001411012d02]⟩,⟨2,0x79cfd5f66525c8f926,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x54b84ca9d3bb336ff2,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013202]⟩,⟨2,0x7c0f4a918f4a89bd6,0x1201010111001,[.raw 2 0x1f7757d 6 0x12f02012d02]⟩,⟨2,0xa88353265eb6a0720a,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0x50a70feca4d855f440,0x120101011001,[.raw 2 0x37ddd7d 10 0x1340201310222020206]⟩,⟨2,0x5579f66eb94ac0037e,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x8bafffa187fac81cc4,0x110201000111,[.raw 2 0x35fdfd5 10 0x12d020004012e020704]⟩,⟨2,0x2ff85b463b7ff74c60,0x1001210111000,[.raw 2 0x1f7757f 10 0x12e020704012d020004]⟩,⟨2,0x173b1addb0a81b050a,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11535.length) := [(0x50d9fb20a9b1a80d8a0,2,25),(0x1a7d629e2c5bcedf2408,2,34),(0x6e2a577691c0fdf650c,2,36),(0xafee66629b4c32570a4,2,44),(0xb6c46b4e97c17dfa4e,2,46),(0x1f30b37367149fe6352,2,47),(0xeb6b6cb5c38b490160,3,13),(0x4093efc242ff4aaca2c,3,45),(0x5f260854d436b84dfd0,3,51),(0x24cbe3faf3bc4b2e7c8,4,18),(0x12580942f3d7d994704,4,31),(0xe717ce5c25b6c179a0,4,48),(0x683d9983858a281a1f8,4,50),(0x5ca083db517f960c6c,7,29),(0x12636715c49842145b90,7,34),(0xb85de7c90fee784e99c,7,44),(0x195dfb72cf25761a9aa,7,46),(0x1bd117f93e5ba57ef6c,10,48),(0x1c4dc4f9661d513c9a4,11,32),(0x10f220218c7d40e798,13,35),(0xd229e9d8f0781add62,13,50),(0xd907052ef1925281e8,13,52),(0x35d899035546456096,14,44),(0x36a842b6744d928e7c,14,46),(0xd219298f64d0515f2,15,48),(0x23fb697cfc4c6693ae4,16,35),(0x1b48ea0f5858b4cb8,16,49),(0xaa9055f01974f96744,16,52),(0x1634b0bbf17dcc5f850,19,35),(0xde4e4ff8067f33c5e8,21,35),(0x307ccdcc220d86e036,22,49),(0x7f922d5c442a90e394,24,24),(0x17bc9acc7de4986c8c,24,25),(0xd7757be19c38d48c24,24,36),(0x3612b9ac9bad64e5e,24,40),(0x410f1486b69c684f8c,24,46),(0x92d60985687cf15054,24,47),(0xaf3eee003b7267bf30,24,48),(0x41069ccefbaf7e9b28,24,50),(0xbe90e5fe9db9b2290,25,29),(0x403acfe2e633bc07a90,25,35),(0x20f7b3c8f7f00d3da88,25,46),(0xf4affcf919c73257cc,25,49),(0x2d7e4276b3d3416db8c,25,52),(0xeeb9c0616bc6ea1e86,26,45),(0x68d97355205ea7b302,26,49),(0x2b0550dabb372d4602,26,51),(0x25c40a157756e5bdf8,29,52),(0x1027efb873bd9bbd734,31,34),(0x3a7312b8917ef9ff82,31,49),(0x540a1db9fabfccd6e4,31,52),(0xf192748315ef12d488,32,36),(0x1b6726a574fc40406e6,32,45),(0xd1f9a3d52662d77e7c,32,48),(0x10666d4ac757ad95254,32,51),(0x1a6cae7836648063bf0,33,35),(0xbd6502a952e73244bc,33,45),(0x75d7008b72f60d2176,33,52),(0x7456c9e67294086dfee,34,52),(0x244a11d25b485247b6,35,41),(0xa2c2b883ac2953067a,35,43),(0xa636dd0a47a4ed9704c,35,44),(0xb21a93bb98eb1784c8,35,48),(0x42fcbd39440835a756e,36,49),(0x8d740ebce0b4f8fb03,44,48),(0x27352b0a5dfdd20b076,44,49),(0x159bae02969d7c8a02c,44,51),(0x2a51cbb8d49205ddd4e,44,52),(0x69d828ed3b78e02c50,45,45),(0x2c762a2c3f8cfefb0e0,45,50),(0x1804e31255ed1ae74d6,46,48),(0x76d0601f5fe77c58d1,47,52),(0xdcc89be72438226f66,48,49),(0x1411c93b546e7972b08,49,51),(0x581bd7e5e67ac135fd,50,52),(0x16630b75c2521b773dd,51,51),(0x2ca2224458360220fa6,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4a95e59a2b84fe8c,![7,-5,7,-2,-3,2,-1,26,2,-40,11,-16,8]),(0xa3ef6c5aa1144140,![4,-26,-15,-40,2,13,23,5,13,2,-20,5,8]),(0x107498100737476d8,![37,40,5,-16,18,-9,-6,-24,-9,-24,-24,19,31]),(0x1c09560f0d4545c6f8,![3,-2,-3,2,1,-2,-1,3,-2,3,0,0,4])]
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
theorem conclusion : AffineWireTree.Solves t11535 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11535

namespace W113Vega13.C00.N11539
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11539
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11539.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x3b21548dbb2e9385bc5de,0x1001010111200,[.raw 2 0x1f7757f 10 0x1370201360132012d06]⟩,⟨2,0xabec93d165ca22ef024a,0x1001010111201,[.raw 2 0x1f7757d 10 0x1370136013206012d02]⟩,⟨2,0x1a0c78f739049718d4ed0,0x1002100111100,[.raw 2 0x1fdf55f 15 0x1370136012e012d0209020b013202]⟩,⟨2,0x158f097c8775c699e1fb4,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013202]⟩,⟨2,0x1eab4862a006c9aabdd1e,0x1001012111001,[.raw 2 0x1f7757d 12 0x13701360232013008012d02]⟩,⟨2,0x6b6327c4fc156eb6fbb7a,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404013202]⟩,⟨2,0x6b3a69f1e5268418d12,0x1000210111100,[.raw 2 0x1ff755f 14 0x13702240401360232012e012d08]⟩,⟨2,0x445abbb24de61ab325b5c,0x1001010200110,[.raw 2 0x1f77fd7 25 0x134020a360f320530052f052c14240a230620021d021c1415]⟩,⟨2,0x121ceb5f0ae05e9b9836,0x110102000110,[.raw 2 0x35dffd7 12 0x12d02013701360232013008]⟩,⟨2,0x2b5c35082588f5a076580,0x110101000210,[.raw 2 0x35ddff7 10 0x12d0201370136013206]⟩,⟨2,0x150c3ac98ce1f09ce8532,0x112011000011,[.raw 2 0x35f5ff5 15 0x1320201370136012e012d0209020b]⟩,⟨2,0x3d7e9ef62e1fb5927d5a,0x111021000011,[.raw 2 0x357dff5 8 0x132020137022404]⟩,⟨2,0x11a757d1bb993a05f7a6e,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x13eb6bad05cf93b1b4320,0x112101000011,[.raw 2 0x35ddff5 12 0x1360232012e012d08013702]⟩,⟨2,0x134b09742982b9ece5b36,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0xba65f0815851aeb0c99a,0x110201000111,[.raw 2 0x35fdfd5 12 0x1360132012d06012e020704]⟩,⟨2,0x1a7101ddf0a046007c5d2,0x111201000011,[.raw 2 0x357dff5 14 0x1360232012e012d080137022404]⟩,⟨2,0x1550ff5d904ea2191704,0x110101211001,[.raw 2 0x35ddd7d 25 0xa360f320530052f052c14240a230620021d021c1415013402]⟩,⟨2,0xfb0daa98bba816044f18,0x110211000011,[.raw 2 0x35f5ff5 17 0x13202240401370136012e012d0209020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11539.length) := [(0x1ffe618ead6fc3cc830f2,0,40),(0x32d73acd1dfab8183bd8,13,25),(0x7fdff5c4623083e37738,13,29),(0x1d967a02751a2a8f556760,13,35),(0x133c99bf1606e5c88b176c,13,44),(0x13750acb93e0208fc678c,13,47),(0x60cd7942f317bc5c8d06e,13,48),(0x9c98e0a4b04803be0a30a,13,51),(0x12a6c15bfbc510ce1c5d9c,14,35),(0x7d2738715d5c091968018,14,45),(0x59dc72c0d89dfa39a4060,14,50),(0x340b7f0d187a49ca4034,15,31),(0x24f170e2c6227d5609580,15,44),(0x38bd8e2c649bef7bf96e8,15,54),(0x86518096edfc66df40798,16,55),(0x738eb1c1522ac1271772,17,48),(0x54e660cbe77310bbaad78,17,49),(0x7b9ad393f683dc9070a16,18,53),(0x20bf69410bbbc481fadd8,19,35),(0x12f746a9fad8004d1ba92,19,53),(0x72abad1d8facbf45bc974,21,35),(0x21d38dd8e87b0559808f4,22,31),(0x2f75dff2a87297affaa44,22,36),(0x26b472c80f10cbd4c5c9e,22,54),(0x308abf5ef5ce4fcb75004,24,24),(0xe13c78f84d69499694c20,24,34),(0xab3e8b80656c19eaa16,24,40),(0xe4717055760a97239c516,24,46),(0x623281aaf66da5f75e0c,25,25),(0x2b8917eeefa4c33d0c1c,25,26),(0x8b2af313c6c893a43190,25,29),(0x296730577d7d63964508,25,33),(0x3b82404191c64b5721810,25,44),(0x1049ff629cf2f6bcd31720,25,46),(0x2474a768608d0015e5a82,25,49),(0x15a22a9e3af378489c4964,26,35),(0xa30c1b23c9bba98e1d06e,26,44),(0x7dc6336af7e33091c6816,26,48),(0x691aaee3157a0f29f0df6,26,51),(0x1ae4c4a1ab59bf3b479c,28,40),(0x2a30c8c74c61f93f56c30,29,29),(0x27a8ad2abe963dedb9794,31,31),(0x21382e92c95276f376c14,31,34),(0x69d335621c10b34d562a,31,42),(0x9c407e044d16fcc5b9624,32,34),(0x15f8caa35a8d1ccf591fc8,32,36),(0x85adc0e00a86677ae9bc,32,40),(0xf60aca253d5628492f260,32,46),(0x2a1e07653aa078c2cd4e,32,48),(0x71c1b5709b51bf8c4b18,33,34),(0x13ee4a5d12879c7b3a3314,33,35),(0x6370f4793b5db4eee9466,33,44),(0x12cdbb288212b3c9b58cd8,33,48),(0x10e9b558f40625c9513a,33,49),(0x11e3325478c0286ea2bbe2,33,51),(0x4fa66237456d7d2da8d8,33,52),(0x3a468ec2c946a0b1ecfc,34,38),(0xa64c69e3744a023ed4f0,35,38),(0x2c60c260b338f227cb2e0,35,39),(0x17096a4cde424ae2f22b8,35,41),(0x1a70caa67c35163ae14ee,36,38),(0x9ccc2d6308f70d167d4c,38,44),(0x10ef73ab5fa29142f9aed,38,48),(0x38b9be6a86d605ed4522,39,45),(0x4d33f1560eced433eda,40,40),(0x3118fa61891e81606de,40,50),(0x1136e7fd7c44b8ebcf9d,41,54),(0x7ed6c1c1de838e7e07fb,41,55),(0xbcb6e200c16c4da8f8dc,42,54),(0xeadf2715f22a94954be8,44,53),(0x72c926b04f5cd5a0671ad,45,45),(0x5b2c6c91ef58003f38c4f,51,51),(0x6c85b138a481d23bcaead,54,54)]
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
theorem conclusion : AffineWireTree.Solves t11539 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11539

namespace W113Vega13.C00.N11540
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11540
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11540.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2d12856eb40a,0x1001010111120,[.raw 2 0x1f7755f 10 0x1340204020306013702]⟩,⟨2,0x3a186e0ba19e,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x4d7b397fad8c,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩,⟨2,0x50af55ee5c32,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x791f996a2d0a,0x1001010100120,[.raw 2 0x1f777df 10 0x1340201370204020306]⟩,⟨2,0xa2238dc3994,0x1001010200110,[.raw 2 0x1f77fd7 23 0x13402053705360532052f052c0a240620021c02190f13]⟩,⟨2,0xae45471f0194,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0x638d2cb30912,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013202]⟩,⟨2,0x30baf4ffe1a,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x37a53181a230,0x110101011021,[.raw 2 0x35ddd7d 10 0x1370204020306013402]⟩,⟨2,0x559b80cc4fa0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,0x18602544a944,0x110101001021,[.raw 2 0x35ddf7d 10 0x1370203040134020404]⟩,⟨2,0x6f6ba61b572c,0x110201000111,[.raw 2 0x35fdfd5 12 0x1360132012d06012e020704]⟩,⟨2,0x46acff215aa4,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e02070401360132012d06]⟩,⟨2,0xb4d3cee376e,0x1001010101120,[.raw 2 0x1f7775f 10 0x1340203040137020404]⟩,⟨2,0x1484d0d30af4,0x110101211001,[.raw 2 0x35ddd7d 23 0x53705360532052f052c0a240620021c02190f13013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11540.length) := [(0x9015226f01e,0,40),(0x8893c1d04825c,2,36),(0x31943505d02d2,2,45),(0x2607366c254e8,2,52),(0xc10f5d5532932,2,55),(0x1576d8d71a4f0,4,18),(0x3b545edd81f94,4,50),(0x174a59f7bbf0,7,22),(0x116d3033262fa,7,32),(0x4b8ea70f6cc6,7,40),(0x25d9e194faa26,7,44),(0x2429b97179d0,13,13),(0x2b94c0dbb6a4,13,29),(0x2c2fe7adf928,13,33),(0x285cbd83c4106,13,44),(0x562e51f399a4,14,25),(0x43f775780a608,14,35),(0xb203fd150654,14,36),(0x2694cfbcfe276,14,48),(0x5f958b0a1baa,14,54),(0x1b19f9e6ee8d0,15,35),(0x6ea06f93af7a,15,44),(0x1fb69300a4844,16,35),(0xa16392516034,17,35),(0x7cbb5ced2648,17,53),(0x7d86c6790214,18,53),(0x2cf8aa1b67bfc,21,35),(0x4c024ef413c4,21,49),(0x5365d040f93c,22,49),(0x86bb59ddab8a,22,54),(0x18ac362f22670,24,24),(0x30d7dfba74d4,24,31),(0x4a2b46da316f0,24,35),(0x249e599dbe640,24,36),(0x4cf1e3021b2a,24,44),(0x1161551fc3b7c,24,49),(0x315abb6ee260,25,29),(0x1f646e72bed2,25,32),(0x74a7aff82200,25,35),(0x3e251e1dd1da,25,46),(0x1743ea20972ec,25,55),(0x233bd97a132b0,26,35),(0x1446d76b7d044,26,48),(0x334996a704,26,49),(0xdca4153160a,29,49),(0x1be4535825020,29,50),(0x1762a92392004,31,34),(0x46a8795b8b394,31,44),(0x3460581542b42,31,45),(0x1276fe52d1c8e,31,53),(0x1aee11674cc26,31,54),(0x4a9525ffe79be,32,36),(0x9450cfb53fd,32,40),(0x71ca1e621a79,32,44),(0x1d65cf08ebd2a,32,48),(0x4eae5db58411,32,49),(0x307cc09941af3,32,50),(0x5fe0215c5f44,33,33),(0x1bd4813f22e10,33,35),(0x16d85352c1b8,33,44),(0x1a6ddd5d0849a,33,48),(0x2516c5961eac2,33,51),(0x3329a1fd69ff4,35,54),(0x7c8aafa49776,36,50),(0x904bee253ad,40,50),(0x1149116f136b1,44,48),(0x34223e121d3fc,44,53),(0x3ea728c2b709,44,54),(0x8529a66177af4,46,48),(0x26ea3f9de702,46,49),(0xbefd00ca74cc,48,54),(0x10e9776281f2d,49,52),(0x3962413ff9a2b,51,53),(0x247712aee60fd,52,53)]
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
theorem conclusion : AffineWireTree.Solves t11540 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11540

namespace W113Vega13.C00.N11541
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11541.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x859a79cb0f150058,0x1001010111021,[.raw 2 0x1f7757d 25 0xa360f300a2f0a2c0a241422021f041d0c1a02192315012d02]⟩,⟨2,0x2d53451ec8546b83a,0x1001210111000,[.raw 2 0x1f7757f 25 0xf360a2f0f2e0a2c28240220021c04190c182813012d020004]⟩,⟨2,0x2800ca6ea630f1602,0x1001010200111,[.raw 2 0x1f77fd5 25 0x134020004053605320a30052f052c0a240a220820021d1413]⟩,⟨2,0x1672ca2acc24d4236,0x1001010100120,[.raw 2 0x1f777df 23 0x13402053605320a30052f052c0a240a220821021d1413]⟩,⟨2,0x70d84d572e8dcfd2,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02052f052c0a240a22021d041804170a001411]⟩,⟨2,0x2915fb4ecb2529128,0x110101000120,[.raw 2 0x35ddfdf 25 0x12d020a360f300a2f0a2c0a241422021f041d0c1a02192315]⟩,⟨2,0xf6b322322bc8fc88,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013202]⟩,⟨2,0x98027f43725560c6,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩,⟨2,0x25ee33c5c75ed86f8,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,0x12ea1b23a4876ccb8,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x1a9e31fc37987ab48,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0x14d686a5001b954d0,0x110101011021,[.raw 2 0x35ddd7d 23 0x53605320a30052f052c0a240a220821021d1413013402]⟩,⟨2,0xfefda9113b5055dc,0x110211000011,[.raw 2 0x35f5ff5 10 0x132022404012e020204]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11541.length) := [(0x2e5bac83c9c29603c,0,13),(0x20ac862fe60b1795c,0,25),(0x906a323060d53884,0,26),(0x53cac199663e50bb8,0,29),(0x17b3564674dc68faca,0,44),(0x41858bc9e189b0ebe,0,47),(0x21c961ce136f25b6e0,2,34),(0x46a339375b0146f2d8,2,36),(0x149fbf4ac905047aea,2,52),(0x6f4c96ac79eb1ae14,4,18),(0x1affef782ba97786,4,40),(0x3359bf018955d37ef4,7,44),(0x1a41d1ea00969dd98,13,33),(0x6d3e72129b5ac565e,13,44),(0xf87daf5fbcbcd256,13,47),(0x79860c72c22e1ea8,14,25),(0x96dc0c69d789a8e8,14,33),(0x59f76f6ca60b7103c,14,35),(0x89afb4cb3347cf664,14,36),(0x261de316d862e6212,14,48),(0x7d40091f03149d3c,15,31),(0x6c5c9606b4467e1ac,15,35),(0xe8367949416bb6b0,16,53),(0x18541305126c2c904,19,53),(0x7255b59a45250c33c,21,35),(0x24dbb35a34d9c32aa,21,49),(0x27f4801ad8372eb28,22,48),(0x795d611e61cfb02,23,40),(0x4b668f2570c86618,24,34),(0x9f2472193c9f92650,24,36),(0x1b45d76eee324e2e,24,40),(0x20571de6b61ab6a2a,24,44),(0x4cf3ae77684aa6324,24,46),(0x3c6a6facb0a2adece,24,54),(0xd0fd1708cb41dbc4,25,35),(0x68daf58a1707e8cba,25,43),(0x4eca4e9bed9bf2576,25,46),(0xe5dd086003f228eac,26,35),(0x44e41b686d40086d8,26,36),(0x19c1edb72b0ed23ac,26,44),(0x14b725f834968c96,26,48),(0x35c41c083ea1d5392,26,53),(0x7f3778da77670d96,27,54),(0x4a92c2a0f5d16952a,28,48),(0x7b38a12f54254b5c,29,43),(0x8fd56269d8a5e1050,29,50),(0x10084c870c510a5df4,31,34),(0x5d4e65d8ba918286c,31,36),(0x68260a2a18eabd36a,31,44),(0x34b1437255b6f2a06,31,53),(0xdfac466651f5725a8,32,36),(0x4a2a45d7c721b39a,32,40),(0x462a9d5b31a3afeae,32,44),(0xf4daf44e821ec61c,32,48),(0x1ee9d0467f6e870c0,32,49),(0x74b128159e909fb72,32,54),(0x1ea24ca4ad0566ae8,33,33),(0x6f488a3f2a4cd7d78,33,48),(0x2457705ef6f29b86e,33,51),(0xfbd0d0067ab046f5e,34,53),(0x1d836286701942602c,35,43),(0xd788d0925e528bb4,36,54),(0x3056452eb8473990,40,48),(0x5012869532b54987,40,54),(0xa0ce675849ad04869,43,54),(0x10e2e5e623fd405921,44,44),(0xe189c786c08695627,44,48),(0x9cb0dd7bcab481b2a,44,53),(0x12a8ece36c472b374,45,49),(0x12e8707c1089b4f443,46,48),(0x131b149311a63273fe,46,53),(0xebf4b91b4a6b9b81e,47,53),(0x69d7ba8ccdf4f3e99,48,53),(0x246294ef92186ac6f,49,52),(0x3858df9cd0d05db7,49,54),(0x1c2f4511b67af8fe8,51,53),(0x608f86adbbf1476a4,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x21a729366fecd28,![13,-40,-9,-26,-12,24,-1,28,24,-4,40,-34,-18])]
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
theorem conclusion : AffineWireTree.Solves t11541 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11541

namespace W113Vega13.C00.N11545
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11545
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11545.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x583344b97af5ffaa825fe,0x1001010111021,[.raw 2 0x1f7757d 12 0x1350134012f020408012d02]⟩,⟨2,0x60ae63d0b45b5c238614,0x1001012111001,[.raw 2 0x1f7757d 12 0x13801360232013008012d02]⟩,⟨2,0x32c86ca45b41e02622ff8,0x1001210111001,[.raw 2 0x1f7757d 23 0x537053605340a2f052c0a24041d021804171413012d02]⟩,⟨2,0x188977e57143b20a3b4c,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,0xa94343683f5c35aba248,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x3768aaafe121d3e461270,0x112011000011,[.raw 2 0x35f5ff5 15 0x1320201380136012e012d0209020b]⟩,⟨2,0x166d9418cd3732fa3500b4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x138022404013202]⟩,⟨2,0x6b80872f67480be288a1e,0x1002100111100,[.raw 2 0x1fdf55f 15 0x1380136012e012d0209020b013202]⟩,⟨2,0x4fd0b68a64c1245da7f10,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013202]⟩,⟨2,0x16d42859b9416b4ac0ad6,0x111012000011,[.raw 2 0x3577ff5 15 0x13202013801360130012d0206020b]⟩,⟨2,0x1116f1f7926667cd6b3866,0x1001010100120,[.raw 2 0x1f777df 10 0x134020135020b020406]⟩,⟨2,0x5a7fb25df74612c5cae7a,0x1001010200110,[.raw 2 0x1f77fd7 27 0x134027d367d357d2f03290728642402de236420321f461d03a915]⟩,⟨2,0x3f968d9a2d6c4351957c8,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e02070401360132012d06]⟩,⟨2,0x35432fd8dc206e3545cf4,0x110101000120,[.raw 2 0x35ddfdf 12 0x12d0201350134012f020408]⟩,⟨2,0x5afdf21b203cfb7bc3f0e,0x110101000210,[.raw 2 0x35ddff7 10 0x12d0201380136013206]⟩,⟨2,0x39146ae084304a8998bee,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x8554a6b902d9832b9ba60,0x110201000111,[.raw 2 0x35fdfd5 12 0x1360132012d06012e020704]⟩,⟨2,0x631f90854359a0fe6a68e,0x111201000011,[.raw 2 0x357dff5 14 0x1360232012e012d080138022404]⟩,⟨2,0x1b82c75f08fb483024db2,0x110101011021,[.raw 2 0x35ddd7d 10 0x135020b020406013402]⟩,⟨2,0x385613fcb0bf885951a70,0x11011200011,[.raw 2 0x3d75ff5 23 0xa37053505340a320a23021d021c041902151413013302]⟩,⟨2,0xcbfe717c06b731f34cf8,0x110101001021,[.raw 2 0x35ddf7d 10 0x135020b040134020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11545.length) := [(0x84f847321c8188d38a948,13,13),(0xd4e90a45b0c5165d080c,13,32),(0x2af85173fc7e48183cd2c,13,33),(0x45111f09fafd8181f15214,13,35),(0x24a3677bd3c582a95bdeaa,13,44),(0x1923351f0093044e84843a,13,48),(0xdac2897e5c9eb07d8b03c,13,53),(0xbf5ad183beb53de67d4,14,14),(0x9b13ed2b1138f523132c4,14,16),(0x55564716b296495ce7f9a8,14,35),(0x4581b064592fc266a36dc,14,47),(0x47c8fcd31183d1330314,15,33),(0x141462815dd27235194d88,15,51),(0x1623413e2ae44a3d5e058e,15,54),(0xfe2c6d0a6b58d35b4514,16,31),(0x238b5df193680e74f263c,16,33),(0x490b9eb172a77eca0ae7d8,16,56),(0x2f1ebec58ab9c80e540dc,18,25),(0x12017532b502862fae6cc,18,29),(0x4d580f29f2cd453f790d6,21,54),(0x7b40664c9ec12bc8d4368,22,25),(0x27222c8bd52addb9878474,22,35),(0x5bfaf624854ba8c8d878,22,47),(0x9e55c247cf5ecbcda4892,22,48),(0x14485282f6d92c63546fa,22,54),(0x3a386a405f544631ccb314,24,46),(0xdad4dd6aca557b06deabe,24,55),(0x44bc7fcc11f69190c28,25,25),(0x2b95d55242315b9c9de370,25,46),(0x1eb5082618ae50a4f49670,26,35),(0x9aac942b3b8cb9826440a,26,47),(0x103514ed455b1e639f7e14,26,48),(0x591b41ef5e63e6b40ee7c,26,54),(0x1760684a36e6a52ab1bb8,29,29),(0x924726969b08e167277e,29,40),(0x144c141caba425085dc010,31,44),(0xb6edf4e8ed5142bb16a70,31,45),(0x48d9b5cd3af51e7dc9010,31,55),(0x4e445917aa55bb730f08e8,32,36),(0x10c7f425418332ed747f2,32,41),(0x221ba6fea76ceb6dce50fe,32,46),(0xb80eb940c12c64916ead8,32,48),(0xb358f4522ddf7842301f4,33,36),(0x1e1e1e4d20d564f2ee6cd2,33,44),(0xa568eeaba1ff6a3e52c04,33,48),(0x29ac0dc6e3d367426f2966,33,51),(0x18447f245a0c8ff48a9d6a,33,53),(0x73314dc5177a29724d534,35,39),(0x16849ebdebdf4bfc6bc4e,35,41),(0x2818fa271c216b2751bd0,36,38),(0x165f3ab030fd59a4b7c6e,36,42),(0x2e7420112fef2721b48b5,38,47),(0x3dc4ed96a2d2da5e86823,38,48),(0x12f8815427dd4e42144f,38,51),(0x26846dde237b761a9db22,38,53),(0x1b00d3aee72ffcbb84599,39,45),(0x1b8f6b8f7017d7416e60e,40,47),(0x232aaa8c8a52b97147703,40,50),(0x11390374517eb93cb213a,40,55),(0x352d572ed72c27a20b81b,40,56),(0xeaaf71ced0eed3e9b4d8,41,54),(0x1f32e93c6ef87e11ced4a,41,56),(0x146d094da7ff5eb384188,42,45),(0x4d7467d27a4c669655217,42,50),(0x13308b3421b4e4fa17bd4,42,52),(0x1fe10afd2d8feb074088c,42,54),(0x1cbb0d9322419906518f1,42,55),(0xaafddd85260f5914b7f0d,44,44),(0x32beedd5ef04f808d4e64,48,49),(0x191ef5686819fa8d169942,54,54),(0x2bafd451be21b8ead3ba51,55,55)]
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
theorem conclusion : AffineWireTree.Solves t11545 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11545

namespace W113Vega13.C00.N11546
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11546
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11546.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1183e20,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0x47dca8,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013802]⟩,⟨2,0x5cd190,0x1001010100120,[.raw 2 0x1f777df 10 0x134020135020b020406]⟩,⟨2,0xf5c48,0x110201000111,[.raw 2 0x35fdfd5 12 0x1360132012d06012e020704]⟩,⟨2,0x1eb0b8,0x110211000111,[.raw 2 0x35f5fd5 12 0x1360132012d020708012e02]⟩,⟨2,0x4aa548,0x1001010111120,[.raw 2 0x1f7755f 10 0x1340204020306013802]⟩,⟨2,0x8c1f10,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013202]⟩,⟨2,0xa0438,0x110101011021,[.raw 2 0x35ddd7d 10 0x135020b020406013402]⟩,⟨2,0x57fd8,0x1001010110120,[.raw 2 0x1f775df 10 0x1340204040135020b04]⟩,⟨2,0x3faca8,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e02070401360132012d06]⟩,⟨2,0x56ab88,0x110101001021,[.raw 2 0x35ddf7d 10 0x135020b040134020404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11546.length) := [(0x16992670,2,36),(0x72fc928,2,48),(0x4a11090,2,52),(0x2df4a60,2,56),(0x9155f0,3,13),(0xb166d8,3,51),(0xb8f60,4,40),(0x26d9438,4,47),(0x29206b0,4,56),(0x1026bf0,7,14),(0x24e9e70,7,29),(0x7117c20,7,34),(0x130c82b8,7,44),(0x2085ed8,7,45),(0x1ebf888,7,46),(0xcd780,7,54),(0xaafc698,7,55),(0x1d5bc0,13,14),(0x4b11f0,13,32),(0x197c50,13,33),(0x170a778,13,44),(0x514e38,13,47),(0x6fd560,13,49),(0x14838b0,13,51),(0x1fcfa0,14,14),(0x5e35c0,14,25),(0x49b05b0,14,35),(0x874830,14,36),(0x95ad8,14,49),(0x2cd5d0,14,51),(0xb88bc0,14,52),(0xd09530,14,54),(0x4b4980e,15,35),(0x7bcb22,17,35),(0xc2c112,21,35),(0xd64d00,24,24),(0x4faac0,24,25),(0x25ff90e,24,35),(0x19cca10,24,48),(0x1438130,24,52),(0x1175b78,24,54),(0x46f5f0,24,55),(0x1183e20,25,29),(0xefb834,25,35),(0x3e0565c,26,35),(0xf3a7c8,26,48),(0x1c4d28,26,54),(0xd26cd4,30,35),(0xc99000,31,44),(0x1742f10,31,45),(0xa95ad8,31,51),(0x1d9b088,31,54),(0x591820,32,33),(0x3a6a4c,32,35),(0x1c4d28,32,47),(0xf3a7c8,32,48),(0x2a04e28,32,50),(0x1c4d28,32,53),(0x1f08330,32,56),(0x13459f8,33,44),(0x89bae8,33,49),(0x1975418,33,51),(0x266b3de,35,45),(0x7b24bb4,35,48),(0x4d75be1,35,52),(0x89700a1,35,54),(0x36bc224,46,48),(0x13ceb4,47,54),(0x36bc224,48,49),(0x36bc224,48,51),(0x36bc224,48,54),(0x13ceb4,49,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11546 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11546

namespace W113Vega13.C00.N11547
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11547
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11547.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x75d14a308,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0xbed4fa8c,0x1001010111021,[.raw 2 0x1f7757d 12 0x1350134012f020408012d02]⟩,⟨2,0x1d3d7c1e8,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩,⟨2,0x27dbf9468,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013202]⟩,⟨2,0x292bb67f0,0x1001010100120,[.raw 2 0x1f777df 12 0x134020135012f012d020408]⟩,⟨2,0x2adaca14a,0x110201000111,[.raw 2 0x35fdfd5 12 0x1360132012d06012e020704]⟩,⟨2,0x6151fac4,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x26d0d1b4a,0x1001010110120,[.raw 2 0x1f775df 12 0x1340204040135012f012d06]⟩,⟨2,0x2b0937c8e,0x1001210111000,[.raw 2 0x1f7757f 12 0x12e02070401360132012d06]⟩,⟨2,0x15516ffde,0x110101011021,[.raw 2 0x35ddd7d 12 0x135012f012d020408013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11547.length) := [(0x35673bc184,2,34),(0x3feaa3260c,2,36),(0x11c1162894,2,45),(0x172c8bb08,2,48),(0x2ba5429d40,2,52),(0x7e415a61c,2,53),(0x127964f4c,4,40),(0x14e3683dbc,4,50),(0x122e1d48d2,4,53),(0x2129e0944,7,29),(0x912260fab4,7,34),(0x29aeddc5c0,7,44),(0x1858539bdc,7,46),(0x9c7dac48,13,13),(0xf71cc058,13,14),(0x5d94ce18,13,15),(0x26b32edb4,13,32),(0xddc296302,13,44),(0x3add3d28a,13,47),(0xc20c12d0,14,25),(0x1513988c30,14,35),(0x13e6460614,14,36),(0x2e26bde94,14,48),(0x49cc57ec,14,49),(0x1100d63f6,14,55),(0x16f064696c,15,35),(0x808f980e8,17,35),(0x1186b982a4,21,35),(0x4a0fbaee0,24,24),(0x2fbb645f6,24,46),(0x15a8e686f2,24,48),(0x4c72210f2,24,52),(0x47418eca,24,53),(0x625272bdc,25,29),(0x7eb88278,25,35),(0x617a353dc,25,46),(0x1e699e5d4,25,49),(0x1018a21ca,25,52),(0x3d7fc8caa,25,54),(0x77451c978,26,35),(0x71d1d18e2,26,54),(0x1786fb660,29,32),(0xcee610a12,31,44),(0x89c1c0bac,31,45),(0x524c26ab8,31,49),(0xbc2f97eaa,31,54),(0x4b0f063c,32,32),(0x1ea2c85cb0,32,36),(0x48f6ab0,32,40),(0x4ad36b5f8,32,47),(0x10f2db19bc,32,48),(0xac0606d3a,32,50),(0x91571c92e,32,53),(0x816f7405e,32,55),(0x29611d878,33,35),(0x2dbd77cbe,33,44),(0x3f43a9d30,33,45),(0xb54a6da4c,33,51),(0x19af9b8c,35,38),(0x119149f4ce,35,48),(0x11bcefeaca,35,51),(0x23b89612bc,35,52),(0x5fdf82a2a,35,54),(0xc99aeb596,35,55),(0x1a3c4db3c6,44,48),(0x18e55b5a1,45,55),(0x6804a56f6,47,49),(0x394d08d0a,47,54),(0x6804a56f6,48,49),(0x1314f77f7f,48,52),(0x1c3860f528,48,54),(0xb78de5a43,48,55),(0xc0ee33f95,49,52),(0x382a443fb,49,55),(0x2579d4c9e,51,54),(0xf410e4886,51,55),(0x9b745f2f7,52,54),(0xf410e4886,53,55),(0x93dc7d4e,54,54),(0x163d8e4b,54,55),(0xec36f5983,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t11547 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11547

namespace W113Vega13.C00.N11549
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11549
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11549.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x2fa22ccbe3a6a9ed54a4,0x1000120111100,[.raw 2 0x1fdf55f 8 0x137022404013202]⟩,⟨2,0xc16450b8b9a47d3a564,0x1001010111021,[.raw 2 0x1f7757d 31 0x23362d350f33282f142e0a2c14241422061d241a12190210080f731b012d02]⟩,⟨2,0x11233a01de58a003430,0x1001012111001,[.raw 2 0x1f7757d 12 0x13701320130020008012d02]⟩,⟨2,0x3e98cf7d67cdc30d084,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013302]⟩,⟨2,0x3a154ab943d9e1b2ae4,0x210101000110,[.raw 2 0x3dddfd7 6 0x12d02012f02]⟩,⟨2,0x641729db4057099d890,0x110101000210,[.raw 2 0x35ddff7 8 0x12d020137020004]⟩,⟨2,0x99c24de8b27815882d8,0x110201000110,[.raw 2 0x35fdfd7 21 0x12d02052f052c0a240a22021d041804170a001411]⟩,⟨2,0x4fa2e8e75c9a5f33bd8,0x110101000211,[.raw 2 0x35ddff5 8 0x12d020004013702]⟩,⟨2,0x1087ed3c8ac23a4ba928,0x1001210111000,[.raw 2 0x1f7757f 41 0x4d836048d3504a62f04d82e192c0829022805bc2432220a1d01821904ba186e0f0dd61b012d020004]⟩,⟨2,0x41c6e195f270a19225c,0x110201000111,[.raw 2 0x35fdfd5 41 0x12d02000404d836048d3504a62f04d82e192c0829022805bc2432220a1d01821904ba186e0f0dd61b]⟩,⟨2,0x8ea4b42ee7095426bb8,0x111201000011,[.raw 2 0x357dff5 14 0x132012e012d0200080137022404]⟩,⟨2,0xff55323fa62ab6902d0,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,0x10d88602cdca6e7d91c0,0x1001010200110,[.raw 2 0x1f77fd7 25 0x134027d357d2f042901283224322364200a1d01fa00029313]⟩,⟨2,0x512ac2fea5ba14c80dc,0x1001010100120,[.raw 2 0x1f777df 21 0x1340205360a350533052f0421021d0219020f0f11]⟩,⟨2,0xc077d56554e2cd61ddc,0x1001010200111,[.raw 2 0x1f77fd5 38 0x13402000402ac3602933502ac3002932f042901283224322302ac22029820461d3c0f06eb19]⟩,⟨2,0x12c28823469d095996c,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0xc0766d6580b99f3a7ec,0x110101211000,[.raw 2 0x35ddd7f 38 0x2ac3602933502ac3002932f042901283224322302ac22029820461d3c0f06eb190134020004]⟩,⟨2,0x872f5bde5e43ec4376c,0x110101011021,[.raw 2 0x35ddd7d 21 0x5360a350533052f0421021d0219020f0f11013402]⟩,⟨2,0x26e487d901bb246670c,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0x2def487ddff0be23ca0,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩,⟨2,0x64cdd276263cfae7a8,0x1001010101021,[.raw 2 0x1f7777d 12 0x1350134012f06012d020404]⟩,⟨2,0x3e6ee971fd580c7bac4,0x110211000010,[.raw 2 0x35f5ff7 12 0x136022404012e0202020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11549.length) := [(0xa875601a43a08907920,0,42),(0x1f2ac8b520b258d4d70,13,14),(0x2a0abf23fd6f6f348c0,13,18),(0xe70ac6d1d326d324f20,13,33),(0xc38bbbf47a9db2571e38,13,35),(0x645392054cbadbd2f2bc,13,44),(0x1fcdec6174534d20ba20,13,48),(0x2ed435e4c33c8ebd9678,13,51),(0x921acc817a9957e57b8,14,14),(0xe08e8c8d978071d7ac8,14,25),(0x3c8126b72f5fac890108,14,35),(0x3810638f230549f8ae24,14,54),(0x35c7ab03575a44373eac,15,51),(0x34d24b0c8ea5f48d9ac8,15,53),(0x66a6503d01d49b57c414,16,55),(0x1098fe810ac1e92a414c,17,51),(0xfa39e8a420d99809d68,17,54),(0xf403f0593ed32f2e948,18,29),(0x3110155fee9cbe9c41b8,21,35),(0x22dacc2ce7d682073c1c,21,53),(0x1674268bae28f40f64c0,22,35),(0x1d448da1490dd03ca98,22,36),(0xd90554e88b1f580d430,24,24),(0x39ad29da6c1f603fc5d8,24,34),(0x29263e5335ec174639fc,24,46),(0xe73a0f4bdc4bad4f6b8,25,26),(0x482c2a733df362c5b23c,25,46),(0x48c17212a32da262aa0,26,35),(0xfd76034723776fac030,26,44),(0x4919261dfe5d7747a12,26,48),(0x434f8e35e00434c158d0,26,51),(0x66aad0735432690b4a8,29,29),(0x3410cbd231d12dde73f4,29,48),(0x1249908caadc85708f20,29,54),(0x3f787a7535bd290af08,31,31),(0x5ec39b6d57efb99ecce0,31,34),(0x4c56136d45ec9de5ffcc,31,44),(0x1d76e14fa3f4755e2c0c,31,45),(0x4c6aba82ad3056cc7fb8,32,36),(0x37e1ef27656fa85005c,32,40),(0xfd2c5685c3cd3afdc60,32,46),(0xb2b904d1b820a5f5328,32,53),(0x3eec4a0573c6b9a3f1ec,33,48),(0x486493105ae7c276f3f4,33,51),(0x19f3d30ddd4ceafac848,33,53),(0xd44b6618e20de37bdbc,35,39),(0x1ae49b13a707dfd9b0c,35,40),(0x1f26a3598fefa93a174,35,42),(0x11517678df90be5152b4,36,38),(0x4ac795df0a98e583f84,36,42),(0x27c53a820cf6b8e36ab,38,48),(0x1cfa022d0551674e09e,38,53),(0x1583c99511f7602aab8,38,54),(0x4ae40f9aae56da10568,39,54),(0x5032b253a2a7054150,40,40),(0xf08aea7d96f4e3bf4a,40,50),(0x9920c43480d497062f4,40,55),(0x30ed1f8b60879d756e4,41,55),(0x1cdcde677279237b108,42,45),(0xfd858e451c63fcc3e,42,52),(0x23f0f753f60118bba5d4,45,45),(0x414aa5408e8b51c620,46,48),(0x67c5a4ab21729c56e4da,46,55),(0x138c862cd290ffe0c4c2,47,47),(0x27190c59a521ffc18984,48,49),(0x315c15d69892e2830135,48,55),(0x41f488bd97ee021222a8,51,51),(0x6e3adc7cce11cfbb560,52,52),(0x447b5596fc8518e8490,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t11549 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11549

namespace W113Vega13.C00.N11550
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t11550
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t11550.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x2482da17f3f89e,0x211011000011,[.raw 2 0x3d75ff5 6 0x13202013302]⟩,⟨2,0x64b8e5d68bf772,0x1001210111100,[.raw 2 0x1f7755f 22 0x12a01290128012701261421141a461801af11013702]⟩,⟨2,0x194c930588431a,0x2011011000011,[.raw 2 0x3d75ff5 6 0x12b02013302]⟩,⟨2,0xd46438da00196,0x110201000011,[.raw 2 0x35fdff5 22 0x13702012a01290128012701261421141a461801af11]⟩,⟨2,0x6be35936150118,0x110101000120,[.raw 2 0x35ddfdf 21 0x12d02053705360535052f052e061a0219020f0f11]⟩,⟨2,0x2253a746055f96,0x1001210111000,[.raw 2 0x1f7757f 41 0x4d836048d3504a62f04d82e192c0829022805bc2432220a1d01821904ba186e0f0dd61b012d020004]⟩,⟨2,0x2dc7ed030e9e,0x2100100111100,[.raw 2 0x37df55f 6 0x13302012b02]⟩,⟨2,0x5c1f97dbcbb056,0x1200100111100,[.raw 2 0x1fdf55f 6 0x13302013202]⟩,⟨2,0x3b8c5380b4c20a,0x1001010200111,[.raw 2 0x1f77fd5 38 0x134020004193702c53602ac3502c53002ac2f0429012802de2202b620461d0a19460f07b619]⟩,⟨2,0x2fed1d00b6f698,0x1001010100120,[.raw 2 0x1f777df 23 0x134020537053605350530052f0421021d021a020f0f13]⟩,⟨2,0x1349224f28bdcc,0x1002100111100,[.raw 2 0x1fdf55f 8 0x12e020204013202]⟩,⟨2,0x5c4d5fc8cebef4,0x112011000011,[.raw 2 0x35f5ff5 8 0x13202012e020204]⟩,⟨2,0xbe2d2847c1966,0x110211000111,[.raw 2 0x35f5fd5 10 0x1320224020206012e02]⟩,⟨2,0x264fc2c30ef17e,0x110101011021,[.raw 2 0x35ddd7d 23 0x537053605350530052f0421021d021a020f0f13013402]⟩,⟨2,0x2f2c08e3da3c46,0x110101211000,[.raw 2 0x35ddd7f 38 0x193702c53602ac3502c53002ac2f0429012802de2202b620461d0a19460f07b6190134020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t11550.length) := [(0x28e7b3a9074e484,0,33),(0x3bb5f457baa3dac,0,35),(0xddbc149d642e4e,0,44),(0x16a9d4798d3fb92,0,49),(0x1ee13c99153bc0a,0,54),(0x1ce73957cc8e3cec,2,36),(0x376ed56548c20f0,2,44),(0x1b78812654595d0,2,47),(0x4cc098b89cd6e7a,2,48),(0x5d5f1842db8f4c4,2,51),(0x688a534fdf5a67a,2,52),(0x7644a7f67bf167e,2,55),(0x190a9fba557fb34,4,14),(0x202174f9b7e3b54,4,18),(0x479cb5f594090,4,25),(0x32b01f710749d16,4,46),(0x42ff032b2b71354,4,47),(0x41269edd8abfdba,4,48),(0x10ee3f1392067a0,4,54),(0x1d31af8200e6304,7,10),(0x2d982e191a8cd8,7,14),(0x357c2c741f58f04,7,34),(0x9cf09b7f1632208,7,44),(0x5ac551c8b978dea,7,46),(0x1bb9719be6e34fe,7,49),(0x4d40a0fa8d1854,10,31),(0x2ac7b99a144a916,10,48),(0x69cd5631db1f7bc,12,35),(0x2a1960ba2c8fa8,13,29),(0x280f392bb1f054,13,33),(0x9beb05a8a234bc,13,35),(0xa4976145a14694,13,53),(0xce9fa9e47f66e0,13,54),(0x23e738490bb1a8,14,15),(0xa4e0bae1013500,14,24),(0x3806fd570efa0e0,14,35),(0x372fc64b115404,14,44),(0x712e53f01246fa,14,49),(0x4950d49e3e7e5e,14,53),(0x24d6db0b158c04,14,54),(0xce3e34b27a920,15,24),(0x4bbbb9c9b3a820,15,31),(0x632c03eca48b54,15,32),(0x69eb9c11046638,15,35),(0xe6f30030a336c,15,44),(0x8dd2f6bfc2cc04,15,47),(0xed7f74f3685db4,21,35),(0x935aedfcd1446c,24,24),(0x30bc09684257378,24,35),(0xb5352822850f68,24,49),(0x14cf70b2665e138,26,35),(0x9385135e0a2fa,26,51),(0xc87767589f844,29,48),(0x8dd2f6bfc2cc04,29,54),(0x2e251bdd61bc8,31,32),(0x2246192a6b2532,31,45),(0x30cf5da6cc6ee8,32,32),(0x1cca5f8a3ceef68,32,36),(0xb992b91f8f16,32,40),(0x1c738dede45c5e,32,49),(0xf2ce4ab36fede2,32,53),(0x1a68985d6504f64,32,54),(0x9c339ee14f329c,32,55),(0x383a4f9293c4da0,35,35),(0x17f9b4a8721e272,35,46),(0x22a0d62501d5ec0,35,48),(0x2244a4137943192,35,51),(0x1385be7b031b0,43,49),(0xea9f10a2c9f3f,44,48),(0x5da48e16e859b7,45,48),(0x455f7c0b2958c28,46,48),(0x7a833c338b80d6,48,51),(0x106cdf952be160a,48,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3b5089ecddba10,![0,3,1,3,0,-1,-2,0,-2,-4,2,-1,3]),(0x5064f214952c28,![0,3,1,-1,-1,0,-2,2,0,0,0,-2,-4]),(0x422d642d2c50,![7,-35,-7,-40,-28,28,9,38,30,2,16,-24,-40])]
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
theorem conclusion : AffineWireTree.Solves t11550 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N11550

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve11550 : AffineWireTree.Solves t11550 goal := N11550.conclusion
theorem solve11549 : AffineWireTree.Solves t11549 goal := N11549.conclusion
theorem solve11548 : AffineWireTree.Solves t11548 goal := AffineWireTree.combine t11548 l11548 goal solve11549 solve11550
theorem solve11547 : AffineWireTree.Solves t11547 goal := N11547.conclusion
theorem solve11546 : AffineWireTree.Solves t11546 goal := N11546.conclusion
theorem solve11545 : AffineWireTree.Solves t11545 goal := N11545.conclusion
theorem solve11544 : AffineWireTree.Solves t11544 goal := AffineWireTree.combine t11544 l11544 goal solve11545 solve11546
theorem solve11543 : AffineWireTree.Solves t11543 goal := AffineWireTree.combine t11543 l11543 goal solve11544 solve11547
theorem solve11542 : AffineWireTree.Solves t11542 goal := AffineWireTree.combine t11542 l11542 goal solve11543 solve11548
theorem solve11541 : AffineWireTree.Solves t11541 goal := N11541.conclusion
theorem solve11540 : AffineWireTree.Solves t11540 goal := N11540.conclusion
theorem solve11539 : AffineWireTree.Solves t11539 goal := N11539.conclusion
theorem solve11538 : AffineWireTree.Solves t11538 goal := AffineWireTree.combine t11538 l11538 goal solve11539 solve11540
theorem solve11537 : AffineWireTree.Solves t11537 goal := AffineWireTree.combine t11537 l11537 goal solve11538 solve11541
theorem solve11536 : AffineWireTree.Solves t11536 goal := AffineWireTree.combine t11536 l11536 goal solve11537 solve11542
theorem solve11535 : AffineWireTree.Solves t11535 goal := N11535.conclusion
theorem solve11534 : AffineWireTree.Solves t11534 goal := AffineWireTree.combine t11534 l11534 goal solve11535 solve11536
theorem solve11533 : AffineWireTree.Solves t11533 goal := N11533.conclusion
theorem solve11532 : AffineWireTree.Solves t11532 goal := N11532.conclusion
theorem solve11531 : AffineWireTree.Solves t11531 goal := AffineWireTree.combine t11531 l11531 goal solve11532 solve11533
theorem solve11530 : AffineWireTree.Solves t11530 goal := N11530.conclusion
theorem solve11529 : AffineWireTree.Solves t11529 goal := AffineWireTree.combine t11529 l11529 goal solve11530 solve11531
theorem solve11528 : AffineWireTree.Solves t11528 goal := N11528.conclusion
theorem solve11527 : AffineWireTree.Solves t11527 goal := N11527.conclusion
theorem solve11526 : AffineWireTree.Solves t11526 goal := AffineWireTree.combine t11526 l11526 goal solve11527 solve11528
theorem solve11525 : AffineWireTree.Solves t11525 goal := N11525.conclusion
theorem solve11524 : AffineWireTree.Solves t11524 goal := AffineWireTree.combine t11524 l11524 goal solve11525 solve11526
theorem solve11523 : AffineWireTree.Solves t11523 goal := AffineWireTree.combine t11523 l11523 goal solve11524 solve11529
theorem solve11522 : AffineWireTree.Solves t11522 goal := N11522.conclusion
theorem solve11521 : AffineWireTree.Solves t11521 goal := N11521.conclusion
theorem solve11520 : AffineWireTree.Solves t11520 goal := AffineWireTree.combine t11520 l11520 goal solve11521 solve11522
theorem solve11519 : AffineWireTree.Solves t11519 goal := N11519.conclusion
theorem solve11518 : AffineWireTree.Solves t11518 goal := AffineWireTree.combine t11518 l11518 goal solve11519 solve11520
theorem solve11517 : AffineWireTree.Solves t11517 goal := AffineWireTree.combine t11517 l11517 goal solve11518 solve11523
theorem solve11516 : AffineWireTree.Solves t11516 goal := AffineWireTree.combine t11516 l11516 goal solve11517 solve11534
theorem solve11515 : AffineWireTree.Solves t11515 goal := N11515.conclusion
theorem solve11514 : AffineWireTree.Solves t11514 goal := N11514.conclusion
theorem solve11513 : AffineWireTree.Solves t11513 goal := AffineWireTree.combine t11513 l11513 goal solve11514 solve11515
theorem solve11512 : AffineWireTree.Solves t11512 goal := N11512.conclusion
theorem solve11511 : AffineWireTree.Solves t11511 goal := AffineWireTree.combine t11511 l11511 goal solve11512 solve11513
theorem solve11510 : AffineWireTree.Solves t11510 goal := N11510.conclusion
theorem solve11509 : AffineWireTree.Solves t11509 goal := AffineWireTree.combine t11509 l11509 goal solve11510 solve11511
theorem solve11508 : AffineWireTree.Solves t11508 goal := AffineWireTree.combine t11508 l11508 goal solve11509 solve11516
theorem solve11507 : AffineWireTree.Solves t11507 goal := N11507.conclusion
theorem solve11506 : AffineWireTree.Solves t11506 goal := N11506.conclusion
theorem solve11505 : AffineWireTree.Solves t11505 goal := AffineWireTree.combine t11505 l11505 goal solve11506 solve11507
theorem solve11504 : AffineWireTree.Solves t11504 goal := N11504.conclusion
theorem solve11503 : AffineWireTree.Solves t11503 goal := AffineWireTree.combine t11503 l11503 goal solve11504 solve11505
theorem solve11502 : AffineWireTree.Solves t11502 goal := N11502.conclusion
theorem solve11501 : AffineWireTree.Solves t11501 goal := N11501.conclusion
theorem solve11500 : AffineWireTree.Solves t11500 goal := N11500.conclusion
theorem solve11499 : AffineWireTree.Solves t11499 goal := AffineWireTree.combine t11499 l11499 goal solve11500 solve11501
theorem solve11498 : AffineWireTree.Solves t11498 goal := AffineWireTree.combine t11498 l11498 goal solve11499 solve11502
theorem solve11497 : AffineWireTree.Solves t11497 goal := N11497.conclusion
theorem solve11496 : AffineWireTree.Solves t11496 goal := N11496.conclusion
theorem solve11495 : AffineWireTree.Solves t11495 goal := AffineWireTree.combine t11495 l11495 goal solve11496 solve11497
theorem solve11494 : AffineWireTree.Solves t11494 goal := N11494.conclusion
theorem solve11493 : AffineWireTree.Solves t11493 goal := AffineWireTree.combine t11493 l11493 goal solve11494 solve11495
theorem solve11492 : AffineWireTree.Solves t11492 goal := N11492.conclusion
theorem solve11491 : AffineWireTree.Solves t11491 goal := AffineWireTree.combine t11491 l11491 goal solve11492 solve11493
theorem solve11490 : AffineWireTree.Solves t11490 goal := AffineWireTree.combine t11490 l11490 goal solve11491 solve11498
theorem solve11489 : AffineWireTree.Solves t11489 goal := AffineWireTree.combine t11489 l11489 goal solve11490 solve11503
theorem solve11488 : AffineWireTree.Solves t11488 goal := N11488.conclusion
theorem solve11487 : AffineWireTree.Solves t11487 goal := N11487.conclusion
theorem solve11486 : AffineWireTree.Solves t11486 goal := N11486.conclusion
theorem solve11485 : AffineWireTree.Solves t11485 goal := AffineWireTree.combine t11485 l11485 goal solve11486 solve11487
theorem solve11484 : AffineWireTree.Solves t11484 goal := AffineWireTree.combine t11484 l11484 goal solve11485 solve11488
theorem solve11483 : AffineWireTree.Solves t11483 goal := N11483.conclusion
theorem solve11482 : AffineWireTree.Solves t11482 goal := AffineWireTree.combine t11482 l11482 goal solve11483 solve11484
theorem solve11481 : AffineWireTree.Solves t11481 goal := N11481.conclusion
theorem solve11480 : AffineWireTree.Solves t11480 goal := AffineWireTree.combine t11480 l11480 goal solve11481 solve11482
theorem solve11479 : AffineWireTree.Solves t11479 goal := N11479.conclusion
theorem solve11478 : AffineWireTree.Solves t11478 goal := AffineWireTree.combine t11478 l11478 goal solve11479 solve11480
theorem solve11477 : AffineWireTree.Solves t11477 goal := AffineWireTree.combine t11477 l11477 goal solve11478 solve11489
theorem solve11476 : AffineWireTree.Solves t11476 goal := AffineWireTree.combine t11476 l11476 goal solve11477 solve11508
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
    have v11476 : Valid t11476 x := by
      refine push_valid 38 t11410 ⟨negLinear l11410, true⟩ x v11410 ?_
      change 0 < evalLinear (negLinear l11410) x
      rw [evalLinear_neg, e11410]
      exact neg_pos.mpr (hneg 3719 (by decide))
    exact solve11476 x (fun j => hw.nonneg _) (weights_mass w hw) v11476
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H2 := W113Vega13.PhysicalCase.solution
