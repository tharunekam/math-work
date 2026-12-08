import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
def t11714 := AffineClosure.negative t8832 l8832
def l11714 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t12104 := AffineClosure.negative t11714 l11714
def l12104 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t12105 := AffineClosure.positive t12104 l12104
def l12105 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t14847 := AffineClosure.negative t12105 l12105
def l14847 : Linear 13 := ![1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t15655 := AffineClosure.negative t14847 l14847
def l15655 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t15656 := AffineClosure.positive t15655 l15655
def l15656 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t15657 := AffineClosure.positive t15656 l15656
def l15657 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t15658 := AffineClosure.positive t15657 l15657
def t15659 := AffineClosure.negative t15657 l15657
def l15659 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15660 := AffineClosure.positive t15659 l15659
def l15660 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,-1,1]
def t15661 := AffineClosure.positive t15660 l15660
def t15662 := AffineClosure.negative t15660 l15660
def t15663 := AffineClosure.negative t15659 l15659
def t15664 := AffineClosure.negative t15656 l15656
def l15664 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t15665 := AffineClosure.positive t15664 l15664
def l15665 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t15666 := AffineClosure.positive t15665 l15665
def l15666 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t15667 := AffineClosure.positive t15666 l15666
def t15668 := AffineClosure.negative t15666 l15666
def t15669 := AffineClosure.negative t15665 l15665
def l15669 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t15670 := AffineClosure.positive t15669 l15669
def t15671 := AffineClosure.negative t15669 l15669
def l15671 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t15672 := AffineClosure.positive t15671 l15671
def t15673 := AffineClosure.negative t15671 l15671
def t15674 := AffineClosure.negative t15664 l15664
def l15674 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t15675 := AffineClosure.positive t15674 l15674
def l15675 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15676 := AffineClosure.positive t15675 l15675
def t15677 := AffineClosure.negative t15675 l15675
def t15678 := AffineClosure.negative t15674 l15674
def l15678 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t15679 := AffineClosure.positive t15678 l15678
def l15679 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t15680 := AffineClosure.positive t15679 l15679
def t15681 := AffineClosure.negative t15679 l15679
def t15682 := AffineClosure.negative t15678 l15678
def t15683 := AffineClosure.negative t15655 l15655
def l15683 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t15684 := AffineClosure.positive t15683 l15683
def l15684 : Linear 13 := ![1,-1,1,-1,-1,-1,1,-1,1,-1,1,1,1]
def t15685 := AffineClosure.positive t15684 l15684
def l15685 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t15686 := AffineClosure.positive t15685 l15685
def l15686 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15687 := AffineClosure.positive t15686 l15686
def t15688 := AffineClosure.negative t15686 l15686
def t15689 := AffineClosure.negative t15685 l15685
def l15689 : Linear 13 := ![1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t15690 := AffineClosure.positive t15689 l15689
def t15691 := AffineClosure.negative t15689 l15689
def l15691 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t15692 := AffineClosure.positive t15691 l15691
def t15693 := AffineClosure.negative t15691 l15691
def l15693 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,-1]
def t15694 := AffineClosure.positive t15693 l15693
def t15695 := AffineClosure.negative t15693 l15693
def t15696 := AffineClosure.negative t15684 l15684
def l15696 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t15697 := AffineClosure.positive t15696 l15696
def t15698 := AffineClosure.negative t15696 l15696
def l15698 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t15699 := AffineClosure.positive t15698 l15698
def t15700 := AffineClosure.negative t15698 l15698
def l15700 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,-1,1,-1,1,1,-1]
def t15701 := AffineClosure.positive t15700 l15700
def l15701 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,1]
def t15702 := AffineClosure.positive t15701 l15701
def t15703 := AffineClosure.negative t15701 l15701
def l15703 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t15704 := AffineClosure.positive t15703 l15703
def t15705 := AffineClosure.negative t15703 l15703
def l15705 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15706 := AffineClosure.positive t15705 l15705
def t15707 := AffineClosure.negative t15705 l15705
def t15708 := AffineClosure.negative t15700 l15700
def t15709 := AffineClosure.negative t15683 l15683
def l15709 : Linear 13 := ![1,-1,1,1,-1,-1,1,-1,1,1,1,1,-1]
def t15710 := AffineClosure.positive t15709 l15709
def l15710 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t15711 := AffineClosure.positive t15710 l15710
def l15711 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t15712 := AffineClosure.positive t15711 l15711
def l15712 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t15713 := AffineClosure.positive t15712 l15712
def t15714 := AffineClosure.negative t15712 l15712
def t15715 := AffineClosure.negative t15711 l15711
def l15715 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t15716 := AffineClosure.positive t15715 l15715
def t15717 := AffineClosure.negative t15715 l15715
def t15718 := AffineClosure.negative t15710 l15710
def l15718 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t15719 := AffineClosure.positive t15718 l15718
def t15720 := AffineClosure.negative t15718 l15718
def t15721 := AffineClosure.negative t15709 l15709
def l15721 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,1,1]
def t15722 := AffineClosure.positive t15721 l15721
def l15722 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t15723 := AffineClosure.positive t15722 l15722
def l15723 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15724 := AffineClosure.positive t15723 l15723
def t15725 := AffineClosure.negative t15723 l15723
def t15726 := AffineClosure.negative t15722 l15722
def l15726 : Linear 13 := ![1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t15727 := AffineClosure.positive t15726 l15726
def l15727 : Linear 13 := ![1,1,1,-1,-1,1,-1,1,-1,1,-1,-1,1]
def t15728 := AffineClosure.positive t15727 l15727
def l15728 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t15729 := AffineClosure.positive t15728 l15728
def t15730 := AffineClosure.negative t15728 l15728
def t15731 := AffineClosure.negative t15727 l15727
def l15731 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15732 := AffineClosure.positive t15731 l15731
def t15733 := AffineClosure.negative t15731 l15731
def t15734 := AffineClosure.negative t15726 l15726
def l15734 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t15735 := AffineClosure.positive t15734 l15734
def t15736 := AffineClosure.negative t15734 l15734
def t15737 := AffineClosure.negative t15721 l15721
def l15737 : Linear 13 := ![1,-1,1,1,1,1,-1,-1,1,1,-1,-1,1]
def t15738 := AffineClosure.positive t15737 l15737
def t15739 := AffineClosure.negative t15737 l15737
def l15739 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t15740 := AffineClosure.positive t15739 l15739
def l15740 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,1,1]
def t15741 := AffineClosure.positive t15740 l15740
def t15742 := AffineClosure.negative t15740 l15740
def l15742 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,1,1,-1,1,-1]
def t15743 := AffineClosure.positive t15742 l15742
def l15743 : Linear 13 := ![-1,-1,-1,1,1,-1,1,-1,1,-1,1,-1,-1]
def t15744 := AffineClosure.positive t15743 l15743
def t15745 := AffineClosure.negative t15743 l15743
def t15746 := AffineClosure.negative t15742 l15742
def t15747 := AffineClosure.negative t15739 l15739
end W113Vega13.C00

namespace W113Vega13.C00.N15658
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15658
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15658.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4e1e2bdaf27aaf977c58e,0x1001010200110,[.raw 2 0x1f77fd7 21 0x133020530052e142414230221021f061c0a001411]⟩,⟨2,0xc363dc91bef434712582,0x1001020110001,[.raw 2 0x1f7f5fd 30 0x13002000414315a2f142e01270a24221f101e121d1a180814640301af17]⟩,⟨2,0xff4c67a1d18cba65e870,0x1001020111000,[.raw 2 0x1f7f57f 23 0x1300203043c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1459e1876e9b0bf4d3b4a,0x1001010120001,[.raw 2 0x1f777fd 29 0x13002000414331e300a2f0a2e01270a241e210420061d021828033717]⟩,⟨2,0x304d49ddd1c49b22f88e2,0x1001010120000,[.raw 2 0x1f777ff 20 0x13002012a01290128012701265a21141a01af0f]⟩,⟨2,0x4ca2960d1c4026d679cc,0x110101020111,[.raw 2 0x35ddfd5 33 0x1b9320a30052e0a2d01b42c062928241423018c210a1d021302f2170130020304]⟩,⟨2,0x7ffccabd3242e7934de0,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013202]⟩,⟨2,0x3cd3a92c5593228450396,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x18f6fda73eb4f46ceba56,0x1011010001211,[.raw 2 0x1d77f75 8 0x132020304012c02]⟩,⟨2,0xf0164051cfb9411b26ce,0x110101020110,[.raw 2 0x35ddfd7 31 0xf3305320a300a2f0a2e0a2c0a240a210220061d02141e1701300203020006]⟩,⟨2,0x10d7c7774c00fffb8718,0x110101021110,[.raw 2 0x35ddf57 29 0x14331e300a2f0a2e01270a241e210420061d0218280337170130020004]⟩,⟨2,0x8d2ffed7529b4d7de474,0x1001120111000,[.raw 2 0x1f5f57f 21 0xf300a24021f021d02180214021214030f11012d02]⟩,⟨2,0x2b749eaf9db1ad449d47a,0x1001120111001,[.raw 2 0x1f5f57d 23 0x5300524011f011d011801160112050305000513012f02]⟩,⟨2,0x1d4f3f11d33c445d97950,0x110121000111,[.raw 2 0x35ddfd5 23 0x3c2d012a012946240a210a1f0e1b0a1878110130020304]⟩,⟨2,0x20798ab1c7fc1be1f194,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x1a45c7fa3c5c572f1329a,0x110121011001,[.raw 2 0x35ddd7d 17 0xf30052e0221061f021c0a000a0d013302]⟩,⟨2,0x369ca9a4636210d5696be,0x2001010100110,[.raw 2 0x3f777d7 8 0x13302012e020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15658.length) := [(0x3ae0600280b2125e99fc2,0,40),(0x11b7d9c01ec2ca7836970,3,39),(0xc359c59a9112d89cca8,3,40),(0x3b9c088825db397c8218,13,18),(0x3ce1be3419b61c682d0d6,13,50),(0x1204652b3feb7b83c51d4c,14,34),(0x18567ec9f932dceba89f5c,14,35),(0x2cd64501592d346ba6972,14,45),(0x2a494ce3846d3c9c9a060,14,49),(0x41a3314c0bf01acff5e04,17,35),(0x1765fee49b28d14c2aafac,17,36),(0x4e806b58c4dcc632785fa,17,46),(0x25bbfd2c726a0c9950b9e,17,47),(0x2675ca17811834805d36a,17,48),(0xd3f020f99fbe3f3953c2c,17,49),(0x4213ccb094856f74c4ede,17,51),(0x1e21c540af8e76b32794,18,20),(0x5c807b1f098d484a949f8,18,29),(0x2e8bac763817859f13de,18,38),(0x39262516a3f63379cc4a,18,40),(0x27feff5b1fb4e85e08560,18,43),(0x2e9382240b3fb1a53faac,18,46),(0x8701ae105410d796bc0d8,18,47),(0x3987a1681dda045303dd0,18,48),(0x47a269abb8fcfc66bcb84,19,50),(0x81371aa1eaad7f60536a,22,45),(0x2bb7bb8077099d8afc70c,23,36),(0x6698d1782db46cf56da,23,39),(0x3f4db39a043a55bfd955c,23,46),(0xbaa4420851b98aebfa124,23,48),(0x1b6a769a52f158b07af40c,24,34),(0x2b3dd6fa45b171d15c2,24,39),(0x3554adb85caa1aa0307da,24,43),(0x16b354c9f73c8467bd210,25,46),(0xbd6f14b7f0e30218683c,25,51),(0x3986e0287d24b5f9cab10,26,34),(0x2eaeba3c6463eb0c608fe,26,46),(0x5a00584cbf73f8748ba7a,26,48),(0x9804fc7e76421380f0bf4,26,49),(0x2ca7bfb579df0d4609416,26,50),(0x55c088ed76a3cfd17b104,27,36),(0x7e0007bf1b2bc2859eccc,27,43),(0x24464335c8603331143b4,28,34),(0x2e4f285535cad594c3e0,28,40),(0x3a567a0106d8fbe377ad6,28,46),(0x589917ad05d02f05d1d24,28,48),(0x287c4c2fe7445b1e7baf0,29,29),(0x24246aedc2c406f42450,29,39),(0x192b377725c815b8726,29,42),(0x210d6bbd2434873417604,29,50),(0x39106e3fe9c405875df98,29,51),(0xafbe00b4f15559de3cd0,31,31),(0x152e726b06ee16e6bc14,31,39),(0x3ca49b9a58fb851314d4,31,40),(0x856295efb1442b04926e,31,42),(0xbfbc1355ef1528ebb8864,31,46),(0x1cb5bc36b86a9a14e6b86,31,50),(0x419f39b0e418959eec6ac,32,32),(0xb44639b18b2a5a2d50578,32,35),(0x1d6ab120e9d3262108e414,32,36),(0x15cc342bd923a1ddb640,32,46),(0x804a55477fe416c4307cc,33,34),(0x7066bb4431bc3a555cf86,33,46),(0xe3b8c53687b950a21208,33,49),(0x10f54783915bc8aee23c6,34,38),(0x55a993aba3fbcd76650,39,39),(0x1d64148a7c18c2d84993,39,44),(0x817a2c835ea8c3e2ed22,39,47),(0x13cfb858fce8cd289cf8e,39,48),(0xe8aa625c57fa66b14215,40,48),(0x9c8b4ff347f4584f9d9,42,47),(0x9c051e92acc28ca8372c5,44,46),(0x7c17fcfcefecf54be18bf,45,50),(0xeeff9ad1ad0b3bc5694d7,49,50)]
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
theorem conclusion : AffineWireTree.Solves t15658 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15658

namespace W113Vega13.C00.N15661
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15661
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15661.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xf7a0be2d092390dc,0x210010000111,[.raw 2 0x3df7fd5 23 0x134021431193001270220021d061c041208110a033213]⟩,⟨2,0xaf13bc399fadcd0e,0x1020010001111,[.raw 2 0x1ff7f55 28 0x13502068730112a03291127032602d42002d41d01aa1c1e1a09fb13]⟩,⟨2,0x15dbe8a59316784,0x110101021001,[.raw 2 0x35ddf7d 23 0x133020a321430052f0a2c0221041a021402111e011913]⟩,⟨2,0xb777b94460f0b90e,0x1001020111001,[.raw 2 0x1f7f57d 32 0x130020302000608812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x7116289480603a82,0x1001010121100,[.raw 2 0x1f7775f 27 0x130020302020605350a340531052e1e240a2304200c1d04192313]⟩,⟨2,0x49155d59de74c4a,0x1001120111001,[.raw 2 0x1f5f57d 21 0x53505300a22021f021d0218021702120a11012f02]⟩,⟨2,0x379128843c0556ca,0x110121000111,[.raw 2 0x35ddfd5 23 0x3c2d012a012946240a210a1f0e1b0a1878110130020304]⟩,⟨2,0xb0c222d1a92de86,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x2b40049a4ca387d8,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0x36724b87e77c087c,0x1001010120110,[.raw 2 0x1f777d7 23 0xa321430052f0a2c0221041a021402111e011913013302]⟩,⟨2,0x793a3a2079d397ee,0x110101020011,[.raw 2 0x35ddff5 27 0x5350a340531052e1e240a2304200c1d0419231301300203020206]⟩,⟨2,0x28761b4286337a52,0x1201101111000,[.raw 2 0x1f5d57f 23 0x1431193001270220021d061c041208110a033213013402]⟩,⟨2,0x1f82b03490daa928,0x101101110200,[.raw 2 0x375d5ff 8 0x12c020904013502]⟩,⟨2,0xda02a78d467c76a,0x121101110000,[.raw 2 0x375d5ff 28 0x68730112a03291127032602d42002d41d01aa1c1e1a09fb13013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15661.length) := [(0x12252728f17def1654,0,48),(0xc32a44fb7f20dd04,1,19),(0x234f32d7787bb2e6,1,39),(0x1924e8b0333be16,1,42),(0x5fe7406acf8dc9eb0,3,32),(0xa1371157f58f980,3,40),(0xe7db8904671dd5e,3,42),(0xa3c50bf569898fa4,16,22),(0x47d184f16596e9a8,17,17),(0x41ddce68e912238,17,39),(0x1a3c67c8f809752c8,17,49),(0x2d9da9968402afd2,17,53),(0xf74d91a12527e604,18,29),(0x256a3e38b13c229a4,18,35),(0x7b01dfb67a40105e,18,46),(0x8da0f36f2a66dd46,18,48),(0x783331a97c476a96,18,53),(0x48979ff234bab3cc,19,19),(0x6f20eafaff835a20,19,29),(0x9fcf485f404fcf52,19,53),(0x5eed3b90827915b8,20,27),(0x3d3d1bce300111e,20,39),(0x3969f8f1d172d74c,21,29),(0x1c00f34f291248cc,22,30),(0xab4f6551c3c528c4,22,32),(0x154a3f8e9338d6a0,22,39),(0x3e71131465013c2,22,40),(0x1996c9de587d7e71a,22,43),(0x95feec7326b312b0,22,46),(0x1c1edf7d55f06472,22,47),(0x4d96f1e2b8c9a3080,22,48),(0xfc2f949f6f4e6d60,22,53),(0x922abab3bce9894,24,24),(0x155e4ed3ca3111f8,24,32),(0xe5394c6baf6bdd58,24,48),(0x34a33535c7bad290,25,44),(0x22d662e4bb36dd25c,26,35),(0x1005b278e55a1a5c4,26,44),(0x9a28ab9934945d0e,26,47),(0x18ed0b04ad673447a,26,48),(0x15902d89ed956174e,26,50),(0x47f0c8fbcd43f1c,27,39),(0xa8cd7ee83680717c,27,48),(0x7955beca96dd1b54,27,52),(0x34a42016c7c1e248,28,29),(0x308596907edd77658,28,36),(0xb6d735a7c0fda3dc,29,29),(0x8f949516487a2e6c,29,32),(0x4c2248ce7658fa2b8,29,35),(0x1f2b1c1ba118550,29,42),(0x1ca6cd3536c466a1a,29,43),(0x5e7a90010692e990,29,48),(0x3692b000d335fc08,30,44),(0x9a45f9982210a86,31,42),(0x218a306aed00fcb1e,31,43),(0x2b5370d495df932e,31,50),(0x19f4d47e43932afca,31,52),(0xde66ee30570eb4e,31,53),(0x130961c61d15f688,32,36),(0x2ba42bb23c5622fc,32,44),(0x4b3eb835fefcb08b0,33,34),(0x72c745b68dcaea,33,39),(0x1ca19955745109f7,38,44),(0x6e3424876dc206a8,39,44),(0x1920951adc094082,39,50),(0x171fe27448685cf1,39,53),(0xc0bd4894d46badc,42,53),(0x7cea215edb7c9d28,44,47),(0x120483be812479fdd,44,48),(0x8cb5749aad05b4fdd,49,53),(0x10649958a9f5a340c,52,53)]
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
theorem conclusion : AffineWireTree.Solves t15661 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15661

namespace W113Vega13.C00.N15662
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15662
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15662.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x6c36334761a8a113e,0x110101021001,[.raw 2 0x35ddf7d 23 0x133020a321430052f0a2c0221041a021402111e011913]⟩,⟨2,0x7be56432c2e524500,0x1001010121100,[.raw 2 0x1f7775f 23 0x13002030202060534052e14240a230221061d0219140f]⟩,⟨2,0x172b5ac75d687eab70,0x110101020011,[.raw 2 0x35ddff5 23 0x534052e14240a230221061d0219140f01300203020206]⟩,⟨2,0x81e72c6950ff735e4,0x210010000111,[.raw 2 0x3df7fd5 27 0x134020f3505310a300f2e01270220021d061a0a1202110a033217]⟩,⟨2,0x1981c8f2ee0a79d996,0x1012010000111,[.raw 2 0x1df7fd5 8 0x132020135020304]⟩,⟨2,0x25362cfa32f71e6ac,0x1012010001111,[.raw 2 0x1df7f55 8 0x132020304013502]⟩,⟨2,0xb9c5318b0154f48a,0x1210010001111,[.raw 2 0x1df7f55 10 0x134020c020306013502]⟩,⟨2,0x9226d0c11a24114,0x1001020110001,[.raw 2 0x1f7f5fd 30 0x13002000414315a2f142e01270a24221f101e121d1a180814640301af17]⟩,⟨2,0xd5b09609a4e781618,0x1001020111001,[.raw 2 0x1f7f57d 32 0x130020302000608812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x1e60b38e01ed32c2,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x117a32962be05c76c,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13202012c020304]⟩,⟨2,0x48453b27cd4c216d2,0x1001010120110,[.raw 2 0x1f777d7 23 0xa321430052f0a2c0221041a021402111e011913013302]⟩,⟨2,0xbd8fdc3a37be319b0,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013202]⟩,⟨2,0x6ba0443943e77105e,0x1001020111000,[.raw 2 0x1f7f57f 23 0x1300203043c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xa6b81b82b30857c4c,0x110121000111,[.raw 2 0x35ddfd5 23 0x3c2d012a012946240a210a1f0e1b0a1878110130020304]⟩,⟨2,0x134e50e02c58dca5c,0x1001010120010,[.raw 2 0x1f777f7 10 0x1300201040133020204]⟩,⟨2,0xb179750d16becf720,0x102101110000,[.raw 2 0x37dd5ff 8 0x135020132020304]⟩,⟨2,0x58efac50c0ea76bac,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x135020c040134020304]⟩,⟨2,0xe177540d2c4372d52,0x1201101111000,[.raw 2 0x1f5d57f 27 0xf3505310a300f2e01270220021d061a0a1202110a033217013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15662.length) := [(0xbd901cd8f2a871e36c,0,46),(0x1652ecd6dc760d4063c,0,48),(0x1684b33b1c8654a782,0,51),(0x153d145d0098ce52dc,1,22),(0x45de6c598216c17f0,1,39),(0x472c53d5185cbe210,3,40),(0x521c174d52b894aa4,17,17),(0x6d9d6878da9361166,17,44),(0xc3f77c6c13207141c,17,47),(0x2f4b68b678566a57c6,17,49),(0x11909412089d1a3f00,18,29),(0x93a2fb057ffb9c920,18,47),(0x55c17f5f9754771b18,18,48),(0x80dc6993083340912,18,51),(0x113e89d2b8aa2c21bc,18,53),(0x9cd0a6b2c8b3be8aa,19,43),(0x161a0f019e5a46144,20,20),(0x663d1f41ef98f233c,20,36),(0x6060a2d123b6d3bda,21,50),(0x1e5daab14fa3f40cec,22,22),(0x139a14d6591677d154,22,34),(0x926af2b17b15c5828,22,35),(0x2fd9b6d63dfbdc44c8,22,36),(0x30aab8021090d3e79a,22,46),(0x2f434f96c874c09348,22,48),(0x4fabb34aa166a3b4c,24,24),(0x2f6f16b4460bec6214,24,44),(0x1318cf55f972ec1906,24,47),(0x2c833298cba50a109a,24,48),(0x5dfc83a4a7ad5c4bf8,26,35),(0x3186e4ecda9183982a,26,48),(0x22abe672b77dacd710,26,49),(0x23c1b9978f96dfa906,27,43),(0x8e2289f8a439b67ba8,28,36),(0x182752a8aa7f1fe6c4,29,29),(0x2443fce423123ee50,29,32),(0xf6687bf7b7318cb4f8,29,35),(0x5b0faf1cd8daed8b38,29,36),(0x89a8cf745f65d88,29,42),(0x34b16c1a9dfc3d6b46,29,43),(0x12eb0b955a942309c8,29,51),(0x3fb959ef4f5ad4f3f0,30,36),(0xe609894112af52180,31,43),(0x2019dc04461b7e8e5e,31,47),(0x10efd1743fcd8c09b2,31,48),(0x3222522ba0c1d4ca86,31,52),(0x502b7a87b0fc9ef464,32,36),(0x3c8643e97eb71c2f4,33,33),(0x396cf7465fd8778ff0,33,34),(0xc5bc3c6f928ad0b88,33,35),(0x1015a11906f2562b6e,33,46),(0x17faf0776e1001a34e,33,52),(0x6eb4bded14e7ff332,36,39),(0x5e25d8af50e23a545,39,44),(0x1dfee4e9ca26a2c11,39,49),(0x650fbc6777c9343a8,39,50),(0x5f30d28d12d74c9cb,39,53),(0x17f5a1a21a50e643b,44,47),(0x38471c00ba3926e47e,44,48),(0x282104f43102d3903a,44,49),(0xb95fd933d789cc2ea5,44,50),(0x22bb49cd7b2b50f16d,47,50),(0x4567dd57349a743c9e,49,49),(0x1e3727fb6312d42e5,49,50),(0x18809a0bef5c15c5a9,49,52),(0x549021b00eb441d024,50,50),(0x50334650c7b5775a6e,53,53)]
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
theorem conclusion : AffineWireTree.Solves t15662 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15662

namespace W113Vega13.C00.N15663
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15663.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1e2b7d69a616fb1863a73a342,0x1001010121000,[.raw 2 0x1f7777f 33 0x13002030401b9320a30052e0a2d01b42c062928241423018c210a1d021302f217]⟩,⟨2,0x14addb5914226eac64096530,0x110101021001,[.raw 2 0x35ddf7d 23 0x133020a321430052f0a2c0221041a021402111e011913]⟩,⟨2,0x225df2ea7820d84fde91d651a,0x120101011001,[.raw 2 0x37ddd7d 12 0x1330201340132012f022208]⟩,⟨2,0x7a7791575f89bc5bbb419002,0x1001020111000,[.raw 2 0x1f7f57f 21 0x1300203041932052d192c01290a24141f021b3c0f]⟩,⟨2,0x3b5395d39c72edf7255667c74,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13402012d02]⟩,⟨2,0x797250234f3c931d7e689a36,0x1001010121100,[.raw 2 0x1f7775f 27 0x13002030202060533053205310530052f1e2414230221081d1913]⟩,⟨2,0x1aa7a3f0ccb125d58cdb44e38,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013402]⟩,⟨2,0x1ab660c501ffdb793bdf36b80,0x1021010000111,[.raw 2 0x1f77fd5 12 0x1320201340133012f022208]⟩,⟨2,0x213a3594488bba0c431586aa,0x110010200111,[.raw 2 0x35f7fd5 8 0x12d022204013402]⟩,⟨2,0xba118769163e54434fd5dd70,0x110101020011,[.raw 2 0x35ddff5 27 0x533053205310530052f1e2414230221081d191301300203020206]⟩,⟨2,0xf45047585c6912b1f194b744,0x1001010120110,[.raw 2 0x1f777d7 23 0xa321430052f0a2c0221041a021402111e011913013302]⟩,⟨2,0xb3c54cfbe34f3d3215f1b6bc,0x1021010100110,[.raw 2 0x1f777d7 12 0x1340132012f022208013302]⟩,⟨2,0x1c87fb5b6afce938c1d26d66a,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013002]⟩,⟨2,0x9ab53129c22afda1ca86c3a4,0x100101111200,[.raw 2 0x37dd57f 8 0x12c020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15663.length) := [(0x4c8d018999de2b717c33c1948,0,29),(0x3416c1ce6dd6fdc7b5a5db8158,0,48),(0xa5876ac3b1ce0442819ec1984,0,51),(0xd52aa5e65e2453c8be67386c,1,18),(0x6bd307d8c06d6dfb9663f6d50,3,16),(0x235cb901e2e647ccec14dd2e30,3,34),(0x3c27fc649fd53adb876cec9f70,3,36),(0x38dad9c1a6ff57576a822902f2,3,46),(0xe2d023bd8e5c6e2c12110eaa,3,49),(0x3b415305c4fa17d9c12607cd4,12,22),(0xb7e903529e7377ce5640a7b94,17,34),(0xce33962bad5079f4f8b618a,17,39),(0x2dc8655786f35125a90e27f0a,17,49),(0x1fef85290a0c569a86f479308,18,29),(0xb88c8578be91f07b606efd9fc,18,35),(0x57217aeb32df6465e8e57c2c,18,36),(0x5452d983e6c8a1467c79518f6,18,48),(0x32c80af1ac8d4c9aae1eb480e,18,52),(0x288c13b13075a7b32e76a2f2,19,39),(0x6e52eb6c747f0ebdbf6a5148e,19,50),(0x23a6e42630442dee3ff455f70,20,35),(0x26952e16593b0b17452a6ec0,20,44),(0xf2d0f50aa0e4da5b6e66138e,20,49),(0xd146f8f1734ae0139fed26844,22,34),(0x24fe151a92b00f951eda8a380,22,47),(0x6ff49b8c79bd1fe6aadfcf75c,22,48),(0x2f7d11ff8c3cc6c5e1d1aa52,22,49),(0x705cf8138551a15ecd8ee2250,24,34),(0x2f81aa144d1a9a8fe715932f8,24,35),(0x3de23d370d3a487c68851396e,24,47),(0x14c1ac7a6e1e9cc8532b44954,24,48),(0x886d6224a1dc9b7e6fe6f05f8,26,34),(0x495973d15ade06ea6406ed4a,26,46),(0x23faabb5f9856882f0f448b78,26,47),(0x74032f1c2fcd658d1c7fec448,26,48),(0x39b5e34edf8abbf2f777c2318,26,49),(0x99758610b23cf820b22bead22,27,47),(0x9e420fdfc256f3eeb98aa4a,27,48),(0xb0e02394a371928b8276271d0,28,36),(0x1aba0a55a456679ebe2ada9b4,29,29),(0xfab7232390458ef20a084b4e4,29,35),(0x182fc0e6150755ef7c98e6004,29,43),(0x353a056d696fec977ce25b998,29,45),(0x7a97723653f016abed58f68e,29,48),(0x27a187831fd4fb991d31ead20,29,51),(0xee46dd438eabc1ecaf8c7459c,31,34),(0x46fdff0715d8e8dfcd273f7e,31,44),(0xa3bd07a9340460aabbdbceff8,32,34),(0x133f6faf8d97e0d8ca0d6df9c,32,36),(0x409ec8358d97dc0d8f7084e18,33,36),(0x42b4c464d86fbce72d86c9a16,33,44),(0x400012fe44b76bc8ca6a13a68,33,49),(0x1152fadd742d553961b8d518,34,38),(0xe3140c1e53a0a13c195e4030,34,39),(0x188f4490e5fb904d5fe58f7e2,34,46),(0x18823bdbe25b3fc40945caa34,34,47),(0x60d93a0af5770061e0116b1d6,34,52),(0x910a3d27866a4e37c35132aa6,35,52),(0x25f499276c9ebe20ddfaeff18,36,44),(0xad06fd5336379a0c380575e1c,36,52),(0x799492853af3405e9bdef065,39,44),(0x4b933f41b74fb494d3d42c17,39,49),(0x1685add7e632d23d1899f38c1,39,50),(0x94fde959bc250607679d8713,39,52),(0x1e87eba49589c3c4d6e582b82,43,44),(0x396eed439857ba288fb693cbe,44,46),(0x913368a169f1f8b3910c74a49,44,47),(0x17c1297c0326f39768e9660b9,44,49),(0x2c5658b7468e10661b88e5944,47,50),(0xa1b47bc80e3fca590cd4fb17f,48,52),(0x205f7a265b5aac3622b14bedd,49,52),(0x1ec046e24fcd09fea4af7e910,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3d3083773b584bfdd766c674,![1,-1,-1,-1,0,-2,-2,4,2,0,-1,1,-3]),(0x4418c7ffb962bb6f4be3a60,![40,22,6,-31,-3,-6,0,3,-30,19,-10,15,11]),(0x11e5cbe9167f20ada8a943fdc,![1,0,-4,-2,-3,2,2,2,2,0,1,-1,-3]),(0x288b8ca48796b9e7572a93c80,![4,1,-2,-1,1,0,0,-3,-1,1,1,1,1]),(0x68e47d0a10952b0c72cfb4c,![28,22,18,13,-34,-19,-19,39,-40,12,18,-17,9])]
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
theorem conclusion : AffineWireTree.Solves t15663 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15663

namespace W113Vega13.C00.N15667
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15667
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15667.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3c387,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13402013202]⟩,⟨2,65207,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,84957,0x1001010121000,[.raw 2 0x1f7777f 21 0x130020304053505300a2404210220021d020e0a0f]⟩,⟨2,0x25338,0x1001010200111,[.raw 2 0x1f77fd5 23 0x135020a320530052f052e0a240220021d021c04160f13]⟩,⟨2,0x26e88,0x1001020111001,[.raw 2 0x1f7f57d 32 0x130020302000608812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,37145,0x1001020111000,[.raw 2 0x1f7f57f 23 0x1300203043c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,11101,0x100102111000,[.raw 2 0x37df57f 8 0x13202012b020204]⟩,⟨2,0x1bc40,0x100101211000,[.raw 2 0x37ddd7f 19 0x13202053505300a240220021d0416020e0a0f]⟩,⟨2,85267,0x1001120111000,[.raw 2 0x1f5f57f 21 0xf300a24021f021d02180214021214030f11012d02]⟩,⟨2,44189,0x110101211000,[.raw 2 0x35ddd7f 23 0xa320530052f052e0a240220021d021c04160f13013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15667.length) := [(16633,0,0),(33531,0,1),(33610,0,2),(33810,0,3),(33458,0,4),(34199,0,5),(33617,0,6),(33931,0,7),(33642,0,8),(33814,0,9),(34436,0,10),(33473,0,11),(33208,0,12),(0x2e194,0,29),(0x28d877,0,36),(0x1b0a5,0,51),(16690,1,1),(33711,1,2),(34081,1,3),(33667,1,4),(33864,1,5),(33620,1,6),(34028,1,7),(33596,1,8),(33566,1,9),(34285,1,10),(33612,1,11),(33379,1,12),(16805,2,2),(33982,2,3),(33608,2,4),(33812,2,5),(33588,2,6),(33903,2,7),(33892,2,8),(33794,2,9),(34036,2,10),(33575,2,11),(33492,2,12),(0x1b8e21,2,51),(16600,3,3),(33576,3,4),(33702,3,5),(34016,3,6),(33525,3,7),(33652,3,8),(33792,3,9),(33238,3,10),(34081,3,11),(34136,3,12),(0x596f6,3,48),(16727,4,4),(34134,4,5),(33708,4,6),(33801,4,7),(33689,4,8),(33879,4,9),(34038,4,10),(33683,4,11),(33420,4,12),(16618,5,5),(33800,5,6),(33568,5,7),(33766,5,8),(33653,5,9),(33131,5,10),(33927,5,11),(34261,5,12),(16798,6,6),(33858,6,7),(33868,6,8),(33763,6,9),(33995,6,10),(33557,6,11),(33483,6,12),(16774,7,7),(33789,7,8),(33797,7,9),(33355,7,10),(33850,7,11),(34103,7,12),(16733,8,8),(33541,8,9),(33788,8,10),(33893,8,11),(33741,8,12),(16775,9,9),(33800,9,10),(33767,9,11),(33747,9,12),(16198,10,10),(34249,10,11),(34840,10,12),(16683,11,11),(33279,11,12),(0x1255cb,11,34),(0x1f2fb9,11,43),(16386,12,12),(0x25520,17,36),(0x231fd,17,47),(0x4327c,17,48),(0x5aa26,17,49),(0x354b0,18,29),(0x564bd,18,36),(88639,18,47),(0xff4d1,18,48),(23878,18,49),(0x67878,21,36),(0xc64cd,22,36),(0x2de25,22,47),(0x110f4d,22,48),(0x13410d,22,52),(0xe786b,24,34),(0xef743,24,36),(50653,24,43),(0x7fd77,24,46),(0x3ec89,24,47),(0x798d8,24,48),(0x1b8bb,24,49),(0x68d70,24,51),(0x5eeab,25,48),(0x4d673,26,48),(0x1ddba,27,36),(0x47181,27,43),(0x71643,28,36),(0x25284,29,29),(0x9465e,29,36),(0xb017e,29,48),(0xd755f,29,52),(0xe39c8,29,53),(600,31,39),(0x27b22,31,43),(55782,31,46),(0x2c0f4,31,51),(46650,32,47),(0x21e75,32,51),(4428,33,33),(0xd8fbb,33,34),(0x83bc3,33,46),(35546,33,48),(0x22311,33,52),(0xc7414,34,34),(0x3747b,34,44),(0xebbe8,34,47),(0x244f66,34,50),(0x57a1e,34,51),(0x183cc2,34,52),(0x3583c,35,52),(4628,36,42),(0x10b684,36,52),(0x132f94,36,53),(33261,42,51),(0x23b9e,43,53),(0x441f6,44,46),(0xb390b,44,51),(0xed52d,45,46),(0xc7d99,45,51),(0x2a37b,46,47),(97350,46,48),(0x3095c9,46,50),(1565,48,49),(0x1c5710,48,52),(0x39aa7,49,49),(0x2ed076,49,52),(0x14943f,49,53),(11562,50,50),(0x9b202,51,53),(0xbe9de,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(918,![12,-17,-25,8,-27,-6,-7,32,8,11,-11,40,-3]),(651,![21,15,9,-16,11,-19,9,-13,0,1,-40,16,34]),(206,![2,31,-19,0,-10,6,-12,-10,40,34,-8,-19,-5]),(128,![19,-14,-12,40,33,-27,-18,6,12,-8,-1,-17,5])]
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
theorem conclusion : AffineWireTree.Solves t15667 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15667

namespace W113Vega13.C00.N15668
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15668
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15668.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x9fd9c30b77eac40,0x1001010102110,[.raw 2 0x1f777d7 8 0x133020135020004]⟩,⟨2,0x178e8c686869468,0x1021010001111,[.raw 2 0x1f77f55 12 0x134020135012c012b022208]⟩,⟨2,0x48771209ccbe6d4,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13402013202]⟩,⟨2,0x8c30ab6b87050e8,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x4970fab38a87b74,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5300a240a22021d04160215020e0a020f11013202]⟩,⟨2,0x56aecd5cdff902c,0x1001010201110,[.raw 2 0x1f77f57 14 0x133020135012c012b022202000a]⟩,⟨2,0xd5dd204657f86bc,0x120101011000,[.raw 2 0x37ddd7f 21 0x1350205300a240a22021d04160215020e0a020f11]⟩,⟨2,0x51b8222f0017f40,0x1001010121000,[.raw 2 0x1f7777f 25 0x1300203040a30052c14240a220a21041d0215040e0a021913]⟩,⟨2,0xa8c586f93934950,0x100102111000,[.raw 2 0x37df57f 8 0x13202012b020204]⟩,⟨2,0x39cae150014250c,0x1001020111001,[.raw 2 0x1f7f57d 32 0x130020302000608812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x277b205af091bac,0x110101012000,[.raw 2 0x35dddff 8 0x135020133020004]⟩,⟨2,0x583a1ceb9f72378,0x110101021011,[.raw 2 0x35ddf75 23 0xa3505310a220221021f021d021902160f110130020204]⟩,⟨2,0x805ae7a59141a0,0x110101020111,[.raw 2 0x35ddfd5 25 0xa30052c14240a220a21041d0215040e0a0219130130020304]⟩,⟨2,0x5a628272eaa0828,0x1001120111001,[.raw 2 0x1f5f57d 27 0x5340a300a240a22021f021d0218021702120a030a000f17012f02]⟩,⟨2,0xe6a1eb8ebaea960,0x1001120111000,[.raw 2 0x1f5f57f 21 0xf300a24021f021d02180214021214030f11012d02]⟩,⟨2,0x4ebf6be86afa094,0x110121000111,[.raw 2 0x35ddfd5 23 0x3c2d012a012946240a210a1f0e1b0a1878110130020304]⟩,⟨2,0x2ec4f301ca91a24,0x110121000110,[.raw 2 0x35ddfd7 32 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a941301300203020006]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15668.length) := [(0x28342ff2d225d7c,0,40),(0x4bccaa09873cd400,0,46),(0x17b87065a918b60,11,22),(0x3e6f4af55f48b4b0,12,26),(0x12068ee18a489000,12,33),(0xf02f787b2578bd8,14,14),(0xbfb70630c8e3a78,14,45),(0x5304d1e2c91e070,14,49),(0x38d268e4f7ae09c,14,51),(0x3384e955f6ffbfac,16,51),(0x25d79b80ef3c7388,16,52),(0x1c78a073a56a56f0,17,44),(0xf4c27a88a4cac74,17,48),(0x1e9cc4962983c52c,17,49),(0x6574affb69b5308,17,51),(0x51f1570f94ecbec0,18,34),(0x14077b4a71a47e08,18,36),(0x16ad7acec8386c80,18,45),(0xe6623107626084,18,46),(0x4e5872f6c8620998,18,48),(0x7f82c4fd41de8cc,18,53),(0x112c3f33abbada10,19,29),(0x7d6597c7a0ae7bc,20,44),(0x4c699075be24c50,22,34),(0x196581e2da55d7c4,22,48),(0x74fe5ee712ff1b0,23,36),(0xeded869d0c019e4,23,48),(0xbc4822d0407b358,24,29),(0x74fe5ee712ff1b0,24,34),(0x5e4d28660174cd78,24,36),(0x2b41c5c213702760,24,48),(0x5de99e4af69d374,24,49),(0xfb88cfc095cc010,24,51),(0x1f2521c0a9656c4,24,53),(0x13c02373f724be88,26,34),(0x5eb1d9098370320,26,46),(0x2a57e7ae159a35ee,26,48),(0x197a21e93700dedc,26,52),(0xab74cad66d17438,27,43),(0xe1eb36c5c72f6c0,28,34),(0x2c231d00642e2478,28,36),(0x4bb439468b90b70,29,29),(0x20cf29043a1e5f30,29,48),(0x30e8aceb81d4c4c4,29,51),(0x675ff06a628fa730,31,34),(0xaae39c8c746bf8,31,42),(0x1313118594f62ed4,31,46),(0x4f3997beee2ba84,31,53),(0x3d9083958205f050,32,34),(0x3b77e9e82c76c760,32,36),(0x13b53552fc149acc,32,53),(0x31f3f7e86f39b078,33,36),(0x156d92257fe17814,33,46),(0x95b7eabdb27410,33,49),(0x1756315e3caff58,34,38),(0x1636c907c6a648,34,39),(0xc8cacdd43d0744,34,40),(0x2ef98f5b54339a8,36,38),(0x27250d2238951c,36,40),(0x176d166bbc5f9f0,36,42),(0x2274a4cddc30a12,39,44),(0x2a382c1c0dac0af,39,48),(0x54d1e61b454e9ae,40,53),(0x11bc0f045bfd32,42,42),(0x44641b7c16489a8,42,43),(0x2de33536799c1292,44,46),(0x29dc85e39aad58ea,44,51),(0x88250787d12609e,45,52),(0xfd152561afdfc52,46,50),(0x2065a404e6fd038a,47,51),(0xda70518dbff40fd,48,51),(0x3da73de1451b96f0,48,52),(0x19997de0eeb5261a,49,49),(0x5e7c6e1e0d7d33a8,49,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t15668 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15668

namespace W113Vega13.C00.N15670
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15670
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15670.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x30eb94f0c04a4a68,0x1001010101120,[.raw 2 0x1f7775f 23 0x1330205350534053205300a2b0a240a220621041d1413]⟩,⟨2,0x169a905663b4323c,0x1001010121100,[.raw 2 0x1f7775f 27 0x130020302020605350534053205300a2b0a240a220621041d1413]⟩,⟨2,0x127162f59904cae8,0x110101010021,[.raw 2 0x35dddfd 23 0x5350534053205300a2b0a240a220621041d1413013302]⟩,⟨2,0xb03fd7aff6cc3f8,0x1011010201110,[.raw 2 0x1d77f57 25 0xf330530052f052e0420021d08160414020d1e130134020004]⟩,⟨2,0x24f25c4436bf12e,0x1211010001111,[.raw 2 0x1d77f55 10 0x1350209020306013402]⟩,⟨2,0x102b61b3897cd4d4,0x1001120111000,[.raw 2 0x1f5f57f 21 0xf300a24021f021d02180214021214030f11012d02]⟩,⟨2,0xae7b38976787828,0x110101020011,[.raw 2 0x35ddff5 27 0x5350534053205300a2b0a240a220621041d141301300203020206]⟩,⟨2,0xf9ce5c7e0baee08,0x110101021011,[.raw 2 0x35ddf75 25 0x5350a320530052b0a240421041d021614030f130130020204]⟩,⟨2,0x1d6b0ef2100a8e8c,0x100101211000,[.raw 2 0x37ddd7f 17 0x1320205350a22021d0218021604150f0d]⟩,⟨2,0x1c1ffb71b3adbe28,0x110021000111,[.raw 2 0x35fdfd5 21 0x12d020f300a24021f021d02180214021214030f11]⟩,⟨2,0x1f90e238ecc3f02,0x1210010001111,[.raw 2 0x1df7f55 10 0x1350203040134020904]⟩,⟨2,0x9fbf23749f4a52e,0x201101110000,[.raw 2 0x3f5d5ff 10 0x1340209040135020304]⟩,⟨2,0xca4b32167bbbd12,0x100101210000,[.raw 2 0x37dddff 22 0x13402012a01290128012701261421141a461601af11]⟩,⟨2,0x6060128369e5136,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xb7b29ca535a8ffc,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x460fc7cf0574a94,0x110021000110,[.raw 2 0x35fdfd7 23 0x12f0205300524011f011d011801160112050305000513]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15670.length) := [(0x1cf9fa982739a8ac,0,13),(0x15670ed6a2a38474,0,26),(0x72e7a3952a8f65c,0,40),(0x96bd81bf791e9ce0,3,18),(0x841ed63dde5f43e,9,42),(0x14ea6db22e3d230c,12,29),(0x11067d2a803df3cd8,12,33),(0x72dc261699d32c8,14,14),(0x250334ce6f71bd4,14,31),(0x234edfa63c403c4,14,47),(0x56209c3ed9710554,14,48),(0x5943cade45b08dc2,14,49),(0x4bcfd7c3092f6d08,14,51),(0x4422dabcefae2f3e,14,52),(0x4967e5c1b8aa39a6,14,53),(0x278e668a1cd0f44,15,24),(0x973c3101d0f112c,16,22),(0x19dfeec36a9da38,17,49),(0xa6766522ab1042a8,17,52),(0xb0b745ef48892de,17,53),(0x6e80b4fb092fa0,18,18),(0x9cfbb8cfce763be,18,46),(0x983704e9b93fe86a,18,48),(0x73c85ce5e7e6b98,20,20),(0x2e959ddbc4c22c,20,24),(0x6bb568c54d6c470,20,32),(0x9ff8ddc537c5058,20,36),(0x12303ee174c98638,20,46),(0x136212bf2496a1ac,22,22),(0x237611429d7a4ec0,22,24),(0x5d8a83ba33ac3330,22,34),(0x942f05d25f7ad2e4,22,36),(0x5cf06327e3da57e4,22,48),(0x1a4a7024403f7fc6,22,51),(0x1dad9a9336f998d4,23,53),(0x32737efb65534c8,24,24),(0xd62ef80616703b8,24,26),(0xa77bb35b77e0728,24,33),(0x137d9f4a0520de720,24,36),(0x729b2d69f4a188,24,41),(0x237ad35c253e6ca8,24,46),(0xd3b90fdd8a7119a2,24,48),(0x7de7095b63661d4,24,53),(0xc613d7fb11546,26,53),(0x88f7fb955144e40,27,32),(0x1766078ea656c2,27,39),(0xb175385b361d1b4,27,47),(0x235c4bc1b8041e5c,27,48),(0x3c4841cdc2826f1c,29,29),(0xd7419cf114b65178,29,36),(0xf82cae9ae14baa,29,42),(0x3ff86bafbc7e41e4,29,43),(0x60b53394d2e474a,29,46),(0x6301160575cb529c,29,48),(0x3596eb5ec1ef1df2,29,52),(0x1df4d09af0037af0,31,32),(0x16827fca1741148,31,38),(0x663ffba0cab292,31,39),(0xaf8aa43b1194be,31,40),(0x18aa24b9df54d6c2,31,46),(0x1aac5e56e0cb23b4,31,53),(0x1de6874e73a80e06,33,46),(0x21fe4e4ca2feaeb8,33,48),(0x1c4888623cfe33ce,33,49),(0x575d0f348b7a5408,33,53),(0x5293d2619f7cff38,36,46),(0x168e82f4770cfba,38,53),(0x61b1242c96bdf70,42,43),(0x4a320270096ffe12,43,43),(0x5614cfc638c7addd,43,48),(0x1550a3425fd840a,46,46),(0x1550a3425fd840a,46,49),(0x271248ebcea66a17,46,53),(0x4a320270096ffe12,51,53)]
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
theorem conclusion : AffineWireTree.Solves t15670 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15670

namespace W113Vega13.C00.N15672
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15672.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xc3ff6c3d72fda2e,0x1001020111000,[.raw 2 0x1f7f57f 23 0x1300203043c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x28ea57173a7c83e,0x1001010121000,[.raw 2 0x1f7777f 25 0x1300203040a30052c14240a220a21041d0215040e0a021913]⟩,⟨2,0x62a31307792ba4a,0x1001010120000,[.raw 2 0x1f777ff 20 0x13002012a01290128012701265a21141a01af0f]⟩,⟨2,0xa72a9acb6b1e95a,0x1001102110000,[.raw 2 0x1f5f5ff 12 0x1360134012b06012d020304]⟩,⟨2,0x14a985887bee902,0x1001020111001,[.raw 2 0x1f7f57d 32 0x130020302000608812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0xa889801ecfdca72,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020c04012d02]⟩,⟨2,0x621edcb04ef862c,0x1001010201110,[.raw 2 0x1f77f57 10 0x133020134020a020006]⟩,⟨2,0x3303ac3a430862,0x1102111000,[.raw 2 0x3f5f57f 8 0x13502012d020c04]⟩,⟨2,0x56f4b4bed9f5ff4,0x110101210001,[.raw 2 0x35dddfd 10 0x134020a020006013302]⟩,⟨2,0x53b37cf8201a092,0x100101210000,[.raw 2 0x37dddff 22 0x13402012a01290128012701261421141a461601af11]⟩,⟨2,0x43bd7cc97f5f676,0x100101211000,[.raw 2 0x37ddd7f 21 0x1320205300a240a22021d04160215020e0a020f11]⟩,⟨2,0x11ac8d91a96d8ec,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013002]⟩,⟨2,0x1d8b551ba565e30,0x1011010200110,[.raw 2 0x1d77fd7 14 0x136012f012b0222080132020004]⟩,⟨2,0x86fc63a500c4c48,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5300a240a22021d04160215020e0a020f11013202]⟩,⟨2,0x3438b899dc0230,0x110121000111,[.raw 2 0x35ddfd5 23 0x3c2d012a012946240a210a1f0e1b0a1878110130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15672.length) := [(0x1d0a123469513408,0,22),(0x965e2b7eb310e58,0,40),(0x1bce5d01286497ac,12,26),(0x25e951f3e43e3f4,13,29),(0x3e3eeb2311079dc,14,14),(0x950dcbcb5ae0434,14,22),(0x8053b3c20f10bfc,14,29),(0x30f467806f54890,14,43),(0x697c13963503e52,14,49),(0x9be954068f8626c,14,51),(0x30f467806f54890,15,46),(0x43339f9e4323300,16,29),(0x8f698782ab9a282,16,51),(0x196e19f92b310392,16,54),(0xe307e80352d3ec,18,32),(0x19ba50c53eadc582,18,46),(0x3e5f34443aebf46,18,47),(0x2ed73198117c5994,18,52),(0x8e6646b138f03c8,19,29),(0x8bd7468d5f28f0,19,46),(0x14786c9f8af0456a,19,48),(0x155778effcd15296,19,54),(0x15e099ae629ae354,20,36),(0x329f1bde02083b8,20,48),(0xa5892470621a88a,20,52),(0x353df2cc58e3238,21,29),(0x13cc8b2f599ae5d0,22,22),(0x19b5bd1e7ceea8,22,24),(0x20b421f633803720,22,29),(0x85539c9f89535e28,22,36),(0x9173840361f2218,22,48),(0x13fe8c6864ccdae2,22,54),(0x1855292dcee3a444,24,34),(0x60dc835bea1822,24,46),(0xb15113ca01eb78,24,49),(0xefa8f8c027aead2,25,48),(0x21cda1efdbf00dbe,25,54),(0x1d95cd94b4817e4,26,34),(0x695fd54884f3bfe,26,46),(0x32c791d2e270477a,26,48),(0x7f15c1daf46a330,26,49),(0x32da973487884fe,27,43),(0x93ed58920d5a31a,27,47),(0x38cdd47ca9e73b4a,27,52),(0x1304123a9b370e84,28,48),(0x259cc07ddc4d594,29,29),(0x389f7e8f393b0f8,29,33),(0x4ee5e391c25818a,29,43),(0x239b39040f618126,29,45),(0x2354d32cc56db0e,29,46),(0xc4797b62a4073ac,31,31),(0x1d1d7726cb6f9a84,32,36),(0x18720fb019619d84,32,46),(0xd88015ffbd59994,33,34),(0x9165a01f039057e,33,48),(0x2a9cb150230e3102,33,54),(0x15d99af5b7b4794,34,40),(0xa989e894e473a09c,35,54),(0x4c3d5a09d00fc4a,36,39),(0x2cf097b21ade81b4,36,53),(0x5eedfac2ee0d533,39,48),(0x2f74ec555f5c7ca,40,48),(0xd3e60d5041888,41,48),(0x3054740bbd4e13,42,43),(0x5567c1c734b178b,43,47),(0x6f49169115b25,46,46),(0x1af7880cb99c8ed8,46,48),(0x10bd9dc8c7a98f39,46,50),(0xa347c20333aacab,46,54),(0x1fdf574339fd5bd3,49,49),(0x45dde7fb064403b,49,51),(0x5edc4049c93b0e,49,54),(0x2588f51fb3b16a86,51,51),(0xaa3547db6e1f9ac,54,54)]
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
theorem conclusion : AffineWireTree.Solves t15672 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15672

namespace W113Vega13.C00.N15673
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15673
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15673.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x11f390b36472,0x1001010101120,[.raw 2 0x1f7775f 23 0x13302053605340530052b0a240a220621041d0a0c1413]⟩,⟨2,0x54dd57816b2,0x1001010121100,[.raw 2 0x1f7775f 27 0x1300203020206053605340530052b0a240a220621041d0a0c1413]⟩,⟨2,0x11be9dda008a,0x1001120111000,[.raw 2 0x1f5f57f 21 0xf300a24021f021d02180214021214030f11012d02]⟩,⟨2,0x7f093730174,0x1001102111000,[.raw 2 0x1f5f57f 8 0x135020c04012d02]⟩,⟨2,0x1121b59924c4,0x110101010021,[.raw 2 0x35dddfd 23 0x53605340530052b0a240a220621041d0a0c1413013302]⟩,⟨2,0x2494a65d868,0x100101210001,[.raw 2 0x37dddfd 25 0x1340200040f330530052f052e0420021d08160414020d1e13]⟩,⟨2,0x722d27d13a8,0x100101210000,[.raw 2 0x37dddff 22 0x13402012a01290128012701261421141a461601af11]⟩,⟨2,0x382ae0f43e8,0x100101211000,[.raw 2 0x37ddd7f 21 0x1320205300a240a22021d04160215020e0a020f11]⟩,⟨2,0xc536be69424,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x2bede24481c,0x1011010201110,[.raw 2 0x1d77f57 25 0xf330530052f052e0420021d08160414020d1e130134020004]⟩,⟨2,0x21fad18f2c4,0x1011010201111,[.raw 2 0x1d77f55 22 0x12a01290128012701261421141a461601af11013402]⟩,⟨2,0x696d90e5340,0x110101020011,[.raw 2 0x35ddff5 27 0x53605340530052b0a240a220621041d0a0c141301300203020206]⟩,⟨2,0x43c37cf43da,0x1000120111100,[.raw 2 0x1fdf55f 14 0x130022402030202080136020904]⟩,⟨2,0x1a0e94dc27a,0x1011012001111,[.raw 2 0x1d77f55 10 0x12b0203020206013402]⟩,⟨2,0x353c29dc64,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5300a240a22021d04160215020e0a020f11013202]⟩,⟨2,0x491c2e24d14,0x110021000011,[.raw 2 0x35fdff5 22 0x13602012a01290128012701261421141a461801af11]⟩,⟨2,0x1929e244b3a,0x111021000011,[.raw 2 0x357dff5 14 0x136020904013002240203020208]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15673.length) := [(0xcd99b84644,0,13),(0x429903b705a0,0,26),(0x3667a97ce1a0,0,29),(0x1a5f73027708,0,31),(0x2dbe36372798,0,33),(0x2cd93f57612,0,40),(0x6b75f91a97a,0,46),(0x1fdc01d3d34c,3,18),(0x124038cde0a8,3,34),(0x9f95e47700,3,40),(0x2118f68cb0a56,9,52),(0x7dc735d37d70,12,26),(0x2401b398a318,12,29),(0x3e381b973cf4,12,33),(0x3958557fc218,12,49),(0x29b49fc9b3fa,12,51),(0x12cd169879fc,14,14),(0x7dd16b57822,14,43),(0x29f05cc06e50,14,48),(0xbb35fbb13f4,14,49),(0x161e6ebc956,14,54),(0x3253c489674,16,22),(0x1a151118e8,17,36),(0x72702bc2020,17,51),(0x475292954e4,18,18),(0x5ccd8492a1c,18,33),(0x2dfcef13e86c,18,35),(0x117352a49166,18,46),(0x624d7ffba462,18,48),(0x11ce245a6500,18,50),(0x7da6919aa88,20,22),(0x6c5edaa1f2,20,42),(0x7dd16b57822,20,53),(0x108d25692bb8,22,22),(0x1ad35d3c08d0,22,24),(0x679e612bf2,22,40),(0x28b884872728,22,48),(0x19f760b6d2b4,22,54),(0x1db604f001cc,24,33),(0xbf327d2df630,24,36),(0xb4726ebda02,24,46),(0x92d78c56a18e,24,48),(0xb3ce3461e0c,24,54),(0x9457b747b0,26,46),(0x68440b33c68,27,48),(0x9246910109e,27,54),(0x10cae64236d4,28,36),(0x7d6b81b45e,28,46),(0x1be587d96028,29,29),(0x90e079ba3980,29,36),(0x52d88ac0c96,29,46),(0x5acc69ce31ba,29,48),(0xdf8c112c10,29,49),(0xfba2d6af044,31,34),(0x8403b2ed34,31,40),(0x998beac0f84,31,46),(0x41102a6943a,31,48),(0x6b7c2acda444,32,36),(0xd14460c9ab0,33,46),(0x6ff0689769e,33,49),(0x2751718b58aa,34,46),(0x2751718b58aa,34,51),(0x1e1b365848e,36,38),(0x78651d867cfc,36,46),(0x2ac680e7623,48,51),(0x394e85f04d,49,49)]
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
theorem conclusion : AffineWireTree.Solves t15673 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15673

namespace W113Vega13.C00.N15676
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15676
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15676.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0xc9adfc0,0x120101010001,[.raw 2 0x37dddfd 19 0x1330205350530052f0616021402110a010f0f]⟩,⟨2,0x63b01fc,0x100102111000,[.raw 2 0x37df57f 8 0x13202012b020204]⟩,⟨2,0x5c29458,0x100101211000,[.raw 2 0x37ddd7f 21 0x1320205300a240a22021d04160215020e0a020f11]⟩,⟨2,0x3580b70,0x1001020111000,[.raw 2 0x1f7f57f 23 0x1300203043c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1414fbc,0x1001010121100,[.raw 2 0x1f7775f 29 0x1300203020206053305310530052f052b14240a230a220421061d1915]⟩,⟨2,0x60618e4,0x1021010101110,[.raw 2 0x1f77757 19 0x5350530052f0616021402110a010f0f013302]⟩,⟨2,0x70165f8,0x1011010200111,[.raw 2 0x1d77fd5 21 0x5300a240a22021d04160215020e0a020f11013202]⟩,⟨2,0x73a10d4,0x110101020011,[.raw 2 0x35ddff5 29 0x53305310530052f052b14240a230a220421061d191501300203020206]⟩,⟨2,0x450893c,0x110121000111,[.raw 2 0x35ddfd5 23 0x3c2d012a012946240a210a1f0e1b0a1878110130020304]⟩,⟨2,0x6ffa578,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0xd523d88,0x1001120111000,[.raw 2 0x1f5f57f 23 0x5350a3405331930041f04180216061404121913012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15676.length) := [(0x6b79a70,0,14),(0x7f415558,0,22),(0x4b8969bc,0,46),(0x1209b31a8,0,48),(0x5be01d38,2,11),(0x69d0bd30,2,12),(0x1777fbc0,2,34),(0x5b20d220,2,36),(0x1ef6ac20,2,46),(0x1ef6ac20,2,49),(0x1f324a7a8,3,34),(0x44a0b254,3,51),(0x63912518,9,36),(0x2bba7680,12,26),(0x141a61cc,14,14),(0xbe04878,14,22),(0x6db1568,14,36),(0x4f4448,14,42),(0xa94dfb8,14,48),(0x1cf05e8,14,49),(0x270b2064,14,52),(0x3d275e0,17,24),(0x6b13f40,17,34),(0xb8a47a0,18,35),(0x16e34e80,18,47),(0x21df43d4,18,48),(0x2ad0a168,18,50),(0x18579f20,18,52),(0x39a92e8,18,53),(0x53870e0,19,29),(0x311ffbc,20,20),(0x1549c40,20,42),(0x6b13f40,21,36),(0x2c73ea8,22,31),(0x254ea820,22,34),(0x2cd35cf8,22,36),(0xf4eb470,22,43),(0x18c1e504,22,48),(0x1b1c3a20,22,51),(0x2ee4ab74,22,52),(0x33141b8,24,24),(0x6b13f40,24,34),(0x278d8d90,24,36),(0x82b81a0,24,44),(0xdaa95f8,24,46),(0x3398ec24,24,48),(0x165a371c,24,49),(0xc0d6b14,24,52),(0x8ca500,27,47),(0xae7b8dc,27,48),(0x129e2994,27,50),(0x88c7ebc,29,29),(0x32fd3b30,29,36),(0x3589fa0,29,43),(0x9b11044,29,44),(0x2e690a18,29,48),(0x8a48cec,29,52),(0x34dbf74,31,31),(0x6b13f40,31,34),(0x141d1a14,31,53),(0x2ebb0a70,32,36),(0xd627e80,33,34),(0x4e48a2bc,36,47),(0x4723ef14,36,53),(0x17295be6,46,52),(0x2332bb2b,49,49),(0x2607c5e9,51,51),(0x4dcae23c,51,52),(0xfcf4018,51,53),(0x1040c79c,52,52),(0x4564aa6,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15676 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15676

namespace W113Vega13.C00.N15677
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15677
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15677.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x539f6ba78,0x110101020001,[.raw 2 0x35ddffd 21 0x133020a30052f0221041a021402110a030a010f11]⟩,⟨2,0x2ded76160,0x110101020011,[.raw 2 0x35ddff5 29 0x53305310530052f052b14240a230a220421061d191501300203020206]⟩,⟨2,0x1a2b7aea0,0x100102111000,[.raw 2 0x37df57f 8 0x13202012b020204]⟩,⟨2,0xa1d4dbc8,0x100101211000,[.raw 2 0x37ddd7f 27 0x132020f350a330a3002210220021d0616021502140210020e1917]⟩,⟨2,0x21f257ff8,0x1001020111000,[.raw 2 0x1f7f57f 23 0x1300203043c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x3e66ec2d0,0x1011010200111,[.raw 2 0x1d77fd5 27 0xf350a330a3002210220021d0616021502140210020e1917013202]⟩,⟨2,0x362d0c748,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x10cad1560,0x1001120111001,[.raw 2 0x1f5f57d 23 0x53405330f300a24041f021d0418061604120f13012f02]⟩,⟨2,0x2dc8138b0,0x1001120111000,[.raw 2 0x1f5f57f 21 0x53405330f30021f0218041402120a030f11012d02]⟩,⟨2,0x12fbec00,0x100101021011,[.raw 2 0x37ddf75 21 0x1340205330f300221022002160214020e0a020a11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15677.length) := [(0x477e954208,0,48),(0x14288e9040,2,46),(0xa99feb250,3,16),(0x3261116a0,3,18),(0x4016ada4c0,3,34),(0x493fc49040,3,36),(0x64563e5a98,3,48),(0x6863d53a10,3,51),(0x4ad8208208,3,52),(0x9e4bf20,9,39),(0x58100503f8,9,48),(0x699a0d140,14,14),(0xbc8e94820,14,22),(0x318061f0,14,33),(0x2ed0c02c0,14,47),(0x865876230,14,48),(0x1a37288d8,14,49),(0x1122f3548e,14,52),(0x24de2eb0a,14,53),(0x4bd8b430,16,22),(0x121bc3c08,16,51),(0xb4c06ef9e,17,52),(0x326325cca,17,53),(0x767cdc418,18,47),(0x7ef8554e8,18,48),(0xb469d2938,18,50),(0x5bb893e0,20,29),(0xde2cadc90,20,50),(0xba1353de0,20,53),(0x91b196a90,22,22),(0x3e0c4efe0,22,31),(0x3366b7b8a0,22,36),(0xbd9dc278,22,43),(0x43f825760,22,48),(0x5c8550e38,22,51),(0x11916dc4a8,22,52),(0xf2cb5620,24,24),(0x1dc16920,24,39),(0x1dd5f9482,24,46),(0x7ef8554e8,24,48),(0x105ffba206,24,49),(0x23e62e1bc,24,53),(0xb1f37f3a,26,52),(0x34f7705e,26,53),(0x50b14fa8,27,39),(0x16987fe0,27,47),(0x1ceb19160,29,29),(0x3cd0e4c0,29,31),(0x15c3d51ff0,29,34),(0x1b1a01ba00,29,36),(0xae1ea8ff8,29,43),(0x8557a0d52,29,52),(0x17e68b526,29,53),(0x10919f2a8,31,47),(0x5bee790,31,48),(0xb7dcf20,32,36),(0x3e1a9ea18,33,46),(0x12538839b0,33,53),(0x41525765a0,34,51),(0x423a3eda60,36,47),(0x237d8248e4,43,51),(0x27cd508b7,46,49),(0xe847cc3a0,46,51),(0x2b0ba93c66,46,53),(0x14e0144363,48,52),(0x4cc361c361,48,53),(0xd376f4331,49,49),(0x139fbefc50,51,51),(0x22abc0cbdc,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6e0681000,![4,3,-1,1,-1,0,1,-1,-3,1,-1,1,-1])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t15677 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15677

namespace W113Vega13.C00.N15680
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15680
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15680.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x3dc5583687b40,0x1021010101110,[.raw 2 0x1f77757 19 0x5350530052f0616021402110a010f0f013302]⟩,⟨2,0x30e9aa2235106,0x120101010001,[.raw 2 0x37dddfd 19 0x1330205350530052f0616021402110a010f0f]⟩,⟨2,0x8493f211cc94,0x120101011001,[.raw 2 0x37ddd7d 10 0x1350200040134020104]⟩,⟨2,0x2a49bd219519e,0x100102111000,[.raw 2 0x37df57f 8 0x13202012b020204]⟩,⟨2,0x5124c93b4a09a,0x100101211000,[.raw 2 0x37ddd7f 19 0x132020a34052d0a24021d021a041602130f0f]⟩,⟨2,0x3674119c66e9c,0x1001010121100,[.raw 2 0x1f7775f 29 0x1300203020206053305310530052f052b14240a230a220421061d1915]⟩,⟨2,0x16da2464b9c20,0x1011010200111,[.raw 2 0x1d77fd5 19 0xa34052d0a24021d021a041602130f0f013202]⟩,⟨2,0xf90c288c140e,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0xb05e1666a6a,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013002]⟩,⟨2,0x59411c990f3a2,0x110121000111,[.raw 2 0x35ddfd5 23 0x3c2d012a012946240a210a1f0e1b0a1878110130020304]⟩,⟨2,0x338e42d2c6c6a,0x110101020011,[.raw 2 0x35ddff5 29 0x53305310530052f052b14240a230a220421061d191501300203020206]⟩,⟨2,0xb772fc8ffe72,0x1001010121110,[.raw 2 0x1f77757 19 0x5350530052f061a021402110a010f0f013302]⟩,⟨2,0xd64f6d00e8d8,0x1001120111000,[.raw 2 0x1f5f57f 21 0xf300a24021f021d02180214021214030f11012d02]⟩,⟨2,0x27433775abde4,0x1001120111001,[.raw 2 0x1f5f57d 23 0x5300524011f011d011801160112050305000513012f02]⟩,⟨2,0x10ad4976e98e0,0x1021010101100,[.raw 2 0x1f7775f 27 0x134020304053305310530052f052b14240a230a220421061d1915]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15680.length) := [(0x687d4814ac77ee,0,48),(0x1dd64cd3717064,0,51),(0x1313df7552226a,0,53),(0x176050c55b7baa,2,48),(0x55b26ede5ab518,2,54),(0xb362812bae84,3,18),(0x7a5be359fc68f0,3,34),(0x3e5b1489085b74,3,51),(0x5adde5170e57ba,3,54),(0x270f319dde17e6,9,49),(0x165eedecd53154,14,49),(0x291b55f5600b0,17,24),(0xe82dff6f2ee98,17,34),(0xd4b08ecf0f738,17,36),(0x56e3a78c643c,17,39),(0x6c41be5f92100,17,44),(0x17c8374ee53ac,17,47),(0x1553077522530,17,49),(0x4060560018000,17,50),(0x1c05c5271823c,18,26),(0x2a0d8c6221a7c,18,29),(0x3319c077894c0,18,31),(0x588152392e22e,18,47),(0x97561df118c16,18,48),(0xa9de92b14ab06,18,50),(0x3803518d12970,18,53),(0xf0ec061ad68,19,29),(0x39983208de6a0,19,43),(0xdb48522420f4,20,36),(0x203a0b54f774,20,39),(0x5a2bc479ab74,20,42),(0x1bd3faed62a5c,20,52),(0x1cd374bb5418,21,36),(0x3cf1df340f694,22,22),(0x73583df243994,22,34),(0x146ced7bf14570,22,36),(0x128fab4bd53002,22,48),(0x749e8f154828,22,49),(0xd2aeb5973e2,22,54),(0x2b2f9b906909c,24,24),(0x1cd374bb5418,24,34),(0x128ef3fc4f8f58,24,36),(0x1121602a5819b8,24,48),(0x45a75912605ec,24,50),(0x4702b17fb6d8,24,53),(0x450c00ddea770,26,49),(0x39983208de6a0,26,54),(0x500bbe1ec172,27,39),(0x155dff2cfee6,27,42),(0xdab6e33dc848a,27,47),(0x329147de97696,27,48),(0xdbea27563a46e,27,52),(0x4829495c74060,29,29),(0xe69ba5daa0c,29,43),(0x2d00b1a13f342,29,48),(0x3769cbd45b5c2,29,49),(0x5b84d2f5d9ef6,29,51),(0x94e6bca594bd2,31,50),(0x830113ba082ee,31,51),(0x3a7ecdaeb90ac,31,54),(0x3c45bd35d9a34,32,36),(0x76cad2a927570,33,34),(0x299b372db48e5c,33,36),(0x1e0218ab38dcc,33,48),(0x104b4f01d482c,33,53),(0x508182745d8cc,35,49),(0x1c0e74c3817ce,36,39),(0x42b5193f320d70,36,53),(0x83692ff5e9806,44,49),(0x1d4c2cda4b607,49,52),(0xf136df44926d9,50,53)]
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
theorem conclusion : AffineWireTree.Solves t15680 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15680

namespace W113Vega13.C00.N15681
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15681
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15681.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1522a5965ba7c,0x1001102111000,[.raw 2 0x1f5f57f 12 0x13601340131020308012d02]⟩,⟨2,0x514688bf53ee,0x120101011001,[.raw 2 0x37ddd7d 10 0x1330203040134020104]⟩,⟨2,0x1b80be3ca4b7c,0x1001120111000,[.raw 2 0x1f5f57f 21 0xf300a24021f021d02180214021214030f11012d02]⟩,⟨2,0x138ef814400e6,0x120101010001,[.raw 2 0x37dddfd 19 0x1330205350530052f0616021402110a010f0f]⟩,⟨2,0x6d1b1aabd3b0,0x1001020111000,[.raw 2 0x1f7f57f 23 0x1300203043c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x78eb8d282f08,0x1001010121110,[.raw 2 0x1f77757 19 0x5350530052f061a021402110a010f0f013302]⟩,⟨2,0x16a76e28daa5c,0x110101020011,[.raw 2 0x35ddff5 29 0x53305310530052f052b14240a230a220421061d191501300203020206]⟩,⟨2,0xab6650c0f744,0x100101211000,[.raw 2 0x37ddd7f 19 0x132020a34052d0a24021d021a041602130f0f]⟩,⟨2,0x62ff84654bbe,0x100101211001,[.raw 2 0x37ddd7d 10 0x1320200040134020104]⟩,⟨2,0xd98cca9c3a4a,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0x1ca0983c5d9a,0x1021010101110,[.raw 2 0x1f77757 19 0x5350530052f0616021402110a010f0f013302]⟩,⟨2,0xcc161413c660,0x110121000111,[.raw 2 0x35ddfd5 23 0x3c2d012a012946240a210a1f0e1b0a1878110130020304]⟩,⟨2,0x232f86235040,0x1011010200110,[.raw 2 0x1d77fd7 10 0x1340201040132020004]⟩,⟨2,0xa3a64e32fc1e,0x1011010200111,[.raw 2 0x1d77fd5 19 0xa34052d0a24021d021a041602130f0f013202]⟩,⟨2,0x78eb8d282f08,0x1021010101100,[.raw 2 0x1f7775f 27 0x134020304053305310530052f052b14240a230a220421061d1915]⟩,⟨2,0x349e14b2db94,0x110012000111,[.raw 2 0x35f7fd5 12 0x12d02013601340131020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15681.length) := [(0x637bff40bcc4,0,40),(0x1c6198575ce460,0,48),(0xf56f055634fec,0,51),(0x680f139c0a9c,2,16),(0x21846b336eb3c6,3,51),(0x17fcac7d615b0,11,17),(0x314b5930bb87c,12,17),(0x37a75001a8ce8,12,26),(0xac02b68f12b4,14,14),(0x68d2bc2a8b74,14,19),(0x134c9733f3b38,14,22),(0x1e26e7ccd138c,14,49),(0x645a8471c074,16,17),(0x61403b27b260,16,22),(0x141bba3780de2,17,49),(0x141932fdeb60,18,26),(0x544f803a28a24,18,35),(0x15ce06933eef4,18,47),(0x3a80ffedfc2a8,18,48),(0x175cbd7e1d10,18,49),(0x642d18a9e608e,18,50),(0x13fce3536b2c4,19,29),(0x424fa97d3be58,20,34),(0x9c27db9cadfc,20,36),(0xda9d848d892,20,39),(0x10d4bdd7679ce,20,50),(0x2127d4be9df2c,20,54),(0x24e3ccca63ac0,22,22),(0xffb65b2118cc,22,31),(0x4eb5bc713b998,22,34),(0x7bc5f4e194058,22,36),(0x661549d500556,22,48),(0x3e7f12239e28a,22,49),(0xb47f1cb790ac,24,24),(0x3758f5e0ed7f4,24,34),(0x2173bf4067db0,24,36),(0x2c42a841cb5e0,24,44),(0x170f7c4ee1b9a,24,46),(0x66c3a82fc7888,24,48),(0x1fcdb565ca0a0,24,49),(0x1330793d175a8,24,50),(0x40aa08a2e99ea,26,49),(0x29a59fac51e94,27,34),(0x56abd28a13920,27,47),(0x935a6bd40a2c,27,48),(0x231ac8158a48,29,29),(0x19b6dfe23ee58,29,35),(0x2e91895552,29,42),(0x2543aa172ca22,29,43),(0x438067db45ea,29,47),(0x2de3026f2d4c4,29,48),(0x3027eb5f4f982,29,50),(0x3ae7e11eb172a,29,51),(0xb3ba0af73122,29,54),(0x8638494b20,31,31),(0xdb356349b960,31,34),(0x261a243888c9c,31,36),(0xf84b3d4f4490,32,36),(0x6296b261770f8,33,34),(0x5c972b949c2a8,33,36),(0x489f260dce5c,33,49),(0x18a5ac985dc3e,33,53),(0x86621e9fc69ca,34,53),(0xc5811ed56906,36,39),(0x1641b8c81b778,36,50),(0x20b1e54994d562,36,53),(0x8a5e66b251be2,36,54),(0x1b63ab7a1f2da,46,49),(0x27cd63d5c420b,49,53),(0x43310f4fe34e5,52,54)]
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
theorem conclusion : AffineWireTree.Solves t15681 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15681

namespace W113Vega13.C00.N15682
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15682.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x4a80289555a72,0x1021010100110,[.raw 2 0x1f777d7 10 0x1340201040133020304]⟩,⟨2,0x6cea73db3d328,0x1001010121110,[.raw 2 0x1f77757 21 0xa30052f0221041a021402110a030a010f11013302]⟩,⟨2,0x1a114200b5c2ec,0x120101010001,[.raw 2 0x37dddfd 10 0x1330201340203020106]⟩,⟨2,0x3b7c7782254ac,0x120101011001,[.raw 2 0x37ddd7d 10 0x1330203040134020104]⟩,⟨2,0xeb58315c1479a,0x1001020111000,[.raw 2 0x1f7f57f 23 0x1300203043c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xb73bef3d444c4,0x1011012000111,[.raw 2 0x1d77fd5 8 0x12b020204013202]⟩,⟨2,0xe94385a3ad3da,0x1011010200111,[.raw 2 0x1d77fd5 25 0x23351e340533053001290c21021d0e16021502104615013202]⟩,⟨2,0xdae9d63505c96,0x100102111000,[.raw 2 0x37df57f 8 0x13202012b020204]⟩,⟨2,0x919f6a5defe54,0x110101020011,[.raw 2 0x35ddff5 29 0x53305310530052f052b14240a230a220421061d191501300203020206]⟩,⟨2,0x11645ba266324e,0x1001120111000,[.raw 2 0x1f5f57f 21 0xf300a24021f021d02180214021214030f11012d02]⟩,⟨2,0x1cb61736554a4,0x110121000111,[.raw 2 0x35ddfd5 23 0x3c2d012a012946240a210a1f0e1b0a1878110130020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15682.length) := [(0x88bb5723fa4240,0,22),(0x560c937c0dce16,0,48),(0x9c0e2210859e2c,3,16),(0xa0fa4b3321970,3,40),(0x20d5549f501c4,11,18),(0x3edef8c076db4,11,22),(0x10baac6c7c5c70,13,51),(0xb7c5fbd66d060,13,53),(0xf340bf0243558,14,14),(0xd3c4257a2abe2,14,48),(0x56cdfac47fb1ea,14,49),(0x741a8f8919cd8,14,51),(0x2c3ec821ea8bbc,14,53),(0x106aaa4fa80e2,16,52),(0x3616f1c23bbb8,17,24),(0x3edef8c076db4,17,34),(0x3251ae5f7b54bc,17,36),(0x74343c5cdae6c,17,53),(0xe9b0d7aa93784,18,29),(0xa0126fac55db0,18,33),(0x17baa2625322a4,18,35),(0x1f55f9f79d61d6,18,47),(0x5cf3f2d4217736,18,48),(0x4daebe660a8072,18,50),(0x44275824fd1898,20,36),(0x1bc93b542c95c,20,39),(0x9d984f35e1450,22,31),(0x447f00cbfbf77c,22,48),(0x4de9993cdb319a,22,51),(0x6ab31acc7e8e0c,22,53),(0xadc7f323bc98,24,24),(0x5fb44d5fc6f78,24,34),(0x1a5b18c29924c4,24,36),(0x225572ec88fe92,24,44),(0x8f5e0306ffbd0,24,46),(0x6eba1a141660dc,24,48),(0x39fb5e8af9b820,24,49),(0x25b480080a7c80,26,49),(0x17587204facee6,26,53),(0x170ab1f878412,27,39),(0xd6d8283388882,27,47),(0x2233238fe3e132,27,48),(0x126d009ff67970,29,29),(0xecd56ab8f920,29,31),(0x51a3fddbdb526c,29,36),(0xafc3ea861758,29,39),(0x2fda26afe37bc,29,43),(0x495e66cc6891f8,29,48),(0x61a37b8d775de,29,49),(0x1c413f92fe863c,29,53),(0x1d0ccd476220e4,31,34),(0xb88c438b2d8b6,31,43),(0x110cc25d87e9d8,31,47),(0x458e29e6ec7a,31,51),(0x3250e4ec798660,32,36),(0xe03def5ede0b4,33,34),(0xec24f9d2a5694,33,36),(0x9f0da408f6f28,33,46),(0x1720e4ae22f3e2,33,49),(0xa4f57a475d46,36,39),(0xef42c16f716ac,36,43),(0x1bcb7281e9f338,36,52),(0x402775e6d881,39,52),(0x8114c1d45690b,39,53),(0x23214f275e25d,40,51),(0x290aa9c724235,43,51),(0x99f5ac4a3e20c,44,52),(0x22544b92856b6,46,49),(0x590848d77623c6,46,53),(0x726a4f6746318b,47,52),(0x1b27755734a7e2,48,49),(0x23a97ae7fa09d1,48,51),(0x7893644c3fbb34,48,53),(0x120b5ca8fa40fc,49,51),(0xd3454112fcca8,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t15682 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15682

namespace W113Vega13.C00.N15687
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15687.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x15e22d0c250e0ff0cf4786,0x2001010100111,[.raw 2 0x3f777d5 6 0x13402012e02]⟩,⟨2,0x45f1229f942f2019468318,0x110121000111,[.raw 2 0x35ddfd5 40 0x2de3302de3201af314b2d01af2c032a1129642102fc1f461b461a018c191e180adf1b0130020304]⟩,⟨2,0x32ef8a41e5e7fe8c940a18,0x1001010120100,[.raw 2 0x1f777df 38 0x534053305311430052f0421021a0218021114130535052e14240a230221061d02191e031411]⟩,⟨2,0x62c76136b49d37952bbdb2,0x210010001111,[.raw 2 0x3df7f55 28 0x135024b3302ac304b2e01962c092701263c1d46133c121e1104a615]⟩,⟨2,0x22a9fa45f46ef61793612a,0x110020001111,[.raw 2 0x35fff55 38 0x135027d3203db307d2e04a62c04a62b0329112702de243220781d641901c81801dc1709c91b]⟩,⟨2,0xe592a4e5730ee071f2560,0x110101020101,[.raw 2 0x35ddfdd 25 0x5350a3305310a30052c0621021d02170f1101300203020106]⟩,⟨2,0x121a9f2398c5419804c974,0x1001010120000,[.raw 2 0x1f777ff 20 0x13002012a01290128012701265a21141a01af0f]⟩,⟨2,0x4daf08d0a07f8fbc55298,0x1001010120010,[.raw 2 0x1f777f7 21 0x130020104053305310a300621021f02120a030a0f]⟩,⟨2,0xe22fcaaef27696602b214,0x1001020111000,[.raw 2 0x1f7f57f 40 0x13002030402de3302de3201af314b2d01af2c032a1129642102fc1f461b461a018c191e180adf1b]⟩,⟨2,0x589a24efdcd4ea4da9abb0,0x1021010100100,[.raw 2 0x1f777df 38 0xf3314311430052f052e0616021402110a0123130535052e14240a230221061d02191e031411]⟩,⟨2,0x60c4ff4c63171a08d88242,0x1001020110001,[.raw 2 0x1f7f5fd 27 0x130020004322f142e01270a241a1f081e0a1d12183c0328017315]⟩,⟨2,0x67d554c6e16b4ba5623fdc,0x120101011011,[.raw 2 0x37ddd75 38 0x535052e14240a230221061d02191e0314110f3314311430052f052e0616021402110a012313]⟩,⟨2,0x993f505256b2c85bdc498,0x110101021011,[.raw 2 0x35ddf75 38 0x535052e14240a230221061d02191e0314110534053305311430052f0421021a021802111413]⟩,⟨2,0x146d7a263787156bb5046e,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x15894fddf004ce8638c814,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,0x330f71eff0dca67a067dfc,0x1201101110000,[.raw 2 0x1f5d5ff 28 0x4b3302ac304b2e01962c092701263c1d46133c121e1104a615013502]⟩,⟨2,0x9934ee1b3578437531bae,0x1011021000011,[.raw 2 0x1d7dff5 23 0x12b020f350a300a2c0a24021e021d041802120a030f13]⟩,⟨2,0x10fe281702d8b297be062,0x1001021110001,[.raw 2 0x1f7d5fd 25 0x53305310a30052d02210419021702120a030f130132020304]⟩,⟨2,0x8b470423b882c0f06b7e2,0x21010100110,[.raw 2 0x3f777d7 10 0x131020104012e020004]⟩,⟨2,0x1119c8298ec7c80f6e0312,0x21010101110,[.raw 2 0x3f77757 29 0x1310203020106053514331430142e14240a230221061d02191e002315]⟩,⟨2,0xb5a6038f7cb8e124796c,0x1120101010001,[.raw 2 0x17dddfd 29 0x53514331430142e14240a230221061d02191e00231501310203020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15687.length) := [(0x289a2d89e55a4436191b2c,3,39),(0x10425a8591f5d0b2b10f2c,3,40),(0x194d02fd9879767d933e9e,13,51),(0x780597a184aac825c6b50,13,52),(0x569cb87ac2c2386342065c,13,53),(0x199feb6b12952573dd0bbc,14,35),(0x229a4e02bab53227e76bf8,14,52),(0x2b80c3778ee8ad17ff1ae0,16,33),(0x70b9ed98c386967e2d7e4e,16,51),(0x31ddc69e0bfeb10a56efb0,17,17),(0x1588a548c8ff5d859952794,17,34),(0x1a2e5d1521fcc3bd98e1bc,17,35),(0x713e6598976af88bc8aba,17,39),(0x1ffd7da14ba062987cf402,17,46),(0x7eb55b21aa369d451b5968,18,29),(0x10183545719208fc11b7590,18,46),(0x10829a0c21b15ecff64ccc6,18,48),(0x2edb2b13792e2de2caa800,18,49),(0x10a0071d366aca1960b1c4,19,22),(0x20de635c96a0c6267c8c94,19,29),(0xcc50008ed599f8408a7aec,19,35),(0xe9f198159dc6effedb4304,19,47),(0x67aeb8e75d121c91266aaa,19,51),(0x11daef3c21e1d4331993df0,19,52),(0x7394e24de74090f2871c78,20,35),(0x209ace9cef899e78255e0,20,39),(0x569a5cb41edab300b3564c,21,48),(0x58a3f6e6d2c572d8c8975a,21,51),(0x24043b1926037e20a21b8,22,46),(0x1819d60f991c63e76f1536,22,47),(0x2aab7fd571186b218459680,22,48),(0x17449be65f7f29ef510b96,22,51),(0xb393a963ac1e1c2f610aca,22,53),(0x4348ac939d572c4c167a72,23,48),(0x3ae71edb7bc01bc237fcf4,23,49),(0x35ab18459c7ed9680b6fbc,25,29),(0x1abb16ba089a8d7be0ff18,25,43),(0x28d3b310b5f279312a6a26,25,52),(0x3583e6811e9331b680a60,25,53),(0x17ddf694cd7053b742dcd64,26,35),(0x27ecfde5e42b041e8202c90,26,48),(0x101820d19e5fc19e4325826,26,51),(0xab321a20cae692100f456c,27,36),(0xa58174fc8cf8527a0bdba6,27,48),(0x34db5bf0850c8052432004,29,29),(0x188fe3a3cc6c0111b450814,29,35),(0x5b545e63f22a2e5a71e6fe,29,43),(0xbc4da05a738474b865c1e0,30,49),(0xc878ad4f73cabf787decf4,31,43),(0xc3b3dee25eb38684659f5e,31,53),(0x25834e5dbf65018b025430,32,51),(0xbad08a6fe4382d0aab933c,33,47),(0x450987d394d1d785d08eba,33,48),(0x3daf1cdf4ff10c99865b8a,33,51),(0x3166b7a3e8803b4c9585da,36,38),(0x5863620846a376ef04006,36,39),(0x8579a708907fe25d0e3cca,36,49),(0xca4748be5c242b59eaee,39,39),(0x2500655cb2a5f75d7aaa5c,39,49),(0xb25e326ea41fd740cf867,39,51),(0x2c258165cbd60e2f7d5cb3,39,52),(0x5dc64f39e9561eb8a4e59,40,43),(0xc29989f4ab38ca955300e,40,49),(0x2ebdb07819e7f2ca8ad76,40,53),(0x67da2defec0ed7946d5e5,41,51),(0x9ef8c088a99f2d60bdbaa,42,43),(0x5666b1a2659ba59a7a169,42,47),(0xb2966521b05324e2bd65f7,43,43),(0x47198dce5541c7923ae569,46,52),(0xa57a1f08010de20ed25569,47,52),(0x149371fd3125bbd8ce1c392,53,53)]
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
theorem conclusion : AffineWireTree.Solves t15687 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15687

namespace W113Vega13.C00.N15688
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15688
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15688.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,90205,0x2001010100111,[.raw 2 0x3f777d5 6 0x13402012e02]⟩,⟨2,0x1a6d0,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013002]⟩,⟨2,0x3dff5,0x1001010120001,[.raw 2 0x1f777fd 27 0x1300200040535053205310530052f052e08210211140314011415]⟩,⟨2,0x37df3,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13502012d020304]⟩,⟨2,31753,0x1001020110001,[.raw 2 0x1f7f5fd 30 0x13002000405350532372f192e0127201f0a1e0a1d141846033201018717]⟩,⟨2,19603,0x1001020111001,[.raw 2 0x1f7f57d 29 0x13002030200065f350191325f2f012a012702261421301f1419028913]⟩,⟨2,40761,0x110010200111,[.raw 2 0x35f7fd5 10 0x12d0222040135020304]⟩,⟨2,84412,0x110010201111,[.raw 2 0x35f7f55 10 0x12d0222020306013502]⟩,⟨2,75426,0x21010100110,[.raw 2 0x3f777d7 10 0x131020104012e020004]⟩,⟨2,66808,0x1120101011001,[.raw 2 0x17ddd7d 10 0x12e0200040131020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15688.length) := [(3900,0,0),(8000,0,1),(8287,0,2),(8602,0,3),(7199,0,4),(9205,0,5),(9228,0,6),(8706,0,7),(8857,0,8),(9720,0,9),(8383,0,10),(9007,0,11),(8203,0,12),(0xcc4fe,0,43),(0xf5cc1,0,48),(0xd0e78,0,50),(4596,1,1),(9311,1,2),(8636,1,3),(9531,1,4),(8725,1,5),(8144,1,6),(7634,1,7),(8285,1,8),(8248,1,9),(8743,1,10),(8565,1,11),(8929,1,12),(0x234a0,1,18),(0x184f68,1,34),(0x164ad4,1,51),(4716,2,2),(8567,2,3),(9526,2,4),(8429,2,5),(8064,2,6),(7779,2,7),(7952,2,8),(8395,2,9),(8736,2,10),(8858,2,11),(9116,2,12),(4255,3,3),(8497,3,4),(8524,3,5),(8634,3,6),(8540,3,7),(8605,3,8),(8598,3,9),(8611,3,10),(8591,3,11),(8506,3,12),(0x8f493,3,16),(0xa48f6,3,22),(0x1ad19,3,30),(0x4b7ee,3,32),(0x23addc,3,34),(72357,3,42),(0x2a74c9,3,45),(0x1dbb82,3,47),(0x17e545,3,49),(57230,3,52),(5010,4,4),(9335,4,5),(8236,4,6),(6999,4,7),(8548,4,8),(8117,4,9),(8662,4,10),(8218,4,11),(8644,4,12),(4074,5,5),(8248,5,6),(8782,5,7),(8631,5,8),(7642,5,9),(8540,5,10),(8010,5,11),(8579,5,12),(4207,6,6),(9157,6,7),(8720,6,8),(8265,6,9),(8727,6,10),(8319,6,11),(8674,6,12),(4587,7,7),(9069,7,8),(9356,7,9),(8623,7,10),(8871,7,11),(8247,7,12),(4625,8,8),(7803,8,9),(8532,8,10),(7528,8,11),(8064,8,12),(4486,9,9),(8579,9,10),(9319,9,11),(9171,9,12),(4220,10,10),(8246,10,11),(8338,10,12),(5084,11,11),(9214,11,12),(4294,12,12),(0x93d72,17,34),(14944,17,35),(0x3290c,17,46),(0x195af,18,43),(0x2df24,18,48),(0x3e1c0,18,49),(0x420db,21,48),(91658,22,29),(0xdb654,22,48),(0x36ef2,23,48),(0x5d45b,24,34),(0x37298,24,35),(94361,25,48),(0x1e2bc,25,50),(47716,26,34),(749,29,29),(0x1b376,29,31),(47098,29,33),(0xd631c,29,35),(8218,29,42),(0xa5c89,29,45),(14268,29,47),(60872,29,49),(0x2136d,29,50),(2264,29,51),(25911,29,52),(0x22980,31,49),(0x37b64,31,50),(9031,33,39),(0x40176,33,46),(0x1b332,34,47),(0xedb19,34,49),(0xd25e0,34,50),(0x228ac0,35,48),(0x214326,35,50),(0x170589,35,51),(0xcd1f1,35,52),(0x2345a6,36,48),(0x1a0473,36,49),(0x16e3cb,36,50),(0x233483,36,51),(32650,39,49),(53528,43,49),(0x1b088,43,50),(57255,43,51),(0x45ad3,43,52),(0x1aeb3,44,46),(0x2483d,46,53),(0x1068fb,47,49),(0x76eea,47,51),(0x1aa081,47,52),(0x6c7b1,48,49),(0x25ae0,48,52),(0x13c8e3,48,53),(0x4f1cd,49,49),(0x2beb8,49,50),(0x6cc3c,50,52),(26049,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(498,![12,-29,-40,0,-35,7,25,37,31,-5,-17,-10,-31]),(2358,![40,-3,-7,0,5,-30,-16,24,-14,-13,5,-2,16]),(492,![9,-8,-14,0,-10,-4,9,18,17,-8,7,-40,-15]),(171,![37,-19,-13,0,-40,-29,2,40,-21,30,-2,28,12]),(593,![15,-3,-13,0,-13,-14,23,40,3,2,-25,-15,-30]),(0x1a6bc,![4,1,-2,0,0,-3,-3,2,-4,2,3,2,0]),(908,![4,-13,28,0,-40,9,1,16,-16,-4,11,-13,21])]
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
theorem conclusion : AffineWireTree.Solves t15688 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15688

namespace W113Vega13.C00.N15690
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15690.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xab2bb52389fc52f0,0x1001010201111,[.raw 2 0x1f77f55 29 0x135025a340f333c311e300f2f0129019624782310200c1d1813019117]⟩,⟨2,0x27dd591716a47c064,0x1001010102111,[.raw 2 0x1f777d5 6 0x13502013402]⟩,⟨2,0x10932e00fa758566,0x1001010120111,[.raw 2 0x1f777d5 27 0x5a335a325a30552c03290a22241d01ac1a0419221502de15013402]⟩,⟨2,0x159a7ec367eaaf60a,0x1021010100110,[.raw 2 0x1f777d7 25 0xf3314311430052f052e061602140211500123130134020004]⟩,⟨2,0xa109d0349aa54bb0,0x1001010120101,[.raw 2 0x1f777dd 29 0xf330a311e30052d052c0421021b0a1a021802121e0023170134020104]⟩,⟨2,0xc51b99888aaf27d2,0x110101020111,[.raw 2 0x35ddfd5 31 0x5a335a325a30552c03290a22018c21241d201a0419221502de170130020304]⟩,⟨2,0x1a246907fa309cd30,0x110121000111,[.raw 2 0x35ddfd5 40 0x2de3302de3201af314b2d01af2c032a1129642102fc1f461b461a018c191e180adf1b0130020304]⟩,⟨2,0x74d929b6a5f57a7a,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013002]⟩,⟨2,0x336465adf6f322984,0x120101011001,[.raw 2 0x37ddd7d 25 0x1340200040f3314311430052f052e06160214021150012313]⟩,⟨2,0x2251f9820cfd2f18,0x1001010120001,[.raw 2 0x1f777fd 21 0x13002000405340530052f0621021402110a010f0f]⟩,⟨2,0x3b5cd8ca0cc19e90,0x110101021110,[.raw 2 0x35ddf57 21 0x5340530052f0621021402110a010f0f0130020004]⟩,⟨2,0xb9f6e9957ef20700,0x1001020110001,[.raw 2 0x1f7f5fd 30 0x1300200046e343732372f07271a21461f041e161a16191a18040d02a717]⟩,⟨2,0x1c7e948c5f965094,0x1001021110001,[.raw 2 0x1f7d5fd 25 0x534053305310530052d021a0419021702120f130132020304]⟩,⟨2,0x2611e14cf5506ac54,0x110120001110,[.raw 2 0x35dff57 25 0x1320203040534053305310530052d021a0419021702120f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15690.length) := [(0xaf33298a813b20ce4,1,17),(0x3830ece0ad9a3c0a4,11,29),(0x88113b2effacee2f0,13,53),(0x109bc0a671f3e3370,14,19),(0x10cc8abf4e5d6db8d4,14,34),(0x4a3f7b8684f534f84,14,50),(0x55711879f935c7380,14,53),(0x243c8bf6d4996538c,15,51),(0x9547ce70ec9451ec6,15,52),(0x2643c49a9598fc544,16,17),(0xc366642b793fcb40,16,33),(0x664a3abec83ee272e,16,50),(0x9d188be75c12cf66,16,52),(0x9e422ada6c46dcb52,16,53),(0x573de923964c7fc0,17,17),(0x19746b27802afa934,17,19),(0xbcba5d0a0d0ad7230,17,36),(0x8a899dacff17a8be,17,48),(0x35d956b804aeec2c,18,20),(0x21f1ce448e02b1e1c,18,22),(0x2e88cd15c0f37da98,18,29),(0x887304c6cdb3ccfe,18,43),(0x2f4550c72629fe46c,18,47),(0x22fb189fa044c08d6,18,48),(0x5a7d6d4aef0dcfd8c,18,52),(0x724711d09f92aaa0,19,29),(0x1a78668dc7bae56c8,19,33),(0x38129b363dc92ddac,19,43),(0xfa8ddbafd274ee92,19,53),(0x2f82d63146ba62b8c,21,48),(0xbc007e1f2ef3e32c,22,50),(0x5bf2cdcf6941e0b8c,23,48),(0x10535f282ad5c9e10,24,34),(0xaee04d1d91bc4fa4,24,35),(0xaee04d1d91bc4fa4,24,36),(0x3a44f3f6468f22a80,25,35),(0x9d2b58df5291c258,25,43),(0x8e86ac32deacbe684,25,47),(0x66f9090ffd9a5166a,25,51),(0x1af12dfe24da37230,26,35),(0x1a7f0bf07e4971496,26,47),(0x2109fb3412b386856,26,48),(0x2fbaa2589e041d5ba,26,53),(0x133f771f75ce2a71a,28,48),(0x32120e826d255ec06,29,43),(0x36ac7457c5cf3e9e2,29,47),(0x309fc74bd7b73dd20,29,50),(0x20d68b8582adc8bee,30,51),(0x1f9d4d8bbf910aed8,31,48),(0x144f9faec03474e0e,31,50),(0x1e302004739e627d0,31,51),(0x65ccbbf67a9b95b64,31,52),(0x76d761b0e8df24d0,32,36),(0x4f07011290d703cce,32,48),(0x2c1dca5829a35afb2,32,52),(0x119026758e625f0cc,33,46),(0xd8b39f74e88286e28,33,47),(0x22c8963791ce0493e,33,48),(0x39f1de69e178f05b4,33,50),(0x6065608eb1c4e9130,33,51),(0xe13ff43884c325cf6,35,49),(0x1b74317477c537ef2a,36,49),(0x1a202e0b4985f377,38,51),(0x7ec6f2b59423eff,39,39),(0x4f4be7a66fe7fa11,39,44),(0x13abfbb39c1f61b69,39,49),(0x4e30e2e8d9197714,39,50),(0xa7bd329ecfec9b05,39,51),(0x3cd51ddd65395d3a,40,47),(0x1c02b169d78382be,41,47),(0xc984df0a3c3db6af6,43,43),(0x480a755d3143932d5,43,45),(0x191bd321434a83b4c,44,51),(0x12b0db0632e080db,44,52),(0x5e611303c07022fa4,46,51),(0x71943f731b21713f5,47,51),(0x10552c858f58f268f,50,50),(0x22a91ab6ea3a1f713,51,51)]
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
theorem conclusion : AffineWireTree.Solves t15690 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15690

namespace W113Vega13.C00.N15692
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15692
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15692.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xa7402010821538d54548,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013002]⟩,⟨2,0xccf967c0ae01e57e59a8,0x110121000110,[.raw 2 0x35ddfd7 36 0x28350f3337322d2f0f2c02270a240a21121f081b16190a18061401961b01300203020006]⟩,⟨2,0x6697ffeee7bc86dda4a6,0x110121000111,[.raw 2 0x35ddfd5 40 0x2de3302de3201af314b2d01af2c032a1129642102fc1f461b461a018c191e180adf1b0130020304]⟩,⟨2,0x7ce5065bca978b3f1f4,0x110121001110,[.raw 2 0x35ddf57 26 0x373637346e2f04271221541f121e2818120d02b6130130020004]⟩,⟨2,0x6ab10604cea6d2463048,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013002]⟩,⟨2,0x12fb5392d7017c89f2418,0x1001020110001,[.raw 2 0x1f7f5fd 26 0x130020004373637346e2f04271221541f121e2818120d02b613]⟩,⟨2,0xc39b28f577d1ee5cd8ec,0x1001120111001,[.raw 2 0x1f5f57d 28 0x2d360a34053305313c300128161f0e180216041201aa005017012f02]⟩,⟨2,0x1b5152ee147e825b98c6,0x1001010120000,[.raw 2 0x1f777ff 20 0x13002012a01290128012701265a21141a01af0f]⟩,⟨2,0x2153560c12d734f61a40,0x110101021100,[.raw 2 0x35ddf5f 27 0xf3405330531052f0421021a02180211141101360130012d020008]⟩,⟨2,0x16ec42011c81eb89bab4,0x110101020100,[.raw 2 0x35ddfdf 16 0x13502020401360130012d020302000a]⟩,⟨2,0x15a6a35b0edf126161b7c,0x120101010001,[.raw 2 0x37dddfd 24 0x1350200047d3619317d2f192e012704260a1a6416029311]⟩,⟨2,0x18ac0980aac8eff3bd10,0x110120001110,[.raw 2 0x35dff57 25 0x1320203040534053305310530052d021a0419021702120f13]⟩,⟨2,0xf6a5487bb1235f5d63fa,0x1021010100110,[.raw 2 0x1f777d7 33 0x283614350f3305321e310f30192f081a0a16081502130610060e461b0134020004]⟩,⟨2,0x9fc8c4fc9e3e02c4498e,0x1021010101110,[.raw 2 0x1f77757 24 0x7d3619317d2f192e012704260a1a64160293110135020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15692.length) := [(0x6a8b9de37a9a4c60678c,3,16),(0x2817e7d7195dcc473add4,11,22),(0x9f7371f117b08cc432a0c,11,26),(0x45c1cc6b8d0db12666394,11,33),(0x84190ba7d2fbb8a09ac4,13,35),(0x41f8b41fd728ba02a2b0,13,51),(0x6519c6d15d9b89792e78,14,14),(0x1d8cd4376d40fc782cdc0,14,19),(0x3544d8e57ea106ce54c4,14,22),(0x28a85d6267d808ab26bf4,14,35),(0x41f8b41fd728ba02a2b0,15,54),(0x14bc7bc6562ef623b5386,16,49),(0x1268727e3ec2d046fb3a0,16,51),(0x71a85c9c4e90fe25e40c8,17,34),(0x3c57bec5141a28fab7930,17,36),(0x6826d775c20763cad4ac,17,44),(0x26fdbf6a73f90b4dcc2cc,17,50),(0x61379bf4b02e8a6ba386,17,51),(0x1f3cf4978af895d83cc38,17,54),(0x1ed56662c39e160cf050,18,21),(0xea9dd95d6ff21b27e498,18,25),(0xd62a16bbe0e137f84bc,18,38),(0x1b3636d23bd7f6dc7b12,18,39),(0x10436eefb71042f9fe4ec,18,47),(0x29cfca1246670802245bc,18,53),(0x684967a991fefd1a0378,19,29),(0x33c8b7b397ff2c7d73ad4,19,47),(0x12c9d24c1a08eb652ee00,19,54),(0x3acbc6065db7759e4924,20,54),(0x19135adffdda1175f828,21,35),(0x1e510982481fd012d5058,21,54),(0x586fd7cc045a423c929c,22,22),(0x42900823f6b7b89649de4,22,47),(0x76527899273b0be096fe,22,50),(0x19026b105480c114318ee,23,48),(0x32d1c6d2957ce7cdf6328,24,34),(0x1132c24d2671f38d97bf0,24,54),(0x2d0fa672e476112057d0,25,25),(0x18b6e71177d55510a3d2,25,49),(0x3bd586297ba94da8ee8,26,26),(0x154dc2950e47af357f11c,26,35),(0x3943bf7549709c0535b8,26,48),(0x277ac6637158bda813db6,26,51),(0x7a43b9e98eca254a3b72,26,54),(0x102e722e6179537c06b6,27,51),(0x155f9c46567e46e975d8,29,29),(0xc89ad6ffeed08bafc14,29,43),(0x288d9e9bfad78e1d0f316,29,53),(0x24b985037a8691638410,31,39),(0x2cf99f7c224871a1c88ec,31,47),(0x94726280a442c2ed6d84,31,49),(0x1a0730bec53e3d13e79a0,31,50),(0x1d00bacb7a5b8d1acba54,31,51),(0x26930043e653cc96a0204,31,52),(0x4a1f9b1c2c3f659d4afe4,31,53),(0x1cfe9a05e3cd6151a4028,33,34),(0x186bfcf3b2362d30e8ca,33,47),(0x6c10565d8ce55dfa1e82,33,50),(0x25c0dbf72258145a0939c,33,51),(0x5ec4935f4388b255c32,34,38),(0x1e6365da3e187e1776f4,34,39),(0x22d3cff509a89134d7f4,35,39),(0x3ffe30ac388e6c5b02f9,38,51),(0x25051a60df31fb3a1504,38,54),(0x681eddcf462a2a5b7ec,39,39),(0x1c797d930b3a4278710b,39,44),(0x281248aaab1b7b6df11d,39,49),(0x2e229160fdf3f347cfcf,39,51),(0x12e62cb26495aa38ff1e,40,49),(0x71370703aeb65f14781,41,51),(0x5312e97639342ec96fd3,42,47),(0x2c15f374da97325e580f,42,49),(0x2311306d5cc3bceaf174,42,54),(0xb577bd55c1a967ebcf40,44,44),(0x16ff54bf483fd06885ed1,44,52),(0x75c517f1ea2a102c577b6,44,53),(0x4b0b182c93c9c9017802e,48,49),(0x1ac4a67a42edcc5c9674,50,50)]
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
theorem conclusion : AffineWireTree.Solves t15692 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15692

namespace W113Vega13.C00.N15694
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15694
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15694.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xa4fbab6a101439d7b99420,0x110121000111,[.raw 2 0x35ddfd5 26 0x32364b32042a012928211e1f14190a180a1701c8130130020304]⟩,⟨2,0x1963a8a9cf4390a5057960,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013002]⟩,⟨2,0x21bda615c0d48eac4288a0,0x110101020111,[.raw 2 0x35ddfd5 31 0x5a335a325a30552c03290a22018c21241d201a0419221502de170130020304]⟩,⟨2,0x47caac2c4233d0e95be9c0,0x120101011001,[.raw 2 0x37ddd7d 25 0x13402000405350a330a310f30052f06160214021132011913]⟩,⟨2,0xc6dbe68e25cd88b991f20,0x110101020101,[.raw 2 0x35ddfdd 29 0xa360f3305310f30052c0a220c21041d021802171e1501300203020106]⟩,⟨2,0x46732826ca56467ac7c60,0x110101020001,[.raw 2 0x35ddffd 21 0x13502000405340530052f061a021402110a010f0f]⟩,⟨2,0xfedb64870bdc0b27a2ee0,0x120101011000,[.raw 2 0x37ddd7f 30 0x13402503350321931373001296e22201d2a1a4a1640150a130a0f02d919]⟩,⟨2,0x3205e8b2c236f78b9ae280,0x1001010120101,[.raw 2 0x1f777dd 27 0xa360f3305310f30052c0a22041d0c1a021802171e150134020104]⟩,⟨2,0x97720e37c72f7251f8dc0,0x1001010120111,[.raw 2 0x1f777d5 27 0x5a335a325a30552c03290a22241d01ac1a0419221502de15013402]⟩,⟨2,0x28b2bd7f99e23ee7ad14e0,0x1021010100110,[.raw 2 0x1f777d7 25 0x5350a330a310f30052f061602140211320119130134020004]⟩,⟨2,0xfb057856782df387c360,0x1021010100111,[.raw 2 0x1f777d5 30 0x503350321931373001296e22201d2a1a4a1640150a130a0f02d919013402]⟩,⟨2,0x87fad1808c50447fb94f60,0x1021010101110,[.raw 2 0x1f77757 21 0x5340530052f0616021402110a010f0f0135020004]⟩,⟨2,0x114c6a420266b03b53ccc0,0x100102110100,[.raw 2 0x37df5df 8 0x12c02012b020304]⟩,⟨2,0x2db86d64434bd1b7f25ce0,0x1001120110001,[.raw 2 0x1f5f5fd 23 0xf301424021d021b02180216021214000f11012f020304]⟩,⟨2,0x222729fcda10d7c9122380,0x110120000110,[.raw 2 0x35dffd7 25 0x132020a360a340530021a0619041704160212021114031915]⟩,⟨2,0x3373c10802178d60d194a0,0x110120001110,[.raw 2 0x35dff57 33 0x132020304053719360f332330052e0220061c061a14190a17021502120211551b]⟩,⟨2,0x21b2cc5496c3fa8cac7f00,0x1001021110001,[.raw 2 0x1f7d5fd 33 0x53719360f332330052e0220061c061a14190a17021502120211551b0132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15694.length) := [(0x2541dc6e531f7bf30b8fa40,0,47),(0x4d940206529d07e340bb8a0,0,53),(0x4270596b8081a439e16d900,1,14),(0x2c91fc827586df48fb21680,1,17),(0xe3490f34ab29422b324bc0,1,19),(0x58b5f0501137bf4ec65700,1,29),(0xcf5c00ea798e26282a2c0,1,39),(0x266e6ded7c4911e5ab0f200,3,16),(0x4669cdad7874c0be76c40,3,24),(0x2684d938d1aac2c447a5340,11,22),(0x11016bf1b70e139ca1df210,11,51),(0x15436118010d522897a61c0,12,22),(0xab0d4244024a85c36cc40,14,19),(0x6b18feb9eab9eea87e3d80,14,34),(0x49494f346c619719a66316,14,51),(0x2e9d0116a6cb41092b38840,17,34),(0x7a7eaf7d1e642c00fc6640,17,36),(0x6f6d24fffde2d15a31f00,17,39),(0x1525f7da1a91ddf1ed98690,17,50),(0x223c8a51b0f6da9dd630f8,17,51),(0x346ad87512f55531f57f00,18,20),(0xef228ed7ba277b4da42c0,18,24),(0x224df2445e7a574280fc0,18,36),(0xf8aeb88b47fa2e09499a20,18,48),(0x223b2dd4b05128b0dd5b6e,18,51),(0x7b3356da11341d3976cf20,18,53),(0xda50e5811cbfba422c560,19,39),(0x1f7dc2e567e95872095b940,19,47),(0x2e29512371f9f88a79c380,19,49),(0x49b9dfa5223d486c62d300,19,50),(0x9e8c881b361f6ee667e52a,19,51),(0x6589446d5a9c97ce0b480,20,39),(0x1d352d64c24071dd22380,22,39),(0xf6e7969f15082e6a15d9a0,22,47),(0x9c9f9574528d012c7f4b00,22,48),(0x1bfc5c241ca82ec390b510,22,50),(0x20ef71eae3573dd503c900,24,34),(0x1b6973ca22be261ca0793c0,26,34),(0x2ec11e114b299d36839fc00,26,35),(0xb0dca69a54f4116b0d40,26,48),(0xb8b944857fcaa538923588,26,51),(0x74485fbf8120c60aeda212,28,51),(0x1ac3c89a8dc94bc55108c0,29,29),(0x12076dba8b0b3aac4973fc0,29,36),(0x27f7f1bb516bfabb3543ce,29,51),(0x6c0aa36e34cc9b04975ea4,30,51),(0x18ab663e85ebcfebd9752a0,31,47),(0x41a552b326c290eb8bf40,31,50),(0x10a298eaec7c3a5a05c6762,31,51),(0xb835991a5196b05a554e40,31,52),(0xd1421196d22527cc049e10,33,50),(0xef2224d9a13c471cb87508,33,51),(0x56a73ad25f05a85fa688e0,33,52),(0x655e51657b07172d6122e0,33,53),(0x20857fd2bffa18a23769b50,34,50),(0x2909984cbd8d7d428a272c0,35,55),(0x68fe178dc053b14de746940,36,49),(0x9575ac08d795d51eb34180,36,52),(0x7c5a397e86dcb37a8a1cc0,36,54),(0x47c3f1ad741d10afc96ca0,39,49),(0x22ee2883c85590f4c5db85,39,51),(0x4ec1a3eb3f9d508a181f80,44,47),(0x9eedc158902d61a4c31d78,44,50),(0x144bb8d4d171c40c9257330,44,52),(0x1397025879c0280062abc60,44,53),(0x1732285aec2d78becb3fe51,47,51),(0x510ddefe095872ca8574490,48,55),(0x3821a3c06e2a2014d35d08,49,50),(0x2ac725092d35e7eb64e7cd8,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xa5774d3965a31caef47500,![4,2,-3,0,-1,-2,2,0,-2,2,2,1,-3]),(0x6c8ee8398067329f9fd7c0,![0,2,3,0,-4,-1,-4,4,-2,-1,4,-2,-1]),(0x4857d917fb231ebe3ac0,![16,6,17,0,4,-3,-24,0,-16,11,-7,40,-7]),(0x9a919c974d681b93c85f40,![1,0,1,0,0,0,-1,1,0,1,-2,-1,4]),(0x1309664237d81a36e8c40,![14,40,-10,0,1,-16,21,-5,0,7,1,2,-1])]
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
theorem conclusion : AffineWireTree.Solves t15694 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15694

namespace W113Vega13.C00.N15695
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15695
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15695.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xc9bd6408647d6d3f0,0x110121000111,[.raw 2 0x35ddfd5 26 0x32364b32042a012928211e1f14190a180a1701c8130130020304]⟩,⟨2,0x89b4983daa660f1c,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013002]⟩,⟨2,0x709383f07b28e1020,0x110101020011,[.raw 2 0x35ddff5 38 0x5370535052d0a240221041d021902160f110534053305310a30052f061a0218021114031413]⟩,⟨2,0x1809d2c58abeceb00,0x1001010120100,[.raw 2 0x1f777df 21 0x130020204053705340221021f021d021902160a0f]⟩,⟨2,0xacaf46ecbbb4403d0,0x1001010121100,[.raw 2 0x1f7775f 38 0x534053305310a30052f061a021802111403141305370535052d0a240221041d021902160f11]⟩,⟨2,0x12e8b3798c8bf2a356,0x120101011001,[.raw 2 0x37ddd7d 25 0x13402000405350a330a310f30052f06160214021132011913]⟩,⟨2,0x3f5cec664662e2e7c,0x110101020100,[.raw 2 0x35ddfdf 23 0x13502020405370530021f021d021a021902160a030a11]⟩,⟨2,0x7ad56e1ab90013c8,0x1021010101111,[.raw 2 0x1f77755 22 0x12a01290128012701261421141a461601af11013502]⟩,⟨2,0x11fa9d08eb36cd298,0x1021010101110,[.raw 2 0x1f77757 21 0x5340530052f0616021402110a010f0f0135020004]⟩,⟨2,0x9dee19875d109ffe8,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13002012a01290128012701261421461f141a01af11]⟩,⟨2,0x95f816e34d73affe8,0x1001020110001,[.raw 2 0x1f7f5fd 30 0x1300200046e343732372f07271a21461f041e161a16191a18040d02a717]⟩,⟨2,0x3de64e408e083abc6,0x1001020111001,[.raw 2 0x1f7f57d 36 0x130020302000628350f333c32282f142c052b02270a21141f061b16190a18061401961b]⟩,⟨2,0x10b67037e2dd65616e,0x1201100111000,[.raw 2 0x1f5f57f 8 0x137020904012d02]⟩,⟨2,0x2f316892951d87ad8,0x110121001110,[.raw 2 0x35ddf57 30 0x6e343732372f07271a21461f041e161a16191a18040d02a7170130020004]⟩,⟨2,0x12e3fd2488c6eefd6,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x4e46ebbfad7d35640,0x1200100111000,[.raw 2 0x1fdf57f 19 0x137020531052f021f021d021a0212020e0a0f]⟩,⟨2,0xc72ceb6b32dc01496,0x120101010000,[.raw 2 0x37dddff 22 0x13502012a01290128012701261421141a461601af11]⟩,⟨2,0x88f1d67d25aa436e,0x120101011000,[.raw 2 0x37ddd7f 30 0x13402503350321931373001296e22201d2a1a4a1640150a130a0f02d919]⟩,⟨2,0x174cc75446e08507e,0x110101020000,[.raw 2 0x35ddfff 20 0x13502012a012901280127012614215a1a01af0f]⟩,⟨2,0x12c1cb9fb173f2dbe,0x1021010100111,[.raw 2 0x1f777d5 30 0x503350321931373001296e22201d2a1a4a1640150a130a0f02d919013402]⟩,⟨2,0x40823ff3a58b49238,0x11010200111,[.raw 2 0x3d77fd5 12 0x13102010200060137020604]⟩,⟨2,0xb6221045ec3375730,0x1021010100110,[.raw 2 0x1f777d7 25 0x5350a330a310f30052f061602140211320119130134020004]⟩,⟨2,0x7e301b43a3af952da,0x11010200110,[.raw 2 0x3d77fd7 23 0x1310201040a3705330a230221021f0219021702120f11]⟩,⟨2,0xd569174ccfa2b6e76,0x210011000111,[.raw 2 0x3df5fd5 8 0x12d020137020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15695.length) := [(0x6eb5d8696fdaf62c4,1,39),(0x2f76589e87c4ad80c,3,42),(0x55d4dbfd50d02fc9a,13,51),(0x4eda3f898c2aaea08,14,19),(0x85a2280aff6c76a54,14,22),(0x1306946bd2d5b715f8,14,26),(0x89f15b95b127b294,14,51),(0xb93885e21e2b9c4fc,16,49),(0x6ee4d2245d9438e1e,16,51),(0x7701c50dc36e2b32c,17,19),(0x80fe771ed141c288,17,20),(0xebbeb19ea6c70d52,17,39),(0x1a5d94ad443c11c76a,17,44),(0xca53a9ba0fa0bb62a,17,50),(0x56a5d68b740a55d566,17,55),(0x77b87493051652ec4,18,25),(0x1637135931f6aa0d8,18,41),(0x18158840d641875f10,18,48),(0x14cdaa1d55f66ca7f0,18,53),(0x196f85e363b8d5cb0,19,25),(0x4fd737bbe26672c78,19,29),(0x22ecb52509b7f933e,19,39),(0x1af749710a21d26926,19,43),(0x4515a84fb018c8c6a,19,49),(0x39cfe68c67b2497b4,20,25),(0x2440b170ad83290ba,20,39),(0x988d906ac5fb53fe2,20,49),(0x1f4062347438cfdc6,22,39),(0x3101ae68721e6ac762,22,55),(0x1e7322d194b184b54,23,49),(0x4727766ca56f75704,24,25),(0x10df94a13a31dc29e0,24,44),(0x2367e87265a1c01a88,24,49),(0x1426a686ea0d45d4cc,24,55),(0x5b4894d57ef40b758,25,29),(0xd4dcd728d05bde1d8,26,26),(0x159bec9c1941b12454,26,48),(0x5d58bdaa0fc9f1508,26,49),(0x324962bea2e5f6c42e,26,55),(0x1469e64e9a6b915286,27,47),(0xe4357415bd621ca5c,27,55),(0x104047a42489bde860,29,29),(0x46c583106f25cb5dc,29,33),(0x1f8bb3b114c346769c,29,35),(0x7492f5e9cef942e82,29,44),(0xd2989480df6d091e6,29,47),(0x7eff21ef80d55984,29,54),(0xf9ef4121240f767e4,31,31),(0x287e000638b4d00978,31,47),(0x1950ce97ca0eb7afcc,31,50),(0xa1162ba649d574ba0,31,55),(0x361e2c4af188939b54,32,36),(0x1e384f7b4ee71e0c6,33,47),(0x4b4020df18e02ccca,33,51),(0xfa02650328e31b514,33,53),(0x3fe8dfd4e658529024,33,55),(0x5090f1160913f6ff4,36,38),(0x1be73f2d48f75343,39,44),(0x2ed984d279015a1ca,39,49),(0x2c348b0504761e440,39,51),(0xbdcb49949ef28fd6,41,49),(0x24902312e20587911,42,49),(0x2b1f56d827b283eecb,47,51),(0x6db16a4e6dbeaccd9,51,55)]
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
theorem conclusion : AffineWireTree.Solves t15695 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15695

namespace W113Vega13.C00.N15697
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15697
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15697.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x11e9a083685c29c92,0x1001010201110,[.raw 2 0x1f77f57 27 0x134020a3105300a2e052d052c28241e23061d021c02121e001917]⟩,⟨2,0x194ba689f49d4c94,0x1001010121000,[.raw 2 0x1f7777f 23 0x13002030405320530052c0621021d02150a0c0a000f11]⟩,⟨2,0x8b29601d3cf9660,0x1001010120000,[.raw 2 0x1f777ff 20 0x13002012a01290128012701265a21141a01af0f]⟩,⟨2,0x213fa16ea9af953c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x7570bc4435b0a6d2,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013002]⟩,⟨2,0xf89cc7f5d4a75c,0x110101021110,[.raw 2 0x35ddf57 27 0x534053305300a2f0a2e052c0c21021d041402111e150130020004]⟩,⟨2,0x1811e321bbc390a6,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013002]⟩,⟨2,0x4aefff1e4ba83eaa,0x1001120111000,[.raw 2 0x1f5f57f 32 0x1e33233205316930232b0128018c240e1d26180c141c1201dc0301c319012d02]⟩,⟨2,0x7856af26a69c9326,0x1001120111001,[.raw 2 0x1f5f57d 25 0x5320a300a24021d0218021702160212140314000f15012f02]⟩,⟨2,0x4c4ce822bb615d46,0x21010100111,[.raw 2 0x3f777d5 25 0xa340f31052d0a240a220221041d0219021614001415012e02]⟩,⟨2,0xf545b5ce7817f4,0x1001021110001,[.raw 2 0x1f7d5fd 12 0x13002060200060132020304]⟩,⟨2,0x17c9fc5c2d9ab522,0x1120101011000,[.raw 2 0x17ddd7f 25 0x12e020a340f31052d0a240a220221041d0219021614001415]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15697.length) := [(0x5f94063947e3afc7c,0,0),(0xa35a4f1acb7c6644,0,22),(0x1e888016b578a6534,0,43),(0x6f49f486c765abb4c,0,45),(0x134a0afc371ec1b3bc,0,46),(0x341a94de9025264f4,0,48),(0x1da10deef7cf1bf12,2,43),(0x2fbae871241fc54b8,2,46),(0x30a1b77cac617c254,3,12),(0x11b32c22f882d91ab4,3,36),(0x6361345f7ee4aa1fc,3,44),(0x7f662f1f8aaa7dfc8,3,46),(0x9ffc6d03fcf4010dc,3,48),(0x271c73b50e652b2f2,3,49),(0x7b276797fdb41708,12,29),(0x1afcd5f475225568,12,31),(0x7cddc62faa33cbd8,12,33),(0x44b7766190322781c,12,43),(0x4ebf737df199708ac,12,47),(0x4a54b3b35a69d9b24,12,51),(0x5bbb7df42ad03c14,14,19),(0x9239251acfa71ffc,14,29),(0xd8bf744b632e60c4,14,34),(0x3b856c94a62cb360c,14,35),(0x355a9cb6220661ac,14,36),(0x307a72a908d90a34,14,43),(0xa18d05b845210f34,14,52),(0x3b5f00a18bcdac38,17,29),(0x3e1f1c8fe4352288,17,34),(0x5117d5ff03b7e7c4,17,35),(0x4409bcf85eec57ac8,17,36),(0xaf423a18da8a74,17,39),(0x84fd7e09da8156e0,18,29),(0x82ba601e8b2f2d58,18,33),(0x4315c1fec039a3af8,18,35),(0x1c6acab301880e57c,18,36),(0xb8f20c5a38e250e6,18,43),(0x188004156bbd7887c,18,44),(0x74a6458f285da86e,18,46),(0x3a2725cf1bf1084e0,18,48),(0x10e539c073e1d667e,18,49),(0xafb966a66d680a18,19,50),(0x6b49688d12dc9a6c,19,52),(0x55886ad7e42f01020,24,34),(0xcfd88a6c16500734,24,35),(0x1d48ba6ddda3b94c4,24,36),(0x9b887a8cf44e7d32,24,46),(0x2638c37da0fabd4bc,24,48),(0x37e5df9ab6ef6948,29,29),(0x142583ad82dd73bd4,29,48),(0x14d87fd647bed9e7e,29,49),(0x2cb4d59b5305b72,29,52),(0xe38b7624ddf1673c,31,35),(0x142f34981ea4d4242,31,46),(0x607c457e44f2451a,31,49),(0x132ca8c2e802e49a4,32,49),(0xb8290ccabc8e5e84,33,34),(0x46b634c45fcb68e04,33,36),(0xeb8e183e81742ae6,33,50),(0x50f5976444ec5186,33,52),(0x9daad5de37dbc4ac6,35,49),(0x320d0d4b29b17a536,36,46),(0xfbcddec22a6e35bc,36,48),(0xdec71a8a5f9b462d0,36,49),(0x422ca4619f04335a0,43,48),(0x4baa86257d11c5c8,43,49),(0x30970c7061e3c446c,43,50),(0x1f91dae3657ca8439,44,46),(0x18e29e8a5cb6baeb9,44,50),(0x3b7e014cbd8bad791,46,46),(0x1d534fbae7004f463,46,49),(0x3db3bec74d4208ef6,47,49),(0xd156f5737e764241,47,50),(0x3a3446af8b2f2eee0,47,52),(0x2e0390142a76dc3b8,50,52),(0x5adc6eaf0807ea47,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x772ef43948dcf778,![1,-2,-4,-4,-1,1,1,2,3,3,-1,-2,-3]),(0x60ddd924a13fa3f8,![2,-4,-1,2,-3,0,-1,3,0,-1,2,3,-1]),(0xcaa91d461e8ae8,![5,-18,0,-15,20,16,-30,-14,8,17,8,-4,-40])]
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
theorem conclusion : AffineWireTree.Solves t15697 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15697

namespace W113Vega13.C00.N15699
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15699
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15699.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x7868fd19584a0ddda3af632eb32cd0,0x1021010101110,[.raw 2 0x1f77757 23 0x533053105300a2f0a2e0c160414041114012313013402]⟩,⟨2,0x744b466e848c3b25bd1ca727aed434,0x1001010100112,[.raw 2 0x1f777d7 8 0x135020134020304]⟩,⟨2,0x2cdde8a7be0e058294bc59f0434fba,0x110121000111,[.raw 2 0x35ddfd5 28 0x37343732372d052a1c21321f061b1c191618060f01fa150130020304]⟩,⟨2,0x1982ae95e6e6ce105681ce6b7dea76,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013002]⟩,⟨2,0x516d43043f9a3dea1728fa5f9c4064,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013002]⟩,⟨2,0xb54f07c9ee80e901f2944e37bb70c,0x110101020001,[.raw 2 0x35ddffd 23 0x1340205330a300a2f052e02210a1a041404110a011e13]⟩,⟨2,0x4c0201bd906e3ccb66c2df0b0d0590,0x120101011001,[.raw 2 0x37ddd7d 14 0x13402030401350131012e020108]⟩,⟨2,0x13c56df28e08893eeba5ba54c468fc,0x120101010001,[.raw 2 0x37dddfd 23 0x134020533053105300a2f0a2e0c160414041114012313]⟩,⟨2,0x1a72d7147ea91eeffeaf5c1a5cd46,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x140020cafd2b32c1f117d12e30de8,0x1001120111000,[.raw 2 0x1f5f57f 32 0x1e33233205316930232b0128018c240e1d26180c141c1201dc0301c319012d02]⟩,⟨2,0x788384a7c48667c43ae6a748cd347e,0x1001120111001,[.raw 2 0x1f5f57d 25 0x5320a300a24021d0218021702160212140314000f15012f02]⟩,⟨2,0x309488e70cf540885b18cc054392f6,0x110120001110,[.raw 2 0x35dff57 12 0x13202030401300206020006]⟩,⟨2,0x9aeff1e961c94cf9f5af4ae61aa92,0x1001021110001,[.raw 2 0x1f7d5fd 12 0x13002060200060132020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15699.length) := [(0x18fac1a998a8d6d2cd82bb6d5a789a0,0,47),(0x20aeac59021c1bc76cd23c4a703d4ee,0,48),(0x197145644437726415c0fb3953b6ed8,1,14),(0x1f6784f1602f82d5b322d1474b877d4,1,17),(0x6410a8d35ccf6dd09e4933b0389290,3,16),(0x9c2c912eda4d5213ca7d0f23c8be3bc,3,34),(0x957868f59f1fdb10c5163304a94f64,3,44),(0x63eb118b506f313d67a3acc31918782,3,46),(0xa185d3229106323d9071198da0dc628,3,48),(0x574acbf8091664da350a2fc6ae84a,3,50),(0x3e9a5133bc8913b3b1bc116b1865712,3,52),(0x9ed84bdf12d599da4b35706849393e,11,43),(0xc81dcd24c2e1c57c0f962aeb7ad6e8,12,26),(0x10fce49d3922c2e89af51925b425a70,12,46),(0x3ff4041e7fb1c06d1ce4cedd3b4cd8,14,19),(0x2fa5dbfbe35af207e0f610de40e1348,14,35),(0x279d2ca69aec09243e0e8426a84d6fc,17,34),(0x4684e59fc4f81605ed667152a890e4,17,35),(0x26840b25616bcf0926cb76b8865d8cc,17,36),(0x1719c2496accb7aee2a8044a560834,17,39),(0x134124625546ddfe891462f9e9f25c6,17,53),(0xae3786c92c4caa33082b248bc218,18,22),(0xa37b02b94575e4061218bb3ffcc610,18,33),(0x204599e6480993ac62c45f64432e7c,18,46),(0x7789306917bfa73a26d9d4a1035e70,18,47),(0x304154aab85f7b3d0c6cc9bf02193c6,18,48),(0x555cdea5eda7fa8e23fb89612ee0a,18,49),(0x9f49c6ffac16f8cf9ba4a9051c73a,18,51),(0x2c8ed4f9149412014c189f82ef10a2,19,43),(0x5372029ed25cb2e2ff41504e81968c,19,46),(0x64e723ad96d762624676f79c0adb14,19,49),(0x1c3d4d7f0bdec7392357e216997aa,20,39),(0x34f66b1d86f87d4b2c12019fd7c9b0,20,46),(0x8e8a1a7cc0d83c36748a065029f6ce,22,47),(0xc03bff78785270168e1f6cea42233e,22,50),(0x26773061c683b43ee8680be496207d0,22,53),(0x1084c14c68b3f4283be0cd5494cc520,24,34),(0x73f4b795c6b6e08edc4a8b0bd33f28,24,35),(0xa739dddc808ad736e682fef50ff1f0,24,46),(0x1251547f9ee44a7045c6f6bca215cca,24,48),(0x6a58013042c670eb51e845467c8020,25,53),(0x910bd7f52301366b57df5a9fd240ae,26,46),(0x6f619cf6107965270a59ae54e6524a,29,50),(0x1c822fda8fa9eec2bd1a5071d85cd4,31,34),(0x19b4bf746950ff0bef33bc1339a3f50,31,46),(0x641c2759dac225b3f3eaf4e15ec2a2,31,47),(0xe5fbaf1493b54596ce4b9bb5e1e2b4,31,50),(0x1e299c661b5882fd7a9dbf23acbba72,33,46),(0x81712fb7e453d2e777c9c2ac960dd4,33,48),(0x782ff7657a752fefc1b18e536614da,33,50),(0x2fef6c5dc35e042aa0ed0f11b7d986,33,53),(0x176fdeb5a55f9134fa58c4dbf9fff68,35,43),(0x1579bacb3c5f7d559166bd19aad65fe,35,49),(0x6502fd38956feeba0ca4a3b32e4a2e,35,53),(0x314e779093c09e0ce6efb0619ea95c,36,39),(0x29ad5f1d66db40cad034c31cacc489c,36,48),(0x620670ea53368b6fe127263dc44938a,36,49),(0x90a4340bb6e11272cef8b899d01d52,36,50),(0xca87695875a134d601c8975077c26,39,46),(0x215a8950a1d6994b19cb14367fe7cf,39,49),(0x2e283f4ab6894c90bd21c21bb1e0e,39,50),(0xba722132894b44c3b41bca251e9723,43,46),(0xb0e992553c93c578ec5ce0b31ed1ce,43,48),(0x1cb724272dc793eba8fb9318164af5c,46,53),(0x60acb05bdfa81106730dbc3408aa5f,47,52),(0x413af656a9d0ec0099cca506e1c58ef,47,53),(0xc361d2999c94d8b4c4ad3e87e9afe2,48,49),(0x106853ec9fc4218f625c4ba2df77c4a,49,51),(0x85b8a3d93ee8b668f75a1d3fc9b543,51,52),(0x1d97662c9d37c6659db389a3fc2909f,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x4c92bc3c6e4ef383770fc0eb24934,![2,4,-2,-3,3,-4,2,-1,1,1,-2,0,0]),(0x10523fde7f417cb88c208a0c75bc,![11,14,-3,-40,12,-12,11,-14,8,8,-9,12,14]),(0x97342673b494b268b3fc645b81a8,![0,1,-35,-40,37,-4,-2,-12,24,21,-27,-14,-6]),(0x4878d34c4afabc42394daa563f3fac,![1,4,2,-2,-1,-3,2,-1,2,-1,0,4,-2]),(0x2f2ba2224b1039c68adb872b3b18,![38,6,8,9,19,-24,-38,-8,-29,13,18,40,15]),(0xf80216c01ea93535a72b15736fa4,![29,3,12,-8,40,-7,1,-16,15,-34,-27,-11,-23]),(0xaeea5df591e51e841a6aadb1f78470,![2,0,-4,-3,0,-2,3,0,-1,2,1,0,0]),(0x7d044464569b5f221c1068e08530,![22,34,32,-40,-17,10,-15,14,-14,9,-20,-13,30])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15699 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15699

namespace W113Vega13.C00.N15702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2b2ac74391d46,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013002]⟩,⟨2,0x153fd0e6f982a,0x110101020111,[.raw 2 0x35ddfd5 23 0x5370a340532052c0221021d041a02150f110130020304]⟩,⟨2,0x24405e2441f2,0x120101010001,[.raw 2 0x37dddfd 26 0x134026e3737333731373002271420141a40161414140d028915]⟩,⟨2,0x8350819b818e,0x110121000110,[.raw 2 0x35ddfd7 36 0x143737363732372f142c012a012706211a1f081b16190e18081401af1b01300203020006]⟩,⟨2,0x19293e0674b2c,0x110121000111,[.raw 2 0x35ddfd5 28 0x37343732372d052a1c21321f061b1c191618060f01fa150130020304]⟩,⟨2,0x72b882240d66,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x1bec2229f6b5e,0x1021010101111,[.raw 2 0x1f77755 22 0x12a01290128012701261421141a461601af11013602]⟩,⟨2,0x41c0b02e9f16,0x1001010121111,[.raw 2 0x1f77755 20 0x12a012901280127012614215a1a01af0f013602]⟩,⟨2,0xc8ad9aae154e,0x1021010101110,[.raw 2 0x1f77757 26 0x6e3737333731373002271420141a40161414140d028915013402]⟩,⟨2,0x26ad0cef81796,0x1021010100110,[.raw 2 0x1f777d7 25 0xa37053205310f30052c021d061602150a0114130134020304]⟩,⟨2,0x1f05175c45ad8,0x1001120111001,[.raw 2 0x1f5f57d 25 0x5320a300a24021d0218021702160212140314000f15012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15702.length) := [(0x3011d65908000e,0,47),(0x15573ddd725b14,0,50),(0xfdb99ae61c8fc,0,51),(0x215e5192a3fecc,0,53),(0x67bd9783b2e04,1,14),(0x7893b9f59c0840,2,34),(0x12570b99ad94a0,2,50),(0x219447c9fa1498,3,12),(0x317b7679ee218,3,24),(0x4c256966e90b10,3,36),(0x421f8592d2b08,3,48),(0xea12276c21990,3,50),(0x704e4b042ccdc,11,31),(0x4b1ef40ceb6c8,14,19),(0x50cd227da62b8,14,22),(0x664eb980f278,14,31),(0x658f776688c8e,16,55),(0x3b72d5781830,17,17),(0xcedb1be48311c,17,34),(0x160deb2fbf944,17,44),(0x212731309a57a,17,50),(0x514bdf12f846,17,55),(0x6b3daeb4fd1c,18,18),(0x26213c91f548,18,29),(0x16cf7a6e966940,18,36),(0x59d32075eb14,18,39),(0x4c713b4e97012,18,51),(0x317b9e14d2d4,19,42),(0x444a5f916df04,19,43),(0x23e3364b36c30,19,47),(0x1bd452a3f948a,19,49),(0x32f8bddaea7e,19,55),(0xbc978f43e2c8,22,22),(0x1e4b11e746b42,22,47),(0x7a6d292026152,22,48),(0x8ce7fd7b7595c,24,36),(0x143bbd6faacf4,24,53),(0x7a7ae7bbb7636,24,55),(0x214517d51ad8a,25,55),(0x1ee3d695fadc,26,26),(0x111297e45b7c10,26,34),(0x10ef43c9063c06,26,48),(0x8f568faae52c0,26,55),(0x135db26dfc608,27,35),(0x1892292e5d50,27,47),(0x64840adacee,27,48),(0x59f37c0a38648,29,36),(0x8f738c677fa2,29,44),(0x27db14121ebc6,29,54),(0xbec7b79b9784,31,34),(0x15cfe16556fbe,31,43),(0x97dcdf10538e0,31,47),(0x4d32d22c2352c,31,48),(0x1bfcddb7d1c92,31,50),(0x65b2c26b3ce74,31,54),(0x2f251c4430f84,31,55),(0x444a5f916df04,33,50),(0x288fd310fbcfc,33,54),(0x3b939d1c10936,33,55),(0x6789ad0c00fe6,34,49),(0x329378ef258ae0,36,36),(0x40d40c8327f61a,36,49),(0x4e159829fee32,36,53),(0x1b6aa24006dbb,39,49),(0xa387bec41f42,39,55),(0xe593b76ef5,42,55),(0x2f5034379c6ef,44,51),(0xdbbc64621b35f,44,55),(0x11f93bc804ed45,47,55),(0x17335af3f0ac56,48,49),(0x76f5186592597,49,50),(0x9c5a5baefa3b0,49,51),(0x4e1e4c30acd1c,49,54),(0x10ae15f7b73c4,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1df010a054f24,![4,-3,1,4,-2,1,0,0,-1,-1,2,0,-1]),(0x74efd09a2560,![4,3,0,-3,0,-3,0,-1,-1,0,3,0,-1])]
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
theorem conclusion : AffineWireTree.Solves t15702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15702

namespace W113Vega13.C00.N15704
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15704.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x338805e6a23da,0x120101010001,[.raw 2 0x37dddfd 23 0x134020536053305300a2f052e0c16041404110a011e13]⟩,⟨2,0x2da74432388b0,0x120101011001,[.raw 2 0x37ddd7d 12 0x1350200040131020c020106]⟩,⟨2,0x466603c3a0fbe,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13802012d020c020306]⟩,⟨2,0x2e767b50cb2da,0x1102111000,[.raw 2 0x3f5f57f 10 0x138020304012d020c04]⟩,⟨2,0x341000f9800,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x138020c04012d020304]⟩,⟨2,0x63f6945014ee4,0x1001102111000,[.raw 2 0x1f5f57f 10 0x138020c020306012d02]⟩,⟨2,0x834d90610ba0a,0x120101010000,[.raw 2 0x37dddff 22 0x13602012a01290128012701261421141a461601af11]⟩,⟨2,0x20532a54bf6ca,0x120101011000,[.raw 2 0x37ddd7f 21 0x13502053405320531021a0416021502130a0c0f11]⟩,⟨2,0x5362fb1d4b482,0x1001010120000,[.raw 2 0x1f777ff 20 0x13002012a01290128012701265a21141a01af0f]⟩,⟨2,0xf5eeb8d42158,0x1021010100110,[.raw 2 0x1f777d7 12 0x131020c0201060135020004]⟩,⟨2,0x1a5dcf14638b6,0x1021010100111,[.raw 2 0x1f777d5 21 0x53405320531021a0416021502130a0c0f11013502]⟩,⟨2,0x7d5fb684d90e,0x1021010101110,[.raw 2 0x1f77757 23 0x536053305300a2f052e0c16041404110a011e13013402]⟩,⟨2,0x5afe113aadda,0x1001010120100,[.raw 2 0x1f777df 12 0x13002020401350201020006]⟩,⟨2,0x2214a99747ae6,0x1001010121100,[.raw 2 0x1f7775f 12 0x13002030202060134020104]⟩,⟨2,0x14348aee4f7b0,0x110101021011,[.raw 2 0x35ddf75 12 0x13502010200060130020204]⟩,⟨2,0x178b33c4f4ade,0x1001120111000,[.raw 2 0x1f5f57f 23 0x535053305320530052b0a240418021604120f13012d02]⟩,⟨2,0x61abf52cf82f8,0x110121000111,[.raw 2 0x35ddfd5 28 0x37343732372d052a1c21321f061b1c191618060f01fa150130020304]⟩,⟨2,0x492e8a5c62b2,0x110121001110,[.raw 2 0x35ddf57 34 0x37366e33373201a52f6e2e0f27542101c21f121e16195418120d05ee190137020c04]⟩,⟨2,0x15bd708393d5c,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013002]⟩,⟨2,0x21b03e2835e2,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013002]⟩,⟨2,0x8f3f895bb960,0x1110010201110,[.raw 2 0x15f7f57 14 0x1320223020c0203080138020004]⟩,⟨2,0x28e8a29f4ef4a,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d020138020c020306]⟩,⟨2,0x53bd6a7197fbc,0x110210001110,[.raw 2 0x35f7f57 12 0x1320203040138020c020006]⟩,⟨2,0x44c1b3e0c9dc,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c040138020304]⟩,⟨2,0x45bf3868273da,0x1201110000,[.raw 2 0x3f7d5ff 12 0x138020132020c0203020008]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15704.length) := [(0x9459c3058a488,14,14),(0x1304580111c4,14,19),(0x4b9eadb7d0abc,14,43),(0x21532ce0b380e,14,47),(0x2124003ca5d94,14,51),(0x72da59aec1c8c,16,17),(0xa93e4fdb2437a,16,50),(0x5b2b21599a898,17,17),(0x6b46819382264,17,19),(0x4e86ce09ca074,17,44),(0x3fac943ed6bf0,18,19),(0x12826e81f0ea54,18,22),(0x29c4a1f688c94,18,25),(0x35bb048e568,18,32),(0xaf45d16fba578,18,33),(0x18d326419f9b80,18,34),(0x12ec6d724f4a50,18,35),(0x4f9da30fdaa80,18,52),(0x2f06cf21e46148,18,54),(0xc49b4233900ee,18,56),(0x6376c40c9e4e4,19,29),(0x1d88e28fa3d3c,19,33),(0x3e58faecf737c,20,36),(0x10343776d05b0,20,44),(0x122f49ddc3d648,20,54),(0x896c995431a9a,21,50),(0x4004d6e84f1e20,22,34),(0xd0b23ba9afb0,22,35),(0x215c8a196d982,22,39),(0xf2443b39148,22,42),(0x4612a7b7421e6,22,47),(0x9d0ff6712fc0,22,49),(0x2440d3ed755dfc,24,35),(0xe0165e3752648,24,36),(0x5ee8c3cf95c10,24,47),(0xfbd7d2d6c0f94,24,48),(0x12cc59d4350608,24,53),(0x439d3fe7251b8,24,55),(0x49ec0b3266b98,26,33),(0x8cb1d0e01f8f2,26,50),(0x3578d54aa29ae,27,47),(0x396e27356c3820,29,35),(0x1daf028b0b546e,29,47),(0x1193e437216c48,29,54),(0x16b20176bd87c,29,55),(0xa739eb3b8432a,30,50),(0x132b52f20acbc4,31,36),(0x52eec8e49eef0,31,49),(0xfdf3825b82116,31,54),(0x2b3a154635668,33,33),(0xd52dc4c9af4c4,33,46),(0x148bcffe3abca4,33,50),(0x139a6d18c30748,33,54),(0x2fecce7d4005c,36,39),(0xf42ad6290eaa,36,40),(0x3482c31053cd72,36,46),(0xfc9628ef1d0,39,56),(0x15c5d3839d3a5,42,56),(0x205d5afe4a700,43,43),(0x288b8862b116da,44,50),(0x1266d4e6f8e632,45,50),(0x7672aa7b4cf04,47,50),(0x1c0ba79720ff74,49,56),(0xf648aee98cedd,54,56)]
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
theorem conclusion : AffineWireTree.Solves t15704 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15704

namespace W113Vega13.C00.N15706
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15706
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15706.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x36cdd958ab2b,0x210010001111,[.raw 2 0x3df7f55 24 0x13902030464366430022a0128022732130a123211029311]⟩,⟨2,0x84a0f9613fba,0x210010000111,[.raw 2 0x3df7fd5 27 0x13902193601c833193001c82e0628092746136e1201961106b913]⟩,⟨2,0x44fa344e2b8c,0x120101010001,[.raw 2 0x37dddfd 23 0x134020536053305300a2f052e0c16041404110a011e13]⟩,⟨2,0x23429e70c358,0x120101011001,[.raw 2 0x37ddd7d 12 0x1340203040131020c020106]⟩,⟨2,0x19114631492c,0x100101211100,[.raw 2 0x37ddd5f 10 0x12c020304012b022204]⟩,⟨2,0x1df110a82a9c,0x1001010121001,[.raw 2 0x1f7777d 14 0x137020c02030601360202020106]⟩,⟨2,0x3c09bcc42b2,0x110101020111,[.raw 2 0x35ddfd5 19 0x539053604210218021502130a0d0130020304]⟩,⟨2,0x15f9fd9523d7,0x110101021011,[.raw 2 0x35ddf75 25 0x5390a350533052b0a2404210216021302120f130130020204]⟩,⟨2,0xbe9ce69269d,0x110121000111,[.raw 2 0x35ddfd5 28 0x37343732372d052a1c21321f061b1c191618060f01fa150130020304]⟩,⟨2,0x1786f309ec,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013002]⟩,⟨2,0x144b259f203b,0x1001020111001,[.raw 2 0x1f7f57d 33 0x137020c0203067d3601e1327d2f642c642b032a07273221461f32193218048d17]⟩,⟨2,0x3f53729c4cbd,0x1201101111000,[.raw 2 0x1f5d57f 27 0x193601c833193001c82e0628092746136e1201961106b913013902]⟩,⟨2,0xa4f5675c11a,0x1001120111001,[.raw 2 0x1f5f57d 29 0x143819370533052e052b2824061d0a180617041604140a123219012f02]⟩,⟨2,0x1cb2cc6cab29,0x110121000110,[.raw 2 0x35ddfd7 33 0x7d3601e1327d2f642c642b032a07273221461f32193218048d170137020c020306]⟩,⟨2,0x75ec316e0d07,0x120101010000,[.raw 2 0x37dddff 22 0x13602012a01290128012701261421141a461601af11]⟩,⟨2,0x221e06c57363,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13002012a01290128012701261421461f141a01af11]⟩,⟨2,0x1d8d1dd43fa6,0x1001010121000,[.raw 2 0x1f7777f 19 0x1300203040539053604210218021502130a0d]⟩,⟨2,0x35fcc5c6253c,0x1021010101110,[.raw 2 0x1f77757 23 0x536053305300a2f052e0c16041404110a011e13013402]⟩,⟨2,0x117657520448,0x1021010100110,[.raw 2 0x1f777d7 12 0x131020c0201060134020304]⟩,⟨2,0xf4288126c2e,0x1021010101101,[.raw 2 0x1f7775d 14 0x131020c02030200080136020104]⟩,⟨2,0x14f81be8ec1,0x1021010101100,[.raw 2 0x1f7775f 27 0x131020c0203060539053605350a240221021d0219021602130f13]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15706.length) := [(0x11417458826da,0,25),(0x55a075eb9c4a8,0,48),(0x305c10608d1ec,0,51),(0xd9d4a6019cbc,1,17),(0x11a9bbd3ae48,2,39),(0x19de36f672b35,2,51),(0x4b8f7edad460,12,22),(0x1b7d7c464dce6,12,26),(0x11012b2a002,16,17),(0x5f31b6039500,17,17),(0x7d7d6f6c0a28,17,19),(0xfccb73c5c790,17,36),(0x11227bd0efa8,17,39),(0xa104c2aa41b5,17,44),(0x85f38d0a1ed0,17,57),(0x110fdf1245b3c,18,22),(0x3f1e5cabc82a,18,33),(0x1a8b9fd0a7b0,18,34),(0x37948b6a9116,18,35),(0x1bcc4cf2a777,18,52),(0x17e5b9ae4912d,18,54),(0x643b0fef542b,18,56),(0x188ac2ec6b6a,18,57),(0x614ca79a4406,19,29),(0x8953af466121,19,43),(0x513ff04b34d,20,39),(0x3ce0ec2ea5c,20,42),(0x755c10aafb3b,20,49),(0xc87c9409f1b2,22,36),(0x2045cec09b65,22,39),(0x730e382b683f,22,43),(0x77b9ce3b6c8,22,54),(0xfc61e771c960,22,57),(0x5b4081753894,24,35),(0xc259e20ec398,24,36),(0x7cd7ad8eb203,24,53),(0x8ad1ba89faf5,24,55),(0x13e6c04479b0e,26,36),(0x8953af466121,26,57),(0x99ecff8aea04,27,35),(0x3695a7887ac,27,36),(0xf2f2953c89d7,27,43),(0x961ee90f15f1,27,47),(0x180a04dd879c,27,51),(0x84bfc2d56572,28,36),(0x119dd0b6f92e,29,29),(0x49aea7d0f5da,29,43),(0x11a0099d535cc,29,44),(0x2a6077eea01f4,31,36),(0x3203faac4bb9,31,43),(0x63a47b9abc84,31,47),(0x1a19b148d872,31,49),(0x1041bb069c24e,31,54),(0x8262730f294c,31,55),(0x1ae4a3f2f36b1,31,57),(0xb6b8de585e78,33,36),(0xf3cbd8f21726,33,46),(0x8caf16a5efe0,33,50),(0x7c4b779e44ec,33,54),(0x46534071671b,33,57),(0x9181235ab1e,36,38),(0x3cacbf1b7df0,36,39)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t15706 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15706

namespace W113Vega13.C00.N15707
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15707
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15707.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x7c126d2f9d6e,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13902012d02]⟩,⟨2,0x6ce20b76be8e,0x120101010001,[.raw 2 0x37dddfd 23 0x134020536053305300a2f052e0c16041404110a011e13]⟩,⟨2,0x152d04ef534e,0x120101011000,[.raw 2 0x37ddd7f 21 0x13502053405320531021a0416021502130a0c0f11]⟩,⟨2,0xed996e0997a,0x1001010121100,[.raw 2 0x1f7775f 23 0x13002030202060538053614240a230221061d0219140f]⟩,⟨2,0xb47169ff7f0,0x1001120111000,[.raw 2 0x1f5f57f 27 0x53805370a350a3305320a300a2b14240818041408122317012d02]⟩,⟨2,0x16a09e82d426,0x1021010100111,[.raw 2 0x1f777d5 21 0x53405320531021a0416021502130a0c0f11013502]⟩,⟨2,0xd6cbde1889a,0x1021010101111,[.raw 2 0x1f77755 22 0x12a01290128012701261421141a461601af11013602]⟩,⟨2,0x29ef1a4b18be,0x110121000111,[.raw 2 0x35ddfd5 28 0x37343732372d052a1c21321f061b1c191618060f01fa150130020304]⟩,⟨2,0xeee4f24745c,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013002]⟩,⟨2,0xc3d327cb7e1,0x110101020011,[.raw 2 0x35ddff5 23 0x538053614240a230221061d0219140f01300203020206]⟩,⟨2,0x26a6babd5128,0x110101020111,[.raw 2 0x35ddfd5 23 0x5340532052c0421021d021a02150a0c0f110130020304]⟩,⟨2,0x2ceeac4baf29,0x1021010101110,[.raw 2 0x1f77757 23 0x536053305300a2f052e0c16041404110a011e13013402]⟩,⟨2,0x29672f1cc248,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013902]⟩,⟨2,0x2cfde0f4862e,0x110121001110,[.raw 2 0x35ddf57 34 0x37366e33373201a52f6e2e0f27542101c21f121e16195418120d05ee190137020c04]⟩,⟨2,0x19f8dc56f37b,0x110210000110,[.raw 2 0x35f7fd7 8 0x132020139020004]⟩,⟨2,0x2e0efa78db2e,0x1021010101101,[.raw 2 0x1f7775d 14 0x139013801310200080136020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15707.length) := [(0x2805c87fba449,0,51),(0x532c5fb91f359,0,54),(0x812028e035d68,0,55),(0x9d89196baf4,1,17),(0xdd3e50bfa96b,2,47),(0x22c35dce55d22,2,50),(0x1869f6ac9d876,2,51),(0x5ce3987f4f8b9,2,56),(0x4ea677fe5bfe8,3,12),(0x1154e4b1b30,3,18),(0x8c9a4870e38e8,3,36),(0x1024053552972,3,54),(0xab6cfd15eefe,3,56),(0x254e58279144,12,31),(0x7ae35fe68a1c,14,19),(0x1273976ee944,17,17),(0x29b60098c85a,17,19),(0x1cec70acb2aa4,17,34),(0x6c55417ea448,17,36),(0x60bc5e49b0d,17,39),(0x958269357137,17,44),(0x2155fe1acc08,17,56),(0xb120d3a1c9da,18,22),(0x3dee66aea3c0,18,34),(0x5482892e88ac,18,36),(0x635f4bf914c,18,39),(0xfc1af6151dba,18,53),(0x59f5e02afbbd,18,56),(0xfac961350f04,18,57),(0x3455d972ff02,19,29),(0x13d601e44234,19,33),(0x8ee7abcbcb5f,20,49),(0x259f81f3ca32,22,34),(0x13dbc0124081,22,39),(0xc0b6bc32ef3,22,42),(0x200415a61065,22,48),(0xb45e98d9791a,22,56),(0x17730cd5b34e,24,34),(0xf9d71dce0646,24,35),(0x1532af3380258,24,36),(0x721d6a7ae0dc,24,48),(0x8ee7abcbcb5f,24,54),(0x399885b5c325,24,56),(0x61b3bbafe247,26,56),(0x1b7d4f42e7d95,27,47),(0x131552b6e84a,29,29),(0x59a5e383d258,29,35),(0x25297a1dbdac,29,43),(0x5893b10cf0ab,29,44),(0xc0f299f0f751,29,47),(0x4dd22535ee3c,29,52),(0x898f9c3a9cf,29,54),(0xd8cc9191c0d,29,55),(0x90331edde596,31,36),(0xa705c7d07f13,31,50),(0x1c2201b8c24a5,31,54),(0x610fb3cfaee4,32,36),(0x1f27ff52b1d12,33,36),(0x4bbe24103be5,33,44),(0xecea312c565b,33,54),(0xcc2f41ee3cbf,33,56),(0x4248a41e4310,36,39),(0x1324a776be3de,36,51),(0x14a0c5d169ea5,36,53),(0x15a9a3ca30ffc,36,57),(0x238f54d61f017,44,50),(0x1e88fe05ac247,44,57),(0x1258e314391ea,49,50),(0x175f39e4abfba,49,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t15707 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15707

namespace W113Vega13.C00.N15708
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15708
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15708.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0xe8204bd3f3b6fecd0021f4dd4,0x1021010101110,[.raw 2 0x1f77757 23 0x533053105300a2f0a2e0c160414041114012313013402]⟩,⟨2,0x5ffd8e4c194b67f0e69e5f646,0x1021010100111,[.raw 2 0x1f777d5 19 0x534053205300616021502130a020f0f013502]⟩,⟨2,0x795862e75ba30a229ca106d06,0x120101011001,[.raw 2 0x37ddd7d 14 0x13601350134060131020c020106]⟩,⟨2,0x82dfa3a8d579c2770d7c3b956,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013002]⟩,⟨2,0x135b00c181d8def81923e3758,0x110101020011,[.raw 2 0x35ddff5 14 0x134020104013601350130020208]⟩,⟨2,0x14bd0dd3fd886b857be212510,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013002]⟩,⟨2,0x312dd61c41c6ce22614e3f45a,0x110101020001,[.raw 2 0x35ddffd 23 0x1340205330a300a2f052e02210a1a041404110a011e13]⟩,⟨2,0x2d975200c25e3c6413fe26188,0x110121000111,[.raw 2 0x35ddfd5 30 0x37343732372d052a1c21321f061b1c191618060f01fa1501360135013006]⟩,⟨2,0x379417705131dfb18da47640,0x1001012100111,[.raw 2 0x1f777d5 10 0x136012c012b06013502]⟩,⟨2,0x1e8fd87a52102457548bb0620,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201360135012c06]⟩,⟨2,0x9e43962c830db0433088ef450,0x1001120111001,[.raw 2 0x1f5f57d 27 0xf3605350f34053305320530052b0a240418021604120f17012f02]⟩,⟨2,0x93ea7f2b18f5c916a951e730,0x1001120111000,[.raw 2 0x1f5f57f 23 0x535053305320530052b0a240418021604120f13012d02]⟩,⟨2,0x2a5fd145e61035a9544d0486e,0x1001021111001,[.raw 2 0x1f7d57d 14 0x23601350134013002060a013202]⟩,⟨2,0x3d43f3ee0fbac189dd3be20b0,0x110120001110,[.raw 2 0x35dff57 16 0x1360135013206013601340130020608]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15708.length) := [(0xc78da41bde4b515a98f5e6f3ce,0,47),(0x37d66cf49888f446439506beb4,1,14),(0xc674a632447a24bfb3772ff08,1,49),(0x1273c929acd18d1ad80ac74f12,1,52),(0x87e2b98cc8350714bb0fb0092,2,46),(0x189e09edc061eafe8eb4d654a0,2,53),(0x2e1988092ac686e004f6fe49d6,3,44),(0xfe8e429ebdf2980a817b160300,3,46),(0x101d6a6209cb97f9a512192342,3,48),(0x27aab0a4925651020bfc928b9e,3,49),(0x4c69b1e7a665df419751e3aa66,3,50),(0xf11121a5ad0846071942a85c,12,17),(0xcb71efb686bb377c816e8f74,12,20),(0x36964130611989b4b2a9b33b4,12,22),(0x787f075150b09b1495cef55c0c,12,33),(0x3e9202dbd4196a9317ecf28ca,12,39),(0xc7f7f0f60b5a0431813e21fe6,12,53),(0x18c379fb3ebfc186e375f367284,12,54),(0xf6ae62c3c5d82923b4b427d4c,14,19),(0x1483241aa6975aade20afbba40,14,35),(0x11b0e95e0d22275f6367f8a18,14,36),(0xc77b96349526573df9b82ee62,14,47),(0x19f087169721b7952ccd62e92,16,49),(0x3908ccc30f2481161e35deab1c,17,34),(0xa0567c2a1647766e457a3772c,17,35),(0x3ee386140720eae12157ca9738,17,36),(0x22f55ce92365127b6521f9206,17,39),(0x141f372d548241f6c5de30517e,17,48),(0x8432b95d153b5a48f07022180,18,22),(0xd2507412dd87784ce371fd750,18,33),(0x3c2fe4dbd828066451875f21a,18,43),(0x521bc095ad5d5c55c757722708,18,48),(0x4160bc7a1feb8f3bef50bac68,18,50),(0x778e05086d13488f8ebabe384,18,51),(0x3f3307eae3e512ad355ac1d54,22,36),(0x9ec8edb386124d21b88e4b63e,22,47),(0x17e2723ebed0a3e334b0911e36,22,50),(0x1699a2aaaeec605b54d735e21c,24,34),(0xf1cfc70432278b75bbf259448,24,35),(0x185abc1a75aead65baf50c6198,24,36),(0x18bd1d88f2ed5edb297f6f71f8,24,48),(0x44a2fd61a2288b4e735379458,26,36),(0x3a00fa896e5475c2975d44508,29,52),(0x186ec64aca4745ef60a2bb45e,33,48),(0xe8c123ac46200bec2277c0450,34,50),(0x377043ac07467b834223168458,34,54),(0x3ac4657a03d083c4ff5d501f92,35,49),(0x79880ac599cb11878bce8c3c94,35,54),(0x43780587f3db08fe6b439d50b2,36,46),(0x3a5c6e2c4fdb9a015192aa173a,36,48),(0x60c3e20a971e79860551b68c72,36,49),(0x124f6b3c0f0649863c59720bfe,36,50),(0x8f3fe7d5ae3cc6ff6fa1101ce8,36,53),(0x26a2b5753c78bde9fa87792a20,36,54),(0x1c797f0c14e3a29188bf92bae,39,49),(0x2befd12fcecb22142161222a3,39,50),(0x1e4b817b09adc4a45f4dc1dc6,39,54),(0x65f8ec8cead70c25aa350cd14e,43,48),(0x16daa9b0b737b8df82e31db4ef,43,52),(0x4e0afc6b5ba1acf26146b0417c,44,53),(0x1350d52a0dae48de2847bc3d9b,46,49),(0xb368690efc139eff71cbce66f,46,50),(0x3971a4d3a6231590c4bee8ed86,46,54),(0x1b198113931e5129539265d6c,47,49),(0x49b361707a7d3d80bef00e90ff,48,54),(0xad7e8331825caaff6c2043acf,49,51),(0x426262ec116124a5bec046fe06,49,54),(0x1549f978cac2e98deb5d52516,50,50),(0x4f55c4104b2276d89b612f2e1,50,53),(0x32954e4567a96708bc0b291c35,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2dd8b18ac0a30a0a3d07923e8,![3,-3,0,4,3,-4,-4,2,-3,-2,2,3,0]),(0xc0fee93e8134056179d537d68,![1,1,2,1,4,0,-1,-2,2,-1,-4,0,-1]),(0x211c6b9743b8a88234792d4,![3,-26,-37,-17,23,-5,-2,17,16,-25,-2,-40,-13]),(0x71b46c0bbaa8cef040e064f14,![2,-2,-2,1,2,2,1,-1,-3,4,-3,-2,3]),(0x5db59277d4a3057d67f3690,![10,-28,16,38,-10,-6,16,7,-31,-40,29,1,15]),(0x97d9a4e58a61a8779c850f8,![15,25,14,-32,-30,-6,40,-3,-16,10,5,8,26]),(0x5f56ea495a513f559ca71e0,![20,-2,40,26,6,-3,-4,-13,-10,-30,2,24,-9])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def width : ℕ := 125
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem conclusion : AffineWireTree.Solves t15708 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15708

namespace W113Vega13.C00.N15713
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15713
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15713.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x37f7ba69e0f12c7ff2a,0x1001010201110,[.raw 2 0x1f77f57 27 0x136020f320a3105300a2e142d052c28241e22061d021c02121917]⟩,⟨2,0x9c06b523245bec1617c,0x1002010101110,[.raw 2 0x1ff7757 27 0x136021e3423310a300f2e0a2d052c14240221101d021c28003717]⟩,⟨2,0x1aa39ecb782f4c11510,0x1001010120001,[.raw 2 0x1f777fd 27 0x13002000414361e300a2f0a2e01270a241e210420061d02183715]⟩,⟨2,0x315ad9e9c4eab3377a6,0x1001020111001,[.raw 2 0x1f7f57d 32 0x130020302000608812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,0x40329f952558441c980,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13502012d02]⟩,⟨2,0x7d4e1595f0768c22940,0x1001102111001,[.raw 2 0x1f5f57d 21 0x535053314321424021d0417021402131e11012f02]⟩,⟨2,0x1f0fddfc73fdc8df9fc,0x1001020110001,[.raw 2 0x1f7f5fd 21 0x1300200040536052f052e041f021e021d02180f0f]⟩,⟨2,0x9c257fb83ac7f7ab84,0x112101010001,[.raw 2 0x35dddfd 27 0x1e3423310a300f2e0a2d052c14240221101d021c28003717013602]⟩,⟨2,0x23cc624c94f9a9e3b80,0x1001010120000,[.raw 2 0x1f777ff 20 0x13002012a01290128012701265a21141a01af0f]⟩,⟨2,0x1a0bccf6512b583dad0,0x110121010001,[.raw 2 0x35dddfd 27 0x53405311430052e0a2d14240221041f021d021c0a000f17013602]⟩,⟨2,0x4e12bfdc1d63fbd5c2,0x1001001211001,[.raw 2 0x1f7dd7d 31 0x1320205360a310a30142f0a2c28243c22021f021e081d061b021a0a10371b]⟩,⟨2,0x7d54cbae49fc23c176,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0x6ba6552a70db780dc,0x21010100110,[.raw 2 0x3f777d7 10 0x131020104012e020004]⟩,⟨2,0x382ab2dc048470c9c02,0x21010100111,[.raw 2 0x3f777d5 25 0xa360f31052d0a240a220221041d0219021614001415012e02]⟩,⟨2,0x939d1a1eb1615a004a,0x10210100110,[.raw 2 0x3df77d7 10 0x1310224020106013402]⟩,⟨2,0x20e87c4374af9105f3a,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15713.length) := [(0x1acfa29c8945f936ee84,1,53),(0x7af966163b43d30b98,3,42),(0x190c0e481dec9586a950,11,14),(0x4d879cfdfb60a800566c,12,26),(0x9707d66c53c4b49ed78,12,33),(0x14a0df3be471395d0e8,14,29),(0x5bd827c991574376b28,14,34),(0x987e86afb165a043b34,14,35),(0xf64c8625b8104df0a3c,14,43),(0x5c3d8797532b9b31286,14,45),(0xfa60e14468b21c4ca64,15,34),(0x64ca94ad6b29cf73868,15,50),(0xc28f0ea542bacb34ca,16,46),(0xc28f0ea542bacb34ca,16,51),(0x1879d614ea0723ff000,16,52),(0x5bd827c991574376b28,17,35),(0x5c2b62250575f920872,17,54),(0x27c8b1bf4ff68dbe6ac,18,18),(0x13267ba766650869bce0,18,46),(0x89e3ac453a6d944faa6,18,49),(0x896d5baca95ca025d32,18,50),(0xa24afac1579b206a5e2,18,51),(0x99484e55217bae7866,19,51),(0x444ae2e16d9c5baf146,21,48),(0x6457dc2017a42d54848,22,46),(0x70f38597bf557c26d32,22,50),(0x1fdebdd62d8cc051518c,24,35),(0x8bc3a657f6964f78f6c,24,36),(0x711a5614184d8e3fe14,24,47),(0x8617cf6542d3139a6fe,24,54),(0x2cbc9cd6729105c3f22,25,48),(0x114f9ac0e627ac273e7e,26,48),(0x9be90528045259897da,27,48),(0x15015c63967e66f8f59c,28,36),(0x1bb4cdacba5e1f6cf412,28,48),(0x3dae1d8741b1894fc74,28,49),(0x83d4e8540fe8f8a6ad0,29,29),(0x10b9546f73fb9efd6a8,29,42),(0xde5dd94c233f1e4bfc2,29,44),(0x1141913c7f72169640ba,29,48),(0x4b5ec5f4458cb239b82,29,49),(0x38fdb0dd8b3327decec,30,49),(0x1f946e07cd6d3f3eaf64,31,36),(0x451e004cd058e8aaef8,31,47),(0x4045110802303ae85ac,32,44),(0x588da9a2f6263d74068,32,50),(0x5d218604f0adc8776c,33,33),(0xb2438f112a35b4107fc,33,36),(0x61dded7857e01e17290,33,46),(0x854cc1ac027f90fd492,33,53),(0x359a6708716e7f843fc,34,38),(0x56f07bd960bbb0bfc0e8,35,51),(0x16169f9f0d9456863c34,35,53),(0x6ef7afbc4346a81c5d4,36,38),(0x346ce9e998943e36be8,36,39),(0x30ff8039b669a75c99c6,36,51),(0x173d05ced5dadead8d2,38,48),(0x11f03cbd83376f7bb3b,38,50),(0xc739e910db4690f416,39,47),(0x1d051ca17778619f354,39,49),(0x493adf85cbe4834985,39,54),(0x8b6d0561f0e102aced,40,49),(0xae72c12c7cc7edf91,40,51),(0x16bdfb5c27c8cea4b9a,41,48),(0x40c5aa527dff729da,41,50),(0x15dc24f5c982bde83c1,41,52),(0xb0c4f695d9fa33df6c,42,47),(0x10ec4ebc971fb21ca57,42,48),(0x29b9f38067ec860df1,42,49),(0x6012d7c15e4cfce10ec,44,44),(0x196dbee32d90451f0dd4,44,54),(0x160dbafba0a9bd8a5142,46,46),(0x240c89ab0124abac7f61,47,51),(0x1792a396a34b8c03b02e,53,54),(0x6796ab5e27876ea81cc,54,54)]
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
theorem conclusion : AffineWireTree.Solves t15713 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15713

namespace W113Vega13.C00.N15714
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15714
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15714.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,71633,0x1001010121001,[.raw 2 0x1f7777d 25 0x13002030200060f350530142f14240a230421061d0a0c1411]⟩,⟨2,74188,0x120101011001,[.raw 2 0x37ddd7d 14 0x1360203040135012f012b022208]⟩,⟨2,75411,0x110101020001,[.raw 2 0x35ddffd 21 0x1360205351e30052f01270a210c1a0a030a012311]⟩,⟨2,96861,0x1001102111001,[.raw 2 0x1f5f57d 21 0x535053314321424021d0417021402131e11012f02]⟩,⟨2,49774,0x1001120111001,[.raw 2 0x1f5f57d 27 0x5340a300a240a22021f021d0218021702160a030a000f17012f02]⟩,⟨2,35844,0x1001100111201,[.raw 2 0x1f5f57d 8 0x135020004012f02]⟩,⟨2,20712,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13502012d02]⟩,⟨2,13976,0x1102101011001,[.raw 2 0x17ddd7d 8 0x134020131020104]⟩,⟨2,0x1ba66,0x1101201011001,[.raw 2 0x177dd7d 10 0x1340201310224020106]⟩,⟨2,10322,0x1001010121100,[.raw 2 0x1f7775f 14 0x1350130012d0203080136020104]⟩,⟨2,13410,0x1001010121110,[.raw 2 0x1f77757 21 0x5351e30052f01270a210c1a0a030a012311013602]⟩,⟨2,0x3cd80,0x1021010101110,[.raw 2 0x1f77757 29 0xa351e300f2f052e01270a230821021d1216041414030a013719013602]⟩,⟨2,59848,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013002]⟩,⟨2,34389,0x110121000111,[.raw 2 0x35ddfd5 23 0x3c2d012a012946240a210a1f0e1b0a1878110130020304]⟩,⟨2,50128,0x110011000211,[.raw 2 0x35f5ff5 6 0x12d02013502]⟩,⟨2,21837,0x110110200110,[.raw 2 0x35d7fd7 27 0x530192f052c1e244622021e041d061b0218021404102d17013202]⟩,⟨2,9198,0x110112000110,[.raw 2 0x35d7fd7 28 0x8812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15714.length) := [(8662,0,0),(19491,0,1),(18035,0,2),(17059,0,3),(19162,0,4),(16779,0,5),(18120,0,6),(17603,0,7),(19447,0,8),(18358,0,9),(17557,0,10),(17611,0,11),(18213,0,12),(8454,1,1),(17480,1,2),(18142,1,3),(17767,1,4),(18032,1,5),(17845,1,6),(18582,1,7),(17226,1,8),(18005,1,9),(18772,1,10),(18756,1,11),(17974,1,12),(0x36eb4,1,14),(15963,1,42),(0x1e2ff7,1,44),(0x261e24,1,47),(0xf7d5b,1,48),(0x4d300,1,52),(8875,2,2),(18528,2,3),(16557,2,4),(19121,2,5),(18371,2,6),(18510,2,7),(18040,2,8),(17979,2,9),(18791,2,10),(17504,2,11),(18087,2,12),(9330,3,3),(16563,3,4),(20237,3,5),(18889,3,6),(17678,3,7),(18126,3,8),(18247,3,9),(18277,3,10),(16942,3,11),(0x4a20f3,3,12),(0xb89dda,3,34),(0x156528,3,35),(0x11201e4,3,36),(0x16a0a6,3,46),(0x70b6f,3,48),(0x1b9eef,3,53),(8554,4,4),(17893,4,5),(17852,4,6),(18349,4,7),(18967,4,8),(18510,4,9),(19301,4,10),(17689,4,11),(17623,4,12),(9400,5,5),(18723,5,6),(18255,5,7),(17432,5,8),(17623,5,9),(17493,5,10),(17878,5,11),(18942,5,12),(8688,6,6),(18755,6,7),(17935,6,8),(17084,6,9),(17987,6,10),(18703,6,11),(18475,6,12),(8626,7,7),(18108,7,8),(18853,7,9),(17801,7,10),(17538,7,11),(17593,7,12),(8393,8,8),(18313,8,9),(18146,8,10),(19196,8,11),(17860,8,12),(8624,9,9),(18013,9,10),(18973,9,11),(18661,9,12),(8613,10,10),(18370,10,11),(18367,10,12),(8418,11,11),(17720,11,12),(0x9c95c,11,36),(0x141a2e,11,50),(8704,12,12),(0x1dfc2,12,22),(0xf61e4,12,26),(0x1e263,14,50),(0x2f511,16,53),(41736,17,53),(0x1a7f1,19,29),(97762,19,47),(0x6e679,19,48),(0x57468,19,49),(0x1a4e2,20,48),(73019,22,48),(50594,24,34),(24653,24,44),(43718,26,46),(0xc3a36,26,48),(0x30e05,26,50),(0x4c5be,29,36),(29784,29,44),(71651,29,47),(99443,29,52),(45028,31,44),(0xcb6be,31,47),(0x97915,31,48),(31357,33,50),(0x2c728,33,52),(0x1ec93a,34,36),(0x3f2cd7,34,47),(0x238b76,34,48),(0x26e16c,34,53),(0x1e9db,35,49),(0x241235,35,51),(0x6708c,35,53),(1199,36,39),(0x2b3e7e,36,44),(0xc845f,36,46),(0xea598,36,47),(0x13fb73,36,49),(1676,39,39),(75174,39,48),(3584,39,49),(33882,39,53),(0x2852b,44,44),(0x1f4eb,44,52),(0x1f112,44,53),(0xad54d,47,49),(0xabc4d,47,50),(0xabf0e,47,51),(0x140dfd,48,49),(0x1f1a1d,48,50),(138,48,53),(98512,50,51),(0x7c524,50,52),(75132,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(645,![24,-23,7,28,18,-11,-21,21,-30,-24,-5,40,15]),(0x3d0f4,![3,4,1,-1,-2,1,0,0,-2,2,-1,1,4]),(921,![23,6,-20,-39,24,-40,-14,-1,15,10,5,11,-5]),(473,![33,-30,-27,-13,-40,21,-2,12,-9,4,33,-2,-14]),(61,![15,-10,14,-4,18,2,26,-29,-40,31,-5,4,-23]),(197,![6,13,18,-23,7,40,-30,-10,7,-14,-11,19,-25])]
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
theorem conclusion : AffineWireTree.Solves t15714 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15714

namespace W113Vega13.C00.N15716
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15716
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15716.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x81a800,0x110101020011,[.raw 2 0x35ddff5 38 0x535053014240a230421061d0a0c140f0536053205310a30052f0221021a041802110a031415]⟩,⟨2,0x56b6532,0x1001010121100,[.raw 2 0x1f7775f 38 0x536053205310a30052f0221021a041802110a0314150535053014240a230421061d0a0c140f]⟩,⟨2,0xe3db32,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013002]⟩,⟨2,0xc5c6de3,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013002]⟩,⟨2,0xcdcfb2c,0x1021010101100,[.raw 2 0x1f7775f 23 0x131020c0203060535053014240a230421061d0a0c140f]⟩,⟨2,0xe134f0,0x110121000111,[.raw 2 0x35ddfd5 23 0x3c2d012a012946240a210a1f0e1b0a1878110130020304]⟩,⟨2,0x492a13e,0x1001102111001,[.raw 2 0x1f5f57d 21 0x53314321424021d02180217021402131911012f02]⟩,⟨2,0x7435a61,0x1102101011001,[.raw 2 0x17ddd7d 8 0x134020131020104]⟩,⟨2,0x3a33956,0x1101201011001,[.raw 2 0x177dd7d 10 0x1340201310224020106]⟩,⟨2,0x36dd5d3,0x1001120111001,[.raw 2 0x1f5f57d 27 0x535053405300a240a22021d0418021702160a030a000f17012f02]⟩,⟨2,0x324297c,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x2d582cb,0x1011010201011,[.raw 2 0x1d77f75 10 0x12b0222020306012c02]⟩,⟨2,0x1ce8c8f,0x110021000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15716.length) := [(0xb0f39,0,0),(0x16115e,0,1),(0x1614b4,0,2),(0x161a1a,0,3),(0x161839,0,4),(0x1613cb,0,5),(0x161571,0,6),(0x1617d9,0,7),(0x1618b5,0,8),(0x161860,0,9),(0x16190d,0,10),(0x161c82,0,11),(0x161a09,0,12),(0xb0a21,1,1),(0x161482,1,2),(0x16134a,1,3),(0x161aa9,1,4),(0x161991,1,5),(0x161973,1,6),(0x16193d,1,7),(0x161a8b,1,8),(0x161762,1,9),(0x1613a5,1,10),(0x1616c6,1,11),(0x16167b,1,12),(0x24cc19c7,1,44),(0x6ccf7dde,1,49),(0x48e8ad3,1,50),(0xb0ba8,2,2),(0x1617a4,2,3),(0x16174d,2,4),(0x16196b,2,5),(0x16180b,2,6),(0x1618fb,2,7),(0x1619de,2,8),(0x161761,2,9),(0x1615a1,2,10),(0x161964,2,11),(0x1617c1,2,12),(0x55d2ac4f,2,53),(0xb10bc,3,3),(0x161b7f,3,4),(0x1615ab,3,5),(0x16102b,3,6),(0x1614d1,3,7),(0x161a68,3,8),(0x161851,3,9),(0x161a3f,3,10),(0x161714,3,11),(0xdb0028e7,3,12),(0x124f1c346,3,34),(0x21429438c,3,36),(0x7d73937f,3,44),(0x9d8f00e9,3,46),(0x755c1215,3,54),(0xb0e5d,4,4),(0x161573,4,5),(0x161137,4,6),(0x16151c,4,7),(0x1619cc,4,8),(0x161251,4,9),(0x161cd0,4,10),(0x16143d,4,11),(0x16160e,4,12),(0xb0d90,5,5),(0x1619cd,5,6),(0x1618f0,5,7),(0x16171a,5,8),(0x16185b,5,9),(0x1615ae,5,10),(0x1616da,5,11),(0x161718,5,12),(0xb1193,6,6),(0x161aaa,6,7),(0x161571,6,8),(0x161a62,6,9),(0x16124c,6,10),(0x161bd8,6,11),(0x161577,6,12),(0xb0c85,7,7),(0x16148d,7,8),(0x161a66,7,9),(0x1615d0,7,10),(0x161781,7,11),(0x1618c8,7,12),(0xb0b9b,8,8),(0x16175d,8,9),(0x1619f6,8,10),(0x1614c9,8,11),(0x161744,8,12),(0xb0bff,9,9),(0x1616eb,9,10),(0x161bfa,9,11),(0x16188e,9,12),(0xb0d2e,10,10),(0x1614d9,10,11),(0x1617d1,10,12),(0xb0f32,11,11),(0x1619d2,11,12),(0xb0dc9,12,12),(0xc4fe6ef,12,26),(0x5e49254,14,53),(0x2eece6d,17,34),(0x12e41794,17,36),(0x2cd4d21,19,53),(0x8308c48,20,50),(0x30aa8182,22,48),(0x1463b19d,22,49),(0x2e72459,22,50),(0x32641a6,22,53),(0x1ed8786f,24,34),(0x440098c,25,34),(0x9136c76,26,34),(0x10a5b588,26,46),(0x17970ec8,26,47),(0x226b4336,26,48),(0x29f2aad,26,49),(0x5cb69b7,26,53),(0x9262912,26,54),(0xae6901,27,50),(0x5733c1,29,36),(0x49f44b7,29,44),(0x992ccee,29,50),(0x32069e44,29,53),(0x1bcab1c1,31,34),(0x10c6f39e,31,46),(0x1848f2e8,31,47),(0x477a9a9,33,34),(0x5918a6d9,34,36),(0x3f515020,34,44),(0x6b49301b,34,47),(0x98cfebaf,34,50),(0x1024ab37,34,52),(0x61fc3405,34,54),(0x1610fd,36,39),(0xa60b027,36,46),(0xa5bb9c3c,36,47),(0x49e15333,36,49),(0x26b4add,39,49),(0x2dae2a,39,50),(0x300f268d,44,51),(0x36fed50,44,54),(0xe0e8d3a,46,51),(0x20cc6911,47,49),(0x9eb50e6,47,51),(0x914f56e,48,49),(0x2ee1327d,48,50),(0x2fddfd83,48,51),(0x88a94f6,49,50),(0x1bc7d3d2,49,53),(0xd1c5f0,49,54),(0x38050fdb,50,53),(0x1a5f8ce,50,54),(0x14af2f49,51,53),(0x22ef9ac,51,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(90747,![40,-1,20,-9,-21,2,4,3,-33,31,-13,26,28]),(0x122cb0,![14,7,-5,-40,10,0,11,-9,-6,-1,4,-5,-23]),(0x1a77c8,![19,40,2,17,-20,-20,7,2,-2,-32,24,16,-9]),(0x15fdf9f,![2,-1,0,1,3,-3,-4,0,-1,-1,2,0,0]),(0x15ff1e,![33,32,27,-8,-6,1,-1,-12,-40,27,-2,-6,20]),(0x250a20,![1,4,-19,-40,5,-9,4,21,-20,-8,6,-7,-13]),(0x7e644,![24,-40,-12,29,11,-18,-31,-5,19,-9,31,-11,-2]),(0xec1e4,![32,7,-13,9,-21,-7,-1,13,-29,33,0,-14,40]),(0x69f31,![2,37,6,-16,22,-7,-24,1,-11,-27,13,-40,8]),(0x30039,![4,16,24,12,-40,-14,7,12,-10,-12,36,9,-22]),(0x558a1,![24,3,-2,32,26,-19,-40,-17,4,-11,21,2,10]),(0x1bab99,![26,8,9,-3,-17,1,-11,24,-40,16,-5,-10,35]),(0x1bf6c4,![34,21,-10,3,-23,-35,37,3,-2,-20,11,40,-9])]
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
theorem conclusion : AffineWireTree.Solves t15716 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15716

namespace W113Vega13.C00.N15717
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15717
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15717.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x7c27c990a18c5d124,0x110101020011,[.raw 2 0x35ddff5 23 0x535053014240a230421061d0a0c140f01300203020206]⟩,⟨2,0x15be6ff85b4c3bfc86,0x1102110000,[.raw 2 0x3f5f5ff 10 0x13602012d020c020306]⟩,⟨2,0x5220364f5e1317a50,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x136020c04012d020304]⟩,⟨2,0x4f43c8a9788bf2d2e,0x1101210000,[.raw 2 0x3f5ddff 12 0x13602012d0222020c020308]⟩,⟨2,0x1c4a214ca51676950,0x110101020111,[.raw 2 0x35ddfd5 19 0x53105300a2406210213020e0a0d0130020304]⟩,⟨2,0xeb108b551e68fe38,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x4d836073ac62cc430,0x1001020111000,[.raw 2 0x1f7f57f 23 0x1300203043c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x39608c7b533310122,0x1001010121100,[.raw 2 0x1f7775f 23 0x13002030202060535053014240a230421061d0a0c140f]⟩,⟨2,0x70271b291d7080ba2,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13002012a01290128012701261421461f141a01af11]⟩,⟨2,0x4238acdab08604bae,0x1001010120100,[.raw 2 0x1f777df 23 0x1300202040535052e0a240a220421041d02191e031411]⟩,⟨2,0xb59aa3c94036b3b0e,0x110121000111,[.raw 2 0x35ddfd5 23 0x3c2d012a012946240a210a1f0e1b0a1878110130020304]⟩,⟨2,0x26f8bc06641c617a6,0x1001101210001,[.raw 2 0x1f5ddfd 14 0x136020c020006012f0222020306]⟩,⟨2,0x791bfd5cf84aa76e6,0x1102101011001,[.raw 2 0x17ddd7d 8 0x134020131020104]⟩,⟨2,0x1a46656ae772af0b0,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4d5b0ec6d49bc64f0,0x1120101011001,[.raw 2 0x17ddd7d 10 0x12e0200040131020104]⟩,⟨2,0x57bc6424f7657d21a,0x110021000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x10b3309b46da86e02a,0x1021010101100,[.raw 2 0x1f7775f 23 0x131020c0203060535053014240a230421061d0a0c140f]⟩,⟨2,0x23d68c8a438bf1c10,0x1110010201111,[.raw 2 0x15f7f55 12 0x12d0222020c020308013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15717.length) := [(0x17a6cd9c275274a1ac,0,48),(0xbfb4f49a60b921af2,11,51),(0x3ffdfe8fdfe7947bc,12,26),(0x6812583dec3837f28,14,14),(0x73a79e1189da91af4,14,26),(0x2338c5a9e4c5c610e,14,48),(0xc2a3ef79dc85d35b8,16,34),(0xbec9f7c831b7b34fc,16,36),(0xc1c576e9b45705386,16,51),(0x392e27e9ef70fa864,17,26),(0x38ce75b02a03eabf50,17,34),(0x7675d57baef4e4b0c,18,49),(0xbecd1ef5fe6df061a,18,51),(0x676e68a4c9d646f18,19,34),(0x10e3209d7b4eac794,19,44),(0x1714218510cad8ea8,19,47),(0x3f972a9d484c91c70,20,47),(0xb38e53cb5970788ae,20,50),(0x4100d109834655a8c,22,22),(0x24ae7a4f53471f7ae8,22,48),(0x10f00a5aa33ce14070,22,49),(0x3ad29a0e8ae540bc,23,48),(0x86b10716cf872ae5c,23,49),(0x284df5b1aa5a1b8088,24,36),(0x183fe99df35715a386,24,44),(0x2bb19e3d73592b25b6,24,46),(0xcbcb6340def376936,24,49),(0x61f74bb4e5e80f2c6,24,50),(0x1d9a86b51a05db3db0,26,34),(0x221c978c80284cc790,26,35),(0x3fc55bf7c0b01caa2e,26,48),(0x151006bd8533a7fbd8,27,34),(0x171a45d42408307344,27,47),(0x33b077c34e5ec76da4,28,34),(0x9f3063419017af14,29,29),(0x55cf395b10858d838,29,33),(0x52bc2446c60b2d18c4,29,35),(0x60e2eaaf798cf83c0,29,44),(0x2245bfc25cd624864c,29,46),(0x10ecb52eab61cda260,29,50),(0x3a29453b7d1891babc,29,53),(0x394c917ebcbd36b860,31,36),(0x5b57dc025275f4a7a,31,47),(0x11302b8d3c5f48eca8,31,53),(0x1dd55ac6aa13c6fcc4,32,36),(0x8e0d366df885572e8,33,33),(0x14f2ac50582fb0e88,33,46),(0x624fdb4fd6569754,34,42),(0x3904100bebee9d9f58,34,44),(0x4b7268444c4de2a82,35,51),(0x3bb96765e0f4f2b2a4,36,46),(0x9bcf5ac1eeebb9e3,39,44),(0x15b962369d17f5d54,40,48),(0x139b2238e56cb0e36,42,47),(0x200f7d332bdad6e9e,42,49),(0x28ccb2f075a9c7710,42,54),(0xc2cc8f7b821cf66f6,43,50),(0x2d7576acc63b2f455,44,52),(0x292cad9ac3069d3390,44,54),(0x560723c2352c325dc1,45,52),(0xd0180bbfec7659823,46,52),(0x37b3eab198be0eaabd,47,51),(0x301e2abbc73d97cf5,47,52),(0x15166284abfce6531a,48,48),(0xe451f1857ba3b71fc,48,49),(0x128d5eac3515233882,48,50),(0x260b6b78d6c555f521,48,51),(0x22bfa642a870acdb75,49,54),(0x43d485315c392f93e7,50,52),(0x1e6bef05de512e462d,51,53),(0x27e9073e3e48ec0b8f,52,52),(0x421131df4fae753a89,53,54),(0x5cfd4dc82bcc92d106,54,54)]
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
theorem conclusion : AffineWireTree.Solves t15717 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15717

namespace W113Vega13.C00.N15719
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15719
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15719.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,45487,0x1001010120001,[.raw 2 0x1f777fd 25 0x1300200040534052f052e0421021d021802110a030a010f13]⟩,⟨2,0x1dd3e,0x1001020111001,[.raw 2 0x1f7f57d 32 0x130020302000608812f0b2a03290b2707b6241e216e1f01be1d01dc180a9413]⟩,⟨2,82083,0x1001010121000,[.raw 2 0x1f7777f 29 0x13002030405341e30052c012a0a241a21041d020e0a0c0a020a002d17]⟩,⟨2,11188,0x1001120111001,[.raw 2 0x1f5f57d 27 0x5350a300a240a22021f021d0218021702120a030a000f17012f02]⟩,⟨2,0x1e25f,0x1001102111001,[.raw 2 0x1f5f57d 21 0x53314321424021d02180217021402131911012f02]⟩,⟨2,0x28fd3,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013002]⟩,⟨2,4700,0x10010200111,[.raw 2 0x3df7fd5 27 0x1340200042830142e052c0127061e081d081310120e115a036415]⟩,⟨2,0x2c11c,0x10010201110,[.raw 2 0x3df7f57 23 0x1340203041930052c012a0821021d0c120a0c0a002311]⟩,⟨2,37612,0x1021010001111,[.raw 2 0x1f77f55 27 0x135021e3405310a30052f142e052d0a2c1424061d041c0a122317]⟩,⟨2,27756,0x121101011001,[.raw 2 0x375dd7d 25 0xa330f30052e0221021f041d021c14030a0014130134020c04]⟩,⟨2,93305,0x121101010001,[.raw 2 0x375ddfd 31 0x1e33053128300f2e0a2d052c14240221101d021c280037170134020c020306]⟩,⟨2,93149,0x1011010001211,[.raw 2 0x1d77f75 6 0x13502012c02]⟩,⟨2,867,0x21010100110,[.raw 2 0x3f777d7 10 0x134020904012e020004]⟩,⟨2,9791,0x1020010101110,[.raw 2 0x1ff7757 31 0x134020c0203061e33053128300f2e0a2d052c14240221101d021c28003717]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15719.length) := [(3308,0,0),(6999,0,1),(5582,0,2),(31113,0,3),(4387,0,4),(4652,0,5),(6647,0,6),(5504,0,7),(4803,0,8),(5523,0,9),(4925,0,10),(6374,0,11),(5882,0,12),(1211,0,39),(3322,1,1),(5953,1,2),(4912,1,3),(3910,1,4),(3663,1,5),(7073,1,6),(5278,1,7),(5324,1,8),(4972,1,9),(5898,1,10),(7170,1,11),(5043,1,12),(0x312de,1,45),(0xfad52,1,47),(0x12acff,1,49),(0x78fe5,1,50),(0x5f26b,1,51),(0x1412fd,1,52),(0x2cf75,1,53),(2981,2,2),(4759,2,3),(3693,2,4),(3623,2,5),(7184,2,6),(5026,2,7),(6700,2,8),(3497,2,9),(7025,2,10),(6909,2,11),(3413,2,12),(3104,3,3),(4288,3,4),(5560,3,5),(5726,3,6),(5464,3,7),(6376,3,8),(3515,3,9),(6530,3,10),(4553,3,11),(0x102dcc,3,12),(0x84d4a,3,14),(0xa24f0,3,34),(0x50a23f,3,36),(0x12e593,3,44),(0x5f3e32,3,46),(0x495fc,3,48),(0x31ef90,3,49),(0x8fee4,3,52),(3257,4,4),(6449,4,5),(4084,4,6),(6215,4,7),(4581,4,8),(5519,4,9),(4672,4,10),(4523,4,11),(6241,4,12),(3319,5,5),(3841,5,6),(6020,5,7),(4532,5,8),(6267,5,9),(4773,5,10),(3216,5,11),(6300,5,12),(3440,6,6),(4600,6,7),(5881,6,8),(5249,6,9),(5643,6,10),(7073,6,11),(4663,6,12),(2656,7,7),(4533,7,8),(6644,7,9),(4324,7,10),(4423,7,11),(6380,7,12),(3497,8,8),(3888,8,9),(6578,8,10),(6152,8,11),(3424,8,12),(3767,9,9),(3700,9,10),(4008,9,11),(7309,9,12),(3245,10,10),(6370,10,11),(3767,10,12),(3936,11,11),(3892,11,12),(85080,11,24),(0x2d5312,11,36),(0x1b6750,11,50),(0x4e27d,11,51),(0x66b09,11,53),(3792,12,12),(5375,17,18),(84929,17,36),(16065,18,24),(0x2cadc,18,36),(79607,18,44),(0x8329f,18,48),(0x63868,24,34),(0x491bd,26,46),(0xb4eac,26,48),(0x62f77,27,47),(44043,29,33),(0x60078,29,44),(81572,29,47),(46722,29,48),(41115,29,49),(60819,29,50),(0x199e6,29,52),(0x2528d,31,46),(0x40bb8,31,48),(0x5e748,33,34),(0x2017b,34,46),(0x285a20,34,47),(0x101638,34,53),(0x823b6,35,36),(53408,36,39),(0xbcbc4,36,46),(0x13ff10,36,47),(0x1df24,36,50),(11261,39,44),(10990,39,45),(0x92c7d,44,46),(7248,44,48),(0x3926a,46,52),(0x87e88,47,51),(0x4ebfd,47,52),(82442,48,49),(0x561ca,48,50),(0x11729f,48,51),(0x14a816,48,52),(0x32c83,52,53),(45185,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(40,![3,12,25,4,40,-4,-36,-24,-21,-6,9,16,6]),(0x268ff,![4,1,-2,-2,1,-4,1,0,-2,3,2,-1,0]),(734,![36,6,-20,-19,10,-40,12,0,-21,25,18,-14,3]),(269,![7,-32,-40,3,-33,1,17,28,7,-19,13,-4,-1]),(1041,![40,19,-15,-3,4,-8,10,6,-24,0,-14,20,25]),(58954,![4,2,1,3,2,0,-4,0,-4,0,0,1,1]),(74772,![2,2,-4,-4,-2,-2,0,3,-3,1,3,-1,-1]),(476,![7,31,-8,-25,34,10,-4,-40,11,-20,2,-12,-10]),(69923,![4,-3,-3,0,3,-3,2,-2,1,3,-1,4,-1]),(1025,![21,32,39,26,-40,-35,34,-19,24,-34,35,36,-34]),(1423,![29,32,8,-39,-4,-23,22,2,-22,40,-16,15,20]),(21,![23,4,32,40,19,-6,-25,-21,-13,10,1,16,10]),(226,![9,-9,-26,17,-7,21,-13,17,-26,23,-8,-40,31])]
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
theorem conclusion : AffineWireTree.Solves t15719 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15719

namespace W113Vega13.C00.N15720
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15720
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15720.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xa3220a10bbf7e5986452,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013002]⟩,⟨2,0x412a2902a8c6b496679e,0x1001120111000,[.raw 2 0x1f5f57f 21 0xf300a24021f021d02180214021214030f11012d02]⟩,⟨2,0x384e5156265022c4c080,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13002012a01290128012701261421461f141a01af11]⟩,⟨2,0x61e0b21d45733ccb889a,0x1001010121000,[.raw 2 0x1f7777f 29 0x13002030405341e30052c012a0a241a21041d020e0a0c0a020a002d17]⟩,⟨2,0x6d48b11e9eb8cd480798,0x101101210001,[.raw 2 0x375ddfd 23 0xa350531021d021b021a04120a000f0f0134020c020306]⟩,⟨2,0x8332c27d1cbfa2112aea,0x121101010001,[.raw 2 0x375ddfd 36 0x53578331e310196303c2e1e2d192c01283c240c21461d01b40001eb190134020c020306]⟩,⟨2,0x48f7bdd0a439e684864,0x121101011001,[.raw 2 0x375dd7d 29 0x535283305312d300a2e01280c21021f121d64031e0050170134020c04]⟩,⟨2,0x4e4783fe68e73a486a58,0x1001102111001,[.raw 2 0x1f5f57d 21 0x53314321424021d02180217021402131911012f02]⟩,⟨2,0x7be8e4058eea06555086,0x1011012000111,[.raw 2 0x1d77fd5 10 0x12b0202040135020304]⟩,⟨2,0x10c9138ef5c433aa1e18,0x1011010200111,[.raw 2 0x1d77fd5 25 0x5341930012a0821021d0c160a0c0a020a0023130135020304]⟩,⟨2,0x1e04d71bec458f025d98,0x1020010100110,[.raw 2 0x1ff77d7 29 0x134020c040535283305312d300a2e01280c21021f121d64031e005017]⟩,⟨2,0x11272ff027da4036f2ca,0x1020010101110,[.raw 2 0x1ff7757 36 0x134020c020306053578331e310196303c2e1e2d192c01283c240c21461d01b40001eb19]⟩,⟨2,0x16c8ce6778513539b80e,0x1010010201110,[.raw 2 0x1df7f57 23 0x134020c0203060a350531021d021b021a04120a000f0f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15720.length) := [(0x218f796220a2957810380,0,14),(0x9191bc70ea31a3aafb30,0,29),(0x2556802a170a9813d3e76,0,48),(0x108ee210cc520a04753c8,1,14),(0x2a8eff3578274d7ad2c8,1,45),(0x2708b3b12cb3b49cbddf6,1,46),(0x31da6cb77ecb1abdc453e,1,47),(0x97e9d9ed961cc6dec69c,1,50),(0x16ed0a92318f4ca3825ae,1,51),(0x148266614d025c00fb374,1,52),(0x5190f023fbca7f9c4058c,3,12),(0x489630bdcfa87ded70c,3,14),(0x8b7b39b4261f1e0d4cbc,3,33),(0xca83df957fcd11f222dc0,3,36),(0x579ab21c168ed355ecfc,3,44),(0x56495c441f1c58ceefcc,3,46),(0x84c66bc4af0d826a02970,3,48),(0xbbe715d4800260ab7b59a,3,51),(0xae0ea3166ef971bb957c,11,19),(0x17957a82854517ec63204,11,33),(0x8983db2b1a0ad5529a8c,11,36),(0x5884cd9ca02e8e527ba24,12,26),(0x9418f5a60e2186435cfc,14,14),(0x25af4a9a53dc54c910d0,14,26),(0x7755c654798837a69320,14,29),(0x51440ad37ffb47386694,14,43),(0x771ea23b71c9cec49fa,16,50),(0xab1c29d2fe5cf75dae4,18,18),(0x142cce01ca4abb189fb16,18,50),(0xc2d9c54cd597ead97d42,19,47),(0x108d0cef722738d03ba4c,19,53),(0x1d0407a175053c47fe0c,20,47),(0x60b3386645a997b7940c,20,50),(0x14df9bd9c052128d78246,20,52),(0x2c62b7ba22e2b094e43e,20,53),(0xb03f3e62f71b58439eea,22,48),(0xbe042fa287589a4c7d9a,24,46),(0x707d0d033a96ba9cd7c,24,50),(0x2d4043b199b723d2f650,24,51),(0xb724a012ae426ad7f98a,24,53),(0x3e95d414f4f5e703b344,26,29),(0x253eb4ffd1b08c890b698,26,48),(0x42701be8896c61366980,29,29),(0xb44cc1209737b33ce9a4,29,31),(0xd7aa838f8bd556f9cd24,29,33),(0x70925a6400f5bfd0509e,29,45),(0x337bf30d86f60c3c103ea,29,48),(0x2f5f6da7557cdbe711ef2,29,50),(0xce63e47870a71fbedb08,29,51),(0x227cc4b3f65838c0a7f76,29,53),(0x728c9c26410269d749fc,31,48),(0x443e02e00967a0d44c5e,31,50),(0x30cb5dfa28518edaed724,33,34),(0x8ab8245512d979dec3eb4,34,36),(0xaf281b8314b6266369d0,34,46),(0xed54c0da6e6d420e972c,34,47),(0x2dd7ab91724f8e3adc240,34,50),(0x700bcd98839baab2a358,35,36),(0x71149c9b9aea4c66e240,36,39),(0x9d811dc1f20bf5a2f50ac,36,46),(0x62db3d17ecb058a6ddc78,36,47),(0xe6423a4cdfab9b940abc,36,51),(0x11fc01a459a12957b098,36,53),(0xa2104c6741b3be754fd5,43,48),(0x190c7802adcad5896221,43,51),(0x13987dad49e9e0992f5b0,46,51),(0x499408a4a27582bc469d3,47,51),(0xf7706c268fdbcf272370,48,48),(0x270482670f5b370a21edd,48,49),(0x111d23cac5d74281f7887,48,50),(0xdb999d08dd8ff9a4d1bb,48,51),(0x276cab06c7151db5a6366,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x30c79200ae9ee2d1dc0,![1,4,1,0,-4,4,2,-3,0,-1,-1,0,3]),(0xe0896c88e8261ff680,![21,-15,-40,3,-25,14,18,22,-21,-12,2,2,-18]),(0xf528b9b34754a5cfb8,![40,-10,-12,16,-10,17,-1,6,-27,-20,-3,25,12]),(0x491f0022b4ab4e9284,![1,-31,-19,7,15,-23,4,23,-17,19,2,7,-40]),(0x28ebba52bbc8c844fc8c,![3,1,-1,-4,0,-3,4,-1,-1,3,0,0,2])]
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
theorem conclusion : AffineWireTree.Solves t15720 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15720

namespace W113Vega13.C00.N15724
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15724
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15724.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 31 → CachedRows.Data := ![⟨2,0x39d968211fc5cc878387f60,0x210010000111,[.raw 2 0x3df7fd5 28 0x136027d336430322e07270326141e461d018c125a1102de0304bf15]⟩,⟨2,0x1ddceb349bdcce129e4a54e,0x120010000111,[.raw 2 0x37f7fd5 43 0x1360201fa3502933308fe3202ac3101963007b62e03a92b092a012703ae2002f21d01be1704921410821b]⟩,⟨2,0xc3d699642a9f166076fc2c,0x110020000111,[.raw 2 0x35fffd5 37 0x1360202ac3302933202932f7d2e122707260a21321e01aa1d01dc1802de1702ac0308fe19]⟩,⟨2,0x986f4ad2affba3ed82fde0,0x1001010121100,[.raw 2 0x1f7775f 54 0x536053205310530052f052e041a041802110a03141502de3603c23302de3201af2e0b2a042805bc240196214620461f03861d09e217]⟩,⟨2,0x11f0f56ed8ca0dcf249a23a,0x1001020111001,[.raw 2 0x1f7f57d 47 0xf360a320f300a24021d02180217021602121e031415193302f72f052a0427012602de240a21321f501d501803f415]⟩,⟨2,0x47de98b1fc95c176798516,0x1000110121100,[.raw 2 0x1fd775f 44 0x536053505330a32052f1424021f0618020f141319360f340a332832053105301e2f052e1a1d04161e033717]⟩,⟨2,0x6f03194f960ee73c5a566,0x1001001211001,[.raw 2 0x1f7dd7d 32 0x1320201af364b334b314b2c042a0127642401c822461e501d32183c1003a919]⟩,⟨2,0x307dbde0933606ed1356a,0x20110101100,[.raw 2 0x3fd775f 25 0x1310224020306053605330532052e041d02160211020e0a11]⟩,⟨2,0x1cc4e39c7a744cc9f5326c,0x1021101111000,[.raw 2 0x1f5d57f 43 0x1fa3502933308fe3202ac3101963007b62e03a92b092a012703ae2002f21d01be1704921410821b013602]⟩,⟨2,0x9d1d3c34417e8b65539d10,0x1001020111000,[.raw 2 0x1f7f57f 23 0x1300203043c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0xe2e3c8e3be1f68c8cb593a,0x10110201100,[.raw 2 0x3dd7f5f 31 0x13102240203062d3614332d32012714230221081d021a10130a11040d4117]⟩,⟨2,0x29253cb7469e91791103be,0x1021101110000,[.raw 2 0x1f5d5ff 44 0x19b23512f93311983215be31158c2e12f92b752a0d2711fc2407b6200b821d02b6175a142a981b0136020304]⟩,⟨2,0x19f41212c3b2eef61b33c8a,0x1001010120000,[.raw 2 0x1f777ff 20 0x13002012a01290128012701265a21141a01af0f]⟩,⟨2,0x29ddb7aa6d73dab2657aa2a,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13002012a01290128012701261421461f141a01af11]⟩,⟨2,0x87265b654dd9aa9ce66162,0x110101020011,[.raw 2 0x35ddff5 54 0x2de3603c23302de3201af2e0b2a042805bc240196214620461f03861d09e2170536053205310530052f052e041a041802110a031415]⟩,⟨2,0xc0ad771f356c228cc6e85a,0x120101011011,[.raw 2 0x37ddd75 29 0x5360a330a32052e0a240421041f081d021c02101e031e170131020c04]⟩,⟨2,0x5b9f9c69748cd91b9da994,0x11010200110,[.raw 2 0x3d77fd7 31 0x13102010414360f3328320a2e0a2d0a2c3c240221041f1a120610020f4b19]⟩,⟨2,0xc49af4519d5f486aa4b0be,0x10010200111,[.raw 2 0x3df7fd5 36 0x13601320131022402010a7d336430322e07270326141e461d018c125a1102de0304bf15]⟩,⟨2,0x3568ab5fe921284c680da8,0x10110200100,[.raw 2 0x3dd7fdf 29 0x131022404143605340f331932052f01270421061d041a08120a031917]⟩,⟨2,0x120cc1ad7d480567c2d40ee,0x120101010011,[.raw 2 0x37dddf5 58 0x2de3603c23302de3201af2e0b2a042805bc240196214620461f03861d09e2171e360a35193219310530142e052b01270a240618061614032d19]⟩,⟨2,0xaeeff7a870169c111e62c0,0x1100101211001,[.raw 2 0x17ddd7d 31 0x14360f3328320a2e0a2d0a2c3c240221041f1a120610020f4b190131020104]⟩,⟨2,0xa76960dd7488e06a4a118,0x1101001211001,[.raw 2 0x177dd7d 12 0x132020b0401310224020106]⟩,⟨2,0x824bb817f4fc4e87053dda,0x100102111100,[.raw 2 0x37df55f 8 0x12c020304012b02]⟩,⟨2,0xac1fe8316926745770d74e,0x1020110100100,[.raw 2 0x1fd77df 32 0x1310224020c0619360f340a332832053105301e2f052e1a1d0416018c033717]⟩,⟨2,0x88ae215756efd150b6e0be,0x111001020011,[.raw 2 0x357dff5 44 0x19360f340a332832053105301e2f052e1a1d04161e0337170536053505330a32052f1424021f0618020f1413]⟩,⟨2,0x31b58cfb4a57cbcc7931e2,0x20010101101,[.raw 2 0x3ff775d 25 0x13601320131022402030a0533052e041d02140211020e0a0d]⟩,⟨2,0xf8856161ac697cf43ec100,0x1020010100101,[.raw 2 0x1ff77dd 36 0x136013201310224020c0a0f350a332830142f052e02270c210220261d021801be035017]⟩,⟨2,0x3515d12c9545af1b6c9bd2,0x21010100110,[.raw 2 0x3f777d7 10 0x131020104012e020004]⟩,⟨2,0xd303f01c78c1f0daba9fd4,0x1021010100100,[.raw 2 0x1f777df 29 0x131020c0405360a330a32052e0a240421041f081d021c02101e031e17]⟩,⟨2,0x6667fd23b460949f69950a,0x120101111000,[.raw 2 0x37dd57f 36 0x1e3632331e323c31192f192e01276e241420181d041c181201aa035f1b01360135012b06]⟩,⟨2,0x59333cb47958fedd245bcc,0x1021011000011,[.raw 2 0x1f75ff5 21 0x12b020a360535052e14220620021d02180a031411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15724.length) := [(0x19c9a5ee403cf48ce373a88,14,14),(0xb1b5a8c26f3cf7fa044e8c,14,22),(0x15f8b228960d9ab54a2ef2,14,39),(0xe8b8fff8c1e091ed9d1e8c,16,22),(0x6faadbb2b9d586fbfc90a8,16,33),(0x11b75aea6c5b06ae50bc5ae,16,53),(0x1dc980c3c15367ca9913a2c,17,17),(0x1fbbabbd4dd97b0a175f480,17,19),(0x1f53774fff2732a0591a40,17,46),(0x20b885d590e498c1b6a5b6c,18,18),(0xd32aadeac480c82954006,21,39),(0x5d984437a6792a023b0be2,21,51),(0x51d0e069383af3e51c4e64,22,51),(0x1d2c46ed8ae33539602967a,22,54),(0x3f5e1f6ddb40018252f27da,23,43),(0x3f5e1f6ddb40018252f27da,23,49),(0x617e0f76a5c41568d76cf64,24,49),(0x4cbf5b5b2bbe7328482778c,24,50),(0x174ddc728788419941046ac,24,51),(0x8a5d402e2b7eae33041e1a,26,48),(0x1339f39d84468954030477a,26,50),(0x6864208181afdbbf34c8a40,26,51),(0x285b1ab65dc92e875868202,27,43),(0x2fb99288d9a5a863712ee18,27,49),(0xf59f9b63a93e88910efb0a,27,51),(0x2e44596a1c20674f236d3d4,29,29),(0x266d76355be0a240a2f58,29,40),(0x918247625c1384caed552,29,42),(0x19cf2ae9616f13950b1aa1e,30,49),(0x69eee684aaa6baf84c7bf2,31,39),(0x79821d499fca29f1b922c,31,40),(0x62e62309298ed7feeeda0,31,42),(0x115ac1998d6ddb492e2e508,32,32),(0x3cd244e92ea3ec841aeebc,32,33),(0x44d29640cef2ad591d4888,33,39),(0x3fa9276ff8044dfb184334,33,46),(0x1811e94946b27f54bfbcd16,33,51),(0xc4274f8dfe5a516924246c,36,38),(0x1564d2b3614c2578c92ad04,36,40),(0xa1e318a00207ba0ff3979a,36,42),(0x13412a7f774b0c98880fe4,38,49),(0x8e00190ef3818c84f01559,38,50),(0x738c912ca8e1f73161f055,38,51),(0x12cd6049e4ab09772315d2f,38,53),(0x53372d5ff3b5f7979d0e81,38,54),(0xb6b48ceadc46db57f3652,39,42),(0xb191684171415ccb8928e,39,47),(0xdecef0896fc995e11d8511,39,49),(0xdce194ad71e7a2088b3e4a,39,53),(0x43f4a90e3aa2fa212291f4,39,54),(0x9ac910cd752586c845e585,40,43),(0x105c6da3e5a868848197bb,40,53),(0x112d63bc43c40f165dfb4d0,40,54),(0x7c6eaee861dd0160ce8506,41,49),(0x13f826c823d262f8aa7d068,41,50),(0x844c27d7ebc4bd6eddc38e,41,53),(0x6e7c77b207afe396e5cd3d,41,54),(0x1a3ac8839811043e9560af,42,43),(0xbb042d12bf71d4ba98d77,42,47),(0x114c0bb3f3c9a3b11252be3,42,51),(0x362491b89b20fa446a2e09,42,54)]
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
theorem conclusion : AffineWireTree.Solves t15724 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15724

namespace W113Vega13.C00.N15725
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15725
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15725.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0xf1e46049f483c24,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x2a610090df1e40,0x1001010121001,[.raw 2 0x1f7777d 38 0x130020302000602933501b433413102c52f732e412c062a3c24018a21681d0e18060e03f919]⟩,⟨2,0x52ee646f0f69f64,0x1001100111200,[.raw 2 0x1f5f57f 6 0x13502012d02]⟩,⟨2,0x3d9292ec110d084,0x1001010121000,[.raw 2 0x1f7777f 32 0x1300203040f35193314315f30052e142c042a282466210c1d0e0e320001aa19]⟩,⟨2,0x14f0560eb6e720,0x1001020111001,[.raw 2 0x1f7f57d 32 0x1300203020006193302f72f052a0427012602de240a21321f501d501803f415]⟩,⟨2,0x26085528f73b49a,0x1001020111000,[.raw 2 0x1f7f57f 23 0x1300203043c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x5aadebc19570840,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013602]⟩,⟨2,0x4678a7a495c1e4a,0x110101020011,[.raw 2 0x35ddff5 27 0x5330532052e0a2d14240a220221081d191101350130012d020308]⟩,⟨2,0xb88ab5356011de,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13002012a01290128012701261421461f141a01af11]⟩,⟨2,0xd1f5499f9d9c4e,0x110101021011,[.raw 2 0x35ddf75 25 0x5330532052e0a220221041f041d0a030f1101350130012d06]⟩,⟨2,0x6f983a46df0908,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013002]⟩,⟨2,0x21349d9956f2e26,0x1021010101100,[.raw 2 0x1f7775f 25 0x131020c02030605330532052e0a2d14240a220221081d1911]⟩,⟨2,0x55761ec4c7246a2,0x1021010100100,[.raw 2 0x1f777df 23 0x131020c0405330532052e0a220221041f041d0a030f11]⟩,⟨2,0x168a14fe06455e4,0x11010200110,[.raw 2 0x3d77fd7 12 0x13102010401320224020b06]⟩,⟨2,0x7567a721855610,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15725.length) := [(0x45ba12f0798014e4,3,12),(0x178592cbd49ad1a0,3,18),(0x24fa136e494a6c64,3,22),(0x29f5697dedb434280,3,36),(0xb3832c89c67f82fe,3,46),(0x7530dd29691f9de6,3,50),(0x3f6376c910c07536,3,51),(0xd851b59c10ef1f0,11,22),(0x5c933c18dc0a728,11,26),(0x13c6fffcac64130,12,33),(0x35ba617f909cbbdc,12,50),(0x997ac4bc6de871c,12,53),(0x3c5f078c6fa5278,14,14),(0x418e55dfef0b1e0,14,47),(0x1728d0142068c2b8,14,48),(0x24b0643a79aae50,14,51),(0x74c9dc28be44050,14,52),(0x438814ce2fe4f88,15,48),(0x82d425a4f64b9d4,16,49),(0x4526cc626d6a286,16,51),(0x4f610e2e3177b0,16,53),(0xb3928f4818bef48,18,18),(0xed073268e718e8,18,34),(0x86a0ba450caa40,18,39),(0x2216b5257269b416,18,49),(0x46a280ca7768c30,18,50),(0x2131605381bc87de,18,51),(0xdba59290735c25c,18,53),(0x254d9f50a9d6e00,20,34),(0x40d0ee6fd9a0598,20,44),(0x1738a49def936ab2,20,49),(0xde5db9dc37259f4,20,50),(0x1a2e2560277455c8,20,51),(0x2d0d4308686e850,22,34),(0x13466a0fa10d9fc,22,48),(0x41d7fb592dcbe80,22,50),(0x6b8ee47f7252a78,23,34),(0x9a0dff232b35700,24,34),(0x675eb64cf8cbf40,24,36),(0x5e5f184de3e072,24,49),(0x106ad1730120e2b4,24,51),(0x257d66d23e0d4ea8,26,34),(0x142222423c320902,27,49),(0x4168b23e6966388,28,36),(0x6e53026a4bd0fa0,29,29),(0xf359eafdeee58,29,33),(0x2cceb8e0307f24d8,29,35),(0x27e1eda331016398,29,36),(0x665ed43389d5a38,29,46),(0x1a901178fdbde0c,29,47),(0x1fcf108a515963e,29,49),(0x4d28c163ca13cd0,29,50),(0x77d8979ed05c43e,29,51),(0x153940bb95412190,31,36),(0x15464416e24f6c88,32,36),(0x223af254b290bec,34,39),(0x171218559533954,34,40),(0x39ad3b07e200ab70,34,46),(0x9f5ae23a242737e8,35,53),(0x63d253822fc6df78,36,36),(0x39aee23a092370b8,36,49),(0xdbc1065abab5dc0,36,54),(0x85e4ae5718dbd16,43,50),(0x7b1f0a4ea56db30,46,48),(0x2cc407300dfbdd82,46,53),(0xd3bcce1d4ac4100,48,48),(0x1b764ff7022b4d0c,48,49),(0x514513758ec495de,48,50),(0x35911ec8a347adf,48,51),(0x321f9de42c6c0ac,50,53),(0x267954074326951,51,52),(0x2675ee296d2822a8,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xfc540e98f800,![22,17,-26,2,-25,1,1,38,-40,-9,17,-5,-15]),(0x4c635df5d675808,![1,-2,1,0,2,-1,-1,3,1,-2,-2,-1,-4])]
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
theorem conclusion : AffineWireTree.Solves t15725 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15725

namespace W113Vega13.C00.N15729
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15729
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15729.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x4a73f8ed9841d6,0x1001010121100,[.raw 2 0x1f7775f 36 0x13002030202061e353233053205311e2e052c012a3c240a22182106202a1d5a0001a01b]⟩,⟨2,0x1f0035a1397d3e2,0x1001010200111,[.raw 2 0x1f77fd5 33 0x137023c35693305324631372e022778240a2242201c1d201c1c1201fa0302891b]⟩,⟨2,0x80830f44134142,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x495e76963a56c,0x111020001111,[.raw 2 0x357ff55 33 0x138021e3337320a315a30412f142e412c372b012702ac24061d0a181a1701af1b]⟩,⟨2,0x1e949c8b057fc4,0x1201100111100,[.raw 2 0x1f5f55f 6 0x13402013502]⟩,⟨2,0xf3e49553dc9faa,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x683929363200e4,0x111021000011,[.raw 2 0x357dff5 14 0x135020904013002240203020208]⟩,⟨2,0x376868cfa1144a,0x1001101211001,[.raw 2 0x1f5dd7d 21 0xa320a24011d011b0118011401120a0f012f022204]⟩,⟨2,0x30c3c3122ca65c,0x1001020111001,[.raw 2 0x1f7f57d 32 0x1300203020006193302f72f052a0427012602de240a21321f501d501803f415]⟩,⟨2,0x13ff74d934b451c,0x1001102111001,[.raw 2 0x1f5f57d 19 0xa320a24011d011b0118011401120a0f012f02]⟩,⟨2,0x6d62a236d94d2,0x1001120111001,[.raw 2 0x1f5f57d 23 0xa3805320a301e24021d02180217021602120f13012f02]⟩,⟨2,0x10fb03162d0c260,0x110101020011,[.raw 2 0x35ddff5 36 0x1e353233053205311e2e052c012a3c240a22182106202a1d5a0001a01b01300203020206]⟩,⟨2,0x5adc74444f37b0,0x110101021011,[.raw 2 0x35ddf75 29 0x5350a33052e0a240621021f061d021c021602121e031e170130020204]⟩,⟨2,0x38add4560552e4,0x110021000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x4bd7f797aa3c6,0x110101021111,[.raw 2 0x35ddf55 20 0x12a01290128012701265a21141a01af0f013002]⟩,⟨2,0x19bceb5923e250,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013002]⟩,⟨2,0x6ce0ecbd782ca4,0x110121000111,[.raw 2 0x35ddfd5 23 0x3c2d012a012946240a210a1f0e1b0a1878110130020304]⟩,⟨2,0x14eb052fd523de,0x110120001111,[.raw 2 0x35dff55 34 0x138022404053337326430412f0a2e282c282b01270420061d06190a18101701961b]⟩,⟨2,0x138a3e82b5a754c,0x1021010101100,[.raw 2 0x1f7775f 36 0x1360131012e061e353233053205311e2e052c012a3c240a22182106202a1d5a0001a01b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15729.length) := [(0xd0959257d58d31c,0,46),(0x6ab261dbb1b5c14,0,48),(0x1048f38c52c3976,0,56),(0x8f14a95acc51454,3,16),(0x10a167cb6774abc,3,22),(0x2bec755e50097284,3,36),(0x1ddd9e28660571c0,3,49),(0x86729f56a431a90,12,54),(0x15d6bbc30ceadea,14,51),(0x420d74918b6a24e,14,53),(0x28fba7215c64ad4,15,46),(0x6387558bc9fe70,16,46),(0xd6e8cb3a88afc,17,34),(0x3365562ff73c90,17,39),(0x45c8432662ff08,17,51),(0x900af738458e18,18,22),(0x1b6e4d223bca0c,18,39),(0x1543b8db4167650,18,46),(0x6b0ea159a14e3b6,18,48),(0x6b3acce852cb86,18,49),(0x2596fd8973d5f28,18,50),(0x1835e8ba8c07e40,20,36),(0x1a14be619467ec0,20,51),(0x2212894e7857a60,20,53),(0x2afba08915f225a,22,46),(0x21f64b53cd40df6,22,48),(0x1cbc516cfe7e50,22,53),(0x150dff1b1cf1e74,22,54),(0x7049d22df21c820,24,36),(0xd960bbce1f991e,24,46),(0x46b7575c98df9e0,24,48),(0xaa78d19e398de6,24,49),(0x2212b6341d19794,24,51),(0xb9ddf87e5157a2,24,53),(0x596dd987215a02,26,46),(0x11599168a84a64,29,29),(0x2c9c21b1d3ef1e,29,39),(0x2646d73f5cfea80,29,48),(0x429f7326119ef16,29,53),(0xcea0902de72a16,31,46),(0xc44dc9611da,33,39),(0x2260cc9871e5818,34,46),(0x2637989ae764654,34,49),(0xa23364d2642320,34,52),(0x70e9247f1bd37c,36,39),(0x1017dc90121e4f0,36,46),(0xc78382b6894ed00,36,47),(0x1a7bc1d2e08f3f58,36,49),(0xa349b3ba4f9669,39,49),(0x5979dd440c621,39,50),(0x2fd1d89abe8e1d8,43,43),(0x53c123deb8e43ed,43,48),(0xb02f275c34ab53,43,50),(0x3d450e7f659679c,43,53),(0x1689a07b60962d7,43,55),(0x3dc479bcafecdbe,44,49),(0xc4906f655cf5cf4,46,54),(0x457a90f359f9761,46,55),(0xb76131b8ec6023,47,52),(0x97908d538c2ecad,48,49),(0x7313186856c3f7a,48,50),(0x9b6d14c3b754ca7,48,56),(0x4f08dc50db22519,49,49),(0x45ea25e3043f79,49,52),(0x2a83f052a5318df,50,54),(0xcfdfb42b96082c,50,56),(0x49cb1b3b4adfa33,51,55),(0xc4ddfc58e9bb2b,52,52),(0x7140c21d71bb4ce,53,56),(0x7d0be688fc0af1a,54,54),(0x11f31c8cc99ba46b,55,55),(0xdfbaacf7213c18f,55,56)]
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
theorem conclusion : AffineWireTree.Solves t15729 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15729

namespace W113Vega13.C00.N15730
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15730
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15730.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1ce39f987b8cdce6e,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x138020904012d020304]⟩,⟨2,0xb5206e222bbb80a2,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380209020306012d02]⟩,⟨2,0x844bf9933b307e54,0x1001120110100,[.raw 2 0x1f5f5df 29 0x1438193705310f30052c0421081d061b1418080f040e3c170135020304]⟩,⟨2,0xf1b46aa094beb622,0x1001010200111,[.raw 2 0x1f77fd5 31 0x1370228385a353c334130322e03276424502256201a1d361c02b60302d419]⟩,⟨2,0x2b5efa0ee60708912,0x110101020011,[.raw 2 0x35ddff5 42 0x1963801e1350196334b2e032a022901962401962201aa2101d21d1e0f02ac0006eb1901300203020206]⟩,⟨2,0x2907c225111fdea4,0x110101020111,[.raw 2 0x35ddfd5 29 0x14381937053105300a2d052c18210c1d021b080f040e3c170130020304]⟩,⟨2,0x157b73252e61acfe,0x110121000111,[.raw 2 0x35ddfd5 23 0x3c2d012a012946240a210a1f0e1b0a1878110130020304]⟩,⟨2,0x14c3ff180d9b10368,0x1001020111000,[.raw 2 0x1f7f57f 23 0x1300203043c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x279aade6533e7f126,0x1021010101100,[.raw 2 0x1f7775f 42 0x1360131012e0601963801e1350196334b2e032a022901962401962201aa2101d21d1e0f02ac0006eb19]⟩,⟨2,0x3ec35ff176b9b710,0x1001101210001,[.raw 2 0x1f5ddfd 31 0x233805370a320531081d041b061804160612020e28002d17012f0222020306]⟩,⟨2,0x1312fb7c0ec6dc7ba,0x111012000111,[.raw 2 0x3577fd5 21 0x531052f021f021d021a0212020e0a0f0138020304]⟩,⟨2,0x8ef2e0feb3d521dc,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13002012a01290128012701261421461f141a01af11]⟩,⟨2,0x18d3f4eedaf342de,0x11010200111,[.raw 2 0x3d77fd5 25 0xa3705330a310221021f021d021c02160f110138020b020306]⟩,⟨2,0x6c4677fc002e9a08,0x110021001011,[.raw 2 0x35fdf75 29 0x1350203041438193705310f30052c0421081d061b1418080f040e3c17]⟩,⟨2,0x5cf2c36ca30adffe,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x4cefe751f5a561ac,0x110010201110,[.raw 2 0x35f7f57 31 0x12f0222020306233805370a320531081d041b061804160612020e28002d17]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15730.length) := [(0x954e301caa36d49ac,0,24),(0x532689715f82c174,0,48),(0x88802eb8d84afa218,3,31),(0x4f2ccf5f92b59f32,3,40),(0xa232b1cd3478ec8e,3,42),(0xd2beb78c10b2c8a0,14,14),(0x4016df0bcd66059e,14,46),(0x298ab03962045196,14,48),(0x27896a00b50445888,14,51),(0x336d603d367cc3d16,14,53),(0x379ee5be2f2edb56a,14,54),(0xebda518532016628,14,55),(0x620b66be5f3ad94a,16,49),(0x42cb78608f5e38eee,16,52),(0x20a80631112d25cf4,17,52),(0xa2ad689462849a72,17,55),(0x2eacc38a7236f754,18,39),(0x5d98f9456b47ae64,18,43),(0xf7ffc988bfcf0846,18,46),(0x7bb7d9857eac1a33e,18,48),(0x8204e7b4d2b33f8a,18,49),(0x58690b93ffc49f1a8,18,50),(0x127fc85595c863b88,18,56),(0x96e917f3d43fc018,20,34),(0x1191d09049d0126e,20,39),(0xb91657f139de47a,20,47),(0x2be73583d81094b42,20,53),(0x650db973cb1c2e6b2,20,56),(0xa87304e82bde5c3c,22,29),(0x87946231c58578f00,22,34),(0x4debd2a7cb8d1be56,22,46),(0x48b69e59421751f9a,22,48),(0x3ebc49498450000ac,22,53),(0x4f16386deb981a2e0,22,54),(0x5d64d14374fde400,24,24),(0xfcc77add4715a90,24,33),(0x93ad45b42817b92e2,24,48),(0x4958805d24dc7f064,24,49),(0x38279f6f45e0b4174,24,53),(0x13c8f8a70ea18491e,26,52),(0x195c5d7b66c3dfe9e,26,55),(0x1246181902a802b64,27,48),(0x1247814754a053a36,27,53),(0x8bc5261b1c83e064,29,29),(0x15fb2a849c0f44c58,29,34),(0x6d1010c16a8f9a4,29,39),(0x22c823d1bb145bb9e,29,49),(0x1751bfd31d23eecbe,29,51),(0x8d4e2bc656064160c,29,53),(0x92fd9d77704c615a,29,55),(0x18231bebe03180a1c,29,56),(0x1511160debb7b68f0,31,31),(0x4fe2dcfb78d953e8c,31,36),(0x3a6e56aef0950e7b6,31,49),(0x566e80bfc2a199e08,32,36),(0x1dccb760c6935bc8c,32,46),(0x7b7b258173c7fcde,32,52),(0x38fb8eaafcb21a00,33,36),(0x1063916d4d27b734,33,46),(0x474a13032021cb5f,39,49),(0x427d84d9ed0ac14b,39,55),(0xf281ad16ceab8a2,40,49),(0x1f2f94b3d4c4981b,41,49),(0x6484eec98ee4a770,42,49),(0xdc0001900dcb6666,43,53),(0x1b87cb527886f4a64,44,49),(0x39fe598253578ac,44,52),(0x1b3f953fc8ac288ee,46,46),(0x858f6de240d07d2cd,48,50),(0x21a5b94ee6f46a824,48,55),(0x22d704437b4bc9010,49,56),(0x3bedff6aba5dea02d,50,55),(0xa3d936f9376c70b6,51,52),(0x39d89d44b9c143025,52,56)]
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
theorem conclusion : AffineWireTree.Solves t15730 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15730

namespace W113Vega13.C00.N15732
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15732
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15732.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x37dee6d909e0868e07a96,0x1001010102111,[.raw 2 0x1f777d5 6 0x13602013702]⟩,⟨2,0x17c32a3789052d3982600,0x110020001111,[.raw 2 0x35fff55 28 0x13802643719331930322c322b042a01270a1d1e193218141701af17]⟩,⟨2,0x4d73dfd6286ba57814b44,0x120101011001,[.raw 2 0x37ddd7d 12 0x1370200040131020c020106]⟩,⟨2,0x3bf4a0b0fc7c97d4d4460,0x1001010121100,[.raw 2 0x1f7775f 49 0x538053205310530052f052e041a0418021114131e353233053205311e2e052c012a3c240a22182106202a1d5a0001a01b]⟩,⟨2,0x117079885443e85ba8fca,0x1001010121000,[.raw 2 0x1f7777f 33 0x1370136013006053305311930052c012a0a241a21041d020e0a0c0a020a002d19]⟩,⟨2,0x728b4e78f5bbea68f81a,0x1001010120001,[.raw 2 0x1f777fd 23 0x1300200040a3705330a2f0821021d021a041404111911]⟩,⟨2,0x40c7dc5aff81d3dab1ae8,0x110101020011,[.raw 2 0x35ddff5 49 0x1e353233053205311e2e052c012a3c240a22182106202a1d5a0001a01b0538053205310530052f052e041a041802111413]⟩,⟨2,0x223368a03f58bd06141fe,0x1001020111000,[.raw 2 0x1f7f57f 25 0x13701360130063c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x1957555effe49395b2854,0x20110101100,[.raw 2 0x3fd775f 27 0x1370136013102240802380134013303320131022f021d0a0c0411]⟩,⟨2,0x29418048cc32b48eb8824,0x1020110101100,[.raw 2 0x1fd775f 27 0x1360131012e02240802380134013303320131022f021d020c0411]⟩,⟨2,0x3d0a9e3532fef12fe4e7c,0x120010001111,[.raw 2 0x37f7f55 38 0x13802553302893201f03101c32e019b2c462b022a01f024741d14180615481402840c02de1b]⟩,⟨2,0x12ed2ba3f4915887f913e,0x1100101211001,[.raw 2 0x17ddd7d 33 0x323823334632192e142d192c012a018c24042132120410040f0196190131020104]⟩,⟨2,0x1733cd96196b89f4e5ef0,0x1011010201011,[.raw 2 0x1d77f75 12 0x1370136012b022208012c02]⟩,⟨2,0x1d14c26ade28d21b8895c,0x1021010101100,[.raw 2 0x1f7775f 36 0x1360131012e061e353233053205311e2e052c012a3c240a22182106202a1d5a0001a01b]⟩,⟨2,0x87c59c0925db3b389062,0x1001020110001,[.raw 2 0x1f7f5fd 30 0x1300200046e3737336e2f0a2722217a1f0c1e161d161a38180c0d03bd17]⟩,⟨2,0x3e22cc1584ae31bc268f0,0x210011000011,[.raw 2 0x3df5ff5 6 0x13502013402]⟩,⟨2,0x102a18ccd1523501bdf0,0x1021011000011,[.raw 2 0x1f75ff5 25 0x12b02053805370a340a310530052e0a241e22062104201e15]⟩,⟨2,0x26f62b406fa7762be45fc,0x1021101110000,[.raw 2 0x1f5d5ff 38 0x553302893201f03101c32e019b2c462b022a01f024741d14180615481402840c02de1b013802]⟩,⟨2,0xfb41396266d038ca64b0,0x110021000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x199c0bad262ccd36ad92,0x120101010011,[.raw 2 0x37dddf5 36 0x1e353233053205311e2e052c012a3c240a22182106202a1d5a0001a01b01360131012e06]⟩,⟨2,0x38784be8efcff82ebd4d6,0x110121000111,[.raw 2 0x35ddfd5 25 0x3c2d012a012946240a210a1f0e1b0a18781101370136013006]⟩,⟨2,0x1dba368c8702ff2a46a20,0x11010200110,[.raw 2 0x3d77fd7 33 0x131020104323823334632192e142d192c012a018c24042132120410040f019619]⟩,⟨2,0x22834b50990643b8837c,0x1121001010011,[.raw 2 0x177ddf5 27 0x2380134013303320131022f021d0a0c0411013701360131022408]⟩,⟨2,0xfc243787edc95d397656,0x100120111100,[.raw 2 0x37df55f 25 0x143805370a3505330f2c0a22021e021d0c1804121915012b02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15732.length) := [(0x1b5a9d3fa878407e0d4e4,14,14),(0x3efeeb0e5306cbcb06cd4,14,18),(0xb2b50e48c4dc1ffbb538,14,19),(0x3f3892d5cb03234d09ab4,14,22),(0x9f873fb1c2747d17b99e,14,39),(0x6231a05fc2f4997afe4a2,14,53),(0x7279be743c77956b14004,14,54),(0xb1949b57d9fd77f17eac,14,56),(0x1cb78b77b57ee01008b00,16,17),(0x805598230b6c9cd63634,16,18),(0x4ce03077bcccac17b5410,16,22),(0x1bd661f6a0945d78f88b8,16,52),(0x7273c7c62fd1b48756520,17,17),(0x2958f0018b1eb7883bf44,17,19),(0x34dc4d6138f4511d0328,17,39),(0x161af34538c7328b36ce6,17,44),(0x17d2343532a4d3a67866,18,42),(0x528a708cd0b3ea5dfef32,18,48),(0x3656a1bbca2ddff7b349d,18,51),(0x793ddeabe393962c8a5e,20,39),(0xe943dc014de6753b0b41,20,51),(0xb71755341504eb505f980,22,48),(0x5250c0b986e1e535a4f56,22,51),(0x9b0061445d1075e06a8ce,23,49),(0x7dc4d866963f3dd6e590,24,24),(0xc550b3941e35015bc7a8e,24,48),(0x6d99872b2435ae6bf107c,24,49),(0xe2865c75dc93ecbfffd54,24,50),(0x76259a2e53d80b64bfa45,24,51),(0x8cf6ec448e304534b0454,25,43),(0x25554b2217617e04b54e,25,50),(0x496782fb37186828b1d64,27,49),(0xc77aca7d218c78461412b,27,51),(0x410c7a9db395182855110,27,53),(0x29a8b486925f2c81aef04,28,49),(0x79b2a05dbf5cfd4eace6c,29,29),(0x63021e3a964e4664907a,29,39),(0xe813bad2d5577a2d7be0,29,42),(0x4da1d1ca98dddd8dbcf12,29,48),(0xd8c7c8309560edf62697,29,51),(0x6071afba1f8a5365422e,30,49),(0xa193c7f775b2a3fde3ee,31,47),(0x145800e07fb9eccc4c7b34,32,36),(0x63d64a3273c3503fe32c,33,39),(0x9a26f9ead9ce143108e06,33,46),(0x31a091ccb24ce441fd9bc,33,47),(0x29ffefe10c2c940df053a,33,51),(0x42c1155543fae8f38c756,36,38),(0x59c7b87b5eeee8d68928a,36,39),(0x1336b9eb1a90f9bd67b82,36,41),(0xbb8f8b5c6b6a13b7bae4,36,42),(0x3d96c7264f5790b34950,38,49),(0x31e95e1a76a4c812a049,38,50),(0x32d3c2ec8808b4dc5cad,38,55),(0x7f5664415858c6b3400,38,56),(0x2d86b7049151cc27f63dd,39,49),(0x8e04e56b5886fdbb060,39,55),(0xb5d337a4d5727b2b68a7,40,50),(0x81bec38d95e30abdf99c,40,55),(0xc603c2aa15db42eb1481,40,56),(0x2134a8aa0e1ea21049ccd,41,50),(0x57c2763ffe0c48c689c3,42,49),(0x14b6c7fa4bca19bf8fd46,42,54),(0x422d43c719f333c0dfc52,43,43),(0x4583aac8f4a65316b20c5,46,56),(0x35593196d773371107faa,48,50),(0xd7dbf8fde2cf7531e10d8,51,54)]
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
theorem conclusion : AffineWireTree.Solves t15732 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15732

namespace W113Vega13.C00.N15733
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15733
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15733.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xb0d347e294aa,0x110101020011,[.raw 2 0x35ddff5 38 0x1e353233053205311e2e052c012a3c240a22182106202a1d5a0001a01b013701360130020208]⟩,⟨2,0x17f9e099c0d8,0x1001010121100,[.raw 2 0x1f7775f 38 0x137013601300202081e353233053205311e2e052c012a3c240a22182106202a1d5a0001a01b]⟩,⟨2,0x36133bbab5b2,0x1001102110000,[.raw 2 0x1f5f5ff 10 0x1380201370136012d06]⟩,⟨2,0x9d37049037a4,0x1001102111000,[.raw 2 0x1f5f57f 10 0x1380137013606012d02]⟩,⟨2,0x6171a128fcd8,0x120101011001,[.raw 2 0x37ddd7d 12 0x1370200040131020c020106]⟩,⟨2,0x16d9bd58bc36,0x110101020111,[.raw 2 0x35ddfd5 33 0x53305311930052c012a0a241a21041d020e0a0c0a020a002d1901370136013006]⟩,⟨2,0x953782c88c10,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x1c41cb8d942e,0x1001010120110,[.raw 2 0x1f777d7 29 0x5361e330a31052f081d061a041802140611040e1e0228170137020004]⟩,⟨2,0x9077cd20c45e,0x1001010102111,[.raw 2 0x1f777d5 6 0x13602013702]⟩,⟨2,0x9b16a5b8fc8,0x1021010100110,[.raw 2 0x1f777d7 12 0x131020c0201060137020004]⟩,⟨2,0x5124053f28f2,0x1001020111000,[.raw 2 0x1f7f57f 25 0x13701360130063c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x79ad64811f60,0x110012000111,[.raw 2 0x35f7fd5 10 0x12d0201380137013606]⟩,⟨2,0x2421499976d6,0x1001101210001,[.raw 2 0x1f5ddfd 14 0x13802000401370136012f022208]⟩,⟨2,0x558c1ae7a88a,0x1011012000011,[.raw 2 0x1d77ff5 10 0x12b0201370136012c06]⟩,⟨2,0x233ff23b333e,0x110021000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x13655535d070,0x11010200110,[.raw 2 0x3d77fd7 12 0x13102010401320224020b06]⟩,⟨2,0xa353dd554876,0x1021010101100,[.raw 2 0x1f7775f 36 0x1360131012e061e353233053205311e2e052c012a3c240a22182106202a1d5a0001a01b]⟩,⟨2,0x121a73bf8ce0,0x110010201110,[.raw 2 0x35f7f57 14 0x1370136012f0222080138020004]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15733.length) := [(0x1cced06c14ba4,0,22),(0x8132055f86cdc,0,24),(0x8de406aaea3c6,0,48),(0x2e78376b7990c,0,53),(0x25238afc3a00,0,55),(0x329f519857f6,9,51),(0xb508857b80c0,11,14),(0x135f11b318d8,12,39),(0xa7ae3e3af13a,13,54),(0x8487e2581ec8,14,14),(0x12779ea804814,14,51),(0x1ce4b14368362,14,53),(0x308d9628105f0,14,54),(0x263820aef0b54,15,55),(0xd9d625061406,16,52),(0x19ef6e8c46ca4,16,54),(0x3b823bc84c7f4,17,36),(0x18cc07d7c94aa,17,52),(0x382281b01320,18,22),(0x301098678538,18,29),(0x8bdcedba7628,18,34),(0x1083d7db7c92,18,39),(0x1df2abde5420,18,46),(0x324d983c38636,18,48),(0xdb47d0c8ee9a,18,49),(0x2dfd37fc51f5e,18,50),(0xf8da469a283c,18,51),(0x7198252b9978,19,29),(0x9f5b6d23dcd8,19,52),(0x5dfd3022b3c,20,39),(0x31a5ae8432a,20,44),(0x5304aa743f9a,20,50),(0x1737e41104382,20,51),(0x137b5abb69222,20,56),(0x45837d540e304,22,34),(0x18676ec7e9f7e,22,46),(0xf8eae519072a,22,48),(0x1565c17312430,22,53),(0x54f44bacb7f2,22,54),(0xf71f46db7e5c,24,34),(0x1cc8b343b1c7a,24,48),(0x109ad523f4e36,24,49),(0x290d43a223020,24,51),(0xb6ff2cb6a5f2,24,53),(0xf8b4b6a7180e,26,54),(0x19b3af77a87d4,27,49),(0x706f22cf7306,27,51),(0x107b87b49f34,29,29),(0x25e2db42b1e6,29,48),(0x39728cdd3f028,29,53),(0x6ddaa6180346,29,54),(0x32e285b8558,31,31),(0x2518ce95bc0,31,33),(0x23118801c1bc,31,34),(0x5be60ddb9d898,31,36),(0x69dde11b3220,31,49),(0xc2f3d11baa16,31,54),(0x5b00c29cb044,32,36),(0x369332f3794c4,33,36),(0x2735dc5884c6,33,52),(0x1087beb7f678,36,39),(0x67163f610d61a,36,49),(0xab8fdbe1dc408,36,54),(0xd912f78e29a0a,36,55),(0x36e3438eb878,39,49),(0x17138a2d6050,42,49),(0x109112e902bc8,43,48),(0x855362497c54,43,50),(0xf10609a8fa5b,44,49),(0x5cf74490e49c,46,50),(0x105d51462ad50,48,49),(0x887108bfa61,49,55)]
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
theorem conclusion : AffineWireTree.Solves t15733 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15733

namespace W113Vega13.C00.N15735
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15735
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15735.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x4ece6d83b256da6bc,0x1001010121100,[.raw 2 0x1f7775f 43 0x537053205310530052f052e041a0418021114133c361e351e3301293c242221181d0c160c133c0001af15]⟩,⟨2,0x37a25612e819838a26,0x110101020011,[.raw 2 0x35ddff5 43 0x3c361e351e3301293c242221181d0c160c133c0001af150537053205310530052f052e041a041802111413]⟩,⟨2,0xef7a8580addf81120,0x110020001111,[.raw 2 0x35fff55 28 0x13702068736112a0329112703261e2102d41902d41801aa1709fb13]⟩,⟨2,0x47e3be38dd840af4e0,0x210010001111,[.raw 2 0x3df7f55 22 0x1370264366430022a0128022732130a123211029311]⟩,⟨2,0x9c153980330c34c06,0x120101011001,[.raw 2 0x37ddd7d 27 0xa370f360a320a24021f021d0218021602120f130131020c020106]⟩,⟨2,0x1bea36b53a5549469e,0x1201101110000,[.raw 2 0x1f5d5ff 22 0x64366430022a0128022732130a123211029311013702]⟩,⟨2,0x44b90ddcdd899e8c3a,0x120101010001,[.raw 2 0x37dddfd 29 0x1360200040f370a330f32053105300f2f052e041d08160c1406112817]⟩,⟨2,0x37c1df0f9706b4322,0x1001010120100,[.raw 2 0x1f777df 29 0x13002020405370a330a32052e0a240421041f081d021c021014031e17]⟩,⟨2,0x654462b781cae8111e,0x1001020111000,[.raw 2 0x1f7f57f 23 0x1300203043c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x18ecd6250f9446f7a4,0x1001010121000,[.raw 2 0x1f7777f 23 0x130020304053605331430012a1421021d14020a002311]⟩,⟨2,0x3f9713dea6a6cce1e,0x10010201111,[.raw 2 0x3df7f55 30 0x13701320131022402010a64366430022a0128022732130a123211029311]⟩,⟨2,0x46629f520a814162e,0x1020110101100,[.raw 2 0x1fd775f 31 0x1310224020c0203080f3705360a340a33193205310f2f101d0216020e2315]⟩,⟨2,0x437045cd7b9249384,0x1001121110000,[.raw 2 0x1f5d5ff 28 0x68736112a0329112703261e2102d41902d41801aa1709fb13013702]⟩,⟨2,0x7c6d9e9b7f786426e,0x210011000011,[.raw 2 0x3df5ff5 6 0x13502013402]⟩,⟨2,0xc93aead6a6212f66,0x1021101110000,[.raw 2 0x1f5d5ff 19 0xf360532021802160215021402130a0f013702]⟩,⟨2,0x11bcb90a4442797f80,0x1100101211001,[.raw 2 0x17ddd7d 33 0x323723334632192e142d192c012a018c24042132120410040f0196190131020104]⟩,⟨2,0xf4d9fe6337bd8e1d6,0x1020010101101,[.raw 2 0x1ff775d 29 0x137013201310224020c0a0536053305300a2f0c1d0414041114031911]⟩,⟨2,0x1a3bb4f35f1340e0d2,0x110121000111,[.raw 2 0x35ddfd5 23 0x3c2d012a012946240a210a1f0e1b0a1878110130020304]⟩,⟨2,0x226b2e4c94d0a22bce,0x1021010101100,[.raw 2 0x1f7775f 30 0x131020c0203063c361e351e3301293c242221181d0c160c133c0001af15]⟩,⟨2,0x736f258dc2eefd5f6,0x110021000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x54f354355fc749aea,0x120101011000,[.raw 2 0x37ddd7f 25 0x136020304053605331430012a0621021d0e1614020a002313]⟩,⟨2,0x6882d6da8ee68e186,0x110121000011,[.raw 2 0x35ddff5 38 0xf3505301424021f021d021b0214021214110537053205310530052f052e041a041802111413]⟩,⟨2,0x32202c06a0e1ae37f4,0x11010200110,[.raw 2 0x3d77fd7 33 0x131020104323723334632192e142d192c012a018c24042132120410040f019619]⟩,⟨2,0x1138378936a1a60978,0x1011010200011,[.raw 2 0x1d77ff5 10 0x12b022204012c020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15735.length) := [(0xa02e8ec60ac1872e0,2,39),(0x23d32dace6c5095c5e,13,50),(0x2b1f30da24b24035a4,14,18),(0x22706f126d434c12f0,14,19),(0x471c33d2a4a880224c,14,22),(0x23d32dace6c5095c5e,14,55),(0xec7aa369069e2d000,15,50),(0x6eb109befd5d720734,15,55),(0x60a28724e3b630888,16,22),(0x3a26e87fb32ffd0538,17,17),(0x43884aabcb75c15a4,17,19),(0x467d1666db795cd60,17,39),(0x25b32324e5759063ea,17,44),(0x54dd6dc1534432b3f8,17,54),(0x300d71cdf539ac462,18,42),(0x461266b789ccf9da7c,18,44),(0x74223f5445b2ba389a,18,48),(0x58fa4f5f3376d89cca,18,49),(0x59efaed5f9ea4feaf4,19,52),(0x3feab9afe8485424e,20,39),(0xb49f4afad178c47b7c,20,49),(0xa29465cc912bba0cf4,20,54),(0x9b07a283f9da029ec,22,39),(0x743f12370b5d8181c,22,42),(0x10dd8ee27ad9e2958bc,22,51),(0xbbc690a8235414b58,23,24),(0x1aba5c656bd4d3eb50,24,24),(0x15501d0d8fb1bcb4e,24,40),(0x9a2e7d5402453c6b30,24,48),(0x2d8c96c35d38425be,24,49),(0x33caaeb79704892ad8,24,50),(0x2534cbce4ead1a2f58,24,54),(0xb23ac2db213415320,26,55),(0xafda7e001f41980bc,27,39),(0x44aaee681e933bf874,27,43),(0x23d413dc8f4580d1b4,27,47),(0x54167cb09954648d42,27,49),(0x6cf1ed454385d6fa10,27,51),(0xa9a56d162017da593a,27,53),(0x4b7c6cb55e7857cae0,29,29),(0x7c42a93e6472094fc,29,42),(0x288bec911b491489a8,29,49),(0x69e49a793890dcbff6,29,51),(0x7b13e3c853dd99f8ec,29,54),(0x128e29265f7b6973d0,30,36),(0x121b1d931452cb57fc,31,31),(0xc92c4dc44eda46f10,31,46),(0x51ccd53031881171d6,31,54),(0x3eb13db5ab89fcac34,31,55),(0x5d60cc8ccc9910c91c,32,36),(0x4136008204918aea0,33,33),(0x9a242bbb84ca56b04,33,36),(0x25b32324e5759063ea,33,46),(0x1dc2682e906944832c,33,51),(0x7aed1c92964378c58,33,54),(0x4d840940bdf6d418c,33,55),(0x19e4d34cc8911d4cdc,36,38),(0x3ed1d0b5d3157db908,36,39),(0x15780554798888b4f2,36,40),(0x1fe9091c7f1fd48b0,38,55),(0x17f1c584f646c6b5f7,40,50),(0x167767b2b4a2966df7,40,55),(0xf0e2c335b10c6bac8,41,50)]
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
theorem conclusion : AffineWireTree.Solves t15735 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15735

namespace W113Vega13.C00.N15736
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15736.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1251a166531e,0x1001102111000,[.raw 2 0x1f5f57f 8 0x137020304012d02]⟩,⟨2,0x10a8ee4e6b98,0x120101010001,[.raw 2 0x37dddfd 27 0x1360200040a33053105300f2f052e041d0e16061406111e032815]⟩,⟨2,0x1357b9578c1e,0x1001120111100,[.raw 2 0x1f5f55f 22 0x12a01290128012701261421141a461801af11013502]⟩,⟨2,0x146b480068e,0x1201100111100,[.raw 2 0x1f5f55f 6 0x13402013502]⟩,⟨2,0xf656537cd60,0x110101020011,[.raw 2 0x35ddff5 30 0x3c361e351e3301293c242221181d0c160c133c0001af1501300203020206]⟩,⟨2,0xbd4d81e6e5c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13702012d020304]⟩,⟨2,0xaac35c984f2,0x1001010121100,[.raw 2 0x1f7775f 30 0x13002030202063c361e351e3301293c242221181d0c160c133c0001af15]⟩,⟨2,0x2e7c5c0c98,0x1001010120100,[.raw 2 0x1f777df 29 0x13002020405350a33052e0a240621021f061d021c021602121e031e17]⟩,⟨2,0x28483d28d4c,0x110101020111,[.raw 2 0x35ddfd5 23 0x53605331430012a1421021d14020a0023110130020304]⟩,⟨2,0x36954492e56,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013002]⟩,⟨2,0x1b40daa938e,0x1001101210001,[.raw 2 0x1f5ddfd 12 0x137020004012f0222020306]⟩,⟨2,0xd0626213424,0x1021010101111,[.raw 2 0x1f77755 22 0x12a01290128012701261421141a461601af11013602]⟩,⟨2,0xc687f1b99a,0x110121001011,[.raw 2 0x35ddf75 23 0xa3505300a24041f021d0214021214030f110130020204]⟩,⟨2,0xea67a27d17c,0x110012000111,[.raw 2 0x35f7fd5 8 0x12d020137020304]⟩,⟨2,0x8bcdb44da74,0x110021000011,[.raw 2 0x35fdff5 22 0x13502012a01290128012701261421141a461801af11]⟩,⟨2,0x3f8f8b0f358,0x11010200110,[.raw 2 0x3d77fd7 14 0x131020104013501340132022408]⟩,⟨2,0x27394f8798a,0x110110200110,[.raw 2 0x35d7fd7 21 0x5330531052c0a22021f021d021b04100f11013202]⟩,⟨2,0xaeb1c5680fe,0x1021010101101,[.raw 2 0x1f7775d 14 0x131020c02030200080136020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15736.length) := [(0x27e81b67e0d98,0,3),(0x3fda4533af54,0,29),(0x28642f3798af6,0,48),(0x244d0de755bc,2,53),(0x6a3805f65840,3,24),(0x377231cd95bc,3,33),(0x49d5717ce2bc8,3,36),(0xd337f23ebc02,3,46),(0x9f326657d158,12,22),(0x3c4407034e4a,12,52),(0xc92d97a252c,14,19),(0x5fa4c378acc,14,22),(0xd7972c8431c,14,26),(0xbd768152570,14,52),(0x137e3af13274,16,50),(0x67a8eaa614c,17,18),(0x71a090dc4a18,18,34),(0xadb365e30d2,18,49),(0x6f1805d38a42,18,50),(0x1fb67ba3fc86,18,51),(0x18f949ec5e0e,18,54),(0x2ee824bd5e8,18,55),(0x1a2558db4c4,19,29),(0xcaf610ae0a20,20,34),(0x144f00af02e,20,39),(0x192e43d42530,20,44),(0x41e04a6925a,20,49),(0x32fbb7abcd96,20,50),(0x25625c6ca7b2,20,55),(0x2360d02e410,22,22),(0x389ae6b068,22,39),(0x50c4bd7339c6,22,53),(0x4d8534eb3d8,24,24),(0x35b9328198c4,24,34),(0xb5cf74b92f18,24,36),(0x2b594340fc3c,24,48),(0x2b0f64ced454,24,49),(0x26f1602841fa,24,51),(0xa6f3c6e0928,27,47),(0x196d1b263044,27,49),(0x42e55a4b4628,27,53),(0x107e4a49e930,29,29),(0x47e1df396b70,29,34),(0x4b6f7e4338,29,44),(0x279a71349d46,29,50),(0x2921901c3be6,29,51),(0x10475c91c090,29,53),(0x31556aa5122a,29,54),(0xacf43f4c8ac,31,49),(0x210064319e1e,31,54),(0x2bfb5dffb70,32,36),(0xe0e57a2acb00,33,36),(0x49b9c00cf95e,34,52),(0x217e7cb6a7d0,35,52),(0xed93a0ecc8,36,39),(0xadcbc4c830be,36,44),(0x7fa457cda8ae,36,49),(0x708449c9f368,36,54),(0xb56d93bb452,44,52),(0x698590245895,45,52),(0x5366fe7002c,46,52),(0x8998cf61a052,48,50),(0x198606cac85d,51,52),(0x3fce244aa51f,52,52),(0x144f96e3c831,52,54)]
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
theorem conclusion : AffineWireTree.Solves t15736 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15736

namespace W113Vega13.C00.N15738
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15738
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15738.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x19aa33085992deaa676,0x11012000011,[.raw 2 0x3d77ff5 12 0x134020904012c020c020306]⟩,⟨2,0x40742e488b8a48ea73e,0x1101102111000,[.raw 2 0x175f57f 32 0x7d336430322e07270326141e461d018c125a1102de0304bf1501350134012f06]⟩,⟨2,0xb6a9ef18c11c431b3a,0x1101120110100,[.raw 2 0x175f5df 34 0x193519331e301e2c012a0a240a220c1d0a1b24180a0f0e0e01aa0b731b0134020304]⟩,⟨2,0x1cfcb8b4e30c29bf588,0x1001010121100,[.raw 2 0x1f7775f 38 0x1350130012f020308283437332d2e1e2d0f2c012a3c243c222021381d0a12040f3c0001d21b]⟩,⟨2,0x421958c745354614ac,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0x144b71f0db546bd4836,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13002012a01290128012701261421461f141a01af11]⟩,⟨2,0x1b6980b67de76b1f88,0x10021000011,[.raw 2 0x3dfdff5 31 0x1340201260a1e0a1d141b1e1a521814120a110a10140f0a0d02e80b01ff19]⟩,⟨2,0x7033a67c1a3da50686,0x10021001011,[.raw 2 0x3dfdf75 34 0x134020304193519331e301e2c012a0a240a220c1d0a1b24180a0f0e0e01aa0b731b]⟩,⟨2,0x348e8698329e9f80e9c,0x110021000011,[.raw 2 0x35fdff5 24 0x134020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x54c84ae33940501a3a,0x10012000111,[.raw 2 0x3df7fd5 32 0x1350134012f067d336430322e07270326141e461d018c125a1102de0304bf15]⟩,⟨2,0x2cfa9ee4b9c37df9bc,0x1001020111001,[.raw 2 0x1f7f57d 32 0x1300203020006193302f72f052a0427012602de240a21321f501d501803f415]⟩,⟨2,0x286ef7d06513c744b24,0x1001102110001,[.raw 2 0x1f5f5fd 27 0xa350f34053105300a24021d0213021204110a0c0f15012f020304]⟩,⟨2,0x1b0efe0f185f77bc180,0x11010200110,[.raw 2 0x3d77fd7 12 0x13102010401320224020b06]⟩,⟨2,0x20519bb0b89b8c656ac,0x1001101210001,[.raw 2 0x1f5ddfd 29 0xa350f34053105300a24021d0213021204110a0c0f15012f0222020306]⟩,⟨2,0x4a498e4365910d0456a,0x110101020011,[.raw 2 0x35ddff5 38 0x283437332d2e1e2d0f2c012a3c243c222021381d0a12040f3c0001d21b01350130012f020308]⟩,⟨2,0x1cf735fd504282539da,0x110121000111,[.raw 2 0x35ddfd5 23 0x3c2d012a012946240a210a1f0e1b0a1878110130020304]⟩,⟨2,0xd86eb815dda033e54e,0x10010200111,[.raw 2 0x3df7fd5 34 0x1350134012f0222087d336430322e07270326141e461d018c125a1102de0304bf15]⟩,⟨2,0x5eedc9a196910465de6,0x1021010101100,[.raw 2 0x1f7775f 36 0x131020c020306283437332d2e1e2d0f2c012a3c243c222021381d0a12040f3c0001d21b]⟩,⟨2,0x122b2bb39495e1ffa8,0x1120101011001,[.raw 2 0x17ddd7d 10 0x12e0200040131020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15738.length) := [(0x626d8d19bde38eecdaf0,0,3),(0x2bfab748bf807df0e2c,3,14),(0x272af4c4a2ff7f53a64c,3,16),(0x5c61e5d0bed59bbd9f8,3,18),(0xfa4b719de3b5c94249c,3,29),(0x217f5b896cc47f172f88,3,36),(0xc27b554bed9f1351912,3,46),(0x32d20951be18a950940e,9,51),(0x62973ce36c333ecfeb6,13,52),(0x2a4df78ee423f7b86b8,14,22),(0xd712821556743fae7c,14,26),(0xbeb148c5c4ced8ad4e,14,49),(0x152262228c9ff072398,14,52),(0x138c68248b81860316e0,17,36),(0xf00c7469cdcc582134,18,34),(0x82c2d2edd46247b52b4,18,48),(0x402f906d3f2d724a65e,18,49),(0x494b93d588ba62bd83c,18,50),(0xb9b5a12dc4f46261544,20,34),(0x4fba70f28a1e8eb369c,20,44),(0x112107d22c72ffe390e,20,48),(0x99854c0d1ba5df982e2,20,49),(0x21ac5728610ab793fb0,20,51),(0xe08cd4a25940376e34,22,22),(0x5d831679f9fad1ccdf8,22,34),(0x5d9b47e723873a699e4,22,48),(0x6f52c8eef6db6b739a8,22,51),(0x224bf341bad1f43876,22,52),(0x223a0925b425a431dd6,22,53),(0x8a4c9c3b7a30ee24930,24,34),(0x2c0ad17dd4395cdd334,24,36),(0x9aa32304c93f6bdb842,24,48),(0x402f906d3f2d724a65e,24,49),(0x55a29dbd9b9e6072018,24,52),(0x7f148cf0349e4656214,26,34),(0x2a6615556c47d4f50e0,26,52),(0xbc964527e83f71fa9c,27,47),(0x59b4b3a3061c0897812,27,49),(0x12f710b6bd3806ce18c,29,29),(0x62945fd75024f9952a8,29,35),(0x6dd8837777d984bab0,29,44),(0x5ec2d289cb809e457be,29,46),(0x86eb719de5a49bb7258,29,47),(0x176a9b33737b7f7da46,29,50),(0x1e93421c8c532bfb160,29,51),(0x14ffd4913cd24d4ec8ee,29,52),(0x5bcf12db615748b34,31,33),(0x33d41108adb45bd5208,31,46),(0x8ec42bf0e6184903784,31,52),(0xb94bf5454066675f8a4,33,36),(0x2540256adecb03c78556,34,46),(0xdeeb54f13e60f510fea,34,48),(0x5545beff786fce090dc,34,50),(0x8a5837190b7bbb2dbc,36,39),(0xdd60ee93e406a101930,36,46),(0x41d099bebb588a0611f8,36,49),(0x6fb37608671a7fea54,39,53),(0x8dbb35407585be956f0,43,49),(0x7b7be860aed130afacd,46,53),(0x81ba90ed50e17e6940e,47,53),(0x70fc09a428d3d5b3249,48,48),(0x15f56773732d567c9930,48,53),(0x676b7b3fcdc01c1fb52,49,52),(0xfab92ca05c115a0d45,49,53),(0x23049f30239d7691c26e,50,53),(0x5a2070df9ce66f6f6d1,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3bb70f4e7f46ded71f0,![1,1,0,-4,0,0,0,-2,0,3,1,4,-3]),(0x9f9677e55955313ad7c,![0,1,1,0,1,-1,-1,-1,4,-4,1,1,-3]),(0x1fa15d72c9d8a3be3f8,![4,0,4,0,3,-3,-3,2,-2,-2,0,2,1]),(0x4988d40d8ddfcd0d4,![0,27,-6,0,-5,0,-7,-24,-4,-7,27,6,40])]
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
theorem conclusion : AffineWireTree.Solves t15738 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15738

namespace W113Vega13.C00.N15741
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15741
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15741.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x1943435b13e91f5c42,0x1001010121100,[.raw 2 0x1f7775f 36 0x1300203020206283437332d2e1e2d0f2c012a3c243c222021381d0a12040f3c0001d21b]⟩,⟨2,0x828ecd11af03f8f2c,0x1001120111100,[.raw 2 0x1f5f55f 24 0x12a01290128012701261421141a461801af110134020b04]⟩,⟨2,0x10b6715409f56e390,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x25658cb73f4262bb0,0x1001010120100,[.raw 2 0x1f777df 29 0x1300202041e341e33052e01280a222221021f181d0c120a1078037817]⟩,⟨2,0x129a24a5a9bb725324,0x11012000011,[.raw 2 0x3d77ff5 12 0x134020904012c020c020306]⟩,⟨2,0x793a12dcb18eda63a,0x1101102110000,[.raw 2 0x175f5ff 25 0x53705350a310530052e0a2406130411141101340203020206]⟩,⟨2,0xb72b69a407e6f7388,0x110101020011,[.raw 2 0x35ddff5 36 0x283437332d2e1e2d0f2c012a3c243c222021381d0a12040f3c0001d21b01300203020206]⟩,⟨2,0x2c3a860b6e35ea81e,0x110101020111,[.raw 2 0x35ddfd5 31 0x53305311930052c012a0a241a21041d020e0a0c0a020a002d190130020304]⟩,⟨2,0x1c5cdda375f54f7e6,0x1001020110001,[.raw 2 0x1f7f5fd 22 0x130020004373503271e211e1f081e1e18080d01960f]⟩,⟨2,0x5c2d191ed31bf3934,0x1011012000011,[.raw 2 0x1d77ff5 8 0x12b02012c020304]⟩,⟨2,0xa788879a830f2ccb4,0x1201101011001,[.raw 2 0x1f5dd7d 8 0x13702012f022204]⟩,⟨2,0x56c75a2085a22066c,0x100101211001,[.raw 2 0x37ddd7d 18 0x1370134012c022202030a0131020c020106]⟩,⟨2,0xafa27d3c501e31fa4,0x120101010011,[.raw 2 0x37dddf5 36 0x283437332d2e1e2d0f2c012a3c243c222021381d0a12040f3c0001d21b0131020c020306]⟩,⟨2,0x105a66f10ed76e99c4,0x110121000111,[.raw 2 0x35ddfd5 23 0x3c2d012a012946240a210a1f0e1b0a1878110130020304]⟩,⟨2,0xb1239f34389f1f45e,0x1101101210000,[.raw 2 0x175ddff 27 0x53705350a310530052e0a24061304111411013402220203020208]⟩,⟨2,0x65d9ac25a18fc84a,0x1011010200011,[.raw 2 0x1d77ff5 34 0x7d3701e1344b3301af304b2e082a022703c222461d019616320c03db17012c020304]⟩,⟨2,0x104a468bc027a1240e,0x10010201111,[.raw 2 0x3df7f55 27 0x13402220203020208053705350a310530052e0a24061304111411]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15741.length) := [(0x4616218c37d7fbe00,3,24),(0x1294bd44becc18a98fc,3,36),(0x3706b11baec117f244,11,26),(0x3407572478f98ccb24,13,34),(0x1a03ab923c7cc66592,13,52),(0x2d0f7d9cc9164bb60e,13,55),(0x15671b6203706528d0,14,22),(0x9af4066096c7c3698,14,26),(0xa8377733c656939c,14,29),(0x936cc0109c00d5d3c,15,34),(0x4d8099604836d5318,15,55),(0x1cda7bec238f04ebd8,16,33),(0x1625ff3b68db45dbd8,16,49),(0x11f0160da4b2dae4ec,17,17),(0x3112736c5963253be2,17,44),(0x74b9b0b9535c8db10,18,44),(0x48b5de334e1a0f8,19,19),(0x5a1990a1f94e7af74,19,29),(0x317d2cae7d05437f4,19,49),(0x11353dea0828063198,19,53),(0xe2b34c6640d93e400,20,46),(0xc0887d4a4ddea2c82,20,49),(0x936cc0109c00d5d3c,21,34),(0x8b5a967e8ae6c2438,22,22),(0x8080724045dea5080,22,33),(0x1a1dbd8d310694ac8c,22,34),(0x364fa7d3886981ae82,22,51),(0x14ff38030da8e418ee,22,52),(0x98669c47161a8625a,22,53),(0xdf9026974124574b6,23,49),(0x14755ee7e8e6423964,24,24),(0x401a7b47d295c9cea0,24,49),(0x38a03e28975840824,24,53),(0xbcd0607b83a12ac10,26,26),(0x3ed2d1fd532efc9344,26,34),(0x82d68925df5cd6580,26,44),(0x95ef14a27b969f850,26,45),(0xd9f34ade73882fd3a,26,48),(0x18590c7b12439de5e2,26,49),(0x3e41b4c8713d9d56ce,26,52),(0x2c0bd2e3186b59dc44,26,55),(0x14eb517818d159b0ce,27,44),(0x565412cb7f3e23481c,27,53),(0x312a97c2b8b86a1716,28,52),(0x9b39e2e2e2515cc3c,29,29),(0x6f8a948e64ab5f88,29,42),(0x3aad7a9b081369e240,29,44),(0x3c783dedef1599a874,29,50),(0x2786b3265a3e11fd76,29,52),(0x354f33bf04593140a,30,52),(0x62f8796050a824150,31,31),(0x40f45d5243da50f200,31,49),(0x62552f857170d42e2c,32,34),(0x324383631385be53d0,32,36),(0x1478d28b8855f5dc94,33,33),(0x7802271c0317618654,33,34),(0x305ad99429d39b66,33,39),(0x275b9cd239fe6dd114,33,46),(0x69fa556f80812d7fa,33,49),(0x23794b840163247ee6,33,52),(0xbc70f76a536ad2a,34,38),(0x832b8968d96485664,34,40),(0x1d9bc69e37037bcb8,34,41),(0x6687d0cd2ef921b88,36,39),(0x2209ee7a8e7c72a962,36,53),(0x5bbc86e0cb59bb928,38,52),(0x46e3c8774c7df00c8,38,55),(0x19f8a552fd721c05a,39,44),(0x16acb92f39d832437,40,55),(0xd4c0a0a63aaa0982,41,49),(0x24f74c6bbb7c8ee69,42,49),(0x2fdb50a7a4e2ca9704,45,55),(0x5439e8c1a439996db,49,51),(0x205ddd0f9e04dac6e7,55,55)]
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
theorem conclusion : AffineWireTree.Solves t15741 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15741

namespace W113Vega13.C00.N15744
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15744
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15744.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x76a03796f,0x1001120111100,[.raw 2 0x1f5f55f 24 0x12a01290128012701261421141a461801af110134020b04]⟩,⟨2,0xa160555fe,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0x6a63c82a4,0x1001010121100,[.raw 2 0x1f7775f 36 0x1300203020206283437332d2e1e2d0f2c012a3c243c222021381d0a12040f3c0001d21b]⟩,⟨2,0x252d93e47,0x101101210001,[.raw 2 0x375ddfd 10 0x138020137020c020306]⟩,⟨2,0x16d00201b,0x1101102110000,[.raw 2 0x175f5ff 33 0xa3914352330052c012a142414220a1d0413081214111e0c4b1901340203020206]⟩,⟨2,0x48ca6db8e,0x120101011001,[.raw 2 0x37ddd7d 27 0x139020b020006053705330531021d021602140211020e0a0c0f13]⟩,⟨2,0x7e6b71a61,0x110021000011,[.raw 2 0x35fdff5 24 0x134020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x80cadaf9,0x1001120110100,[.raw 2 0x1f5f5df 23 0x1e30012a0a240821021d0c181402230f0134020b020306]⟩,⟨2,0x4fccdc35d,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013002]⟩,⟨2,0x8e7f50fc4,0x110101020011,[.raw 2 0x35ddff5 36 0x283437332d2e1e2d0f2c012a3c243c222021381d0a12040f3c0001d21b01300203020206]⟩,⟨2,0x1023b0ea6,0x1021010100111,[.raw 2 0x1f777d5 27 0x5330a310f30012a0821021d021a0a16140c0a0023150139020b04]⟩,⟨2,0x5896edab0,0x10010201111,[.raw 2 0x3df7f55 33 0x13702030200060a3914352330052c012a142414220a1d0413081214111e0c4b19]⟩,⟨2,0x5b7906b90,0x11010200110,[.raw 2 0x3d77fd7 12 0x13702090401320224020b06]⟩,⟨2,0x4d3133438,0x1021010101100,[.raw 2 0x1f7775f 36 0x131020c020306283437332d2e1e2d0f2c012a3c243c222021381d0a12040f3c0001d21b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15744.length) := [(0x2c8d5feeb6,0,26),(0x28ac8596dc,0,31),(0x1ba4f64f4,0,40),(0x10ad733be3,0,48),(0xd387f0e,0,53),(0x1354e20470,3,15),(0x14ead9bcb0,3,33),(0xba84ee3880,3,36),(0xaa864a2d66,3,46),(0x217e14dabc,9,50),(0x83c6507a13,9,52),(0x1cf52fe4f2,11,33),(0x2a42ea6e9e,12,22),(0x6a8d87ba2,12,26),(0x1e05edfc38,12,29),(0x42ef858f0,14,17),(0xaf7e0492,14,19),(0x2bd67738e,14,27),(0xe47a2160,14,29),(0x49799b09c,16,36),(0x970670bd2,17,18),(0x9bbcf9264,17,20),(0x3dfa573c16,17,36),(0x975b4db74,18,18),(0x1a29a28f1c,18,34),(0x5c30c9329,18,44),(0x273b7c72bd,18,48),(0xe2747c847,18,49),(0xb794b77bd,18,53),(0x7af2e1fd3,18,55),(0x1b31ec227c,20,34),(0x1b155db193,20,55),(0x8424c9b0,20,57),(0x5a61f635c,22,22),(0x345b86bac,22,29),(0x26a828476c,22,34),(0xa5ec6d62c,22,46),(0x19aed52191,22,48),(0x100fb7fb4b,22,52),(0xe6520693a,22,53),(0x3445c286b,22,57),(0xbba69e356,24,24),(0x3fad302dba,24,34),(0x10be3ab2bc,24,48),(0x49a7f0708,24,51),(0x12c1c6cf4f,24,57),(0x668da5ead,27,44),(0x704206259,27,49),(0x1bc1941871,27,53),(0x8e71d987c,29,29),(0x3c85dc7e6,29,33),(0x3808ba55aa,29,34),(0xd70cae0fe,29,50),(0xc477e0ad3,29,52),(0x12862622b0,29,53),(0x7468a216b,29,55),(0xe2747c847,29,57),(0x1a29a28f1c,31,34),(0x2d486ff106,31,36),(0x8d9e2715b,31,49),(0xc0e7edfd2,32,36),(0x14ead9bcb0,33,34),(0x3109a8695e,33,36),(0x14662a6bc2,34,36),(0x52c9c120c5,36,49),(0x987e423af3,36,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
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
theorem conclusion : AffineWireTree.Solves t15744 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15744

namespace W113Vega13.C00.N15745
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15745
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15745.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x42d79192,0x1001010121100,[.raw 2 0x1f7775f 36 0x1300203020206283437332d2e1e2d0f2c012a3c243c222021381d0a12040f3c0001d21b]⟩,⟨2,0xfa650d48,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602012d02]⟩,⟨2,0xd8935f50,0x1001120111100,[.raw 2 0x1f5f55f 24 0x12a01290128012701261421141a461801af110134020b04]⟩,⟨2,0x13887596a,0x110101020011,[.raw 2 0x35ddff5 36 0x283437332d2e1e2d0f2c012a3c243c222021381d0a12040f3c0001d21b01300203020206]⟩,⟨2,0x8fa01ae4,0x101101210001,[.raw 2 0x375ddfd 10 0x138020137020c020306]⟩,⟨2,0x43a83b0,0x1001020111000,[.raw 2 0x1f7f57f 23 0x1300203043c2d012a012946240a210a1f0e1b0a187811]⟩,⟨2,0x31510484,0x111021000011,[.raw 2 0x357dff5 31 0x5390535053405310530021f041d0212020e14030f15013002240203020208]⟩,⟨2,0x742e95a8,0x110021000011,[.raw 2 0x35fdff5 24 0x134020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x541ce0ce,0x110121000111,[.raw 2 0x35ddfd5 23 0x3c2d012a012946240a210a1f0e1b0a1878110130020304]⟩,⟨2,0x1128a980,0x110121001111,[.raw 2 0x35ddf55 22 0x12a01290128012701261421461f141a01af11013002]⟩,⟨2,0x50b78ea0,0x1001010120100,[.raw 2 0x1f777df 29 0x1300202041e341e33052e01280a222221021f181d0c120a1078037817]⟩,⟨2,0x1e2d7200,0x10012000111,[.raw 2 0x3df7fd5 32 0x1340202042d3537330a302d2e0427161d121c0e1a12183e122c112803028919]⟩,⟨2,0x2933a6dc,0x11010200110,[.raw 2 0x3d77fd7 12 0x13702090401320224020b06]⟩,⟨2,0xea7e752a,0x1021010101100,[.raw 2 0x1f7775f 36 0x131020c020306283437332d2e1e2d0f2c012a3c243c222021381d0a12040f3c0001d21b]⟩,⟨2,0x3e96ff6a,0x1010010201110,[.raw 2 0x1df7f57 10 0x137020c020306013802]⟩,⟨2,0xaa12fef0,0x10010201111,[.raw 2 0x3df7f55 27 0x13702030200060535053105300a24021d0213021204110a0c0f13]⟩,⟨2,0x112e596c,0x111012000110,[.raw 2 0x3577fd7 10 0x12f0209040132022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15745.length) := [(0x1f9d6614dc,0,0),(0x3e1de134ac,0,3),(0xdcf229d7c,0,11),(0xc911145fc,0,48),(0xa823b40fc,0,52),(0x161f938c,2,14),(0x9d36eae9c,2,57),(0x4ae3a62e70,3,12),(0x548b31a6c,3,24),(0x21fb28e214,3,34),(0x2817935cf8,3,36),(0x917190fb2,3,48),(0x110e7e7218,3,50),(0xf2c864be8,9,50),(0x8f5f86c56,9,53),(0xb25a9f6c,11,33),(0x138f2fd12,14,52),(0x138f2fd12,14,57),(0x648b385c,17,18),(0x8ebc1c,17,20),(0x766b1787c,17,36),(0x5d06a9d4,17,46),(0xbd6c730,17,49),(0xd75d7370,18,18),(0x12228ccba,18,44),(0x21a04d470,18,49),(0x3624836f8,18,53),(0x12513fe86,20,46),(0xf4f0d5ea,20,49),(0xb88863a6,20,50),(0x2335dccb4,20,55),(0x3888dac1,22,22),(0x17110c74c,22,34),(0x1d3b53fa4,22,46),(0x3b8fe86c,22,48),(0x16ad7cea0,22,51),(0x459f462,22,53),(0x202eff66c,22,55),(0x83545a14,24,24),(0x144c01288,24,34),(0x74bb09134,24,36),(0xf32f6c3e,24,44),(0x96b9fe38,24,46),(0x237f2c996,24,48),(0x1ec28473c,24,49),(0xa2600944,24,50),(0x68f0ad2c,27,49),(0x2b17e8336,27,53),(0x122a35c,29,29),(0xf875d548,29,33),(0x5e846560c,29,34),(0xf4a9938c,29,46),(0x34d507abc,29,52),(0x8f447aa2,29,55),(0xe1012670,31,33),(0x681b7912,31,44),(0x352e4955a,31,49),(0x52ebe4f3c,33,36),(0x135760148,33,46),(0x58c2b0a0,33,49),(0x73553e47c,34,36),(0xd1887358c,36,36),(0xb3bbfca2a,36,49)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x3adf3daa3,![0,2,0,2,-1,-2,1,0,1,-4,2,1,-2])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 2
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
theorem conclusion : AffineWireTree.Solves t15745 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15745

namespace W113Vega13.C00.N15746
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15746
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15746.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 36 → CachedRows.Data := ![⟨2,0x3996b957330e2025e6ccb2,0x10012000011,[.raw 2 0x3df7ff5 22 0x13402012a0129012702261421141a0a123c1101af11]⟩,⟨2,0x3042c4fa73c12bcc84c90c,0x10012000110,[.raw 2 0x3df7fd7 28 0x1380134012c020908012a01290128012701261421141a461201af11]⟩,⟨2,0x11cacf8bee3d3143cfb7be,0x10012000111,[.raw 2 0x3df7fd5 29 0x13402020405380f350f330a2e0127061d061c041a061812120c114617]⟩,⟨2,0x3ec0f24f47200f2256db8,0x11012000111,[.raw 2 0x3d77fd5 34 0xa3805340a320531052c021d061b021a0f110538053505330a240220061202110f0f]⟩,⟨2,0x5f722034673adffac3cf6,0x110012000111,[.raw 2 0x35f7fd5 6 0x12d02013602]⟩,⟨2,0xf8dd79e1c1f11c7ec5186,0x110012001111,[.raw 2 0x35f7f55 36 0x53805350531052d0221021f021a04120a110a3805340531052c021d0218021304120511]⟩,⟨2,0x20ffb3683fa3d2cdb6dc2,0x10021000011,[.raw 2 0x3dfdff5 29 0x13402193501260a1d141b1e1a341814120a110a10140f01d20b01b417]⟩,⟨2,0x176330af77379d1976f4c,0x110021000011,[.raw 2 0x35fdff5 24 0x134020b04012a01290128012701261421141a461801af11]⟩,⟨2,0x13120c9e2cd1510bb82534,0x1001020111001,[.raw 2 0x1f7f57d 25 0x130020302000605381935052c012a0821021f021d0a181e11]⟩,⟨2,0x32b891054fba5133d3d74e,0x2010010001111,[.raw 2 0x3df7f55 27 0x138020004143832300f2e232c012a01270e1d0613121206115a15]⟩,⟨2,0x2f84609c538f4019549a10,0x1000010121100,[.raw 2 0x1ff775f 30 0x1380130012c020302000a012a01290128012701261421461d141a01af11]⟩,⟨2,0x194c55781d2acda4b4e74e,0x1001010121100,[.raw 2 0x1f7775f 47 0x53805310530052f0221021a021804120a11283437332d2e1e2d0f2c012a3c243c222021381d0a12040f3c0001d21b]⟩,⟨2,0x11c39e9d84e2e9d06adef6,0x1020010001110,[.raw 2 0x1ff7f57 31 0x13802643264317d2c052a04290128641d641c0a1a0a15320f01c80003db19]⟩,⟨2,0x47f349e2c8544323cdaaba,0x1010020001110,[.raw 2 0x1dfff57 29 0x138020f3419336430372c01281e22221f061d101c201b101a1c126e19]⟩,⟨2,0x25462d4e6610f5c362e5a0,0x20011000011,[.raw 2 0x3ff5ff5 29 0x1340214380f311e2204210c1d0218041608120a11080f020e0a0c2319]⟩,⟨2,0x798b00b5a18172b6f013cc,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13002012a01290128012701261421461f141a01af11]⟩,⟨2,0x5cbf9a0b749d479002c46,0x1001010121010,[.raw 2 0x1f77777 36 0x53805360a350a22021d041a021802120a110f38053105300a2c021f041d041214000511]⟩,⟨2,0x322f7d8b9e0bac7070fb1c,0x110101020011,[.raw 2 0x35ddff5 47 0x283437332d2e1e2d0f2c012a3c243c222021381d0a12040f3c0001d21b053805310530052f0221021a021804120a11]⟩,⟨2,0x35f67930a20ecf2eebd5a,0x1001102110000,[.raw 2 0x1f5f5ff 36 0xa3805340531052c021d0218021304120511053805350531052d0221021f021a04120a11]⟩,⟨2,0x1bb81b66ff72ad141ad784,0x101121110001,[.raw 2 0x375d5fd 29 0xf3419336430372c01281e22221f061d101c201b101a1c126e19013802]⟩,⟨2,0x45c9c97fbf67f2b3c00f0,0x1001010120010,[.raw 2 0x1f777f7 42 0xa38053705360f350f300a22041d061a041806131e150a3805310530052c0221021f021d04120a000513]⟩,⟨2,0x1335e348fec3a0ddcabb32,0x111101020000,[.raw 2 0x355dfff 34 0xa3805310530052c021f041d0412050f05380533052d0a240220061a02120a000f11]⟩,⟨2,0x3d43ad8309a80cbb04e4a,0x121101010000,[.raw 2 0x375ddff 40 0xa3805310530052c021f041d0412050f0a380a37053305320a2d142402210a160612020f0a001e17]⟩,⟨2,0xf36c8bdac3c02e8ffc13a,0x110101020100,[.raw 2 0x35ddfdf 49 0xf38053105300a2c021f041d04120a0005115a3873355a343233032801b4220a1f381d018e1a1a1814145c12320302ca1b]⟩,⟨2,0x4a70c9790631c994dd02a,0x110101020101,[.raw 2 0x35ddfdd 36 0xf38053105300a2c021f041d041214000511053805360a350a22021d041a021802120a11]⟩,⟨2,0x33593e9a30bc1f9c828756,0x1020010101100,[.raw 2 0x1ff775f 37 0x1438053705340a31052c0812020f0a000f11012a01290128012701261421461d141a01af11]⟩,⟨2,0x404ce3f7a8b027c5c79f8,0x1020010101101,[.raw 2 0x1ff775d 50 0x1438053705340a31052c0812020f28000f1102c53802c53501fa334b301727072601822006b41d641a0182180182110bc317]⟩,⟨2,0x1503da45880e8f10575a94,0x1021010101001,[.raw 2 0x1f7777d 53 0x5a381e343c311e3001283c220c1f0c1d0a1630123c00551701d73832376433192f01be2c042a04265a217e1d14181e110a0e038619]⟩,⟨2,0x5099be8b9a485c69f8994,0x20110101100,[.raw 2 0x3fd775f 31 0x13102240203060a3805320a30052e0a230a220421061d02130212060e1417]⟩,⟨2,0x11bb9fd8975f774f179870,0x120101010010,[.raw 2 0x37dddf7 48 0x538053505330a240220061d02110f0f01a538323201d731012a022814210a1f141832164c12140f140e02fc0002bb1b]⟩,⟨2,0x53c3217fa902f99e298a0,0x1100102110000,[.raw 2 0x17df5ff 53 0x1c3381e352d3405335a30052e01aa2c022a5a245a22241d5c12060e01a01b0538053405320531021f021d021b021a02110a030a15]⟩,⟨2,0x6bdeea692746f6264549c,0x1100102111000,[.raw 2 0x17df57f 34 0x538053505330a240220061202110f0f0a3805340a320531052c021d061b021a0f11]⟩,⟨2,0x209d69e89b42cf1fb2156a,0x11010200110,[.raw 2 0x3d77fd7 21 0x13102010405380533052d0a24022008120a000f0f]⟩,⟨2,0x1bf396f52c8cb7bbb29e3c,0x10110200100,[.raw 2 0x3dd7fdf 27 0x13102240405380a350a230221021d041a02160213061202110f15]⟩,⟨2,0x176330af77379d1976f4c,0x110110200100,[.raw 2 0x35d7fdf 12 0x1310224020b060132020104]⟩,⟨2,0x165d9c025713127f0912c2,0x1001002111001,[.raw 2 0x1f7f57d 21 0x1320205381935052c012a0821021f021d0a181e11]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15746.length) := [(0x576b0e79bbe9c3a5ec6e64,14,26),(0x12b9c2e6ba4359ebf65f3c,14,27),(0x447e9a7e90b73e09249f58,14,31),(0x7f6a3f049ba828cfddb30,15,26),(0x233dce8ed24925f07ca28c,15,34),(0x624ec410a88c37b18d0790,16,31),(0x3ce850c11c62b510681084,17,17),(0x12ddf7d50a66cb1c0c9d7c,17,19),(0x2746db085105e7b9cea0d8,18,18),(0x2ec6615eee6f3a32ede98,18,25),(0x4abcf29e125f308d69594,18,39),(0xbdfe0b4e17bcf1fb3722e,18,40),(0x6b2eff786504ad42b51524,19,19),(0x5c28d2b7c7d27d0bc18de,19,39),(0x2562eb4258791a794bfc4c,20,32),(0x7199802a02a53d983ea4d0,20,49),(0xfd88a8f48372731f54d92,20,55),(0x21e0b7d52b7615381876ac,22,26),(0x921fbf969fb97828c2720,22,30),(0x2f5480d8f28c8530d72de8,22,31),(0xb2ac5b80fa47b08bf8ee,22,39),(0x2ec6615eee6f3a32ede98,23,24),(0x119ee747692492f83e5146,23,49),(0x12701debd08845677644e,24,40),(0x2de118b6aa9e2b3830bca,26,40),(0x84f7d9610026b14d06f8,26,41),(0x56d9342b08b8f99730ea2,26,42),(0xe02e3a0873b6abd7868d92,26,48),(0xa56738674fa947d57d10e6,26,51),(0x3ddcea809f71424b3e6,27,39),(0x32125d38ee65dc1a8d27a,27,42),(0x680ac4de02cd4df18f71c0,27,49),(0x31161f9113268c8aa8f1fe,27,52),(0x6545060fccc610813ebac2,27,53),(0x99c3c7a79afd7356c969c,28,29),(0x7ea5e94893f6c7660f7378,29,29),(0xa977318904a45738c7d076,29,52),(0x7202249f38a52df3340ab2,30,49),(0x2ededdd7d8a0056bfa916,31,40),(0x3fb75d9e7f58d9abe1ca6,31,42),(0x3175181b7cea757b57f7b0,32,33),(0x125e327867166c1bf08a2,33,39),(0x4aca6e960cb7ae0380da1a,33,49),(0x27562884ea0b32f03e5362,34,38),(0x1adb9bc3a5b29aae75dda6,34,41),(0x12b175a12c3c8d3ca5fe26,36,39),(0x525cef551fd47ad362a8f,38,49),(0x6d27cf8cd5026ee065a7d,39,50),(0xa1fd4c8198d14fe0da0c2,39,52),(0x8b18ed4b7c9d2e3eaa853,39,56),(0x1037383b6b237f03484399,40,52),(0x9e59bdd92bc250d54b732,40,56),(0xe8ca18a7c45c49610072d,41,49),(0x1cdf8100ff9836390899b,42,55),(0x1b10236c892c9c73f4fa1c,42,56)]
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
theorem conclusion : AffineWireTree.Solves t15746 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15746

namespace W113Vega13.C00.N15747
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t15747
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t15747.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0x14f1a08ef95092c94c,0x110101020011,[.raw 2 0x35ddff5 42 0x1e360f340f330f320f2e01293c2410210620181d061373170536053505320531052e041a041802110f11]⟩,⟨2,0x24436c37dfac287ec6,0x120101010011,[.raw 2 0x37dddf5 31 0x1e360f340f330f320f2e01293c2410210620181d061373170131020c020306]⟩,⟨2,0x4b1a963dae5e33cb6,0x10010200111,[.raw 2 0x3df7fd5 34 0x13402220202062d3537330a302d2e0427161d121c0e1a12183e122c112803028919]⟩,⟨2,0x17e80d81afc7df7d6,0x10010201111,[.raw 2 0x3df7f55 38 0x5360f340a2c14220221021806161e0314110535053105300a24021d0213021204110a0c0f13]⟩,⟨2,0x1e3a1e47f18de733d4,0x210010001111,[.raw 2 0x3df7f55 25 0x1360203040535053105300a24021d0213021204110a0c0f13]⟩,⟨2,0x187cd33931fd42a844,0x1021010101100,[.raw 2 0x1f7775f 31 0x131020c0203061e360f340f330f320f2e01293c2410210620181d06137317]⟩,⟨2,0xba7fe6634914e11b8,0x111001020011,[.raw 2 0x357dff5 48 0x19361435053319320a310a2e0221141d061a041608112d170f36053319320f2f052e46240220041a14180210020f3717]⟩,⟨2,0xf5b3eb116eb140c7e,0x11010200110,[.raw 2 0x3d77fd7 31 0x13102010414360f3328320a2e0a2d0a2c3c240221041f1a120610020f4b19]⟩,⟨2,0x4229b2027eb318ea0,0x1020010101101,[.raw 2 0x1ff775d 27 0x136013201310224020c02030c053505300221041d021402110a0d]⟩,⟨2,0x137c6c8854d30fcf6,0x121001010011,[.raw 2 0x377ddf5 33 0x19361435053319320a310a2e0221141d061a041608112d1701310224020c020308]⟩,⟨2,0x27a04ab95c839a7d00,0x120010000111,[.raw 2 0x37f7fd5 28 0x13602193473322d305a2e012a2420241d0a1808170815361401b417]⟩,⟨2,0x568050c9a27f33352,0x10012000111,[.raw 2 0x3df7fd5 32 0x1340202042d3537330a302d2e0427161d121c0e1a12183e122c112803028919]⟩,⟨2,0x810743ec8ba85f590,0x1011010200011,[.raw 2 0x1d77ff5 39 0x7d3602de344b3302ac304b2e082a022703c222781d01c8163214641202ac0c05d51b012c020304]⟩,⟨2,0x16a645367e68740eea,0x1020110101100,[.raw 2 0x1fd775f 33 0x1310224020c02030819361435053319320a310a2e0221141d061a041608112d17]⟩,⟨2,0x5e3a510ff6703e156,0x11010200011,[.raw 2 0x3d77ff5 31 0x13402220209060a3605330f32052f052e052d28240220021a0e1102102317]⟩,⟨2,0x6748ac773fac7660,0x10012000011,[.raw 2 0x3df7ff5 22 0x13402012a0128012702261421141a0a133c1101af11]⟩,⟨2,0x3e2f1dbaddf9dae22,0x1100101211001,[.raw 2 0x17ddd7d 31 0x14360f3328320a2e0a2d0a2c3c240221041f1a120610020f4b190131020104]⟩,⟨2,0xb11bd7fe7111179fa,0x1001010121000,[.raw 2 0x1f7777f 27 0x1300203040a361e300a2c012a0a241e21061d02180415140c3715]⟩,⟨2,0x2f928bd15cb1d6a4c,0x1001020111000,[.raw 2 0x1f7f57f 30 0x1300203044b364b344b2c082a022932243221501f0a1b32181e0d02f717]⟩,⟨2,0x1ba8a4a99936611a2,0x1000010121001,[.raw 2 0x1ff777d 31 0x13601320130022402030a05330531052f0421061d021802140411020e0f13]⟩,⟨2,0xcc1b8640b4edd1352,0x1001020111001,[.raw 2 0x1f7f57d 51 0x78365a343c325a301e2e01283c220c1d161a30180c16301201b40301cd1b64354b2f042a0127642428210a1d0a1b321801c813]⟩,⟨2,0x35c96321fb4f347be,0x110021001011,[.raw 2 0x35fdf75 46 0x37366935373401280a210a1f0a1a0a16201201dc0301a0150a361e300a2c012a0a240821061d18180415140c3715]⟩,⟨2,0x11d55a944e60d90754,0x1001020110000,[.raw 2 0x1f7f5ff 22 0x13002012a01290128012701261421461f141a01af11]⟩,⟨2,0x31cdc8d7816ed7a34,0x1001010120000,[.raw 2 0x1f777ff 20 0x13002012a01290128012701265a21141a01af0f]⟩,⟨2,0x7f5e6ecffd9b32be4,0x1001010120100,[.raw 2 0x1f777df 33 0x13002020405363c343c33052e02280a244421301d021c1812161001fa0301f019]⟩,⟨2,0x1fd6f6277343aefa68,0x20011000011,[.raw 2 0x3ff5ff5 27 0x134020f360a31192e282202210e1d06180e161211060f0a0c3217]⟩,⟨2,0x3a96619f577bcf27a,0x1000110121100,[.raw 2 0x1fd775f 48 0xf36053319320f2f052e46240220041a14180210020f371719361435053319320a310a2e0221141d061a041608112d17]⟩,⟨2,0x5fa6bd21a7c9a7c0,0x1021101110000,[.raw 2 0x1f5d5ff 37 0x2334323301a0320187317d2e552c022a64244a1d141806152c1401be0c01d21b0136020304]⟩,⟨2,0x121d0b75cd4ad126d6,0x100101211100,[.raw 2 0x37ddd5f 39 0x12c0203047d3602de344b3302ac304b2e082a022703c222781d01c8163214641202ac0c05d51b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t15747.length) := [(0xdff6ac4d4296c77c8,3,40),(0x12b4b4f55d320a54a,3,42),(0x11018b266bcd0a5ecc,13,22),(0x10ceeefa9e88c066b6,13,50),(0x10ceeefa9e88c066b6,13,54),(0x1548e7ca4a2333d524,14,22),(0x1020e87d91750beb20,14,26),(0x8b2c7d326930fb710,15,18),(0x17cb1f2048fa3b2170,16,22),(0x122e80bca4ca848518,16,33),(0x4cb48c2bea429da5e0,17,17),(0x4bd8aa81d7b6da0e8,17,39),(0x143e76932c9a940a0,17,42),(0x4486e992ff866436f6,17,53),(0x2037cf14aa8b0528c,18,38),(0x2e728bdb07b1c04fc,20,39),(0x32d8fcf067d69212e,20,42),(0x5fba1f59c6d89b81d8,20,49),(0xf18574d22672b6a60,22,25),(0x23ff3454b788cfb278,22,31),(0x32ce4d218cb0042ac,22,39),(0x2044a2a52fde01f32,22,40),(0x41f268b5339f942f76,22,51),(0x16fe78896e8523bdf0,24,26),(0x1020e87d91750beb20,24,28),(0xa43383e8136b7220,24,29),(0x2628f772e1b49f9bc,24,40),(0x5cd30517855fcc36c6,24,48),(0x124e163daccbf8ee78,27,48),(0x16a49502f4c70049fc,27,51),(0x112fb349adcff24350,27,52),(0x29a135923f227a6f54,27,53),(0x410ff03f85f7ad5298,29,29),(0x837132617bf6e474,29,38),(0x193f427a0f4761354,29,39),(0x310d68519bcf794cd6,29,52),(0x25e6741432c35d3290,31,46),(0x25e6741432c35d3290,31,49),(0x8c3ba8b32335267ec,32,33),(0x15e9525bfd804e03ce,33,46),(0xe32981da819ba829c,33,51),(0x31610e02ef9f61fbfc,33,53),(0x2a87cd538e14c78d12,33,54),(0x20288dec20416963fa,36,38),(0x9345a32c8ef76203c,36,39),(0x2f667a9084a49c080,38,52),(0x33b4deb161ff706dc,38,54),(0x5ad4b1221da571325,39,52),(0x79516c4dda96dba8d,39,54),(0x25d326c293192d0da,40,50),(0x2184c2a1b5be58a7e,40,54),(0xfae566836945b0201,41,50),(0xbcc7491208c923ca1,41,54)]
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
theorem conclusion : AffineWireTree.Solves t15747 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C00.N15747

namespace W113Vega13.C00
open QuadraticCertificate FlatCases
theorem solve15747 : AffineWireTree.Solves t15747 goal := N15747.conclusion
theorem solve15746 : AffineWireTree.Solves t15746 goal := N15746.conclusion
theorem solve15745 : AffineWireTree.Solves t15745 goal := N15745.conclusion
theorem solve15744 : AffineWireTree.Solves t15744 goal := N15744.conclusion
theorem solve15743 : AffineWireTree.Solves t15743 goal := AffineWireTree.combine t15743 l15743 goal solve15744 solve15745
theorem solve15742 : AffineWireTree.Solves t15742 goal := AffineWireTree.combine t15742 l15742 goal solve15743 solve15746
theorem solve15741 : AffineWireTree.Solves t15741 goal := N15741.conclusion
theorem solve15740 : AffineWireTree.Solves t15740 goal := AffineWireTree.combine t15740 l15740 goal solve15741 solve15742
theorem solve15739 : AffineWireTree.Solves t15739 goal := AffineWireTree.combine t15739 l15739 goal solve15740 solve15747
theorem solve15738 : AffineWireTree.Solves t15738 goal := N15738.conclusion
theorem solve15737 : AffineWireTree.Solves t15737 goal := AffineWireTree.combine t15737 l15737 goal solve15738 solve15739
theorem solve15736 : AffineWireTree.Solves t15736 goal := N15736.conclusion
theorem solve15735 : AffineWireTree.Solves t15735 goal := N15735.conclusion
theorem solve15734 : AffineWireTree.Solves t15734 goal := AffineWireTree.combine t15734 l15734 goal solve15735 solve15736
theorem solve15733 : AffineWireTree.Solves t15733 goal := N15733.conclusion
theorem solve15732 : AffineWireTree.Solves t15732 goal := N15732.conclusion
theorem solve15731 : AffineWireTree.Solves t15731 goal := AffineWireTree.combine t15731 l15731 goal solve15732 solve15733
theorem solve15730 : AffineWireTree.Solves t15730 goal := N15730.conclusion
theorem solve15729 : AffineWireTree.Solves t15729 goal := N15729.conclusion
theorem solve15728 : AffineWireTree.Solves t15728 goal := AffineWireTree.combine t15728 l15728 goal solve15729 solve15730
theorem solve15727 : AffineWireTree.Solves t15727 goal := AffineWireTree.combine t15727 l15727 goal solve15728 solve15731
theorem solve15726 : AffineWireTree.Solves t15726 goal := AffineWireTree.combine t15726 l15726 goal solve15727 solve15734
theorem solve15725 : AffineWireTree.Solves t15725 goal := N15725.conclusion
theorem solve15724 : AffineWireTree.Solves t15724 goal := N15724.conclusion
theorem solve15723 : AffineWireTree.Solves t15723 goal := AffineWireTree.combine t15723 l15723 goal solve15724 solve15725
theorem solve15722 : AffineWireTree.Solves t15722 goal := AffineWireTree.combine t15722 l15722 goal solve15723 solve15726
theorem solve15721 : AffineWireTree.Solves t15721 goal := AffineWireTree.combine t15721 l15721 goal solve15722 solve15737
theorem solve15720 : AffineWireTree.Solves t15720 goal := N15720.conclusion
theorem solve15719 : AffineWireTree.Solves t15719 goal := N15719.conclusion
theorem solve15718 : AffineWireTree.Solves t15718 goal := AffineWireTree.combine t15718 l15718 goal solve15719 solve15720
theorem solve15717 : AffineWireTree.Solves t15717 goal := N15717.conclusion
theorem solve15716 : AffineWireTree.Solves t15716 goal := N15716.conclusion
theorem solve15715 : AffineWireTree.Solves t15715 goal := AffineWireTree.combine t15715 l15715 goal solve15716 solve15717
theorem solve15714 : AffineWireTree.Solves t15714 goal := N15714.conclusion
theorem solve15713 : AffineWireTree.Solves t15713 goal := N15713.conclusion
theorem solve15712 : AffineWireTree.Solves t15712 goal := AffineWireTree.combine t15712 l15712 goal solve15713 solve15714
theorem solve15711 : AffineWireTree.Solves t15711 goal := AffineWireTree.combine t15711 l15711 goal solve15712 solve15715
theorem solve15710 : AffineWireTree.Solves t15710 goal := AffineWireTree.combine t15710 l15710 goal solve15711 solve15718
theorem solve15709 : AffineWireTree.Solves t15709 goal := AffineWireTree.combine t15709 l15709 goal solve15710 solve15721
theorem solve15708 : AffineWireTree.Solves t15708 goal := N15708.conclusion
theorem solve15707 : AffineWireTree.Solves t15707 goal := N15707.conclusion
theorem solve15706 : AffineWireTree.Solves t15706 goal := N15706.conclusion
theorem solve15705 : AffineWireTree.Solves t15705 goal := AffineWireTree.combine t15705 l15705 goal solve15706 solve15707
theorem solve15704 : AffineWireTree.Solves t15704 goal := N15704.conclusion
theorem solve15703 : AffineWireTree.Solves t15703 goal := AffineWireTree.combine t15703 l15703 goal solve15704 solve15705
theorem solve15702 : AffineWireTree.Solves t15702 goal := N15702.conclusion
theorem solve15701 : AffineWireTree.Solves t15701 goal := AffineWireTree.combine t15701 l15701 goal solve15702 solve15703
theorem solve15700 : AffineWireTree.Solves t15700 goal := AffineWireTree.combine t15700 l15700 goal solve15701 solve15708
theorem solve15699 : AffineWireTree.Solves t15699 goal := N15699.conclusion
theorem solve15698 : AffineWireTree.Solves t15698 goal := AffineWireTree.combine t15698 l15698 goal solve15699 solve15700
theorem solve15697 : AffineWireTree.Solves t15697 goal := N15697.conclusion
theorem solve15696 : AffineWireTree.Solves t15696 goal := AffineWireTree.combine t15696 l15696 goal solve15697 solve15698
theorem solve15695 : AffineWireTree.Solves t15695 goal := N15695.conclusion
theorem solve15694 : AffineWireTree.Solves t15694 goal := N15694.conclusion
theorem solve15693 : AffineWireTree.Solves t15693 goal := AffineWireTree.combine t15693 l15693 goal solve15694 solve15695
theorem solve15692 : AffineWireTree.Solves t15692 goal := N15692.conclusion
theorem solve15691 : AffineWireTree.Solves t15691 goal := AffineWireTree.combine t15691 l15691 goal solve15692 solve15693
theorem solve15690 : AffineWireTree.Solves t15690 goal := N15690.conclusion
theorem solve15689 : AffineWireTree.Solves t15689 goal := AffineWireTree.combine t15689 l15689 goal solve15690 solve15691
theorem solve15688 : AffineWireTree.Solves t15688 goal := N15688.conclusion
theorem solve15687 : AffineWireTree.Solves t15687 goal := N15687.conclusion
theorem solve15686 : AffineWireTree.Solves t15686 goal := AffineWireTree.combine t15686 l15686 goal solve15687 solve15688
theorem solve15685 : AffineWireTree.Solves t15685 goal := AffineWireTree.combine t15685 l15685 goal solve15686 solve15689
theorem solve15684 : AffineWireTree.Solves t15684 goal := AffineWireTree.combine t15684 l15684 goal solve15685 solve15696
theorem solve15683 : AffineWireTree.Solves t15683 goal := AffineWireTree.combine t15683 l15683 goal solve15684 solve15709
theorem solve15682 : AffineWireTree.Solves t15682 goal := N15682.conclusion
theorem solve15681 : AffineWireTree.Solves t15681 goal := N15681.conclusion
theorem solve15680 : AffineWireTree.Solves t15680 goal := N15680.conclusion
theorem solve15679 : AffineWireTree.Solves t15679 goal := AffineWireTree.combine t15679 l15679 goal solve15680 solve15681
theorem solve15678 : AffineWireTree.Solves t15678 goal := AffineWireTree.combine t15678 l15678 goal solve15679 solve15682
theorem solve15677 : AffineWireTree.Solves t15677 goal := N15677.conclusion
theorem solve15676 : AffineWireTree.Solves t15676 goal := N15676.conclusion
theorem solve15675 : AffineWireTree.Solves t15675 goal := AffineWireTree.combine t15675 l15675 goal solve15676 solve15677
theorem solve15674 : AffineWireTree.Solves t15674 goal := AffineWireTree.combine t15674 l15674 goal solve15675 solve15678
theorem solve15673 : AffineWireTree.Solves t15673 goal := N15673.conclusion
theorem solve15672 : AffineWireTree.Solves t15672 goal := N15672.conclusion
theorem solve15671 : AffineWireTree.Solves t15671 goal := AffineWireTree.combine t15671 l15671 goal solve15672 solve15673
theorem solve15670 : AffineWireTree.Solves t15670 goal := N15670.conclusion
theorem solve15669 : AffineWireTree.Solves t15669 goal := AffineWireTree.combine t15669 l15669 goal solve15670 solve15671
theorem solve15668 : AffineWireTree.Solves t15668 goal := N15668.conclusion
theorem solve15667 : AffineWireTree.Solves t15667 goal := N15667.conclusion
theorem solve15666 : AffineWireTree.Solves t15666 goal := AffineWireTree.combine t15666 l15666 goal solve15667 solve15668
theorem solve15665 : AffineWireTree.Solves t15665 goal := AffineWireTree.combine t15665 l15665 goal solve15666 solve15669
theorem solve15664 : AffineWireTree.Solves t15664 goal := AffineWireTree.combine t15664 l15664 goal solve15665 solve15674
theorem solve15663 : AffineWireTree.Solves t15663 goal := N15663.conclusion
theorem solve15662 : AffineWireTree.Solves t15662 goal := N15662.conclusion
theorem solve15661 : AffineWireTree.Solves t15661 goal := N15661.conclusion
theorem solve15660 : AffineWireTree.Solves t15660 goal := AffineWireTree.combine t15660 l15660 goal solve15661 solve15662
theorem solve15659 : AffineWireTree.Solves t15659 goal := AffineWireTree.combine t15659 l15659 goal solve15660 solve15663
theorem solve15658 : AffineWireTree.Solves t15658 goal := N15658.conclusion
theorem solve15657 : AffineWireTree.Solves t15657 goal := AffineWireTree.combine t15657 l15657 goal solve15658 solve15659
theorem solve15656 : AffineWireTree.Solves t15656 goal := AffineWireTree.combine t15656 l15656 goal solve15657 solve15664
theorem solve15655 : AffineWireTree.Solves t15655 goal := AffineWireTree.combine t15655 l15655 goal solve15656 solve15683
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4 := by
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
    have v11714 : Valid t11714 x := by
      refine push_valid 38 t8832 ⟨negLinear l8832, true⟩ x v8832 ?_
      change 0 < evalLinear (negLinear l8832) x
      rw [evalLinear_neg, e8832]
      exact neg_pos.mpr (hneg 5771 (by decide))
    have e11714 : evalLinear l11714 x = signedMass w 4920 := eval_mask w 4920 l11714 (by decide +kernel)
    have v12104 : Valid t12104 x := by
      refine push_valid 38 t11714 ⟨negLinear l11714, true⟩ x v11714 ?_
      change 0 < evalLinear (negLinear l11714) x
      rw [evalLinear_neg, e11714]
      exact neg_pos.mpr (hneg 4920 (by decide))
    have e12104 : evalLinear l12104 x = signedMass w 7512 := eval_mask w 7512 l12104 (by decide +kernel)
    have v12105 : Valid t12105 x := by
      refine push_valid 38 t12104 ⟨l12104, false⟩ x v12104 ?_
      change 0 ≤ evalLinear l12104 x
      rw [e12104]
      exact hpos 7512 (by decide)
    have e12105 : evalLinear l12105 x = signedMass w 4921 := eval_mask w 4921 l12105 (by decide +kernel)
    have v14847 : Valid t14847 x := by
      refine push_valid 38 t12105 ⟨negLinear l12105, true⟩ x v12105 ?_
      change 0 < evalLinear (negLinear l12105) x
      rw [evalLinear_neg, e12105]
      exact neg_pos.mpr (hneg 4921 (by decide))
    have e14847 : evalLinear l14847 x = signedMass w 3407 := eval_mask w 3407 l14847 (by decide +kernel)
    have v15655 : Valid t15655 x := by
      refine push_valid 38 t14847 ⟨negLinear l14847, true⟩ x v14847 ?_
      change 0 < evalLinear (negLinear l14847) x
      rw [evalLinear_neg, e14847]
      exact neg_pos.mpr (hneg 3407 (by decide))
    exact solve15655 x (fun j => hw.nonneg _) (weights_mass w hw) v15655
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H4 := W113Vega13.PhysicalCase.solution
