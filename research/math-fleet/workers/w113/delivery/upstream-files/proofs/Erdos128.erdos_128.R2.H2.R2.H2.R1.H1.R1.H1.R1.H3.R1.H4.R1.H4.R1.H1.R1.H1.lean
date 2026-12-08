import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
def t3356 := AffineClosure.positive t3355 l3355
def l3356 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t3357 := AffineClosure.positive t3356 l3356
def l3357 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3358 := AffineClosure.positive t3357 l3357
def l3358 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,1,-1,1,-1]
def t3359 := AffineClosure.positive t3358 l3358
def l3359 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,-1,1,-1,-1,1]
def t3360 := AffineClosure.positive t3359 l3359
def t3361 := AffineClosure.negative t3359 l3359
def l3361 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3362 := AffineClosure.positive t3361 l3361
def l3362 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3363 := AffineClosure.positive t3362 l3362
def t3364 := AffineClosure.negative t3362 l3362
def l3364 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3365 := AffineClosure.positive t3364 l3364
def t3366 := AffineClosure.negative t3364 l3364
def l3366 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t3367 := AffineClosure.positive t3366 l3366
def t3368 := AffineClosure.negative t3366 l3366
def l3368 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3369 := AffineClosure.positive t3368 l3368
def t3370 := AffineClosure.negative t3368 l3368
def t3371 := AffineClosure.negative t3361 l3361
def l3371 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3372 := AffineClosure.positive t3371 l3371
def t3373 := AffineClosure.negative t3371 l3371
def l3373 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3374 := AffineClosure.positive t3373 l3373
def t3375 := AffineClosure.negative t3373 l3373
def l3375 : Linear 13 := ![-1,-1,1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3376 := AffineClosure.positive t3375 l3375
def l3376 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3377 := AffineClosure.positive t3376 l3376
def t3378 := AffineClosure.negative t3376 l3376
def t3379 := AffineClosure.negative t3375 l3375
def t3380 := AffineClosure.negative t3358 l3358
def l3380 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3381 := AffineClosure.positive t3380 l3380
def l3381 : Linear 13 := ![1,-1,-1,-1,-1,1,1,-1,1,-1,-1,1,-1]
def t3382 := AffineClosure.positive t3381 l3381
def t3383 := AffineClosure.negative t3381 l3381
def l3383 : Linear 13 := ![-1,-1,-1,1,1,1,-1,1,-1,1,-1,-1,1]
def t3384 := AffineClosure.positive t3383 l3383
def l3384 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3385 := AffineClosure.positive t3384 l3384
def l3385 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3386 := AffineClosure.positive t3385 l3385
def t3387 := AffineClosure.negative t3385 l3385
def t3388 := AffineClosure.negative t3384 l3384
def l3388 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3389 := AffineClosure.positive t3388 l3388
def t3390 := AffineClosure.negative t3388 l3388
def t3391 := AffineClosure.negative t3383 l3383
def l3391 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,-1,1]
def t3392 := AffineClosure.positive t3391 l3391
def l3392 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,-1,-1,-1]
def t3393 := AffineClosure.positive t3392 l3392
def t3394 := AffineClosure.negative t3392 l3392
def l3394 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3395 := AffineClosure.positive t3394 l3394
def t3396 := AffineClosure.negative t3394 l3394
def l3396 : Linear 13 := ![1,1,-1,-1,1,1,-1,-1,-1,1,-1,-1,1]
def t3397 := AffineClosure.positive t3396 l3396
def t3398 := AffineClosure.negative t3396 l3396
def l3398 : Linear 13 := ![-1,1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3399 := AffineClosure.positive t3398 l3398
def l3399 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t3400 := AffineClosure.positive t3399 l3399
def l3400 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t3401 := AffineClosure.positive t3400 l3400
def t3402 := AffineClosure.negative t3400 l3400
def t3403 := AffineClosure.negative t3399 l3399
def l3403 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t3404 := AffineClosure.positive t3403 l3403
def t3405 := AffineClosure.negative t3403 l3403
def l3405 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t3406 := AffineClosure.positive t3405 l3405
def t3407 := AffineClosure.negative t3405 l3405
def t3408 := AffineClosure.negative t3398 l3398
def l3408 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,1,-1]
def t3409 := AffineClosure.positive t3408 l3408
def l3409 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3410 := AffineClosure.positive t3409 l3409
def t3411 := AffineClosure.negative t3409 l3409
def l3411 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3412 := AffineClosure.positive t3411 l3411
def t3413 := AffineClosure.negative t3411 l3411
def l3413 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t3414 := AffineClosure.positive t3413 l3413
def t3415 := AffineClosure.negative t3413 l3413
def t3416 := AffineClosure.negative t3408 l3408
def t3417 := AffineClosure.negative t3391 l3391
def l3417 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3418 := AffineClosure.positive t3417 l3417
def l3418 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t3419 := AffineClosure.positive t3418 l3418
def t3420 := AffineClosure.negative t3418 l3418
def l3420 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,1]
def t3421 := AffineClosure.positive t3420 l3420
def l3421 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3422 := AffineClosure.positive t3421 l3421
def t3423 := AffineClosure.negative t3421 l3421
def t3424 := AffineClosure.negative t3420 l3420
def l3424 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,1,-1,1,1]
def t3425 := AffineClosure.positive t3424 l3424
def l3425 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,1]
def t3426 := AffineClosure.positive t3425 l3425
def t3427 := AffineClosure.negative t3425 l3425
def t3428 := AffineClosure.negative t3424 l3424
def t3429 := AffineClosure.negative t3417 l3417
def l3429 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t3430 := AffineClosure.positive t3429 l3429
def l3430 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,1]
def t3431 := AffineClosure.positive t3430 l3430
def l3431 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t3432 := AffineClosure.positive t3431 l3431
def t3433 := AffineClosure.negative t3431 l3431
def l3433 : Linear 13 := ![-1,-1,-1,-1,1,1,-1,-1,1,1,-1,-1,1]
def t3434 := AffineClosure.positive t3433 l3433
def t3435 := AffineClosure.negative t3433 l3433
def t3436 := AffineClosure.negative t3430 l3430
def l3436 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,1,-1,1,1]
def t3437 := AffineClosure.positive t3436 l3436
def l3437 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3438 := AffineClosure.positive t3437 l3437
def t3439 := AffineClosure.negative t3437 l3437
def t3440 := AffineClosure.negative t3436 l3436
def t3441 := AffineClosure.negative t3429 l3429
def l3441 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t3442 := AffineClosure.positive t3441 l3441
def t3443 := AffineClosure.negative t3441 l3441
def l3443 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t3444 := AffineClosure.positive t3443 l3443
def t3445 := AffineClosure.negative t3443 l3443
def t3446 := AffineClosure.negative t3380 l3380
def l3446 : Linear 13 := ![1,1,-1,1,1,-1,1,1,-1,-1,-1,-1,1]
def t3447 := AffineClosure.positive t3446 l3446
def t3448 := AffineClosure.negative t3446 l3446
def l3448 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3449 := AffineClosure.positive t3448 l3448
def l3449 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t3450 := AffineClosure.positive t3449 l3449
def t3451 := AffineClosure.negative t3449 l3449
def t3452 := AffineClosure.negative t3448 l3448
end W113Vega13.C08

namespace W113Vega13.C08.N3360
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3360
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3360.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x87bfd,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x3c04f,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,3771,0x111001020011,[.raw 2 0x357dff5 8 0x12e020130020704]⟩,⟨2,21059,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,11702,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,16358,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x23759,0x1001000111002,[.raw 2 0x1f7f57f 27 0x1330219310c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3360.length) := [(13631,0,0),(27057,0,1),(28236,0,2),(29655,0,3),(29050,0,4),(27753,0,5),(26865,0,6),(25964,0,7),(28118,0,8),(25450,0,9),(27810,0,10),(28241,0,11),(26401,0,12),(13819,1,1),(27051,1,2),(28328,1,3),(28333,1,4),(28000,1,5),(27642,1,6),(27729,1,7),(27921,1,8),(27553,1,9),(27843,1,10),(27648,1,11),(27070,1,12),(15167,2,2),(27031,2,3),(26623,2,4),(27054,2,5),(28008,2,6),(26750,2,7),(27479,2,8),(28059,2,9),(26550,2,10),(28073,2,11),(28935,2,12),(12956,3,3),(27210,3,4),(26718,3,5),(27981,3,6),(28341,3,7),(26382,3,8),(28717,3,9),(27647,3,10),(27414,3,11),(28800,3,12),(0x9d099,3,35),(14123,4,4),(27244,4,5),(27261,4,6),(27582,4,7),(26869,4,8),(27434,4,9),(27915,4,10),(27468,4,11),(27506,4,12),(13876,5,5),(28124,5,6),(28633,5,7),(27379,5,8),(28967,5,9),(27848,5,10),(27487,5,11),(28240,5,12),(13911,6,6),(27948,6,7),(28264,6,8),(0x3c566b,6,9),(27697,6,10),(27698,6,11),(27640,6,12),(0x84503,6,24),(0x14a680,6,34),(29428,6,38),(0x4380d,6,45),(0x404da,6,50),(14532,7,7),(28602,7,8),(28304,7,9),(28118,7,10),(27221,7,11),(27425,7,12),(13495,8,8),(29184,8,9),(27723,8,10),(27598,8,11),(28862,8,12),(14055,9,9),(27287,9,10),(27214,9,11),(27127,9,12),(0xd4103,9,49),(14374,10,10),(27991,10,11),(27297,10,12),(14095,11,11),(27666,11,12),(13714,12,12),(0x1dd84,13,51),(60137,14,25),(48482,14,29),(0x34699,14,36),(1278,14,43),(0xa2142,14,47),(0x12aca3,14,51),(22898,16,35),(10073,16,43),(43588,20,32),(0xfedde,20,35),(14154,20,38),(1869,20,43),(21907,20,49),(0x1bd9b,22,48),(0x70f64,24,36),(26759,24,47),(51431,24,48),(0x84f8a,24,51),(18121,25,27),(29772,25,31),(0x2a66e,25,45),(0x1a32e,25,50),(45364,27,47),(64811,29,45),(65724,29,46),(47140,29,49),(0x3d435,29,50),(14621,30,45),(40787,31,32),(0x3745d,31,35),(2668,31,38),(3359,31,43),(0x1ac27,31,48),(4149,32,42),(29548,32,50),(3389,34,47),(0x1f4c0b,35,36),(0x2feae,35,37),(0x3e71de,35,47),(0x23e2e0,35,51),(97283,36,38),(84353,36,43),(0x3e63a7,36,50),(1027,37,38),(38555,37,43),(34099,37,46),(1018,38,42),(39227,38,47),(52932,38,51),(0x79449,39,45),(0xf664a,39,47),(0x51eb0,39,48),(0x841b0,39,49),(55758,40,45),(23687,40,46),(28702,40,50),(1330,42,43),(67510,43,47),(50428,43,51),(77175,44,45),(0x444a8,45,50),(0x84fa8,46,49),(0x11403e,46,51),(0x9cbb3,47,50),(0xa7d8f,48,48),(0x17594c,48,51),(0x7fafd,49,51),(0x139d95,50,51),(0xcc12b,51,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(48717,![0,1,-4,0,1,0,-2,4,0,-2,0,2,0]),(2524,![37,6,-12,-40,-10,-23,10,13,-35,28,3,1,32]),(2005,![1,0,40,-8,-11,3,-1,-25,5,9,-28,1,-1]),(444,![40,1,1,-9,10,-16,-8,-30,-15,-32,14,20,-10]),(3251,![6,-17,40,4,-10,-15,2,-13,-3,-8,-15,4,22]),(0x3f059,![0,2,-1,1,0,-1,1,2,-4,0,1,1,2])]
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
theorem conclusion : AffineWireTree.Solves t3360 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3360

namespace W113Vega13.C08.N3363
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3363
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3363.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x84623e26d4685ee76ee,0x1001200111000,[.raw 2 0x1f7f57f 24 0x1350203c233122b172a05290526322101e61f321a088111]⟩,⟨2,0x19af529651788bfb2bfe,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13502492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0x11d9dace403ea366af42,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x14a3fbd546f5d381701a,0x1001200110001,[.raw 2 0x1f7f5fd 13 0x1935012b012a19070133020304]⟩,⟨2,0x4e263bf6b86754e2fb6,0x1101001210001,[.raw 2 0x177ddfd 31 0x2ac35193402ac2f02932d0d2b072a01260784230a1201b40e04f115012702]⟩,⟨2,0xdd31405c040299f3e58,0x1101001010021,[.raw 2 0x177ddfd 8 0x134020c04012702]⟩,⟨2,0xad4c90affcb4a00d192,0x101001010021,[.raw 2 0x377ddfd 8 0x134020127020c04]⟩,⟨2,0x669cc34e724e30fb382,0x110011020111,[.raw 2 0x35f5fd5 23 0x4b33032b32231020061f101a0a0e100d14035a13013502]⟩,⟨2,0x7008ff68439011bd45a,0x10110121100,[.raw 2 0x3dd775f 13 0x12b1927012619070134020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3363.length) := [(0x3676d81b11e977ae58b8,3,13),(0x49217d8aa7575989768,3,16),(0x2045697ef566032810c,3,40),(0x22cb3949f19a1599f36,6,38),(0x27a0fc4ba55778ac4f60,10,13),(0x191954ad2c8c43d8ca2c,10,14),(0x443a2f2f0f9df304858,10,40),(0xead3fe22a8e2e04a00,13,13),(0x60e8ade3135067a47888,13,35),(0xddc886d90b66b9be82,13,43),(0x13f8e52e0db3dcb1b814,14,14),(0x789eff9de7f563591dc,14,35),(0x50c1ff3285de1481774,14,43),(0x1a0c655194b2960af644,14,48),(0xabbfd2b9dc7d413cd8c,15,48),(0x500645a4c527e9e9e1e0,16,35),(0x23648a4f1a0cb07e3f0,16,43),(0x12b4eed62f073cc01e5e,16,47),(0x41a009b9afb301222,16,48),(0x127b84e6b83bd77e2d8,17,32),(0x8a69d61fc24c9e1d654,17,35),(0x1dddd8b85a726e06bb76,17,48),(0x34b276cc3e9ebda7ed0,18,43),(0xd9e81744975973b750c,20,21),(0x14c1b264a15b9cff8044,21,22),(0x4864d78a741029af9e4,21,24),(0xb9fae6e69774f70e02,21,38),(0x247ac5fc271c278f8894,21,45),(0x1f4e0fd0c8a25cc924a2,21,52),(0x1fbe11eebda4c6d049c0,21,53),(0x13aa18cefe5ff59a0300,22,47),(0xb0d6dcc92790c140afe,22,48),(0x4b742dcc1ab274514a78,23,35),(0x1e8f18fd358a7784b84,23,39),(0xeb7e8bfa5517e88944,23,43),(0x1b2d8729522be997a670,24,35),(0x3f30f6dc4356de95248,24,43),(0x5ed1327ab5a5eea95c,25,38),(0x601a5c81e213540030,25,39),(0xad76026c1d36b56a0ae,25,45),(0x1c4e466d1dbb0a708176,25,52),(0x1b0700ecdd0821801374,26,35),(0x8a3ca3e0581db27760,27,32),(0x32c6703e8154ed5491ae,27,51),(0x1f74fc896148d7a0cfc6,27,53),(0x4f79af74fc3030b1b9e,28,51),(0x34b8c3951f09ad05214,29,43),(0x621c7b1852384d46822,29,45),(0x130d21618c899208bf56,29,52),(0xb0bcc7937012bd634da,29,53),(0x69d86aef152cd2ffdd8,30,31),(0x55df1a22ed6b023ab58e,30,51),(0x63577ac75e09e077d54,31,32),(0x221d801e8bd33960383c,31,36),(0x2a1e9488aeb4a9cb6d18,31,39),(0x293a7958ff0182d8280,31,43),(0x11ef9fa12c1603508fd4,31,51),(0x4864d78a741029af9e4,32,33),(0x23cc90b4fdd7006e2c,32,42),(0x1d8ba02b4d73333d08ac,32,45),(0x59eb8968e4b980dc7b6,32,48),(0x80ef7f129c05a67069cc,33,35),(0xb018bac39c353b0696,33,43),(0xd83883bed892079d81c,35,38),(0xd934a927fddb2f388e6,35,42),(0x1058ad39208209de878,36,38),(0x16dbd070e1ffacfbdb2a,36,50),(0x1334feddcb058f1d10,38,43),(0x432fc67fd2c669fb471,38,51),(0x6879d39ee571fd6c73d,38,53),(0x1057bcdc31bde6ebee,40,40),(0xd1b1ed274538c6950,40,43),(0x221b096076ef6677696,40,49),(0x38f609c0b8ea62cb4a9,40,51),(0x2433f48a3b890006f,41,43),(0x5745551e882ac0f25c,41,50),(0x2012bf93dd6eb54d1cf,41,52),(0x4a4667d77431d542108,42,53),(0xb4cc6a830f4e88631f,43,48),(0xd9784af8627f8f33ef3,45,45),(0x1c4764321556504899d1,46,49),(0x8ac3722cc661f9a82f28,47,50)]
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
theorem conclusion : AffineWireTree.Solves t3363 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3363

namespace W113Vega13.C08.N3365
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3365
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3365.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x11227600,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x150d07e,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x784ebb4,0x1101001010021,[.raw 2 0x177ddfd 8 0x134020c04012702]⟩,⟨2,0x81f5a65,0x101001010021,[.raw 2 0x377ddfd 8 0x134020127020c04]⟩,⟨2,0x2562c2a,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013502]⟩,⟨2,0x1f296eb,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x128b63bb,0x110011000211,[.raw 2 0x35f5ff5 8 0x135020130020904]⟩,⟨2,0x1750804,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x13a0e95,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3365.length) := [(0x13d8c5,0,0),(0x27b3c6,0,1),(0x27b30d,0,2),(0x27b3b5,0,3),(0x27b1dc,0,4),(0x27b2d2,0,5),(0x27b4a8,0,6),(0x27b2a0,0,7),(0x27b362,0,8),(0x27b52d,0,9),(0x27b4b5,0,10),(0x27b214,0,11),(0x27b180,0,12),(0x13d7c0,1,1),(0x27b3a9,1,2),(0x27b1bf,1,3),(0x27b5ee,1,4),(0x27b33c,1,5),(0x27b1ad,1,6),(0x27b28a,1,7),(0x27b284,1,8),(0x27b28b,1,9),(0x27b397,1,10),(0x27b238,1,11),(0x27b336,1,12),(0x13daaf,2,2),(0x27b224,2,3),(0x27b587,2,4),(0x27b157,2,5),(0x27b1ce,2,6),(0x27b1db,2,7),(0x27b14f,2,8),(0x27b1f6,2,9),(0x27b172,2,10),(0x27b22f,2,11),(0x27b2a3,2,12),(0x13d892,3,3),(0x27b290,3,4),(0x27b39c,3,5),(0x27b1f7,3,6),(0x27b357,3,7),(0x27b3a9,3,8),(0x27b1c7,3,9),(0x27b2ce,3,10),(0x27b33f,3,11),(0x27b3af,3,12),(0x299b36b5,3,14),(0x5257007e,3,35),(0xc143572d,3,36),(0x18ea3fcb,3,47),(0x13da05,4,4),(0x27b042,4,5),(0x27b127,4,6),(0x27b230,4,7),(0x27b0ea,4,8),(0x27b15f,4,9),(0x27b02d,4,10),(0x27b2ce,4,11),(0x27b47e,4,12),(0x13da0c,5,5),(0x27b5ba,5,6),(0x27b348,5,7),(0x27b438,5,8),(0x27b5b7,5,9),(0x27b487,5,10),(0x27b2e2,5,11),(0x27b09e,5,12),(0x13d898,6,6),(0x27b3cb,6,7),(0x27b452,6,8),(0x27af01,6,9),(0x27b2f0,6,10),(0x27b3bb,6,11),(0x27b353,6,12),(0x25e77cdf,6,14),(0x862acdb,6,16),(0x8e1cee42,6,34),(0x905948c,6,40),(0x28e3ba39,6,51),(0xc12b7d3f,6,52),(0x1d2290d7,6,53),(0x13d97a,7,7),(0x27b38e,7,8),(0x27b40b,7,9),(0x27b42d,7,10),(0x27b2e8,7,11),(0x27b2a2,7,12),(0x222c6047,7,54),(0x13d9f7,8,8),(0x27b421,8,9),(0x27b3e3,8,10),(0x27b33a,8,11),(0x27b204,8,12),(0x13d592,9,9),(0x27b0d0,9,10),(0x27b4c1,9,11),(0x27b537,9,12),(0x3b1c90a,9,43),(0x2aec99af,9,45),(0x13d86d,10,10),(0x27b493,10,11),(0x27b27b,10,12),(0x13d93e,11,11),(0x27b2f8,11,12),(0x362db73,11,43),(0x2bb4a94e,11,48),(0x13da38,12,12),(0x8f28310,13,54),(0x1dfb2436,14,35),(0xd2427a,14,43),(0x960a631,14,45),(0x15986e36,14,54),(0x263b4b0,15,48),(0x125dd1cf,16,47),(0x1267a667,16,48),(0xb465690,16,54),(0xf0fff74,17,54),(0x3284b720,18,54),(0x98b616,19,54),(0x184dd5d8,20,35),(0x44d26f,21,40),(0x51524cb,21,51),(0xca6c3ca,21,52),(0x550ddd0,21,53),(0x19238f7,22,38),(0x8f423a,22,40),(0x2f28db8,22,45),(0x1d86d86b,22,49),(0x1a5fa08c,22,52),(0x1a067371,22,53),(0x6b389,23,53),(0x97482,25,38),(0x11c5f36,25,54),(0xd5ea22d,30,54),(0x1af784e,31,31),(0x6933b35,32,52),(0x1e42a03,34,43),(0x1e636cc4,34,48),(0x1bd703,35,38),(0xbbadc3,35,40),(0x3a87aa1,35,46),(0x1c024130,35,50),(0x96a7bbec,36,53),(98274,38,40),(0x64f13,38,43),(0x35fc936,38,45),(0x5c19c6d,38,48),(0xdb57f2,39,40),(0x1a112677,39,47),(0x2887d,40,40),(0x2fa55d,40,43),(0x2559a23,40,45),(0x3272f5,40,46),(0x893bb5,40,50),(0xb97af,43,43),(0x7ff814,43,45),(0x10457b0,43,50),(0x3efa6c4,43,52),(0x2c287cda,44,54),(0x305f990b,45,49),(0x6612d1eb,45,52),(0x1c3df017,45,53),(0xaa145d8,47,54),(0x9493ca3c,48,52),(0xfabf0c4,50,54),(0x92bb4721,53,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x60723,![18,10,-6,-4,-18,12,-10,14,5,-40,-39,23,4]),(0x56978,![9,3,-9,-3,-39,27,29,7,20,13,13,1,-40]),(0x19a66d,![20,-12,18,12,-40,16,16,0,6,-21,-2,32,-16]),(0x806494d,![1,-1,0,-1,1,1,-3,0,0,-4,0,0,2]),(0xad0c3,![12,-12,2,-11,11,8,-32,-1,-1,-40,-2,0,20]),(0x253f7,![5,-18,10,-40,-1,4,2,3,7,11,0,-5,-12]),(0x6fb57,![40,-4,3,9,1,-4,-10,3,-27,20,-18,-7,-1])]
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
theorem conclusion : AffineWireTree.Solves t3365 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3365

namespace W113Vega13.C08.N3367
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3367
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3367.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x199e788c1de38c60,0x1101001010021,[.raw 2 0x177ddfd 8 0x134020c04012702]⟩,⟨2,0x6948c1c58a39389f8,0x101001010021,[.raw 2 0x377ddfd 8 0x134020127020c04]⟩,⟨2,0x30797a95474e4ba4c,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201360135012e06]⟩,⟨2,0xe2a6522d14945b48,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x182be8065d88fd896,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x1110710743f9720c0,0x102001010011,[.raw 2 0x37fddf5 8 0x134020136020a04]⟩,⟨2,0x19c085dd4fdcc268c,0x1001100111200,[.raw 2 0x1f5f57f 10 0x1360130012e06013502]⟩,⟨2,0x137a0632849549b62,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x55f92af5b7ae32e1c,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13702013502]⟩,⟨2,0x26c41cd4b8eebbc0,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x26c41cd4b8eebbc0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013702]⟩,⟨2,0xfbfabb66b20fc460,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350201360130012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3367.length) := [(0xabcce6e056d9ea644,3,16),(0xda10efc07f550f80,3,41),(0x73a91820379837f8,3,42),(0xac2e8b93ee8fe5f6,10,38),(0x144af7a202635f2374,13,35),(0x1a6bdadcf017875d8,14,14),(0x41a3840aefd56110,14,32),(0x2633976831b113858,14,46),(0x5474631c20cedee90,15,35),(0x34b7ae8e2530c1c6,15,43),(0x10214e65645ce182a,15,47),(0x5a5d6b86a7f9eb6,16,43),(0x5093994ad7fd936e6,16,47),(0x11f68d2024b587930,16,53),(0x9fb65274c3443fb04,17,35),(0xbb67f3d4a744cdbe,17,43),(0x9c96534eb04acf358,18,35),(0x25b2fe577bc2161e,18,43),(0x690ecf718f25128,19,35),(0x1e425ad594c79a3ae8,20,35),(0x1058a826178868474c,20,55),(0x2720e6aa4023e984,21,22),(0x7949d767346504402,21,45),(0x2bac41e21b0585bda,21,50),(0x864f2de8d55b4d4,22,36),(0x6f42f42a21ca7706,22,43),(0x61e81cbe47173448,22,48),(0x169535d462cf2bf34e,22,55),(0x121dc98209d53ebc,24,35),(0x6b300df3128cfaae,24,43),(0xf9857b582b80b6cc,24,55),(0xa1b246cd71c478886,25,45),(0x9d7cb5202f49dabc0,28,36),(0x9e5f61bc264d6ec,28,43),(0x4de8096cf3b0c5e2,29,43),(0x14f440445c4352558,29,45),(0x29ff1f3bc857f6100,29,50),(0x43dd8b7d3c58f337c,30,36),(0x1b421df80feaa1f00,31,31),(0x51a0c3f211db9480,31,53),(0x4546750bc6b8dc2,32,38),(0xb7248611bfc6438ce,32,45),(0x12934dd0989d0f4c0,32,50),(0x620c24abeef2294bc,33,35),(0x4389fd4b2e961ec0,34,43),(0x4ac7a8e12512671a,35,38),(0x1cc748eafa7da59f8,35,42),(0x3e8b4628d4ae3b68a,35,48),(0x143e6d6299cd1e58aa,36,39),(0x90630ffbb4279f30,36,40),(0xac1b60fe0b855a82c,36,44),(0x5a92defa7ef82a42,36,50),(0x2f6c8b064a6ca71f,38,48),(0x1ef63267b8627ce1a,38,55),(0x10a5d205798dfbaa6f,39,39),(0x8959db8cd6554a3e,39,42),(0x12007aaa4fdcdba2c8,39,45),(0x1727c22bafb28837,40,43),(0x31efae3ce92ddc00,40,46),(0x7130c659b522a2c3,40,47),(0x31efae3ce92ddc00,40,49),(0x11421d55f0f87a80,40,52),(0x5f6fbde0cc516410,40,55),(0x18694060c22f6ad6,42,50),(0xe0962a7e60276b1f,43,50),(0x1c5d684dd62ab26f3,43,52),(0x69917be3290296a34,44,55),(0x7a317ce2b147490d5,45,45),(0x2510257345b57bf1c9,45,51),(0x765a391ed1352d4e,45,52),(0x26fcdb45c6cc1c8fe,46,55),(0xfb77066742ba8e534,47,47),(0x130f5dee68ae0b2d97,47,48),(0x1ee7d9ae0944d520d8,47,50),(0x630b6ff40bbc3f904,48,48),(0x478a5819ff4980084,48,50),(0x2a6b3db7f57f926319,52,55)]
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
theorem conclusion : AffineWireTree.Solves t3367 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3367

namespace W113Vega13.C08.N3369
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3369
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3369.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x27efb430706bbf2ba6c9e,0x101001010021,[.raw 2 0x377ddfd 8 0x134020127020c04]⟩,⟨2,0x2af6d758a8b8e878da32fc,0x1101001010021,[.raw 2 0x177ddfd 8 0x134020c04012702]⟩,⟨2,0x482f4179e7de0721c43490,0x102001010011,[.raw 2 0x37fddf5 8 0x134020136020a04]⟩,⟨2,0x62967ea8f3519782f121e,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013602]⟩,⟨2,0x2f9fcef5c0571f1a626c74,0x201001010011,[.raw 2 0x3f7ddf5 12 0x1340201370136012f020a08]⟩,⟨2,0x13cea69e712a271d80efd8,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xaa99050fa103642756152,0x1012110101100,[.raw 2 0x1dd775f 8 0x136020a04013402]⟩,⟨2,0x1049733c1af977385a8df0,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201360135012e06]⟩,⟨2,0x456c15353cc819150a616a,0x100101011002,[.raw 2 0x37ddd7f 27 0x13802192e0c2b022a04a6220a1a0a16781578140a0f6e0e04f115]⟩,⟨2,0x25b7f39a6638edfb74809e,0x1011010100112,[.raw 2 0x1d777d7 27 0x192e0c2b022a04a6220a1a0a16781578140a0f6e0e04f115013802]⟩,⟨2,0x1e9a7a1c01997a04d37030,0x1000101111200,[.raw 2 0x1fdd57f 12 0x13002060401370136012e06]⟩,⟨2,0x121456c99c2079a17dc6fc,0x210010000111,[.raw 2 0x3df7fd5 10 0x137020136012f012e06]⟩,⟨2,0x3e03e1c386d849428db04,0x110001010211,[.raw 2 0x35fddf5 10 0x1350130012e06013602]⟩,⟨2,0xd86fbdc9389e2f41b2b8a,0x1210010000111,[.raw 2 0x1df7fd5 8 0x137020c04012c02]⟩,⟨2,0x4a0baf19cc6acf60fa7a96,0x100100121100,[.raw 2 0x37df75f 12 0x1370130012c060131020a04]⟩,⟨2,0x1972babb74e7bd4e50afe,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x35c584cbfa2dab47c37fec,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350201360130012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3369.length) := [(0x18b70bb121b80da49671b2,3,40),(0x14f2c95fffbbab5eec070c,6,41),(0x2e33b76ce0ea9dcb462e62,10,40),(0x2bf749321af4ad813176d0,13,14),(0x5a26851aa6ccc09afb5470,14,16),(0x4df448d193d746f0344de8,14,35),(0xa36b0d874f2bf37d689d6,14,43),(0x8ed53ed9fadf63e9dec278,14,52),(0x53859fab2a905b5a16b90,14,55),(0xa12a70b740def3cfc80808,15,48),(0x308f94e0818bae95652a80,15,56),(0x3ffb7e5b025517d1690b68,16,22),(0x8277d316f5e9292b4d791c,16,47),(0xb142c4580915d08d295468,16,55),(0xd2900a8806fc83397ab538,16,56),(0xe2b6812f867c2ca9aafb4,17,48),(0x4f77a7d83ddb50f92b87c,17,52),(0xd195c923db89bf615429ca,18,52),(0x996498b8b57de0e0f5570,20,20),(0x46c1b7f2db2169f442d0b6,20,39),(0xb30275b012f33c9d973e,20,40),(0x81ecc97a951ae31dff984,21,21),(0x1b3bff4fafa204675da774,21,25),(0x8e329491f7adb312ccfe0,21,32),(0x1f29b4c299c6ab007a4470,21,35),(0x2ac67b6419482120acc1a,21,38),(0x54a8660a2b7675f01ff50c,21,39),(0x5bf45db06b33c725e5562,21,42),(0x70a15f8e5f77acf42235e4,21,55),(0x17545e1e5d71a19809c7fc,22,25),(0x906aec4c9542601405070,23,24),(0x1e1153e3aaacafd7ff08e4,23,29),(0x487ec51143810ed17f26e,23,44),(0x33871ee9856b9cc99f866,23,45),(0x1979a496392512141b704,25,43),(0x14a1ec316c84ee66e84a80,26,35),(0x854ce0b77dc5bff3022acc,26,48),(0x415f79856c6a8542e3b7a8,27,39),(0x429bc3a0e7f49f459336,28,38),(0xca4b0d04f2825536994e4,28,49),(0xd93cef5d2b18a15fc0f1a,28,51),(0x5a647522b71f88558fc54,29,29),(0x2d2d4a530e088bfcce608,29,31),(0x52256c43dae5c74d9a2250,29,56),(0x1e0419163e92dff76fd0ac,30,31),(0x16e6dfbabc84b04d78469c,30,32),(0x2acdad12d5bc16eb5cd810,31,55),(0x643634522eb78c02546754,31,56),(0x14730aecd59039d9299148,32,32),(0x42f62e849f9c129c76f9e,32,38),(0x669f07c35063d3140832e,32,42),(0x2be3d00ac02521ce7cb004,33,50),(0x19662209d2a4c8d5ed00e2,33,52),(0x85a83b8b7050a0f318154c,33,56),(0x36f3c1a7fd5f062329b52,35,38),(0x156a2a2ab0097c04380fb4,35,42),(0x1fda491d1b0c2665564470,35,43),(0x3174bec75f9d89732b91e,38,39),(0x8dba59fdd0d31e5f31ac,38,43),(0xda5e87a73a3f8b6199eac,38,48),(0x42325aa040a63da9d6492,38,56),(0xef6ce6b14e4d8a915ecbb,39,40),(0x15fd74e4f1af8f719cca8,40,43),(0x20bb27aeec1b1e8f625ca2,40,49),(0x5abcfd702440d230cab9c,40,56),(0x23cd078ba8758cfd8953b,41,48),(0x9ad74ebe51c81de820f9f,41,56),(0x3f2f78531682ff360eccd,42,48),(0x8ba08253ff016005f6753,42,49),(0x8436aa4baee67286d5ea5,42,51),(0x17472014c1a1fb1849e26,42,52),(0xdcddba73e5c2ca5f0a297,43,47),(0x2e68601213c1ea7ad53ca,43,48),(0x1d3cdc7c4dd8ecb929066,43,54),(0x15a559906b17ea2d8b2777,43,55)]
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
theorem conclusion : AffineWireTree.Solves t3369 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3369

namespace W113Vega13.C08.N3370
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3370
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3370.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,82099,0x1101001010021,[.raw 2 0x177ddfd 8 0x134020c04012702]⟩,⟨2,70049,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,70748,0x101001010021,[.raw 2 0x377ddfd 8 0x134020127020c04]⟩,⟨2,987,0x101001011021,[.raw 2 0x377dd7d 8 0x132020138022404]⟩,⟨2,33651,0x100101210001,[.raw 2 0x37dddfd 12 0x12d02240223060138020304]⟩,⟨2,5132,0x100101211001,[.raw 2 0x37ddd7d 12 0x12d02240223020308013802]⟩,⟨2,45856,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013602]⟩,⟨2,0x21539,0x210010000111,[.raw 2 0x3df7fd5 10 0x137020136012f012e06]⟩,⟨2,1279,0x210010001111,[.raw 2 0x3df7f55 12 0x1370203040138012f012d06]⟩,⟨2,52564,0x110010000211,[.raw 2 0x35f7ff5 12 0x1370201360130012e020608]⟩,⟨2,12565,0x1201101110000,[.raw 2 0x1f5d5ff 12 0x138012f012d060137020304]⟩,⟨2,17866,0x1201101111000,[.raw 2 0x1f5d57f 10 0x136012f012e06013702]⟩,⟨2,23645,0x1001101111200,[.raw 2 0x1f5d57f 12 0x1360130012e020608013702]⟩,⟨2,0x1b117,0x1012010100110,[.raw 2 0x1df77d7 8 0x13802012d020304]⟩,⟨2,41725,0x1012010101110,[.raw 2 0x1df7757 8 0x138020304012d02]⟩,⟨2,23112,0x1000100121100,[.raw 2 0x1fdf75f 31 0x130027d377d344b3232317d2e032b052801c82708261e1b1e193c0d039019]⟩,⟨2,0x213db,0x1000100111200,[.raw 2 0x1fdf57f 10 0x1300201360135012e06]⟩,⟨2,81958,0x100100121100,[.raw 2 0x37df75f 12 0x1370130012c060131020a04]⟩,⟨2,50221,0x110100121100,[.raw 2 0x35df75f 12 0x1370130012c020a08013102]⟩,⟨2,3012,0x110011000211,[.raw 2 0x35f5ff5 10 0x1350201360130012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3370.length) := [(3172,0,0),(5108,0,1),(3795,0,2),(4852,0,3),(3840,0,4),(4435,0,5),(6345,0,6),(5887,0,7),(4126,0,8),(4719,0,9),(4788,0,10),(5766,0,11),(3962,0,12),(2732,1,1),(4181,1,2),(4818,1,3),(5230,1,4),(3943,1,5),(5323,1,6),(4783,1,7),(4672,1,8),(5125,1,9),(5942,1,10),(4712,1,11),(4420,1,12),(2955,2,2),(4688,2,3),(5067,2,4),(5516,2,5),(3570,2,6),(4326,2,7),(5145,2,8),(4438,2,9),(4241,2,10),(4137,2,11),(5335,2,12),(3101,3,3),(4762,3,4),(4741,3,5),(4767,3,6),(4822,3,7),(4829,3,8),(4721,3,9),(4838,3,10),(4880,3,11),(4731,3,12),(0xf7bbc,3,16),(0x49089,3,29),(0xee476,3,51),(2689,4,4),(4387,4,5),(5057,4,6),(4141,4,7),(4868,4,8),(5661,4,9),(5632,4,10),(4086,4,11),(5176,4,12),(2924,5,5),(3900,5,6),(4792,5,7),(4994,5,8),(4263,5,9),(3439,5,10),(4821,5,11),(5254,5,12),(2289,6,6),(5230,6,7),(4575,6,8),(4350,6,9),(5575,6,10),(5241,6,11),(3963,6,12),(0xb72ec,6,16),(0xcb5ff,6,37),(0x153200,6,39),(0x23ffdf,6,44),(0x400cf,6,47),(44711,6,51),(0x1e04e0,6,52),(0xf8217,6,54),(2789,7,7),(4419,7,8),(4322,7,9),(4527,7,10),(5405,7,11),(4295,7,12),(2493,8,8),(4890,8,9),(4630,8,10),(4676,8,11),(5125,8,12),(2522,9,9),(5387,9,10),(4389,9,11),(4959,9,12),(3522,10,10),(4380,10,11),(4308,10,12),(2860,11,11),(4160,11,12),(2731,12,12),(1567,12,43),(0x618fe,12,47),(0xab051,12,50),(0x67219,12,52),(0x34979,14,35),(246,16,43),(0x190e0,21,47),(17501,22,43),(0x2c46e,22,47),(0x287ed,22,49),(0x2221d,25,45),(4686,29,45),(72837,29,49),(0x4fe0d,31,35),(0x25184,34,48),(0x7456a,35,45),(0x85ce5,35,48),(0xf0728,35,54),(0x95242,36,39),(63722,36,43),(0x8cd14,36,44),(0xd35aa,36,45),(0xec361,36,47),(0x9f825,36,50),(0x166f67,36,51),(0xe603a,36,54),(0x2611db,36,55),(44398,38,48),(0x5021e,39,45),(55206,39,54),(2284,40,43),(6382,40,49),(0x187d4,43,47),(23824,43,49),(21335,43,50),(37361,43,52),(14826,43,54),(9700,43,55),(0x4105c,44,48),(0xc7e4e,45,47),(0xb9910,45,52),(0xbd11f,47,48),(0x7982c,47,50),(0xac989,48,48),(0x1fe5c,48,50),(0xa1f3c,48,52),(0x33324,48,54),(0x7701b,48,55),(0x113927,48,56),(0x44344,49,49),(63160,50,52),(0x3751e,53,55),(0x5ccf7,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(194,![21,-19,0,0,-28,22,0,20,-4,-19,-40,22,-5]),(640,![5,-21,-8,-1,-3,12,0,18,36,30,-1,-34,-40]),(1212,![3,-2,-40,0,17,-8,2,-17,10,31,-36,10,22]),(634,![16,8,-6,0,-7,11,-3,36,-26,14,2,-40,39]),(288,![40,21,-36,2,-6,-27,32,19,-13,1,26,20,-26]),(387,![21,-1,-11,-1,16,-6,-40,-1,4,-17,3,-5,-4]),(1065,![0,0,0,40,0,0,-1,0,1,-1,0,0,0])]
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
theorem conclusion : AffineWireTree.Solves t3370 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3370

namespace W113Vega13.C08.N3372
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3372
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3372.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x8bf71c709abac735c46,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x3d54d2137d8a4e95c4e6,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x54a6d73d1f945e3e5086,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,0x428cc69b043423d8fe1e,0x100101011002,[.raw 2 0x37ddd7f 27 0x13502192e0c2b022a04a6220a1a0a16781578140a0f6e0e04f115]⟩,⟨2,0x798874b34432bde92f6,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x25b182cdb1c1bea0d9e,0x1000110121100,[.raw 2 0x1fd775f 32 0x2d352d3428332d313230022b5023041e021926181210020f020e01911b012e02]⟩,⟨2,0x6206bf61115ee25d616,0x1010210101100,[.raw 2 0x1df775f 8 0x13402012d020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3372.length) := [(0x2aa74fc98b9a4876ca10,13,13),(0x18bda4066eb74facb08,13,40),(0x2494a0f8b162ace80e8c,14,14),(0x1309d7c3a6822e4ce71c,14,16),(0x14e2f87b3344d0dcddc8,14,21),(0x4176b8ba8e45960b000,14,25),(0xaee6db4eb0e4f09499a4,14,35),(0x1878dd8b512d66354bc,14,42),(0x61a04c1e63cb0edfc5e,14,43),(0xe99be0dd2ea3da6ddbc0,14,48),(0x12bde9a79125b17f80338,15,35),(0x9fd737838ed9a17f55f8,15,53),(0x4a6b23b6eedb8f022e4,16,16),(0x201eca2f97b77493b286,16,51),(0x23f52246679d068d426c,16,52),(0xf10b30a331a23d412382,16,53),(0x86a9386d29be945e9c,17,43),(0x2d28a12afb70565df802,17,48),(0x4e8e62043bd7c5901b10,17,50),(0x210d61e5e795ff7f25e,17,53),(0x6d66f1d3f1a40a27538c,19,35),(0x1867237f5a3c16baab66,19,50),(0x3fb33068dbfd3f116a30,20,35),(0x59d5808902763e98a36,20,46),(0x5a404286602b261d3c78,20,51),(0xf7e1e474a7ee3f858,21,21),(0x8506803c67b1d05a4448,21,35),(0x56159ec4053efe5cb6,21,42),(0x58d0bfadb9fb8bba69cc,21,45),(0x135d922f2b4e4289d10c,22,25),(0xf9fabb384cbd8269d96,22,47),(0x27317f16087bfe687174,23,35),(0x6b7f3441249cfc67b592,23,45),(0x18cc45852ae4b3c607ba,23,50),(0x4b63059b63837d41b3c,24,25),(0xc8f4357760d169e27e,24,43),(0xe97bcba309fa9159b68,24,45),(0x62ac78a18227c0836e20,24,48),(0x3cc8b2867d5954aa4d9e,24,50),(0x1585ff20f36b78d2db96,24,51),(0x417848b8453b291bdde8,24,53),(0x1b4af0623c4964fcdb6,25,38),(0x14f7ef885ea1f2dbcb54,25,45),(0x537e245d23e96bcb0b94,26,35),(0xa93cadc7f593612cd30,27,29),(0x5a70a71895a4b5c9728,27,45),(0x201eca2f97b77493b286,27,49),(0x28c673e3d8482f5be154,27,50),(0xa689c3d07606b4f1734,27,51),(0x14a2c0ab4d71485b30ea,28,53),(0x194248bc64c802fd4aa,29,38),(0x33cee10a1f33c634d8d2,29,39),(0xa1109a13ba46227fe360,29,45),(0x8e596f9a309962051b1c,29,50),(0x2d1e3c970950e110eabe,30,51),(0xa1e82e8301d1b81b3ce,30,53),(0x38f2411bdbc7447d2c96,31,47),(0x50af357808685f22c86a,31,53),(0x9baabf6f9063e27b64a6,32,45),(0x686d689446b68555cf76,32,48),(0x84672e5ac0df3caa6210,33,35),(0x19997fdb32a00f486b52,33,45),(0x116ed1c7ef53552775c,34,38),(0x3ae55c6165beb9db546e,34,49),(0x18e469cab846cc32222c,35,41),(0xbaede4af2feeb3efb8c,35,42),(0x2052bd76491ea1d1808,35,43),(0x6fb399a6a7c182e836,36,38),(0x1c0e4d0be561d5067cb,38,39),(0x14a9fda0c95dd959616,38,47),(0x20efd67309da86a052c,38,51),(0x2ee635ebb90c9324a8d,40,46),(0x12d8c166d8e0df506cf,40,49),(0x7faaa20c30a16a0bd73,40,51),(0xe8bc3ae7ed0ef84993c,42,48),(0x10fa1153515874269ca0,42,51),(0x7a3b05547bb79bc0881,43,45),(0x4708e2313aaa9614792,43,47),(0x1e85838b0d1495fe93e,43,48),(0xd3f6f2e0ac51b5b336,43,50),(0x2e7224deffd907172f3,43,53),(0x89ca5232f44d88475e20,44,49),(0x120d5ddafc7f97c26a99,44,53),(0x1231ef0282f5df14dc84c,45,49),(0x4b0d90720cc7d696b6a7,50,50)]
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
theorem conclusion : AffineWireTree.Solves t3372 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3372

namespace W113Vega13.C08.N3374
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3374
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3374.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,74246,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x39038,0x102101010001,[.raw 2 0x37dddfd 10 0x12d0201350134013206]⟩,⟨2,23552,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020134020104]⟩,⟨2,0x1f2fe,0x100101211001,[.raw 2 0x37ddd7d 14 0x1340132012d022402230a013502]⟩,⟨2,30548,0x102101011001,[.raw 2 0x37ddd7d 10 0x1340132012d06013502]⟩,⟨2,0x1c774,0x100100121100,[.raw 2 0x37df75f 12 0x13602220401340131012e06]⟩,⟨2,9062,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,0x2824b,0x110100121100,[.raw 2 0x35df75f 12 0x1360134012e022208013102]⟩,⟨2,58349,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,94896,0x1020110101100,[.raw 2 0x1fd775f 6 0x13402012e02]⟩,⟨2,33262,0x1010210101110,[.raw 2 0x1df7757 8 0x134020104012d02]⟩,⟨2,33793,0x1012010101110,[.raw 2 0x1df7757 10 0x1350134013206012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3374.length) := [(6417,0,0),(13543,0,1),(12292,0,2),(12936,0,3),(13511,0,4),(12896,0,5),(13295,0,6),(13535,0,7),(13131,0,8),(12468,0,9),(12959,0,10),(13020,0,11),(13163,0,12),(6234,1,1),(13793,1,2),(13137,1,3),(12580,1,4),(13102,1,5),(12730,1,6),(12336,1,7),(12983,1,8),(13637,1,9),(13188,1,10),(13177,1,11),(12742,1,12),(5964,2,2),(12936,2,3),(13818,2,4),(12838,2,5),(13671,2,6),(14107,2,7),(13340,2,8),(12091,2,9),(12793,2,10),(12958,2,11),(13334,2,12),(6351,3,3),(13008,3,4),(12673,3,5),(13391,3,6),(13577,3,7),(13243,3,8),(13051,3,9),(13199,3,10),(13020,3,11),(12978,3,12),(0x481140,3,35),(35823,3,43),(0x31307,3,53),(6206,4,4),(13018,4,5),(12742,4,6),(12432,4,7),(13015,4,8),(13677,4,9),(13352,4,10),(13113,4,11),(12642,4,12),(6324,5,5),(13480,5,6),(13685,5,7),(13342,5,8),(12998,5,9),(13162,5,10),(13064,5,11),(12979,5,12),(6273,6,6),(12310,6,7),(12707,6,8),(13503,6,9),(12954,6,10),(13005,6,11),(13124,6,12),(0x24e34,6,24),(0x5fa5ba,6,34),(0xc9285,6,45),(5925,7,7),(12627,7,8),(13826,7,9),(13084,7,10),(13159,7,11),(13094,7,12),(0x19b3ab,7,36),(4567,7,43),(0x360cc,7,47),(6399,8,8),(13175,8,9),(12939,8,10),(12955,8,11),(13126,8,12),(6227,9,9),(12775,9,10),(12886,9,11),(13435,9,12),(6529,10,10),(12987,10,11),(13154,10,12),(6519,11,11),(13159,11,12),(63181,11,43),(0x19a4c8,11,54),(6543,12,12),(0x2b2b76,12,52),(59031,13,31),(17771,13,50),(0x4d278,13,52),(6305,14,40),(21093,14,43),(0x77adb,14,45),(0x92f35,14,50),(29866,14,54),(24330,16,43),(0x807ba,16,54),(0x58aeb,17,54),(0x4e513,18,54),(0x7f259,22,35),(580,22,40),(0x8a11f,22,54),(0x19c09,23,35),(20486,24,43),(66025,24,47),(16742,24,52),(33992,25,25),(0x3cb93,25,47),(18288,27,54),(10901,29,51),(0x76951,29,54),(0x33885,30,54),(0xb38b9,31,35),(14464,31,40),(0x31761,31,46),(63798,31,47),(0xbc00d,31,54),(0x53edb,32,54),(64332,33,54),(0x116764,34,54),(87960,35,43),(0xcc024,35,45),(0xabd4b,35,48),(0x2005a3,35,49),(0x2dddf2,35,52),(15136,36,40),(0x5fad6,36,45),(0x17dd55,36,51),(0xcced7,37,50),(23045,38,52),(0x1aa19,39,47),(16020,40,45),(2887,40,49),(593,43,43),(0x188e0,43,45),(25012,43,47),(84742,43,50),(0xa396c,45,45),(0x282006,45,47),(0x4a31f,47,49),(0x467e0,47,50),(0xf3d62,48,52),(0xc5130,49,50),(0x6f3a0,50,52),(0x543fd,52,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(599,![24,-2,3,-5,-23,0,-8,13,-4,-25,-31,40,24]),(706,![2,-3,4,1,-3,1,-2,-4,-1,3,1,0,-1]),(139,![24,-29,40,9,-26,12,-23,-40,-9,31,8,5,-9]),(93583,![1,-1,-1,2,0,-3,0,1,-1,0,4,2,1]),(73486,![1,-1,1,-4,-1,1,1,1,0,-2,2,1,-3]),(0x1be44,![3,-1,1,-2,-2,0,2,0,-2,-3,-1,3,4]),(1011,![33,-10,7,-6,1,-2,-34,-29,-4,-24,40,15,-29]),(83964,![0,3,-4,2,1,-3,-1,1,2,-2,1,2,2]),(638,![7,-10,9,-36,-26,-40,28,31,24,19,24,8,-24])]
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
theorem conclusion : AffineWireTree.Solves t3374 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3374

namespace W113Vega13.C08.N3377
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3377
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3377.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x219b17fd40172611c9d14,0x1001200111000,[.raw 2 0x1f7f57f 24 0x1380203c233122b172a05290526322101e61f321a088111]⟩,⟨2,0x2032b460de4315b52d5c4,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13802492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0xb5bd99c53bebb8c3d766,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0xc6bcab277a3174052686,0x1000200111100,[.raw 2 0x1fff55f 14 0x130020136013401330132012d0a]⟩,⟨2,0xd72b346d8b332606b9fc,0x101001210011,[.raw 2 0x377ddf5 10 0x12d0223020106013402]⟩,⟨2,0x2de3099e1207d79f7212,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,0x492b2706c7032d4a4e96,0x1000110121100,[.raw 2 0x1fd775f 8 0x130020704012e02]⟩,⟨2,0x394c1572dfb4b8599fde,0x102101010001,[.raw 2 0x37dddfd 10 0x12d0201350134013206]⟩,⟨2,0xffba1628fe169c7017c8,0x1101001210001,[.raw 2 0x177ddfd 31 0x3f43803f42f03f42d152b0a2a01290c8e230a120a1102b60e089a15012702]⟩,⟨2,0xfe443ec41042d7bea238,0x1001200110001,[.raw 2 0x1f7f5fd 15 0x1938012b012a190701340133013206]⟩,⟨2,0x267af88845eaf9d793a2,0x1001000111021,[.raw 2 0x1f7f57d 10 0x1360132013006013302]⟩,⟨2,0x43c6509628ea497776ec,0x1001011020011,[.raw 2 0x1f75ff5 8 0x131020137022204]⟩,⟨2,0x2a78233231c47e07f910,0x110100121100,[.raw 2 0x35df75f 8 0x137022204013102]⟩,⟨2,0x10d4f8d38069c1b08568e,0x120101011100,[.raw 2 0x37ddd5f 6 0x13702013602]⟩,⟨2,0x4274f9d8387c4a3aa308,0x110011020111,[.raw 2 0x35f5fd5 23 0x5370f33012b0a230220041e041a040e040d1913013802]⟩,⟨2,0x1b3e315c15b0fa4aeb90,0x1012010101110,[.raw 2 0x1df7757 10 0x1350134013206012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3377.length) := [(0x3a959bd6d3b26f52f6b0,13,13),(0x4f0fd33739602fbf53010,13,35),(0x16a975dfa1506d03f082,13,40),(0xbddb49d7100feae079c,13,43),(0x17b257bcac6ac7b7d4336,13,50),(0x2f2086c098cbdf3903e44,14,14),(0x1853c12961069babc51c,14,32),(0xa74762e1f670de81fff28,14,35),(0x4d9f089fea3882cb28e,14,38),(0x22c5baf697ee37ffc3ac,14,43),(0x4dcc0e649a1c3a59d490,14,47),(0x494ce9caea0d9a0106ec2,14,48),(0x2a80b5192cafb34244890,15,47),(0x2cb8d8068693d9d395cdc,16,35),(0x223be0b474edadbe2596,16,43),(0x370be1431420b0888bc2a,16,48),(0x31bf0a3885052daa9f444,16,50),(0x45f1e6b303001a5a651d2,16,52),(0x38d8877eb97ae8a23418,16,55),(0x44ad9575845d4617674c,17,43),(0xdaa7b894323d95872c7c,17,48),(0xe92d425bb087d391834,18,43),(0x6e679f07f1a7f195c20,19,43),(0x419b24ab76fca7a87a056,19,50),(0x4dfb6adbd1d3fbe34546,21,45),(0x6bf7fabbe8c85e111c8a,21,46),(0x79b6c36b9056ac4766a50,21,56),(0x124a98c883a1fba138ea2,22,54),(0x6ac425d4bce06f0baaf3c,23,35),(0x7da877de3440ab28954,23,43),(0x2078334b283a263380a7a,23,51),(0x69634149a9a7f7d5e8b4,24,25),(0x4c766102e1385a5cfc0c,24,43),(0x36ddd47813053bbc86bc,25,39),(0x18b5abb8faa2cffb40a56,25,45),(0x1c983e96283ad1072d75c,25,50),(0x97215ab92e50582a26fc,25,51),(0x2174e2a81be5d3efb1d56,25,54),(0x5198860bfc50016e13884,26,35),(0x9d02049f81c988cc7678,26,56),(0x439879aaabd4e5e00180,27,45),(0x6ef339977c6014caf2104,27,51),(0x892701300421ab9f119c,29,29),(0x75582043c19de6586c28,29,32),(0x3e753d0c7ef1625182dc,29,43),(0xdb356a9f0d8a7e6b1a80,30,31),(0xa3f956d84b486f960c2c2,30,51),(0xa5f758a1400d32a07e0,31,40),(0x873434a6b4b1833621d8,31,43),(0x399a664d1a6dc7fdba84,31,47),(0xbaa49807bf41f3ec608c,32,45),(0x115a0f3211f6ef6f38ae,32,55),(0xce57b92f14b560981e5d8,33,35),(0x54fc0c485424c10fc50,33,43),(0x6dcb00f1926fcd57d7bc,33,50),(0xf198fcd6c73f17c05928,35,38),(0x7aa415a592196928e1a2,35,40),(0x20ab16d145ccdd13667cc,35,42),(0xae6c77c9e1f62629b7,38,46),(0xd41a06c6add516b4e88,38,47),(0x10fd7e48861cab107d0d1,38,56),(0x5e5e9d979ac1f412471,40,43),(0x1ca1cbc32257afdb9f4f,40,49),(0x56314115b111f15d59c,40,50),(0x51e976009fc2f4990b6b,40,51),(0x2c44e067d6351fdd2b77,40,55),(0x766d554a5d4ceff5c77,41,49),(0x12a07f89999499220609,41,50),(0xa29be2f8b4270cbab538,42,45),(0x85d780e932e851b084d2,42,56),(0x199427550e7553cba49d,43,47),(0x1bcc6a35e145749b532aa,47,47),(0xc331538dd52b65aa566c1,47,50),(0x90e2a56fa5b8bd6720c9,49,54),(0xd625ae3fac4c05afab49,53,53)]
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
theorem conclusion : AffineWireTree.Solves t3377 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3377

namespace W113Vega13.C08.N3378
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3378
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3378.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,96738,0x1000100111200,[.raw 2 0x1fdf57f 8 0x130020138020904]⟩,⟨2,3467,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,14824,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,96978,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,4050,0x102101010001,[.raw 2 0x37dddfd 10 0x12d0201350134013206]⟩,⟨2,0x313e5,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,54649,0x100101211001,[.raw 2 0x37ddd7d 14 0x1340132012d022402230a013502]⟩,⟨2,29407,0x1001011020011,[.raw 2 0x1f75ff5 8 0x131020137022204]⟩,⟨2,16663,0x110100121100,[.raw 2 0x35df75f 8 0x137022204013102]⟩,⟨2,31638,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,86976,0x1012010101110,[.raw 2 0x1df7757 10 0x1350134013206012d02]⟩,⟨2,73589,0x1001200111001,[.raw 2 0x1f7f57d 14 0x136013401320130012d0a013302]⟩,⟨2,79796,0x110011000211,[.raw 2 0x35f5ff5 8 0x138020130020904]⟩,⟨2,86503,0x1001100111002,[.raw 2 0x1f5f57f 14 0x136013401320130012d0a013802]⟩,⟨2,66155,0x110011000112,[.raw 2 0x35f5fd7 14 0x138020136013401320130012d0a]⟩,⟨2,48695,0x1020110101100,[.raw 2 0x1fd775f 6 0x13402012e02]⟩,⟨2,8174,0x1010210101100,[.raw 2 0x1df775f 8 0x13402012d020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3378.length) := [(2934,0,0),(5167,0,1),(4727,0,2),(3319,0,3),(4577,0,4),(3927,0,5),(4343,0,6),(4258,0,7),(4154,0,8),(4360,0,9),(3405,0,10),(4184,0,11),(4603,0,12),(2300,1,1),(4638,1,2),(4112,1,3),(4544,1,4),(4326,1,5),(4394,1,6),(4589,1,7),(4475,1,8),(4157,1,9),(4156,1,10),(4487,1,11),(4384,1,12),(2269,2,2),(4228,2,3),(4112,2,4),(4415,2,5),(4577,2,6),(4957,2,7),(4635,2,8),(4461,2,9),(4616,2,10),(4589,2,11),(4278,2,12),(2566,3,3),(4964,3,4),(5307,3,5),(4959,3,6),(4177,3,7),(4767,3,8),(4769,3,9),(0x10e0f2,3,10),(4585,3,11),(5614,3,12),(61136,3,43),(0x1ab31d,3,47),(2411,4,4),(4371,4,5),(4238,4,6),(4417,4,7),(4294,4,8),(4819,4,9),(5206,4,10),(4259,4,11),(4366,4,12),(2585,5,5),(4786,5,6),(4465,5,7),(4795,5,8),(4237,5,9),(4205,5,10),(4837,5,11),(4927,5,12),(2340,6,6),(4579,6,7),(4721,6,8),(4135,6,9),(4675,6,10),(4934,6,11),(4214,6,12),(0x993a3,6,34),(2217,7,7),(4478,7,8),(4582,7,9),(4345,7,10),(4522,7,11),(4651,7,12),(2356,8,8),(4334,8,9),(4415,8,10),(4793,8,11),(4552,8,12),(2487,9,9),(5647,9,10),(4246,9,11),(4209,9,12),(29141,9,43),(2374,10,10),(4059,10,11),(4870,10,12),(0x82b8e,10,52),(2448,11,11),(4589,11,12),(50318,11,43),(0x21962f,11,48),(2310,12,12),(0x73f775,12,35),(3745,13,43),(0x4133d,13,50),(0x4b8c8,14,35),(13722,16,35),(49098,16,47),(0x18899,16,52),(0x2dd43,17,50),(0x6c270,18,35),(1777,18,43),(1138,20,43),(48056,21,50),(0x1997f,22,35),(686,22,43),(93179,23,50),(0x1daba,24,35),(4263,24,43),(0x8b441,24,48),(0x2ac34,24,50),(0x63711,24,54),(68369,25,34),(2274,25,40),(0x2e504,25,45),(984,28,43),(0x488fa,29,45),(0x3624f,29,50),(41841,31,47),(13376,32,47),(0x8181b,35,45),(0x65a6a,35,48),(0x108950,35,52),(0x1d8890,36,52),(0x9034e,37,50),(204,38,43),(13137,38,48),(2107,38,50),(29621,39,45),(0x5ae89,39,47),(6269,40,48),(19374,41,50),(17378,42,50),(5267,43,44),(54253,43,50),(7352,43,54),(0x36f5a,44,47),(0xb6ef3,45,47),(0x422da,45,48),(0x5575f,45,54),(27666,46,52),(23536,47,48),(0x1b610,48,48),(0x74311,48,50),(0x87563,49,54),(0x4e406,52,54),(28144,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(8,![0,13,-20,-8,-8,28,-3,15,28,-4,-30,-10,-40]),(448,![14,-1,7,28,-11,-2,-12,3,-2,-25,40,14,-40]),(0x20695,![3,0,1,1,-1,-2,0,0,-2,-3,0,2,4]),(337,![8,-28,-40,7,30,0,-16,36,-26,33,-3,-29,39]),(0x2b864,![2,-4,-2,-4,3,0,1,-1,2,-2,-1,1,-1]),(20382,![2,2,1,-1,-3,1,1,1,1,-3,-4,2,0]),(79,![25,21,11,-8,-33,9,9,7,9,-32,-40,16,1]),(52895,![0,1,2,2,1,-3,1,1,-3,-4,2,1,3]),(625,![13,8,-11,-5,4,-3,-13,2,-4,19,-21,-22,40]),(334,![28,-2,-40,20,-14,3,-6,37,6,-3,21,-3,-8]),(505,![23,9,15,-40,-5,-29,-9,9,-9,10,13,-10,-20])]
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
theorem conclusion : AffineWireTree.Solves t3378 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3378

namespace W113Vega13.C08.N3379
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3379
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3379.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1edba,0x1000200111100,[.raw 2 0x1fff55f 14 0x130020136013401330132012d0a]⟩,⟨2,0x406b0,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x1b274,0x121001010011,[.raw 2 0x377ddf5 6 0x12e02013402]⟩,⟨2,47199,0x111001020011,[.raw 2 0x357dff5 8 0x12e020130020704]⟩,⟨2,145,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,44999,0x100101211001,[.raw 2 0x37ddd7d 23 0x4b3719321930192f192d012b01281e20141f4b13013502]⟩,⟨2,41984,0x1000110121100,[.raw 2 0x1fd775f 8 0x130020704012e02]⟩,⟨2,0x1ebe8,0x1001020110001,[.raw 2 0x1f7f5fd 15 0x1937012b0126190701340133013206]⟩,⟨2,77637,0x1001200111001,[.raw 2 0x1f7f57d 14 0x136013401320130012d0a013302]⟩,⟨2,82512,0x1012010100110,[.raw 2 0x1df77d7 10 0x1350201340132012d06]⟩,⟨2,62672,0x1011010201110,[.raw 2 0x1d77f57 14 0x1350134013206012d0224022306]⟩,⟨2,15455,0x110211001110,[.raw 2 0x35f5f57 14 0x134013301320601360130012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3379.length) := [(4355,0,0),(7684,0,1),(8738,0,2),(8829,0,3),(9357,0,4),(9028,0,5),(8373,0,6),(8325,0,7),(8735,0,8),(8698,0,9),(7613,0,10),(8866,0,11),(9157,0,12),(4099,1,1),(8750,1,2),(8805,1,3),(9551,1,4),(8864,1,5),(8378,1,6),(8243,1,7),(8585,1,8),(9588,1,9),(8861,1,10),(8022,1,11),(9295,1,12),(4860,2,2),(8939,2,3),(6493,2,4),(8748,2,5),(9832,2,6),(9091,2,7),(8837,2,8),(8410,2,9),(8355,2,10),(9680,2,11),(8885,2,12),(4277,3,3),(8716,3,4),(8529,3,5),(8585,3,6),(8586,3,7),(8524,3,8),(8559,3,9),(8480,3,10),(8605,3,11),(8604,3,12),(74300,3,31),(0x17e71a,3,48),(0x360e78,3,52),(3716,4,4),(8654,4,5),(9254,4,6),(10060,4,7),(9309,4,8),(7765,4,9),(10540,4,10),(9551,4,11),(7542,4,12),(4179,5,5),(8852,5,6),(8670,5,7),(8371,5,8),(8649,5,9),(9059,5,10),(8432,5,11),(8686,5,12),(4113,6,6),(7715,6,7),(8627,6,8),(9337,6,9),(7437,6,10),(0x85cb8,6,11),(8655,6,12),(0x30d4c,6,14),(0x3fc83,6,16),(0x2238f,6,37),(9294,6,38),(0xd2d64,6,45),(0x126644,6,53),(4061,7,7),(8385,7,8),(8703,7,9),(7632,7,10),(8241,7,11),(9106,7,12),(4102,8,8),(9018,8,9),(9002,8,10),(8049,8,11),(8957,8,12),(4777,9,9),(10319,9,10),(7796,9,11),(7385,9,12),(4516,10,10),(6681,10,11),(7792,10,12),(4606,11,11),(9821,11,12),(3997,12,12),(0x601db8,12,35),(0x154eb4,12,50),(12793,13,35),(0x92c59,13,50),(0x491d3,13,55),(0xbc9f5,14,48),(42601,14,49),(39994,14,50),(0xa1498,14,52),(98527,14,55),(0x1dcfa,15,50),(0x285a2,17,55),(0x3258e,19,50),(0x1ca32,20,35),(42105,20,50),(3033,21,50),(21067,21,55),(0x1d5aa,22,48),(0x2abae,22,55),(0x4b91a,23,50),(0x7eacf,24,35),(0x48667,24,45),(0x4372d,24,47),(0xb95ed,24,52),(0x6fb76,24,55),(16791,25,50),(0x19da8,26,50),(68792,29,35),(9605,29,38),(0x2c190,29,55),(0x355a9,31,44),(0x3d889,31,47),(52537,31,52),(17973,32,38),(0x274ee,32,55),(0xefc8a,35,36),(0x16d70a,35,47),(0xa7453,35,48),(0x41bf4,35,49),(0x173293,35,52),(17453,37,43),(63726,38,47),(83521,38,55),(0x61b3f,39,45),(61497,39,52),(261,40,40),(2310,40,43),(13592,40,51),(40069,43,45),(12618,43,47),(42112,43,52),(30305,43,55),(0xf028c,44,45),(0x105920,45,48),(0xcba8d,45,49),(0x39c52,45,51),(0x1e2533,48,48),(0x54967,48,52),(0x52760,48,55),(0x67f4c,49,52),(0x4d46d,49,55),(0x1dfe92,51,52),(0x459ea,53,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(565,![20,-9,23,2,-24,-7,10,9,-9,-38,-39,40,23]),(66,![3,-6,40,2,-24,5,20,-20,4,30,-12,-17,-7]),(1510,![4,-24,9,0,30,-13,3,-8,-25,8,5,-13,40]),(1099,![20,0,40,2,-29,-1,8,-14,10,-3,-33,0,-4]),(518,![34,-18,4,1,20,-17,-26,-13,-23,-35,-1,13,40]),(483,![21,16,-15,0,-40,-11,26,27,-2,-28,27,28,-3])]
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
theorem conclusion : AffineWireTree.Solves t3379 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3379

namespace W113Vega13.C08.N3382
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3382
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3382.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 5 → CachedRows.Data := ![⟨2,0x51f5d,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x49e66,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020304]⟩,⟨2,0x1d3cf,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2b859,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,63572,0x121001011011,[.raw 2 0x377dd75 8 0x12e020304013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3382.length) := [(1210,0,0),(2775,0,1),(3401,0,2),(2726,0,3),(3601,0,4),(3036,0,5),(1996,0,6),(524,0,7),(2988,0,8),(2024,0,9),(3226,0,10),(2702,0,11),(2812,0,12),(522,1,1),(3954,1,2),(2836,1,3),(1855,1,4),(2540,1,5),(3296,1,6),(2771,1,7),(2545,1,8),(0x82f62,1,9),(3631,1,10),(3011,1,11),(2872,1,12),(8844,1,22),(1019,2,2),(2740,2,3),(2971,2,4),(3037,2,5),(2908,2,6),(2049,2,7),(3078,2,8),(4192,2,9),(2021,2,10),(1151,2,11),(1794,2,12),(0xe0d46,2,48),(0xf9c58,2,51),(1372,3,3),(2656,3,4),(2738,3,5),(2764,3,6),(2748,3,7),(2736,3,8),(2778,3,9),(2759,3,10),(2749,3,11),(2778,3,12),(0x12a9a2,3,14),(0x1ca3fc,3,15),(0x13a092,3,25),(0x529b3,3,30),(0x5657e,3,32),(0x13c24b,3,33),(0x6aa46,3,35),(27618,3,43),(0x93a84,3,47),(0x9b6fa,3,48),(0x833b6,3,50),(1091,4,4),(2114,4,5),(2517,4,6),(3706,4,7),(2100,4,8),(2464,4,9),(2812,4,10),(3573,4,11),(3442,4,12),(0x1e8251,4,52),(1299,5,5),(3155,5,6),(3155,5,7),(2603,5,8),(3274,5,9),(2699,5,10),(2552,5,11),(2736,5,12),(1824,6,6),(2699,6,7),(3185,6,8),(3320,6,9),(2631,6,10),(0x34d3f9,6,11),(2209,6,12),(0x44163,6,16),(0x134f93,6,51),(1656,7,7),(3168,7,8),(945,7,9),(3498,7,10),(4218,7,11),(2909,7,12),(0x9091a,7,52),(1309,8,8),(3249,8,9),(2728,8,10),(2578,8,11),(2741,8,12),(1517,9,9),(2841,9,10),(1822,9,11),(2568,9,12),(0x1103d9,9,44),(0x10ad95,9,46),(0xff0e4,9,48),(0x68edb7,9,49),(906,10,10),(2402,10,11),(2709,10,12),(1822,11,11),(2940,11,12),(1328,12,12),(0xc9b1a,12,14),(0x5f3bec,12,35),(71305,12,43),(0x3783b,13,35),(2826,13,38),(1465,13,49),(0x24340,14,14),(1240,14,16),(0x813f6,14,35),(21427,14,43),(99525,14,47),(0xb8d70,14,48),(0x18b27,14,49),(0x1f585,14,50),(0x3d433,15,52),(37918,16,31),(27946,16,32),(0x8dc92,16,35),(0x493f8,17,52),(38122,20,30),(66009,20,31),(0x235ee,20,35),(0x4cfba,20,46),(0x3499b,20,52),(0x46c55,21,52),(0x368ca,24,52),(0x2f45d,26,52),(84140,27,52),(0x2898f,28,52),(0x7580a,30,52),(0x2807a,31,35),(0x1bd2b,31,50),(0x27225,31,51),(0x23a35,33,52),(0x177162,34,46),(95351,35,43),(0x9351a,35,45),(0x404eb,35,49),(0xd65e0,35,50),(416,38,43),(0xf1430,39,51),(34415,40,46),(36482,40,49),(70062,43,45),(28723,43,46),(56730,43,47),(0x1e43ce,44,46),(0x8197b,45,48),(0xad290,46,46),(0x1b6ff2,46,49),(0x71e5a,48,48),(0x11a6f9,48,51),(0x507d5,49,51),(0x1592c9,51,51),(0x48707,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(973,![10,9,31,0,-17,7,18,-40,7,37,-4,-40,-13]),(399,![5,37,34,0,-25,-1,1,7,-1,-36,-40,0,29]),(55124,![4,-1,0,0,2,-1,-4,-3,-1,-1,0,0,1]),(299,![40,-9,1,0,16,-11,-40,-34,-12,-7,-2,2,15]),(20,![12,-40,30,0,-29,-13,10,14,-13,6,16,15,14]),(19399,![4,1,-3,0,-1,-1,0,4,-1,3,-3,-1,-1]),(586,![40,8,-26,0,-11,-11,1,38,-10,28,-26,-15,-6])]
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
theorem conclusion : AffineWireTree.Solves t3382 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3382

namespace W113Vega13.C08.N3386
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3386
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3386.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x813de2d428ec5c25f2b40,0x1001200111000,[.raw 2 0x1f7f57f 27 0x1370219310c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0x2b35f16c80da8cc281312,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1350219310c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0x1220da28d28a23b21ede4,0x1101001210001,[.raw 2 0x177ddfd 33 0x3f4371935048d2f192e03f42d162b0c2a0c8e230a120a1102b60e08b317012702]⟩,⟨2,0x215f30ac60e5a30af28ea,0x1001010121000,[.raw 2 0x1f7777f 25 0x135021930012b02210220081e0a1d021b021902100a0e1e15]⟩,⟨2,0x63ac7e764284238d2b1b6,0x1000100121100,[.raw 2 0x1fdf75f 31 0x1300204f13504f12e1a2b0126028e1e0a1d0a1c02841b141a02980d0aad15]⟩,⟨2,0x1899ae18bbb6da3af5582,0x1101201010001,[.raw 2 0x177ddfd 27 0x323705360530192f372d012b3224021d02120210200e5517012702]⟩,⟨2,0x1db149d9c1e0ec1569dc0,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,0x939c508232113ca120fc,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x1748fadcea9c370769e22,0x110211000111,[.raw 2 0x35f5fd5 27 0x19310c2b022a04a6240a210a1f781e781b0a0f6e0e04f115013702]⟩,⟨2,0x41bff089a08f747b3dfe,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x136020127020b04]⟩,⟨2,0x33d265496607a2154266,0x10210101110,[.raw 2 0x3df7757 27 0x12702323705360530192f372d012b3224021d02120210200e5517]⟩,⟨2,0x3a9be0eff615ef883eb54,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020304012e02]⟩,⟨2,0x6a07253927e8d07d9a32,0x1010010121110,[.raw 2 0x1df7757 10 0x1340224022306012d02]⟩,⟨2,0x6aa47a9dd86917fe2b64,0x1020110100100,[.raw 2 0x1fd77df 8 0x13202012e020304]⟩,⟨2,0xa88fcaf93a17de95ce,0x1100100121100,[.raw 2 0x17df75f 12 0x130020b040136012e012706]⟩,⟨2,0x271520d5f46e25dbf4f6,0x1010210100100,[.raw 2 0x1df77df 10 0x13202012d0203020106]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3386.length) := [(0x165fd87c91962f3057a1f0,3,13),(0x6446382a3cd6c4bbe4de0,3,16),(0x11fc30f906fa3983d9f6c,3,40),(0x24da841d19668e4e69a8a,3,41),(0x2453698c20a8213a1a1da,3,43),(0xec5246bc2f6a1d90e4dc,9,25),(0x16c62719cf61c10a3b910,13,14),(0x6c18ab485ee1483447a2e,13,53),(0x7d7bb6de7f9f3f73c9b84,14,22),(0xd1b4297d1b389a1b1e178,14,35),(0x3b5d73e09cd1690a2750,14,43),(0x7c530afd12a452103b178,14,47),(0x2faa494f185031bc07e9a,14,53),(0x12f9db900e1ce1ff0ed3e4,15,35),(0x837fe113411ee8f67bfc,16,16),(0x263afede573d1fd4d644,16,22),(0x6cdb95e5fe068559a9e28,16,35),(0x270f4e4b2946e5e9e79a,16,43),(0x5064ac6a03e83e43e0d7e,16,48),(0x12bafb70ce08da058d6626,17,48),(0x3e79754ef21ddc9c023d2,17,55),(0x79f1b633801dc4e637a20,19,35),(0x76b7ff044cd1b4c26a00,19,48),(0x44673b9f4e07ef730408,21,29),(0x42137122549b00d4c9b6e,22,47),(0x13e818befbdb84542ec3a8,22,48),(0x60639622dc7cbab89b9a8,22,49),(0x1389c709b7ec22f79cfe38,23,35),(0xab8429bdd36e2614cd0e4,24,35),(0x9d5bc399b08a7c6de454,25,26),(0x31ee6f25b0893ae8639ea,25,44),(0x287bef2a6e51f2d6f6814,25,45),(0x32231c151e6b625df26f0,25,46),(0x243ce6d5ff06fc56bf632,25,53),(0x5099595971ca65b96fa84,25,55),(0x963c2ba96c8d16681dfb8,26,35),(0x509d4186cfe204da09f1e,26,48),(0x189656900395a3712bad2,26,50),(0x1ebfe4eec21fcfe9ee852,26,55),(0x5304c788a384532363b46,27,39),(0x76d0c728e317941fa13a2,27,45),(0x65c7ce3d0e822349decd4,27,50),(0xfc513f2b3382f121d26,28,43),(0x25e5a561f643bdc83e22e,28,48),(0x79da815250ac9f498894c,29,29),(0x1981372125a4171ab1146,29,39),(0x21e7a378a48afc213832,29,43),(0x9e6198c16067e0318dc50,30,31),(0x19b6a240aa380629b4e00,31,31),(0x154b4aa6b4c5e8297e6de0,31,35),(0x159873a90201c44f9caea,31,43),(0xb5eca63b8b27533310032,31,47),(0x491075acab7791816fc0,32,45),(0x6c35dd5368d89c43acb22,32,55),(0x132ea4e41269b3516ede94,33,35),(0x97bcf542322eac9bdc3ae,33,47),(0x1af9afc4301fa32767f0,33,50),(0x107de9fd478f7de999f3a,35,38),(0x2acd3f02ce3ca75fca260,35,41),(0x2c8d3f4d4bad4dd6fbe06,35,42),(0x2756f0e66c229f1b7915,38,54),(0x183b9c55c6cebd958603c,38,55),(0x1ab4bbfb03c517202ec20b,39,39),(0xa7786e8bf4abb8bfd353,39,42),(0x165743665a07e5a5cd4,40,43),(0x16242e58233fb6c106f90,41,53),(0x4a413ddcaf13f2cba6a5,41,55),(0x22a8cbadee51ab4e4bdb0,42,45),(0xca9468a0985728e2d3f,42,46),(0x26313d0823d4a15911b4,42,55),(0x6793125708e3d7ff9f9,43,43),(0x31b27a6c885ece2ff9d8,43,45),(0x381d17a44352669159c6,43,47),(0x18bfac86517e1cde4373a,43,55),(0xa625a59a7e25e71019e9,47,53),(0x2f551738861eb125ae79b,50,52)]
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
theorem conclusion : AffineWireTree.Solves t3386 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3386

namespace W113Vega13.C08.N3387
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3387
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3387.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0xf6befbf,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013702]⟩,⟨2,0xfaeefdf,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xf3061b,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x936e5f8,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x218c02f,0x1001120111000,[.raw 2 0x1f5f57f 21 0xf35052d0a24021d02180217021402101411013702]⟩,⟨2,0x242838,0x110021000111,[.raw 2 0x35fdfd5 21 0x137020f35052d0a24021d02180217021402101411]⟩,⟨2,0x85f4c1b,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,0x8ebc3e,0x1101021010001,[.raw 2 0x177ddfd 28 0x2d372d366435322f642d022b021f02191210020f2a0e019617012702]⟩,⟨2,0x72b0d8f,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3387.length) := [(58210,0,0),(0x1c523,0,1),(0x1c1f5,0,2),(0x1c24b,0,3),(0x1c4d7,0,4),(0x1c308,0,5),(0x1c12b,0,6),(0x1c221,0,7),(0x1c30c,0,8),(0x1c2ec,0,9),(0x1c199,0,10),(0x1c444,0,11),(0x1c4e2,0,12),(57300,1,1),(0x1c47f,1,2),(0x1c591,1,3),(0x1c32e,1,4),(0x1c260,1,5),(0xb3ce5e5c,1,6),(0x1c4bf,1,7),(0x1c270,1,8),(0x1c224,1,9),(0x1c3bd,1,10),(0x1c509,1,11),(0x1c236,1,12),(0xb47eab9,1,20),(0x498170ef,1,50),(0x292f37c3,1,53),(0x547ba85,1,54),(57806,2,2),(0x1c2db,2,3),(0x1c357,2,4),(0x1c425,2,5),(0x1c477,2,6),(0x1c310,2,7),(0x1c431,2,8),(0x1c498,2,9),(0x1c3e4,2,10),(0x1c23b,2,11),(0x1c379,2,12),(57726,3,3),(0x1c332,3,4),(0x1c414,3,5),(0x1c32b,3,6),(0x1c3a0,3,7),(0x1c3ee,3,8),(0x1c317,3,9),(0x1c33f,3,10),(0x1c3f2,3,11),(0x1c4cb,3,12),(0x499be219,3,14),(0xce60c30,3,43),(0x2862500c,3,45),(0x170a31cad,3,47),(0x4e18618f,3,50),(0x32657af8,3,53),(0x2602de7e,3,55),(57852,4,4),(0x1c352,4,5),(0x1c32b,4,6),(0x1c2dc,4,7),(0x1c314,4,8),(0x1c3f9,4,9),(0x1c34b,4,10),(0x1c2e4,4,11),(0x1c2ff,4,12),(57784,5,5),(0x1c424,5,6),(0x1c3bd,5,7),(0x1c373,5,8),(0x1c3d6,5,9),(0x1c40d,5,10),(0x1c321,5,11),(0x1c2b4,5,12),(58092,6,6),(0x1c320,6,7),(0x1c43a,6,8),(0x1c570,6,9),(0x1c4d9,6,10),(0x1c110,6,11),(0x1c21b,6,12),(0x800c2dae,6,53),(57919,7,7),(0x1c3cd,7,8),(0x1c253,7,9),(0x1c37a,7,10),(0x1c48b,7,11),(0x1c499,7,12),(57789,8,8),(0x1c3ca,8,9),(0x1c41f,8,10),(0x1c339,8,11),(0x1c2b8,8,12),(58124,9,9),(0x1c452,9,10),(0x1c0c1,9,11),(0x1c1c0,9,12),(57903,10,10),(0x1c211,10,11),(0x1c2e7,10,12),(0xdaae836a,10,53),(58245,11,11),(0x1c614,11,12),(0x49b8b2e7,11,35),(0x6bed200,11,47),(0x37b9bb59,11,54),(57876,12,12),(0xf4376d6,12,48),(0x5485d4d,14,25),(0x538d6faa,14,35),(0x39ae4cf,14,36),(0x1353dd9,14,43),(0x1eccf1cd,14,54),(0x145d0e20,15,48),(0x155f4a56,16,35),(0xadd04c6,16,54),(0x52b49,17,43),(0x1175a44d,17,54),(0x44680be2,18,35),(0x6489bd8,18,45),(0x7890fa9,18,46),(0x171f3ab6,18,48),(0x35de04,19,35),(0x2f4c094,19,46),(0x17b9a2a0,19,48),(0xcc5ce60,20,48),(0x1ea66fff,20,53),(0x3a52d20e,22,46),(0x15c41ec0,22,48),(0x34963206,22,54),(0x1f553ba5,22,55),(0x2243215c,24,35),(0x1e1984c4,24,48),(0x9d6b2da,25,46),(0x10803a8e,25,48),(0x26f32d3d,25,53),(0x2374878,26,35),(0x4c056ae,26,48),(0x1e6ab100,28,45),(0xc24619a,28,48),(0x18db222e,29,29),(0x2b8b497b,29,48),(0x2adbcc86,29,53),(0x61bd52b,32,34),(0x3b54243,32,36),(0x431f5347,34,35),(0x342088a2,34,54),(0xc1629d,35,42),(0x6cbdcd,35,43),(0x1460b8bc1,35,45),(0x225ca98,36,46),(0x1ef0dbe2,36,53),(0x173b7a72,39,39),(0x4a37645e,39,53),(0x2ec3615,43,47),(0xbc4640c,44,50),(0x4cc26aa6,45,45),(0x1429f6be,45,47),(0x1de7b22,45,50),(0xc3138c62,45,54),(0x3f9ff129,46,47),(0x17536239,47,47),(0x2dc101e,47,53),(0xae85b037,47,55),(0x1457c0a8,48,52),(0x67739a34,48,53),(0xd5acc1a,50,55),(0x5013a8d3,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0xfe3b8,![24,9,-14,6,-1,-8,-32,9,-8,-31,-19,40,25]),(0x17b0664,![1,-4,1,2,0,-1,0,1,-1,-1,1,1,-2]),(0x73b7b,![14,-40,13,19,-3,-10,2,10,-10,-6,6,7,-18]),(0x3fb7a,![40,-6,-3,-13,22,-5,-7,-29,-5,20,-16,-12,-5])]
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
theorem conclusion : AffineWireTree.Solves t3387 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3387

namespace W113Vega13.C08.N3389
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3389
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3389.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x5ed59edc72c45b7f0386,0x1001200111000,[.raw 2 0x1f7f57f 27 0x1370219310c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0xd45848797cc2afb0364,0x1001020111000,[.raw 2 0x1f7f57f 27 0x1350219310c2b022a04a6240a210a1f781e781b0a0f6e0e04f115]⟩,⟨2,0x3113f06c118fcbbd1312,0x1000100121100,[.raw 2 0x1fdf75f 31 0x1300204f13504f12e1a2b0126028e1e0a1d0a1c02841b141a02980d0aad15]⟩,⟨2,0x325ea0cf437688bfe08,0x1001010121000,[.raw 2 0x1f7777f 25 0x135021930012b02210220081e0a1d021b021902100a0e1e15]⟩,⟨2,0xa3dad90010e33fb8fc0,0x1101001210001,[.raw 2 0x177ddfd 33 0x3f4371935048d2f192e03f42d162b0c2a0c8e230a120a1102b60e08b317012702]⟩,⟨2,0x1831cf35f50992c9c5fe,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,0x15a5fc863857a40c892,0x1001100211000,[.raw 2 0x1f5fd7f 31 0x13702492b252a01280dd623142005e41e141a0a160a1302f20e0a0d0ea117]⟩,⟨2,0x1af2f515185f8333e1a0,0x1001010210001,[.raw 2 0x1f77dfd 13 0x1935012b012a19070136020604]⟩,⟨2,0x26d5f946febe6f6d07e,0x1001011010021,[.raw 2 0x1f75dfd 6 0x13102013602]⟩,⟨2,0x2593e7aa5ded9569344,0x10210101110,[.raw 2 0x3df7757 23 0x1270237370530192f3c2d012b3c240212220e020d5a13]⟩,⟨2,0x3fba7c9dcabb0c1531e,0x1001011020011,[.raw 2 0x1f75ff5 11 0x131021936012b01261907]⟩,⟨2,0x2b57e1b0f7ed3fd0f9a,0x110101200111,[.raw 2 0x35ddfd5 13 0x1936012b012a32061909013502]⟩,⟨2,0x1946420432424f07ac6,0x1010010121110,[.raw 2 0x1df7757 10 0x1340224022306012d02]⟩,⟨2,0xb8495897a4e34a9cc92,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020304012e02]⟩,⟨2,0x96ddabb88802f55de9a,0x1020110100100,[.raw 2 0x1fd77df 8 0x13202012e020304]⟩,⟨2,0x1da258ac7b4e5b6e700,0x1010210100100,[.raw 2 0x1df77df 10 0x13202012d0203020106]⟩,⟨2,0x2932e6c6d0f41b9783a,0x1010210100110,[.raw 2 0x1df77d7 10 0x132020104012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3389.length) := [(0x47412bc11a9f68801cd0,3,13),(0xa808f0323dc538c065c,3,16),(0x3968218258985b16a8a,3,40),(0x1950b4e31c021af8dc90,3,41),(0x142b23b3d6c0479a9238,13,14),(0xd2d282ddd4223502bc0,13,22),(0x1a9ba217676b973c6ac0,13,47),(0x3e880bcda89b4081bbd0,13,53),(0x4368aa732088a2f39b24,14,22),(0xd20996f399b47a702f40,14,35),(0x2df1cc2d42acf0903f0,14,43),(0x3416f971c2ba8ab27df8,14,47),(0x3b29e7e2db539be386f0,15,35),(0xbd87b1b31d69113595c,16,22),(0x7094862e941130352c,16,43),(0x764de1fe1adaee6d8b6,16,47),(0x2817891edd85469d5b94,17,35),(0xb0b239b5f7c0806adbec,17,48),(0x9aad504ced805fcf3c,18,43),(0x464d8e3a03a311dbfa06,18,53),(0x1b39acabb220352a2f24,20,25),(0xd0986bc69fb4e733e14,20,54),(0x13f810b7f7d1c00a6c8,22,43),(0x149005c540d499126ec0,22,47),(0xb7077c11397a4176de8c,22,48),(0xd4c8fcd5805f5b81866,22,49),(0xaa3bbdd263f82ec8b4e,22,50),(0x7b443191d93f8914eb08,23,35),(0xc26634b54f9b63f7d5f8,24,35),(0xed0c63b5a83e0419a52,24,54),(0x7f74f93b9576182a63c,25,26),(0x1beaac7c7ed5bb4be30,25,27),(0x6e4f2a4db60d5bc6fe4,25,29),(0x2e1ae31a10707064c97c,25,45),(0x24717a6bcdc8632d3b40,26,35),(0x1c4a188e5c414f185cc8,26,48),(0x10dcb2eb33c3a75333a4,26,55),(0xc25bafdcc5d7d5886ee,27,39),(0x2fb374e291844bfe455c,27,45),(0x680799dc65e993605cac,27,50),(0x14eecdc78db7fa17cf90,28,48),(0x48ec7d788aaece15ee78,29,29),(0x627819ddd9faaf5095b4,30,31),(0x963cec76c0407a433e4,31,31),(0x1058d4fe827a61b17084,31,43),(0x20351050d26d627dc33e,31,47),(0xa09331bf971b2701514,32,48),(0xfb8901dc03c07c837720,33,35),(0x699143d55439c021991a,33,47),(0x179b2f062652662c694e,33,50),(0x1aa31c5378a39185de2,35,38),(0x2c4485bf44e7d5057fa0,35,41),(0xfa812794b3c2bf38f5e,35,42),(0xb8c29a338031141f117,38,55),(0x887e5d8c81efd9862932,39,39),(0x83a3164327e751bbcac,39,42),(0x12b10bb8b71a3a0462,40,43),(0x190279cca70e13d9542,40,53),(0x1796497c79dc26e6c04,41,53),(0xacd08615ffaca61196,41,54),(0x92e8984289e95876512,41,55),(0x1913b72d5840999fffcc,42,45),(0x4f4be91cc9acfc77a6a,42,48),(0x1015b2c5a4f1f6122507,42,53),(0x30e20b6054a56969a23,42,54),(0x79ee13064698e92ffd,43,43),(0x6e9ef1830820fdca19,43,50),(0x2cd2ec47fb8efb2c74f,43,53),(0x16fe1cc4d1ac04849ecd,43,55),(0x177c701f34a3761f5a47,45,45),(0xc95c833e056bf3fb8af,47,47),(0x1465daaaf0a46f05cc84,48,54),(0xc567309ac681a0a4f755,52,55)]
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
theorem conclusion : AffineWireTree.Solves t3389 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3389

namespace W113Vega13.C08.N3390
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3390
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3390.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x5f442,0x1201100111000,[.raw 2 0x1f5f57f 12 0x1360135012d020c08013702]⟩,⟨2,98758,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,41502,0x100100121100,[.raw 2 0x37df75f 16 0x137013601350130012d0a0131020a04]⟩,⟨2,39010,0x101201010011,[.raw 2 0x377ddf5 10 0x12d0201040132020304]⟩,⟨2,8354,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,55093,0x1001010121000,[.raw 2 0x1f7777f 28 0x135026e3719345530012b022a01291e210a20221d0a180a1301a017]⟩,⟨2,15710,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013702]⟩,⟨2,0x1a3e6,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,7411,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020304]⟩,⟨2,34413,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013302]⟩,⟨2,11263,0x110101020111,[.raw 2 0x35ddfd5 28 0x6e3719345530012b022a01291e210a20221d0a180a1301a017013502]⟩,⟨2,3353,0x110101200111,[.raw 2 0x35ddfd5 13 0x1936012b012a32061909013502]⟩,⟨2,54383,0x1010210101100,[.raw 2 0x1df775f 10 0x132020304012d020104]⟩,⟨2,97272,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,35774,0x1210010101110,[.raw 2 0x1df7757 12 0x13701360135020c08012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3390.length) := [(14629,0,0),(29478,0,1),(29459,0,2),(29568,0,3),(29450,0,4),(29536,0,5),(29470,0,6),(29437,0,7),(29673,0,8),(29555,0,9),(29402,0,10),(29493,0,11),(29557,0,12),(14866,1,1),(29479,1,2),(29480,1,3),(29256,1,4),(29613,1,5),(29559,1,6),(29255,1,7),(29548,1,8),(29935,1,9),(29552,1,10),(29461,1,11),(29727,1,12),(14765,2,2),(29479,2,3),(29424,2,4),(29491,2,5),(29535,2,6),(29558,2,7),(29445,2,8),(29460,2,9),(29545,2,10),(29511,2,11),(29482,2,12),(14728,3,3),(29510,3,4),(29471,3,5),(29508,3,6),(29492,3,7),(29448,3,8),(29465,3,9),(29531,3,10),(29503,3,11),(29458,3,12),(0x2190c,3,25),(0x5ff5f,3,29),(98309,3,32),(0x4cb0c,3,43),(0x7269ea,3,47),(0x23a2a1,3,50),(0x7078cc,3,55),(14876,4,4),(29400,4,5),(29427,4,6),(29525,4,7),(29566,4,8),(29257,4,9),(29337,4,10),(29486,4,11),(29371,4,12),(14771,5,5),(29527,5,6),(29390,5,7),(29486,5,8),(29621,5,9),(29567,5,10),(29495,5,11),(29589,5,12),(14735,6,6),(29464,6,7),(29458,6,8),(29565,6,9),(29491,6,10),(29437,6,11),(29566,6,12),(0x5eb15,6,22),(0x40525,6,28),(0x3bb4a,6,29),(0x30b48a,6,36),(0x8347a,6,39),(0x1a6d04,6,45),(0x5eb4f,6,50),(0x1b0148,6,54),(14962,7,7),(29315,7,8),(29038,7,9),(29455,7,10),(29572,7,11),(29196,7,12),(0x10ff5f,7,48),(14729,8,8),(29612,8,9),(29495,8,10),(29418,8,11),(29564,8,12),(15047,9,9),(29595,9,10),(29404,9,11),(29878,9,12),(0x972b9,9,53),(14759,10,10),(29478,10,11),(29583,10,12),(14731,11,11),(29432,11,12),(14866,12,12),(0x3f3ea8,12,35),(14975,12,43),(0x3aca9,12,49),(0x383bb,13,53),(0x85732,14,35),(9952,14,43),(0x3f0df,14,48),(0x26fda,16,53),(68507,17,35),(0x73740,17,48),(0x878be,17,53),(0x46e9e,18,48),(0xa2a7a,19,35),(90349,19,53),(0xb5165,20,35),(2454,20,43),(0x63dfe,20,53),(4052,21,29),(0x23657,21,35),(3569,21,43),(0x32673,21,45),(47828,21,48),(0x48d1a,21,53),(933,22,25),(2107,22,43),(89395,22,47),(0xb6f20,22,53),(0x19182,24,48),(23243,25,25),(4420,25,29),(0x351b7,25,48),(0x66492,25,53),(41187,27,48),(0x21b49,28,48),(0x5e689,28,53),(0x375f6,29,29),(0x50226,29,35),(0x51668,29,45),(0x3133d9,34,48),(19888,35,38),(0x60d221,35,45),(0x7ef3e,35,49),(0xc99fc,37,53),(11365,38,48),(0x78d6a,39,39),(0x9f614,39,50),(0x4f768,39,54),(27255,41,48),(12032,43,46),(19315,43,48),(16388,43,54),(86257,44,50),(0x1ab7e0,45,45),(0x105696,45,50),(0x46c2e,46,50),(0xa84c6,55,55)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(49719,![0,3,-2,0,0,-1,-1,1,-1,-3,0,2,4]),(2567,![4,23,-4,0,-10,11,3,-33,11,40,5,-7,27]),(90173,![2,-1,-4,0,1,2,-3,-2,2,0,0,2,-3])]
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
end W113Vega13.C08.N3390

namespace W113Vega13.C08.N3393
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3393
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3393.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x2a3d2,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,3804,0x1100100121100,[.raw 2 0x17df75f 12 0x130020b040136012e012706]⟩,⟨2,0x55383,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,91843,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020304]⟩,⟨2,0x26345,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,73948,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020304012e02]⟩,⟨2,63590,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,4171,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013302]⟩,⟨2,17578,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,592,0x1001010110002,[.raw 2 0x1f775ff 10 0x1360222040135020304]⟩,⟨2,65919,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360222020306013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3393.length) := [(1594,0,0),(3004,0,1),(3869,0,2),(3170,0,3),(3008,0,4),(3174,0,5),(2996,0,6),(2690,0,7),(3220,0,8),(3435,0,9),(2743,0,10),(3109,0,11),(3379,0,12),(1772,1,1),(2883,1,2),(2906,1,3),(2778,1,4),(3073,1,5),(3366,1,6),(3478,1,7),(3083,1,8),(3699,1,9),(3253,1,10),(2921,1,11),(2943,1,12),(0x4a87b,1,39),(27720,1,40),(23813,1,54),(0xb9629,1,55),(2155,2,2),(3491,2,3),(2691,2,4),(2873,2,5),(2777,2,6),(2587,2,7),(2885,2,8),(3696,2,9),(2492,2,10),(3454,2,11),(4078,2,12),(1583,3,3),(3242,3,4),(3201,3,5),(2982,3,6),(2823,3,7),(3195,3,8),(2927,3,9),(3006,3,10),(3112,3,11),(3223,3,12),(0xac80d,3,25),(0x29cb3,3,29),(0x13b068,3,53),(1817,4,4),(3250,4,5),(3088,4,6),(3080,4,7),(3252,4,8),(2333,4,9),(3265,4,10),(3325,4,11),(2912,4,12),(1550,5,5),(3096,5,6),(3233,5,7),(3086,5,8),(2888,5,9),(3242,5,10),(3195,5,11),(3119,5,12),(1626,6,6),(3390,6,7),(3088,6,8),(3223,6,9),(3291,6,10),(2979,6,11),(2901,6,12),(1757,7,7),(3225,7,8),(3185,7,9),(3505,7,10),(2859,7,11),(2647,7,12),(1530,8,8),(2878,8,9),(3214,8,10),(3183,8,11),(3101,8,12),(2209,9,9),(2816,9,10),(2936,9,11),(3372,9,12),(1755,10,10),(3020,10,11),(2740,10,12),(1543,11,11),(3196,11,12),(0x81f24a,11,36),(0xca809,11,47),(0x6e4d9,11,54),(81010,11,55),(1784,12,12),(0x3d8c3,12,14),(0x123f3d,13,35),(0x3e48c,13,45),(14748,14,29),(0xb4d62,14,35),(0xd0fd3,14,45),(0x207ae,14,47),(0x8c580,14,48),(0x3ff2b,14,54),(0x25055,15,35),(0x45b40,16,35),(97521,16,45),(0x40700,16,46),(0x492a1,16,51),(26096,16,55),(0x476b0,17,35),(0x6cfb8,17,55),(0x17fd02,18,35),(0x4bcad,18,46),(0x239af,19,35),(29434,19,46),(0x335aa,20,35),(0x61c5b,22,45),(0x4a70a,22,46),(0x5ed6c,22,48),(80129,22,51),(0x22ce4,22,52),(0x1005fd,22,54),(0x1a93f,23,35),(0xddca6,24,35),(0xa065d,24,55),(65522,25,45),(92074,25,46),(0x246b3,27,35),(0x79f7b,29,45),(0x33455,29,46),(0x765dd,29,55),(9878,30,55),(0x621ca,31,44),(0x21292,31,47),(44779,33,35),(2576,34,43),(43163,34,46),(59887,34,49),(0x4cb43,34,52),(0x23fdf,37,55),(15919,38,55),(12957,41,55),(2267,42,52),(49602,43,44),(63292,43,45),(38261,43,47),(89704,44,53),(0x22d4b,44,55),(0x1a0d3c,45,47),(0x20a940,45,54),(0x1c022a,47,51),(0xfccc9,48,48),(0x65481,48,50),(0x1fe99,48,53),(18920,49,54),(34774,50,55),(0x2bf76,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(558,![18,-3,-40,21,3,-13,-1,23,-13,-18,10,23,10]),(1706,![40,-17,31,9,-18,-4,-8,-16,-4,-18,-8,13,4]),(0x1c6c6,![2,1,0,-2,2,-2,-2,0,-2,2,-1,-2,4]),(1451,![16,-4,40,3,-13,-4,-8,-19,-4,22,-20,2,21]),(0x2febe,![4,1,-2,1,1,-4,1,1,-4,0,2,1,3]),(208,![4,-26,7,15,21,4,-13,-15,4,-40,-2,14,9])]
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
theorem conclusion : AffineWireTree.Solves t3393 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3393

namespace W113Vega13.C08.N3395
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3395
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3395.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x27c3f,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x51027,0x1101001010021,[.raw 2 0x177ddfd 6 0x13802012702]⟩,⟨2,23623,0x2101001010011,[.raw 2 0x377ddf5 8 0x138020132020304]⟩,⟨2,0x2bd21,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x218e8,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,0x1b932,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,51799,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3395.length) := [(5447,0,0),(9988,0,1),(10654,0,2),(10972,0,3),(10877,0,4),(11224,0,5),(10727,0,6),(11382,0,7),(11247,0,8),(11714,0,9),(11420,0,10),(10659,0,11),(10425,0,12),(4887,1,1),(11322,1,2),(11028,1,3),(10021,1,4),(11925,1,5),(11575,1,6),(11234,1,7),(11914,1,8),(11944,1,9),(10432,1,10),(11247,1,11),(9557,1,12),(5408,2,2),(11051,2,3),(11151,2,4),(10962,2,5),(10563,2,6),(10158,2,7),(10947,2,8),(10970,2,9),(11186,2,10),(10917,2,11),(11217,2,12),(5445,3,3),(10996,3,4),(10869,3,5),(10853,3,6),(10855,3,7),(10862,3,8),(10862,3,9),(10867,3,10),(10866,3,11),(10872,3,12),(0x57e0d,3,15),(0x938d0,3,26),(0x7abc8,3,27),(0x4e1a6,3,28),(0xc8e78,3,30),(0x23a14,3,31),(0xdfba4,3,39),(18111,3,40),(74374,3,43),(0x34185b,3,45),(0x143570,3,46),(0x93ec4,3,55),(5274,4,4),(11108,4,5),(10622,4,6),(11661,4,7),(11139,4,8),(11665,4,9),(11523,4,10),(10606,4,11),(10498,4,12),(5173,5,5),(10912,5,6),(10854,5,7),(10335,5,8),(10128,5,9),(10960,5,10),(10860,5,11),(11806,5,12),(5838,6,6),(11199,6,7),(10909,6,8),(10713,6,9),(10723,6,10),(10816,6,11),(11192,6,12),(5063,7,7),(10869,7,8),(10390,7,9),(10328,7,10),(11313,7,11),(11243,7,12),(5166,8,8),(10131,8,9),(10933,8,10),(10857,8,11),(11801,8,12),(4689,9,9),(10494,9,10),(11323,9,11),(11991,9,12),(0xfe12d,9,53),(0x56ab5f,9,54),(5099,10,10),(11377,10,11),(10593,10,12),(0x6e6e8,10,45),(5260,11,11),(10930,11,12),(0x34b5c5,11,35),(0x296c40,11,53),(0x28e207,11,54),(4537,12,12),(0xda760,13,35),(0xbda93,14,39),(56727,14,43),(0x24197,14,48),(41345,14,53),(41597,15,35),(33954,16,32),(0x1e687,22,45),(0x446d7,22,46),(0x6beaa,22,48),(0xef53b,22,54),(0x3b2b0,22,56),(0x31a9b,25,45),(0xa68a6,26,35),(0xa9c10,27,35),(9419,27,53),(0x5c3ac,28,35),(5797,29,45),(6853,29,46),(0x38084,29,56),(12706,30,32),(0x683dd,30,35),(0x3e687,30,47),(41518,31,32),(0x38d12,33,35),(0x1863ce,34,48),(0x18e7c,34,54),(747,35,38),(34249,35,43),(0x1048a8,35,44),(0x2db034,36,45),(49654,37,46),(26236,38,54),(0x6dbb8,39,45),(1282,40,43),(7600,40,56),(40003,43,45),(0x1a82f,43,47),(12933,43,50),(0x53691,44,47),(0xfcd74,44,53),(0x30bdd8,45,46),(0x15d34c,45,48),(0x738e8,45,53),(0x25f5c6,45,54),(0xbecf7,46,54),(0x2fedb,46,56),(0x4f28d,47,51),(0xdecb2,47,52),(67744,47,55),(0x1137d6,48,51),(0xb1a30,48,54),(0x56926,48,56),(0x4027a,50,56),(0x7d040,51,53),(0xdd5a3,51,54),(0x529c4,52,54),(61776,53,55),(0xada36,54,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(2733,![0,1,3,0,-1,1,2,-3,1,4,1,-4,0]),(746,![1,-6,-27,0,11,-6,-22,32,-6,-35,-6,40,2]),(977,![24,0,11,0,30,-15,-40,-34,-15,-5,11,-4,12]),(1541,![15,-12,40,0,-14,-7,7,4,-7,-14,-23,11,6]),(1726,![8,-40,-12,0,22,22,5,-29,22,9,-29,19,-33]),(1074,![4,4,-1,0,3,1,-11,-30,1,40,25,-29,7]),(916,![28,27,-11,0,35,-23,-17,-34,-23,-36,-3,9,40])]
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
end W113Vega13.C08.N3395

namespace W113Vega13.C08.N3397
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3397
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3397.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1bed4,0x1101021010011,[.raw 2 0x177ddf5 8 0x131020b04013802]⟩,⟨2,35714,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x349e9,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x3efb2,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1df4f,0x101101211000,[.raw 2 0x375dd7f 16 0x12c020139013801370136013502030c]⟩,⟨2,3539,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0x189f4,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,59299,0x1010010200111,[.raw 2 0x1df7fd5 16 0x139013801370136013502030c012c02]⟩,⟨2,13163,0x1001001210011,[.raw 2 0x1f7ddf5 10 0x1390206040138020b04]⟩,⟨2,10945,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,46956,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360222020306013502]⟩,⟨2,18942,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3397.length) := [(12732,0,0),(25747,0,1),(24487,0,2),(25691,0,3),(25798,0,4),(25854,0,5),(25489,0,6),(26240,0,7),(25944,0,8),(24929,0,9),(25127,0,10),(26231,0,11),(25814,0,12),(12474,1,1),(25768,1,2),(25748,1,3),(25545,1,4),(25148,1,5),(24746,1,6),(25221,1,7),(25086,1,8),(25386,1,9),(26646,1,10),(26030,1,11),(25951,1,12),(0x4aa98,1,44),(12781,2,2),(25636,2,3),(25303,2,4),(25775,2,5),(26374,2,6),(25327,2,7),(25719,2,8),(26338,2,9),(26162,2,10),(25118,2,11),(25255,2,12),(12719,3,3),(25631,3,4),(25524,3,5),(25610,3,6),(25588,3,7),(25515,3,8),(25549,3,9),(25340,3,10),(0x2ddb5c,3,11),(25496,3,12),(0x41b98,3,13),(0x63574,3,14),(0x80668,3,18),(0x5c2fc,3,31),(0x478ad,3,33),(0x1a1dd,3,43),(0x151552,3,46),(0x1dae00,3,47),(0xd74f7,3,49),(0x314714,3,55),(12895,4,4),(25678,4,5),(25627,4,6),(25678,4,7),(25794,4,8),(25275,4,9),(25153,4,10),(25677,4,11),(25850,4,12),(12721,5,5),(25397,5,6),(25263,5,7),(25335,5,8),(25884,5,9),(25765,5,10),(25325,5,11),(25266,5,12),(12850,6,6),(24631,6,7),(25297,6,8),(26570,6,9),(26408,6,10),(24688,6,11),(25173,6,12),(0xa7879,6,45),(0x1fed8,6,51),(12874,7,7),(25219,7,8),(24967,7,9),(25761,7,10),(26281,7,11),(25794,7,12),(12645,8,8),(25738,8,9),(25917,8,10),(25421,8,11),(25356,8,12),(13440,9,9),(25686,9,10),(24328,9,11),(24679,9,12),(0x162e4b,9,48),(0x4210fa,9,54),(12351,10,10),(24944,10,11),(25561,10,12),(0xdd158,10,57),(13237,11,11),(26123,11,12),(0x32ba7d,11,53),(0x249373,11,54),(13027,12,12),(0x1fc1d6,12,54),(0x459aa8,12,57),(0x2c253,13,35),(874,14,43),(0x35cf2,14,46),(2295,14,47),(0x4da8c,14,48),(0x57015,14,54),(0x55b39,14,57),(0xbeaf2,16,35),(47519,17,54),(2204,18,43),(747,19,35),(80597,20,35),(16800,22,43),(0x2ae1c,22,48),(0xab064,22,54),(0x18c29,22,57),(0x50d73,29,35),(0x2230b,29,46),(0x4d9f9,31,47),(28344,35,40),(17616,35,41),(0x2275c2,35,44),(0x94b30,35,49),(0xccc1a,35,52),(0x8a360,35,57),(0x1a10d6,36,45),(10101,37,43),(10638,37,46),(12362,38,54),(285,40,43),(21834,42,46),(38276,43,47),(23236,43,54),(17788,43,57),(0x1b8e01,45,46),(0x258dbc,45,47),(0x1b4181,45,54),(0x3d8f9,45,56),(0xc10ee,45,57),(0x9c499,46,47),(0x5377d,46,53),(0x8baab,46,54),(0xcd263,46,57),(0x9373c,47,51),(0x100428,47,52),(0xa1146,48,48),(0x18db4,48,51),(0x5e1eb,48,57),(0x25368,52,53),(0x40d33,52,54),(3312,53,55),(0x21813,54,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(204,![20,4,-31,0,-3,4,-29,36,1,-35,-26,40,2]),(279,![19,-34,-5,5,18,-18,-28,-20,-19,-5,40,13,7]),(412,![37,-4,40,-3,-16,-6,-3,-8,-5,-10,-19,-4,-3]),(1037,![19,3,-13,0,18,-20,-30,1,-13,-40,14,30,33]),(1837,![12,-12,40,0,-9,-8,-19,-15,-6,13,1,-14,19]),(0x38691,![1,3,-1,0,-1,-3,-1,1,0,2,4,-2,-1])]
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
theorem conclusion : AffineWireTree.Solves t3397 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3397

namespace W113Vega13.C08.N3401
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3401
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3401.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xa1e233793d5669c3c8370e,0x100101211000,[.raw 2 0x37ddd7f 19 0x13c021937012b012a0a1d0a1814160a154b0f]⟩,⟨2,0x5d104dc4bb4eaaabec808a,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xb172b8eb6bf4821ae601e8,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xca472bd6d176a4ea9fb44c,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x10912d26a91e848647ebfa,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x5147b23debbc5f8bc7628c,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020138020c04]⟩,⟨2,0x19dfd57aac7582ff3803e0,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360222040139020104]⟩,⟨2,0x60a480da9b5fbd55cbc73a,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,0x182937acd54939175e4568,0x1101211001,[.raw 2 0x3f5dd7d 18 0x13a013801360135012d022302030e013702]⟩,⟨2,0xd0ac4db98cd92b7672bbd6,0x100101121000,[.raw 2 0x37dd77f 11 0x13c021934012b012a1907]⟩,⟨2,0xea7cb203284df609c7ab4,0x110101020100,[.raw 2 0x35ddfdf 14 0x13b0139012e0601310222020306]⟩,⟨2,0x1ece909b41d2c76cfbdcac,0x110101000211,[.raw 2 0x35ddff5 6 0x13502013302]⟩,⟨2,0x15d32cc6fcd9c417777d90,0x110120100100,[.raw 2 0x35df7df 12 0x1380137012d060131020304]⟩,⟨2,0xcf37b9fa62cc302ff6622,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x13a013601350223080139022204]⟩,⟨2,0xbeb8c4a97e0abd8aacad8,0x1001001211011,[.raw 2 0x1f7dd75 18 0x13a01360135022302030a01380137012d06]⟩,⟨2,0x4f4245326825639f717e62,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302013502]⟩,⟨2,0x29fbb8c97b001d73b4cafe,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360222020306013502]⟩,⟨2,0x863aadaabd3c1e0d0c772,0x1011010020111,[.raw 2 0x1d77fd5 11 0x1934012b012a1907013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3401.length) := [(0x5130cc14d29e1dcf5d5e5ec,3,15),(0x2639f2acba392827b9fea14,3,16),(0x455f87cfd4cb8761be76a4,3,43),(0x5d004d7507e0b80154aa30,11,43),(0x35d92ebada516b807e9496,12,43),(0x12d861d444c5604f2d18a62,13,60),(0xfa2067a8357f68ebdb0950,14,14),(0x398119404997cd8defb26c,14,22),(0x7c58e81f15491a3e0e6ee0,14,33),(0x66711800b423b4c101ce6,14,43),(0x1c313a33756d01c3b49b8ae,14,48),(0x8db6d8bc2060d814ffe7e4,16,16),(0x15312c0e0c0260c39e00ac2,16,47),(0xb53fa0f4a0eb6d96f1aba6,16,57),(0x1844ec729dead9605a9957e,17,45),(0xe0353353f9b0116e03b0d0,17,48),(0x133d54c7a3993bf314d7c2,18,43),(0x7aaebeb412584169646e8,18,52),(0x2d17f896191977a0f74fcc,20,20),(0x6b36d8c34132c7ad2cdc5c,20,25),(0x254de157a24a42ce8a42d18,20,35),(0x54daaef23e35cd0b6ec432,20,39),(0x111a33290a15dd3efdaf9d6,20,59),(0xe6d013018e1d581f4cd6c,21,45),(0x11a8208d7606d19a2bf9116,21,58),(0x360362faa4517ec0fa4418,22,24),(0x174b1ae4d8b7b0205783e4,22,43),(0x3f336072cf7dbb0bd159f8,22,52),(0x1e9ff9efb3e87d3a8bed1ac,23,45),(0xb86aad50e2a8f1ccef9d48,23,46),(0x16c5e8d3902f52467f79c8c,24,35),(0x244f1f74501140df5b0f6c,24,51),(0x7ac6f1e274659b27a40ed6,24,56),(0x9ad3ba2e8fe950a5286d8,24,59),(0x20dc788006e74de1c4e7f4,25,29),(0x75136fd413ea2ccd346722,25,46),(0x108e40bd850dfde582b15e,25,58),(0x951f41544ae6db87387730,26,48),(0x152bc573faef850a2fa6cc0,26,54),(0x12a72d4450000e28d58b89e,26,58),(0x4dcc631048cdf896732516,27,56),(0x502dd0e2f3ff079dbb492c,29,29),(0xf897d9a2f7605fe93f05b2,29,46),(0x14516e4c3fdaa3b44b8362,29,58),(0x15c94f7bf6ea77565b3700,30,57),(0xa00ab9485bdd3fa1c07d0,31,55),(0x2402f3a13df9e3de49eb6aa,31,60),(0x210e006479f9e14d1bcddc4,32,59),(0x32a7af000960feccdcf776,33,59),(0xc21abb74fd2f6f498330e,35,41),(0x2b9b986b8e27bc8daf7b6e,35,43),(0xabb2e9b9a0a702fcb1ba4,38,49),(0x22dca18575270ffe51b5d2,38,54),(0x16b423c22083ebbc9b210a,38,58),(0xeb5b9e03a7c2947d6de38,38,60),(0x12759d2a6d68efa837662c,39,56),(0x3d240f9680a0c73e82eb,40,43),(0x3d9b75a538c1fe17bffdde,40,46),(0x160bacaad073f425b54be6,40,52),(0xd4187a398c2fad32d411b,40,54),(0xcba55e4abe5502211c60a,40,55),(0x10475241b5beda69c739b,41,46),(0x33b5e9be078c5938299ad,41,54),(0x436341bb5ce1e01bd39d06,42,54),(0x28606a616f365a1673030b,42,56),(0x3b98610d1788ff82ad5d,43,43),(0x19d81f9d4d08cfe55452db,43,48),(0x58b3a9f5446bb511372ea,43,54),(0x1e11c2a47979a438ee9feb1,46,58),(0x1019932d7b4dbb850e3320,47,55),(0x16a0101ebc2ae04a98998c4,48,55),(0x122204d57c43c4f05ba1edf,53,53),(0x21e71a4a36a669ae84ac607,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3401 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3401

namespace W113Vega13.C08.N3402
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3402
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3402.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x146e29768795e014636c,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013c02]⟩,⟨2,0x27390da23fe43958fbd8,0x1000100111200,[.raw 2 0x1fdf57f 14 0x13002013c0139012d022302010a]⟩,⟨2,0xae3c01b1a3bcb0d6dbc,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1140131a50b9d9f6dcd4,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1f9d08f5f0e9f68193b4,0x100101111200,[.raw 2 0x37dd57f 14 0x1390130012d022302010a013c02]⟩,⟨2,0xbce942c74f64e8e4490,0x1101021010011,[.raw 2 0x177ddf5 8 0x131020b04013802]⟩,⟨2,0xb03007159cd28fe2248,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x41cc4db34d02a012d0c,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020138020c04]⟩,⟨2,0x14383fe1f0fee3b3c870,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360222040139020104]⟩,⟨2,0x14d1724ceb9eaad16c8,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0xab043151e4a2e0e357c,0x10120101100,[.raw 2 0x3ddf75f 8 0x138020131020b04]⟩,⟨2,0x67850aa56178b31deac,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x83867b1a881e0ca40c0,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,0x276d3edeef34520e568,0x1010010200111,[.raw 2 0x1df7fd5 10 0x13c0224022306012c02]⟩,⟨2,0x24eab53a8940dab1284,0x110101000211,[.raw 2 0x35ddff5 6 0x13502013302]⟩,⟨2,0x29300687da83f1f78c4,0x110101000112,[.raw 2 0x35ddfd7 10 0x1350201360222020306]⟩,⟨2,0x12f568f0160a70bfeb5c,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13c02012c02]⟩,⟨2,0x8c7933c0335945e9424,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360222020306013502]⟩,⟨2,0x772a892983e2b357228,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3402.length) := [(0x203eac34cdd14e5d0570,1,47),(0x337aa8d43ed4a0ec0c78,3,13),(0x34ea126241e188baf8f8,3,14),(0x399544db1f0e9c7a7700,3,15),(0x11403b847ec30c23ceb80,3,16),(0x23434453ac1259364bc2,3,43),(0x10c876339bd3f059073a,11,43),(0x227f2018845d1a696da6c,11,47),(0x72e604a92c01c2b56f98,13,35),(0x6f5a87fa0e8f5ef5c08,14,14),(0x73ea8a0686104550f30,16,35),(0x19406d89f3aa3080d38c,17,45),(0x7658cf64ae0648ba90,17,48),(0x2c78ba018500a11a3560,17,54),(0x8dc4aa717a6f9beb23c,18,49),(0x26cd2a528309e1a82710,18,52),(0xb443a7dc98e212b900,20,35),(0x145c5caa60e92cb88df8,20,58),(0x17b211a57831d286810,20,59),(0x1db4a1162b398cdb680,21,59),(0xdbe183f89e1da81cc0c,22,52),(0x117c9d7f6112f056f7c,22,60),(0x43fe0c01a265e6fddf48,23,45),(0xc985643c2076985f7e08,24,35),(0x6f6d4dcdf4a60979a56c,24,58),(0x4730218ff30494b16bec,25,58),(0x1434c674200591109b74,26,47),(0x888e56aeb7aac79cc34,28,54),(0x464eda7e11d4cdeebb68,28,58),(0x12f266864aa5da655d8,29,29),(0x31ad7f1599c3be2ac9b8,29,46),(0x349f2988fe8b15f7fd8,29,56),(0x205345d8b4b33e91abe4,29,59),(0x17d7a6a9d503d594981c,30,57),(0x3746165338aad8939138,31,44),(0x54674b63665baf4e78d0,31,45),(0x159a3e4e302fc599d20,31,47),(0x22c4cec622df626dee04,31,55),(0x3c3beb717c9879dd98f8,32,45),(0x2c6865e872b9ecea69dc,32,58),(0x248dced58f7ae27d41e4,32,59),(0x42c8594452eea75df20,33,45),(0x32a0a269a04333bed2a0,33,47),(0x2846342bf022abc86f4,35,41),(0x8e9ef75d411e1a3f452,35,43),(0x4854611008882b6219b0,35,49),(0x643ec6a1a5a9738c32c,38,54),(0x899eb2200d3546775e7e,39,56),(0x7aeb20571abb8b30d9,40,43),(0xc90f1b7d1fe77150cc,41,58),(0x134ca29b57e82b3bc,42,49),(0x497237381fd3ee9849e,42,54),(0x69c5f26e9bd146d13,43,43),(0x117f08084dd30e3e9ac,43,45),(0x583bd30da5f78ad0d53,43,46),(0xe27617c63999eedb2bf,43,47),(0xb4c0f8f7da18b2639d2,43,48),(0x6f8b87308dcdf526b6f,43,54),(0x22ff3646b078e27686f,43,58),(0xd0bc8b6a440daf3a7d0,43,60),(0xad2ab91e4c32192d9208,44,47),(0x5b57ce6dd61d98dda326,44,54),(0x19066b9d4441e9bb451c,45,47),(0x781200a6e87fba9e8f0,46,54),(0x151b726553c48e29b45a,47,49),(0x8200460e3b68d638fa6c,47,52),(0x53e059739846880da788,48,52),(0x93ff8f4965f9a5cd3342,48,55),(0x94d8ad5d003bf5a031d4,56,56),(0x2806e0449462963ce278,56,58),(0x32d0f3018cd261dbf3e0,59,59),(0xfc890de1a57933f68f70,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3402 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3402

namespace W113Vega13.C08.N3404
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3404
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3404.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x5e0964979aa1fccb4fdeb0e,0x1102110000,[.raw 2 0x3f5f5ff 14 0x13c02023b01370136013502300a]⟩,⟨2,0x1b7bc80ff24d8f0b2f1f18f0,0x1102111000,[.raw 2 0x3f5f57f 18 0x13c013b013006013b01370136013501300a]⟩,⟨2,0x5a3e3370de0bff9f9cb5e7a,0x1101210000,[.raw 2 0x3f5ddff 27 0x13c02053b0537052f012b1423041f0616021202110a10040e1e17]⟩,⟨2,0x6d3b855d35e194ac14b3234,0x1100100121100,[.raw 2 0x17df75f 12 0x130020b0401380131012e06]⟩,⟨2,0x3ce8c9679a38a4f8f82fc,0x1101120000,[.raw 2 0x3f5d7ff 29 0x13c02233b0537233419330a301e2f052b0a21021f2210180e0a0b5f19]⟩,⟨2,0x6d02998da28b151a3cd7b60,0x1101021010011,[.raw 2 0x177ddf5 8 0x131020b04013802]⟩,⟨2,0x88241505a5f294df7a47f74,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x67e7e2d62f5058895d59912,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x28d2815a0f7ce28481cd5aa,0x1101121000,[.raw 2 0x3f5d77f 34 0x13c013b0130060f3964371e340f310f301e2d082b162110182810220e160d01b919]⟩,⟨2,0x1f5fc200fcd25ca2ae5266f6,0x1000100211100,[.raw 2 0x1fdfd5f 29 0x130027d3c02de3b3237052b082a072903f4230196221e1e281b048d15]⟩,⟨2,0x3d9eaf836e37d2d4aea2052,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020138020c04]⟩,⟨2,0x47ea9818c8bd3eb3dda23d0,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,0x485b6918528083f07ff0834,0x1020100110100,[.raw 2 0x1fdf5df 10 0x1320130012e06013b02]⟩,⟨2,0xef5300cefb63282593c35da,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360222040139020104]⟩,⟨2,0x165803f883953715fc98388,0x101201011001,[.raw 2 0x377dd7d 21 0x13b0130012d06013a01370135023201310127030d]⟩,⟨2,0x1425652c437e6f6ccff9398,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013302]⟩,⟨2,0x34d5411a44e4fd2bb99d582,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0x285939e88f74d9181144750,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x334174b6adcec869cef282e,0x201101010001,[.raw 2 0x3f5ddfd 10 0x12d02013b0137013006]⟩,⟨2,0x68182a32029c855fb2165fe,0x1001001210011,[.raw 2 0x1f7ddf5 14 0x13a013601350223080139022204]⟩,⟨2,0x1d8e40e00ec41de7576ab66,0x1110010201111,[.raw 2 0x15f7f55 27 0x53b0537052f012b1423041f0616021202110a10040e1e17013c02]⟩,⟨2,0x6bb0202a8cbf5a438e2c04,0x1001010120011,[.raw 2 0x1f777f5 12 0x13102220401390130012e06]⟩,⟨2,0x4051255b16e7ce0af774406,0x1110010021111,[.raw 2 0x15f7f55 29 0x233b0537233419330a301e2f052b0a21021f2210180e0a0b5f19013c02]⟩,⟨2,0x39b826fe01e2d2d44e48d78,0x1110010200111,[.raw 2 0x15f7fd5 29 0x29337092b042a1e1f0a1e281628120a100a0e02ac13013c013b013006]⟩,⟨2,0x44e531c49ac4c401545c406,0x110101000211,[.raw 2 0x35ddff5 6 0x13502013302]⟩,⟨2,0x285164b6bd31b6f6261cef6,0x110101021110,[.raw 2 0x35ddf57 14 0x1390130012e0201080136022204]⟩,⟨2,0x124c683cce81be3441ae0f6a,0x1020110101100,[.raw 2 0x1fd775f 8 0x138020c04012e02]⟩,⟨2,0x31680156f60499211bf69ac,0x1001010110002,[.raw 2 0x1f775ff 12 0x136022204013b0135013006]⟩,⟨2,0x7fa50258407c9b708f8afc,0x110100121100,[.raw 2 0x35df75f 12 0x1390130012e022208013102]⟩,⟨2,0x2e25d30e9e672c38a8acb46,0x1001002110011,[.raw 2 0x1f7f5f5 12 0x13a01360135022308013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3404.length) := [(0xf38d67f423bc5b6598b68fc,12,43),(0x3ba8ad3cc7e174ca52020ce8,14,14),(0x4b8dc9ae7d6c194c288efbc,14,43),(0x202d1a13ec7a47bf06c6ffe,14,47),(0x40b6dca4cc3ae5e33cfcbcc,15,48),(0xfdd9e9563d57070f20b96bc,16,16),(0x25d7c0ec03dbf1964aecc64,16,43),(0x12343a75115652f80adf5266,16,48),(0xb23166c2dc6281e0c535380,16,55),(0x9a35884ddf848008285bc24,17,18),(0x1f8973280cf97d37b6b5eb8,17,47),(0x54fe5bb928599351888823c,18,26),(0x1e3b437fd3b1e570ca6c27e,18,43),(0x1270924f9e4c72cde5e480ac,20,48),(0x30f4be32ee2457bbb1109580,21,58),(0x6c548c0427669325254dc58,22,49),(0x10eb61f955595ae5cd85adae,22,51),(0xe2d6928c7d06dae9b39147c,22,55),(0xe0e45f7315b7ab656410b924,24,35),(0x23788fdeca946a5b6e10750,24,47),(0xf2f744fab10daf0573dd2e6,25,45),(0x8cda9712d9114f916f746d4,25,54),(0x1b86df6607f49873c16ad7d4,25,58),(0x29bee677c4312c50ef1c45a,28,44),(0xc3f2d68f4995561fbaeffac,28,59),(0x694dffb35dd993ed40d094,28,60),(0x93fe10f689fdde4f1a78d48,29,30),(0x272a64cfbc1be0e1d36ac04,29,43),(0x11737010bdeac78197fb43b4,29,46),(0x1e67f1438c1c673b67daafee,29,59),(0x1020c5fc03f958eb2ef9e18,29,60),(0x17ac47662d8018129b527ed6,30,45),(0x4d25163f590f280e11af6e6,30,56),(0x115e48fc43c1be53caa4b6cc,30,59),(0x594649eeb504ccffe60d6fc,31,31),(0x2afa089951acee2b137502be,32,45),(0x71f34fb449b5707a839ebb6,32,58),(0x225089560ba505cfc4a67e2,35,38),(0x34f276648089d670c4da5ee,35,40),(0x81c731b7502eff3a8315900,35,41),(0x3e32204ad3a441143cf02f0,38,58),(0x6e328a57ecc859014abde9,40,43),(0x1614311c267ea6c2de989d1,40,48),(0x20066737bb0997ad0b31ae5,40,51),(0x3aefe6a965054d355302e2c,40,52),(0xa85ccf3e82d0cdcfe339bb,40,55),(0x28faff5608326669dd31f86,40,57),(0x263d3c5970d34ec2c18a501,40,60),(0x3a95dba96b2fa60b1ee9ac9,41,59),(0x104340a9f808e91a2d09a9b,42,45),(0x2a3e53c8184c537f412362a,42,48),(0x20bff662f6075c386dfdee7,42,55),(0x399360bec51373cc325c8f5,42,57),(0x7146b4586a71617fb885793,42,60),(0x23263ac484a982f5452bbb,43,43),(0x5d43014682a771f51b51ac4,43,45),(0x2b41fccc660b749cd1d07b6,43,55),(0x5c08db4bd4701f3761f493d,43,58),(0x1a394b57440a3845e6f2696e,44,44),(0x3146fcf74bad3d466b7d24c3,54,54),(0x4af3829a0a9277ce0533d176,56,56),(0x15b87e865c88bf37e283ca07,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3404 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3404

namespace W113Vega13.C08.N3406
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3406
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3406.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x992e01ec6924710e3f350380,0x1102111000,[.raw 2 0x3f5f57f 15 0x13d02013c0137013601350206020b]⟩,⟨2,0x770029ebabf459d9e81bd252,0x1101211000,[.raw 2 0x3f5dd7f 25 0x13d024b3c0293370c2b072a281e281628120a100a0e02f713]⟩,⟨2,0x20a3e30b601fb4865311de84,0x1000100121100,[.raw 2 0x1fdf75f 31 0x130022d3b0538283723363233052e052d022b141e221d021b0219080d691b]⟩,⟨2,0x81b7ade6031ef25ae634409a,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020304]⟩,⟨2,0x20f37f63a2ce55166b9f1e76,0x1100100121100,[.raw 2 0x17df75f 19 0x13c01370230012d012c020b01380131012e06]⟩,⟨2,0x42da8d185ca29a52cb18f838,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x583d80ba6192afc2a13b20a8,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xe6fce47d84b51f44de6f4816,0x1000100211100,[.raw 2 0x1fdfd5f 31 0x130027d3b32381937322d032a022901fa2332220a1e141d0a1b141901e119]⟩,⟨2,0x47babe6eabb230618a8adf14,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360222040139020104]⟩,⟨2,0x41e5e7cd19cdb74f4ad080dc,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0x923a62a5e944cfac4ad4814,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x609134b37d72071bd7a980e,0x1210010001111,[.raw 2 0x1df7f55 10 0x13c02013d0137012d06]⟩,⟨2,0x9122cafde9896c736911c300,0x1110010002111,[.raw 2 0x15f7fd5 6 0x13c02013d02]⟩,⟨2,0x2ad33d0ab1b4d5d03fba4d6a,0x101101010002,[.raw 2 0x375ddff 16 0x12d02013c013a01380136013502230c]⟩,⟨2,0x883d60fa4fb4e5f7be95ebc,0x1010010201111,[.raw 2 0x1df7f55 20 0x13c013a01380136013502230c013d0137012d06]⟩,⟨2,0x102c138beb271fd2cccb7558,0x110101021100,[.raw 2 0x35ddf5f 12 0x1390130012e060131022204]⟩,⟨2,0x957b6f42f98d3be039b992e,0x1001021010011,[.raw 2 0x1f7ddf5 15 0x13102013c02380137012d012c020b]⟩,⟨2,0x224fb002b5eea4ff75776b10,0x1001001210011,[.raw 2 0x1f7ddf5 21 0x13a01360135022308013c02380137012d012c020b]⟩,⟨2,0x1c8909fa4322f5a30337db14,0x1020100110100,[.raw 2 0x1fdf5df 10 0x1320130012e06013b02]⟩,⟨2,0x2a721a53c535d28e850cfc2,0x1110010200111,[.raw 2 0x15f7fd5 25 0x4b3c0293370c2b072a281e281628120a100a0e02f713013d02]⟩,⟨2,0x5dc52d1155fa3198b87e498c,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,0x476e9c8f6291a632fa8ed1fe,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020304012e02]⟩,⟨2,0x35d0416a7dffe550a4fdd73a,0x110101021110,[.raw 2 0x35ddf57 14 0x1390130012e0201080136022204]⟩,⟨2,0xac7c6bf8df1b061ae54b9fa,0x1001010210001,[.raw 2 0x1f77dfd 14 0x136022204013d01370135020308]⟩,⟨2,0xf7c201924db8d43146f93d2,0x110101000211,[.raw 2 0x35ddff5 6 0x13502013302]⟩,⟨2,0x104c549a9515b7a01a941b22,0x1001002110011,[.raw 2 0x1f7f5f5 12 0x13a01360135022308013902]⟩,⟨2,0xb4b6dc246409f5f50750b60,0x110112001100,[.raw 2 0x35d7f5f 12 0x13902013a01360135022308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3406.length) := [(0x36c4207a772f067d61fc0d6c,1,40),(0xa7261094800785ee06e02c60,12,43),(0xa31a134ccca6211d761b39f2,13,59),(0x10afd69daf78a3cd800aee53c,14,14),(0x34c2e37db6c77f3ad4beb758,14,25),(0x3c71834363f4e310ccdb48b2,14,49),(0x80ebfed56137f16a9e0398d0,16,16),(0x3c9afa3c4406f9c994895e6c,16,30),(0x14dfc6977caa1635acd7dcf0,16,32),(0x733fa20cbd7b86b50fdb219a,16,48),(0xe246e21436511b1a3fe99e88,16,60),(0x2c63d4f7ac85cbcf000bf04,17,17),(0x1b55a828b6fd6e5a48febc9c,17,45),(0x9c23cff667587b6ceccad8aa,17,47),(0xe8d803e24676a634b288a26,18,51),(0xe24e69d4d3fd82b9fde50864,18,60),(0x10e9a964816a5c169814c4f0a,20,54),(0xeb5795181be1365c5d68a988,21,58),(0x4908726be3f13ad88b54cc22,22,49),(0x1944a9dc6dc2a756508419e6,22,51),(0x389d3c3888c0e95c4adbd142,22,52),(0x100c193ff6bba7a06bfe60aa2,22,55),(0x4dbb6421d2f6458fc6a6a70a4,24,35),(0x26ddebdd13b78c40bd68d97c,24,50),(0x42affb76c39fd7cb41201b0e,24,54),(0x143f2d3925e3e9af2a00c27e6,25,45),(0x901d8a88e3fbada02b12360c,25,58),(0xde6135aef090b97fe8a7a5e,25,59),(0x129c8ab9f4e41d35717ba49f0,26,35),(0x2c3707e8d6ae37d370a1cc38,26,47),(0x8061afde40e1ca24a89287d4,29,30),(0x1da22f1329c5741c4edba307e,29,46),(0xd935a4d983e3c0b230d20576,30,56),(0x49712acb4046b81ad0cdf3e0,30,59),(0x27c1c251987469703b6fc42a,31,53),(0x1c5bb4974a3439bca50c88e84,32,45),(0x3023fe7ae9879c59cd578eea,32,59),(0x1cf6c049ea148fadc6d2fa72,35,38),(0x17db3c2179a6c1897079acee,35,40),(0x3b7d56915421f70a8e145990,35,41),(0x3d5537ba3d863f72da3bb70f,38,61),(0x43a64a0277785e67ba5a2ac,40,43),(0x189016a3db54db898332caa,40,52),(0x567f1f99d6ba7ba28b8fc8a,40,55),(0x118683a6eb89e9ee6f71aeec,40,57),(0x4ac3c2e7c3fc92d4ac7cc32,40,59),(0x14d2a2aab2e2df2f9e366352,40,61),(0xb266707dc4d7f9cc571de83,41,54),(0xa972efde09c19c12ad3e978,41,59),(0x1eb80f90ade9e4ba77217e40,41,61),(0x26aba601d3c3da585a9b8825,42,45),(0xd938b694b9c185b2621bda7,42,48),(0x44f0199c23ea96b083057be,42,49),(0xa4cb89d10e245b5e791b01e,42,55),(0x6004fed7cb837a489d27ce34,43,45),(0x664d46f37ea4f2b1363d86f,43,47),(0x50140b70b12b3e87d1e051,43,54),(0x2c033bf5cc73e365bdc5c5fe,43,55),(0x3966bb0cc2c106d623430224,43,58),(0x287bb8400ade885ea415f1dc,43,59),(0x4a4e5ba405105cacf70420de,43,60),(0x4aaf0e02fbe2b22a975b0d85,44,44),(0x1ae76496747b76f9558e256c,47,60),(0x2b6e389b965356c479b5d1799,54,54),(0x20531ecce74eee30a374b00b0,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3406 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3406

namespace W113Vega13.C08.N3407
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3407
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3407.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x63846011106e52ef51776,0x1101021010011,[.raw 2 0x177ddf5 15 0x13c01370231012d012c020b013802]⟩,⟨2,0x29372732baa39ff3db182,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013802]⟩,⟨2,0x8bc91b6eb5e87e23fa9e8,0x201101111000,[.raw 2 0x3f5d57f 6 0x12c02013d02]⟩,⟨2,0xe6f3828f130fded3b6390,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xbe5f1c2d11e4c7cb8e9f2,0x1000100121100,[.raw 2 0x1fdf75f 31 0x130022d3b0538283723363233052e052d022b141e221d021b0219080d691b]⟩,⟨2,0x17868630a638ba33242ce,0x1000200111100,[.raw 2 0x1fff55f 21 0x13002033b013a0137013502320131032d01270311]⟩,⟨2,0x6e3599deea76471fb4e52,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360222040139020104]⟩,⟨2,0x51160d8c617c8021ff2c,0x110101021100,[.raw 2 0x35ddf5f 12 0x1390130012e060131022204]⟩,⟨2,0x32072dbd74f17849c63be,0x1101111002,[.raw 2 0x3f5d57f 18 0x13a013801360135012d022302030e013d02]⟩,⟨2,0x2db1b848ceb0ff97acf6,0x10120101100,[.raw 2 0x3ddf75f 15 0x13802013c01370231012d012c020b]⟩,⟨2,0xbd793ca61142db6b757b6,0x1210010000111,[.raw 2 0x1df7fd5 6 0x13d02012c02]⟩,⟨2,0x9c04232103642859c05d4,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,0x209894ec7979be2d104bc,0x110101000211,[.raw 2 0x35ddff5 6 0x13502013302]⟩,⟨2,0x347580cd0faedd0a785ea,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020304012e02]⟩,⟨2,0xbfafe1e6ec8cc19a5484,0x110101021110,[.raw 2 0x35ddf57 14 0x1390130012e0201080136022204]⟩,⟨2,0x18ef969f907698749ca82,0x1001001210011,[.raw 2 0x1f7ddf5 21 0x13a01360135022308013c02380137012d012c020b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3407.length) := [(0x41585013ddea62bab49a0,1,42),(0x37e0523c60ee83dbbd5f6,12,43),(0x267a503551ca6d6648f77c,14,48),(0x4ab10ded927d26ba1060c,14,53),(0x50dc2859d7092a0ad3c534,14,54),(0x17a1975b774106e090d6f2,17,48),(0xd1992483bc2e158648fdc,17,53),(0x69bdc95508c7939cdcf0,18,46),(0x87e3379c4c42e3b8cc4b0,18,58),(0x28e9d2498eea60274f0f4,21,44),(0x104d70573ccaedf1cf3634,21,45),(0xc730fe30966aa1c4aef72,21,58),(0x1cebdc8fdc99922ae85100,22,46),(0x12d4f9a8eafb75c6d70da0,22,48),(0x3281057173fac944e9dc1a,22,54),(0x6760bcd47169a8aa0a01e,23,58),(0x33b22fc30d184f219ef5c,24,35),(0x1bd8f06449f37fc96878b8,24,48),(0x290d1ab9a7a6509aa4e14a,24,54),(0x14c9a3b6f0b7ac4ae5bbe0,25,58),(0xb368ca1b38f629314082c,25,59),(0x3668e3f96836aff21f0af0,26,35),(0xbd5597fe308b855d0f4ae,26,47),(0x9f6f2d84ee8aec59870d4,26,58),(0x2be81602d94001aa2ab628,27,35),(0x1443ca4aaf2ccd67556446,28,45),(0xfc11da40eb2a2dce976cc,28,46),(0x79c118f307ca87b84b54c,28,58),(0x13ca297c4925141aea28c,29,29),(0x42e7f51aebdc9b8ab540e,29,45),(0x102ab3c0b218fba3d4f7b0,29,46),(0x15fb59f2424a3f5ade2690,29,54),(0x450c5d54450ea679048e6,29,59),(0x6ab6a9cb9226740ebab8,30,30),(0xd13a7ef4fbc0687ce9978,30,35),(0x1b25f04037d64b07c980b6,30,57),(0x67cc3a0284a50143532bc,30,59),(0x3ff0e7afe93c91aabb916,31,59),(0x1a3b9cc2b0cbe139ddb6a6,32,45),(0xe99623d74645b6428663c,32,58),(0xbf03d11de1c586eb53444,35,38),(0x13b0d9881960772303036,35,41),(0xee8ecef5b09a74e25252,35,42),(0x212ae0aeedabf6d5c4680,38,54),(0x30ff55e21fe3364616fea,38,58),(0x1690c05b692489f885f5,40,43),(0x65104b8bf94a2e066490,40,46),(0x569ee2383cbbf0554356,40,54),(0x476668c0269003e52cff,40,58),(0x1595deff9511aa74ad062,41,59),(0xd61e055d7f451f894aa0,42,57),(0x2e6e076e7e5fbf744275,42,58),(0x10df5493a5a20698a0aa,43,43),(0x7e346d9d362424fbddc15,43,47),(0x95c29e024976188bf715,43,50),(0x19fa50773d88d04250cb3,43,54),(0x1d4d8756417bc69a4e0b7,43,58),(0x28a62cd812a4c91f8bbc8,43,59),(0x8034dfa5a662493a79d8,43,61),(0x19f54986a959c3d7fb8e70,44,44),(0x237c84ef8b5ccbf40f7c5d,44,53),(0x64adc78449d72ec531420,45,47),(0x645b8e034ef8feb6257044,45,54),(0x1f994a04e6e8d9b21059c9,47,59),(0x153f221d4355f96c872be7,47,61),(0x63317d54f73ee34bad2d4,48,60),(0x2bc444fb4f53fc4b97296f,48,61),(0x70885e866d6f557b563c5,50,52),(0x142334e2977a5e8f05568d,51,56),(0x569ad2c0953f42fd6cdd8,52,53),(0x5422a0aa877363cb697f8,53,55),(0x192897b999ce13d2a0178,53,57),(0x4e65c055e4c47def5c25f7,54,61),(0x559ce0db9657f6919e00d2,56,56),(0x34ae393152b267a7096d0a,60,60),(0x2d32b4d13aeebd636d1c46,60,61)]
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
theorem conclusion : AffineWireTree.Solves t3407 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3407

namespace W113Vega13.C08.N3410
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3410
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3410.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x1acffefb3636ac0398acc2,0x100101011002,[.raw 2 0x37ddd7f 19 0x13c021937012b012a0a1d0a1814160a154b0f]⟩,⟨2,0x115c04218673f4e679728a,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2c556388e7b76a844a9bd0,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020138020c04]⟩,⟨2,0x6155036ab83a76917d3ca,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x3222821adb2a3e27c244b2,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13002013a0209020106]⟩,⟨2,0x23d5e26bb03e33c2e5ebd2,0x200101011001,[.raw 2 0x3fddd7d 8 0x13c020137020904]⟩,⟨2,0xb6ac018930189d72d333e,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0x56fc2cc5bb648e17f28fe,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x44b6028b71f098a3c4124,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x11d1a222740b408b3bcd2,0x110100121100,[.raw 2 0x35df75f 12 0x1390130012e022208013102]⟩,⟨2,0x38aa35e40a5f6a00b34cc,0x110101021100,[.raw 2 0x35ddf5f 12 0x1390130012e060131022204]⟩,⟨2,0x2a0f69b15eca3e3832290,0x110101021110,[.raw 2 0x35ddf57 14 0x1390130012e0201080136022204]⟩,⟨2,0x3076f75d554c64613a564,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x131020139022204]⟩,⟨2,0x2f925e546c3f673ba8b80,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x7bbee703e627f5d5411f4,0x110011000211,[.raw 2 0x35f5ff5 10 0x13a0201040130020904]⟩,⟨2,0xc78a0a7d911fa3e71692c,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,0x164fb56718d79b2078df2,0x1001010121110,[.raw 2 0x1f77757 12 0x133020104013c0132012e06]⟩,⟨2,0x55042e8198e4dcbec349c,0x1000100111210,[.raw 2 0x1fdf577 10 0x130020104013a020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3410.length) := [(0x3dbe1c36c690a871ff4cc,1,38),(0x693054d15d08fdf86cce4,3,43),(0x44537ed613018294b28be,6,42),(0x24ca24bc7f76bd9ca62e24,13,52),(0xe8a812575166a48ad6af4,14,14),(0x9c40d8ce017af8bb0b2e4,14,18),(0x18ce07d704cbb24e7a673c,14,21),(0x31a8a9f19be9200949f58,14,22),(0xfa1a28c819bb871e06ea0,14,25),(0x3a99026c415b4f96d2d8c,14,43),(0x35b0da920d05bab635e72,14,47),(0x58ef633ff63982f3a1854c,15,35),(0x7151bc99f0ef042cc84342,15,60),(0xb117e1c09faba57780aec,16,30),(0x59d45b4e4a2da6c177e90,16,35),(0xf252d4d2aa7df5e623af4,16,55),(0x2dcc4fd1233886c6c166fa,16,57),(0xc1eb09e7f056d5b70c4c4,17,17),(0x3afce7be3fa5adacfd4ac,17,19),(0xc7a69470d361e687e7d1c,17,46),(0x3b9375b18370dfe5006ae,17,48),(0x4699a9a9012b2a4c6e6d58,18,46),(0x1d1566470faaa389747784,18,52),(0x24f86f6500e183e1e83bde,18,60),(0x553f90ca3fdf2c6a3ced8,20,30),(0x1aec9de034e9fc479406a,20,56),(0x30ca8295673ca452ec3440,20,59),(0x301596af742d1a9c0e325e,22,49),(0x579866575d3464fa74ef2,22,52),(0x16d44150a64e9cda46c754,22,54),(0x78560e29291f05abc3651e,22,55),(0x50f3a4d18cf21d4f3f55d8,23,59),(0x6b79b1f2820c85181ce4e4,24,35),(0x5aaadb4c0772e13915f63c,25,59),(0xa8af33303cea36a64a164,26,26),(0xd27d4298ac2952c991178,26,35),(0x16e7d740c4239890e6491c,26,48),(0x1d0db5fc011a7d91610d62,26,60),(0x25b9f78b20c335d46b74ac,27,59),(0xb68bbc591aefc69377e4a,28,60),(0x166f18c17b73332b39b070,29,29),(0xd25a34c3febbf150f5370,29,32),(0x98fa5a0f3b429bb0ae4ae,29,54),(0xf7019227445fa4529ffcc,29,59),(0xda344d82084974c300940,30,30),(0x14f1752e70d19f118dc59c,30,56),(0xf1e3a4b825e803c83f2b6,30,60),(0x25b0270629e2abc47e4134,31,35),(0x2f53bd89d7a880f8d1556,31,59),(0xf21284bb7f7ade68d94c8,33,55),(0x2aa94495c241864c602cda,33,59),(0xaca0bfa8cc4b031af62ea,35,40),(0x42a51cfe6259ec37b533a,35,41),(0x1d2618d87ea1eec287959a,35,42),(0x172529482e11dc4ecd2722,35,43),(0xb1fd2b5cc6b803bc9aedb,38,48),(0x4a0f3c3082f5f3d8283a6,40,52),(0x2822995b86e1d1fafa5fe,40,54),(0xbf95ad6c47c5ae29b45e,40,58),(0x56d60a2d8c628d7519d32,40,60),(0x2b6fcc5f2d0b7535a8edd,41,48),(0x37cd6dbc67a6ba473aaff,41,54),(0x1e4256cb0f38a9da5bebe,42,53),(0x983322483fc6268bedc21,42,58),(0x35c1951062336f4fbceb6,42,60),(0x9f3590ef9976dbcf9642,43,46),(0x9133a2a68d62a04815bda,43,47),(0x79f9484906442d302cdb0,43,48),(0x169a778df79dc4818ada6,43,52),(0x207610f60cfb98763696c,43,54),(0x1eebf1f115ce4d4003a07,43,60),(0x118594035223b95a22ca61e,47,55),(0x18f696b04fa52aa47ebbc4,52,55),(0x27417e99fe7efeacb9209f,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3410 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3410

namespace W113Vega13.C08.N3412
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3412
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3412.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0xf7fd818636efc46f3e,0x101201010001,[.raw 2 0x377ddfd 17 0x12d02053d0530021f0219041402100a0d]⟩,⟨2,0xb4d3fe58cd4fa3fa3a,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1f227c4e1140ab8874,0x101201011001,[.raw 2 0x377dd7d 10 0x12d020304013c022404]⟩,⟨2,0x18a91b580e5225086e,0x101201011011,[.raw 2 0x377dd75 10 0x12d0203020106013202]⟩,⟨2,0x160b1f86eb5770ea3a0,0x120101010001,[.raw 2 0x37dddfd 26 0x4b3d32321930192f192d012b0128141f1e1d019613013c020304]⟩,⟨2,0x18efe36ec03b503a4bc,0x101101210000,[.raw 2 0x375ddff 17 0x13b02053d0530021f0219041602100a0d]⟩,⟨2,0x2b9c20cacce2a6865c,0x110101000112,[.raw 2 0x35ddfd7 10 0x1350201360222020306]⟩,⟨2,0x9da6154785c775fb22,0x110101000211,[.raw 2 0x35ddff5 6 0x13502013302]⟩,⟨2,0x10109d91918758d3892,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360222040139020104]⟩,⟨2,0x156d2c2925b731c4864,0x110011000201,[.raw 2 0x35f5ffd 10 0x13a0201300209020106]⟩,⟨2,0x127c9a9f4d3128141e,0x110011000211,[.raw 2 0x35f5ff5 10 0x13a0201040130020904]⟩,⟨2,0x9c86b38b7136648240,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x1966394a7cce7a9fe,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0x8f9bc05bf18de76402,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x3ab6b6572caa6d7a1a,0x1010010201111,[.raw 2 0x1df7f55 17 0x53d0530021f0219041602100a0d013b02]⟩,⟨2,0x80c547d1c15dfa887e,0x110120100100,[.raw 2 0x35df7df 12 0x1380137012d060131020304]⟩,⟨2,0x2d03ac89bb251c5aae,0x120001010001,[.raw 2 0x37fddfd 22 0x13d02022901260a210a1f0a1a0a1642140a1101a511]⟩,⟨2,0x70b67d7f63e481b8da,0x120001011001,[.raw 2 0x37fdd7d 29 0x13d0203040f3c0f370f320530012a04210c1d021b06190a1812144b17]⟩,⟨2,0xac13fe3e96761f4e80,0x110001020001,[.raw 2 0x35fdffd 27 0x13d02053405310221041e021d041a0a180214041302100a011e17]⟩,⟨2,0x30f74d7c5ba9c58d5c,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020304012e02]⟩,⟨2,0x35e37b6325fdf9bf82,0x1001020110011,[.raw 2 0x1f7f5f5 8 0x131022204013902]⟩,⟨2,0x2c570e85a8d257007c,0x1001010121100,[.raw 2 0x1f7775f 17 0x13302053d0a240221041d021902100f0d]⟩,⟨2,0x1ca1079d030b85781e,0x1001100110210,[.raw 2 0x1f5f5f7 14 0x13c0130012d020108013a020304]⟩,⟨2,0x45b6ed5ab2cb28df36,0x1001010121110,[.raw 2 0x1f77757 26 0x1330201044b3d32321930192f192d012b0128141f1e1d019613]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3412.length) := [(0x2a417ce081571efa92,1,41),(0xd9398613909459ae0,1,42),(0x9c78ce5c594ddf8198,3,38),(0x1f981355901ee82996,3,40),(0x48b9e2ecb3e341279e,3,43),(0xf2b6e0f7290e9a7568,6,29),(0x1f8d8baaf955225a5e0,11,43),(0xecb0bdda7728b14c90,14,14),(0x636ad83cc6a1901f48,14,18),(0x125b4b356f7f3ddfc5c,14,19),(0x821a4b12f2ecaf97c0,14,22),(0x3a3d54e32d18ed26e2,14,53),(0x208cc644f65a77fc4b0,15,48),(0x267c0dcd1e1c0c1448,16,16),(0xc997816457605f18f4,16,30),(0x2f9cb8a546ebdd041ca,16,47),(0x116f02e747fac9b24a,16,48),(0xd744a2f9ea52ff5fbe,16,55),(0x360377c43d01f07db4,17,17),(0x46f03b4c2c9bd583606,17,45),(0x1ef91ce8536c365809e,17,47),(0x14aea797546d861debc,18,61),(0x49d34ff2d85e29a824,19,51),(0x4e4d49fa53a51d3b24,19,55),(0x124880dd7521e4a2862,20,56),(0xdf809561f2200d5e2a,20,60),(0xbbea65c6040f825924,22,22),(0x483ac9373f20fe7806e,22,54),(0x23343a3109aed3d969a,23,61),(0x4c05fb450434c3020,24,25),(0xc77e58664989c8ddfe,24,47),(0x1e068fc48f9460d2d32,24,48),(0x25d22dc33083bcb93a8,25,45),(0x5b671f70069bd318c0,25,51),(0x14c5fa19e113cc71804,25,54),(0x2eac82476e56124bf3e,25,59),(0x8a3a010d920bee15d6,26,55),(0x15557cfa33698084838,27,47),(0x599240a2064c901728,28,54),(0xad93e2ede8019aba9a,29,48),(0x144b7c5787020a3b29c,29,61),(0x6fa67c8fb77a22fa7c,30,30),(0x51309c8fde0de93d9e,30,57),(0x3181c07e8f24354268,31,31),(0x1b4eea14cab0301a0e0,31,61),(0x2cd0c8c72613f8f13d2,32,45),(0x52b2050840afa6d390c,33,61),(0x1f854f38739dc38fc0,38,44),(0xeb745824eac9fefd2,38,45),(0x1a393798fa9e358548,40,49),(0x1b1a914479daf329ff,40,54),(0x1b3093cae39e30f03,40,57),(0x90abc9022f0d9d1b7a,40,61),(0x5b20e75e277e1386e,42,49),(0x8d7a9e066ba2bb3865,42,57),(0x2901b45d54ba9d3c25,42,59),(0x8253bf6d6e5f234fe0,42,61),(0x1e55026fea3d8fa18,43,43),(0x1adbe1b89aab783a94,43,48),(0x28150783123b4e2c9b,43,49),(0x4e23f19b8963962802,43,54),(0x13717b59e48ac692d4,43,55),(0x161d393e39211fb2f42,45,47),(0x60b2eb39dec8852b38,47,59),(0x91a8060d246129f7e8a,48,55),(0x485d9f4ab303aa1f3b,48,59),(0x8bae4a512f78fbd141,50,59),(0x146fe3c95a42a8b0295,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3412 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3412

namespace W113Vega13.C08.N3414
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3414
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3414.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 30 → CachedRows.Data := ![⟨2,0x131c874244181529616c0d0,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013802]⟩,⟨2,0xf7b6fefcf5f0265315a3708,0x1102110000,[.raw 2 0x3f5f5ff 17 0x13e02013a013701350131020c0603020d]⟩,⟨2,0x125b312422ec5c35b98df640,0x1102111000,[.raw 2 0x3f5f57f 19 0x13e020304013a013701350131020c0203020d]⟩,⟨2,0x279eb8836c7ffd4b2ca96d8,0x1101210000,[.raw 2 0x3f5ddff 31 0x13e020f3a062b01dc230621161f061a1c161c125e10260e060d500301eb19]⟩,⟨2,0x5552e97b9a633b43a20f18c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x66ec01576a5afba662770b8,0x1101211000,[.raw 2 0x3f5dd7f 27 0x13e020304029337092b042a1e1f0a1e281628120a100a0e02ac13]⟩,⟨2,0x1bc1b2020515fcd31408328,0x102101010001,[.raw 2 0x37dddfd 8 0x12d02013c020304]⟩,⟨2,0x1e3c45c151cd88b91b3cd3f8,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13002013d013a012e06]⟩,⟨2,0x866ad2628aeb3188ca4be6c,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020304]⟩,⟨2,0x47a208eab6b4eca7ab4e4c0,0x121001011011,[.raw 2 0x377dd75 8 0x12e020304013202]⟩,⟨2,0xeed2a7d86d9db2ebec30ad8,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x60b354418d56336b176b204,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x864fbe25bedced627ce9760,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013302]⟩,⟨2,0xa173ee612ac9471441fd598,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360222040139020104]⟩,⟨2,0x1dc95ea56c114c0d62894a8,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0x433c682582d27fd4a230210,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x1f990e72e8254bf3baebf28,0x1020110100100,[.raw 2 0x1fd77df 8 0x13202012e020304]⟩,⟨2,0x15b7920cead8b99ade3a714c,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020304012e02]⟩,⟨2,0x9fd494a81d814e9b5195c0,0x110100120100,[.raw 2 0x35df7df 16 0x13801370130012e012d0a0131020304]⟩,⟨2,0x2daa95a356650a161ecbed4,0x1001011021011,[.raw 2 0x1f75f75 16 0x131020304013801370130012e012d0a]⟩,⟨2,0x20b0bf012008d1ac7effbfc,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x131020139022204]⟩,⟨2,0xa75f1667b0cd18a0652f35c,0x1110010200111,[.raw 2 0x15f7fd5 27 0x29337092b042a1e1f0a1e281628120a100a0e02ac13013e020304]⟩,⟨2,0x1b68cbd9a97926d22be507c,0x1110010020111,[.raw 2 0x15f7fd5 32 0xf3964371e340f310f301e2d082b162110182810220e160d01b919013e020304]⟩,⟨2,0x229bb88f9cb255eb0de8c80,0x111001021011,[.raw 2 0x357df75 16 0x12e020304013701360130012d01270a]⟩,⟨2,0x6e310e0742b2f9d77d0e274,0x110012000111,[.raw 2 0x35f7fd5 12 0x13a020104013e020c020306]⟩,⟨2,0xe3c8cad38683ac3b632544,0x1001010120011,[.raw 2 0x1f777f5 12 0x13102220401390130012e06]⟩,⟨2,0x471b78b7ebcd2ccdc91be6c,0x110101000211,[.raw 2 0x35ddff5 6 0x13502013302]⟩,⟨2,0x9971e285ada29a72c36e20,0x1001010210001,[.raw 2 0x1f77dfd 14 0x136022204013e01370135040308]⟩,⟨2,0x6082a23cef091171f02ff84,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,0xf31296f12914db0003bdc4,0x1000100111210,[.raw 2 0x1fdf577 10 0x130020104013a020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3414.length) := [(0x2789a97f34451e0d139e84,1,40),(0xb746e0b67c7b1c6501d0c18,3,38),(0xe474e770137291af30a8248,3,41),(0xb886c1b6e82267cfe2d3928,11,43),(0xedaec81b06552dcf987f320,12,43),(0x15911bc60f5cb4f935f94d4,13,43),(0x203168861dc0d8f3ee77327c,14,14),(0x25fc5914b0e397c2677c1cb8,15,48),(0xc75007746e6d7d93952d5a8,16,16),(0x74670e0fb2f932a55735960,16,30),(0x51c4b76f6c4e2041a4cba90,16,32),(0x2cd2ff9b0af2803c3110290,16,43),(0xea7c555f77b6ce40fc19e28,16,55),(0xe17afd336e2f0d355f39590,16,58),(0x2956921c1d663f3ac2342a4,17,17),(0x16a55ec928319c7cd0243278,17,45),(0xe482a794d5dbf72ed49a1c8,17,47),(0x607d9727e31f2d3cb826cac,17,48),(0x349c6b866eed614abe82dfc8,18,35),(0x2eff57472644c459cf1a73c,18,43),(0x3adb11400db8c9ac4f977dc,18,44),(0x78a6ae389ac9a614285d280,19,35),(0x1ca2bf2c3d0bea2db67a9830,20,62),(0x1bdd19102392bd5da893754c,21,45),(0x13c8b0f52d68b668b5983644,22,49),(0xcc55c05a4144cf01ecf32ac,22,52),(0x203c13d50504b267c9fb8434,22,55),(0xe07dd6a2a7234ddd1d719e0,24,25),(0xf6b8f0071233f1c9210c3b08,24,35),(0x339f07faedbd600b7c8e89fc,24,48),(0x92ec7b8727d535dc48a5850,24,54),(0x1b89ebe4cdb90c9885766c0,26,26),(0xffe0d55d4cf5da7fb90fec8,29,30),(0x2af40f2642b390a90565ed0,29,43),(0x25b502d2e15a514ac1b149ac,29,46),(0x1833cdd56ef7078ce771b198,30,45),(0x1d5d63b4080a95e40b0ae3d8,32,45),(0x2977d302d1bc6754c0dd3e8,33,47),(0xe01c9029eb779214de8d62c,33,48),(0x1d8821196620b06e1f0accc,34,43),(0x65d31dcf5f0fe7588f45858,35,41),(0x7e129612f30a468e24daea,38,48),(0x35a330e1aa1fb1511e03f4fa,39,56),(0x2618a31f05b911e861e08a,40,43),(0x60ec2d2520df2201f93400,40,55),(0x4dfee3bd59ccff94f3fc84,40,62),(0x122f4d0a813ca8cc5044112,41,62),(0x2254852660ca250fd1ae120,42,45),(0x49895ea418b48c7bd5b259a,42,55),(0x24d2baae5f24b2b4ff4ad4e,42,62),(0xb8715cdb00932295ad8b4,43,43),(0x3ec551139d3a8f4c61fd336,43,45),(0x25bd45cafb60a2e171ed8ec,43,52),(0x1687e729db1b7c3c3fac19dd,44,44),(0x430ae6bab2a7a0726c10da38,45,58),(0x6637723c4e3d197a5d2f9a4,47,47),(0x119cb17763a20659a2012811,48,48),(0x7b9242ca8d339ba299d22e0,48,52),(0x15a9ea76ad78bccfb0161524,52,54),(0x2e4bf5353407015b18c47490,54,54),(0x3cb5165e3fe515b52751d876,56,56),(0x6ade1a774123dae5e3a7d706,62,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3414 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3414

namespace W113Vega13.C08.N3415
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3415
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3415.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,92257,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13002013d013a012e06]⟩,⟨2,9509,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x192cc,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x192b9,0x201101110000,[.raw 2 0x3f5d5ff 6 0x13b02013e02]⟩,⟨2,76560,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,21849,0x102101010001,[.raw 2 0x37dddfd 8 0x12d02013c020304]⟩,⟨2,92949,0x1101021010011,[.raw 2 0x177ddf5 15 0x13e01370231012d012c020b013802]⟩,⟨2,72801,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013302]⟩,⟨2,47362,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360222040139020104]⟩,⟨2,76829,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,21260,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,8595,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13802012d0223020c020108]⟩,⟨2,30438,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020304012e02]⟩,⟨2,0x1ec65,0x1210010001111,[.raw 2 0x1df7f55 6 0x13e02013b02]⟩,⟨2,6277,0x110101021100,[.raw 2 0x35ddf5f 12 0x1390130012e060131022204]⟩,⟨2,12092,0x110101000211,[.raw 2 0x35ddff5 6 0x13502013302]⟩,⟨2,28122,0x110101001112,[.raw 2 0x35ddf57 10 0x1350203040136022204]⟩,⟨2,70833,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3415.length) := [(439,0,0),(607,0,1),(522,0,2),(581,0,3),(729,0,4),(441,0,5),(367,0,6),(634,0,7),(404,0,8),(224,0,9),(627,0,10),(801,0,11),(907,0,12),(292,1,1),(577,1,2),(621,1,3),(622,1,4),(603,1,5),(580,1,6),(609,1,7),(618,1,8),(567,1,9),(580,1,10),(608,1,11),(614,1,12),(0x5c922,1,14),(79132,1,16),(44105,1,37),(0x1d217b,1,47),(0x6fe0e,1,55),(0xbac8d,1,57),(445,2,2),(595,2,3),(423,2,4),(561,2,5),(851,2,6),(528,2,7),(584,2,8),(786,2,9),(439,2,10),(717,2,11),(675,2,12),(285,3,3),(618,3,4),(596,3,5),(598,3,6),(618,3,7),(587,3,8),(583,3,9),(583,3,10),(605,3,11),(593,3,12),(0x4f819,3,13),(0x84269,3,16),(0x86ec8,3,37),(0x18caf,3,38),(521,3,40),(0x18e07,3,46),(0x119f75,3,47),(0x52955,3,55),(0x10dc4f,3,57),(0x1ac66,3,62),(369,4,4),(559,4,5),(312,4,6),(673,4,7),(468,4,8),(289,4,9),(710,4,10),(658,4,11),(788,4,12),(360,5,5),(718,5,6),(599,5,7),(767,5,8),(852,5,9),(633,5,10),(403,5,11),(304,5,12),(457,6,6),(491,6,7),(765,6,8),(999,6,9),(526,6,10),(470,6,11),(432,6,12),(334,7,7),(634,7,8),(504,7,9),(617,7,10),(545,7,11),(567,7,12),(374,8,8),(945,8,9),(636,8,10),(358,8,11),(323,8,12),(640,9,9),(551,9,10),(271,9,11),(145,9,12),(0x1054b5,9,48),(0x36df5c,9,54),(336,10,10),(526,10,11),(460,10,12),(457,11,11),(1018,11,12),(0x5bd05,11,48),(543,12,12),(0x20aa59,12,48),(0x9d751,12,54),(0x7a86d,16,35),(0x43594,18,46),(18509,22,43),(0x1b02e,22,46),(0x1b256,22,54),(0x99adf,24,35),(0x29105,24,48),(0x4079b,25,46),(0x20c9b,25,59),(0x1b787,26,47),(0x6fd66,29,46),(0x80032,34,35),(0x3866a,34,54),(0x184624,35,44),(0x330ff,35,45),(0x86336,35,49),(0x125404,35,54),(0x9a43f,35,55),(0x10303e,35,59),(0xe57bf,35,61),(2714,37,43),(63374,43,47),(1764,43,56),(3383,43,58),(0x315e8,44,45),(0xa2c74,44,53),(0xabfeb,45,46),(0xda7bb,45,47),(0xe7d0d,45,48),(0x5dee5,45,54),(79174,45,57),(0xd7268,45,59),(0x2251b,46,54),(0x2e13f,47,52),(0x5ce51,47,58),(79693,48,48),(0x51c02,48,51),(0x4e8bb,48,52),(0x3e999,48,59),(40742,48,61),(0x85a6c,49,62),(0x61fcc,53,55),(53628,53,57),(53276,53,59),(0xaabc3,54,54),(0xc4658,54,62),(0x4f952,56,56),(0xee024,56,59),(0xb1c43,58,62)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(536,![0,1,-40,0,20,11,-26,13,8,-12,22,-25,-25]),(1355,![23,1,-7,0,18,-17,-22,2,-20,-40,-1,24,30]),(51014,![1,0,0,0,0,-2,1,-4,2,-1,4,3,-4])]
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
theorem conclusion : AffineWireTree.Solves t3415 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3415

namespace W113Vega13.C08.N3416
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3416.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x4cdf75f24a0426,0x201101111000,[.raw 2 0x3f5d57f 10 0x12c02013b0137012d06]⟩,⟨2,0x2cdced8e0ebf88c,0x121001010011,[.raw 2 0x377ddf5 13 0x12e02013b0138013001250209]⟩,⟨2,0xb136f1d3d83a61e,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2171dad4244c212,0x1101021010011,[.raw 2 0x177ddf5 8 0x131020b04013802]⟩,⟨2,0x2e3e1058a596046,0x101101112000,[.raw 2 0x375d5ff 6 0x12c02013b02]⟩,⟨2,0x3792a30d7433296,0x101201111000,[.raw 2 0x377d57f 12 0x12c02013b0132012d020108]⟩,⟨2,0x3a597dee793830c,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x56ca5af2663c1de,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013302]⟩,⟨2,0x97c481bc08f216c,0x1010010200111,[.raw 2 0x1df7fd5 25 0x233b143728352832012b28231e2210190a1602106415012c02]⟩,⟨2,0x74888d7d0aad76,0x1010010002111,[.raw 2 0x1df7fd5 6 0x13b02012c02]⟩,⟨2,0x3bbd89009f8d8a2,0x1210010000111,[.raw 2 0x1df7fd5 10 0x13b0137012d06012c02]⟩,⟨2,0x184e74323226c40,0x1010010001112,[.raw 2 0x1df7f57 11 0x13b02192c012b012a1907]⟩,⟨2,0x5efa79f59c0da6e,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,0x1bb000af4e0246,0x1001020110001,[.raw 2 0x1f7f5fd 10 0x1360222040139020104]⟩,⟨2,0xc99290a0d0b3264,0x20110101100,[.raw 2 0x3fd775f 8 0x13802012e020c04]⟩,⟨2,0xc8a269d10242c6,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x12caf152e3f8e1a4,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13002013a0209020106]⟩,⟨2,0x133a03ad8d7b2ae,0x1001021010001,[.raw 2 0x1f7ddfd 8 0x136020127020b04]⟩,⟨2,0x38fd0684a08bd42,0x110101001112,[.raw 2 0x35ddf57 10 0x1350203040136022204]⟩,⟨2,0x1e973e04f8adaba,0x110011000211,[.raw 2 0x35f5ff5 10 0x13a0201040130020904]⟩,⟨2,0x5448d11db5cd5a,0x1001010110002,[.raw 2 0x1f775ff 10 0x1360222040135020304]⟩,⟨2,0x215c09643dafd12,0x1001010111002,[.raw 2 0x1f7757f 10 0x1360222020306013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3416.length) := [(0xf51f0f0a44b8674,1,16),(0x2f06ae2274978cac,1,20),(0x7b36176c2ed40b8,1,30),(0x2766484cf14033c,1,38),(0x28afbb0989f591a,1,42),(0x9c544148c6a9065a,1,47),(0x2711d792dd6b52d0,1,57),(0xa4d7440052040886,9,54),(0xa409dc657645c354,11,47),(0x5ddc2b1fdcbee40a,12,48),(0x1775c9e665878a,13,44),(0x24ca77a7f287e154,13,59),(0x42b812c87b5fa24,14,14),(0x30510545f0a5480,14,35),(0x26448f641502bf70,14,45),(0x26dd3f9f9a3cca26,14,59),(0x5236e043e9ff09c4,16,35),(0x2854ec2a9dbec22,16,57),(0x3400f31d25e723e4,16,59),(0x40deeadfe28b278,18,45),(0xdf0956bf4b24898,18,54),(0xb806c72d15670f2,18,59),(0x30ccdf1603875d5c,20,35),(0x260de90baa2be6,20,43),(0x7f99d2abc0fb43e,20,48),(0x1530827af0018690,22,45),(0x11ac18a276a94ebe,22,54),(0x10ce28a225b1df4,24,35),(0x19597ed3c221131c,25,35),(0x133c95416781e5ce,25,46),(0x1f68a45eade9bf0,25,52),(0x18166595e4474740,26,35),(0x2ccec9dea92f66e0,27,35),(0x14a1baae620739d4,29,29),(0x2b3c4f3a634a2e,29,43),(0x8c6520fdd24c526,29,46),(0x133c95416781e5ce,29,56),(0x33b681f7a17cf4c,29,59),(0xbf6dad6b90c0824,30,57),(0xadbf9c920d6a960,31,59),(0x125b5705a4a1cc14,32,44),(0x9656bed6d37aeb2,33,59),(0x8b816b0cfbc229c,34,43),(0x550025a0f4c71db0,34,54),(0x3a5e07f46509386,35,40),(0x184bac6d195b8db2,35,49),(0x26549a9be0a1dbf,38,44),(0x18fd2461441db6a,38,45),(0x2104ddd9a9385294,39,56),(0x90e0c3a8f921d,40,45),(0x1a07984e1fcb2a7,40,59),(0x97c7d13d2df317e,43,47),(0x516180491fedd88,43,59),(0x2c8c8054227139ff,45,46),(0x5d7697c7c863af00,45,47),(0x2602ce62dd45092,45,54),(0x6247d4b4ac8c4e9,46,53),(0x26dc79ea2c69b313,46,54),(0x6dc997457d7e97cb,46,59),(0x1ca81115c5ab42ac,47,51),(0x16a51670d954dc67,47,57),(0xeb189668dcce15,48,48),(0x5e47ca60e6e1e094,48,52),(0x41ee30427bf1608,48,54),(0xe69367e07ba6fc0,51,54),(0x398565b010ebc857,54,54),(0xcd9284624b899bc,55,57),(0x3250d4458b2fd1d6,56,56),(0x30eab38a213f942,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3416 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3416

namespace W113Vega13.C08.N3419
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3419
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3419.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,24904,0x1001001010021,[.raw 2 0x1f7ddfd 8 0x138020127020b04]⟩,⟨2,0x4cb1d,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x1c34e,0x1001001020011,[.raw 2 0x1f7dff5 13 0x13802012b19270126320b1909]⟩,⟨2,0x2452f,0x1001001210001,[.raw 2 0x1f7ddfd 16 0x1380132012d022302030a0127020b04]⟩,⟨2,0x2f986,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,96262,0x101101010002,[.raw 2 0x375ddff 30 0x12d026e380a346e321e2f052b052701e623361f3e162c1001a00301fa17]⟩,⟨2,0x19bd2,0x101201010001,[.raw 2 0x377ddfd 29 0x12d0228380a340f321930052f01283227081f02160615041416106419]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3419.length) := [(43042,0,0),(85111,0,1),(85345,0,2),(85688,0,3),(85967,0,4),(85437,0,5),(85488,0,6),(85689,0,7),(85498,0,8),(85706,0,9),(85821,0,10),(86000,0,11),(85822,0,12),(43188,1,1),(85718,1,2),(85723,1,3),(85034,1,4),(85669,1,5),(85947,1,6),(85702,1,7),(85740,1,8),(85269,1,9),(85580,1,10),(85931,1,11),(85719,1,12),(43150,2,2),(85705,2,3),(85442,2,4),(85525,2,5),(85369,2,6),(85048,2,7),(85508,2,8),(85382,2,9),(85821,2,10),(86063,2,11),(86034,2,12),(42792,3,3),(85722,3,4),(85602,3,5),(85568,3,6),(85577,3,7),(85573,3,8),(85590,3,9),(85562,3,10),(85558,3,11),(85595,3,12),(57260,3,15),(0xf6760,3,22),(77901,3,26),(0x85da8,3,27),(0x3fee1,3,28),(0x77dad,3,30),(0x53610,3,31),(0xa0b22,3,32),(0x2b2ce6,3,39),(78318,3,43),(0x461318,3,51),(0x14556b,3,52),(61370,3,54),(42683,4,4),(86062,4,5),(86159,4,6),(85860,4,7),(86050,4,8),(86443,4,9),(85869,4,10),(84775,4,11),(85107,4,12),(0x597b6,4,35),(42751,5,5),(85248,5,6),(85620,5,7),(85460,5,8),(85255,5,9),(85515,5,10),(85993,5,11),(86002,5,12),(42547,6,6),(85637,6,7),(85245,6,8),(84907,6,9),(85448,6,10),(86550,6,11),(86255,6,12),(0x5d78c8,6,35),(0x857956,6,45),(43107,7,7),(85579,7,8),(85663,7,9),(85374,7,10),(85727,7,11),(85517,7,12),(45348,7,40),(42729,8,8),(85226,8,9),(85482,8,10),(85980,8,11),(85957,8,12),(42642,9,9),(85550,9,10),(86425,9,11),(86186,9,12),(42807,10,10),(85650,10,11),(85664,10,12),(42216,11,11),(84525,11,12),(0x1e648,11,43),(42421,12,12),(0x18908,12,43),(26140,13,35),(4799,14,31),(0x213cc,14,32),(0x9fd01,14,39),(38133,14,43),(0x82ed2,14,51),(61396,14,52),(3125,17,32),(0x6dedd,20,45),(66958,21,45),(0x82813,22,50),(0x100ec6,22,56),(79967,23,35),(0x2b4b9,23,45),(35594,24,32),(0x5adbb,24,45),(0x85daa,26,35),(0x6bad1,28,35),(0x4a139,30,35),(774,30,38),(2829,31,38),(93348,31,46),(75380,31,54),(0x443c7,31,56),(54937,32,44),(0x4f78c,32,45),(0x21e6e,32,50),(49600,32,51),(12291,35,40),(4221,35,41),(80538,35,43),(0x144472,35,52),(41236,38,39),(0x861a2,39,45),(22527,39,47),(18028,39,50),(0xbcc79,39,56),(1637,40,43),(46906,40,46),(2738,40,49),(29720,40,52),(0x23273,43,45),(27459,43,47),(52117,43,48),(7249,43,55),(0xa6691,45,52),(0x182fc4,45,56),(0x3c695,46,47),(0x1067e7,46,56),(0x3665d,47,52),(0x27af0,48,48),(0xdd765,48,51),(0x4ff22,48,54),(0x12c4c6,50,51),(0x9a2ec,50,52),(0x534c1,50,54),(0x32426,51,54),(0x153d58,51,56),(0x19288f,52,56),(0x6900f,56,56)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1149,![7,2,11,0,-26,15,27,2,15,26,3,-40,-31]),(595,![13,-19,38,0,5,-5,-13,-40,-5,3,14,-6,5]),(20264,![1,-4,-1,0,2,0,-1,2,0,3,0,0,0]),(1167,![14,-40,-15,0,21,1,-14,18,1,25,1,-5,-5]),(670,![25,4,15,0,-21,-22,15,16,-22,21,7,40,-10])]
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
theorem conclusion : AffineWireTree.Solves t3419 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3419

namespace W113Vega13.C08.N3422
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3422
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3422.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x680c4489451729a60fcf58,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x940c87cc70bf6660e803d2,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x3d7d262591fca4cc8efe6c,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13702013802]⟩,⟨2,0x10d52f6bf98300699586b8,0x1101201010001,[.raw 2 0x177ddfd 26 0x4b3a4b3732321930192f642d012b0128141f1e0e019615012702]⟩,⟨2,0xc0b111f712e78784fbfe06,0x1001200111000,[.raw 2 0x1f7f57f 32 0x13a0201af357d3201af317d2d0c2b022a461f781e461b3210140f320e058a19]⟩,⟨2,0x2a35a05d240374b42c3a46,0x1001011210001,[.raw 2 0x1f75dfd 14 0x1320131012d022302030a013602]⟩,⟨2,0x5a4a8a16eb066d69f8e112,0x1001100211000,[.raw 2 0x1f5fd7f 29 0x13a02492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115]⟩,⟨2,0x712ed1ecce75b46d26cefa,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302013502]⟩,⟨2,0x6a0cd077a4b73dd160d18,0x1001021010011,[.raw 2 0x1f7ddf5 6 0x13102013802]⟩,⟨2,0x22be3c98db1a6f7a0e7dc,0x1001011020011,[.raw 2 0x1f75ff5 11 0x131021936012b01261907]⟩,⟨2,0xae2c42cddd80a6cda079a,0x110100121100,[.raw 2 0x35df75f 11 0x1936012b01261907013102]⟩,⟨2,0x1508ee458cc9083e014738,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040132020104]⟩,⟨2,0x2c483cabf3361f9165d4d4,0x110211000111,[.raw 2 0x35f5fd5 32 0x1af357d3201af317d2d0c2b022a461f781e461b3210140f320e058a19013a02]⟩,⟨2,0x7f04a7bb14740264316d4,0x110011200111,[.raw 2 0x35f5fd5 29 0x492b242a02290dd623142005e41e141a0a160a1202fc0e0ea115013a02]⟩,⟨2,0x3b22a2c7509c3a741f0140,0x1020110100100,[.raw 2 0x1fd77df 8 0x13202012e020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3422.length) := [(0x19f3447dde760a4a4f7f734,3,13),(0x10a652956c890ba17606470,3,16),(0x8d9c030c62e112ac6b5b0c,3,32),(0x8a6f0c14e80f44c9bf40d0,3,33),(0x161d1e8434bfc4bdf9d728,3,41),(0x1e0b61b96a5e0bb082d8dce,3,47),(0x1be43dc1aa040683fca918,14,43),(0x9f006aa3d52aecde802f86,14,51),(0xb63d57d18c110cb6e767d8,14,52),(0x12abd63c4b272e39443aae,15,43),(0x4068bc819a5ce631742480,16,16),(0x13b47aaf02702c91606432,16,47),(0x8c5df6530d8e92464da46,16,56),(0x118d437d8f93f9b66dd6e66,17,48),(0x4b2d4818015263c1881f34,17,58),(0x84a8bbf05bd22316933dc,18,43),(0x147d4493bfc6f677667ed0,21,22),(0x32b0dab24495fcd4432e04,21,39),(0x74ed469d8e384b803b00e6,21,58),(0xc9180c5b12295a67d08248,22,48),(0x1c18dde2da8d7ee97c3ecaa,22,49),(0x8edbf9334e49f09751ac2c,22,50),(0xb5f1d6cc7cb24864d62168,23,35),(0x19b8f79b73142500e5141c,24,50),(0x51916b6bc8fcc2b8a9426e,24,57),(0x1e70fc6a31307fe5bb1db8c,25,45),(0x4a646c4de4c96236442f50,25,49),(0x96764549ab9ecad767b64a,25,58),(0x3af022b1a4c437efd6860cc,26,35),(0x122388f8268ed50dcb3aba,26,58),(0xba6fb21d55ac544dba9a76,27,45),(0x8a06d2233342ee4f98bc84,27,50),(0x837c69e27e31f54733b2ea,27,57),(0x123648fb9631d67fbb0404,28,49),(0x211901d5b88c02ef2ebdd0,29,29),(0x8ea7bbe09edbda9cfaa95a,29,45),(0x1ef59ca7255cf601c422434,30,31),(0x11ee45a801d25926c8f6aa4,30,45),(0x1782140ba6d47eb3744ee,31,40),(0x3cd489661e88f0c6cb857c,31,43),(0x4bce03df397aba9c18a5b2,32,45),(0x3aa01e6f779d6fd09a82d04,33,35),(0x3e405a8e5d8f43530b85c,33,43),(0x5d813920fc4760104ff078,35,38),(0x76006db132d332012df6da,35,41),(0x3edba0eac7bf77ab0f7f9e,35,42),(0x10b5666af22dcf36c8b07,38,43),(0x1888aadbc3c4b7e1136e8a,38,46),(0x9cfdf7dca990f7f5040c8,38,51),(0x1872daff2a4be586170a6,38,52),(0x2a9b9d7f6786cf939b5774,38,58),(0x1b72528881d6019132507,39,40),(0x125e350f48784bfbfb14dd,39,42),(0x3436005cbdb033c2d04f,40,43),(0x718c20e7a537470a80cf3,40,46),(0x829401b6f373776de8e34,40,49),(0x7261ba415c532f6cebcb5,40,52),(0xc99e22be4688934e21cc,43,43),(0xff94b5b90ce12b6794118,43,45),(0x2442a52499ee2eb2bd4e0,43,47),(0x202d1de5431b5f45b3ff58,43,55),(0x623d03e955116985d0bfa6,43,58),(0x1251aea996f8af48a811bf2,44,50),(0xd91affe83a6e27a186b2eb,44,57),(0x1112de27e1986a9303939b9,45,57),(0xe7996b6fd3d6712f2c9c49,46,49),(0xe183a42a9f3ecf4c86d827,46,57),(0x9ee3e1c00f877441e2529f,48,48),(0x7dab1411f3ff3897a1425,48,51),(0xd4d7cd6d08d8591d541115,48,54),(0x65bb63861abc22a452b3ce,50,56),(0x2f80fb328e29aaf7f23efa,51,51),(0x3ed5b02d5137892eb04adc,51,57),(0x1bbe3ce222ba6f583c69265,52,55),(0xf5aa34d282f1aca6e69087,52,57),(0x2dddf40c1222936e5edebca,52,58),(0x7d0fba623d66941712f44b,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3422 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3422

namespace W113Vega13.C08.N3423
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3423
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3423.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x34659,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,21471,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,50740,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020304]⟩,⟨2,65234,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x1afd4,0x1000100111200,[.raw 2 0x1fdf57f 8 0x13002013a020904]⟩,⟨2,13316,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,93738,0x1001100111200,[.raw 2 0x1f5f57f 8 0x130020904013a02]⟩,⟨2,0x1c3b4,0x1001102111000,[.raw 2 0x1f5f57f 8 0x139020304013a02]⟩,⟨2,0x299d7,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,8056,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,36169,0x2101001011011,[.raw 2 0x377dd75 8 0x137020304013202]⟩,⟨2,24380,0x110100121100,[.raw 2 0x35df75f 11 0x1936012b01261907013102]⟩,⟨2,16583,0x110011000211,[.raw 2 0x35f5ff5 8 0x13a020130020904]⟩,⟨2,33348,0x110012000111,[.raw 2 0x35f7fd5 8 0x13a020139020304]⟩,⟨2,20106,0x1020110100100,[.raw 2 0x1fd77df 8 0x13202012e020304]⟩,⟨2,280,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020304012e02]⟩,⟨2,5324,0x2010110100100,[.raw 2 0x3dd77df 8 0x132020137020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3423.length) := [(8234,0,0),(16286,0,1),(16512,0,2),(16537,0,3),(16785,0,4),(16514,0,5),(16740,0,6),(16524,0,7),(16575,0,8),(16715,0,9),(16517,0,10),(16743,0,11),(16713,0,12),(8367,1,1),(16496,1,2),(16655,1,3),(16371,1,4),(16656,1,5),(16714,1,6),(16720,1,7),(16659,1,8),(16589,1,9),(16545,1,10),(16825,1,11),(16673,1,12),(8304,2,2),(16684,2,3),(16417,2,4),(16616,2,5),(17156,2,6),(15988,2,7),(16605,2,8),(17397,2,9),(16411,2,10),(16975,2,11),(16579,2,12),(8303,3,3),(16488,3,4),(16593,3,5),(16569,3,6),(16601,3,7),(16570,3,8),(16587,3,9),(16648,3,10),(16603,3,11),(16570,3,12),(0x1003f4,3,13),(18220,3,15),(0xca103,3,17),(0x3b134,3,26),(0x35529,3,27),(0x359ba,3,28),(43868,3,29),(0x2aeb7f,3,34),(38172,3,38),(0x44be4,3,44),(8413,4,4),(16537,4,5),(16609,4,6),(16727,4,7),(16618,4,8),(16540,4,9),(16480,4,10),(16432,4,11),(16456,4,12),(8309,5,5),(16518,5,6),(16688,5,7),(16605,5,8),(16400,5,9),(16603,5,10),(16630,5,11),(16646,5,12),(7810,6,6),(17038,6,7),(16477,6,8),(15761,6,9),(17093,6,10),(15809,6,11),(16767,6,12),(0x1909f6,6,45),(8277,7,7),(16601,7,8),(16661,7,9),(16209,7,10),(17155,7,11),(16465,7,12),(8284,8,8),(16429,8,9),(16624,8,10),(16607,8,11),(16595,8,12),(8059,9,9),(17174,9,10),(15876,9,11),(16792,9,12),(0x71d796,9,57),(8205,10,10),(17006,10,11),(16468,10,12),(7902,11,11),(16600,11,12),(0x2d34ba,11,35),(8204,12,12),(0x2ac8ba,12,35),(17713,12,43),(6911,15,43),(0x41afa,16,35),(29016,17,43),(8892,18,43),(5135,20,43),(0x8af97,21,35),(43516,22,22),(3968,22,43),(0x3e7a6,22,52),(17255,22,55),(20907,24,43),(30547,25,46),(0x560f2,27,35),(0x1ea45,31,35),(0x27a91,31,54),(36994,32,45),(86045,32,47),(0x201e6,33,35),(0x358ff,34,48),(0x13ed09,34,57),(8358,35,40),(0x2655f,35,47),(0x5a0dd,35,52),(0x6f4b7,35,55),(0x5c56f,35,58),(0x96bea,36,54),(0x1165ef,39,45),(0x251c2,39,54),(5338,40,43),(1845,40,46),(12410,40,49),(7212,40,57),(23185,43,45),(3729,43,48),(19743,43,50),(31691,43,54),(0x2499c,43,55),(0x12b4f6,44,47),(0x2a3ad,44,53),(25552,45,45),(0xfdca1,45,46),(0x3058ac,45,58),(0x25287,48,48),(59627,48,51),(0x336b4,48,55),(0x31f19,50,54),(0x30065,51,53),(55310,51,55),(0x77355,51,57),(0x3f662,52,57),(0x55d70,55,55),(0x472bc,55,57),(0x1dda2,57,57),(0x426ff,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(322,![8,-16,40,0,-6,-11,-2,-39,-11,37,16,-14,7]),(688,![27,17,-7,0,-26,17,9,12,17,24,-8,-40,-37]),(29093,![2,-1,4,0,-2,-2,0,3,-2,0,-4,3,-1]),(36122,![2,4,-1,0,-1,-4,2,2,-4,1,3,0,2]),(726,![0,5,27,0,-6,-1,-40,22,-1,-34,24,-35,9])]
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
theorem conclusion : AffineWireTree.Solves t3423 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3423

namespace W113Vega13.C08.N3426
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3426
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3426.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x4310c367abd30939ddce4,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x1bf2a87b9f93f5a8a0bc8,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13702013802]⟩,⟨2,0xb8e54acf4d895fb7c098,0x2101001010011,[.raw 2 0x377ddf5 8 0x137020132020304]⟩,⟨2,0x4a2105940efa2e8cebc8,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020304]⟩,⟨2,0x544d202056380937866b8,0x2001101111000,[.raw 2 0x3f5d57f 10 0x13b0201390137013206]⟩,⟨2,0x52071e4fb67ce06ddb586,0x1101001210001,[.raw 2 0x177ddfd 33 0x7d3b7d3a4b3701af327d2f02ac2d062b012807b62346120a116e0e058a19012702]⟩,⟨2,0x5586239caf75f853c5500,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0xe5db09f934af549b2916,0x1101201010001,[.raw 2 0x177ddfd 26 0x4b3b4b3a32321930192f642d012b0128141f1e0e019615012702]⟩,⟨2,0x3137e9b0fac0bc8aae910,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302013502]⟩,⟨2,0x14a31cac5e20c9271c990,0x210010001111,[.raw 2 0x3df7f55 10 0x1390201370132012c06]⟩,⟨2,0x36a854f4d831ae49d5a78,0x110210000111,[.raw 2 0x35f7fd5 25 0x2d3a0f39053828320f2d012b14270a1f081e0a1b4115013b02]⟩,⟨2,0x14e1e9d52fc90329c14c8,0x2110010000111,[.raw 2 0x35f7fd5 10 0x1390137013206013b02]⟩,⟨2,0x993e72c5ababe4a9ba18,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1390137013206012c02]⟩,⟨2,0x15f4a05a8f829bbe99900,0x110100121100,[.raw 2 0x35df75f 11 0x1936012b01261907013102]⟩,⟨2,0x25b7cedf04e5e7eced40,0x110100201110,[.raw 2 0x35dff57 14 0x1360201320131012d022302030a]⟩,⟨2,0xeb678ca055b629310410,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020304012e02]⟩,⟨2,0x2beb435f1d7cca2f29e30,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3426.length) := [(0x4cbde4079cf6bedcaa80,3,40),(0x7555d76d0387edc65eb2b8,6,45),(0x315deed6cfeb029ff490,10,40),(0x2fad42fd7adf190749128,10,58),(0x3aa5e9460402291988998,12,58),(0x9527a4c0a64efffeb8540,13,57),(0x1015f223e5d787d092d50,13,58),(0x11809cc693d6ef23f2e280,14,35),(0xab08c8eb6dd852a2d16c,14,43),(0x56dd2a47c94db656e2580,14,48),(0x42bc87c66710bca0f3508,14,52),(0x224e520229d215f162c60,14,57),(0x168b6665667b8c7ab97fc0,15,35),(0x339ac5cc978564639796,16,43),(0xf8d9de83446f58f76f340,16,57),(0xaa455e706ffed4b2c4950,17,35),(0x9498eb55243c08e458e60,18,35),(0x1fbbdd289d9a18f8054e,18,43),(0xadfe1c7d8df8e91037318,20,50),(0x47cbabfcec5b4edb53f10,21,51),(0x7a7e0a44c55ba73d70c18,21,58),(0x143af3401687acade21b0,22,22),(0x184102bd2189206cb1800,22,48),(0x88b518d0c046a2ca05f28,22,49),(0x2db7a7821f0d1cfbd55e0,22,50),(0x56525643e8629baa4870,22,52),(0x3b400e90559c2dae5158,22,57),(0x50dd1151f747118d49c78,22,58),(0xfbfd7447c063eb93d8a0,23,39),(0xa94fd000032ddc4b91a10,24,35),(0x176a08163f09f7c7120,24,43),(0x73d7641721d32b5da3d88,24,59),(0x18cbf691b789d6d6ace30,25,25),(0x2bf5299b9c235f4216980,25,39),(0x1801a9d9ca5211779bea0,25,50),(0x765e63f9686c8f370d5c0,25,59),(0x31b6a4fd6e0327da3ea0,26,43),(0x276f9b8dc8a0b14ff3b90,27,35),(0x4b8db933323923a808dc,27,43),(0x6871ce12ebe986b18ae08,29,59),(0x8d948939a9928f10422,30,43),(0xa813896f21a666db44fc0,31,35),(0x22d1c14ad9df823a9274,31,43),(0x17c8b435355f5f8b87570,32,32),(0xb6ef55ec1b45a222841f8,32,45),(0x718a12b08b4549084908,32,57),(0x18af200f1863800a0878,35,42),(0x137891f7e865786d51f088,35,58),(0x5d6ce893c8eb6bb1bba90,36,39),(0x5abd379c04aae09c1d3,38,43),(0x2366d749857f36227ce54,38,59),(0x11dccbc635db04055ddcf3,39,39),(0x865927cf911acf5dac08,39,40),(0x29f6df130e6e9fd9a334,40,43),(0x3351edb680941b5065b4,40,46),(0x3bb176e40b59c1bf0608,40,49),(0x9e7510f65e14ef9adfbc,40,59),(0x8ae18ebe8b523365c3c,41,59),(0x13ede489813534faa917d,43,44),(0x144460a0a08cbd2497bea,43,57),(0x27688e2af5891e3a10caf,43,58),(0x146e3ae6abee555cf83ed8,44,53),(0x37b082dd799bf831cd5b4,45,48),(0x39df7920b2e0014b3e368,45,53),(0x4842aef502a419d2778,46,46),(0x135869c3d943da512123c,47,47),(0x2fee7a0339ff0c72bfa150,47,57),(0x17a7b8aa8c82ce6b2f6690,47,58),(0x3b2981c72f8b5684562190,48,48),(0x36af7ffa8338efd57ddc,48,51),(0x22daa6e7aa6d379d44e2d8,50,57),(0x9a6f8f70f289edf2eea2c,50,58),(0xdbd2c0d72a2aced4e01e8,52,52),(0x139a85ab366c04520ef588,57,57),(0x107cee9cd624251b7d46e8,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3426 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3426

namespace W113Vega13.C08.N3427
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3427
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3427.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x21333b5,0x1001100111200,[.raw 2 0x1f5f57f 10 0x130020904013b020604]⟩,⟨2,0x5906a01,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,0x543d4ae,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013b02]⟩,⟨2,0x7706b2c,0x2101001010011,[.raw 2 0x377ddf5 8 0x137020132020304]⟩,⟨2,0x55b3699,0x1000100111200,[.raw 2 0x1fdf57f 10 0x13002013b0209020606]⟩,⟨2,0x4869fb9,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x7e9340,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x866317e,0x100100121100,[.raw 2 0x37df75f 12 0x13b0130012c060131020a04]⟩,⟨2,0x95b700,0x110020000111,[.raw 2 0x35fffd5 12 0x13b0201320131012c020308]⟩,⟨2,0x523e179,0x110020001111,[.raw 2 0x35fff55 10 0x1390201320131012c06]⟩,⟨2,0x2d792ff,0x1210010000111,[.raw 2 0x1df7fd5 8 0x13b020c04012c02]⟩,⟨2,0x38186b0,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,0x9777e6,0x110101000211,[.raw 2 0x35ddff5 6 0x13502013302]⟩,⟨2,0x1839b57,0x110100201110,[.raw 2 0x35dff57 14 0x1360201320131012d022302030a]⟩,⟨2,0x6c8d18,0x1001011210001,[.raw 2 0x1f75dfd 14 0x1320131012d022302030a013602]⟩,⟨2,0x5e1fee3,0x1010210100110,[.raw 2 0x1df77d7 10 0x132020104012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3427.length) := [(0x16c6ac,0,0),(0x2d95f1,0,1),(0x2d9534,0,2),(0x2d927b,0,3),(0x2d9092,0,4),(0x2d91d2,0,5),(0x2d98b0,0,6),(0x2d9085,0,7),(0x2d93b3,0,8),(0x2d934c,0,9),(0x2d9259,0,10),(0x2d983a,0,11),(0x2d9092,0,12),(0x16c8fb,1,1),(0x2d8da5,1,2),(0x2d9298,1,3),(0x2d9607,1,4),(0x2d9155,1,5),(0x2d972f,1,6),(0x2d91c6,1,7),(0x2d933e,1,8),(0x2d9895,1,9),(0x2d9518,1,10),(0x2d91ef,1,11),(0x2d9133,1,12),(0x16c936,2,2),(0x2d9261,2,3),(0x2d974b,2,4),(0x2d94d2,2,5),(0x2d9345,2,6),(0x2d8c8f,2,7),(0x2d976e,2,8),(0x2d8f22,2,9),(0x2d925b,2,10),(0x2d9539,2,11),(0x2d8cee,2,12),(0x16c9bd,3,3),(0x2d923f,3,4),(0x2d937b,3,5),(0x2d9341,3,6),(0x2d9370,3,7),(0x2d9362,3,8),(0x2d9365,3,9),(0x2d9372,3,10),(0x2d9362,3,11),(0x2d936f,3,12),(0xbcb4df8,3,15),(0xa5d777d,3,25),(0x1103d09d,3,32),(0xab6b75fd,3,35),(0x13cc310,3,39),(0x35701b9,3,43),(0x2542eecb,3,47),(0x3e169795,3,48),(0x48ca947d,3,50),(0x4355d472,3,52),(0x5a8ddd1,3,57),(0x620f2d57,3,59),(0x16c8f7,4,4),(0x2d939d,4,5),(0x2d8c41,4,6),(0x2d9753,4,7),(0x2d8fd7,4,8),(0x2d9210,4,9),(0x2d9188,4,10),(0x2d8d1b,4,11),(0x2d9936,4,12),(0x16c9a6,5,5),(0x2d9147,5,6),(0x2d9267,5,7),(0x2d9433,5,8),(0x2d9058,5,9),(0x2d915b,5,10),(0x2d9374,5,11),(0x2d9419,5,12),(0x16c7cb,6,6),(0x2d9e70,6,7),(0x2d8cb8,6,8),(0x2d921b,6,9),(0x2d999d,6,10),(0x2d909a,6,11),(0x2d91d5,6,12),(0xf528555,6,24),(0x94fc24d,6,25),(0x5b7b8ff5,6,39),(0xeb0d9c5b,6,44),(0x7376cedf,6,45),(0xef3d6fc,6,49),(0x7a975b3f,6,58),(0x16c12d,7,7),(0x2d9a28,7,8),(0x2d9783,7,9),(0x2d91a8,7,10),(0x2d9fe1,7,11),(0x2d897b,7,12),(0x16c7b9,8,8),(0x2d8f01,8,9),(0x2d93f3,8,10),(0x2d8f39,8,11),(0x2d963c,8,12),(0x16c99f,9,9),(0x2d91cd,9,10),(0x2d948c,9,11),(0x2d97d0,9,12),(0x3477e3d,9,43),(0x2c267ace,9,48),(0x16c895,10,10),(0x2d9820,10,11),(0x2d9101,10,12),(0x16c496,11,11),(0x2d960c,11,12),(0x16c9fb,12,12),(0x29daa22,12,43),(0x11b98cc,20,35),(0x95a4fef,22,25),(0xf660c0f,22,47),(0x8aa1ced,22,48),(0x3666d67,25,49),(0x5dfbe15,31,35),(0x17eb98b7,35,36),(0x7ffd91d9,35,45),(0x2967c0c9,35,48),(0x271e4cba,35,49),(0x553c7c0d,35,50),(0x22a3cd07,35,52),(0x10254b98,35,57),(0x2239b127,35,58),(0xf35a94e,36,57),(0xcbccdb,37,43),(80594,38,43),(0x250dfa3b,39,47),(0x3949b7f0,39,50),(0x16afb4,40,43),(0x19392fc,43,45),(0x403749d,43,47),(0x135d6fd,43,49),(0x160a509,43,55),(0x1025cf8,43,58),(0x224cda46,44,48),(0x352c94,45,46),(0x2efbf25a,45,48),(0x18ef0edf,46,47),(0xa58ad79,48,48),(0x46720e53,48,50),(0x34d31633,48,51),(0x181d28de,48,56),(0x19419bb0,48,58),(0x7338dc7e,49,50),(0xff38496,50,57),(0x164321e,53,58),(0x371ba83,53,59),(0x1087e403,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x18a33c9,![1,-2,1,0,-1,2,0,-1,2,4,-1,-2,-4]),(0x28a8d,![1,19,-40,0,-5,24,-6,-3,26,-6,6,-6,0]),(35556,![20,14,0,0,-1,-6,-2,21,-8,14,-11,-40,30]),(0xd775d,![9,-32,-11,0,6,12,0,-8,12,40,27,-27,-10]),(0x9fb26,![2,-40,28,0,-15,5,2,6,4,-26,12,21,-32]),(25832,![8,11,-8,0,12,2,-5,-40,4,4,-2,21,-22]),(28701,![17,24,-17,0,-26,-19,40,21,-13,18,24,19,-24]),(0x2d44079,![0,1,4,0,-2,0,2,0,-2,-4,-2,3,0]),(0x136fc0,![17,-3,-3,0,9,-32,-23,-13,31,-32,17,25,-40]),(49235,![25,4,7,0,-11,-4,-35,40,-23,-13,15,-21,4]),(0x12c333,![27,22,-19,0,-3,-27,40,15,-20,15,4,10,-15]),(0x4b771f2,![1,-2,-1,0,0,2,1,1,2,3,1,-4,-4]),(0x1fdeec,![2,-3,-28,0,16,-6,-5,2,-12,40,-11,-16,39]),(0x10b921,![0,10,19,0,-23,9,-36,40,-22,-9,17,-23,16])]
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
theorem conclusion : AffineWireTree.Solves t3427 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3427

namespace W113Vega13.C08.N3428
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3428
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3428.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,67769,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1dadf,0x2101001010011,[.raw 2 0x377ddf5 8 0x137020132020304]⟩,⟨2,78351,0x1101001010021,[.raw 2 0x177ddfd 6 0x13702012702]⟩,⟨2,10617,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x13702013802]⟩,⟨2,58232,0x110100121100,[.raw 2 0x35df75f 11 0x1936012b01261907013102]⟩,⟨2,24109,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x2de8f,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,52596,0x1210010000111,[.raw 2 0x1df7fd5 10 0x1390137013206012c02]⟩,⟨2,48300,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,87727,0x1201101110000,[.raw 2 0x1f5d5ff 10 0x1370132012c06013902]⟩,⟨2,59002,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,70091,0x1020110101100,[.raw 2 0x1fd775f 8 0x132020304012e02]⟩,⟨2,55553,0x110101000211,[.raw 2 0x35ddff5 6 0x13502013302]⟩,⟨2,7299,0x110100201110,[.raw 2 0x35dff57 14 0x1360201320131012d022302030a]⟩,⟨2,70740,0x210010001111,[.raw 2 0x3df7f55 10 0x1390201370132012c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3428.length) := [(733,0,0),(1944,0,1),(984,0,2),(1977,0,3),(1743,0,4),(1816,0,5),(1022,0,6),(1008,0,7),(1891,0,8),(1061,0,9),(1209,0,10),(1617,0,11),(356,0,12),(753,1,1),(1148,1,2),(1203,1,3),(1507,1,4),(1801,1,5),(1542,1,6),(1442,1,7),(1778,1,8),(1545,1,9),(1557,1,10),(1597,1,11),(1208,1,12),(1235,2,2),(1684,2,3),(1625,2,4),(817,2,5),(1928,2,6),(1978,2,7),(818,2,8),(1939,2,9),(1883,2,10),(1237,2,11),(2820,2,12),(694,3,3),(2119,3,4),(979,3,5),(1390,3,6),(1711,3,7),(962,3,8),(1560,3,9),(1551,3,10),(1341,3,11),(2103,3,12),(0xf59e5,3,32),(92258,3,43),(0x4e751,3,45),(0x6bdef,3,47),(0xcac09,3,48),(0x306e82,3,49),(0x221f06,3,50),(0x101930,3,51),(0xe88fd,3,55),(0x1a40f9,3,57),(1378,4,4),(767,4,5),(987,4,6),(1177,4,7),(846,4,8),(1120,4,9),(1178,4,10),(1180,4,11),(1317,4,12),(1376,5,5),(1768,5,6),(1221,5,7),(2723,5,8),(1396,5,9),(1184,5,10),(1739,5,11),(473,5,12),(1442,6,6),(1218,6,7),(1739,6,8),(1939,6,9),(1629,6,10),(1881,6,11),(1408,6,12),(0xfe7a1,6,44),(0x1c3f96,6,45),(1059,7,7),(1198,7,8),(1779,7,9),(2017,7,10),(1473,7,11),(2542,7,12),(1349,8,8),(1359,8,9),(1155,8,10),(1694,8,11),(414,8,12),(920,9,9),(1608,9,10),(1678,9,11),(2243,9,12),(0xe1c4e,9,48),(0xc4d49,9,58),(1020,10,10),(1780,10,11),(2027,10,12),(964,11,11),(1199,11,12),(1996,12,12),(0x2ad74,12,48),(0x921de,12,49),(0x3e742,14,48),(0x1b022,16,35),(0x1f2d2,17,48),(0x83504,18,35),(0x4e135,20,35),(0x25161,22,49),(0x61080,24,35),(477,25,43),(0x63ea3,29,45),(17349,34,43),(26930,35,42),(0x12f299,35,45),(0x10a8fa,35,47),(0x1cc9fd,35,48),(0x1efa7b,35,49),(0x215b25,35,50),(0x1a27b0,35,55),(0x141a02,35,57),(0xffd8f,36,57),(34731,37,43),(0xc2f0e,39,47),(0x44375,39,50),(0x2384e,39,58),(363,40,43),(12622,40,49),(314,42,43),(48593,43,45),(12194,43,47),(12393,43,57),(70737,44,58),(0xb5bf5,45,47),(0xf3454,45,48),(0x34aac,45,53),(0xb4dd0,45,58),(0x3f916,46,47),(0x79055,47,57),(0x4eca7,48,48),(0x14e25f,48,50),(0x19902,48,51),(0x384ba,49,49),(0xb47bc,49,50),(0x1fe24,50,57),(0x6a5a6,51,58),(76163,52,58),(16837,53,57),(0x120d69,54,58),(0x34156,55,55),(95976,57,57),(0x58ab8,57,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(68,![5,-5,40,-9,-8,-4,2,-4,-16,-15,-22,4,20]),(453,![1,-3,0,-2,1,-1,4,-2,1,-1,-1,3,-3]),(5114,![0,3,1,-1,-2,2,2,-1,2,-2,-4,1,0]),(787,![3,-25,-8,8,15,-16,-20,8,-16,17,40,-11,4]),(1948,![7,7,14,-7,0,-18,-14,23,-18,-40,2,11,3]),(2245,![14,6,-13,-8,-2,-3,19,-7,-3,-6,23,20,-40]),(88,![19,9,-27,-14,-7,32,0,-17,32,-10,-18,4,-40]),(498,![14,0,-17,1,5,-5,-40,14,-5,-8,11,-1,1]),(857,![6,-26,-20,-13,5,9,6,17,9,40,-10,-40,11]),(879,![25,8,-40,8,35,-26,18,-21,-26,24,-20,34,5]),(1711,![14,21,-14,-9,-27,-14,29,40,-14,5,25,3,-23])]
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
theorem conclusion : AffineWireTree.Solves t3428 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3428

namespace W113Vega13.C08.N3432
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3432.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x261c165154688c9c,0x10120101100,[.raw 2 0x3ddf75f 8 0x137020131020b04]⟩,⟨2,0x27fdd744426c5d0e,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0x487fe3027ea82f6,0x110120101100,[.raw 2 0x35df75f 8 0x137020b04013102]⟩,⟨2,0xb0c40820e0ac9ec8,0x100111200,[.raw 2 0x3fdf57f 22 0x13a02022901260a210a1f0a1a0a160a11420e01a511]⟩,⟨2,0x295c1d8412305648,0x100100121100,[.raw 2 0x37df75f 10 0x13a020b040131020a04]⟩,⟨2,0x2d958667820d1896,0x1000100120100,[.raw 2 0x1fdf7df 10 0x13902012e0207020306]⟩,⟨2,0x31c930a108b2a87c,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x11b47e3cdb57c470,0x121001011011,[.raw 2 0x377dd75 8 0x12e020304013202]⟩,⟨2,0x1e79d440e168ef26,0x1020110100100,[.raw 2 0x1fd77df 8 0x13202012e020304]⟩,⟨2,0x3510179e27402ade,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020c04012e02]⟩,⟨2,0x20a77b95d468705a,0x110100120100,[.raw 2 0x35df7df 14 0x13a0132012e020b080131020304]⟩,⟨2,0x7946b451a78be168,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x138020127020b04]⟩,⟨2,0x1af8ad24b5e8413e,0x1101021010011,[.raw 2 0x177ddf5 8 0x131020b04013702]⟩,⟨2,0x71ea81aef8657546,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x1a94a135b1d12b2e,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040132020104]⟩,⟨2,0x1eae485b603ce16,0x110100201110,[.raw 2 0x35dff57 23 0x13602193832371933192f192d012b01281e19140e6413]⟩,⟨2,0xc0eba6dffd6e5c6,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013802]⟩,⟨2,0x25fbb68654278bba,0x101101020001,[.raw 2 0x375dffd 10 0x12d0201340224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3432.length) := [(0x2042de9f78f2513a0,3,17),(0x10bfc5fba4ea1d2c4,3,20),(0x640d3adc3afae228,3,22),(0x6225304543e84910,3,26),(0x11d394e0ad3829e38,3,28),(0x22cbc924f09354b04,3,29),(0x1eb0d5ac5b6fcd28,3,38),(0x2f890ec63e4d60,3,42),(0x50f1cb68c3a1aa96,3,43),(0x2dabdacc038ef21e,11,43),(0x138f14a5d699b4b4,13,13),(0xc67f70b93dd0d826,13,47),(0xd20b3b88da52134c,14,18),(0x8e8bdd42baac540,14,19),(0x488723351193371c,14,22),(0x1cbe7011c08a4774,14,31),(0x14a4fd5f0715a8e8,14,42),(0x6acd7e2bedf93c54,14,53),(0xe139df783f9e2b6,15,47),(0x57d1499790f3d0e6,15,58),(0x8b4ede54dc7e3f14,16,16),(0x1386c735a1dd7b1cc,16,47),(0x21f4d8d68c49b450,17,56),(0xb0e184ed2a341be0,17,58),(0x19fd8c335ee76b7c,18,45),(0xbe1fdf2682daa37a,18,58),(0x15e190ed422a54c68,19,58),(0x47e05487234341dc,20,29),(0x293ce66e1200ae70,20,56),(0x14358ba4863bfbde8,20,58),(0x112850a2ba89e9370,22,49),(0x580a97c91950bc70,22,56),(0x755315f58f8f9ebe,23,44),(0x11043fb8426335d9c,23,56),(0x16e9ed6a2bd5cb620,24,35),(0x8d497548a88d30a,24,47),(0x3bd9300b7f19bc96,24,58),(0x1636e2c5f03ce920,25,25),(0x10a6162a0f9ae010,25,35),(0x8d7ad9fe5c1d3778,25,44),(0x5374446f9a17d52,25,49),(0x72078b5c8404e59e,26,47),(0x1c07ebd73e1749de,26,49),(0x24647e9b0b13ee6e,28,45),(0x48144d26a826a11c,29,29),(0x3980d148e52b5c8,29,38),(0x105366ab3acc3850,29,44),(0x61d3cdcffc43d97c,29,55),(0x3124daad39057d10,30,30),(0xf9d1f270aa139dc,30,44),(0x1cee33315df3aed10,31,35),(0x74408a0ecc4534e4,31,44),(0xe946d42b4e4ee480,31,45),(0x15c9fecd6af60f3d6,32,58),(0xd958f95ea930ac76,33,45),(0x21a5f5f1fdc50c4,40,46),(0x56d5456a013d110,40,58),(0x6f2c0c7a557a640,41,47),(0x1e539eef2f74b876,42,56),(0x3cdc4db55b18f815,42,58),(0x100ce8e0b0018b4,43,43),(0x1ef606623e0449f7,43,47),(0x10e433213445f696,43,51),(0xa8797e567542f1a,43,58),(0x55f20e9a3e45c96c,44,44),(0x1e9efe8d9bc3946da,44,49),(0x29a979bacf32d1b9c,45,46),(0x3607704628eb69133,45,56),(0xf04e327a01730577,46,49),(0x5afb3c839bb1d413,50,54),(0x256daf4a104c5a03,54,57),(0xba388730364ed965,55,55),(0x2c0fe3d9b34fd03d,56,56),(0x556858082f6bbc8,57,58)]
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
theorem conclusion : AffineWireTree.Solves t3432 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3432

namespace W113Vega13.C08.N3434
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3434
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3434.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x1dae78a5b12e1f38a75f140,0x1001200110000,[.raw 2 0x1f7f5ff 29 0x13b02022a0129022801261e2101841f0a1e1e1a0a140a110a0d02ca17]⟩,⟨2,0x1cce413e09f59f388b7680,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0xa6446c12450a0ded7c95d0,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x138020127020b04]⟩,⟨2,0x11177eba999ba22af039798,0x2000100111100,[.raw 2 0x3fdf55f 6 0x13002013a02]⟩,⟨2,0x16baead09a40d18a1f782c,0x1000200110100,[.raw 2 0x1fff5df 12 0x13902013a012d0127020308]⟩,⟨2,0x5439c5e5f14a5861089ec,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,0x49fa6173c55ef4a038a84c,0x1001021010011,[.raw 2 0x1f7ddf5 8 0x131020137020b04]⟩,⟨2,0x36bbf0c635b6fcafbf2f1a,0x1101021010011,[.raw 2 0x177ddf5 8 0x131020b04013702]⟩,⟨2,0x5baea77d6e2a1081bc4964,0x1101001210001,[.raw 2 0x177ddfd 31 0x1fa3b01fa2f01fa2d0b2b012a089a236e120a1101c80e0a0d06a015012702]⟩,⟨2,0x6114c6528865f62237520e,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x12411190ac3269fe1ebaf54,0x1001100210000,[.raw 2 0x1f5fdff 27 0x13b02032b01dc230a202c1f321e0a1a14161412140e0a0d01b915]⟩,⟨2,0x23ce06866d8b82f8f04900,0x1001011210001,[.raw 2 0x1f75dfd 23 0x193832371933192f192d012b01281e19140e6413013602]⟩,⟨2,0xbd987a0d3af4d1483cd710,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302013502]⟩,⟨2,0xc40893b5b2fd73516f9ec,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020137020c04]⟩,⟨2,0x28fde4a5a92eee8486cc74,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,0x491ad48e897ca07776674c,0x20100110100,[.raw 2 0x3fdf5df 12 0x1390137012e06013a020304]⟩,⟨2,0x23d7a24ed0a4ca5cf7b0b0,0x1101011020011,[.raw 2 0x1775ff5 12 0x131020b0401370130012e06]⟩,⟨2,0x6ec1480b05a9c1a9c65000,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0x924612bd8ca8e76ae0724,0x10110201100,[.raw 2 0x3dd7f5f 28 0x13702193b1e2f052e192d012b6e23021a04130a12160e0196015a17]⟩,⟨2,0x284e9edfd6ffa6812a474,0x10110201110,[.raw 2 0x3dd7f57 31 0x1270201fa3b01fa2f01fa2d0b2b012a089a236e120a1101c80e0a0d06a015]⟩,⟨2,0x37e260694d18055bf13ebc,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013302]⟩,⟨2,0xf096036ae29c51f2250f4,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013802]⟩,⟨2,0x283202e068d1fa5f7c7dac,0x110211000111,[.raw 2 0x35f5fd5 21 0x1939012b012a141f0a1e0a1b0a0d4b0f013b020304]⟩,⟨2,0x7ea244845c5f6d97950b0,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x7dd45131e02864a16f9f1c,0x110011021111,[.raw 2 0x35f5f55 23 0xa340a330a2f0a2e012b0a23081f061e040e1913013b02]⟩,⟨2,0x63fc9996dbe82555614d18,0x110011200111,[.raw 2 0x35f5fd5 31 0x492b262a0dd623142005e41e141a0a160a1202e80e140d0ea115013b020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3434.length) := [(0x184f0a2d21ab65c1a181b6c,3,38),(0x465030455cbdb3cf3013f4,3,41),(0xd0f8bdd21ed3a6053f320,11,38),(0x22114a3003224c53f0588,13,13),(0x119af3f23f33e93c1265d50,13,14),(0x2d4a464865beb7a254c5be,13,43),(0xb5dbc27d353c7936c4e7d8,13,46),(0x1f7ed19542e951e3a713d68,13,52),(0x64762e94dc0527f0f28b80,14,14),(0x2e0caa5d4aea3cc750bd8,14,43),(0x6b540eb6721cf42574ddf8,16,16),(0x1c59d90160130fc7d96df0,16,43),(0xedbc8f56b608b6ea9af164,16,51),(0x3fd97c826506931149ac3c,16,52),(0x347f16be8237a0b354a36d4,16,54),(0x7e6ebc67c76ce1c3eeff8,17,44),(0x922849c67f04c5fd7d4774,17,47),(0x26e3ed02298e403b957586,18,43),(0x28849c52bdbbf778def1310,18,46),(0x12dd5061dcc66c1ceb18c7c,18,57),(0x1241a452cd72343a214c74,20,43),(0xf0759c8ee0af92b09d0c78,22,49),(0x6eeea40d3cdd896922a7ec,22,52),(0x4b2ee11166d0d99bab94c4,23,59),(0x3583b12e732abd54247ac58,24,59),(0x8ade2ea632553643fd22a0,25,25),(0x1e12c06d5c538a3e44a1e8,25,27),(0x10e7f3b471bb5e6849568f0,25,29),(0xb09c200c7ba8ff9f53603c,25,44),(0x6ebd50d4e77e1748a44abd0,26,35),(0x1e29a5a97c11611959f3ed8,26,51),(0x30bb5bd204064f6929c5e8,27,30),(0x1100cdd9071d150ef48db54,27,55),(0x2577bcf5942ca7884ad2a5c,28,49),(0x35d62b22f5374462355d04,28,57),(0x219e846ed7ce1116b00470,29,30),(0x160157330c9d395e9bd80a8,29,32),(0x1493211ca5de8baaf78d8,29,43),(0x1032eef115011ee6dd41c0,30,30),(0x3c8e758084595cd5ad65490,30,31),(0xb692a247125ef7685e8a4,30,45),(0x879e213a61f1b8e217d6c8,31,43),(0x1635fea212dda9d867c5334,32,45),(0x6d663cdf1441c9c503508c0,33,35),(0xe555f92eb32fdffb5f8508,33,54),(0x63ca195146985792869d5c,33,56),(0x5a16acffc25e2c1ce61fdc,33,59),(0xe11833a1bb8442948bfbb0,35,38),(0x80289cea9be305b1485934,35,40),(0x3cf030a87e251bfdd55698,35,41),(0xcd285357b86826a7058450,35,42),(0x14f91b678c08e7a4d1e71c,38,54),(0x60d76c54de9b9efb363694,38,59),(0x3699c92592a2847f998d59,39,55),(0x2b96fa7bad1f8e356d73b,40,43),(0x13eff658cc2395093b818,40,46),(0x29eadc60efd4774da908a,40,52),(0x19dbde5d57a6385d7d6a26,41,54),(0x9ced386b44cef442dc9b0,42,45),(0xa7392e142c1b6a240dae0,42,57),(0x1374a77d91997022b0892e,43,47),(0x39ca29cbdfc3bc4460c64a,43,48),(0x6b44563e70e9adbb3e514,43,52),(0x2854a588b8c5374da0714,43,58),(0x3a9a96ef1f970306326e3a,43,59),(0x4eae430e956d7858429075e,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3434 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3434

namespace W113Vega13.C08.N3435
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3435
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3435.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x425214a,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,0x33ce859,0x1000100120100,[.raw 2 0x1fdf7df 10 0x13902012e0207020306]⟩,⟨2,0x9b97562,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x20a3566,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x672b7e3,0x1000100110200,[.raw 2 0x1fdf5ff 8 0x13902013b020904]⟩,⟨2,0x748cd6f,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0x52b8bba,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x138020127020b04]⟩,⟨2,0x10ac28d,0x1101001210011,[.raw 2 0x177ddf5 10 0x138020b020106013702]⟩,⟨2,0x72e2217,0x1101021010011,[.raw 2 0x177ddf5 8 0x131020b04013702]⟩,⟨2,0x33520b1,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x4d93bd4,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013302]⟩,⟨2,0x15e13d3,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013802]⟩,⟨2,0x3e8af8d,0x110011001211,[.raw 2 0x35f5f75 8 0x13b020139020904]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3435.length) := [(0x1332bf,0,0),(0x2663a5,0,1),(0x2664f4,0,2),(0x26669c,0,3),(0x266687,0,4),(0x2666ab,0,5),(0x266a31,0,6),(0x266868,0,7),(0x266c19,0,8),(0x2667a1,0,9),(0x266bc4,0,10),(0x265fc2,0,11),(0x2661c0,0,12),(0x133346,1,1),(0x2662a1,1,2),(0x266845,1,3),(0x266d3e,1,4),(0x2669bc,1,5),(0x265e20,1,6),(0x266d1d,1,7),(0x26682a,1,8),(0x266eb4,1,9),(0x2663c5,1,10),(0x2664bd,1,11),(0x266315,1,12),(0x1330d7,2,2),(0x266770,2,3),(0x266a67,2,4),(0x2668b5,2,5),(0x2665cb,2,6),(0x266c38,2,7),(0x2669e9,2,8),(0x2666e9,2,9),(0x266902,2,10),(0x266120,2,11),(0x26616e,2,12),(0x133394,3,3),(0x2666a3,3,4),(0x266732,3,5),(0x26681b,3,6),(0x26668e,3,7),(0x2667ca,3,8),(0x2666f5,3,9),(0x2667f6,3,10),(0xe87aed9e,3,11),(0x2667ee,3,12),(0xe90e63a,3,13),(0x1544f862,3,15),(0xba63bfa,3,26),(0x1521924e,3,27),(0x297ad185,3,35),(0x1d08818,3,38),(0x1201f53,3,40),(0x4d4be3,3,41),(0xa2d7e3,3,43),(0x2e9a3aef,3,49),(0x13311c,4,4),(0x26659a,4,5),(0x266e34,4,6),(0x265e39,4,7),(0x2668fe,4,8),(0x266a28,4,9),(0x266c41,4,10),(0x2665e3,4,11),(0x266cf9,4,12),(0x1332e7,5,5),(0x266940,5,6),(0x2668a7,5,7),(0x266519,5,8),(0x266393,5,9),(0x2665e7,5,10),(0x266e99,5,11),(0x266c7d,5,12),(0x132d96,6,6),(0x267301,6,7),(0x2663da,6,8),(0x26642c,6,9),(0x265fcf,6,10),(0x266aef,6,11),(0x266073,6,12),(0x3a582d87,6,45),(0x5bd16c9a,6,54),(0x133111,7,7),(0x2665b7,7,8),(0x266211,7,9),(0x26667a,7,10),(0x266ffe,7,11),(0x266cd4,7,12),(0x133176,8,8),(0x2665b9,8,9),(0x2665ff,8,10),(0x266b73,8,11),(0x266ae3,8,12),(0x1333b5,9,9),(0x266a03,9,10),(0x266bd1,9,11),(0x266db9,9,12),(0x133301,10,10),(0x26633c,10,11),(0x266480,10,12),(0x13314e,11,11),(0x265fa2,11,12),(0x13304f,12,12),(0x72692c6,12,43),(0x97580b,14,43),(0x14ff3044,14,49),(0x8ed3840,14,54),(0xf23065a,16,57),(0x6f960a0,23,45),(0x3df704a,24,48),(0x765bd42,24,57),(0x16086c1c,25,45),(0x15c365b,25,46),(0x483e166,26,45),(0x151172f8,29,45),(0xd13ab5b,32,45),(0x14cef85b,33,45),(0x82f5448e,34,35),(0x48759953,34,46),(0x12afb1b4,34,48),(0x1add37d63,35,36),(0xdf2f571,35,47),(0x2cc6bf26,35,58),(0x8f250aa0,36,46),(0x833afd5,39,45),(0x13fe3c3,43,45),(0x1cc7226,43,47),(0x47eec,43,56),(0xe569c7,43,58),(0x2c3e1a6,44,45),(0x18b1d17b,44,54),(0xf427bc1,45,48),(0x38968fb4,45,56),(0x29be84c2,46,47),(0x26e8a354,46,56),(0x560cc49f,46,58),(0x1174516d,47,49),(0x6df1742,47,52),(0x2cc97f8,47,57),(0xabfc4ca,47,59),(0x228c1b5b,48,55),(0x2742a0ac,49,54),(0x3d59ad71,49,56),(0x122ad121,49,58),(0x28ed833,51,54),(0x710b56a0,51,56),(0x557bc5e,52,54),(0x11d9755d,52,56),(0x76db0a,54,55),(0x190d3888,54,59),(0x3bd808d8,56,59),(0x76846b3,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(26040,![24,5,34,0,-23,9,4,2,-14,-1,-40,27,5]),(2496,![40,-33,16,-3,5,-15,-6,-19,-13,-23,19,-18,-6]),(0x1a947,![0,39,6,-5,-26,-23,40,-37,3,-17,37,17,34]),(0x14b1b1,![27,13,-23,10,5,-18,21,29,-40,25,-2,-18,17]),(0xa3de6,![21,11,39,0,-5,-23,-5,-19,-21,0,-15,37,40]),(0x7d81e,![10,-9,20,0,-38,23,34,-40,0,36,8,-31,3]),(0x21064,![40,-36,12,0,2,-22,-3,0,2,-18,6,-14,-19]),(0x31b967d,![0,3,0,0,2,-2,0,-2,-1,0,0,2,4]),(0x3aae9,![4,-28,1,0,-20,17,4,24,9,2,2,-23,-40]),(0x989e5,![11,-5,-3,0,15,-24,-22,-21,9,-2,40,-30,-6]),(0x2e035,![34,16,15,0,-22,23,20,-37,-25,40,-6,-30,6]),(0x115f41,![13,40,-12,0,-25,-23,23,14,-4,-3,27,18,-23]),(0x2a143,![33,-14,4,0,21,-15,-40,0,-24,-24,6,19,4]),(0x5ade6,![30,24,26,0,-20,23,31,-40,-25,-11,-21,23,17]),(0xe48576,![1,-4,0,0,-2,2,2,4,0,-4,-2,1,-4]),(69042,![8,-40,5,0,-23,24,22,40,-2,-39,-20,8,-36])]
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
theorem conclusion : AffineWireTree.Solves t3435 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3435

namespace W113Vega13.C08.N3438
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3438
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3438.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0x1cf1f9393247fca78,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x900d3931520c8168,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020137020c04]⟩,⟨2,0x41cff4863a416cca,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x64eb6ebc7b38ac3e,0x1000200111100,[.raw 2 0x1fff55f 12 0x1300201390132012d020108]⟩,⟨2,0x5bb78248d25db95be,0x1000100121100,[.raw 2 0x1fdf75f 21 0x13002053b05370a2e052d021e02190218040d0f11]⟩,⟨2,0x1a02fa0df8912d8f2,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013302]⟩,⟨2,0x16b345bdcf9f274f4,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0xfa5add475ac417b0,0x1001001210001,[.raw 2 0x1f7ddfd 17 0x13802053b0a22041e021d021802100f0d]⟩,⟨2,0x7eb8b0a4f5935362,0x1101001210001,[.raw 2 0x177ddfd 8 0x138020b04012702]⟩,⟨2,0x1658c5c6676436a86,0x1101001210011,[.raw 2 0x177ddf5 10 0x138020b020106013702]⟩,⟨2,0xad40998e49f0268a,0x1101021010011,[.raw 2 0x177ddf5 8 0x131020b04013702]⟩,⟨2,0x972c8bed68de8956,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x3132daeb8b99d4c,0x1010010200111,[.raw 2 0x1df7fd5 12 0x13b01380132020108012c02]⟩,⟨2,0x1407d80f76b0f812,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,0x149460b72fd54b16,0x1001010111200,[.raw 2 0x1f7757f 6 0x13302013502]⟩,⟨2,0x13c7b59c792c2e6a6,0x110020001111,[.raw 2 0x35fff55 10 0x13b0201320131012c06]⟩,⟨2,0x3ab8c29ba669aedf0,0x110010001112,[.raw 2 0x35f7f57 21 0x13b0223381930052d012a0a240a1d0a1702143c11]⟩,⟨2,0x11676a81658abbdac,0x1010010101112,[.raw 2 0x1df7757 12 0x13b01380127020c08012d02]⟩,⟨2,0x2cd8d723b18d07b80,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020c04012e02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3438.length) := [(0x190b693226906f9c0,1,42),(0xb06efbe234ff79a54,3,14),(0x2b88bed867771dd9c,3,38),(0xf649dd28c4667b180,3,51),(0x35cf3f058a34a712c,3,58),(0x133e90efaec8838a6c,6,14),(0x50c230e97cb2815fe,6,44),(0x392a20868789cd31e,6,45),(0x732d1f67a11e3d9a,12,43),(0x968da1ff5dad9353c,12,46),(0x22e9774fac65fbaec,13,47),(0x10649fa1c43894040,13,56),(0x25d7d6713d75155d4,13,57),(0x64656829367683d58,14,35),(0xe4c533a0c9bbb839a,14,48),(0x5be9a584f6a2b06fe,14,49),(0x36e670b11cb90a874,14,54),(0x141e1e67edc3e2e334,14,59),(0x113872a387ae43b788,16,35),(0x6e5d1c6323afe11e0,16,48),(0x3f8550e8246cbf52a,16,59),(0x87283129270b6587e,17,48),(0x29f3f2d24cf59d2d6,17,54),(0xe386f69339fcd12b0,18,35),(0x29212357e510b698,19,56),(0x186bf2da633713f92,20,46),(0x1a7d5c5116eece8fc,21,49),(0x17ddf320e8fbba610,22,49),(0xa08db8e4f98e48fe,22,56),(0x1c49dfd0fb0b9bc7c,22,59),(0xcd0c92bc1ba526888,24,56),(0x1131b95be024a6782,24,57),(0x188e72b2ae91a41ac,25,25),(0x3d072bfd94481c486,25,55),(0x277223d1812b20a4,25,57),(0x35b88398bc0b12774,29,29),(0x153ea43cc2268b43a,29,45),(0x52dc5b0fdbed5ed72,30,44),(0x8bf3d300a0918cfac,31,35),(0x97526ca69e6458336,31,44),(0x672693571b0a26fbe,31,54),(0xf606f1e880a37340,32,45),(0x385a972bb6ab5f2,35,42),(0xd7fdd46fbb5dd4796,35,47),(0x7cd0382f002470ad,38,49),(0x4f0b1fa68ff86174,38,57),(0x6c9a897740c0fb50,40,46),(0x147d6174dc5b7944,40,49),(0x17a6a170f673ce64,41,49),(0x2866fa121344aae3,41,56),(0x3404aebace9eba38,42,49),(0xbcc77e1d8942b424,42,56),(0x9632b9b99b2ae36,43,43),(0x18f17dcbff5c3c609,43,47),(0x18dcc7a318f116e54,43,57),(0x11555b356e3469a6b,44,44),(0x581aad14ed7588f5d,45,46),(0x16c86a4939d134c27,45,52),(0x1c119d38e90c92470,46,47),(0x610ae279e00de7bde,46,49),(0x7bb57e299c929c3b7,46,58),(0x1013eb8f1d5ea2a93,47,47),(0x9cb5e254e8f9deaf0,47,59),(0x195294e118f5fed621,48,51),(0x1d48afb5b0cddd07d6,48,59),(0x7905dba4e0811c244,49,57),(0x5b53315b5bef6945c,52,57),(0x339498db3a7bef0d2,52,59),(0x485033c6da1e0a33f,53,54),(0x1f976895d44928dcf0,55,55),(0x78331e160c32c3942,56,58),(0xbb21741636ac4bbeb,57,57),(0x40565d17d21e52561,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3438 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3438

namespace W113Vega13.C08.N3439
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3439
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3439.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x650eb1c,0x1000200111100,[.raw 2 0x1fff55f 12 0x1300201390132012d020108]⟩,⟨2,0x1c2ca3c,0x1000100211100,[.raw 2 0x1fdfd5f 25 0x130020f3905360a320a2d14230a22021e021d0419020e1415]⟩,⟨2,0xf713408,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x7314c9a,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x4381eac,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1a38cfe,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020137020c04]⟩,⟨2,0x4c8495c,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x138020127020b04]⟩,⟨2,0x7603fde,0x1101001210011,[.raw 2 0x177ddf5 10 0x138020b020106013702]⟩,⟨2,0x11aac45,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0xa1165a,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x319836d,0x110101020011,[.raw 2 0x35ddff5 8 0x12e022404013302]⟩,⟨2,0xd370f1,0x1101021010011,[.raw 2 0x177ddf5 8 0x131020b04013702]⟩,⟨2,0x34a9b28,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013802]⟩,⟨2,0xf72989,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020c04012e02]⟩,⟨2,0xf5e374,0x110110201100,[.raw 2 0x35d7f5f 10 0x137020b040138020104]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3439.length) := [(0x43072,0,0),(0x86254,0,1),(0x8614e,0,2),(0x860c4,0,3),(0x86076,0,4),(0x8631d,0,5),(0x86067,0,6),(0x86059,0,7),(0x85f3c,0,8),(0x8642b,0,9),(0x85d40,0,10),(0x85fcb,0,11),(0x85f73,0,12),(0x42f14,1,1),(0x8626a,1,2),(0x860b6,1,3),(0x85eea,1,4),(0x85fbd,1,5),(0x85f75,1,6),(0x86105,1,7),(0x861a8,1,8),(0x862eb,1,9),(0x86186,1,10),(0x85bd5,1,11),(0x85dc7,1,12),(0x2b870fcd,1,47),(0x51cccbf,1,58),(0x43203,2,2),(0x86108,2,3),(0x85dd6,2,4),(0x86515,2,5),(0x8620b,2,6),(0x85fa7,2,7),(0x86048,2,8),(0x86471,2,9),(0x85b5c,2,10),(0x85f0f,2,11),(0x85d57,2,12),(0x43057,3,3),(0x86046,3,4),(0x86083,3,5),(0x86065,3,6),(0x86009,3,7),(0x86076,3,8),(0x86123,3,9),(0x86070,3,10),(0x86035,3,11),(0x860b5,3,12),(0x8ab0dc0,3,55),(0x97da1d4d,3,58),(0x4315b,4,4),(0x85d89,4,5),(0x85f73,4,6),(0x860c3,4,7),(0x8602a,4,8),(0x85f23,4,9),(0x86488,4,10),(0x85fe1,4,11),(0x862ff,4,12),(0x4305e,5,5),(0x85fc4,5,6),(0x85f9c,5,7),(0x86082,5,8),(0x86171,5,9),(0x85f55,5,10),(0x86092,5,11),(0x85ee6,5,12),(0x43064,6,6),(0x86456,6,7),(0x8624d,6,8),(0x85eba,6,9),(0x85e71,6,10),(0x85ff2,6,11),(0x85d10,6,12),(0xf62ca63b,6,45),(0x78dc1996,6,54),(0x42fe4,7,7),(0x85fa7,7,8),(0x85ab2,7,9),(0x860a3,7,10),(0x86542,7,11),(0x864fa,7,12),(0x430b0,8,8),(0x85eb4,8,9),(0x860ca,8,10),(0x86251,8,11),(0x8616b,8,12),(0x43350,9,9),(0x85ff3,9,10),(0x85ee0,9,11),(0x86168,9,12),(0x431b5,10,10),(0x861e3,10,11),(0x86257,10,12),(0x42f07,11,11),(0x85cac,11,12),(0x27347185,11,48),(0x42f22,12,12),(0xcec1d93,12,43),(0x75be75bd,12,46),(0x761963a9,12,49),(0x201248bf,13,57),(0x271147,14,43),(0xd653bbc,14,48),(0x99ce1b7,14,49),(0x1b6278,14,54),(0x1bda24a0,14,56),(0xed9343f,17,48),(0x1f536572,18,48),(0xcf5f41f,21,57),(0x101d7344,22,48),(0x83f6aba,23,45),(0xcb5ed38,24,48),(0x144a1f61,25,45),(0x16543e31,25,57),(0x1f75a751,26,57),(0xe04c78f,27,57),(0x72606f1,28,57),(0x22ec0f79,29,45),(0xd80bfda,29,57),(0x8cdff11,31,45),(0x1c5e08cb,31,48),(0xa36e30,31,54),(0x47313ef,32,45),(0x88e537,32,54),(0x2488c6ba,32,57),(0x5bdfb0b,33,45),(0x24081d6,33,57),(0x9d076ff7,34,46),(0x2a322f09f,35,36),(0x4daf4c19,35,56),(0x2c8937b8,36,45),(0x4fb28b03,36,46),(0x3f4d7d5,43,45),(0x11ff55b,43,47),(0x639ed5,43,57),(0x86981d,43,58),(0x157c2cd,43,59),(0x3b9021,44,45),(0x1b1d81d8,45,55),(0x1a6e0651,45,56),(0x45bf3c83,46,47),(0x1ac93a8f,46,56),(0x149911b0,47,51),(0x680216e,47,52),(0x2f2603a,47,54),(0x36aab65e,48,50),(0x3bb94502,48,55),(0x339220ab,49,56),(0x10521a3b,49,59),(0xa271f253,51,56),(0x217da383,54,58),(0x18ae5dcb,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x25daf,![17,7,39,3,-33,13,40,-15,4,13,-26,-25,-9]),(0xba681,![7,9,17,1,-2,1,-10,8,-12,-2,-31,40,18]),(74490,![22,8,14,4,6,-14,-34,-31,-11,40,13,-12,15]),(0x7ff14,![28,13,34,0,-11,-17,0,-40,-15,8,0,22,40]),(0x2de61,![15,-6,19,0,-21,8,6,-15,6,22,6,-40,-23]),(0xdbba7d,![0,1,-2,0,4,-4,-3,-1,0,-2,4,0,1]),(0x81fe86b,![2,4,1,0,0,0,1,-4,-1,3,-1,-1,3]),(0xcbce6,![4,-13,-9,0,-5,3,7,-6,8,13,22,-40,-10]),(0x23fc5,![35,-29,4,0,1,23,-17,-19,-40,-7,9,10,-6]),(0x1db6b,![17,10,-4,0,26,-17,-40,-5,-22,-3,-1,28,22]),(0x1ac7b,![15,22,13,0,-13,29,40,-38,-23,-13,-20,25,25]),(0x19a31,![34,16,40,0,-22,34,5,-33,-31,12,-36,28,5]),(0x8bdbb,![32,1,-12,0,37,-29,-24,2,-36,-13,-2,4,40]),(93339,![35,-26,25,0,-17,-18,-6,-12,1,6,22,-40,-12])]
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
theorem conclusion : AffineWireTree.Solves t3439 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3439

namespace W113Vega13.C08.N3440
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3440
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3440.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x57aece404882c9d2f60,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x59fdd0fd1f1e033dfc,0x1000200111100,[.raw 2 0x1fff55f 23 0x13002053a0f390a3205310f2d021d021b021904101413]⟩,⟨2,0x470baf9ee857c75316c,0x1000100211100,[.raw 2 0x1fdfd5f 23 0x130020f3905360a320a2d1e23021d021b041902101413]⟩,⟨2,0x3e2081ff45a0b1c59dc,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0xec315f8c3f6f0c1738,0x10110201100,[.raw 2 0x3dd7f5f 10 0x137020138020b020106]⟩,⟨2,0x3baff0d7fd8dbe8efc8,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1e5c874068f0deaca10,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x10708f4215b64119bcc,0x110110201100,[.raw 2 0x35d7f5f 10 0x137020b040138020104]⟩,⟨2,0x11fc3d791914e2c644c,0x111011002011,[.raw 2 0x3575ff5 6 0x13902013002]⟩,⟨2,0x2d3e848bafb2c130724,0x1101021010011,[.raw 2 0x177ddf5 8 0x131020b04013702]⟩,⟨2,0xdf386230cee57cd1ac,0x111211000011,[.raw 2 0x3575ff5 23 0x53a0f390a3205310f2d021d021b021904101413013002]⟩,⟨2,0x498640ab0c67ce4f774,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x138020127020b04]⟩,⟨2,0x131dce6580c6891e228,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020c04012e02]⟩,⟨2,0xb61d2cfa999493eda0,0x110101000211,[.raw 2 0x35ddff5 6 0x13502013302]⟩,⟨2,0x19bdf651f096ba3b888,0x111011001012,[.raw 2 0x3575f77 11 0x139021930012b012a1907]⟩,⟨2,0x149df0263506018cd70,0x121001011011,[.raw 2 0x377dd75 8 0x12e020304013202]⟩,⟨2,0x14874e4ec70bbc6814c,0x121011001011,[.raw 2 0x3775f75 10 0x1390201320130012e06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3440.length) := [(0x1578d4869a32423068d8,3,14),(0x8a4094c6f925cb2d4e,10,43),(0xa2210d15bf394295be8,11,16),(0x172cc2cd5da994785360,12,14),(0x7a11234a16148febb4c,12,43),(0x12ecfddf979edab88628,12,52),(0x7d51c3042857a404c8,13,13),(0x4fc0eb19faa6ebe70c,13,43),(0x789ccc52d6c429caa50,14,14),(0x4e0e88efba9cc7ae5f8,14,18),(0x1a9b1393f34e2bdca18,14,22),(0x2cb0040febb4809b2b0,14,31),(0x45f83a151ae4eec10e,14,43),(0x562eb28d71ba648537c,14,48),(0x61d6c07724818e9a3cc,14,49),(0xdc6e1d6dae104d0c8b4,14,56),(0x32d99139a4c118ad84,15,43),(0x23b57544017f42367ae0,16,35),(0xd4a15a28c4961c78904,17,45),(0x42694e7d6619c16cd00,17,58),(0xba816f9e9abc0b57150,18,48),(0x122496fa96e75cf03b04,20,49),(0x7e4f4ace5f1876c99d0,21,45),(0x5f5cf4758b8b29f380c,21,49),(0x1337b336433ab2f66184,21,58),(0x7b86a5f0c1133427154,22,48),(0xb526a7979abb3e7530,22,49),(0x613afaab7d6db0fb030,22,51),(0xb5976057c5df4fe00c0,23,35),(0x397a0a80565e12ef7a4,23,45),(0xc218cb56be213f66438,23,57),(0x2bb257e869f10160d04,23,58),(0x214a3f02b3a46b86c660,25,35),(0x1f35a93bccd4258bc888,25,45),(0x56c1d134aa353973a00,25,49),(0x235042c49e7a3fee46c,25,51),(0x10a213975af2cca7b08,26,45),(0xf546a5b69783e31222c,27,45),(0x15f47e2482c7396e1754,27,58),(0x50885bafe4513b4f06,29,43),(0x12a5b45b6749ec267644,29,57),(0x37f1d61b83ad5f591bf8,31,35),(0xeb076448d082fc16720,31,45),(0x358d7366b00778b6aa4,32,47),(0x141ddff8ff8bdf68324,32,56),(0x10f020eb8f4e3a9b2de4,33,45),(0x3cd4b967a7800332e8,35,42),(0x446a05bd83b5f570ee,38,49),(0xa649eaab522ee194aa,38,57),(0x6d4d54329748bfc356,38,58),(0x2e428ce716e9504d9,40,43),(0x66f22f57cabfca8946,42,49),(0x42cb669945ef0387b4,42,58),(0x4616b15ef3719af83,43,43),(0x9096b9846ad93d9655,43,45),(0xc332942f0fa0a9ae75,43,47),(0x6722b7548cfcf217ae,43,50),(0x1274dea70f97382cfb,43,52),(0x170fa1036ff72c86485,43,57),(0x281c6e91753b68748c6,44,49),(0x31cb6bb4d9fee3a759d4,45,56),(0x71be3e75c56fdb3d8fc,45,58),(0x1b57c472db1630f3fb30,46,47),(0x10d03b010192ec23af4e,46,49),(0xeaae4809a9a8d4aa8c2,47,52),(0x16fa09c918d4a6d1cfa0,47,54),(0x12d30f3adc713b8b8aa4,48,48),(0x491459e5ec5296383ca,49,51),(0xa15c4b2d49f2214790e,49,57),(0x27868f48fd078f473b22,51,56),(0x12c8206268cc80decc50,52,57),(0x11806af54153c2f133f0,55,55),(0x680322d2746fae9a81a,55,56),(0x1d296e88f750f34e60a0,56,56),(0x27c0ca9e7ca420fbba2,56,57)]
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
theorem conclusion : AffineWireTree.Solves t3440 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3440

namespace W113Vega13.C08.N3442
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3442
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3442.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x6d5a458469c07112d22a,0x10110201100,[.raw 2 0x3dd7f5f 14 0x1370201360131012d0223020c0a]⟩,⟨2,0x280a14342a448a4de3ce,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0x2815afcd6f1d232d5dec,0x10210101100,[.raw 2 0x3df775f 12 0x1370201360131012d020c08]⟩,⟨2,0x21da2ab6f362d901eb6,0x1101201010011,[.raw 2 0x177ddf5 12 0x1360131012d020c08013702]⟩,⟨2,0xf7a6148a3db5ce5985e,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020c04012e02]⟩,⟨2,0x1cffa3bd72960f185340,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020137020c04]⟩,⟨2,0x1f722df459bc9e37a7f4,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0xaa61db53ed5560f1d554,0x101102010001,[.raw 2 0x375fdfd 14 0x12d020139013701310223020c0a]⟩,⟨2,0x33640f20afb18d267022,0x201101010001,[.raw 2 0x3f5ddfd 10 0x12d0201380223020c06]⟩,⟨2,0xb6802d39347e6d18ba6,0x101201010001,[.raw 2 0x377ddfd 27 0x12d023239193219311930012b012819270a190a160a1414106417]⟩,⟨2,0x4687e9da3d357e79eca2,0x100100121100,[.raw 2 0x37df75f 14 0x1380130012d0223080131020a04]⟩,⟨2,0x955c3a31155212cb7290,0x110101001210,[.raw 2 0x35ddf77 11 0x139021933012b012a1907]⟩,⟨2,0x97b067871ffe16ce43a,0x121001011011,[.raw 2 0x377dd75 8 0x12e020304013202]⟩,⟨2,0x9aa04987cc199e38b9a,0x110101021100,[.raw 2 0x35ddf5f 13 0x1939012b012619070131022204]⟩,⟨2,0x27450cd3aaf6751dbf06,0x110100120100,[.raw 2 0x35df7df 18 0x13801320130012e012d02230c0131020304]⟩,⟨2,0x87bebd45ba32026a8a78,0x1000100111200,[.raw 2 0x1fdf57f 33 0x130023239323832371e3332311e2e4b2d012b01d223021f221b0a162a0e01be1b]⟩,⟨2,0x32c90e698e898a94fa78,0x1000100121100,[.raw 2 0x1fdf75f 29 0x130021938193705331e2e192c012b0a23021f041b0a19060e100d4119]⟩,⟨2,0x5ed4a2af544ea78deca6,0x110120001110,[.raw 2 0x35dff57 14 0x1380201370131012d0223020c0a]⟩,⟨2,0x325499f1c33a8d261928,0x111011020011,[.raw 2 0x3575ff5 29 0x1938193705331e2e192c012b0a23021f041b0a19060e100d4119013002]⟩,⟨2,0x23fab8014f4827412da,0x101101021001,[.raw 2 0x375df7d 18 0x12d0203040138013201310130012e02230c]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3442.length) := [(0x6ad998606dae76e4391c,11,43),(0xfcbc49c50f90027086d0,13,49),(0x13df177678d03780b70a8,14,16),(0x6eaf81f103d1cf8c9c14,14,18),(0x9c83e919067b761ee1d0,14,22),(0x2af6b8e44bd6c5be200c,14,31),(0x14aa01575d3d061f3dd2,14,43),(0x4a977d8933d6d7934c0,14,47),(0x55ccbb23b7ac0168388,15,43),(0x95bb837b06eef2b8226,15,47),(0x13d0306becd0db10e46b4,16,35),(0x47f9a9db4430b4b26ca,16,43),(0x23e69db0648a6d7c277fa,16,47),(0x183c21b9a30a6eac83980,16,56),(0x4449ee34621f5de6cb40,17,18),(0x91a80a81f16f534b314,17,47),(0xcca35f79731a3beae072,17,48),(0x3fda0b593a86ea62a2da,17,54),(0x9ea98402ee5e96620b8,18,43),(0x4f6d4d45e7474875d9c6,18,51),(0xe3ec6c2c774d17d544,18,57),(0x2ad98eb9bdf059114d48,19,35),(0x8e6f0717568490f46564,19,48),(0x19d2e1a6315fc7b9692cc,20,55),(0xc871f67c8f69bb09968,21,29),(0x8f8a5ae2836224809420,21,45),(0xccd2f03ffdc5274d430,22,22),(0x9c5e58caff683d0f532,22,43),(0x1971465e422185dd66896,22,51),(0x3a86ea1951430db9c83a0,23,35),(0xe247566a6181909f24ba,23,45),(0x148437f1ebff7bed56ec,24,35),(0x68453225443344578922,24,54),(0x228ed3edc85a8acbc24c,25,25),(0xadddb5eb97df2f299f4,25,29),(0x25e023c75b1e10659f2b0,26,35),(0xafdefebce42b7530aac8,26,48),(0x1412e09100fbd3e99e000,28,57),(0x105052f8bd0298899902e,29,49),(0xdf2576b8adb70bff41ec,30,48),(0x3f5dd6375705a8bf68898,31,35),(0x9069585b4ea2b043c5c,31,54),(0xfad6ed774e0b9b84271e,31,56),(0x1cb4978a262adc686db4,32,48),(0x31f9dbfe4668fbcd730e,32,54),(0xfcda80c52545812f63f4,32,56),(0x133b7c78748db31fec1c2,33,57),(0x65b6d7878d7134fdde06,35,41),(0x3af96552777a557f7168,35,42),(0x1ecbc891dd01a57d38b8,38,48),(0x2e23069a36142c5273bd,38,57),(0x1e930a09909d53d5da8,40,40),(0x390d9bf8d8cf34cb2c9,40,43),(0x21d383857ec598a6b7df,40,49),(0x1e59b50c522fc2b7a2e1,40,52),(0x3316036c43a74e8fe9cb,40,55),(0x5e6304b4bb54e1cd3ef,40,56),(0x3a7edda4cea60fd89f0e,40,57),(0x5d45e70590a034abcd0,41,50),(0x4c8dc15907466e8f1eb,41,55),(0xc36fa4af77cca95e76b,41,57),(0x272c7c1d9d968173cba,42,45),(0x1f01af241c5f67fca00e,42,55),(0x59e74bd11c44ff74db9b,42,57),(0xc6fd7ee8f77f7e570a9,43,45),(0x54e3c700d447cb144889,43,48),(0x38709d380afd2177d1b4,43,54),(0x1d3e9631d418ed826f65,43,55),(0x23354d0b1b01b4a8f99f,43,56),(0x1405af2f1870188218c16,46,49),(0xa33c4df109453873e231,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3442 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3442

namespace W113Vega13.C08.N3444
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3444
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3444.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x4c5a4bdb537f7ca154,0x100101211000,[.raw 2 0x37ddd7f 21 0x13a021934022b022a64220a1614150a140a0e7d11]⟩,⟨2,0xbef25672bddc21a6,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,0x2d117395244ec3482c,0x100101121000,[.raw 2 0x37dd77f 11 0x13a021934012b012a1907]⟩,⟨2,0x291195151ae147afbe,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x75fdf2126d8bb9b92,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x20ef0747a2fe953896,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020137020c04]⟩,⟨2,0x15aeaecef0a3dd2b58,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x4992a6ee9a492bfb7e,0x1000100121100,[.raw 2 0x1fdf75f 29 0x130021938193705331e2e192c012b0a23021f041b0a19060e100d4119]⟩,⟨2,0xc1391dfe18d4fbc8,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x139020138020604]⟩,⟨2,0xf3b71f261e03416a6,0x20110101100,[.raw 2 0x3fd775f 8 0x13702012e020c04]⟩,⟨2,0x55d784d340d742b24,0x10210101100,[.raw 2 0x3df775f 10 0x13702012d020c020106]⟩,⟨2,0x577fbdb8c9d22206c,0x10120101100,[.raw 2 0x3ddf75f 8 0x137020131020b04]⟩,⟨2,0xabbb207044f3ee1c6,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13702012d0223020c020108]⟩,⟨2,0x5444f89da90f5bcd8,0x110120001110,[.raw 2 0x35dff57 8 0x138020139020604]⟩,⟨2,0x3ba66121c6efaeaae,0x110101000211,[.raw 2 0x35ddff5 6 0x13502013302]⟩,⟨2,0x71f3ade09cb291b52,0x1020110101100,[.raw 2 0x1fd775f 8 0x137020c04012e02]⟩,⟨2,0x20eeb2d9bc206872c,0x1010010121110,[.raw 2 0x1df7757 10 0x1340224022306012d02]⟩,⟨2,0x20b5eda4d6c8d784e6,0x1001010121100,[.raw 2 0x1f7775f 8 0x13302012e022404]⟩,⟨2,0xda73c5b0b1a1c662a,0x1001010110002,[.raw 2 0x1f775ff 8 0x139020135020304]⟩,⟨2,0xe055ed19b55b7b702,0x1001010111002,[.raw 2 0x1f7757f 8 0x139020304013502]⟩,⟨2,0xba431db3a08433312,0x1011010020111,[.raw 2 0x1d77fd5 11 0x1934012b012a1907013a02]⟩,⟨2,0x581434e535f8b90a0,0x101101020001,[.raw 2 0x375dffd 10 0x12d0201340224022306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3444.length) := [(0x54ce0bff9c8db252d4,3,13),(0x182d88d85d1d71c8360,3,15),(0x54ca0f58a44b71faf4,3,16),(0x589ad715a0fadd270c,3,18),(0xb31cad7e87c6e101b4,3,19),(0x5ca76a9ad4bd1fc854,3,24),(0x1d71bdb9dfd142eac,3,26),(0x2e41b457228ba011e8,3,43),(0x111ea8123bf9c40134,11,43),(0xba23c7e450f5795808,12,13),(0x6c004e26432d748f28,12,14),(0x20e1eb5f88c48496d6,12,43),(0xe0356938a83ad6c0a,13,47),(0x1f540481d389beae28,14,14),(0x184d855fc2bbe5ebb0,14,31),(0x234487ef21358f236,14,43),(0x96ef8f5ce2cff91a58,14,47),(0x1a9dcb112fc201411e,14,48),(0xcf83ab279a46bd108,14,56),(0x9fca230fbb67652808,16,35),(0x6c9a2250e8b16e27f6,16,58),(0xd8fc85206ddb34377a,17,48),(0x5640c57fc0586db1a0,17,49),(0x3c744b4c254e2104e,18,43),(0x306dd9294713bdae7a,19,49),(0x7b8fdfe6cf90482d44,20,22),(0x276b2f4ca64602aa94,20,25),(0x17c6692e0f8df176f8,20,35),(0x78a5c422ebda7224a2,21,45),(0x50c800f648ba6dc00,22,24),(0x85e672660a3230f78,22,43),(0x1fdcb0609a24f1c3b0,22,45),(0x37c8183f7d941dff60,22,49),(0x8ea2f8bcd6bdd29788,22,56),(0x8dbedd07e136424f2,22,57),(0x1179d29d34c68fdee38,23,35),(0x317f24991bc988bdd4,23,45),(0x6ec5f1754de6387c8,25,25),(0x9069ff6f0a8d3dcc4,25,49),(0x14969ebdf9333983a0,28,45),(0x286e0a0935af04278c,28,49),(0x4c3dbaea6fe292b34c,29,29),(0x300e0c9be442ca95d8,29,49),(0x66913d2fd091565d12,31,45),(0x8c8396cc273a05ac38,31,56),(0x3afb0b05b873f2a61c,32,36),(0x43ee432e40a2d3159a,32,48),(0x868b0b7579f52925a,32,56),(0x38292ab6904e069ffc,33,48),(0x52346e12ad8190ab6,35,43),(0xa6d5c5bb4b17a340c,38,49),(0xc62017244c73e4106,40,46),(0x38500091c6ce9a7e0,40,56),(0xb9c155a2285e4f8e5,40,58),(0x19921ca5fc83ed2392,42,48),(0x70091fb29c410af5e,42,49),(0x9e989bdf886bd3cf6,42,55),(0x1316857b72dc0eef,43,43),(0x15cf29bf803d88be5,43,46),(0x9c2c9497c898ad8f8,43,48),(0xa73a3cbc839288612,43,57),(0x1c12d60e38a13b0426d,44,45),(0x1fd02b344edd5c9484,44,49),(0x24e644670b7df64183,47,47),(0x22efad3bc2a90db61d8,47,56),(0x8102b1e8ca0e9f3cf5,48,54),(0x57c0a0b4d64ef63d8e,49,57),(0xfa6836bd29083b58b1,50,55),(0x43ed6cbc74e0b5dd62,55,55),(0x406b739dc436e06ead,58,58)]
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
theorem conclusion : AffineWireTree.Solves t3444 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3444

namespace W113Vega13.C08.N3445
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3445
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3445.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x361e6425223b49de2,0x100101111200,[.raw 2 0x37dd57f 14 0x1380130012d022302060a013a02]⟩,⟨2,0x260f6df4f7787d65c,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013a02]⟩,⟨2,0x8182b9675daca1068,0x100100111200,[.raw 2 0x37df57f 14 0x1380130012d022308013a020604]⟩,⟨2,0x3b4fbd13844c6be2a,0x100100121100,[.raw 2 0x37df75f 14 0x1380130012d0223080131020a04]⟩,⟨2,0x1f56d850da08589a0,0x1000100111200,[.raw 2 0x1fdf57f 14 0x13002013a0138012d022302060a]⟩,⟨2,0x13805ef432f59c8e,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013702]⟩,⟨2,0x341c2b84c9832851c,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013702]⟩,⟨2,0x10a90dd13cbd40998,0x1001020110001,[.raw 2 0x1f7f5fd 8 0x139020138020604]⟩,⟨2,0xaf31328f32a1edbc,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013702]⟩,⟨2,0x2ca694ea01c2cb4d6,0x1001010110002,[.raw 2 0x1f775ff 8 0x139020135020304]⟩,⟨2,0x485da37e87b7d3f84,0x1001010111002,[.raw 2 0x1f7757f 8 0x139020304013502]⟩,⟨2,0x728ca7dcdf1dbe14,0x1001021110001,[.raw 2 0x1f7d5fd 8 0x139020604013802]⟩,⟨2,0x53c187325abddc4c2,0x10210101100,[.raw 2 0x3df775f 10 0x13702012d020c020106]⟩,⟨2,0xcf75f6e64cdd4f66,0x10120101100,[.raw 2 0x3ddf75f 8 0x137020131020b04]⟩,⟨2,0x271f6fc0aa7d59342,0x10110201100,[.raw 2 0x3dd7f5f 12 0x13702012d0223020c020108]⟩,⟨2,0x1b2f063dcba033f30,0x1010010200111,[.raw 2 0x1df7fd5 10 0x13a0224022306012c02]⟩,⟨2,0x54f1f36dbee823d5e,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x1145eb47098452fce,0x101101010002,[.raw 2 0x375ddff 12 0x12d02013a02240223020308]⟩,⟨2,0x465d8a35157b5298,0x110101021110,[.raw 2 0x35ddf57 12 0x1380130012e020608013902]⟩,⟨2,0x33e743ce928af7d5e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13a02012c02]⟩,⟨2,0x22c12ab169c0b1c,0x1010210100100,[.raw 2 0x1df77df 10 0x13202012d0203020106]⟩,⟨2,0x26288b8fc930f97e4,0x1010010101112,[.raw 2 0x1df7757 12 0x13a02240223020308012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3445.length) := [(0x24f1f14d5856466820,3,13),(0x1ebfb0b76e1f68189c,3,15),(0x14da38d1da5d5b1734,3,18),(0x285a54ab3e0b39c0f8,3,26),(0x5c092e96495277b30,3,27),(0x946ca9a589743b62,3,38),(0x10e8025779fefc480,3,40),(0x1276b619882c21d48,3,41),(0x15885a39a9890c4c4,3,43),(0x1b888bec18b0301e0,14,14),(0x829b8b39245f6da18,14,45),(0xc6bf0b00d740743a2,14,53),(0x14c8653872d84bed6a,14,56),(0x3f24358ed29854578,17,45),(0x41cd7f9b97c2a5652,17,47),(0x17af47e6a49c74fe7e,17,48),(0x4c111f4db0624601e,17,49),(0x73b3c113fb6fdffcc,18,45),(0x12d27bdd780a710fbe,18,49),(0xe7d098feed81f4208,19,48),(0xa4a9827655ebe6ec,20,25),(0xbfa58b6f1903fb528,20,49),(0x5453a61498f57db9a,20,54),(0x1ec9e64d7870bd40c,21,49),(0x4b3e947ba335a7ae0,23,35),(0x207371e719ccedb0c0,24,35),(0x23c371ebd969cbdc4,25,25),(0xb855e21ef3ee7fc28,25,35),(0x629de12dec361757a,25,44),(0x54a107208b15e7456,25,55),(0x1e4a1e7daa5ed6fe4,26,48),(0x4c3e764d21b0b6ca4,29,29),(0xf4e9eaba276ce7d52,29,45),(0x33025841df4e20c2c,29,48),(0x4e11695d4230e90d2,31,56),(0x45624288d060d0324,32,45),(0xb30a756463b1e5450,32,47),(0xbcc077f28dc3eed84,32,56),(0x19cd2ad1a699ef95fc,35,47),(0x1ad02beeb81ee56e66,35,49),(0x159a1fc0eac3c2eaaa,37,49),(0x2c46a31664f86d63,38,45),(0x15088e95ce06ce796,41,48),(0x7af750d0897f9bac,42,48),(0x14dd7d1f9621a24f9,42,49),(0x88e458d7c2f6019,43,43),(0x155412c09a8baf390,43,46),(0x3805142ca5330764c,43,47),(0xbd6ba1467095cf7b,43,48),(0xac056f65732b0fd0,43,52),(0x2048114f9062f45b3,43,56),(0x18f1e38a6bcc665ca,43,57),(0x1125ecf2c324b3841f,44,44),(0x1579582c41babd3995,44,47),(0xe3fd5731a2fad347f,44,49),(0x1867867ef2fabf5a05,44,55),(0x2f70dc119e219509f,45,45),(0x68e266ec3247175d5,46,48),(0xac2a802b54ca11b6,46,49),(0xe4e1be5532a85e2c1,47,47),(0x1cd4c3e5c322dff1d0,47,49),(0x5ec90af399b4fb9da1,47,56),(0x8fc186c44a41dc87f,48,52),(0x27623f99e45f07c564,48,54),(0x27a502f67f350b6ee8,49,54),(0x107f3c77dc7fac5bb2,52,54),(0xc39fc1a3ce158546f,54,55),(0x11b7e0b2e6ebfec78c,54,56),(0x3ced2b474f39af5cce,55,55),(0x8bd1bf9a56f0f3b2f,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3445 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3445

namespace W113Vega13.C08.N3447
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3447
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3447.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,79463,0x111011020011,[.raw 2 0x3575ff5 8 0x12e020704013002]⟩,⟨2,0x2e344,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x41b5a,0x111001020011,[.raw 2 0x357dff5 25 0x12e020f340f320f30052f012b081e10180210020e140b3715]⟩,⟨2,0x41db8,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x1ac92,0x1000200111100,[.raw 2 0x1fff55f 10 0x1300201330209020706]⟩,⟨2,1086,0x111211000011,[.raw 2 0x3575ff5 10 0x1330209020706013002]⟩,⟨2,7212,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,61577,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040132020104]⟩,⟨2,12798,0x1001210111100,[.raw 2 0x1f7755f 26 0x12a01290128032614210a1f1e1a66180a140a13029815013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3447.length) := [(779,0,0),(2958,0,1),(1863,0,2),(2456,0,3),(1915,0,4),(2703,0,5),(2401,0,6),(3064,0,7),(2677,0,8),(2584,0,9),(2662,0,10),(2429,0,11),(1227,0,12),(615,1,1),(3325,1,2),(2226,1,3),(2283,1,4),(2148,1,5),(2381,1,6),(1384,1,7),(2078,1,8),(1344,1,9),(1658,1,10),(2559,1,11),(3715,1,12),(325,2,2),(2201,2,3),(2846,2,4),(2118,2,5),(2011,2,6),(2869,2,7),(2009,2,8),(3411,2,9),(3431,2,10),(1926,2,11),(1348,2,12),(1132,3,3),(2394,3,4),(2244,3,5),(2322,3,6),(2278,3,7),(2283,3,8),(2270,3,9),(2296,3,10),(2309,3,11),(2256,3,12),(0x2a4ee,3,13),(0x25e27,3,17),(0x3468f,3,22),(0x127c97,3,24),(0x1521fd,3,33),(67115,3,43),(0x3be5b,3,46),(0x1e7609,3,48),(0x3ae3d1,3,49),(869,4,4),(2706,4,5),(2600,4,6),(2317,4,7),(2650,4,8),(2070,4,9),(2077,4,10),(2518,4,11),(2082,4,12),(983,5,5),(1931,5,6),(2184,5,7),(2022,5,8),(2104,5,9),(2406,5,10),(2312,5,11),(2534,5,12),(1010,6,6),(1907,6,7),(1973,6,8),(2676,6,9),(2556,6,10),(1959,6,11),(2987,6,12),(1096,7,7),(2216,7,8),(1024,7,9),(2014,7,10),(3097,7,11),(2601,7,12),(0x15a90c,7,52),(1038,8,8),(2145,8,9),(2449,8,10),(2363,8,11),(2579,8,12),(627,9,9),(1918,9,10),(2907,9,11),(3797,9,12),(0x2557e3,9,14),(39780,9,38),(0x1f7a15,9,45),(0xdf0da,9,52),(621,10,10),(2221,10,11),(2895,10,12),(865,11,11),(1604,11,12),(0x191ca7,11,51),(0x4a96f,11,52),(549,12,12),(0xa57f36,12,35),(31518,14,20),(3545,14,40),(55104,14,43),(0x27e33,14,44),(0x4a045,14,48),(0x29d9b,14,49),(31330,14,50),(0x5005c,14,51),(0x7010b,14,52),(0x4a32b,15,35),(50058,16,32),(9779,16,43),(48256,17,35),(0x101d0b,20,45),(30241,22,35),(63813,22,52),(0x1a7ce,24,32),(0xde022,24,35),(43023,24,43),(0x65e84,24,45),(0xb7fdb,24,51),(0xe42d1,26,35),(0x190d9,27,35),(0x10b353,28,35),(0x165727,29,35),(0x29e89,31,34),(56427,31,35),(0x2ae5a,31,37),(325,31,40),(0x611e6,31,44),(0xd4ab3,31,51),(0x33507,32,34),(51275,32,44),(0x23159,32,51),(0x9afcb,34,45),(0x28a0b1,34,52),(2219,35,38),(26658,35,43),(0x271548,35,46),(2709,38,49),(5071,38,51),(22368,38,52),(45084,40,45),(29168,40,46),(14323,40,52),(57275,43,44),(0x1ddc0,43,45),(86203,43,51),(6109,43,52),(0x12155a,44,45),(0x20ea7,45,46),(0x2419a5,45,48),(0x1fd400,45,49),(0x3e39a,46,50),(0x55c6ea,46,51),(0x1270ab,46,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(533,![13,-5,40,0,-21,2,16,-18,2,-19,-36,8,13]),(271,![13,-5,1,0,8,-17,-22,-40,-17,10,17,-2,37]),(2097,![24,-37,25,0,1,-6,-6,-17,-6,-40,-8,18,32]),(482,![10,-5,-27,0,8,3,-25,40,3,-40,13,30,-38]),(364,![9,-17,22,0,-21,11,2,23,11,-34,3,35,-40]),(78339,![2,0,-4,0,3,-2,-1,2,-2,-4,2,0,0]),(516,![3,6,5,0,-16,13,13,25,13,40,0,-40,-37]),(743,![1,-16,40,0,-13,9,15,-13,9,0,-32,-6,18]),(2190,![14,4,-10,0,29,-17,-20,-7,-17,29,-14,-40,38])]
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
theorem conclusion : AffineWireTree.Solves t3447 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3447

namespace W113Vega13.C08.N3450
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3450
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3450.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,82698,0x111011020011,[.raw 2 0x3575ff5 8 0x12e020704013002]⟩,⟨2,0x3e0d2,0x1101001010021,[.raw 2 0x177ddfd 6 0x13602012702]⟩,⟨2,0x1db14,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x4334b,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,0x18a0d,0x1000200111100,[.raw 2 0x1fff55f 10 0x1300201330209020706]⟩,⟨2,55187,0x101201011001,[.raw 2 0x377dd7d 12 0x12d02030401360132012706]⟩,⟨2,24888,0x111211000011,[.raw 2 0x3575ff5 10 0x1330209020706013002]⟩,⟨2,45055,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,40236,0x1001011021011,[.raw 2 0x1f75f75 27 0x13102030405363c352d3414321430012b0a1e1018020f1e0b4115]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3450.length) := [(653,0,0),(2826,0,1),(3135,0,2),(2871,0,3),(1745,0,4),(3860,0,5),(4179,0,6),(2980,0,7),(3883,0,8),(2697,0,9),(2520,0,10),(3836,0,11),(2086,0,12),(1420,1,1),(2827,1,2),(2877,1,3),(2545,1,4),(2910,1,5),(2725,1,6),(2668,1,7),(2885,1,8),(3201,1,9),(3018,1,10),(2648,1,11),(2968,1,12),(1388,2,2),(2849,2,3),(3136,2,4),(2565,2,5),(2424,2,6),(2761,2,7),(2502,2,8),(2990,2,9),(2949,2,10),(2543,2,11),(3163,2,12),(1411,3,3),(2889,3,4),(2801,3,5),(2834,3,6),(2796,3,7),(2820,3,8),(2801,3,9),(2811,3,10),(2811,3,11),(2782,3,12),(0x104ec3,3,15),(0x60227,3,19),(5127,3,20),(0x149fdd,3,27),(0xdc3cb,3,28),(58395,3,29),(0x90036,3,32),(0x4f3e7,3,33),(0x50ed2,3,39),(0x17b821,3,50),(0x450673,3,52),(1307,4,4),(3388,4,5),(3434,4,6),(2990,4,7),(3388,4,8),(1861,4,9),(2406,4,10),(3954,4,11),(2538,4,12),(1115,5,5),(2128,5,6),(2863,5,7),(2238,5,8),(3223,5,9),(3110,5,10),(1954,5,11),(3223,5,12),(972,6,6),(2615,6,7),(2153,6,8),(3342,6,9),(3267,6,10),(1771,6,11),(3535,6,12),(0x6723c,6,14),(0x4ab0e,6,22),(0x1ce49a,6,24),(0x130c02,6,52),(0x69062,6,54),(1501,7,7),(2868,7,8),(2407,7,9),(2758,7,10),(3194,7,11),(2494,7,12),(0x5f899,7,51),(1131,8,8),(3246,8,9),(3123,8,10),(1979,8,11),(3258,8,12),(2036,9,9),(3157,9,10),(2305,9,11),(2467,9,12),(0x4a8d13,9,49),(1384,10,10),(2874,10,11),(2496,10,12),(1370,11,11),(3248,11,12),(0x293fde,11,35),(1295,12,12),(0x27cbb,14,24),(23219,14,25),(34008,14,30),(1904,14,31),(0x36730,14,35),(54014,14,43),(77101,14,47),(0x25a33,14,51),(28856,19,35),(73896,21,24),(0x365b5,21,45),(0x5c514,22,49),(61284,24,43),(0x151139,24,51),(98275,26,45),(0x298c9,26,50),(0xf8649,27,51),(0xab11a,28,35),(0xa4905,29,35),(0x541c5,29,45),(0x28058,30,35),(1552,31,40),(0x90b63,31,51),(59049,32,35),(0x42774,32,45),(0x112e8d,33,35),(0x38a27,33,45),(4235,35,41),(0x1a605,35,42),(0xdd165,35,51),(0x1a1030,35,53),(36459,38,49),(7796,38,51),(0x1207bd,39,45),(0x42418,39,49),(2356,40,43),(48730,40,49),(55316,40,53),(12188,43,45),(81368,43,47),(0x186a0,43,54),(0x96151,44,45),(0xb5050,45,45),(0x28b23,45,46),(0x58a54,45,48),(0x1646b7,45,52),(0xf1b54,46,49),(0x4b4ba,46,51),(2517,47,53),(0xd6b07,49,51),(0x31b10,49,52),(0x2c16b4,50,52),(0xa4b1a,50,53),(0x418e03,51,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1c658,![1,0,4,0,-1,0,1,-2,0,-1,-2,0,0]),(633,![35,-18,-2,0,6,-9,-40,-33,-9,-3,17,-12,23]),(2524,![6,1,-19,0,-1,7,-1,40,7,-7,1,0,-26]),(0x1a903,![1,1,0,0,-2,0,1,0,0,4,1,-2,-1]),(430,![5,9,-1,0,-22,4,5,-1,4,40,13,-17,-8]),(711,![40,-2,-13,0,28,-27,-31,9,-27,9,10,-25,17]),(203,![12,-4,-1,0,26,-24,-36,38,-24,-28,-1,40,-17]),(64934,![4,-2,3,0,0,0,-1,-2,0,-2,-2,-1,1]),(34390,![4,2,-2,0,-2,0,1,4,0,2,0,-2,-3])]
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
theorem conclusion : AffineWireTree.Solves t3450 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3450

namespace W113Vega13.C08.N3451
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3451
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3451.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,15566,0x1101201010011,[.raw 2 0x177ddf5 10 0x12d020c020106013602]⟩,⟨2,0x212fd,0x1121001010011,[.raw 2 0x177ddf5 8 0x12e020c04013602]⟩,⟨2,0x23f03,0x111011020011,[.raw 2 0x3575ff5 8 0x12e020704013002]⟩,⟨2,48527,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x50018,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,67357,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020136020c04]⟩,⟨2,0x19016,0x110101001012,[.raw 2 0x35ddf77 23 0x1330203040d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,49094,0x1101001210011,[.raw 2 0x177ddf5 12 0x12d0223020c020108013602]⟩,⟨2,78196,0x101201010001,[.raw 2 0x377ddfd 25 0x12d020535053205310530052f0527021f0216041402101415]⟩,⟨2,1182,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040132020104]⟩,⟨2,26816,0x101101020001,[.raw 2 0x375dffd 25 0x12d0205360f35053105300a23041802140210020e0a030a15]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3451.length) := [(19803,0,0),(39583,0,1),(39679,0,2),(39623,0,3),(39660,0,4),(39598,0,5),(39597,0,6),(39555,0,7),(39647,0,8),(39402,0,9),(39491,0,10),(39732,0,11),(39693,0,12),(19792,1,1),(39606,1,2),(39531,1,3),(39603,1,4),(39640,1,5),(39600,1,6),(39606,1,7),(39569,1,8),(39617,1,9),(39586,1,10),(39665,1,11),(39740,1,12),(0x212889,1,51),(19950,2,2),(39522,2,3),(39957,2,4),(39520,2,5),(39508,2,6),(39314,2,7),(39443,2,8),(39013,2,9),(39092,2,10),(40067,2,11),(40298,2,12),(19851,3,3),(39723,3,4),(39614,3,5),(39579,3,6),(39567,3,7),(39672,3,8),(39574,3,9),(39585,3,10),(39573,3,11),(39572,3,12),(0x8c4fd,3,13),(22739,3,16),(0x68358,3,17),(0x9b52f,3,18),(0x28996,3,19),(0xcc02b,3,20),(0x534eb,3,26),(0xe3fe9,3,33),(47279,3,41),(0xe8190,3,48),(20082,4,4),(39486,4,5),(39443,4,6),(39154,4,7),(39524,4,8),(38759,4,9),(38946,4,10),(40006,4,11),(40012,4,12),(19801,5,5),(39640,5,6),(39735,5,7),(39610,5,8),(39886,5,9),(39828,5,10),(39423,5,11),(39392,5,12),(19832,6,6),(39748,6,7),(39639,6,8),(39773,6,9),(39788,6,10),(39555,6,11),(39516,6,12),(0x127674,6,52),(19978,7,7),(39728,7,8),(40297,7,9),(40132,7,10),(0x29209,7,11),(39172,7,12),(0x58ccd,7,44),(39047,7,49),(0x271105,7,51),(0x295132,7,54),(19809,8,8),(39853,8,9),(39821,8,10),(39424,8,11),(39377,8,12),(20488,9,9),(40695,9,10),(38710,9,11),(38443,9,12),(0x8339a4,9,49),(20226,10,10),(38965,10,11),(38828,10,12),(20124,11,11),(40379,11,12),(0x134860,11,44),(0x11cb03,11,49),(0xd1a20,11,51),(0x1ec13a,11,53),(0xe5ef7,11,54),(20233,12,12),(0x1fa236,12,45),(0x6ad03,13,35),(0x102e47,13,49),(0x29080,14,16),(45343,14,17),(1051,14,19),(0x2fd41,14,22),(86936,14,26),(46076,14,33),(0x132cb8,14,35),(2038,14,42),(4655,14,43),(0x11d58c,14,48),(0x49428,14,51),(4115,14,52),(0x44b28,14,53),(0x2c072,16,53),(0x2991d,17,35),(0xc1618,17,45),(0x2160d,18,53),(0x23550,19,45),(0x84264,20,35),(0x64803,20,45),(0x5921d,21,45),(68783,22,45),(0x2b93f,24,48),(0x872d6,24,51),(62984,25,53),(0x1319b2,26,35),(0x1d76d,26,45),(0x50ce4,26,47),(97746,27,51),(0x36749,28,35),(61684,29,45),(0x6f394,30,51),(7851,31,40),(0x82746,33,35),(0x2e575,33,45),(20622,35,38),(0x1ddf0,35,41),(0x4d507,35,46),(0x364bc5,35,48),(0x76038,35,49),(68665,37,53),(75196,40,53),(95629,43,45),(0x3fd59,44,44),(0xea8ac,44,54),(0x191ac3,46,51),(0x4d9b5,47,52),(0x9f456,47,53),(0x15f385,48,48),(0x75df2,51,53),(3074,54,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(76674,![1,-2,-4,0,2,-1,-4,4,-1,-1,2,3,1]),(62513,![0,2,0,0,-1,1,2,4,1,-3,-2,1,-3]),(970,![5,2,20,0,21,-8,-5,-18,-8,-40,-30,26,32])]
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
theorem conclusion : AffineWireTree.Solves t3451 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3451

namespace W113Vega13.C08.N3452
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3452
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3452.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x3f02f,0x1000200111100,[.raw 2 0x1fff55f 12 0x1300201350133012e020708]⟩,⟨2,0x48ec2,0x1000100121100,[.raw 2 0x1fdf75f 8 0x13002012e020704]⟩,⟨2,11554,0x121001010011,[.raw 2 0x377ddf5 8 0x12e020132020304]⟩,⟨2,91176,0x111001020011,[.raw 2 0x357dff5 8 0x12e020130020704]⟩,⟨2,0x2ac65,0x110201010001,[.raw 2 0x35fddfd 13 0x1933012b012619070135020104]⟩,⟨2,53663,0x1001010110102,[.raw 2 0x1f775df 23 0xd2b072a012602ac230a1a78183c0e02c50f0133020304]⟩,⟨2,18315,0x1001210110100,[.raw 2 0x1f775df 33 0x3234143246311930052d012b0a1e021914180210020f020e1e0b4b1b0133020304]⟩,⟨2,3992,0x1000110121100,[.raw 2 0x1fd775f 8 0x130020704012e02]⟩,⟨2,85618,0x1002011010011,[.raw 2 0x1ff5df5 8 0x131020134020304]⟩,⟨2,3691,0x1002011011011,[.raw 2 0x1ff5d75 8 0x131020304013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3452.length) := [(4224,0,0),(10959,0,1),(10236,0,2),(9368,0,3),(8105,0,4),(9560,0,5),(9416,0,6),(9069,0,7),(9506,0,8),(9621,0,9),(9736,0,10),(9939,0,11),(9490,0,12),(4384,1,1),(9115,1,2),(9154,1,3),(11060,1,4),(9266,1,5),(9201,1,6),(9390,1,7),(9244,1,8),(8940,1,9),(9081,1,10),(9144,1,11),(8857,1,12),(4468,2,2),(9407,2,3),(10545,2,4),(9071,2,5),(9348,2,6),(9121,2,7),(9151,2,8),(9561,2,9),(9496,2,10),(9489,2,11),(9854,2,12),(0x273fc7,2,35),(0x3959fc,2,53),(4800,3,3),(9596,3,4),(9614,3,5),(9588,3,6),(9609,3,7),(9599,3,8),(9576,3,9),(9581,3,10),(9586,3,11),(9608,3,12),(0x17e241,3,15),(0x60f35,3,17),(97175,3,23),(0x97825,3,26),(2805,3,31),(0xbfff5,3,33),(0x1eed4,3,38),(35133,3,43),(0x362e5,3,44),(0x3f4020,3,46),(0x2e29f7,3,49),(3664,4,4),(9792,4,5),(9723,4,6),(9606,4,7),(9834,4,8),(9738,4,9),(9739,4,10),(9651,4,11),(9241,4,12),(4654,5,5),(9504,5,6),(9326,5,7),(9347,5,8),(9791,5,9),(9663,5,10),(9589,5,11),(10118,5,12),(4768,6,6),(9565,6,7),(9486,6,8),(9591,6,9),(9554,6,10),(9605,6,11),(9824,6,12),(0x82d6d,6,52),(0x247d8d,7,7),(9310,7,8),(10238,7,9),(10013,7,10),(9754,7,11),(10403,7,12),(20119,7,40),(23966,7,43),(0x97780,7,46),(4673,8,8),(9817,8,9),(9635,8,10),(9573,8,11),(10140,8,12),(4432,9,9),(9195,9,10),(9622,9,11),(8987,9,12),(4621,10,10),(9319,10,11),(9270,10,12),(4401,11,11),(9263,11,12),(0x6f967,11,14),(97464,11,32),(0x1de447,11,48),(0xf59f2,11,51),(4168,12,12),(0x1d81b,13,45),(0x70c02,14,35),(3999,14,43),(0x229cc,14,47),(0x97428,14,48),(0xa7e73,15,35),(0x4590b,15,45),(0x10d28f,18,35),(0x964f3,20,35),(0xfe409,24,45),(0x13ce01,24,51),(0x22f1a,26,35),(8301,26,45),(0x705f0,27,35),(33243,28,35),(72468,28,45),(0x201a3,29,45),(0x58eaf,30,51),(121,30,53),(1161,31,40),(5775,31,43),(0x19c316,31,51),(11975,31,52),(0xe3dbc,31,53),(799,32,45),(0x8aac6,32,51),(0x4d8d0,32,53),(0x12b559,33,35),(70046,34,38),(22044,35,38),(96323,35,41),(63597,35,43),(0x8bd1c,35,46),(380,38,43),(0x101018,39,44),(0x366d4,39,45),(0x1566bc,39,53),(893,40,43),(9281,40,46),(188,40,49),(844,43,43),(16608,43,45),(10159,43,47),(0x1a3a3,43,51),(0x550a5,44,44),(0x998d7,44,45),(74782,44,46),(0xec37d,44,49),(0xe6e23,46,49),(0x596491,46,51),(0x18feac,46,53),(0x1af39e,48,48),(0x55430,49,52),(0x73b99,51,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x1af81,![1,-3,4,0,-1,-1,3,-3,-1,-2,-1,0,2]),(373,![5,4,8,0,-20,4,9,-18,4,34,10,-40,-16]),(98,![10,-10,15,0,-5,15,4,30,15,-25,-16,-12,-40]),(22047,![2,-2,2,0,0,-2,-2,1,-2,1,4,2,-2]),(504,![40,1,-11,0,23,-16,-8,6,-16,-3,-17,-28,11])]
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
theorem conclusion : AffineWireTree.Solves t3452 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3452

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve3452 : AffineWireTree.Solves t3452 goal := N3452.conclusion
theorem solve3451 : AffineWireTree.Solves t3451 goal := N3451.conclusion
theorem solve3450 : AffineWireTree.Solves t3450 goal := N3450.conclusion
theorem solve3449 : AffineWireTree.Solves t3449 goal := AffineWireTree.combine t3449 l3449 goal solve3450 solve3451
theorem solve3448 : AffineWireTree.Solves t3448 goal := AffineWireTree.combine t3448 l3448 goal solve3449 solve3452
theorem solve3447 : AffineWireTree.Solves t3447 goal := N3447.conclusion
theorem solve3446 : AffineWireTree.Solves t3446 goal := AffineWireTree.combine t3446 l3446 goal solve3447 solve3448
theorem solve3445 : AffineWireTree.Solves t3445 goal := N3445.conclusion
theorem solve3444 : AffineWireTree.Solves t3444 goal := N3444.conclusion
theorem solve3443 : AffineWireTree.Solves t3443 goal := AffineWireTree.combine t3443 l3443 goal solve3444 solve3445
theorem solve3442 : AffineWireTree.Solves t3442 goal := N3442.conclusion
theorem solve3441 : AffineWireTree.Solves t3441 goal := AffineWireTree.combine t3441 l3441 goal solve3442 solve3443
theorem solve3440 : AffineWireTree.Solves t3440 goal := N3440.conclusion
theorem solve3439 : AffineWireTree.Solves t3439 goal := N3439.conclusion
theorem solve3438 : AffineWireTree.Solves t3438 goal := N3438.conclusion
theorem solve3437 : AffineWireTree.Solves t3437 goal := AffineWireTree.combine t3437 l3437 goal solve3438 solve3439
theorem solve3436 : AffineWireTree.Solves t3436 goal := AffineWireTree.combine t3436 l3436 goal solve3437 solve3440
theorem solve3435 : AffineWireTree.Solves t3435 goal := N3435.conclusion
theorem solve3434 : AffineWireTree.Solves t3434 goal := N3434.conclusion
theorem solve3433 : AffineWireTree.Solves t3433 goal := AffineWireTree.combine t3433 l3433 goal solve3434 solve3435
theorem solve3432 : AffineWireTree.Solves t3432 goal := N3432.conclusion
theorem solve3431 : AffineWireTree.Solves t3431 goal := AffineWireTree.combine t3431 l3431 goal solve3432 solve3433
theorem solve3430 : AffineWireTree.Solves t3430 goal := AffineWireTree.combine t3430 l3430 goal solve3431 solve3436
theorem solve3429 : AffineWireTree.Solves t3429 goal := AffineWireTree.combine t3429 l3429 goal solve3430 solve3441
theorem solve3428 : AffineWireTree.Solves t3428 goal := N3428.conclusion
theorem solve3427 : AffineWireTree.Solves t3427 goal := N3427.conclusion
theorem solve3426 : AffineWireTree.Solves t3426 goal := N3426.conclusion
theorem solve3425 : AffineWireTree.Solves t3425 goal := AffineWireTree.combine t3425 l3425 goal solve3426 solve3427
theorem solve3424 : AffineWireTree.Solves t3424 goal := AffineWireTree.combine t3424 l3424 goal solve3425 solve3428
theorem solve3423 : AffineWireTree.Solves t3423 goal := N3423.conclusion
theorem solve3422 : AffineWireTree.Solves t3422 goal := N3422.conclusion
theorem solve3421 : AffineWireTree.Solves t3421 goal := AffineWireTree.combine t3421 l3421 goal solve3422 solve3423
theorem solve3420 : AffineWireTree.Solves t3420 goal := AffineWireTree.combine t3420 l3420 goal solve3421 solve3424
theorem solve3419 : AffineWireTree.Solves t3419 goal := N3419.conclusion
theorem solve3418 : AffineWireTree.Solves t3418 goal := AffineWireTree.combine t3418 l3418 goal solve3419 solve3420
theorem solve3417 : AffineWireTree.Solves t3417 goal := AffineWireTree.combine t3417 l3417 goal solve3418 solve3429
theorem solve3416 : AffineWireTree.Solves t3416 goal := N3416.conclusion
theorem solve3415 : AffineWireTree.Solves t3415 goal := N3415.conclusion
theorem solve3414 : AffineWireTree.Solves t3414 goal := N3414.conclusion
theorem solve3413 : AffineWireTree.Solves t3413 goal := AffineWireTree.combine t3413 l3413 goal solve3414 solve3415
theorem solve3412 : AffineWireTree.Solves t3412 goal := N3412.conclusion
theorem solve3411 : AffineWireTree.Solves t3411 goal := AffineWireTree.combine t3411 l3411 goal solve3412 solve3413
theorem solve3410 : AffineWireTree.Solves t3410 goal := N3410.conclusion
theorem solve3409 : AffineWireTree.Solves t3409 goal := AffineWireTree.combine t3409 l3409 goal solve3410 solve3411
theorem solve3408 : AffineWireTree.Solves t3408 goal := AffineWireTree.combine t3408 l3408 goal solve3409 solve3416
theorem solve3407 : AffineWireTree.Solves t3407 goal := N3407.conclusion
theorem solve3406 : AffineWireTree.Solves t3406 goal := N3406.conclusion
theorem solve3405 : AffineWireTree.Solves t3405 goal := AffineWireTree.combine t3405 l3405 goal solve3406 solve3407
theorem solve3404 : AffineWireTree.Solves t3404 goal := N3404.conclusion
theorem solve3403 : AffineWireTree.Solves t3403 goal := AffineWireTree.combine t3403 l3403 goal solve3404 solve3405
theorem solve3402 : AffineWireTree.Solves t3402 goal := N3402.conclusion
theorem solve3401 : AffineWireTree.Solves t3401 goal := N3401.conclusion
theorem solve3400 : AffineWireTree.Solves t3400 goal := AffineWireTree.combine t3400 l3400 goal solve3401 solve3402
theorem solve3399 : AffineWireTree.Solves t3399 goal := AffineWireTree.combine t3399 l3399 goal solve3400 solve3403
theorem solve3398 : AffineWireTree.Solves t3398 goal := AffineWireTree.combine t3398 l3398 goal solve3399 solve3408
theorem solve3397 : AffineWireTree.Solves t3397 goal := N3397.conclusion
theorem solve3396 : AffineWireTree.Solves t3396 goal := AffineWireTree.combine t3396 l3396 goal solve3397 solve3398
theorem solve3395 : AffineWireTree.Solves t3395 goal := N3395.conclusion
theorem solve3394 : AffineWireTree.Solves t3394 goal := AffineWireTree.combine t3394 l3394 goal solve3395 solve3396
theorem solve3393 : AffineWireTree.Solves t3393 goal := N3393.conclusion
theorem solve3392 : AffineWireTree.Solves t3392 goal := AffineWireTree.combine t3392 l3392 goal solve3393 solve3394
theorem solve3391 : AffineWireTree.Solves t3391 goal := AffineWireTree.combine t3391 l3391 goal solve3392 solve3417
theorem solve3390 : AffineWireTree.Solves t3390 goal := N3390.conclusion
theorem solve3389 : AffineWireTree.Solves t3389 goal := N3389.conclusion
theorem solve3388 : AffineWireTree.Solves t3388 goal := AffineWireTree.combine t3388 l3388 goal solve3389 solve3390
theorem solve3387 : AffineWireTree.Solves t3387 goal := N3387.conclusion
theorem solve3386 : AffineWireTree.Solves t3386 goal := N3386.conclusion
theorem solve3385 : AffineWireTree.Solves t3385 goal := AffineWireTree.combine t3385 l3385 goal solve3386 solve3387
theorem solve3384 : AffineWireTree.Solves t3384 goal := AffineWireTree.combine t3384 l3384 goal solve3385 solve3388
theorem solve3383 : AffineWireTree.Solves t3383 goal := AffineWireTree.combine t3383 l3383 goal solve3384 solve3391
theorem solve3382 : AffineWireTree.Solves t3382 goal := N3382.conclusion
theorem solve3381 : AffineWireTree.Solves t3381 goal := AffineWireTree.combine t3381 l3381 goal solve3382 solve3383
theorem solve3380 : AffineWireTree.Solves t3380 goal := AffineWireTree.combine t3380 l3380 goal solve3381 solve3446
theorem solve3379 : AffineWireTree.Solves t3379 goal := N3379.conclusion
theorem solve3378 : AffineWireTree.Solves t3378 goal := N3378.conclusion
theorem solve3377 : AffineWireTree.Solves t3377 goal := N3377.conclusion
theorem solve3376 : AffineWireTree.Solves t3376 goal := AffineWireTree.combine t3376 l3376 goal solve3377 solve3378
theorem solve3375 : AffineWireTree.Solves t3375 goal := AffineWireTree.combine t3375 l3375 goal solve3376 solve3379
theorem solve3374 : AffineWireTree.Solves t3374 goal := N3374.conclusion
theorem solve3373 : AffineWireTree.Solves t3373 goal := AffineWireTree.combine t3373 l3373 goal solve3374 solve3375
theorem solve3372 : AffineWireTree.Solves t3372 goal := N3372.conclusion
theorem solve3371 : AffineWireTree.Solves t3371 goal := AffineWireTree.combine t3371 l3371 goal solve3372 solve3373
theorem solve3370 : AffineWireTree.Solves t3370 goal := N3370.conclusion
theorem solve3369 : AffineWireTree.Solves t3369 goal := N3369.conclusion
theorem solve3368 : AffineWireTree.Solves t3368 goal := AffineWireTree.combine t3368 l3368 goal solve3369 solve3370
theorem solve3367 : AffineWireTree.Solves t3367 goal := N3367.conclusion
theorem solve3366 : AffineWireTree.Solves t3366 goal := AffineWireTree.combine t3366 l3366 goal solve3367 solve3368
theorem solve3365 : AffineWireTree.Solves t3365 goal := N3365.conclusion
theorem solve3364 : AffineWireTree.Solves t3364 goal := AffineWireTree.combine t3364 l3364 goal solve3365 solve3366
theorem solve3363 : AffineWireTree.Solves t3363 goal := N3363.conclusion
theorem solve3362 : AffineWireTree.Solves t3362 goal := AffineWireTree.combine t3362 l3362 goal solve3363 solve3364
theorem solve3361 : AffineWireTree.Solves t3361 goal := AffineWireTree.combine t3361 l3361 goal solve3362 solve3371
theorem solve3360 : AffineWireTree.Solves t3360 goal := N3360.conclusion
theorem solve3359 : AffineWireTree.Solves t3359 goal := AffineWireTree.combine t3359 l3359 goal solve3360 solve3361
theorem solve3358 : AffineWireTree.Solves t3358 goal := AffineWireTree.combine t3358 l3358 goal solve3359 solve3380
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
    have v3356 : Valid t3356 x := by
      refine push_valid 38 t3355 ⟨l3355, false⟩ x v3355 ?_
      change 0 ≤ evalLinear l3355 x
      rw [e3355]
      exact hpos 6520 (by decide)
    have e3356 : evalLinear l3356 x = signedMass w 4412 := eval_mask w 4412 l3356 (by decide +kernel)
    have v3357 : Valid t3357 x := by
      refine push_valid 38 t3356 ⟨l3356, false⟩ x v3356 ?_
      change 0 ≤ evalLinear l3356 x
      rw [e3356]
      exact hpos 4412 (by decide)
    have e3357 : evalLinear l3357 x = signedMass w 4819 := eval_mask w 4819 l3357 (by decide +kernel)
    have v3358 : Valid t3358 x := by
      refine push_valid 38 t3357 ⟨l3357, false⟩ x v3357 ?_
      change 0 ≤ evalLinear l3357 x
      rw [e3357]
      exact hpos 4819 (by decide)
    exact solve3358 x (fun j => hw.nonneg _) (weights_mass w hw) v3358
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := W113Vega13.PhysicalCase.solution
