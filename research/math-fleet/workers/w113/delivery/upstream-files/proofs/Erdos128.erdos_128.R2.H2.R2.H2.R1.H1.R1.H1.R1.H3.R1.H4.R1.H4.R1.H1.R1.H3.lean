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
def t3596 := AffineClosure.negative t3356 l3356
def l3596 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t3597 := AffineClosure.positive t3596 l3596
def l3597 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,1,-1]
def t3598 := AffineClosure.positive t3597 l3597
def l3598 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,-1]
def t3599 := AffineClosure.positive t3598 l3598
def l3599 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t3600 := AffineClosure.positive t3599 l3599
def t3601 := AffineClosure.negative t3599 l3599
def t3602 := AffineClosure.negative t3598 l3598
def l3602 : Linear 13 := ![-1,1,1,1,-1,1,-1,-1,1,1,-1,-1,1]
def t3603 := AffineClosure.positive t3602 l3602
def l3603 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t3604 := AffineClosure.positive t3603 l3603
def l3604 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3605 := AffineClosure.positive t3604 l3604
def l3605 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t3606 := AffineClosure.positive t3605 l3605
def l3606 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,1,-1,-1,1]
def t3607 := AffineClosure.positive t3606 l3606
def l3607 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,1,-1,1]
def t3608 := AffineClosure.positive t3607 l3607
def l3608 : Linear 13 := ![-1,-1,1,1,1,1,1,-1,1,-1,-1,-1,1]
def t3609 := AffineClosure.positive t3608 l3608
def t3610 := AffineClosure.negative t3608 l3608
def l3610 : Linear 13 := ![1,1,-1,-1,1,-1,-1,1,-1,1,1,-1,1]
def t3611 := AffineClosure.positive t3610 l3610
def l3611 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,1,-1]
def t3612 := AffineClosure.positive t3611 l3611
def t3613 := AffineClosure.negative t3611 l3611
def l3613 : Linear 13 := ![1,1,-1,1,1,-1,-1,1,-1,1,-1,-1,1]
def t3614 := AffineClosure.positive t3613 l3613
def t3615 := AffineClosure.negative t3613 l3613
def l3615 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t3616 := AffineClosure.positive t3615 l3615
def t3617 := AffineClosure.negative t3615 l3615
def l3617 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t3618 := AffineClosure.positive t3617 l3617
def t3619 := AffineClosure.negative t3617 l3617
def t3620 := AffineClosure.negative t3610 l3610
def t3621 := AffineClosure.negative t3607 l3607
def l3621 : Linear 13 := ![-1,-1,1,1,1,1,-1,1,-1,1,-1,-1,-1]
def t3622 := AffineClosure.positive t3621 l3621
def l3622 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3623 := AffineClosure.positive t3622 l3622
def t3624 := AffineClosure.negative t3622 l3622
def t3625 := AffineClosure.negative t3621 l3621
def t3626 := AffineClosure.negative t3606 l3606
def t3627 := AffineClosure.negative t3605 l3605
def l3627 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3628 := AffineClosure.positive t3627 l3627
def t3629 := AffineClosure.negative t3627 l3627
def l3629 : Linear 13 := ![-1,1,1,1,-1,-1,1,-1,1,-1,1,1,-1]
def t3630 := AffineClosure.positive t3629 l3629
def t3631 := AffineClosure.negative t3629 l3629
def l3631 : Linear 13 := ![1,1,-1,-1,1,-1,1,1,-1,1,1,-1,-1]
def t3632 := AffineClosure.positive t3631 l3631
def t3633 := AffineClosure.negative t3631 l3631
def t3634 := AffineClosure.negative t3604 l3604
def t3635 := AffineClosure.negative t3603 l3603
def t3636 := AffineClosure.negative t3602 l3602
def l3636 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3637 := AffineClosure.positive t3636 l3636
def l3637 : Linear 13 := ![-1,1,1,-1,-1,1,-1,-1,1,1,-1,1,-1]
def t3638 := AffineClosure.positive t3637 l3637
def l3638 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3639 := AffineClosure.positive t3638 l3638
def l3639 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,-1]
def t3640 := AffineClosure.positive t3639 l3639
def l3640 : Linear 13 := ![-1,-1,1,1,-1,1,1,1,1,-1,1,-1,1]
def t3641 := AffineClosure.positive t3640 l3640
def l3641 : Linear 13 := ![-1,1,1,-1,-1,1,1,1,-1,-1,1,-1,1]
def t3642 := AffineClosure.positive t3641 l3641
def t3643 := AffineClosure.negative t3641 l3641
def l3643 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3644 := AffineClosure.positive t3643 l3643
def t3645 := AffineClosure.negative t3643 l3643
def l3645 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t3646 := AffineClosure.positive t3645 l3645
def t3647 := AffineClosure.negative t3645 l3645
def l3647 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,1]
def t3648 := AffineClosure.positive t3647 l3647
def t3649 := AffineClosure.negative t3647 l3647
def l3649 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,1,-1,-1,1]
def t3650 := AffineClosure.positive t3649 l3649
def t3651 := AffineClosure.negative t3649 l3649
def t3652 := AffineClosure.negative t3640 l3640
def l3652 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,-1,1,1,-1]
def t3653 := AffineClosure.positive t3652 l3652
def t3654 := AffineClosure.negative t3652 l3652
def l3654 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3655 := AffineClosure.positive t3654 l3654
def t3656 := AffineClosure.negative t3654 l3654
def t3657 := AffineClosure.negative t3639 l3639
def t3658 := AffineClosure.negative t3638 l3638
def l3658 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,-1,1]
def t3659 := AffineClosure.positive t3658 l3658
def l3659 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3660 := AffineClosure.positive t3659 l3659
def l3660 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,-1,1,1,-1]
def t3661 := AffineClosure.positive t3660 l3660
def t3662 := AffineClosure.negative t3660 l3660
def l3662 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,1,-1,1,1,1]
def t3663 := AffineClosure.positive t3662 l3662
def t3664 := AffineClosure.negative t3662 l3662
def t3665 := AffineClosure.negative t3659 l3659
def t3666 := AffineClosure.negative t3658 l3658
def l3666 : Linear 13 := ![1,1,-1,-1,1,-1,-1,-1,-1,-1,1,1,1]
def t3667 := AffineClosure.positive t3666 l3666
def t3668 := AffineClosure.negative t3666 l3666
def l3668 : Linear 13 := ![-1,1,1,-1,-1,-1,-1,1,1,-1,1,1,1]
def t3669 := AffineClosure.positive t3668 l3668
def l3669 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1,1]
def t3670 := AffineClosure.positive t3669 l3669
def l3670 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,1,1,-1]
def t3671 := AffineClosure.positive t3670 l3670
def t3672 := AffineClosure.negative t3670 l3670
def t3673 := AffineClosure.negative t3669 l3669
def l3673 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,1]
def t3674 := AffineClosure.positive t3673 l3673
def l3674 : Linear 13 := ![1,1,-1,1,1,-1,1,-1,-1,-1,1,1,-1]
def t3675 := AffineClosure.positive t3674 l3674
def t3676 := AffineClosure.negative t3674 l3674
def t3677 := AffineClosure.negative t3673 l3673
def t3678 := AffineClosure.negative t3668 l3668
def t3679 := AffineClosure.negative t3637 l3637
def t3680 := AffineClosure.negative t3636 l3636
def l3680 : Linear 13 := ![1,-1,1,-1,1,-1,1,1,-1,1,-1,-1,-1]
def t3681 := AffineClosure.positive t3680 l3680
def l3681 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,-1]
def t3682 := AffineClosure.positive t3681 l3681
def t3683 := AffineClosure.negative t3681 l3681
def l3683 : Linear 13 := ![1,-1,-1,1,1,-1,-1,1,-1,-1,1,1,-1]
def t3684 := AffineClosure.positive t3683 l3683
def t3685 := AffineClosure.negative t3683 l3683
def l3685 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,-1,1,1]
def t3686 := AffineClosure.positive t3685 l3685
def t3687 := AffineClosure.negative t3685 l3685
def t3688 := AffineClosure.negative t3680 l3680
def l3688 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,1,-1,-1,1]
def t3689 := AffineClosure.positive t3688 l3688
def l3689 : Linear 13 := ![1,1,1,-1,1,-1,-1,1,-1,1,-1,-1,-1]
def t3690 := AffineClosure.positive t3689 l3689
def t3691 := AffineClosure.negative t3689 l3689
def l3691 : Linear 13 := ![-1,-1,-1,-1,1,-1,1,1,-1,-1,1,1,1]
def t3692 := AffineClosure.positive t3691 l3691
def t3693 := AffineClosure.negative t3691 l3691
def l3693 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t3694 := AffineClosure.positive t3693 l3693
def t3695 := AffineClosure.negative t3693 l3693
def t3696 := AffineClosure.negative t3688 l3688
def t3697 := AffineClosure.negative t3597 l3597
def l3697 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,1]
def t3698 := AffineClosure.positive t3697 l3697
def l3698 : Linear 13 := ![1,-1,-1,-1,1,-1,1,1,-1,-1,1,1,-1]
def t3699 := AffineClosure.positive t3698 l3698
def l3699 : Linear 13 := ![1,-1,-1,1,-1,1,1,1,-1,1,-1,-1,1]
def t3700 := AffineClosure.positive t3699 l3699
def t3701 := AffineClosure.negative t3699 l3699
def l3701 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3702 := AffineClosure.positive t3701 l3701
def t3703 := AffineClosure.negative t3701 l3701
def t3704 := AffineClosure.negative t3698 l3698
def t3705 := AffineClosure.negative t3697 l3697
end W113Vega13.C08

namespace W113Vega13.C08.N3600
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3600.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x257d407684c139ae,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x9709d2407309fe76,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x2ba954d816922ad0,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x5935e624f252c16e,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x20acdece627415c6,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04013002]⟩,⟨2,0x19dd174e9cd7afca,0x211011000011,[.raw 2 0x3d75ff5 8 0x130020132020c04]⟩,⟨2,0xfa3243522099560,0x1211011000011,[.raw 2 0x1d75ff5 8 0x130020c04013202]⟩,⟨2,0x18c29b0316e3f668,0x1011011020011,[.raw 2 0x1d75ff5 10 0x134020c020a06013202]⟩,⟨2,0xc809cc0537f0e80,0x1001011020011,[.raw 2 0x1f75ff5 10 0x134020c040132020a04]⟩,⟨2,0xb1e4d0cca6c29eb4,0x100101011002,[.raw 2 0x37ddd7f 27 0x13302192e0c2b022a04a6220a1a0a16781578140a0f6e0e04f115]⟩,⟨2,0x160411a4aa4f306,0x1011020011,[.raw 2 0x3f75ff5 10 0x134020132020c020a06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3600.length) := [(0xc4d4b0f958260cf4,3,29),(0x3a231d0659a9c84,3,40),(0x21e37d888d2dbc8c,10,38),(0x17bbf8617b60ba0,12,19),(0x197cecd4bd1cbc210,12,28),(0xd06b00362227684,12,40),(0x46d2cc6325590b00,12,41),(0x2eadc0592ebfd294,13,13),(0x4b4245e6e4335650,14,14),(0x56cd61fc23466c20,14,16),(0x9703f7ccc1010b0,14,21),(0x2a5ae682d3639824,14,25),(0x1261a4940ba97196,14,43),(0xfbd29b060a026c76,15,51),(0x3f66fcefb64fc268,16,16),(0x189a961f2b04c19e8,16,35),(0x18b224a55bade9e1a,16,51),(0xb9383fd5332b0f4,17,17),(0x1f9d25967699a4,17,32),(0x5950f280ce652e8,17,47),(0x588d89ae28e3e04,18,24),(0x1ba903405cf12b24,20,23),(0x461668d35af754c,20,38),(0x1f1bf2048fc5880,20,47),(0xf07180520b59b6d2,20,51),(0x6629871274ed8792,20,52),(0x3973804e529a4804,21,21),(0x4c7062716982680c,21,24),(0x6f9e30302310e32,21,42),(0x1004dd04953782e52,21,49),(0x7ec52772944f39aa,21,50),(0x275dbcfeab3acf64,22,24),(0x93005b7623ec39d8,22,36),(0xdcc85503e889137c,23,49),(0x1699d7bba53c6944,24,25),(0x8bc0e50542a96b8,24,28),(0x16ac19ebdf54d1aa,24,44),(0x1039921f2617324a,24,49),(0x184d79acf9c8d86be,24,51),(0x30d01a320149c386,25,49),(0xaf5d11a881f9e064,25,50),(0x5e8ef20d97bb5d44,28,32),(0x10b32c2362517e9c,29,32),(0xf7e7590648c07fce,29,51),(0x10d086d425532a6c0,29,52),(0x7f52aa91ffd8fb86,31,48),(0xa3ecc99e00a6420,32,32),(0x91fdccd57fb757a8,32,34),(0x8ab54b21b9da4f60,32,35),(0x152ad86b217cb04c,32,42),(0x12f0a229d71c75d6,32,44),(0x10a7cc7cd4d0dd6c,32,45),(0x38bbd63df37004f8,32,49),(0x52426e7a2a075b6e,33,47),(0xed01e7230ea045c6,33,49),(0xe5e9468b34ad9014,33,51),(0x627a2e8b5d417258,35,43),(0x3a231d0659a9c84,36,40),(0x22621ad7f2cea0ae,36,42),(0x695e3bbd9c2f9a,38,43),(0x9b055864a2a5861,38,51),(0xcb34d127ea9b0e9,38,52),(0x40489d0979c957e,39,40),(0x15677b98b16c25ec3,39,48),(0x12712c657b186ae,40,43),(0x28733d3c15a3ee43,40,52),(0x17a7932d119d5801,42,52),(0x62d35d47bc8963,43,43),(0x4c3e31284f0117f,43,45),(0xe37a678f1cc5c8,43,46),(0x433d274b6892558,43,48),(0x17cbbff8bb858a7a,43,49),(0x69502bccee81ad3,43,50),(0xa635add6fe3e058a,44,52),(0x1fa41ac631cb6f3a,45,52),(0x1d1c8390ab1d5bd54,47,50),(0x1bb6a24358066946d,49,52),(0x6c2e2e560283f367,50,51),(0x355d1337c93909e4a,51,51)]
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
theorem conclusion : AffineWireTree.Solves t3600 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3600

namespace W113Vega13.C08.N3601
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3601
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3601.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,81958,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x6d7eb,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x3496c,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x24740,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,55619,0x1211011000011,[.raw 2 0x1d75ff5 8 0x130020c04013202]⟩,⟨2,10571,0x100101011002,[.raw 2 0x37ddd7f 27 0x13302192e0c2b022a04a6220a1a0a16781578140a0f6e0e04f115]⟩,⟨2,38645,0x1011210011,[.raw 2 0x3f75df5 31 0xf33233123300f2d052c012b32271e230620021e1c190e1808155a1b013402]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3601.length) := [(4327,0,0),(10364,0,1),(11351,0,2),(10094,0,3),(8678,0,4),(10100,0,5),(10353,0,6),(11111,0,7),(10026,0,8),(10190,0,9),(11026,0,10),(10544,0,11),(10450,0,12),(5488,1,1),(9257,1,2),(9466,1,3),(9036,1,4),(9466,1,5),(10316,1,6),(11593,1,7),(9982,1,8),(9352,1,9),(10570,1,10),(11202,1,11),(8616,1,12),(0xa0a44,1,21),(0x4fc4bd,1,51),(4852,2,2),(9314,2,3),(10740,2,4),(10000,2,5),(9560,2,6),(11364,2,7),(8463,2,8),(9273,2,9),(11157,2,10),(10225,2,11),(10307,2,12),(0x23b10d,2,51),(5326,3,3),(10616,3,4),(9941,3,5),(10052,3,6),(9861,3,7),(10405,3,8),(9509,3,9),(9787,3,10),(10894,3,11),(10520,3,12),(0x73a1b,3,21),(0xbd4d7,3,25),(0x3ba0ea,3,36),(54420,3,43),(0x24e60,3,45),(89946,3,49),(5628,4,4),(10882,4,5),(10032,4,6),(9509,4,7),(9764,4,8),(10243,4,9),(9837,4,10),(10063,4,11),(11004,4,12),(5438,5,5),(9900,5,6),(10004,5,7),(9317,5,8),(10290,5,9),(10187,5,10),(9649,5,11),(10668,5,12),(5099,6,6),(10207,6,7),(10286,6,8),(0x296e48,6,9),(9999,6,10),(10411,6,11),(0x477c64,6,12),(0x4b416,6,14),(0x7105d,6,20),(77687,6,21),(0xaaec6,6,22),(0x1f0140,6,37),(66351,6,43),(0x3e20ad,6,45),(0x6894e3,6,48),(0x5aa133,6,49),(0x2ea7ef,6,52),(4114,7,7),(11524,7,8),(11499,7,9),(8891,7,10),(8133,7,11),(9817,7,12),(5006,8,8),(8844,8,9),(10742,8,10),(12024,8,11),(9173,8,12),(4385,9,9),(10724,9,10),(11512,9,11),(10100,9,12),(4617,10,10),(8874,10,11),(10580,10,12),(0x7f75e,10,24),(0xf69ec,10,49),(4392,11,11),(9753,11,12),(0x1fe0f,12,12),(0x9b371,12,14),(0x64ba9,12,21),(0x22294,12,43),(0x199438,12,45),(0x1b946,12,49),(0x4201f4,12,51),(0x42263,12,52),(0xa7b4b,14,36),(83601,14,39),(4797,14,43),(92626,16,51),(97957,20,49),(0x45cf0,21,24),(74678,21,33),(0x994c7,21,39),(0x27198,24,25),(0x1b420,24,29),(0x75cd4,24,35),(0xffb10,24,51),(25583,25,32),(20536,25,33),(0x1e8e0,25,49),(0x11210d,32,51),(0xc0ba9,33,35),(0x44e16,33,48),(4266,33,52),(0x1ceb0e,35,36),(0xd36c9,35,39),(0x1c8ae,35,43),(0x61d4c,36,51),(0x9de4b,36,52),(752,38,43),(18373,39,42),(0xc1c36,39,45),(0x198fc,39,48),(0x22e4c,39,49),(0x1835a3,39,51),(0x10b3d0,39,52),(2142,40,43),(0x2afaa,43,45),(98789,43,48),(0x1c645,43,49),(26501,43,51),(30954,43,52),(0x2d9c7,46,49),(64628,48,49),(39710,50,51)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(37231,![1,1,1,0,-1,2,-1,1,-2,-4,-4,3,1]),(37,![19,18,40,-12,-19,0,0,-34,28,8,-30,-25,9]),(0x1c173,![2,2,-2,0,-2,-4,-2,3,2,0,0,0,0]),(212,![1,-16,-9,-15,-8,-4,-3,32,-16,-39,7,40,2]),(2852,![5,-9,7,20,1,-7,6,1,-3,40,-5,-29,-2]),(0x1a7cb,![2,0,-1,2,-1,-4,0,1,0,0,1,2,0]),(827,![18,5,-13,15,-12,-40,0,10,1,2,15,19,4]),(19,![5,-29,10,17,9,1,-5,-14,2,-10,0,4,40]),(49366,![1,-1,1,2,-1,1,0,1,-3,-4,1,3,0]),(396,![12,-15,13,17,-14,11,-1,7,-33,-40,8,34,-2]),(586,![24,25,30,-20,-40,-15,1,4,17,-8,-3,-5,-8]),(0x19d61,![3,1,-2,-2,1,-4,0,0,-3,2,1,2,2]),(869,![12,-15,40,-22,6,27,-13,-1,-37,16,12,-39,36])]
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
theorem conclusion : AffineWireTree.Solves t3601 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3601

namespace W113Vega13.C08.N3609
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3609
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3609.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x26e07,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,43233,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,15113,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,19302,0x100101211001,[.raw 2 0x37ddd7d 12 0x12d02240223020308013302]⟩,⟨2,0x2b168,0x1001101111002,[.raw 2 0x1f5d57f 13 0x1934012b012832061909013602]⟩,⟨2,18921,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909013102]⟩,⟨2,0x45912,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,20500,0x101001011021,[.raw 2 0x377dd7d 10 0x1310203040133022404]⟩,⟨2,1701,0x1012110101100,[.raw 2 0x1dd775f 8 0x138020a04013102]⟩,⟨2,2709,0x1210110101100,[.raw 2 0x1dd775f 12 0x13801370135020a08013102]⟩,⟨2,0x230b3,0x110010000112,[.raw 2 0x35f7fd7 13 0x136021934012b012832061909]⟩,⟨2,45662,0x1012010100110,[.raw 2 0x1df77d7 8 0x13302012d020304]⟩,⟨2,68646,0x1012010101110,[.raw 2 0x1df7757 8 0x133020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3609.length) := [(5797,0,0),(11769,0,1),(11835,0,2),(11498,0,3),(11471,0,4),(11741,0,5),(11256,0,6),(11293,0,7),(11579,0,8),(11475,0,9),(11294,0,10),(11601,0,11),(11022,0,12),(5738,1,1),(11560,1,2),(11529,1,3),(12060,1,4),(11370,1,5),(11443,1,6),(11360,1,7),(11362,1,8),(11348,1,9),(11733,1,10),(11614,1,11),(11645,1,12),(5582,2,2),(11513,2,3),(11854,2,4),(11396,2,5),(11559,2,6),(11880,2,7),(11438,2,8),(11712,2,9),(11581,2,10),(11158,2,11),(12205,2,12),(5782,3,3),(11464,3,4),(11607,3,5),(11641,3,6),(11603,3,7),(11610,3,8),(11627,3,9),(11622,3,10),(11608,3,11),(11604,3,12),(0xb0481,3,22),(0x9a3e6,3,25),(0x7fd2e,3,35),(0x3f3efe,3,36),(0xb5be8,3,39),(37411,3,40),(66704,3,46),(0x236aec,3,48),(0x274de,3,51),(0x411e70,3,55),(0x130c6c,3,57),(5783,4,4),(11244,4,5),(11509,4,6),(11460,4,7),(11200,4,8),(11446,4,9),(11669,4,10),(11608,4,11),(11971,4,12),(5853,5,5),(12019,5,6),(11826,5,7),(11987,5,8),(11797,5,9),(11281,5,10),(11410,5,11),(11127,5,12),(5395,6,6),(11537,6,7),(11443,6,8),(11545,6,9),(11580,6,10),(11635,6,11),(11752,6,12),(5473,7,7),(11764,7,8),(11324,7,9),(11695,7,10),(12242,7,11),(10497,7,12),(5930,8,8),(11765,8,9),(11217,8,10),(11494,8,11),(11205,8,12),(5722,9,9),(11559,9,10),(11912,9,11),(10863,9,12),(5962,10,10),(11625,10,11),(12608,10,12),(5481,11,11),(12739,11,12),(5548,12,12),(0x244206,12,35),(0x7889f,12,49),(28719,13,43),(5423,14,39),(12292,17,43),(4262,22,43),(7619,23,43),(0xf23da,24,35),(0x4fe52,24,58),(22868,25,35),(0xa59fe,25,45),(0x384d4,25,52),(51764,25,56),(98713,25,57),(40637,29,58),(7650,32,43),(73247,32,47),(0x66ba1,32,48),(0x57e40,32,58),(0x37a5a7,34,58),(0x13b6e9,35,36),(59400,35,43),(0x4d1d5,35,52),(0xe0dc7,35,54),(0x9a9b6,35,55),(0x3cdb5,35,56),(0x19631d,36,45),(0xbeb20,36,54),(0x14f47d,36,55),(0xc765e,36,56),(526,38,43),(72601,38,48),(366,39,40),(0x6d449,39,45),(0x2480d,39,47),(0xe4419,39,48),(0xa0162,39,58),(1234,40,43),(5850,40,49),(19808,43,44),(60516,43,48),(54685,43,49),(2470,43,57),(0x9a6ff,44,58),(0x6b490,45,49),(0x123413,45,55),(0xf34cc,47,49),(0x23755,47,55),(0x202163,48,49),(0x292cc9,48,51),(0x17cb7b,48,55),(0x139915,48,58),(0x51496,49,57),(56209,49,58),(0x72594,50,58),(0x10260c,51,58),(27793,53,54),(10503,54,54),(0xb98fe,55,57),(0x11f4a0,55,58),(0xd1154,56,57),(0x1b35a,57,57)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(160,![12,-14,-15,0,-20,29,0,14,29,17,-31,-17,-40]),(91445,![1,0,-1,0,-2,1,0,1,1,-4,-1,3,1]),(1587,![5,11,34,0,-2,-33,-1,-1,-33,-19,-10,20,40]),(1240,![11,2,-21,0,-3,-1,1,33,2,18,-13,-33,40]),(7399,![9,2,0,0,0,-20,40,4,8,2,5,-1,-7])]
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
theorem conclusion : AffineWireTree.Solves t3609 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3609

namespace W113Vega13.C08.N3612
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3612
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3612.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0xcd974ef105bc8a950,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x1e4b153429793839c,0x1200100111100,[.raw 2 0x1fdf55f 23 0x283714351434012b0820081802110210080e2d13013002]⟩,⟨2,0x6b7428cd99155cbe6,0x1001120111000,[.raw 2 0x1f5f57f 10 0x13c013b013806013502]⟩,⟨2,0x5545666c90eced54,0x1001101111002,[.raw 2 0x1f5d57f 13 0x1934012b012832061909013602]⟩,⟨2,0x360e11d82236ffc4,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x23f2c0b876ad4285c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x6713a4d6d43e538c8,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x54a4f639d6a31f916,0x1001100111002,[.raw 2 0x1f5f57f 11 0x1934012b01281907013502]⟩,⟨2,0x7e46835e2d4058cf0,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x834c11b8bdf20ebd8,0x100101211001,[.raw 2 0x37ddd7d 21 0x2ac3c092b042a281f0a1e2816321202c50f013302]⟩,⟨2,0x764fbdb001d76734c,0x210010000111,[.raw 2 0x3df7fd5 22 0x1360264341931642f4b2c042801261e111e0d029311]⟩,⟨2,0x334f3e279454b6528,0x210010001111,[.raw 2 0x3df7f55 12 0x1360203040133012f012d06]⟩,⟨2,0x37fb9d24af152f8b4,0x110020000111,[.raw 2 0x35fffd5 12 0x13602013c013b0138020608]⟩,⟨2,0x2cb7902acf28ad778,0x100100211001,[.raw 2 0x37dfd7d 17 0x193c19361934012b0128190b0133020604]⟩,⟨2,0x30b42da36cff43d9c,0x1011011020011,[.raw 2 0x1d75ff5 8 0x13b020604013202]⟩,⟨2,0x4747bd3ce98f7603c,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013802]⟩,⟨2,0x172ea0c50077c6a84,0x1012010100110,[.raw 2 0x1df77d7 8 0x13302012d020304]⟩,⟨2,0x91388a16b8063c04,0x1011010200110,[.raw 2 0x1d77fd7 21 0x1330202ac3c092b042a281f0a1e2816321202c50f]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3612.length) := [(0x1cccdff3c8da071010,3,14),(0x3435d41601ec9b7a20,3,16),(0x435e841e153d31be4c,3,47),(0x8f78dc3bb58dabce4,3,55),(0x4d3738dcba61ed200,6,13),(0x272811e643db0b1df8,6,29),(0x5cd3438acf952ad38,6,40),(0x36996d94bc06178664,12,14),(0x1b4d0a8c1160efd32,13,43),(0xd399e0cedeb7714d6,14,49),(0x23ae831d6753b9a8,16,43),(0x81905b1b436938fa,17,43),(0x94c0f5e843eb3dd34,17,60),(0xdc3957e2e2293e42,18,43),(0x25c25cf93abaf37e,18,60),(0xf04ce115287a37cc,19,43),(0x64911b05b3a73f298,21,32),(0x1527a3d0c7d707a62,21,39),(0x10a79eed31e4ca1610,22,36),(0x60c9feba376e58294,22,55),(0x376ce93205e0601f8,22,60),(0x13dc4813e2731107a0,23,59),(0x247436a2c191dc7048,23,60),(0x34404eadc37f1a050,24,25),(0x97933dfb8048cca74,24,52),(0x153a82b92bd08a94e0,24,57),(0xb0f305afc8b87398a,24,60),(0x1362a80c64712f6430,25,52),(0xc851f0db9630b05e,26,43),(0xd11c120d7529b2b0,28,32),(0x495593145fa555a28,28,36),(0x107ef00b6ae6bfaa2,28,43),(0x143a4c304fc568e90a,28,60),(0x10a79eed31e4ca1610,29,36),(0x24aac98a2fd2aad14,29,49),(0x4fefa77d84c6e83fa,29,52),(0x42c35e3aac4f882da,31,53),(0x8db566af5f77dc2b4,31,60),(0x3ab913b313d18424,32,40),(0x3c9074cb07d5b542,32,43),(0x56a475d226ae941ac,32,45),(0x1aeb3c28ef4b1567ce,32,52),(0xb05b040e39fc64560,32,57),(0x439c791f8bd1189cc,32,58),(0x194ee75b36c54356b0,32,60),(0x7e974c866a99fde,33,43),(0x377f3adf64eb359dc0,33,47),(0x1a1373e9c2c0f4e148,33,48),(0x397fb3971afc24a98,33,49),(0xef861af032ccf2adc,33,58),(0x3642428ecc54560a26,36,39),(0x3626c9a3582d1c90b8,36,58),(0x18222f4d9b41798cc,39,39),(0x864fb37ba4e9d2acb,39,58),(0xc25da185e983613,40,43),(0xf617143bbfa94bcf,40,59),(0x1a534d4f73f4b9259,41,52),(0x42ab410a513c851a3,42,60),(0x94bc9ce9d67e5eec,43,47),(0x1751e6660ba73612e,43,55),(0x234fe3b8b371adff,43,60),(0x20f4ad9ae82215d9d5,47,49),(0x5a7fbb8bb4543908fd,48,59),(0x1c7bf61ec608af7dcf,49,49),(0x12c0fb02d79ffb33a6,49,57),(0xafc22ee97d8ab45b3,51,52),(0x920798a4c262d78f6,51,56),(0x1e56d246de38ad6728,51,57),(0x17af01af4c0b5ffa22,52,52),(0x3d93e1e624d5b04846,52,57),(0x4eabfb661aa054aa26,55,55),(0x2c6c87705f516beebe,57,59)]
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
theorem conclusion : AffineWireTree.Solves t3612 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3612

namespace W113Vega13.C08.N3614
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3614
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3614.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2ee23fd51f50d5d00,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1934012b01261907013502]⟩,⟨2,0x83f4c11f96fe464e4,0x1001101111200,[.raw 2 0x1f5d57f 13 0x1934012b012632061909013602]⟩,⟨2,0x82eda423b8f4091c4,0x200100111100,[.raw 2 0x3fdf55f 10 0x13202013c0130012f06]⟩,⟨2,0x6d23d98fef82545d0,0x200101111100,[.raw 2 0x3fdd55f 12 0x132020604013c013a012f06]⟩,⟨2,0x8f455ab7bfd441cdc,0x1200100111100,[.raw 2 0x1fdf55f 25 0x143714361434142f012b0820081802110210080e2d15013002]⟩,⟨2,0x14f30513a1910039dc,0x100100111200,[.raw 2 0x37df57f 8 0x13202013c020604]⟩,⟨2,0x51a49b74e881ab50c,0x100101111200,[.raw 2 0x37dd57f 8 0x132020604013c02]⟩,⟨2,0x17484b5ff490482cec,0x101001010021,[.raw 2 0x377ddfd 10 0x13102013c012f012706]⟩,⟨2,0x12cea61765f6aead6c,0x1101000010021,[.raw 2 0x177fdfd 12 0x13c01370131060127020604]⟩,⟨2,0x3e1006aeced1a93dc,0x1001100111002,[.raw 2 0x1f5f57f 11 0x1934012b01281907013502]⟩,⟨2,0x2859bfa871a25c168,0x1001101111002,[.raw 2 0x1f5d57f 13 0x1934012b012832061909013602]⟩,⟨2,0x31665e2155fc725c4,0x1012110101100,[.raw 2 0x1dd775f 10 0x1390138013606013102]⟩,⟨2,0xaba7b52263c1021e8,0x100101211001,[.raw 2 0x37ddd7d 12 0x12d02240223020308013302]⟩,⟨2,0x295d66cbff34fb404,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13c020132020604]⟩,⟨2,0x21de54f7ff30c6c2cc,0x210010000111,[.raw 2 0x3df7fd5 22 0x1360264341931642f4b2c012804261e121e0d029311]⟩,⟨2,0xa20035c6361000840,0x102001010011,[.raw 2 0x37fddf5 10 0x1310201390138013606]⟩,⟨2,0xd47c5692004be006c,0x1001010021011,[.raw 2 0x1f77f75 32 0x13d02193719360196331931642d022b012a012601c8246e201419140e01e119]⟩,⟨2,0xd022f26991a676890,0x1012010100110,[.raw 2 0x1df77d7 8 0x13302012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3614.length) := [(0x680127350f00ffdc30,3,32),(0x55dc96b30a82082f38,3,35),(0x5ff5fcc666f8d4b2f0,3,39),(0x163f8decb0c7b545968,3,51),(0xcf7f697e335429435c,3,53),(0x137c3a333082c052772,3,61),(0x1dc664cfaee5369c80,6,28),(0x8aa686daf08ce2ae4,6,40),(0x749de529962090e98,6,41),(0x7b59a88011b6baf52,14,61),(0x586f67cde0d579d278,18,36),(0x441952af87b2abb64,20,43),(0x160f31a3871c4cd9b4,21,57),(0x11f42e8e3e6006ae80,22,36),(0x68cc73798eeadff2,24,43),(0x2106cf08e9609e90,24,55),(0x13dd48e74e9ead57ec,25,36),(0x3a9123b486cc0e398,25,43),(0x2605a377f3ba9b31d4,25,52),(0x251c4d0d2a3ef16d60,25,56),(0x223a034494c847bc0,26,43),(0x16245ec4191dfa99a,28,43),(0xd408ba94350728ba0,29,49),(0x10ba681bd3c53fc8b14,31,36),(0xb1108046739e04e80,31,49),(0xf2636fde61c17929e,31,61),(0x28a0ac3a446f4fa28c,32,47),(0x39516e4b657a333a50,32,48),(0xa1869fe2d6feeaaa44,32,55),(0x1b4c5e3d3cc173eb54,32,57),(0xcc72cec1266b71e10,33,47),(0x4169e411e29466cfc,33,55),(0x23e9499b33655354ba4,35,36),(0x8afc3ee7d5097210,35,52),(0x6dc2a0171f231c24fe,36,54),(0x13272de95298d70a3c,36,56),(0x14141d1ea98cba4d0f4,36,58),(0x388835dc91c0cd46,38,43),(0x5de24d9c3893111fe8,39,45),(0x47c569266997483d64,39,52),(0xd6258887df09425db6,39,56),(0x88dd4e18dd0e59337e,39,57),(0x8a748559c768a23e20,39,58),(0x2c8fba91e9c1d8a1,40,43),(0x10093697ebfb2d9c,41,43),(0x2d56e627e9a67676,43,43),(0x9fece6515455d53d1,43,44),(0xd14ccceb93732e91d,43,55),(0x138127c3b2a1662f5,43,58),(0x32edc8cb89461f9da,43,59),(0x9d3781b0ea34ea4edc,45,47),(0xc9d181398898e9722c,45,49),(0xcc95c4bf62b8371bba,45,57),(0x10f4d0a5b0ab1da8bc,45,61),(0x573fcf4bfa86956ee6,47,47),(0xdfaf07119c95054176,47,52),(0x6040d909aeb7e8d0f2,47,55),(0x22964604ae7436dc70b,47,61),(0x5bdeda871c0b080b74,48,61),(0xb5312cf6a580a1100,49,49),(0x579c39cab0520e9624,51,52),(0x4bca09fd28b0431278,51,57),(0x1ca47a97f76baeb4de,52,52),(0x22c7061e57721842be,52,55),(0x4918ea8e8a0cd722ee,52,56),(0x56eb1bfb921b55d8ac,52,57),(0x229c32b570d8222424,52,61),(0x6d44c43861abc70748,55,60),(0x3ec383f2cb8d16cc00,56,57),(0xe1b8694f8958af066,56,61),(0x2ff13ac7dc2fe6cce0,57,57),(0x138c173a2c71ec7c134,58,61),(0xa2956de25355fd1a2f,60,61),(0x5b239fe0581eeb63e,61,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3614 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3614

namespace W113Vega13.C08.N3616
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3616
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3616.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 29 → CachedRows.Data := ![⟨2,0xd1b2b9e0464f3af868af0,0x102001010011,[.raw 2 0x37fddf5 32 0x13102193d01af3c193a323901af38193704283227012628201414320302ac19]⟩,⟨2,0x1bfba9c9e85cfba1e0be98,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0xf50f1ec95a4dc2b871420,0x1101000010021,[.raw 2 0x177fdfd 12 0x13c01370131060127020604]⟩,⟨2,0x15e80b460b9f118ad60c78,0x201001010011,[.raw 2 0x3f7ddf5 33 0x131024b3d4b3c4b3801c83732364b350328072664241e1f32161e100a0f02de1b]⟩,⟨2,0x2f457a137100e619cbb8f8,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x794131ef4bf0a091def40,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013002]⟩,⟨2,0x5fc1a0a4be5611f1a9d70,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013802]⟩,⟨2,0x1a09e040d917366206608,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013802]⟩,⟨2,0x40fe313a99e928a743cd0,0x1001100111002,[.raw 2 0x1f5f57f 11 0x1934012b01281907013502]⟩,⟨2,0x1646a26eb2b5b37e940900,0x1001011210001,[.raw 2 0x1f75dfd 21 0x13e020704013d013701360134012e01270203020f]⟩,⟨2,0x8080f339b0ac2095cb110,0x100100211100,[.raw 2 0x37dfd5f 12 0x13202013e01300127020c08]⟩,⟨2,0xbc9019e275d84f154caf8,0x201001011011,[.raw 2 0x3f7dd75 29 0x131020304323d323c19384b374b361933012a0128032664240a197d17]⟩,⟨2,0xf3df852c9d6b1f1301ae8,0x1011010020011,[.raw 2 0x1d77ff5 8 0x13b020132020604]⟩,⟨2,0x51e136ed3f53c20e74df0,0x1101200010001,[.raw 2 0x177fdfd 12 0x13c0137012d060127020604]⟩,⟨2,0x14f1d1ce684456c4234cb8,0x1001001210001,[.raw 2 0x1f7ddfd 28 0x13e027d3a7d32052b7c1e0c1d0c1c0c1b181a32144a100c0f03d117]⟩,⟨2,0x7a095a49801ee27d56b0,0x100101010021,[.raw 2 0x37dddfd 10 0x1310224040133020304]⟩,⟨2,0x9c294b717889853ab58d0,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xa33781b50a0ec9af5c9d8,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040133022404]⟩,⟨2,0x5e5a18bdb6a26bc8f9170,0x1101000210001,[.raw 2 0x177fdfd 41 0xeba3e4b3d0def3a4b380def37079d364b3403a933332b0b2a018c16058a111e0e14c11b0127020604]⟩,⟨2,0x12c7a37693e9dde36e4f0,0x1012110101100,[.raw 2 0x1dd775f 32 0x193d01af3c193a323901af38193704283227012628201414320302ac19013102]⟩,⟨2,0xd39a3d1f2c1c4c2a77e0,0x1002110101100,[.raw 2 0x1fd775f 6 0x13802012e02]⟩,⟨2,0x1d631a62dd74e6691f50,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013102]⟩,⟨2,0xd8feb3c26e2eb2a8da0c0,0x1001210101100,[.raw 2 0x1f7775f 8 0x13802012e022404]⟩,⟨2,0x2afc3061245ea5a2be5928,0x110010000211,[.raw 2 0x35f7ff5 13 0x136021934012b012632061909]⟩,⟨2,0xcc3e628ed3c06104f7c60,0x210010000111,[.raw 2 0x3df7fd5 22 0x1360264341931642f4b2c042801261e111e0d029311]⟩,⟨2,0x5356de3e2d0f9f0707130,0x210010001111,[.raw 2 0x3df7f55 12 0x1360203040133012f012d06]⟩,⟨2,0xc3c0f4217889d317cd140,0x1201100110000,[.raw 2 0x1f5f5ff 12 0x1370133012d060135020304]⟩,⟨2,0x7d10df5a5add9e8dd49c8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x13c020132020604]⟩,⟨2,0x5eb0a5606ab1d1d790940,0x1010210100110,[.raw 2 0x1df77d7 10 0x133022404012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3616.length) := [(0x1860e73dcbbc156f2fd820,3,38),(0x134e1a70720fcdaa5f3a8,3,41),(0x20b28725b06cbb0d55a3b0,6,40),(0x74eee1ba1db57723754f28,13,60),(0x66b8167638011509ec880,14,33),(0x48477a8c7d0995399c554,14,43),(0x24cd351651960380d7340,16,43),(0x100291219b6a7c7ecdb70,16,54),(0xdcc8787b98c900cdd169a0,16,55),(0x28613e51699bc70d3ef380,16,60),(0x35ba95074a2cdbf80b9fc8,17,62),(0x3eaeda0d24a73f74f1c80,18,43),(0x544399ef154a90e125f3a8,18,49),(0xf8aed4225b381049f34e,19,43),(0x20af90920d358021a0d210,20,39),(0xe95619e754099db2831c8,21,52),(0x6ac0e9176df9f5e5c5d450,22,36),(0x2ff1dc264cf8a78c6005c0,22,59),(0x275b993a6e94b58972abd0,24,56),(0x43d6fe64313b4190f75038,24,57),(0x56f4e10452fb5213018990,24,62),(0xa185742c1a37365f83fa0,25,52),(0x7ae35b8e1a5f7b4584e18,25,58),(0x25853da93157c2f7ca1938,25,60),(0xfdfd6d5e317d0a7270678,25,61),(0x3354ddb7b638319586d210,25,62),(0x2119075f7f156c6e5d8648,26,52),(0x275b5e63d670e4f6340988,26,62),(0x557358237d506b018e1f10,27,36),(0x637c7872fedc72a8098690,29,49),(0x37c2a34f267d955f559b98,29,57),(0x4da744de24d3b6ad2c4f88,29,62),(0x2e91a8b5ceb0f849b5ac90,30,61),(0x468b38ce69563dde8e6908,31,53),(0x3e8ba4eb4dceb77f100ee8,31,59),(0x2b04737c53d00e8f3a83e8,32,49),(0x1d9ddad40c75380c2eec0,32,50),(0x5d76b36fc6ccce157c56a0,32,55),(0x408b46f18586a022bc3130,32,61),(0x1de00df5196e0a86af898,33,49),(0x273b5014f14bc5ce6800e0,33,55),(0x539e0de984da071ac8244,35,43),(0x74fa869659349bd12fb98,36,38),(0x3d0464ce8b2100728dc78,36,42),(0x153bae36a374de5e652a4,38,52),(0x8eac4ca11060f38419368,38,62),(0x501e33379f41b434149130,39,39),(0x905116c9b7ef535b8c2a4,39,40),(0x3ded2f1ba50a39a84f658,39,42),(0x11323307de47a03d4487b,40,43),(0x2f877876f7ef33e431290,40,49),(0xa1671ecb110f17549f078,40,59),(0x37cf0a0854bbdcc6888fc,41,52),(0x33d199cef5b25f04ea1f,42,43),(0x4784bf073ad875252108,42,49),(0x700370eabe3309f14d7d,43,43),(0x2286a95cadb95d9bdb2f4,43,46),(0xc85522ca7e26604987aa1,43,47),(0xa3f3756085618ffbd4ca3,43,54),(0x595e81b01f26d2c555754,43,55),(0x6565d4a45f73bdb254731,43,58),(0x12cc7f349c3a6a8f822b94,51,52),(0x32c69675c83e27c2acf828,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3616 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3616

namespace W113Vega13.C08.N3618
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3618
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3618.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 23 → CachedRows.Data := ![⟨2,0xa2db8623a53c8ec6f3b4e8,0x110010000211,[.raw 2 0x35f7ff5 13 0x136021934012b012632061909]⟩,⟨2,0x5334ffd52255b01b31cb80,0x110010000112,[.raw 2 0x35f7fd7 13 0x136021934012b012832061909]⟩,⟨2,0x123ed275f092dcd9c036838,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0xc23ee615292fd7b6422c08,0x210010000111,[.raw 2 0x3df7fd5 22 0x1360264341931642f4b2c042801261e111e0d029311]⟩,⟨2,0x5014a78fbe7f4dc771f1f8,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013002]⟩,⟨2,0x298024405e688a1108f44c,0x1210010000111,[.raw 2 0x1df7fd5 8 0x136020c04012c02]⟩,⟨2,0x583ee3134481f4889a5198,0x1101000010021,[.raw 2 0x177fdfd 12 0x13c01370131060127020604]⟩,⟨2,0x158d44eb78d65d26c50ba70,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0xe730dbf89f404a84a5c4cc,0x110011000112,[.raw 2 0x35f5fd7 11 0x135021934012b01281907]⟩,⟨2,0x69a41b405c348ae7c56720,0x102001010011,[.raw 2 0x37fddf5 35 0x131027d3e7d3d01af3c193a01af3902ac381937042b04283227052632160a14048d1b]⟩,⟨2,0x43efaac1d8c00034e6671c,0x201001011011,[.raw 2 0x3f7dd75 29 0x131020304323d323c19384b374b361933012a0128032664240a197d17]⟩,⟨2,0xdc46a6cfc6d22c1e9d8a78,0x100100111200,[.raw 2 0x37df57f 8 0x13202013c020604]⟩,⟨2,0x2a844a57bac16fab111ab0,0x210010001111,[.raw 2 0x3df7f55 12 0x1360203040133012f012d06]⟩,⟨2,0x1bfdbc6208f88180873990,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x12d8a56571b77b2de7ce04,0x1001100111002,[.raw 2 0x1f5f57f 11 0x1934012b01281907013502]⟩,⟨2,0x8f67271c9dafd8b13aabbc,0x1201000110001,[.raw 2 0x1f7f5fd 14 0x13c0137012d022308013e020604]⟩,⟨2,0x60f3447ab6a270b6c510f0,0x1101000210001,[.raw 2 0x177fdfd 14 0x13c0137012d0223080127020604]⟩,⟨2,0x58b83bae552608be3f5600,0x100101010021,[.raw 2 0x37dddfd 10 0x1310224040133020304]⟩,⟨2,0x2856c19fb1744747224770,0x100101210001,[.raw 2 0x37dddfd 35 0x1b43d283a1438783714340a31232d232c072b2e1f3c190417061201d71b0133020304]⟩,⟨2,0x62262c57fb01e86e3f4f0c,0x110201010011,[.raw 2 0x35fddf5 22 0x1963f062b012902ac240a213c1e781d03db0f013802]⟩,⟨2,0x24927cd1411f42f2c95fb4,0x1110001010021,[.raw 2 0x15fddfd 10 0x13f0201380131012706]⟩,⟨2,0x59f08ea5073f64cb92a4d8,0x1010210100110,[.raw 2 0x1df77d7 10 0x133022404012d020304]⟩,⟨2,0x30219f7659f847bfb90aa8,0x1012010100110,[.raw 2 0x1df77d7 8 0x13302012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3618.length) := [(0x18898bc57ab72792af3834,3,38),(0x1f9f3b9636a5a23f38e868,3,40),(0x14feb273a2fb5b17f3c8d0,3,41),(0x6be901913c37053e765270,6,40),(0x24a205a4720818b1973c68,6,41),(0x2b2dab215eb4752bee2f568,14,63),(0x2477442e18c907030b9b0,16,43),(0x5956eea5306c2e0e6f3a98,17,55),(0x14c1d7e3f95b209e7fa9db0,18,49),(0x179c065c4c76e338df71578,18,52),(0x362f313c51aece6d6732408,18,63),(0x12ac3425602850440f33074,21,39),(0x5cf54e5293da8c1e782f74,21,58),(0x5591673c4d08d40c6ba858,22,39),(0xbc338a87135ba0f38614b0,22,52),(0xc14c70aba2f50453198b0,23,25),(0xcadee238bbcc5c0bd28188,23,39),(0x262d34cf51043a90efe3a78,23,57),(0x60b02ac8c72201302ca190,23,58),(0x23d30d8b07f5df83c4bde2,24,43),(0x15bc06dc984538723600410,24,61),(0x1300047d51f8980102fb8e,25,43),(0x173dd6d3ab1ac5cfdc55780,25,52),(0x74cd202374c6130fe68ec,25,57),(0xd2e57afbec6008b8a28be4,29,45),(0x22440a029be54ea2bccbce0,29,49),(0xc76c8fdbd6ba36d5f2ddec,29,57),(0x311fb3fab5114640b0648,29,61),(0x1e67fe756428bed385e3898,30,36),(0x2638f9e3fb01ffc4ebe8dc,30,43),(0x1ddc1d94481e202fafc58d0,30,61),(0x11c6c28ab8bdd3118c1ce0,31,31),(0xa9a3b9c172a55482e05b48,31,36),(0x5722596fa9d99145c3d6a,31,43),(0x10bdf23583be1730a6e4dc4,31,58),(0x33474afbf4aa024877106f4,31,62),(0x1457ea31bb800eded553dc8,31,63),(0xff643eab82405cdd9aa678,32,32),(0x32f8eb8133ec5d221643370,32,49),(0x232cfb109222a25da18f140,32,52),(0x191873e00dfc5e603ec4fa4,32,55),(0x4dafdaf4c6a1210f9fdc64,33,49),(0x10bee8988bd6b5e1da5065c,33,55),(0x5eb3735db2c1155260255c,33,63),(0x75cd32d9a16670afeef44,36,40),(0x1eea3b8564499da2c1d394,36,41),(0x24019af70f1ac060e82e00,36,42),(0x2208fbd19c106ca1d26c2,38,43),(0x1187846c26885c68df02f8,38,61),(0x234831fec5e1ae8a910218,39,40),(0xdced399c30447d2fdc884,40,43),(0x16fd4e7a08115bd70e6b8a,40,52),(0x2afe1bc698074e3b74912a,40,57),(0x27abda7a3356de48c93d1,41,43),(0x209a10a12d5ae328c54acc,41,52),(0x6d42c1a4788501992379,42,43),(0xe6330041b3ca150676850,42,63),(0xcf9e977e16bace99e32ee9,43,49),(0x9c131b076ee58308c2f54,43,50),(0xa48ed1644273c4dbf886ac,43,54),(0x7a09ba9af9a2b31bcce261,43,55),(0x1b8a5a57d447cb9663b8a04,44,57),(0x2df0f445e93a604583db088,47,49),(0x1becddbb351dd7843b6eb28,47,55),(0x12f6e84342dde9b062e3b96,52,55),(0x42abd008a80e806e44edc14,54,63),(0x37296b777a3175934499296,55,55),(0x3316a5a22934146537bc71a,57,58),(0x6b44d7b614d6bb2d819504,61,62)]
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
theorem conclusion : AffineWireTree.Solves t3618 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3618

namespace W113Vega13.C08.N3619
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3619
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3619.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xbf8c3e5a83831153af230,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x57f3c7796f715d6365800,0x1200100111100,[.raw 2 0x1fdf55f 25 0x14370f3614340532142f012b0820081802100a0e2d15013002]⟩,⟨2,0x72782c031d59f50aa02e0,0x1001210111000,[.raw 2 0x1f7757f 18 0x13f013b012f06013d013c0131022402030a]⟩,⟨2,0x84ee15c5b437009e0cc14,0x1101000010021,[.raw 2 0x177fdfd 12 0x13c01370131060127020604]⟩,⟨2,0xc04724a21c13718358618,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x5b0bb192cc20a66323f04,0x100100111200,[.raw 2 0x37df57f 8 0x13202013c020604]⟩,⟨2,0x381882ffb17651eac2de4,0x100101111200,[.raw 2 0x37dd57f 29 0x193f3235193405321931322f012b1620021f02190a1802115519013c02]⟩,⟨2,0x625fe7c13534816e226a4,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x3c34c74792d1da316ed6c,0x100101211001,[.raw 2 0x37ddd7d 27 0xf3f0a3d05370f341430282f022b14230a1f041c02192d17013302]⟩,⟨2,0x5c95f0f5a807c88998e9c,0x100100211001,[.raw 2 0x37dfd7d 29 0xf3f0a3d053a2d370f340f30022b14230a1f041c02192d170133020604]⟩,⟨2,0x308eea8b8df93cf26219c,0x201001011011,[.raw 2 0x3f7dd75 29 0x131020304323d323c19384b374b361933012a0128032664240a197d17]⟩,⟨2,0x18f05dc1c77e2de097ab4,0x210010000111,[.raw 2 0x3df7fd5 22 0x1360264341931642f4b2c042801261e111e0d029311]⟩,⟨2,0x11993b210321f661c6df1c,0x110020000111,[.raw 2 0x35fffd5 12 0x13602013f013b012f020608]⟩,⟨2,0x15d912bce482f8c813600,0x100101210001,[.raw 2 0x37dddfd 36 0x2d3f01be3d193a018c3714311e2d072b2e1f041e081d42190213141201f51b0133020304]⟩,⟨2,0x717195437e3a16b33514,0x1012110100100,[.raw 2 0x1dd77df 12 0x13d013b0138060131020304]⟩,⟨2,0x47028c30e5d7b6df03228,0x1012110101100,[.raw 2 0x1dd775f 33 0x193f193e193d01963c32397d3819370428192701261e200a16141402931b013102]⟩,⟨2,0xf8c11d965d89c6403050,0x1021010010011,[.raw 2 0x1f77df5 8 0x13b02013d020304]⟩,⟨2,0x410389e5e6f59a87a1b28,0x1001010210011,[.raw 2 0x1f77df5 34 0x2ac3a019637019634019633122b0d2901821a01f0193c183c1008b315013d020304]⟩,⟨2,0x37a361997b47ee0fd0494,0x1012010100110,[.raw 2 0x1df77d7 8 0x13302012d020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3619.length) := [(0x2885c08ccbe81d960848b0,3,13),(0x3361d6ddc61d7723cacca0,3,15),(0x24669857724b3edf5db0c8,3,26),(0xa5ef86ca70db7373f0db0,3,30),(0x1b1c6a9dea5cab2fddad68,3,31),(0x27440ff9332ab1e4f3d140,3,33),(0x31e7d71f6563f59aac29c,3,38),(0x379d5320b7481b3b7def8,6,30),(0x5b4f648fa18dba8abda0c,6,40),(0x9178e316fcce208950680,6,41),(0xf90614d551c2872b0798,13,43),(0x878dc0e0826ea9f129e08,14,49),(0x70a66c07f4e8c965a4b90,14,55),(0x8124a5ddd4da3a6031f6,16,43),(0x2f9471eaa6b1e479f6a960,16,55),(0x6dd24675266400f49238,17,43),(0xe9760f6cba1915a7bf8a8,17,55),(0xb3860596e49898c7d4b8,18,43),(0x73c6a9824c0e49f135150,20,52),(0x1ff82882cf5cf9fc5d9e00,22,36),(0x119224af914866c605590,22,52),(0xb4181fd199ec7700652f0,22,62),(0x51f769ef8d15186710e18,24,55),(0x103cb2fc3b6a832b9f086c,24,57),(0x1804f1b1e1d61fdde6a030,25,52),(0x7eac1cd45f806f34452dc,25,57),(0x1eae353632e075aedb4524,25,63),(0x7b5424bfbc5fcb9e27224,26,55),(0x1b389fe0876328184ba830,28,36),(0x7ddceb2ce4bc33a6b63a8,29,47),(0x1e51c4ac77e9eccc61a944,29,49),(0xc8e56d9cb4110fff0cac0,30,36),(0x1870035e29d383fd4d21d8,31,36),(0x992808e809bd54aa50eec,31,47),(0x2e5d6b2cfb959c7fe4270,31,49),(0x56868e1b6fbca87c05bf4,31,62),(0x6ee6092fc22f5ffc8120,32,43),(0x122549868af69e8ee4045c,32,52),(0x289a0997cb44382ada2304,32,61),(0x133a575b6acf6fcf9c6a20,33,36),(0xa1c80784713e7a364db10,33,49),(0x1202240d17f37a7aec9a38,33,55),(0x61a6adc1fda53f7f4c26e,35,43),(0x11aba5f510f8ebbd448bac,39,52),(0x1e3e18fcbbb061a0068968,39,61),(0x2ed1466470d9d44db117d4,39,63),(0x49277eca84a3a68eece7,40,43),(0x91c7e9d0dd801ef95ac0,40,49),(0x88e13fc4703641306a32,40,62),(0x2a2809af8fa69bf73bb6,41,43),(0x73e7d815cd8b5c6a4876,41,52),(0x1c7bfacf9a4b2f42412f,42,43),(0x77a1cac67d5c63935192,42,52),(0x5771a8527c0df4172bba7,43,49),(0x3d3f7f3667995d54bff8d,43,50),(0x521b798e5ffe79511acf4,43,55),(0x4917bfb72d9d82f74c438,43,58),(0x284d96b3240e5fa3901920,47,49),(0x1c10f9454dc44d2b430652,47,54),(0x2b352bb1159f4f3fbb6d60,48,62),(0x2c463d167538042bfd852,49,57),(0x89e3a69e49a8a09361f7a,52,61),(0x34eba88f3683fd7eb9026,52,63),(0xddb0467a8227d5b16d756,53,53),(0x29089935a6cc8cb5c3a478,57,57),(0x47af672d02c125b665ceaa,57,59),(0x4b5225c35a4115cfa5e6bc,57,63),(0x54f5883886a9047dd4604,58,59),(0x7089ecdb1bf9432ade406e,58,62),(0xe66f1e2fb9ac09b2dbb58,59,60),(0x27c90c92f113aaaa651820,60,60),(0x607d9f712e5eaead66c434,61,62),(0x5e575e4ea7d7737224604,63,63)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3619 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3619

namespace W113Vega13.C08.N3620
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3620
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3620.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x2c4343eeedad1a6b3062,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x4e4e8cd2f904eb2de8e,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013802]⟩,⟨2,0x27625087b9a3f78c1ed0,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x4d11db117524ae3f8232,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x97a775239d3b40c148a,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013002]⟩,⟨2,0xaec734c0ec80b0f85fa,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1934012b01261907013502]⟩,⟨2,0x19640a9515306a162214,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013802]⟩,⟨2,0x5c862f6e2382b516392,0x1002110101100,[.raw 2 0x1fd775f 6 0x13802012e02]⟩,⟨2,0x299b767201ec1fdc022,0x200101111100,[.raw 2 0x3fdd55f 27 0x233b05351e320531052f01260c2104200c1904184b15013a020c04]⟩,⟨2,0x96811348ac7e36efc48,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013102]⟩,⟨2,0x4b87610470c54f8ce2,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040133022404]⟩,⟨2,0x118b0f31ccac451bcd1c,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x874228cbd78a898c682,0x210010000111,[.raw 2 0x3df7fd5 22 0x1360264341931642f4b2c042801261e111e0d029311]⟩,⟨2,0x1c6690fbd3f161994432,0x110010000211,[.raw 2 0x35f7ff5 13 0x136021934012b012632061909]⟩,⟨2,0x83b046c1ecefddbca6a,0x110010000112,[.raw 2 0x35f7fd7 29 0x13602233b3739373423300a2f042b041f161704150812040e320c7819]⟩,⟨2,0x1da3b6613fda5f026dc,0x110011000112,[.raw 2 0x35f5fd7 11 0x135021934012b01281907]⟩,⟨2,0x9e93258956249716650,0x100101211001,[.raw 2 0x37ddd7d 21 0x143b1437012b081f021e081c081902122d11013302]⟩,⟨2,0xe54869d066c059c815c,0x210010001111,[.raw 2 0x3df7f55 12 0x1360203040133012f012d06]⟩,⟨2,0xff0213754c881af0d6,0x1001010210011,[.raw 2 0x1f77df5 36 0x2ac3a019637019634019633122b0d2901821a01f0193c183c1008b315013b0139013606]⟩,⟨2,0xe52de630dc95d995850,0x1101000210001,[.raw 2 0x177fdfd 35 0x1af3b01963a4b39323864377d334b310b2b01260a19140e01fa0c0196190127020604]⟩,⟨2,0x89c6f84f31c62eb0e3c,0x201001011011,[.raw 2 0x3f7dd75 21 0x131020304193b193a1933012b01263224320c190f]⟩,⟨2,0xc062337eb14194c9a7a,0x1010210100110,[.raw 2 0x1df77d7 10 0x133022404012d020304]⟩,⟨2,0xe6f558513519afff77e,0x1011010210001,[.raw 2 0x1d77dfd 13 0x1933012b01281907013b020104]⟩,⟨2,0xb9a665a928f55338fb4,0x100100211001,[.raw 2 0x37dfd7d 26 0x553b5f3a55370a32082b5f27041e2e12041001c8130133020604]⟩,⟨2,0x686beed399226c6ba8a,0x1012010100110,[.raw 2 0x1df77d7 8 0x13302012d020304]⟩,⟨2,0x4698e051477a7e5b3d2,0x110101201100,[.raw 2 0x35ddf5f 36 0x13b013901360602ac3a019637019634019633122b0d2901821a01f0193c183c1008b315]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3620.length) := [(0x85a0681de6607778acfc,3,13),(0x18f5d8cfba13d9123866,3,38),(0xbb663a1cac206f4f592,3,40),(0x3012345c9c6fd0a15e50,6,29),(0x893f538029f88b44b16,6,40),(0x11c843ab1e1ca4e4c044,6,41),(0xb81589c53aa891d8ede8,12,14),(0x348d709edcbe21c73a48,12,15),(0x46912149289137f88ddc,12,16),(0xb7419318538973e0b40c,12,33),(0x5d660ba3c1af45d7b2e,13,43),(0x541169d05a64e5bc152,15,43),(0x4cf849e2f5e27c4308c0,16,36),(0xc884522e901f511262,16,43),(0x74b92e148aa93774feec,16,55),(0xc44ca63d339990d139c0,16,59),(0x2e856777d18c7db507e,17,43),(0xd940a32463c5481ffb8,18,43),(0x97cdba0e17448b851a,18,49),(0x3c6892e87002a6a0e30,19,43),(0x43e79b6aa9de55f5fd34,21,39),(0x1f04c3fcdf75090f8c7c,21,49),(0x2a8f8f73c85e9290671e,22,39),(0x42d0340ef3303bbc567e,22,47),(0x75e8471727e3ae32926,23,39),(0xee9f17bfc89265abb28,23,51),(0x32393fbb18ea5d51996c,24,25),(0x95553d8113e533a14638,24,57),(0xca531a82378661296f7e,24,59),(0x14ae74f4cacd52a9173c,25,32),(0x309c126ef6d0655de5ec,25,49),(0x62061b9c776d9368f98c,25,59),(0x8d6088ed1665eebd8714,28,36),(0x4ef0865c889910524e2e,29,49),(0x36afe1c15dc767265ece,29,57),(0x79966258fbc8baebda6c,30,36),(0x5356e547115194fc9cf2,31,54),(0x2c717f64b0440e96876c,32,36),(0x58b49005a03c168b514,32,43),(0x3d38f5e7614380da5e1c,32,52),(0x397af899e16bb257c01a,32,57),(0x8c53a7c52cf33b415fa2,32,58),(0x163ba03237e770ab5cc1a,32,59),(0x48529f3c37eb5a7030f2,33,47),(0xacc66b61f9366d2c0b54,33,48),(0x25d7acc2e6557aff1a18,33,59),(0x9f596a2ea64632edcc8,35,43),(0x76bc94756a71d16df89,38,57),(0x4d35203e54eafaa0dd66,39,39),(0x3cb6c9053854900ff30,39,40),(0x3f9f40be55b7cbede4,43,43),(0x2fcb9da314532f6dca9,43,50),(0x7b24761d0d582033974,43,54),(0x5ffcd9c717e47d1628e,43,55),(0xf4b05558746d8fea8ac,43,58),(0x176cf81175ad805571eb8,47,49),(0x4238069961d0bcb96307,47,55),(0x410951cab1f570ac57eb,49,57),(0xace7c0132771f70ada54,49,59),(0x1289d0842dcd0f22bbef,50,59),(0x78093460335e8546e687,52,52),(0x7ab96437bc2672efc98,55,55),(0x189b51cb7deb492dda4c,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3620 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3620

namespace W113Vega13.C08.N3623
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3623
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3623.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0xf9ffd898118049a10b44,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x317149da97b0e5d8e4ac0,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x4dd75ec8d26f1821fc95a,0x110201011001,[.raw 2 0x35fdd7d 12 0x13b02013801330131022408]⟩,⟨2,0xb58c3e6b440dae52bf3e,0x120101011001,[.raw 2 0x37ddd7d 6 0x13b02013302]⟩,⟨2,0x4b0082f34e7f4174a66f4,0x102001010011,[.raw 2 0x37fddf5 10 0x13102013b0138013306]⟩,⟨2,0x416afc74f0e49299c3cc,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013802]⟩,⟨2,0x11eb7470c7f33e0524d5c,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224020c06013002]⟩,⟨2,0x52e324bcc6319f62e1ad0,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x302634426b22fb56828,0x1001010120110,[.raw 2 0x1f777d7 14 0x13a013301310224020c0a013b02]⟩,⟨2,0x26c3b4983d5b6a5b6a83e,0x1001210100110,[.raw 2 0x1f777d7 12 0x13801330131022408013b02]⟩,⟨2,0x340bf09a50b2a31ef4fe4,0x210011000111,[.raw 2 0x3df5fd5 10 0x1350201380137012e06]⟩,⟨2,0x79372bbf22fc2426f640,0x110010000112,[.raw 2 0x35f7fd7 13 0x136021934012b012832061909]⟩,⟨2,0xd9dcd1cbe1984781a018,0x100101210001,[.raw 2 0x37dddfd 12 0x12d02240223060133020304]⟩,⟨2,0x279071751909472121f6,0x1001010100112,[.raw 2 0x1f777d7 23 0x3239193819341933022b022a141914160a117d13013b02]⟩,⟨2,0x170cc72a106193109dad8,0x100100211001,[.raw 2 0x37dfd7d 25 0x193b193919371934192d012b01281927322332130133020604]⟩,⟨2,0x4a34a21ceb25e0482ba8,0x210011001111,[.raw 2 0x3df5f55 12 0x13502030401370133012d06]⟩,⟨2,0x6afd428bb79612f77164,0x1001100111002,[.raw 2 0x1f5f57f 11 0x1934012b01281907013502]⟩,⟨2,0x48cb8a271e99464f2298,0x1201100111000,[.raw 2 0x1f5f57f 10 0x1380137012e06013502]⟩,⟨2,0x13c19a625f013391a4528,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x1097ee5abd8c34c03b580,0x1010210100110,[.raw 2 0x1df77d7 10 0x133022404012d020304]⟩,⟨2,0x230194c494a681a7c0d0,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013102]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3623.length) := [(0xb90936088606ce87c27c0,3,13),(0x821f291371f6ab9a9858,3,38),(0x3773bd2c394c88c0fd8,3,40),(0x58c9f7aaf41a302ddf08,6,38),(0x6333ec0b47c97f3fd210,6,40),(0x4cc0f2a9c6afa21e5d864,6,41),(0x1842239b62b5312b7c960,6,42),(0x3d29eca90e1734c406db8,12,13),(0x398cc96d01d2f83e75488,12,14),(0xd1378fabb62a5ee4ae70,13,13),(0x1fbebf5e8aa562cae0c28,13,14),(0x9a48f08d9826589bb1c4c,13,57),(0x4442b2982bd036b2c6000,16,47),(0xcaab035ca791ef0228b6c,16,57),(0x9275eb771c11555d837fc,17,55),(0xa1ccbeb2571b56cce388,18,32),(0x38cb9e02d0e3587ce9b0,18,43),(0x2b4b74f5e9f378b913538,18,49),(0x25ea06ad161b3f6ebee40,18,55),(0xdb4ab0bad39d9d5c5148,19,47),(0x37c37afe2e9a4c6f50cdc,19,55),(0x46a6aba1b4cc9f2b54818,20,20),(0x201d85d8841686df0a2fc,20,39),(0x3e01b43e92988cf1b528,21,57),(0x40c2ce9d8edad35a41828,23,32),(0x24af5d0ce9b7af8e15f14,23,46),(0xb9bc6e1c36f6977b16b0c,23,51),(0x11b951f2bed2befbc6394,23,58),(0x66631c37ea866dacb4160,24,25),(0x26c3ecc057c195c1683f0,24,58),(0x210621d339c3c14c572c,25,38),(0x15e2a3989b04f9d9ef518,25,52),(0x538b04466c8086dff900c,25,57),(0x258aad2c03063954bd1e4,26,47),(0x1956b0f3831e97be7d328,26,55),(0x1b8dc83569d1d70d4dc94,26,57),(0x23867379f572fab4f3738,28,32),(0x4c245273a84b8a08e23bc,28,47),(0x2283784b76355deb1c170,29,49),(0x971bac96a38e3270eec1c,30,57),(0x2af234e438c0df578640,31,32),(0x3daf793b80ec98bd8b690,32,32),(0x166ff46179bc673e5700,32,40),(0x2916fbeeb1ffc4a40b28,32,42),(0x4eec5a6b9d3a1d408d154,32,52),(0x1e3f5790e6aeae61ff6b4,32,56),(0xb6cd9a73988df5882d028,32,57),(0x2aaf3e3c0b05ea69fb690,33,47),(0x3419bc769eb9075716c88,33,57),(0xc5d237497d2e63a5a9ce,33,59),(0x2b204e39fb6c03a03fadc,35,43),(0xc90cc918b1d3bb29ac18,36,38),(0x72542b85138d20ee9f34,38,52),(0xc1d68485c64db18d4970,39,40),(0xb8bace71bb7b933fd7c36,39,56),(0x1e9ca5f9357d24b8f114,40,43),(0xf224c657f73347d50159,40,59),(0x4b2b698d6f694a350fbc,41,52),(0x1889925e9f4cb0f296b0,41,57),(0x815ca428428c5f6b2a6,42,43),(0xf8246f18f5e9a7f879a2,43,45),(0x4f901dcb1ddb1c5b95fe,43,47),(0x13aaed2b82ab813c57ae,43,48),(0x65c32e61c806997f0ce4,43,52),(0x448538029cca27879cc6,43,55),(0x20b10898caba917077804,43,57),(0x17bb2509592b863aad83b,43,59),(0x61fe63327a27fd3b10f1a,45,49),(0x2ad82323d6df7bb355364,49,49)]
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
theorem conclusion : AffineWireTree.Solves t3623 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3623

namespace W113Vega13.C08.N3624
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3624.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,45525,0x110101211001,[.raw 2 0x35ddd7d 33 0x193764307d2f062b012801c82432200a1f0a1e0a1d321c32160a1502931b013b02]⟩,⟨2,8719,0x110101210001,[.raw 2 0x35dddfd 14 0x12d02240223020a08013b020304]⟩,⟨2,0x2bb62,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,13488,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013002]⟩,⟨2,0x1e963,0x1000120111100,[.raw 2 0x1fdf55f 10 0x13a0224020c06013002]⟩,⟨2,76258,0x110101010021,[.raw 2 0x35dddfd 10 0x12e022404013b020304]⟩,⟨2,23806,0x110101011021,[.raw 2 0x35ddd7d 10 0x12e0224020306013b02]⟩,⟨2,28055,0x100101211001,[.raw 2 0x37ddd7d 12 0x12d02240223020308013302]⟩,⟨2,57696,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,26736,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,10216,0x110010000112,[.raw 2 0x35f7fd7 13 0x136021934012b012832061909]⟩,⟨2,63947,0x110011000112,[.raw 2 0x35f5fd7 11 0x135021934012b01281907]⟩,⟨2,3700,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909013102]⟩,⟨2,0x18c5e,0x1001010100120,[.raw 2 0x1f777df 10 0x13b02012e0224020306]⟩,⟨2,3284,0x1001010101120,[.raw 2 0x1f7775f 10 0x13b020304012e022404]⟩,⟨2,0x1bf2f,0x1002010100110,[.raw 2 0x1ff77d7 10 0x13b02012d020a020306]⟩,⟨2,4732,0x102001010011,[.raw 2 0x37fddf5 8 0x131020138020a04]⟩,⟨2,0x1bb9b,0x210010000111,[.raw 2 0x3df7fd5 22 0x1360264341931642f4b2c042801261e111e0d029311]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3624.length) := [(14155,0,0),(27112,0,1),(26905,0,2),(26985,0,3),(28328,0,4),(27019,0,5),(27093,0,6),(27047,0,7),(27146,0,8),(27185,0,9),(27054,0,10),(27083,0,11),(26868,0,12),(13643,1,1),(27415,1,2),(27467,1,3),(27114,1,4),(27437,1,5),(27343,1,6),(27453,1,7),(27570,1,8),(27397,1,9),(27430,1,10),(27277,1,11),(27320,1,12),(13716,2,2),(27518,2,3),(26995,2,4),(27371,2,5),(27339,2,6),(27510,2,7),(27750,2,8),(27592,2,9),(27471,2,10),(27200,2,11),(27523,2,12),(13710,3,3),(27051,3,4),(27403,3,5),(27449,3,6),(27404,3,7),(27430,3,8),(27454,3,9),(0x4f64ed,3,10),(27430,3,11),(27439,3,12),(0x103668,3,13),(0x1fdac,3,22),(0xac7e6,3,31),(42906,3,40),(0x10c136,3,46),(0x16fcdb,3,47),(0x8c108,3,48),(0x11502e,3,55),(14169,4,4),(27188,4,5),(27087,4,6),(27043,4,7),(26935,4,8),(26963,4,9),(27070,4,10),(27147,4,11),(27100,4,12),(13621,5,5),(27438,5,6),(27418,5,7),(27578,5,8),(27591,5,9),(27454,5,10),(27379,5,11),(27445,5,12),(13714,6,6),(27437,6,7),(27387,6,8),(27465,6,9),(27399,6,10),(27416,6,11),(27486,6,12),(0x5974a,6,13),(82677,6,29),(23320,6,33),(0x67724,6,45),(0x8259f,6,49),(0x286ee,6,55),(0x2713b,6,57),(13642,7,7),(27373,7,8),(27434,7,9),(27343,7,10),(27492,7,11),(27169,7,12),(13504,8,8),(27038,8,9),(27363,8,10),(27568,8,11),(27538,8,12),(13541,9,9),(27427,9,10),(27662,9,11),(27609,9,12),(13669,10,10),(27437,10,11),(0xcfc50,10,12),(0x67e04,10,29),(27265,10,40),(0x1dcec9,10,45),(0x7a794,10,48),(0x2dd78,10,52),(13638,11,11),(27525,11,12),(0x41b33,12,12),(0x128178,12,35),(0x64944,13,36),(3904,13,40),(0x4389f,15,36),(9082,23,43),(0x2aab7,23,55),(0x35ed6,24,47),(67359,24,55),(46890,25,36),(19205,25,43),(0x2f910,27,36),(7666,29,43),(0x8003a,29,47),(0x5cc96,30,36),(0xcc51b,32,35),(0xe3b07,32,36),(11670,32,40),(0x20c9f,32,48),(0x18fd6,32,52),(0x1c4c8,32,55),(0x93b61,33,36),(79119,35,38),(0x1b4de6,35,56),(0x22cfb,36,38),(90604,36,39),(62640,36,43),(0xc1822,36,53),(0x1a6bc,36,58),(0x5be48,36,59),(19626,38,47),(7413,38,52),(347,39,40),(33097,39,43),(0x9eeca,39,52),(0xed2a0,39,56),(12441,40,46),(539,43,43),(24852,43,44),(11320,43,47),(51352,43,48),(91581,43,55),(0xbb078,45,47),(63877,47,47),(0x17f61d,47,52),(68559,48,48),(64865,52,55),(87987,52,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1358,![4,-24,6,0,-7,40,0,13,1,1,-6,-36,-3]),(1686,![11,7,22,0,-11,17,0,0,-39,-40,-1,18,15]),(1452,![10,0,-15,0,2,-7,0,20,1,1,12,-8,40])]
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
theorem conclusion : AffineWireTree.Solves t3624 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3624

namespace W113Vega13.C08.N3625
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3625
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3625.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x67979dae4d36f6982beb738,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0xa3c75bd7465758c2be7650,0x110011000211,[.raw 2 0x35f5ff5 11 0x135021934012b01261907]⟩,⟨2,0x2db4b7b8624a30d8bb88630,0x110201010011,[.raw 2 0x35fddf5 29 0x193a05390f31052f012b1927282402210a200e1d02190a0d5019013802]⟩,⟨2,0x1a6fdb28e0a4bb670a224d0,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013802]⟩,⟨2,0x641cc472c7e8ec9af7c1650,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x48369f8f8e86a30bd76d300,0x110010000211,[.raw 2 0x35f7ff5 13 0x136021934012b012632061909]⟩,⟨2,0xd83b39980360cdc8a2d84,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x427c920ec4b71d31234c48,0x1110201010001,[.raw 2 0x15fddfd 15 0x193a012b0126190701380131012706]⟩,⟨2,0x196043b324bfe39e7966238,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013002]⟩,⟨2,0x2d4f0313c8e37bcdb36770,0x100101011021,[.raw 2 0x37ddd7d 10 0x1310224020306013302]⟩,⟨2,0x11eb9a15faec33cf9f622f0,0x110011000112,[.raw 2 0x35f5fd7 11 0x135021934012b01281907]⟩,⟨2,0x2de989c373b9e568142b18,0x210011000111,[.raw 2 0x3df5fd5 10 0x1350201380137012e06]⟩,⟨2,0xde6391982e95eb3e961c70,0x1012010100110,[.raw 2 0x1df77d7 8 0x13302012d020304]⟩,⟨2,0xe48f45fd6bea659ac53c90,0x100101211001,[.raw 2 0x37ddd7d 12 0x12d02240223020308013302]⟩,⟨2,0x9e4a394c217b9d30c1330,0x1011010100120,[.raw 2 0x1d777df 10 0x1330201310224020306]⟩,⟨2,0x1b32d908a2877fc1aeb290,0x1011010101120,[.raw 2 0x1d7775f 10 0x1330203040131022404]⟩,⟨2,0x19f31caf2fda844992e0ab8,0x100101210001,[.raw 2 0x37dddfd 12 0x12d02240223060133020304]⟩,⟨2,0x1044a658532f7e8c3a75ad8,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13302012d02240223020308]⟩,⟨2,0x1f34abdf246b45e191cda60,0x1010210100110,[.raw 2 0x1df77d7 10 0x133022404012d020304]⟩,⟨2,0x33a175ee3c738ff53d98ac,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x1c1560870b69a5ae1920b98,0x210011001111,[.raw 2 0x3df5f55 12 0x13502030401370133012d06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3625.length) := [(0x1ad81dbce517b985e2b5f770,3,13),(0x89729f089a2eba443ed8f50,3,31),(0xf9e62be000070ce8fdbc70,3,33),(0x16fff2aee608bc57665c168,3,38),(0x193fb409736adc8393bab20,6,38),(0x4f803d67e494b3771577898,6,41),(0x4754192649285e9db00f98,13,43),(0x43a000ddfd7b1981bb3d590,13,48),(0x8755ef3f29b00493c1a7d98,13,58),(0xc0b5d8698a40609f010580,14,25),(0x762bbdc2dbb858c028b66c8,14,58),(0x4a9d396290ba16a6c1e1940,16,35),(0x2a69fa8d6453cb32a04eb2,16,43),(0x794fd38c3bac63906e0d520,16,57),(0x71e5d4cd11f20b4fb090e58,16,58),(0x1dd15c9ad0d45dd2ae7b10,17,25),(0x4729aa2619d112c2daaab78,17,47),(0x5949e5c833a221e123a46d0,18,32),(0x467d0dc1c794c5431a0674,18,43),(0x9ee39580026d6981d75e1a8,18,47),(0x354d10b2f064243700e46d8,18,49),(0xad7d988acf602a24eaade78,21,57),(0x3caa41acb23e6fcdb181b00,22,39),(0x3960fc72881297bbba779f0,22,57),(0x289323132b89073984fa558,22,58),(0x3748ddd9aa992177ed00148,23,39),(0x6bca91de4d0ed840b20f50,24,24),(0x88e62f4cca6830f9cdf170,24,25),(0xfd3f24d075446a14b5260,25,38),(0xd44df04fc53d3119a1f838,25,45),(0x50f3cf25d725c11ff70de30,25,52),(0x12366c4448686bfb51617d0,28,32),(0x54ea21dd9ae60257c8cc2b8,28,39),(0x4deb2561421cab9020db1f8,28,58),(0xa823a7749bd0c5baf0d870,29,29),(0x16cd74bba5fac040d5f0510,29,45),(0x2c0e0c771f106e812108888,29,49),(0x23bd6bbcb622c6aa3295f30,30,32),(0x6490a5e6ca7341e253e06a,30,43),(0x2cfbc8b678231b4279bf800,30,57),(0x1a201cfe6cabe2550639b10,30,58),(0x7b96b891314e856f5d0bd0,31,58),(0x2e6c9e6861b6d24a6dc3570,32,32),(0x3f0088e5a67badc236e986,32,43),(0x6888d4cb3ce887be4363a70,32,52),(0xd5f76623f7d4afebbfd118,32,55),(0x8b004f735ba879fcf1cfbd8,32,57),(0x7690b99d4352298e5708180,33,35),(0x4bba89906f264d18cfb98a8,33,48),(0x6d42f630b5d9d2668d80bd8,33,57),(0x8d5c512dd7ff950b372d308,33,58),(0x18557d6fc33a7c5296f0b3c,35,43),(0x649b8ab3c34dab1fc37327a,39,39),(0x6ab1f6e3fcff49f925fae4,39,40),(0x7516766928e0d665ea7328,39,42),(0xadb490e3041ff0fd17bcb24,39,56),(0x2c84a6c06e03d87ca0e345,40,43),(0x8105616d2a22bbae2164e,41,43),(0x6ff290d25f1f4577430160,42,55),(0x41862a3fb08a71bbd5c45,43,43),(0x25bcfb95cda7ae17a10a055,43,49),(0x2ea6158bfd1235ae743ac4,43,55),(0x27348a6e817118de02e8243,43,57),(0x104abbc743f0180ba37908,43,58),(0x351a1f91ff85a69432b500c,45,49),(0x16155d315af4324e4e243024,47,57),(0xcfb6b2f6c5d126f910f9ff4,52,55),(0xc5b371c0018e4713ee9400,54,58),(0x42242ff8d057603cf8a0180,55,55),(0x404e3c83a0ea10363ef15dc,57,57),(0xe2a07ee5c7ab1e45a8cb338,57,58)]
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
theorem conclusion : AffineWireTree.Solves t3625 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3625

namespace W113Vega13.C08.N3626
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3626.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x318c732a13104de8c864,0x110010000211,[.raw 2 0x35f7ff5 13 0x136021934012b012632061909]⟩,⟨2,0xc36124efb828558355bc,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x13e2aac20a428ad6a166,0x1200100111100,[.raw 2 0x1fdf55f 25 0x143714361434142f012b0820081802110210080e2d15013002]⟩,⟨2,0x2b16e0d28ee3d6e8121c,0x110011000211,[.raw 2 0x35f5ff5 11 0x135021934012b01261907]⟩,⟨2,0xc5d5550a24511f6601e0,0x210010000111,[.raw 2 0x3df7fd5 22 0x1360264341931642f4b2c012804261e121e0d029311]⟩,⟨2,0xc34fa06e281c413632ea,0x110011000112,[.raw 2 0x35f5fd7 11 0x135021934012b01281907]⟩,⟨2,0x6386b0cf2a9accecc60,0x210011000111,[.raw 2 0x3df5fd5 8 0x135020137020904]⟩,⟨2,0xc8145a0d9dec865175a2,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x70c3a767a9c717223b36,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1934012b01261907013502]⟩,⟨2,0x66166849847f512972c2,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013002]⟩,⟨2,0x78ad25655d1a9624932,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x2bc73bb980c3db99cfca,0x100101010021,[.raw 2 0x37dddfd 10 0x1310224040133020304]⟩,⟨2,0xc6d6dce0b805f7183a1a,0x100101211001,[.raw 2 0x37ddd7d 12 0x12d02240223020308013302]⟩,⟨2,0x32c2707d29cfb399c7a,0x100101210001,[.raw 2 0x37dddfd 12 0x12d02240223060133020304]⟩,⟨2,0x4788c98bf262399fb380,0x110001020011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0xd06e89fb23f8cf6a0120,0x210010001111,[.raw 2 0x3df7f55 12 0x1360203040133012f012d06]⟩,⟨2,0x62ed7e4f046ab00724e2,0x1001100111002,[.raw 2 0x1f5f57f 11 0x1934012b01281907013502]⟩,⟨2,0x170526e47c026533eb30,0x211010000111,[.raw 2 0x3d77fd5 8 0x136020904012f02]⟩,⟨2,0xf9d5925eef6dc881fede,0x110001010021,[.raw 2 0x35fddfd 17 0x138020a340530021f0219041802100f0d]⟩,⟨2,0x1c81c0a81df03d258f44,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13302012d02240223020308]⟩,⟨2,0x1ae8651aa9f7e5d947c0,0x1011010101120,[.raw 2 0x1d7775f 10 0x1330203040131022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3626.length) := [(0x8fb2df72f41c6bc10a0a,3,38),(0x1078671558ab3a6c295e,3,41),(0x1c3816b47a4be8bec8dc,6,41),(0x72c64f69a65c074637cc,12,38),(0x1adcfc89138e28dfb3c82,13,56),(0x28890b29aedb21df7558c,14,56),(0xdabef435e0405f4e08ba,17,47),(0x1aeb01c7122d272123072,17,56),(0x2035a831bc6bd5749689c,18,47),(0x18b3b3bce763aefea5458,18,55),(0xd969553516ac11d52f68,19,52),(0x125c77a13a3ac4056a804,19,56),(0x969db16ce5dbe2a1c7b8,20,22),(0xaf651f85bee004acf28,20,40),(0x45d0ded00c098f68a8f2,21,39),(0xf46d78948970ceb84966,21,48),(0x45af0392351c0847807c,21,49),(0x5265d3b47eee30a3f40c,22,25),(0x23f711789a890bfa16688,22,55),(0x2d2eb365a226e65b4734,23,29),(0xe660ddeb2dfad21be5c,23,40),(0xbf9e3f234ea23b8ca72a,23,48),(0x137d840791a78a7f6fb8,25,28),(0x89e99c87873d06b9695c,25,29),(0x70228d14e7681928cfec,25,31),(0x420ee76da5c90b81e2a8,25,43),(0x19ea90c5e1eb3103f864,25,45),(0xdc77785d36b2509b6d8e,25,52),(0x100060227fd5f45c70290,28,47),(0xb7312ad882e3f0f722b6,28,56),(0x4b5976affbef36e37dc,29,40),(0x17e9d1003c22a3249c1a,29,44),(0x17ca2859b21a86e909c5e,29,45),(0x46b44aa7f848f1595f770,30,36),(0xb36ff6aa6159c53dd84,30,43),(0x7da60f6f66e0ab71cfec,31,31),(0xe8c7cd3c37657ef5d04,31,43),(0x1f1c616be3c64bfce439a,31,54),(0x18912243d302be6d83ac,32,32),(0x130858212881c2cccfda,32,42),(0x2a69ef5303c76d04a97f0,32,44),(0x55e1ec3a3fe342b7da40,32,45),(0x213da4fd072a1a6aeffe,32,49),(0x768aa8e2f82c69a7403e,32,50),(0x20cf8f0952316c455ae2,32,52),(0x27baa28d33ac1c6d6fa6a,33,55),(0x26b86811d7d1cfe07e650,33,56),(0x9b6a5e818eef147a95e,35,42),(0x37a2f0f0c7ce3a486bec,36,43),(0x44fdb6b20a8d0596af4,38,43),(0x1a990eac8ebbe0d2bfd3,38,52),(0x127cb2c5c938ef5e09c48,39,39),(0x30d10b14a74a378a0521,39,40),(0x1bdbf87d6f9293d7eb61,39,42),(0x43ff926ee1a2493839a,40,43),(0x421e3b21a396669eeb90,40,48),(0xbda9b708068022266f9,40,52),(0x33c7c13bd47ed21d5dad,40,56),(0x399bf04251e662d41d4d,41,52),(0x85ee502209a8fc1a43d,41,56),(0x589c03661f47981f65a,42,44),(0x11f1633f117fd3f7e383,42,49),(0x22bbbfbee5601dfe3f9,43,43),(0x106ce6b738ed74462d04,43,45),(0x6e7d6cbcecefd829b86c,43,48),(0xbab33321e022d5e48ef,43,53),(0xa75ea139b3489accb83,43,54),(0x9a5e625667aef0cf7bb5,43,55),(0x4521918999769c6fb9bfc,44,52),(0x103492eb84e0cfffce980,45,45)]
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
theorem conclusion : AffineWireTree.Solves t3626 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3626

namespace W113Vega13.C08.N3628
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3628
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3628.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x155525d37fa46a16848340,0x110011000211,[.raw 2 0x35f5ff5 11 0x135021934012b01261907]⟩,⟨2,0x165e671bc60e9031b98c4a,0x110010000211,[.raw 2 0x35f7ff5 15 0x1360219371934192f012b0126190b]⟩,⟨2,0x59b711800b95f7c93dcf2,0x110010000112,[.raw 2 0x35f7fd7 15 0x1360219371934192f012b0128190b]⟩,⟨2,0x238faff9427576704b91dc,0x210010000111,[.raw 2 0x3df7fd5 22 0x1360264341931642f4b2c012804261e121e0d029311]⟩,⟨2,0x15142d9a1775f233a29060,0x210010001111,[.raw 2 0x3df7f55 12 0x1360203040133012f012d06]⟩,⟨2,0x12dd9dd5922cc5f9880176,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x128a08399003733399cb50,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04013002]⟩,⟨2,0x3bac23653a7313ae1367a,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013002]⟩,⟨2,0x7a10ae889bddbc1f22990,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1934012b01261907013502]⟩,⟨2,0x4998c9806b37934a50f1c,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x252de983bfc339a89e080c,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0xf7b9dbba3a4fdfde5aba0,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x2139cdbf6ae393d1ebe4c,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013302]⟩,⟨2,0x6cc45b4916bd72ac1f626,0x100101010021,[.raw 2 0x37dddfd 10 0x1310224040133020304]⟩,⟨2,0x158bf02eaa21579aefc7de,0x100100111200,[.raw 2 0x37df57f 8 0x132020137020c04]⟩,⟨2,0x102e87a911bc66d3edfab8,0x100101210001,[.raw 2 0x37dddfd 12 0x12d02240223060133020304]⟩,⟨2,0xd6800dfacf6c4c0c6ed54,0x100101211001,[.raw 2 0x37ddd7d 12 0x12d02240223020308013302]⟩,⟨2,0x804746e37c89253a06020,0x110011000112,[.raw 2 0x35f5fd7 11 0x135021934012b01281907]⟩,⟨2,0xe38af1f837e154a0ebdf4,0x1001100111002,[.raw 2 0x1f5f57f 11 0x1934012b01281907013502]⟩,⟨2,0x144b2f3c6b72ccf2b518c4,0x110001020011,[.raw 2 0x35fdff5 24 0x13802012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x2ead1158e4bf97e3763bf2,0x110001010021,[.raw 2 0x35fddfd 17 0x138020a340530021f0219041802100f0d]⟩,⟨2,0x363049e5dfc798ae49db6,0x1010210100110,[.raw 2 0x1df77d7 10 0x133022404012d020304]⟩,⟨2,0xc00b6185055ce3a4e33fe,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0xf16c5bdbc2f72b2b7947c,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13302012d02240223020308]⟩,⟨2,0xa2374a2e512e235e18fc6,0x1011011000211,[.raw 2 0x1d75ff5 8 0x137020c04013202]⟩,⟨2,0x1a91e063ed73cbc52bd26,0x11010200111,[.raw 2 0x3d77fd5 8 0x137022204012f02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3628.length) := [(0x12b3f14ec309041d4b398c,3,13),(0x255fe4ca1146bbdaa6488,3,38),(0x1cf8a03a9849de3edc63ee,3,40),(0x4b2d445c2ab0a8826f850,3,41),(0x952801fc2eb5485675ccc,13,31),(0x4b13abab62a350633f92,13,43),(0x6da9d1765c1342f3f6fe00,13,56),(0xc8eb7ebc78d9fa04d1650,14,14),(0x384f99e3e088b47e78c1ec,14,56),(0x600634ac813a6450934b0,16,31),(0x4e9dd668c4301bda0d7bde,16,47),(0xb57246af3598001c143162,17,47),(0x1514438d1e465b494845b0,18,56),(0x1fdab817b1ecf651c09648,19,47),(0x13c20341035e9621ffc750,20,22),(0x92e4e8d3f6ff84d0895be,21,39),(0x432c38461cfc25971b100c,21,48),(0x6b9d007a7bc3a5ea80b18e,23,48),(0x5bcdcb6ee786ee6a5dcac,24,43),(0x279690665199a68059bac,25,28),(0x8a41a874aab14dd9a72bc,25,43),(0x3af12d11db19c0c3fc9b9c,25,52),(0x32b1472e795e6b0d67cede,25,55),(0x160e1cb28b62e300c93ff0,26,36),(0xbc7bf0a5fba19c2a695d6,26,47),(0x67635840ab90fae0fe22cc,28,47),(0x1db26ab2f0bc99175df1e2,28,56),(0x460534cbdfb0259344ad6a,29,45),(0x10c5a044b8d064022ea450,29,49),(0x94b263ffea54610dbd1d4,30,31),(0xfaa1858e2623d6bc565bac,30,36),(0x5c5ddbcc1676bbb5984c6a,30,55),(0x612f8d1518b72b337603c,31,31),(0x6ab7dfbe0156d288ce5b8,31,48),(0x5527653ffccc652304b0be,31,54),(0x413c33b490f2c22a0eaa8,32,32),(0x34bde14a3157e0785504e2,32,44),(0x21530b49435ca05182e448,32,45),(0x1083229190079e68c860be,32,49),(0x18784b1b849d281d50f1b4,33,47),(0x545783789a882844b6ffe4,33,49),(0x2cae3135ebeada50c1759e,33,54),(0x43c39ff6ee9b7b53a7447c,33,56),(0x3bcf4b910938a6baa067e,35,42),(0x149a079292fc9ab65e2d32,36,40),(0x447a15aff48c5781f5fc2,36,42),(0x1de9cdf06053f92dda33,38,43),(0x1de7a5c8849c535d5033f,38,52),(0x343439e6f44e3a3baa82a,39,40),(0x3643400442ad0f460931e,39,42),(0x1409cb4c70e456880dd46,40,43),(0x47e00300beddbde4d8c1f,40,48),(0x2c65070b8356f7523d663,40,52),(0xa584af808c59dc7bbd6ee,40,55),(0x218e459c392ff37ede474,40,56),(0x12aff8eefb450907d093,41,43),(0x5bd3afd72a0028b6e8a8e,41,52),(0x28f03984306a7cc17486f,42,45),(0x2a85665d37a1890fafaa2,42,47),(0x74f2013375cbe2cee7d36,42,56),(0x27bc728f6c99fe313f73ef,43,47),(0x79f87c3362bd9c3ff8af7,43,48),(0x2dc4f9b0cf73dd4f530d1,43,49),(0x1f6975562f1252acea9ced,43,54),(0x32a59bdc02cdbc20cb785,43,56),(0x7705d07d642fe4e8e575cd,45,45)]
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
theorem conclusion : AffineWireTree.Solves t3628 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3628

namespace W113Vega13.C08.N3630
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3630
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3630.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 26 → CachedRows.Data := ![⟨2,0x6f2bd879244430c540ec,0x110201011001,[.raw 2 0x35fdd7d 17 0x1939012b01281907013801330131022408]⟩,⟨2,0x6aa609098278121c9140,0x120101011001,[.raw 2 0x37ddd7d 11 0x1939012b01281907013302]⟩,⟨2,0x998b8cd0fe0e86a0f238,0x100100111200,[.raw 2 0x37df57f 8 0x132020137020c04]⟩,⟨2,0x106b416345d268317d5d8,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x1a994a80a540253f74c20,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x22854377d05f59b9b838,0x112011000011,[.raw 2 0x35f5ff5 11 0x130021934012b01261907]⟩,⟨2,0x167cbf077d08805b8dc24,0x102001010011,[.raw 2 0x37fddf5 8 0x131020138020a04]⟩,⟨2,0xb598b2a5c4b5787eb604,0x201001010011,[.raw 2 0x3f7ddf5 12 0x1310201380136012f020a08]⟩,⟨2,0x1268b8635dfbc1b32b60,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x56a7984b7fc933c6cc68,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013002]⟩,⟨2,0x4ea0b23ae0c30dbf3640,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x8f730a6fc5e98248e6f4,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xcf10989810d4c0ac2748,0x1100100111200,[.raw 2 0x17df57f 8 0x132020c04013702]⟩,⟨2,0x110c8053eba10f2b3170,0x210101001110,[.raw 2 0x3dddf57 19 0x139021938193619331931192f012b0128190f]⟩,⟨2,0x10ed8fee0580fb98f0618,0x110101001210,[.raw 2 0x35ddf77 21 0x139020d2b072a012602ac230a1a78183c0e02c50f]⟩,⟨2,0x9e59a11a43adf1503520,0x1001010110201,[.raw 2 0x1f775fd 21 0xd2b072a012602ac230a1a78183c0e02c50f013902]⟩,⟨2,0x1120a53fc7d42e7b753d0,0x210010000111,[.raw 2 0x3df7fd5 22 0x1360264341931642f4b2c042801261e111e0d029311]⟩,⟨2,0x3a1577b9125e3094e960,0x210010001111,[.raw 2 0x3df7f55 12 0x1360203040133012f012d06]⟩,⟨2,0x14b7d311fa8cdf0102954,0x110010000211,[.raw 2 0x35f7ff5 13 0x136021934012b012632061909]⟩,⟨2,0x91ab3cf03649ea1c4ec,0x110010000112,[.raw 2 0x35f7fd7 13 0x136021934012b012832061909]⟩,⟨2,0x1bbc4f4f1ccd8e308498,0x1012010101110,[.raw 2 0x1df7757 8 0x133020304012d02]⟩,⟨2,0x81d4fc512bf3a670700,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x1559858f78a767f63640,0x1001010120110,[.raw 2 0x1f777d7 34 0x323928365f330a322d31282f022b161926180210020e020d64191939012b01281907]⟩,⟨2,0x2d1b74c7824f600abb38,0x1011011000211,[.raw 2 0x1d75ff5 8 0x137020c04013202]⟩,⟨2,0x42ade9bc8049b72b58a0,0x1001210100110,[.raw 2 0x1f777d7 17 0x138013301310224081939012b01281907]⟩,⟨2,0x81b123c5629ec64e7a80,0x1011010200110,[.raw 2 0x1d77fd7 36 0x1330201c83901c8384b3401c83001af2f4b2d4b2c122b032802de2403f423141f02c519]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3630.length) := [(0x5d05145e965bcca94898,13,13),(0x1b63b0baf61753f32d7c8,13,14),(0x105b15437033dd7a2d04,13,40),(0x2dc0fce3047432739934,13,43),(0x20abfd35eade89c7c520,13,49),(0x14a03580dc64cec8a1fc,14,43),(0x3941d11fec7efa88dc50,14,54),(0x614daf258012d06403840,15,47),(0x5a36e98f049ec0157670,16,16),(0xc4b044d2d5d7f7121ab0,16,22),(0x209ec26ae8e767047b2c,16,43),(0xcdc6d2516f450f8d41c,17,43),(0xf306e4a0aa3c3e013f48,17,47),(0x1a8d36a62eb98cba3b14,18,43),(0x33968a91f0752e4cc99fc,18,49),(0x8f4bcac5026887145368,19,47),(0x2828a68c91ce0ec7f87dc,19,49),(0x1b431e8eb85dcea7aa018,20,22),(0xd6831657e295bf5f8200,20,23),(0xccafbcdbc7e8d0f6b328,20,25),(0x4dec36891d64f45c804,20,40),(0x52a61c76670ea55ac908,21,24),(0x1e0761a77a53514daf10,22,22),(0xd11987bf78c371cb540,23,29),(0x130871f18ed36bc2389a0,23,39),(0x12496bb355d12fee1240,23,40),(0x3a6603174b8bdb08a788,24,24),(0x8e12b1b80c5f40226828,24,25),(0x412154b38e16055884b4,24,43),(0xa2605324d83ac4302210,25,28),(0x2dc30aa23586d758a0,25,40),(0x29dd4ecc6e1b7f35dd7c,25,42),(0x110e557786dbbf7293910,28,47),(0x16b8fd26c1a64fbcc05c,29,40),(0x13e110703b1fef979d998,29,45),(0xca55385d1be202e07008,29,47),(0xcdb28b64026d0113e940,30,32),(0xf49df2131e6d608ea4c,31,40),(0x55657e516f76b7ce77820,31,54),(0x9708156969be1e64e560,32,32),(0x90f8cef02e2e153fe04,32,42),(0x50080cc8cd0da0bb5618,32,45),(0x7a2e8a22d15059e3986,33,40),(0x11401dc684062e27c75f0,33,47),(0x23669064b05a3e0e48,34,38),(0x1a588bbb2f5e6d1342140,34,43),(0x30a66cadca7233534074,35,41),(0x3a78783795c32fff98b8,35,43),(0x4c62bbfce73fc183c50c,36,42),(0x7217fc457836ee029a18,38,39),(0x6a41620ab4115746e7c,38,40),(0x18ad1d0370530adbd978,38,45),(0xb6fb04fbcea0d91a6386,38,52),(0xfbc2729ae1f27c88e6a,39,40),(0x5be133b1475d505e55f8,39,42),(0x10a351c5ae95ded6ee95,40,43),(0x5d35a1dff87cb601e182,40,55),(0x1c73182044541588ada9,40,57),(0x1abd541200def2732980,41,55),(0x4049c33d90b3603a7008,41,56),(0x3932ca9a0fabafeae38c,41,57),(0x1db446d93d5842e8e288,42,55),(0x47c9b0bbe8d227c56664,42,57),(0x22a0a3d90d6b13d243f0,43,47),(0x355a998f3d768e064898,43,49),(0x736ef4d1229f9aa4d940,43,54)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3630 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3630

namespace W113Vega13.C08.N3632
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3632.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x8240bc0,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x7066eec,0x100100111200,[.raw 2 0x37df57f 8 0x132020137020c04]⟩,⟨2,0x57cb8a4,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x32e359e,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1934012b01261907013502]⟩,⟨2,0x5863f79,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xc1f030,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x120bca0,0x1001210101100,[.raw 2 0x1f7775f 8 0x13802012e022404]⟩,⟨2,0x2f2d757,0x1001101111002,[.raw 2 0x1f5d57f 13 0x1934012b012832061909013602]⟩,⟨2,0xb2f3322,0x110020000111,[.raw 2 0x35fffd5 10 0x13602013a0138012f06]⟩,⟨2,0x2693bca,0x1011011020011,[.raw 2 0x1d75ff5 8 0x13a020c04013202]⟩,⟨2,0x5bec3,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x64e0382,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013802]⟩,⟨2,0x49837e1,0x1012010100110,[.raw 2 0x1df77d7 8 0x13302012d020304]⟩,⟨2,0xe53460,0x1012010101110,[.raw 2 0x1df7757 8 0x133020304012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3632.length) := [(0x1c9c5,0,0),(0x394ae,0,1),(0x39381,0,2),(0x39472,0,3),(0x392a4,0,4),(0x39333,0,5),(0x39590,0,6),(0x39417,0,7),(0x390fe,0,8),(0x3971c,0,9),(0x3949e,0,10),(0x396a0,0,11),(0x398ff,0,12),(0x1ca3e,1,1),(0x392f1,1,2),(0x394c8,1,3),(0x39424,1,4),(0x393f7,1,5),(0x394c2,1,6),(0x393c9,1,7),(0x390f2,1,8),(0x3988a,1,9),(0x392e0,1,10),(0x393d0,1,11),(0x39a0f,1,12),(0x1ca16,2,2),(0x39483,2,3),(0x39423,2,4),(0x39496,2,5),(0x394e9,2,6),(0x3960c,2,7),(0x394db,2,8),(0x39359,2,9),(0x394b5,2,10),(0x39339,2,11),(0x392ee,2,12),(0x1c9b0,3,3),(0x39424,3,4),(0x393d4,3,5),(0x393fa,3,6),(0x3931b,3,7),(0x39415,3,8),(0x393a8,3,9),(0x152c91846,3,10),(0x39556,3,11),(0x3936d,3,12),(0x1d52808a,3,25),(0x23406b35,3,35),(0x1cc23ac0,3,36),(0x39911f64,3,39),(0x8f9743,3,40),(0x1c456bc,3,43),(0x53fa9ca3,3,47),(0x7ddcb02,3,48),(0x26e469b6,3,53),(0x245841d,3,54),(0xe078a92,3,58),(0x1c996,4,4),(0x393cb,4,5),(0x395e6,4,6),(0x39485,4,7),(0x393c1,4,8),(0x393a9,4,9),(0x39594,4,10),(0x396f4,4,11),(0x39193,4,12),(0x1c9ed,5,5),(0x3954b,5,6),(0x39545,5,7),(0x3962c,5,8),(0x39038,5,9),(0x39637,5,10),(0x39621,5,11),(0x38ddb,5,12),(0x1c8c1,6,6),(0x39139,6,7),(0x394cb,6,8),(0x395b1,6,9),(0x3910e,6,10),(0x3914c,6,11),(0x3944b,6,12),(0x31a08c43,6,39),(0xa5c1fe67,6,48),(0x1a155c07,6,49),(0x32f42634,6,52),(0x1c916,7,7),(0x396df,7,8),(0x390d8,7,9),(0x39407,7,10),(0x393f9,7,11),(0x39072,7,12),(0x1c9e7,8,8),(0x393fa,8,9),(0x3967b,8,10),(0x39393,8,11),(0x391e7,8,12),(0x1c8d0,9,9),(0x393a5,9,10),(0x39ac7,9,11),(0x390b2,9,12),(0x1c991,10,10),(0x38f74,10,11),(0x39541,10,12),(0x8b9a318e,10,36),(0x3dfbd382,10,49),(0x1c529,11,11),(0x39e1d,11,12),(0x1cc76,12,12),(0x725168ae,12,35),(0x140dfa51,12,49),(0xe526b1,13,43),(0xd27899,16,43),(0x4448420,16,55),(0x3428b1c,20,55),(0x477bf01,21,49),(0x92e65d,23,43),(0x728fe68,23,47),(0xbd4a603,23,52),(0x19e8f3be,24,47),(0x2d48efe,25,32),(0xcf982e,25,43),(0x14d7ecb,25,52),(0x306fa7,28,43),(0xd371cb,29,36),(0x238ee7,29,43),(0x2c49592,29,55),(0x10268502,31,47),(0x2c63256e,32,35),(0x2d2f73c7,32,36),(0xeac1f6,32,48),(0x1a70c59,33,35),(0xab7a11a6,35,36),(0x30bcb205,36,48),(0x7787c56,36,55),(0x13c8f7e4,36,58),(0x1c6c498f,39,47),(0x26e433,40,43),(0x2442c0,40,55),(0x9ef704,40,58),(0x8eb43c,43,44),(0x352e6fe,43,47),(0x1478445,43,48),(0x4be4fb0,43,49),(0x813036,43,52),(0x29db868a,44,47),(0x413522c1,45,47),(0x163a7748,45,58),(0x2c73544,47,49),(0x4b0a117f,47,52),(0x9a1fd48,47,55),(0x2fa7d211,47,58),(0x2198950e,48,52),(0x1928615d,48,55),(0x4d1ea5c3,48,58),(0x1dd7664,52,52),(0x3067da66,52,58),(0x1c0a355b,56,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x2a5b93,![6,10,-4,0,-7,-19,0,-9,-10,-10,3,40,-7]),(0x106d2b,![14,-3,-17,0,1,-15,-6,24,-17,-6,6,11,40]),(0x21bc13,![14,28,-4,0,-11,-24,7,-6,11,-36,10,40,-22]),(0x3092a,![8,21,-8,0,5,-10,17,-29,-30,40,-26,22,3]),(0x10a1d8,![13,21,-17,-1,-3,-14,-4,-3,-2,4,4,5,40]),(0xbe729,![0,12,11,-15,-8,-5,-7,-32,-11,-4,-5,40,-12]),(0xc5a0e,![10,11,-8,-13,-8,-21,20,15,34,-40,20,9,-15]),(0x744df,![28,7,9,-2,21,2,-40,-27,27,-20,-22,-29,-5]),(0xb2bce,![18,17,-2,0,-10,-19,-4,-10,-15,-2,-3,26,40]),(0x5f95b,![0,7,-3,0,3,13,-12,0,11,21,-18,-40,32])]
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
theorem conclusion : AffineWireTree.Solves t3632 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3632

namespace W113Vega13.C08.N3633
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3633
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3633.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x31e9adab69fbfe4014,0x112001010011,[.raw 2 0x35fddf5 6 0x12e02013802]⟩,⟨2,0x110ab0ea0df97a070c,0x201001010011,[.raw 2 0x3f7ddf5 30 0x1310201af3a7d3607280826019624141f1e16141514143210280f03db17]⟩,⟨2,0x3875848ac775543978,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x4bf98b00eac8440d0c,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x245805e7d4976882e4,0x102001010011,[.raw 2 0x37fddf5 8 0x131020138020a04]⟩,⟨2,0x1eef203a6a1ca7a140,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0xfcf8bd3debc5958ec,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013802]⟩,⟨2,0x3baedc0f254ecaeb0,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013102]⟩,⟨2,0x41ae8202cb4d75228,0x1210110100100,[.raw 2 0x1dd77df 21 0x193a19361933012b012619253224320f0131020304]⟩,⟨2,0xdf53c56af7fbfa83c,0x1010110120100,[.raw 2 0x1dd77df 15 0x1933012b0126322419090131020304]⟩,⟨2,0x485fec741d1cc3a950,0x1001010210001,[.raw 2 0x1f77dfd 12 0x13902013a012e0127020608]⟩,⟨2,0x3b991537e7925dc370,0x1002110101100,[.raw 2 0x1fd775f 6 0x13802012e02]⟩,⟨2,0x22e867bf6016a2b748,0x210010000111,[.raw 2 0x3df7fd5 22 0x1360264341931642f4b2c012804261e121e0d029311]⟩,⟨2,0x572666286914c3c4c,0x1010210100110,[.raw 2 0x1df77d7 10 0x133022404012d020304]⟩,⟨2,0x16d8f6cab29f26aae0,0x1012010100110,[.raw 2 0x1df77d7 8 0x13302012d020304]⟩,⟨2,0xc7f1c8123efafc404,0x110101000112,[.raw 2 0x35ddfd7 14 0x13a0137012e0224080139020304]⟩,⟨2,0x2ff048456e7024fcac,0x110101001112,[.raw 2 0x35ddf57 14 0x13a0137012e022402030a013902]⟩,⟨2,0x193ec87df9db468368,0x100100211001,[.raw 2 0x37dfd7d 17 0x193a1931012b01281927190b0133020604]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3633.length) := [(0xcae8a4104af780dce8,3,13),(0x90472be4e6fbef89e8,3,20),(0x36ef424addf932ef8,3,22),(0x16ff19e81daec34cc0,3,23),(0x1713938f46170d88b0,3,26),(0x146e2a021f9ca5f60f8,3,31),(0xa477cc2145f7cfac0,3,38),(0xd3f65714547d538d8,3,40),(0xc70eba9999a06f8d8,6,26),(0x1916644c79c5649d930,10,13),(0xfb41f8892d947ffab8,12,14),(0xd84609e62f3c96fd0,12,22),(0x8d96a5777d2d6a9eb0,13,35),(0x78dcb036c4ba4bff8,13,48),(0x7662c562b744119d90,13,58),(0x120b342b15257ebc2c,14,43),(0x99907c21ddd1c013b4,16,58),(0x6c455c0c987f7e252a,17,47),(0x28719826c7d6c5a8658,20,55),(0x61d0eee96f4a15fda,22,43),(0x67d92f4ae6919fe4c0,24,35),(0xff8e557c60476de4,24,40),(0x6e918ce812add43b6,24,43),(0x5409c0db7d40d10efe,24,47),(0x285ff333951bece6edc,24,55),(0x1e2a48cc539fc0dbdd8,24,58),(0xc18d43d615a77bb350,25,35),(0x142e18fe294308e60,25,40),(0x101c99c0ca395b7fb8,25,48),(0x4d4339c92c6ae1daa0,25,55),(0x6899cb7528f4415d4c,25,58),(0x540bbe78760163b56,26,43),(0xc22bbe4d11dbfbdbaa,26,47),(0x12dcc94e877a7587e,27,43),(0xbfe970fee4e61703a6,27,47),(0x6e38ea5648716dbb44,27,55),(0x7ea0cab7758777adf0,28,36),(0x3be42b7f23067e5010,29,32),(0x6274955773663cf080,29,36),(0x565b3496456c8927a8,29,49),(0x91c4386b8e4984151c,29,55),(0x1142a85652e0529883c,30,55),(0x76cad2be19091b2fc0,31,36),(0x27ef2fd7b0f17e3018,32,32),(0x1dd03c03cd562a1380,32,36),(0x75091324728eea7444,33,55),(0x17221254c2abe011f00,33,58),(0x13a9ec71994c1c1b0f4,35,53),(0xeb350e67674428bc,38,43),(0x185f15161c66737e07,38,47),(0xce832a9e24664dce2,38,55),(0x19caedf986303a9382,39,40),(0x4cc51cfbf58486e7ea2,39,58),(0x153b501ff64569036,40,43),(0xe7fe2b1464adae0af,40,47),(0x9d1e4548597ca9c58,41,55),(0xca4fdb4dfd3c598a8,42,47),(0x9ffde578ef38bf61,43,43),(0x13b2701f72f524aa9b,43,45),(0x45f8fad62841f7002,43,48),(0x16c42c2a10d61dbb23,43,49),(0x4e470fde45c8f33a4,43,54),(0x8d492e9a1d6c257aa,43,57),(0x8d6d3f7744ad930d52,46,49),(0x8edcf65df00e5df6b0,46,53),(0x1cfd64443553e6978d3,47,49),(0xd28ec9e4198c0a51d0,47,50),(0x11628c419d9004793a6,47,54),(0xac7aa6a21d9fee1d4e,48,49),(0x148047a9b961eda8e42,48,53),(0x3b698d8510561ccc8,49,49),(0x6c4870553f3939e7fa,51,58),(0x113ba2702f3ec1dc10c,53,53),(0x24636a01bef30b3b974,53,54)]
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
theorem conclusion : AffineWireTree.Solves t3633 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3633

namespace W113Vega13.C08.N3634
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3634
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3634.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x775d4984dd700951a,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x210e6ffd199500bae,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013002]⟩,⟨2,0x529f1fafc00dde10,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x355f20e30cc6f5fee,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x233448dcece230178,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x7ffe47f0089b47f68,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x63d1576e65bbc46f0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13602013502]⟩,⟨2,0x1bdf678bf3468ad86,0x101001020011,[.raw 2 0x377dff5 13 0x13102012b19270126320c1909]⟩,⟨2,0x3b12de83252f9c992,0x1001100111200,[.raw 2 0x1f5f57f 11 0x1934012b01261907013502]⟩,⟨2,0x4fe318ae58e7403a,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040133022404]⟩,⟨2,0x1a209f43039cf5fa2,0x100101211001,[.raw 2 0x37ddd7d 12 0x12d02240223020308013302]⟩,⟨2,0x423c83e0cefb4cd4e,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x82d81e6a6450df96,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x5a271d3938758adc4,0x110012000111,[.raw 2 0x35f7fd5 6 0x13502013602]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3634.length) := [(0xb587b9e37025effb8,3,13),(0x1c6f6bc3136655e504,3,16),(0x15b9a68e0c55fc804,3,22),(0xa8abfd3740950a014,3,33),(0x3784f5a74aef3834,3,40),(0x22c2a4167a232d9a,3,41),(0x251ec188d93a64c3cc,3,47),(0x21a29dca8ee3e5684,6,40),(0x45324f1ecee253ef8,12,13),(0x1647d2524472c86fe8,12,22),(0x165514cbe2ee5826,13,43),(0x80da9007ff258e77a,13,46),(0x31d05a4436753c3b0,14,32),(0x7465c086b4dbc2e0a,14,53),(0xcc0f631a928ff99e,16,43),(0x10c39fdc5bb1500de,16,47),(0x4938832f7b5453d78,17,35),(0x9eeeb6073d3be5254,17,49),(0x1678dc5225d0d8d0c,18,43),(0x348d1b0b440e53ae,20,43),(0x31f6afe82810b908e,20,54),(0x1b5a91f4ca764fd70,21,24),(0x5adeaa2b530d8b00,21,52),(0x11cea091bf8ad0960,22,32),(0x30fef9813fefa210,22,43),(0xffc15df327d682724,22,47),(0x1dffc19368fb0231a,22,51),(0x35858888f9d3250fa,22,54),(0x21a8271210c1a966fc,24,35),(0x19793ba35cb674480,24,36),(0x1ad8ecaa5ef863c3c4,24,54),(0xb3192cb064ad0dcee,25,48),(0x5efccd0c937bc4c86,25,49),(0xbd8dc70476aac124,26,43),(0x5138c2475ff1057a,28,43),(0x140702c873cd61e1cc,28,54),(0x1ed686b01f7eb954,29,43),(0x66ef65d23f9d410b2,29,49),(0x1aa0fed76dc5466a26,29,54),(0xe9e52a2b9688169ec,31,36),(0x63d44a037b1cf06be,31,53),(0x936f43ad284d5a7f8,32,34),(0x1913938f48777d1324,32,35),(0x51624558ce23b0c,32,40),(0x154d3e0609b0c5fc,32,42),(0x9a0695afd583fd428,32,45),(0xd923448054bbd6be2,32,48),(0xaed7409d9b55d3a9a,32,50),(0x92f256a9343f0d810,33,35),(0x48b1e7d9688048428,33,47),(0x16766725f42c01200e,35,50),(0x5c5a886897343d8bd2,35,52),(0xa93d015a884857ab58,36,50),(0x19bb489c369b2a16,38,43),(0x1ded1c27e2e5808b78,39,39),(0x623e3ccb7085f66,39,40),(0x1400f3aafce2d54bb,39,42),(0x12b4c000a994835dd6,39,45),(0x1d08fc641d8fd1f68b,39,48),(0x2144e5a4ca1388ce,40,43),(0x52c3e229ed0caaf7,40,47),(0x123f50c3ac2035615,40,51),(0x51452a826014dd74,40,54),(0x6f4011a9ce18824,41,43),(0xbbe201a0a210049f,42,49),(0x1801ff5c53663329b,43,48),(0x3e16a06f1b18413b0,43,49),(0x539806a381daaf81cd,45,53),(0x3f279c22493f876b0,45,54),(0x91b147140e27a57ca,46,47),(0x47615b4a9776e7405d,47,47),(0x2b2f429f508ac07477,47,48),(0x50cb57694f6903639,48,51),(0xe490f1e27fb8d4d82,48,53),(0x5b120fc7c1e8a4f4e,52,52),(0x1db7534c91bf1ccefe,52,54)]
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
theorem conclusion : AffineWireTree.Solves t3634 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3634

namespace W113Vega13.C08.N3635
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3635
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3635.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1ec5896c138171a598,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x48bfad9e1d085d240,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013002]⟩,⟨2,0x97e43fed50856c37a,0x1101001210001,[.raw 2 0x177ddfd 31 0x2ac35193102ac2f02932d0d2b072a01260784230a1201b40e04f115012702]⟩,⟨2,0xf7cd411f06fe5700,0x1101201010001,[.raw 2 0x177ddfd 24 0x5f35322f5f2d022b6424021d021802123c0e019613012702]⟩,⟨2,0x119449737bb01a26ea,0x1002100111000,[.raw 2 0x1fdf57f 8 0x135020130020204]⟩,⟨2,0x1602b6bb68968349ea,0x1001200111000,[.raw 2 0x1f7f57f 27 0x135020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0xb6016f4fa96155c86,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0xb885a082cc9debd40,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x285f4a88b30641cda,0x1211011000011,[.raw 2 0x1d75ff5 8 0x130020c04013202]⟩,⟨2,0x4661a0ad90ab9338c,0x101001020011,[.raw 2 0x377dff5 13 0x13102012b19270126320c1909]⟩,⟨2,0x73900ead83fecf368,0x112011000111,[.raw 2 0x35f5fd5 8 0x130020204013502]⟩,⟨2,0x7ee4106936f8f7524,0x110211000111,[.raw 2 0x35f5fd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3635.length) := [(0x517826082c15d2001c,3,13),(0x2821ba2d165530b564,3,16),(0x203062c64184c7c74,3,21),(0x22fbf9f32d4b856338,3,33),(0x2aca666d61484d0dc4,3,47),(0x7f2648580fd55b8a8,6,22),(0x6e8ae9a20fd47ed9c0,6,28),(0x50c0eb84267ebef688,6,29),(0x5edf58f7f5e9e976e,6,40),(0x9783a4b1d2c400f9c0,12,22),(0xc4c6e8ec44b01f6c0,13,13),(0x10a6c136181effee4,13,33),(0x1360ae872c36ea6f8,13,43),(0xdc68bc7f16c6e25d2,13,47),(0xad52246de97c8118,14,43),(0x2efa4babb671b9f76,14,49),(0x250cb7d6f372a6a60,16,43),(0x1d44f80854897309c,16,47),(0x3f5b20b724d11263e0,17,35),(0x15bfacdc7364c7b60,18,43),(0x116c9ed5ce9f183a48,21,24),(0x2979f8fe3c448dbe2,21,51),(0x5f7df92f9078d40da,21,52),(0x1039a8f2d9038d43b8,22,47),(0x1277e23bcb945de1ea,23,39),(0x28b29a539aa4c15f2c,24,35),(0xed0489348031046b2,24,48),(0x3f7020c9668fc16cd8,24,53),(0x1add038ef51fe8cabc,25,49),(0x327156bf91150892b4,25,53),(0x43941872bb02af8668,26,35),(0x43941872bb02af8668,26,36),(0x1f31e96ddd32b2dba,26,43),(0x2ac80cfcc6c2c596,27,39),(0x119d1e835e215d564,27,43),(0x17a08866e9eed47018,27,49),(0x104309d0d9b952647e,28,39),(0x1f2dda5c9861a7cc4,28,43),(0xbb40a99bdebaf1646,28,51),(0x864c2d81cb7e9eea,30,43),(0xd4492aa1133a1746c,30,49),(0x38d0e3a9eec53fee4,31,36),(0x364afb6d9ca79e949e,31,39),(0x9201ce6f01923826,31,43),(0x40b81b29402e381052,31,47),(0x125ea24db4e56a48a2,31,49),(0x4df2c5570cb74b2154,32,34),(0x1a06af4842bb7ad080,32,35),(0x82231dce94fae65c,32,40),(0x12b5d79e352854f1a,32,42),(0x186109b1aad0f3c10e,32,49),(0xd1cfad110403cc5c6,32,50),(0x32fe42f64f53b9e1c,32,51),(0x262832e690bbca9e88,33,35),(0xf3167c676db7588aa,33,49),(0x38199e3b6bb81e385a,33,53),(0x6c42dfd1306da6d9c2,35,50),(0x65f7fb3b46ce6d1876,35,52),(0x12dcdcdef35c83658,36,38),(0x4c167d4587c0d724a,36,40),(0x18193f34f8bc96882ca,36,50),(0x2572c586be785c2a4,38,53),(0x5de22d6ef43b5e330d,39,39),(0xbe71037ff53896fb,39,40),(0x69ce31f403817c6bd,39,42),(0x1e802476d08bbc029c,39,48),(0x33551be31f0bdeb8,40,43),(0x17d67b21c2b96036,41,43),(0x151dd98c419a87789,41,49),(0x2f23e7da7b2fe1cc0,42,49),(0x86698693900b4767b,43,48),(0x2e8e89e702f88cfae,43,49),(0x4f35fbe6251af3f4bb,46,47),(0x3add3bf9d7cb095bff,47,47),(0x2b4b5bd648baa27906,47,48),(0xc2c007ea5f408f9309,48,51),(0x1100c2176fe1652ead,52,52),(0xff0e85baaf4a0813ab,53,53)]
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
theorem conclusion : AffineWireTree.Solves t3635 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3635

namespace W113Vega13.C08.N3642
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3642
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3642.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0xfb681249c8952b5c0,0x1101201010001,[.raw 2 0x177ddfd 10 0x137012f012d06012702]⟩,⟨2,0x4f307bea335988c90e0,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x2a31818435f11ca47a0,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013302]⟩,⟨2,0x9c9e676da383b3b29e0,0x210010000111,[.raw 2 0x3df7fd5 10 0x135020137012f012c06]⟩,⟨2,0x6546cf89ce86874c4a0,0x210010001111,[.raw 2 0x3df7f55 12 0x1350203040133012f012d06]⟩,⟨2,0x6ddb6f690bcd7fc42a0,0x1101001010021,[.raw 2 0x177ddfd 10 0x1370131012f06012702]⟩,⟨2,0x23432646d84fb633930,0x101001010021,[.raw 2 0x377ddfd 23 0x13102143a0f38142f012b1e24021f0616121402103c13]⟩,⟨2,0x39c1adc8855ac364950,0x101001011021,[.raw 2 0x377dd7d 10 0x1310203040133022404]⟩,⟨2,0x3846165dfe83b91ea40,0x100101010021,[.raw 2 0x37dddfd 10 0x1310224040133020304]⟩,⟨2,0x1ec3070e36563034450,0x100101210001,[.raw 2 0x37dddfd 12 0x12d02240223060133020304]⟩,⟨2,0x22b19a1c5ca6c0219f0,0x100101211001,[.raw 2 0x37ddd7d 12 0x12d02240223020308013302]⟩,⟨2,0x2bd925ac0dc92901a00,0x100100111200,[.raw 2 0x37df57f 8 0x132020137020604]⟩,⟨2,0x4e11001509377ef8e20,0x101002010011,[.raw 2 0x377fdf5 6 0x13102013902]⟩,⟨2,0x17f479e3b5ed50da400,0x1012010100110,[.raw 2 0x1df77d7 8 0x13302012d020304]⟩,⟨2,0x1adeea5629271375ce0,0x1010210100110,[.raw 2 0x1df77d7 10 0x133022404012d020304]⟩,⟨2,0x96027132d05192ecd60,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370132012f06013002]⟩,⟨2,0x244eb929980f70e0cf0,0x1011010000211,[.raw 2 0x1d77ff5 8 0x137020132020604]⟩,⟨2,0x2fc0d8bf7b11f4b5310,0x1011010001211,[.raw 2 0x1d77f75 12 0x137020304013a0132012d06]⟩,⟨2,0x28bd2901a181cd43e80,0x1000120111100,[.raw 2 0x1fdf55f 25 0x143a05380f35192f012b1e24021f1818021614033c15013002]⟩,⟨2,0x7b3ede150da22366a0,0x1011010121100,[.raw 2 0x1d7775f 15 0x1933012b0126320319090131022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3642.length) := [(0x3f7b7e60a185ee7ae40,3,13),(0x2516963f7dacf2ddd50,3,38),(0x429db266d0886343700,3,41),(0xf9939cab2c286e1750,3,42),(0x115cb0ee763e86447b2,13,43),(0x548e40bc5301b020a0,13,49),(0x1f0bb8ca40d0110f4e0,14,56),(0xa5c0fc4605dbd90f500,15,36),(0xb417d05dc5f6f7f60a,15,43),(0x5101d9ee26b1a25f38,16,43),(0x9433ba9c1c115993e40,16,47),(0x1a0299a6a0b7852358e0,17,47),(0x1a1646ed36e1f90200,17,58),(0x1d44f90f4535750d5c0,19,49),(0xa89a3eb6bcdbf352160,19,58),(0x1c7c0488a53a81dc8580,20,57),(0x1d01a46afad742fb580,21,25),(0x6266411e7f1d846bf00,22,58),(0x47f0b6abe05189c57a0,23,48),(0x1f0b3f80119130e9e00,23,49),(0x1c9e2b83fb9950ae200,24,29),(0x12ddf0f97ef1e7d3080,24,31),(0x13bef797840653c4740,24,32),(0x461b156c34e63aa900,24,33),(0x70d9149747202673720,24,45),(0x55ac9b9d6e433073ba0,24,49),(0x386a77a8147c30d6f00,25,31),(0xfae31412dc4cb59400,25,43),(0xc5240ba95f566999c60,25,55),(0x180d7fc7606689c5c80,29,29),(0x1aba84864ef65400a40,29,32),(0xc3e2dcd82322be0c2a0,29,44),(0x1f7b0c4dd9d5791c5b20,29,45),(0x1fad81682ed7f24da80,29,49),(0xb69ad5783fef144dc0,29,52),(0x48841b0b731a27745c0,29,58),(0xc9a69dca0c5ef7da080,30,36),(0x326e061b8e3205c501c0,31,52),(0x16f19c8b3acc8e4361e0,31,56),(0x1f6d02493912a56b80,32,32),(0x5ace276c6faced79560,32,47),(0x4cd9bf07513c739e460,32,52),(0x139d727727f8d3a67960,33,47),(0xc894b7200365a83b240,33,49),(0x32dba284a48a0020da,35,43),(0xbd320b56aaf846880,36,38),(0x68b344af4efa2db26c0,36,42),(0x2c68cd4b66909b4c280,36,53),(0x5a93d07c8b8a3589c020,36,54),(0x61398bee37917cded,38,43),(0x30c01cf56ba9807b0a0,38,58),(0xd2136a031707070be50,39,45),(0x14546e95e57d77830bc0,39,48),(0x360c9b1f81bbef77dc,40,43),(0x7e4ea8fb8d4bb70e9,41,43),(0x8310a61c8c53cea870,41,49),(0xcc8919a948a1410c4,42,43),(0x284890c7d0f4703c5b0,42,49),(0x2c5d41d08e5757cd0e0,42,58),(0x59e2eeb364988f8e0a6,43,47),(0xeaf30da376fe5e90b1,43,51),(0x37762cb7e5fd9e59f6,43,52),(0x584f34875cc3a19c75,43,58),(0x1cd79920efcc0f6fad00,44,45),(0x30e0ce277d8e0fb4b960,44,57),(0x4269d8f6fe80be40dcb0,47,47),(0xbc396c9eb51f8baad50,47,50),(0x1abede78a8cc8fdf8970,47,53),(0x76ee2099ac11942d8e0,51,57),(0xafc64d98a0388985610,52,53),(0xb54a439c9fc162a2e60,54,57)]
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
theorem conclusion : AffineWireTree.Solves t3642 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3642

namespace W113Vega13.C08.N3644
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3644
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3644.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 19 → CachedRows.Data := ![⟨2,0xac25b6c0c9453326768c,0x120101011001,[.raw 2 0x37ddd7d 10 0x13b013a013906013302]⟩,⟨2,0x22e5882944a392ac6d750,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0xc2c32f2808e513b21cd4,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0xa0c0490435ac5b9b55e6,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0xabbef18bee813606fc14,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x7e8d56ab4524318eae42,0x101002010011,[.raw 2 0x377fdf5 6 0x13102013902]⟩,⟨2,0x25385da41a252192e61c,0x201001010011,[.raw 2 0x3f7ddf5 14 0x13102013a013901350133012f0a]⟩,⟨2,0xdfa0e8113e4e4574c4c,0x101001020011,[.raw 2 0x377dff5 26 0x1310201e13b01fa390b2b01260a210a195a186e146e0f048d13]⟩,⟨2,0x7eaa534226618eee286e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04013002]⟩,⟨2,0xfa06b1ac3a2e4f5e5d78,0x100101211001,[.raw 2 0x37ddd7d 12 0x12d02240223020308013302]⟩,⟨2,0xba829fec71278c3e4b0,0x100101210001,[.raw 2 0x37dddfd 12 0x12d02240223060133020304]⟩,⟨2,0xaad1c2445785c666ba3a,0x100100111200,[.raw 2 0x37df57f 8 0x132020137020604]⟩,⟨2,0x65a477c5cb3620c2011e,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x1c1e330e8bac31104db8,0x1011010000211,[.raw 2 0x1d77ff5 8 0x137020132020604]⟩,⟨2,0x75b8a64d5ae8dec8cd52,0x210010001111,[.raw 2 0x3df7f55 12 0x1350203040133012f012d06]⟩,⟨2,0x27ffc2c79c4bc6da7644,0x210110001110,[.raw 2 0x3dd7f57 10 0x13802012d0223020c06]⟩,⟨2,0xb86b7d2b22d85055df80,0x1021010100110,[.raw 2 0x1f777d7 10 0x13302013b013a013906]⟩,⟨2,0x10e4731aacec06c1b5566,0x120001010011,[.raw 2 0x37fddf5 10 0x13b02013a0139013306]⟩,⟨2,0x506e50ff121ad5bd7b4c,0x110001020011,[.raw 2 0x35fdff5 26 0x13b02012a02290128022614210a1f1e1a66180a140a11029815]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3644.length) := [(0x4f32e476b304673c54c8,3,13),(0x4ab71b78ae29aedb7f74,3,40),(0xb825f741ee530e484362,3,41),(0x6f867b13ce7a77385e7e,3,43),(0x7d1aee3ada286ee849a,6,41),(0x3ce2a0518c68dbbaf018,13,14),(0x5362577b306d41881b68,13,31),(0xd14252748b48fbf68970,13,55),(0x70800dfb35221e5f4d0c,14,14),(0x6b84eb000f6a6fc5214a,14,47),(0x130e598fce7e173bbb75c,14,56),(0x332a35e168115bc62ade,16,43),(0x25d394a6e902f7d16bef6,16,47),(0x13461bf90869ad20fcaa,16,59),(0x4cc1a8ee995e1ddcbcfb0,17,47),(0xe914ef76a98e9386b21e,17,49),(0x4a765003d6e9862b2bb2,18,49),(0xa6175ad0ac19e710b486,19,47),(0x69b63e946859c9fe9f1a,19,49),(0x8316c4b8726280a4ef04,19,58),(0xcc91c03f986795e40f40,20,22),(0x60c69838f6e8a7cee620,21,25),(0x2c8fdab515b332653c80,21,39),(0x686d0fb65faf874c0b8,22,23),(0xde153802071a0c154,22,43),(0x17fad0335fc0b4923924c,22,57),(0x774b2daee5a4d768c9e0,23,49),(0x27186a72642ca2a89702,23,54),(0x36dd652b5c0e6ced0ba4,24,32),(0x6aacd2bd39a7df409850,24,35),(0x57724ad53ef93393af4,24,43),(0xfd553744aa4ed1e49b7c,24,52),(0x77fe56db713d853e756,24,53),(0x7b6ec4b0070e06bd8de4,25,27),(0xf99083e6888e2bc78a94,25,31),(0x1a42d2e8fa1b1e95f52a,25,42),(0x2a49a9028289625b2050,25,43),(0x24b8bbad67b05c1829e,26,52),(0xd69e48a7566ed5a9bda2,28,57),(0x198cf311763f8741a93c,29,29),(0x2c4214386652e816f5934,29,45),(0x8c571e5dfed3879e909e,29,47),(0x74cc31408a10210a55f0,30,32),(0x71d80d8f785fd53103be,30,52),(0x3014926df853c0b1b254,30,57),(0x109afe9ca32d95f9b05e,31,38),(0x3b02b918cd511d38c6eb6,31,52),(0x3e1272772fec481b1284,31,53),(0x6a3603f4b47b327044776,31,56),(0xfa35dc75b450ddd0934,32,32),(0x8e9e72c9e0a9347ad56,32,42),(0xd96f02e88a1432217262,32,45),(0x3c576512ea1f083fe226e,33,47),(0x2f15952401c90c1799732,33,49),(0x1b45847c9b4dec837477e,33,59),(0x3905f0afe721dc840868,35,43),(0x74d7f2319f9f20997602,36,38),(0xc97e2e90a71199fe8c34,36,42),(0x2e07eac0cba59419ba04,38,57),(0xa1a7d37f0b8636b10a3,38,59),(0xb4fd0a28c48f37779b9,39,40),(0xf585bfabe20e6b0b999,39,42),(0x5c3b04e423d2aeb4e5,40,43),(0x36789f15c8d674b327f3,40,49),(0x3b63ff3b1ec4eb6bbcc0,40,59),(0x3443f3481486f04b6d3a,42,49),(0x35b52c218109bcf87e77,42,57),(0x2cb2fe564aeae22c40c4,42,59),(0xca3dcf8f13cc2701e2bc,43,47),(0x3eab36ad1fc0b9662fee,43,48),(0xe4940fd866b79462882e,43,52),(0x2fc6310c45b86e4ec94d,43,58),(0x1fb1c2d460cbe8227a4c3,54,57)]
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
theorem conclusion : AffineWireTree.Solves t3644 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3644

namespace W113Vega13.C08.N3646
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3646
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3646.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0xdd84bd6,0x1101001010021,[.raw 2 0x177ddfd 10 0x13c0133013106012702]⟩,⟨2,0x52a4cc7,0x100101211001,[.raw 2 0x37ddd7d 12 0x13c012d0127022308013302]⟩,⟨2,0x386fd13,0x101001020011,[.raw 2 0x377dff5 28 0x131027d394b384b334b2f0b2b0126142014183214140f140d01fa17]⟩,⟨2,0x5e03ed8,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013b02]⟩,⟨2,0x7ff362a,0x1101001210001,[.raw 2 0x177ddfd 12 0x13c0133012d022308012702]⟩,⟨2,0x4026ebd,0x210010000111,[.raw 2 0x3df7fd5 10 0x13502013b012f012e06]⟩,⟨2,0x6cd7b21,0x200100111100,[.raw 2 0x3fdf55f 10 0x13202013c0133013006]⟩,⟨2,0x2b235e4,0x1200100111100,[.raw 2 0x1fdf55f 10 0x13c0133013206013002]⟩,⟨2,0xb79bcf,0x210010001111,[.raw 2 0x3df7f55 12 0x1350203040133012f012d06]⟩,⟨2,0x216bd95,0x1011010000211,[.raw 2 0x1d77ff5 8 0x137020132020604]⟩,⟨2,0x58e3a3,0x100101111200,[.raw 2 0x37dd57f 8 0x132020604013702]⟩,⟨2,0x3b8f751,0x1012010100110,[.raw 2 0x1df77d7 8 0x13302013a020604]⟩,⟨2,0x2cf6b35,0x210011000111,[.raw 2 0x3df5fd5 12 0x135020604013a0133012f06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3646.length) := [(0x7a72a,0,0),(0xf4b7f,0,1),(0xf4c77,0,2),(0xf4cba,0,3),(0xf4e90,0,4),(0xf4b1f,0,5),(0xf4e7d,0,6),(0xf4f01,0,7),(0xf50e5,0,8),(0xf4e35,0,9),(0xf4ea1,0,10),(0xf4e20,0,11),(0xf4bd6,0,12),(0x7a6b8,1,1),(0xf4f24,1,2),(0xf4c45,1,3),(0xf4c73,1,4),(0xf4a42,1,5),(0xf4de2,1,6),(0xf4ff4,1,7),(0xf5296,1,8),(0xf4e74,1,9),(0xf4e5c,1,10),(0xf4d39,1,11),(0xf4aef,1,12),(0x15e94c44,1,60),(0x7a846,2,2),(0xf4c38,2,3),(0xf4b6e,2,4),(0xf4bd5,2,5),(0xf4dc9,2,6),(0xf4ecc,2,7),(0xf4f9d,2,8),(0xf4b19,2,9),(0xf4dae,2,10),(0xf4f43,2,11),(0xf4be5,2,12),(0x7a82d,3,3),(0xf4f6d,3,4),(0xf5157,3,5),(0xf4d66,3,6),(0xf4cb2,3,7),(0xf49a6,3,8),(0xf5164,3,9),(0xf4b33,3,10),(0xf4c02,3,11),(0xf5085,3,12),(0x10bd3dd,3,29),(0x1dd10ebe,3,45),(0x1bfeda91,3,48),(0x6aedf7b4,3,55),(0xa96c4f4,3,58),(0x7a71f,4,4),(0xf5089,4,5),(0xf4e4f,4,6),(0xf4caf,4,7),(0xf4abc,4,8),(0xf4ead,4,9),(0xf4dc4,4,10),(0xf4e6f,4,11),(0xf5052,4,12),(0x7a8c9,5,5),(0xf4d58,5,6),(0xf4db6,5,7),(0xf49d1,5,8),(0xf549c,5,9),(0xf4953,5,10),(0xf4ad2,5,11),(0xf5087,5,12),(0x7a6ae,6,6),(0xf4d48,6,7),(0xf4d62,6,8),(0xf4d79,6,9),(0xf4d47,6,10),(0xf4d66,6,11),(0xf4d41,6,12),(0x77bf6dc6,6,44),(0xb5b15277,6,45),(0xfc33f2d3,6,48),(0x1adb84f6,6,49),(0x7a676,7,7),(0xf4c8e,7,8),(0xf4a62,7,9),(0xf4e5a,7,10),(0xf4e7d,7,11),(0xf4dad,7,12),(0x4a31ac2c,7,49),(0x7a8a0,8,8),(0xf460a,8,9),(0xf52af,8,10),(0xf5000,8,11),(0xf4ae0,8,12),(0x7a7bd,9,9),(0xf4ce9,9,10),(0xf4c66,9,11),(0xf538e,9,12),(0x2ef9bde6,9,57),(0x7a7f6,10,10),(0xf4cff,10,11),(0xf4a69,10,12),(0x7a6fd,11,11),(0xf4ac0,11,12),(0x7a7fc,12,12),(0xa5905b3,12,43),(0x16028185,13,49),(0xcf88313,13,60),(0x2349ce6,14,43),(0x2e4ac85,14,49),(0x4cb7a99,16,60),(0xaf11f,17,43),(0x38cf13,18,43),(0x168e6227,18,49),(0x788725,21,47),(0x9029f1,21,52),(0x7de1e9c,22,57),(0xaf070b,24,43),(0x1f4e4d5,25,32),(0x7dbe62,25,43),(0xf935af4,25,55),(0x1fa722c,27,49),(0x35a2a94,29,60),(0x11ab9113,30,60),(0x24d8feeb,31,36),(0x13846af,31,49),(0x95e1bbc,31,52),(0x38cd003c,32,35),(0x2af458cf,32,36),(0x7e26d,32,39),(0x13d16a2e,32,49),(0x8172a94,32,60),(0x2dde43f,33,49),(0x1195db64,33,60),(0x8f50bd32,35,36),(0xb255c56e,35,39),(0x25046a9,35,43),(0xceafd19,35,47),(0x8d1ccb61,35,49),(0x327cc0ac,35,52),(0x17185603,35,57),(0x762a2a28,35,60),(0xa08d639,36,53),(0xa2b4be,37,43),(0x33af6a3,38,57),(0x1fa6a778,39,45),(0xe78fa8e,39,48),(0x1faae824,39,60),(0x4c5def,40,43),(0xd4d018,42,49),(0x23a62fd,43,45),(0x28c1869,43,47),(0x458eb53,43,49),(0xaeda11,43,59),(0x1d0921d3,45,47),(0x1a28407,47,48),(0x4d434c39,47,59),(0x447c0a62,47,60),(0x3a93bd29,48,56),(0x53f6bda1,51,57),(0x2fa1e864,52,53),(0x1fc9a299,52,59),(0x25eb63cb,52,60),(0x394ec6d,56,59),(0x14bb3a58,57,58),(0x11b879bd,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x7e1f5,![3,8,33,-2,-8,15,0,0,-36,-40,-29,25,5]),(0x295552,![3,4,-2,0,-1,2,0,-3,-1,-2,4,-1,3]),(0x26f1a,![16,25,8,0,-14,22,0,-17,-33,-40,7,18,18]),(0xcb28c,![29,34,-5,0,-15,-21,0,6,11,17,1,-33,40]),(0x8644c,![11,17,17,-29,-15,-39,0,7,40,-38,23,14,-31])]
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
theorem conclusion : AffineWireTree.Solves t3646 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3646

namespace W113Vega13.C08.N3648
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3648.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 15 → CachedRows.Data := ![⟨2,0x88be9b,0x1110201011001,[.raw 2 0x15fdd7d 16 0x13d013a013906013c013b0131022408]⟩,⟨2,0xe1e341c,0x210010000111,[.raw 2 0x3df7fd5 10 0x13502013b012f012e06]⟩,⟨2,0x7eb3de6,0x100101211001,[.raw 2 0x37ddd7d 14 0x13a01390131022402230a013302]⟩,⟨2,0x260ca88,0x1100101211001,[.raw 2 0x17ddd7d 23 0x2932f082b032a281f1e160a1532120a1002ac11013c02]⟩,⟨2,0x635e35,0x1101201011001,[.raw 2 0x177dd7d 14 0x137012f012d020308013c022404]⟩,⟨2,0xa13d12,0x1101201010001,[.raw 2 0x177ddfd 10 0x137012f012d06012702]⟩,⟨2,0x41f3d59,0x101001010021,[.raw 2 0x377ddfd 10 0x131020137012f012706]⟩,⟨2,0xbd868a,0x1101001211001,[.raw 2 0x177dd7d 16 0x137012f012d022302030a013c022404]⟩,⟨2,0x9ce756a,0x101001020011,[.raw 2 0x377dff5 26 0x131022d3d3239042b2d2702260221021912181614160f019615]⟩,⟨2,0x4230333,0x200100111100,[.raw 2 0x3fdf55f 10 0x1320201370130012f06]⟩,⟨2,0x3027ff1,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370132012f06013002]⟩,⟨2,0x464d5aa,0x1011010000211,[.raw 2 0x1d77ff5 10 0x1370201390132013106]⟩,⟨2,0x44f8d41,0x110201010011,[.raw 2 0x35fddf5 22 0x1963d062b012902ac240a213c1e781d03db0f013b02]⟩,⟨2,0x28a2973,0x1012010100110,[.raw 2 0x1df77d7 10 0x13302013a0139013106]⟩,⟨2,0x93eac5,0x1010210101110,[.raw 2 0x1df7757 10 0x137012f012706012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3648.length) := [(0x5c8d9,0,0),(0xb939c,0,1),(0xb948f,0,2),(0xb957b,0,3),(0xb963e,0,4),(0xb97d2,0,5),(0xb9582,0,6),(0xb90e9,0,7),(0xb966a,0,8),(0xb9404,0,9),(0xb91d7,0,10),(0xb9678,0,11),(0xb9c82,0,12),(0x5c915,1,1),(0xb9511,1,2),(0xb950f,1,3),(0xb9442,1,4),(0xb970e,1,5),(0xb951a,1,6),(0xb98ef,1,7),(0xb90c8,1,8),(0xb95be,1,9),(0xb91f7,1,10),(0xb967a,1,11),(0xb93cc,1,12),(0x5c86b,2,2),(0xb94a4,2,3),(0xb94bd,2,4),(0xb970c,2,5),(0xb94a8,2,6),(0xb93ba,2,7),(0xb96a8,2,8),(0xb966d,2,9),(0xb9704,2,10),(0xb9511,2,11),(0xb9247,2,12),(0x12725a0ab,3,3),(0xb952d,3,4),(0xb94ef,3,5),(0xb94b9,3,6),(0xb94e0,3,7),(0xb94ea,3,8),(0xb94ba,3,9),(0xb94e0,3,10),(0xb94cb,3,11),(0xb94f7,3,12),(0x3e35fee4,3,14),(0x111c1d96,3,32),(0x75a2ce5f,3,35),(0x6d54081a,3,48),(0x173ed936,3,53),(0xde37ab82,3,54),(0x9fd2658f,3,58),(0x72125979,3,61),(0x5cae7,4,4),(0xb93fe,4,5),(0xb94fd,4,6),(0xb9463,4,7),(0xb9748,4,8),(0xb96c6,4,9),(0xb96fb,4,10),(0xb91b6,4,11),(0xb965a,4,12),(0x5c92a,5,5),(0xb94ce,5,6),(0xb97ff,5,7),(0xb9370,5,8),(0xb93db,5,9),(0xb9484,5,10),(0xb9369,5,11),(0xb9470,5,12),(0x5ca72,6,6),(0xb94f2,6,7),(0xb94e3,6,8),(0xb94de,6,9),(0xb94d9,6,10),(0xb94e4,6,11),(0xb94df,6,12),(0x16bad8bf,6,14),(0x29d70a63,6,29),(0x1b8d3026,6,37),(0x8bf9df1e,6,47),(0x2f28bca9,6,51),(0x2dd99d3e,6,54),(0x1ba01851,6,58),(0x5c851,7,7),(0xb9589,7,8),(0xb8f73,7,9),(0xb9114,7,10),(0xb9b27,7,11),(0xb98af,7,12),(0x5c9ff,8,8),(0xb9763,8,9),(0xb9648,8,10),(0xb92e3,8,11),(0xb922d,8,12),(0x5c96d,9,9),(0xb9587,9,10),(0xb969a,9,11),(0xb9649,9,12),(0x5cc01,10,10),(0xb971f,10,11),(0xb9061,10,12),(0x5ca03,11,11),(0xb8ec6,11,12),(0x5ce6b,12,12),(0x30964bc,12,43),(0x14e2bfc2,12,57),(0x390c7995,14,36),(0xd56e827,14,49),(0x6f1182c,19,49),(0xfff9141,20,57),(0x5669308,21,61),(0xc7a14b7,22,52),(0x1358070,22,61),(0x901901a,25,31),(0x3a0c51b,25,35),(0x1365532,25,43),(0x2efbf1c,28,49),(0x16f04fe,29,49),(0x11cf123d,31,36),(0x2a6c4a21,31,47),(0x9dbdb,31,49),(0x213df52d,31,52),(0x34d1808,31,60),(0x1060972b,31,61),(0x3876df58,32,36),(0x111323c6,32,52),(0xbda5b1db,35,36),(0x589298f3,35,61),(0x86294528,36,48),(0x5814c363,36,53),(0x43f84a2b,36,54),(0x82dec269,36,58),(0x2b8b8ec0,36,61),(0xd988bf7,37,49),(0x74873,38,43),(0x1ee3519,38,57),(0x60ecb7f,39,58),(0x2a9f21,40,43),(0x1110634,42,49),(0x7c7b0ce,43,47),(0x2333ffa,43,48),(0x39e694,43,52),(0x5747ac,43,61),(0xd5e9db8,45,47),(0x15e32d9e,45,49),(0x555926,45,60),(0x1f8e21ef,46,49),(0x3284e87c,47,47),(0x399cf9c3,47,57),(0x8049a8,48,61),(0x274aed,49,54),(0x44020052,49,61),(0x1cc617b6,52,53),(0x3e967911,52,55),(0xff8343f,52,58),(0x1fc05800,58,61),(0x3187855a,59,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(0x6bb66,![8,0,-40,0,-3,11,0,-11,28,28,27,-22,-4]),(0x22755d,![10,6,-13,0,-4,-11,0,-3,-7,-7,8,8,40]),(0x197599,![34,38,19,0,-25,-40,0,37,0,0,22,-27,-18]),(64064,![13,13,1,0,-6,5,0,23,-25,-20,-40,2,37]),(0xdf21f,![18,-29,1,0,2,-3,0,40,-24,26,0,-23,-21]),(0x4edd3,![26,-18,-22,0,22,2,0,-24,18,19,0,-34,40]),(0x204bee9,![1,4,-1,0,-4,-2,0,2,3,2,0,-1,0])]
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
theorem conclusion : AffineWireTree.Solves t3648 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3648

namespace W113Vega13.C08.N3650
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3650
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3650.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x19c5ca23af47b6f7c5460e,0x110101210001,[.raw 2 0x35dddfd 12 0x12d02240223020a08013e02]⟩,⟨2,0x2c071b9bcc771299e979a4,0x110101010021,[.raw 2 0x35dddfd 8 0x12e022404013e02]⟩,⟨2,0xd0d53a04cacb21ba96bca,0x110101010201,[.raw 2 0x35dddfd 27 0x1963701962d072b012a012602ac240a2178203c0e02c513013e02]⟩,⟨2,0x1315020dbd26d75d784696,0x1001010101120,[.raw 2 0x1f7775f 8 0x13e02012e022404]⟩,⟨2,0x52f38b225f326359d8800,0x1001010201110,[.raw 2 0x1f77f57 12 0x13e02012d02240223020a08]⟩,⟨2,0x46209a1d2cd335dd37e804,0x1001010101210,[.raw 2 0x1f77777 27 0x13e0201963701962d072b012a012602ac240a2178203c0e02c513]⟩,⟨2,0x2dcee22baef001c4387858,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x43b44113d96584d402b310,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x2965d1351f44fb6e2068,0x101001020011,[.raw 2 0x377dff5 28 0x131027d394b384b334b2f0b2b0126142014183214140f140d01fa17]⟩,⟨2,0x1348a3659003f8d728c733,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x1363c074d0886e72ef9e09,0x102101011001,[.raw 2 0x37ddd7d 10 0x13a0139013106013302]⟩,⟨2,0x12257312f97923df9e651e,0x101200010011,[.raw 2 0x377fdf5 12 0x13a01330131022408013902]⟩,⟨2,0xfffaecd1fefc32d2f720,0x1012110101100,[.raw 2 0x1dd775f 10 0x13a0139013306013102]⟩,⟨2,0x37bb35162d9c2da9437446,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x2f665c6700930b6dd2919a,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04013002]⟩,⟨2,0x2609fb260c9548c443698,0x11010201110,[.raw 2 0x3d77f57 13 0x13c020304192f012b012a1907]⟩,⟨2,0x1f3328f9e8847b02bc4562,0x100101210001,[.raw 2 0x37dddfd 12 0x12d02240223060133020304]⟩,⟨2,0x39f518d8f84f2cd1e6e90,0x1010110121100,[.raw 2 0x1dd775f 28 0x7d394b384b334b2f0b2b0126142014183214140f140d01fa17013102]⟩,⟨2,0x63cfb96782f0ab1e24ee6,0x1210110101100,[.raw 2 0x1dd775f 14 0x13a013901350133012f0a013102]⟩,⟨2,0x26a82fd5b6d7a55e889b3e,0x1001010121100,[.raw 2 0x1f7775f 13 0x193e012b01261907012e022404]⟩,⟨2,0x16c6611ef9d56239069a6,0x1011010101102,[.raw 2 0x1d7775f 14 0x13a013901370223080131022404]⟩,⟨2,0x8f3814ac76235e54304ed4,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x22ae67f311317e8a170a62,0x100100111200,[.raw 2 0x37df57f 10 0x1320201390137013106]⟩,⟨2,0xcca69973d9c7e921c779a,0x100101111200,[.raw 2 0x37dd57f 10 0x1390132013106013702]⟩,⟨2,0x2cdbcb0db1028116049bf2,0x1000120111100,[.raw 2 0x1fdf55f 13 0x193e012b012632241909013002]⟩,⟨2,0x8ac67953af913a8194546,0x1010211101100,[.raw 2 0x1df575f 12 0x13902013a01330131022408]⟩,⟨2,0x1861575c7cd3bc79e53072,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3650.length) := [(0x40642a52b2ca1e779965f4,3,40),(0xd4f8b2229dad4409fff6f,3,42),(0xb58f5d53a399de4996a86,13,52),(0x2bb2d1f493d30a37185bf8,14,25),(0xc76e1a8ac29bee5bf7887e,14,52),(0x740193ce75ed93b226f634,15,47),(0xb73418c7238992f9941ce,16,43),(0x12cc0f21e0ec59cbeed229e,17,47),(0xc1c31d3eef871d1179262,18,47),(0x15130d9a388bd6c963234,19,43),(0x5830d338e1a0a3dcaadb0,19,47),(0x1283cd849231e62ba4ec56,20,57),(0x42363bda1db918456e362,21,55),(0x74382a025ad5615d38ffbe,22,55),(0x310485698e3e79c3a92292,22,57),(0x56b92ff03d3cb24fb047ac,23,60),(0xa6d85c201e7f08170252c,24,25),(0x33ed5ec5d6026bfbc0988,24,60),(0x3f2f7cbc2bf96bf5f1cec,25,43),(0x90fc971ac6c6abdd908c00,25,45),(0x40a970f9da99da1a7f9ca8,25,61),(0xba673ad3e778d125cd712,26,52),(0x8900e10de1917aca7ed5c,26,62),(0xed37bee5dc558dd829858,28,32),(0x86e25ae46a2a404e191f10,28,47),(0x9bfde1805ebd2de8671488,28,57),(0x7dd204c4d9f1873e39e838,29,29),(0x9b9e280790b9eae5d4a6b4,29,45),(0x732e9316cc91f6f2c187a0,30,36),(0x96e7036a67ed02f232b50,30,43),(0x184522a6cfb39adeeaa268,31,31),(0xe26f9298d951c6bc97a8c,31,33),(0xc7a987032d4932ea8b0652,31,52),(0xc7f2004e93099cd54b0f92,31,53),(0x43723469faba83470bcaf6,31,56),(0x12af0e23c03be25947f9c,32,32),(0x3520b560a03f8c3f4de40c,32,36),(0x9217ae8335e102a9776c,32,40),(0x6a85e179e3b67e3facda2,32,42),(0x23abc57254c0675f95b4dc,32,45),(0x83ae8786602c88fe8500e4,32,61),(0x2592c221281b9d4dd3d730,33,36),(0x196b50749eca70d2a579c20,33,47),(0xedbb9082d2fe1bc1744b2,35,38),(0x13a39a1e464d0f59a41ef4,35,43),(0x3f95b003003c679dfb9338,36,38),(0xd2b70fda6d4fe47f31dea,36,42),(0x64b5d885d922de0c917b2,38,52),(0x5650a4a76f7249f087ba9,39,42),(0x2f147a1c00f53cd9f15cd,40,43),(0x507b543b5b12291f1ccf3,40,60),(0x10f906ff9c37b117fcb0,40,62),(0x3885d559c9b8555c46c8,41,43),(0x45633ca9d7c89d40ca2a3,41,57),(0x11419a278648d9d8756bcf,42,47),(0x3609e91ac8c67bbc8d292,42,57),(0x5e4e5f7483bc1026a392a,42,62),(0x19c619d40333a105ce453,43,43),(0x264fe661faf6351634f7bf,43,47),(0x22ba2a150057107ae9f49b,43,49),(0xda1c2725bdd0e394ff82b,43,50),(0x31f3d2fb3890ce6699ace,43,52),(0x3983444e2d0d4f325c3469,59,60),(0x10b799cad888814742e557c,60,61)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 4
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
theorem conclusion : AffineWireTree.Solves t3650 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3650

namespace W113Vega13.C08.N3651
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3651
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3651.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 24 → CachedRows.Data := ![⟨2,0x309b08f2183a5f906,0x110201010001,[.raw 2 0x35fddfd 8 0x13e02013b020104]⟩,⟨2,0x8d7291cfdf839b54,0x110201011001,[.raw 2 0x35fdd7d 14 0x13e020304013b01330131022408]⟩,⟨2,0xbd9da3710ce71f7c,0x120101010001,[.raw 2 0x37dddfd 8 0x13e020133020304]⟩,⟨2,0x1b20c4f15b53ca94,0x120101011001,[.raw 2 0x37ddd7d 8 0x13e020304013302]⟩,⟨2,0x1eae372ae0048600c,0x101002010011,[.raw 2 0x377fdf5 6 0x13102013902]⟩,⟨2,0x4935fa8b33318c28,0x102001010011,[.raw 2 0x37fddf5 10 0x13102013a0139013306]⟩,⟨2,0x25f14b6d9da69808,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x9823cca183539938,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x36b6d07e79b3afe6,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x46d640cf5567f868,0x101200010011,[.raw 2 0x377fdf5 12 0x13a01330131022408013902]⟩,⟨2,0x11f1c6ad0c8a99d0,0x101000210011,[.raw 2 0x377fdf5 8 0x131022204013902]⟩,⟨2,0x32b19b29dbfc51168,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x6f95b7559e81443e,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04013002]⟩,⟨2,0x348ecfdcab371df36,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x6eb078716c703044,0x2110101100,[.raw 2 0x3fd775f 8 0x13d02012e020c04]⟩,⟨2,0x3c88b00a36c99dc4,0x12110101100,[.raw 2 0x3dd775f 12 0x13c013a0139060131020c04]⟩,⟨2,0x627165dda9653658,0x10110121100,[.raw 2 0x3dd775f 13 0x12b1927012619070131020c04]⟩,⟨2,0x1305e02ace6292a78,0x100101210001,[.raw 2 0x37dddfd 23 0x193e193d1931192f012b012a3224322332110133020304]⟩,⟨2,0xda85ac9dbed3595a,0x100100211001,[.raw 2 0x37dfd7d 14 0x13a022402230601390133013106]⟩,⟨2,0x146d481ded9a249ea,0x1021010100110,[.raw 2 0x1f777d7 8 0x13302013e020304]⟩,⟨2,0x317a9df191ec3a48,0x1021010101110,[.raw 2 0x1f77757 8 0x133020304013e02]⟩,⟨2,0x34d32a778c854b44,0x101000010211,[.raw 2 0x377fdf5 10 0x1370132013106013902]⟩,⟨2,0x3456bd5c4774e262,0x1201100111000,[.raw 2 0x1f5f57f 14 0x13a0133012f0601390135013106]⟩,⟨2,0x67ee4f5cacc38e68,0x1101000211001,[.raw 2 0x177fd7d 16 0x13a0223020c06013c01390131022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3651.length) := [(0xa70225956c7edd78,3,40),(0x365ecb4d6c618310,3,41),(0x19adca5865afd4e,3,42),(0x8fea0d558e700aec,14,25),(0x210b68045014c54c0,14,52),(0x1dda07f91ace3d40,15,47),(0x3241fd68be882cb98,16,47),(0x33874d59d98833fcc,16,53),(0x1ed7745e7f8730d20,17,47),(0x3a636832bbbaaf74,18,43),(0x5d1c9cb3bb68a9806,19,49),(0x107f3e131e1d32534,20,20),(0x32b873f4703dd0826,21,57),(0x35a24120bbc73d240,21,60),(0x12bd8854e0cb50dd0,22,32),(0x2880909e2fcfaf236,22,47),(0xae9aa95f6d1a21aa,22,57),(0x12eab703311f014d4,23,49),(0x36f9ea1e36e6c2f32,23,56),(0x399528d373c8001e8,24,25),(0x937ff1cf23500558,24,56),(0xe588ce6b580e3e1c,25,31),(0x25885f01ea4422be,25,55),(0x48b4311d4c88abee4,26,47),(0x1cbdb6b94c50fe59c,26,56),(0xe4ff003cbcaf8c36,28,47),(0x229725a371e30f154,29,62),(0xba63f196db9139b2,30,57),(0x13233b1f38f40c450,31,32),(0x88ccde9d4e672634,31,33),(0x31d59c5e26a734e66,31,49),(0x816e64271727ca378,31,52),(0x59b38885f7cd7e244,31,56),(0x62a17dc825975030,32,35),(0x299d5d6b2da6c798,32,42),(0xacce9dc8c0f62650e,32,47),(0x45084f218e933ffe,32,53),(0xb28c0bb413570f618,32,61),(0x152089dc10e08aa5c,33,47),(0x2499bab7b232e34e4,35,43),(0x1129ffc47a600edec,36,38),(0x5a573826713b5e2c4,39,54),(0x7654abe352bb700,40,43),(0x191985a0a4638f3d,40,49),(0x322242752933296e,40,55),(0x37f582a5f1feef15,41,49),(0x510f084696627e52,41,57),(0x393d4b5be52721f,42,43),(0xebd8067740a774cf,42,47),(0x1ec24022ab889ceb,42,49),(0xebffe94b6bb33bc,42,56),(0xe0fe74bb4e6f73a,42,57),(0x7832128012ebf7f,43,43),(0x15e78341e6d394a3a,43,47),(0xb9cf814ea6194cf4,43,48),(0x4fe788c95449d3c8,43,52),(0xec1bf34b91c6227a,43,53),(0xba61977de9be26,43,59),(0xf5a58d55b01cad7f,43,61),(0x8a8fd8823b7cfd4d,43,62),(0xda4d95c7a1fdc3549,47,50),(0x55092e37c506a2172,51,59),(0xc5a60b75f5429f5ae,51,61),(0x93c0e61aa6ac095c1,53,53),(0x8a567ba3ac591ea86,56,59),(0x396fd1278e382fb4e,59,60),(0x5942204ef94d1eb58,60,61)]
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
theorem conclusion : AffineWireTree.Solves t3651 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3651

namespace W113Vega13.C08.N3653
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3653
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3653.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x10ae83e977e23bac0f190,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013302]⟩,⟨2,0x6d6e6c1345d9cd2e3b9e0,0x100101211001,[.raw 2 0x37ddd7d 12 0x12d02240223020308013302]⟩,⟨2,0x35ed0574968752badcfb0,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0xeb0678997376e62f8dc1c,0x210010000111,[.raw 2 0x3df7fd5 10 0x135020137012f012c06]⟩,⟨2,0x79285293b61287952ee88,0x210010001111,[.raw 2 0x3df7f55 12 0x1350203040133012f012d06]⟩,⟨2,0x318f18585b539aa165c40,0x200100111100,[.raw 2 0x3fdf55f 10 0x1320201370130012f06]⟩,⟨2,0x308d3d97f01110b3930,0x1101001210001,[.raw 2 0x177ddfd 12 0x137012f012d022308012702]⟩,⟨2,0x259b463a83f2391934404,0x100101011021,[.raw 2 0x37ddd7d 10 0x1310224020306013302]⟩,⟨2,0x3d71d7249f1c7e16cedb0,0x101001011021,[.raw 2 0x377dd7d 10 0x1310203040133022404]⟩,⟨2,0x3e193a2ab2634469f02d8,0x1101001010021,[.raw 2 0x177ddfd 10 0x1370131012f06012702]⟩,⟨2,0x175b9fc9fc905f5c2d724,0x100101210001,[.raw 2 0x37dddfd 12 0x12d02240223060133020304]⟩,⟨2,0x8e8dab4ad7cd8898f8e0c,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370132012f06013002]⟩,⟨2,0x3f3cfde33fdf659200478,0x100101010021,[.raw 2 0x37dddfd 10 0x1310224040133020304]⟩,⟨2,0x2ec594d0379b14f8b72f8,0x100101111200,[.raw 2 0x37dd57f 8 0x132020604013702]⟩,⟨2,0x37ce4a7a2290ae4447ea8,0x1101000010021,[.raw 2 0x177fdfd 12 0x1390137012f060127020604]⟩,⟨2,0x68c1366239314c9d0430,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13702012c02]⟩,⟨2,0x3c2951ef2ca0b53ffde54,0x1011010000211,[.raw 2 0x1d77ff5 8 0x137020132020604]⟩,⟨2,0x2035e4d38f4ffaa5eea10,0x100100010021,[.raw 2 0x37dfdfd 12 0x13902240401330206020306]⟩,⟨2,0x18d3875f15f0d1bb29390,0x1010210100110,[.raw 2 0x1df77d7 10 0x133022404012d020304]⟩,⟨2,0x116fafd4d859af9a725c,0x1012010100110,[.raw 2 0x1df77d7 8 0x13302012d020304]⟩,⟨2,0x5cc8874227db235fb5f30,0x110000020011,[.raw 2 0x35ffff5 26 0x13a0203261421141f1e192e180a170a150a141411500601a515]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3653.length) := [(0x34d71ec07a9f9d6e75fb0,3,13),(0x6a769812195db8f948ee0,3,40),(0xba2230374bc7bffa2118,6,38),(0x3b1933b293306fd3db880,6,40),(0x8ce5ef84de7e0f737a2e4,6,42),(0x7273d97a5af3ca3fc1c4,13,49),(0x3699551db6389e173e42c,13,55),(0x3b3de83ca3e2bb2e2ba8,14,24),(0x7764866fb40f012c5f538,14,49),(0x1d025d774c1840e4f26c,14,52),(0x1fd47efbfc416d7bc36a,16,43),(0x1473295bb3c895c5c19268,16,58),(0x2d1b9b4401f7d7a6e66b40,17,47),(0xb74e8b6c6e493ad27b7d8,18,36),(0x80e7710f2e0169494cd04,19,47),(0x30806285d986068b875fc,19,58),(0x2ae5fcc06f5be5f1b73fc,22,52),(0x10be5a254695f8826461d0,22,58),(0x144c25c9cc17db9eecc7c,23,54),(0xa10d7821cc8fe53da9250,23,57),(0x1128cb802c8b28c716198,24,24),(0xcec40bd0e945b92865560,24,31),(0x9db44699071a1acdee58,24,43),(0x332208abe5a4484cbb918,25,31),(0x5349b5867eaff914b818,25,42),(0x1a306a74cddb127c6d9b0,25,43),(0x560f2c4f5f11a483c3b80,25,53),(0x4177b21b62e3da18c06ec,25,55),(0x3bc9cb8044cff6fbbf81c,25,57),(0x2a4c0cf95fdb30c2e58f8,26,52),(0x4a743ca0c922c459e1730,28,36),(0x4952ae28df72f2d991a14,28,39),(0x148f83b3a3ac2176c43c0,29,29),(0x77ba6640ae7f22593a98,29,32),(0xe2df6b0d4f6fe7a4e804,29,44),(0x20662b782edc7a9d3663a0,29,45),(0xb9540861a3e8bdfccbb74,29,49),(0x258b33c25a360707867078,30,36),(0x1b2e5c297d9b4ddf0b4cc0,31,49),(0x38f88652d1bb5f4c009400,31,52),(0x2405c10769edc7ddbd04b8,31,56),(0xf64220879d756eb85c10,31,57),(0x81e7583eb3cbe3f91e98,32,32),(0x639350a966de989740284,32,44),(0x992bfe6e52b56e238958c,32,45),(0x152e6eb7f583612874060,32,47),(0x22453e1d3998fc558b1618,33,47),(0xc5e0f3cb0b4be9e590e48,33,49),(0x854e0bc56fe5f2977fc54,33,57),(0x14a9c98855761be470df9c,33,58),(0x57a27fd79c970a3e4c04,36,40),(0x670cb856b32d3f969a54,36,41),(0x5a6bda09cb6f2a5dba894,36,42),(0x268ff4a5ca92845865970,37,43),(0x911dba7556816653d87a,38,45),(0x3c763a1ab4e102f2d790,38,49),(0x2ab5aadaa9b61eca7ed2,39,40),(0x1045658f59a698c9ab9da,39,42),(0x1e9f809d552558f489ab,40,43),(0x1eafdd0bfa5b40886a844,40,58),(0xa8120e11580d04510d4a,41,58),(0x407230ed3da957af713e,42,58),(0x7b1ce8448b1bb3abed9f7,43,47),(0xeba568d8db41344a5d6b,43,48),(0x239fcb8bf09eac54f316,43,51),(0x37030c3dd13378911b3e0,43,52),(0x18a3aba32dfe2008a15cc,43,55),(0x4b9faed6d7ae4a44eb98,43,56),(0x381a2e3b0dd6ea2633b6b,43,57),(0x183e5c57c7c93afc27ca22,47,47),(0x7dd23fffa4f3221704234,47,54)]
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
theorem conclusion : AffineWireTree.Solves t3653 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3653

namespace W113Vega13.C08.N3655
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3655
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3655.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0xc30d5c40c9cc16ecb2,0x120101011001,[.raw 2 0x37ddd7d 6 0x13b02013302]⟩,⟨2,0xd996c57d70fcaed1d13c,0x110201011001,[.raw 2 0x35fdd7d 12 0x13b02013a01390133022408]⟩,⟨2,0x3e0d276d17267f925df0,0x100101211001,[.raw 2 0x37ddd7d 12 0x12d02240223020308013302]⟩,⟨2,0x140cd33482e57267b242,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013302]⟩,⟨2,0xc16e3be3fce2e00923a,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x800598f93901c6de5544,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x3ff46d3bbfa7eb0cc4fe,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x259a3cb5a102fed1eb70,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x1dc6c900e3aa0d00c564,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x8b21370c07fa6670fd70,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x21b9a653688a2980d3d8,0x210010001111,[.raw 2 0x3df7f55 12 0x1350203040133012f012d06]⟩,⟨2,0x98653b9e6811b65db90e,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x358a03ba9b030eebce5c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04013002]⟩,⟨2,0x5ca84566a8f2f370e302,0x201000010011,[.raw 2 0x3f7fdf5 29 0x13902053b143a05350a340a2f05250a24062004160610040e0a0c2319]⟩,⟨2,0xe598142b2351b6079a2,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909013102]⟩,⟨2,0x55ba22ada60f09775b7a,0x1021010100110,[.raw 2 0x1f777d7 6 0x13302013b02]⟩,⟨2,0x1c409e88908cfda0a66,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3655.length) := [(0x13ebb6ed5ea1582d120c4,3,13),(0x88f3644ce58c8848b9e4,3,24),(0x46ae2e047de71b766662,3,38),(0x46bf9e374f9e365977fc,6,23),(0x155a9ce41971d65f60a70,6,27),(0xc87dcc026c072280c2f8,6,42),(0x395baae0724aa31c3e02,13,49),(0xbbd82fd94dcf6d5f7602,13,55),(0xf89dba09935bfa630166,13,58),(0xd5443f8eadfdd4163e2,14,43),(0x17e1a7615abddedf074f8,14,47),(0xb7aa4aa782902e27b3b2,14,49),(0x8ef9754093aa5e1d10ca,14,52),(0x18141f5c33274777169de,16,47),(0x5714c98020639ac5570a,16,57),(0xe2d570fe233ca05683b2,17,47),(0x1ff7217cd976ad29f6b4,18,43),(0xcdc0a381d59046c0fc,20,24),(0xfc0c7c675507bbd386a,21,43),(0x2ed204575726f36911b2,21,52),(0xe6228ce5181e87905e32,23,49),(0x282df0344c5fa00bb726,23,55),(0x442697e65f99eb763ea,23,56),(0xd0b0a5a2e91e2891d4b8,24,25),(0xe61abf95810599bba3c,25,25),(0x11448b1866a3f8f9b054a,25,49),(0x9234b2574a703aa75df8,25,56),(0xc19f3d724eba02259e34,26,47),(0xe2e2c53c4c6c91bc5e8c,29,49),(0x9bb6f0a738db4783a40,29,58),(0x4a67411adbaccf8f56aa,29,59),(0x117856fcc2143a15ce128,30,36),(0x12beab81b725da2c3ff2,30,57),(0x38cb373ea6eaf8aaa830,31,47),(0x7e557048d6858e46c73e,31,49),(0x1f94069348e242dce6284,31,52),(0x1c333ad7d4d1d85a71440,31,56),(0x3999f565ac3800d958934,32,35),(0x2c82efdac961387b6e570,32,36),(0x2a475acc0e0eb8b4c36,32,42),(0x9ab721ba98c24ac21ea0,32,45),(0x45d516638740e27e6546,32,48),(0x1882b632f9cfc3d2661a,32,53),(0x6f7ad28ecd7f70709c30,32,57),(0x2ed9b556b417ba1397d26,32,58),(0x11190272caa610b321eb6,33,47),(0x1829d8b50020a22711bd4,33,57),(0x16cf4830c9bc9c2255f2,33,58),(0x17ab2702449f1e3223314,35,35),(0x5fe09d814f9c855494,35,43),(0x290248838e6015bd2dba0,35,53),(0x502e3341795822f45100,36,38),(0x42220e2b482feb884e,36,40),(0x1e074ef257da51513c56,36,42),(0x1f4ba4a8441c6ef5b98d,38,57),(0x1b51e652c453abefb581b,39,53),(0xe116a164ac3a165e51,40,43),(0x29fe9e60e6c65381b4,42,43),(0xdaf22b7224f7a522475,42,47),(0x27e274aecf93ea857c0,42,52),(0x970b97b7a13a2cbc07,43,43),(0x8011c7a85810fe7d5a5a,43,47),(0x233bcb9acba435add1ed,43,48),(0x34f4782fb018cfa08ceb,43,52),(0x310a3f9395dc3e52e25c,43,53),(0x122a2dbe27597c949b73,43,58),(0x202ccb661654989818da7,45,49),(0xf26e630a7dd2aa636f63,47,53),(0x38418ae724021982e687c,51,58),(0x54b245226bbc062eb138,52,52),(0x61b29f45ce39678747f,52,53),(0x20fa318dc80da26df8dcb,53,53),(0x3dc107f0d272d4681084b,55,55),(0x2237f43a222b67e5d24a1,56,58),(0x1772a7ecc805c280f0b3e,59,59)]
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
theorem conclusion : AffineWireTree.Solves t3655 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3655

namespace W113Vega13.C08.N3656
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3656.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 27 → CachedRows.Data := ![⟨2,0x69cd3cc5639c53b8c5b9e,0x112101010001,[.raw 2 0x35dddfd 10 0x12d020a04013b020304]⟩,⟨2,0xc0b71588ab421fd667472,0x1001010100210,[.raw 2 0x1f777f7 29 0x13b020196377d2d062b01280a216e203c1f0a1101fa0c01fa0302ac15]⟩,⟨2,0xdb908edeae12ab4048a9a,0x1001010101120,[.raw 2 0x1f7775f 10 0x13b020304012e022404]⟩,⟨2,0x13fac3aa5d15f3c7438eba,0x1001010101210,[.raw 2 0x1f77777 29 0x13b02030401963701962d072b012a012602ac240a2178203c0e02c513]⟩,⟨2,0x19abf7d8d2052da6cc646,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x1a068d8d88ed20c2e8b5e,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013302]⟩,⟨2,0xb03a8f30e751487dfdf76,0x110101210001,[.raw 2 0x35dddfd 14 0x12d02240223020a08013b020304]⟩,⟨2,0xc1e3699d7e10aa5f4d8a6,0x110101011201,[.raw 2 0x35ddd7d 29 0x196377d2d062b01280a216e203c1f0a1101fa0c01fa0302ac15013b02]⟩,⟨2,0xcf29a88a6e9138d43a474,0x1011010200110,[.raw 2 0x1d77fd7 12 0x13302012d02240223020308]⟩,⟨2,0x1d35aa32457e4292fd6476,0x110101010021,[.raw 2 0x35dddfd 10 0x12e022404013b020304]⟩,⟨2,0xc98fa3a70a12c994aaa5e,0x110101011021,[.raw 2 0x35ddd7d 10 0x12e0224020306013b02]⟩,⟨2,0xb97d33f1947dcc7c4e112,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x229677dbf5a846fa454bec,0x100101210001,[.raw 2 0x37dddfd 12 0x12d02240223060133020304]⟩,⟨2,0xb14db83b6ff7a60d11f2c,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x19b24257326d92fcc01e,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x4049daa5364a60b4397e62,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0xf6272661aae84fda46aa6,0x210010001111,[.raw 2 0x3df7f55 12 0x1350203040133012f012d06]⟩,⟨2,0x18b2d3f8b2aea9e403214,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0x19999f676c2f2ed8d572d8,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x1306ec17b2412be4534622,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04013002]⟩,⟨2,0x15596054e519260f7b4178,0x1000120111100,[.raw 2 0x1fdf55f 27 0x283b1434052f012b052746240820021f1218320c46034117013002]⟩,⟨2,0x128e8af0973d2630e2e522,0x1001010121100,[.raw 2 0x1f7775f 15 0x193b012b012632031909012e022404]⟩,⟨2,0x317e67a66ce9ace6a990a,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909013102]⟩,⟨2,0x191bdea670cf0f2e1af40,0x201000010011,[.raw 2 0x3f7fdf5 25 0x139020a3a05350534052f05250420021f02160210140c1415]⟩,⟨2,0x510c01f9df853fc1cb4da,0x1011010120100,[.raw 2 0x1d777df 15 0x1933012b0126190701310224020306]⟩,⟨2,0xd5b06721bc1341493b0ec,0x1001020110001,[.raw 2 0x1f7f5fd 13 0x193b012b012819070138020604]⟩,⟨2,0x40b601f0d9b9f72c16940,0x112000010011,[.raw 2 0x35ffdf5 8 0x139020a04013a02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3656.length) := [(0x37831cd168714b62c10b8,3,40),(0x3c9315b7dd65d1d77fc0e,3,41),(0xbb01573a05d2fbd389e4,6,40),(0x20c9b191437267e1caa7c,6,42),(0x1159f6cd2c6b94f1a559d6,10,40),(0x45911ef1238493ef08450,13,31),(0x10bf4ddbe2599b824f3c62,13,47),(0x677c931310ef44a1fbcd66,13,55),(0x5385fa8f2547fe4f661d4,14,31),(0x78ca1d854a675379b78f4,14,33),(0x333033430ab35e3611e0,14,43),(0x4bd8442fb8456f0c99fd70,14,47),(0x2d5ee340f37b36c8071cd2,14,49),(0x13184329bab4ded483b14c,15,47),(0x15e0b519938b6684c36774,16,55),(0x17cdfbb8460316dbcac86,17,43),(0xc1ea4422d3b41b2e450990,17,47),(0x1b3da43e420a35db5a4fe,18,47),(0x2b377bbcae5985a609a1c2,18,52),(0x4f577d2634757ffedb3892,19,47),(0xa4427a1c40aa0eb6fcb16,22,55),(0xde60e318730df61b105e0,23,46),(0xbc2affa7f6f1926178ff8,24,25),(0x5ac6b659c49846649c1272,24,39),(0x1327b074d981fe68ab9380,24,57),(0xacf0a96984f552b12b5a0,24,59),(0x29d7b4c1c92e3e191dbd4,25,43),(0x50611872cf7ef594b94a0a,25,45),(0x45a083b85fd9ded694e6dc,25,55),(0x1438e09b440a1d3dc70e40,25,58),(0xb49f33618a9a1f90b46a,26,43),(0x27d29460db569cf9e50738,26,47),(0x3f0e8be8b38a67936a5ffe,26,52),(0x442b7ac3db42efd63839e2,28,47),(0x3a7ff87ce5b185082958c0,29,29),(0x42f5fcc0b2b8faf4d179a4,29,45),(0x3ed621910cd9d8e14ea6f2,29,47),(0xbc1762735a05c3b59088a,31,49),(0xdb4a4eb16551a7ebacf60a,31,52),(0x25fdea7449c461a073d7f4,31,53),(0x4fa4004d717b95cf8990c,31,56),(0xce491acb4bae446f9c47c,32,32),(0x21ac4b165dad40856bef4,32,40),(0x4f55a31f11fcfbed204d6,32,42),(0xe81db5b1040dfb914aa36,32,45),(0x17dfe74f66273c28e8bfb4,32,58),(0x17a1e7bcfb00411759a75d4,33,36),(0x6d8259c63fb3a89feb058c,33,47),(0x1edfa14411aa638b77be72,33,55),(0xed0f8f1d75210ab24f82e,35,43),(0x17600fe26ba07f758dd1d6,36,38),(0xb4d15ddd39fc4fafbdd34,36,41),(0xfdffe92758c264056b1a,36,42),(0x1f37147e8481bd5b28fd,38,43),(0x3bafc2467f62166645df42,39,58),(0x7acf8722ccb7e6b7778f,40,43),(0x209c750517459031a6c43,40,52),(0x908ad45a3eb7383f920bf,42,52),(0x881dd6a1acd9b582c8997,42,59),(0xa53426e16b105520f74,43,43),(0x1ce2c255eff2ef29f6f8a7,43,47),(0x1005cbedfd8d9b038a0892,43,52),(0xad5b87d97853c66dde412,43,57),(0x178098b21f08b31cb2494d,45,49),(0xe8a469b2ce042f049dc97,51,58)]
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
theorem conclusion : AffineWireTree.Solves t3656 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3656

namespace W113Vega13.C08.N3657
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3657
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3657.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,0x1af394a981d7ab4,0x1101001010021,[.raw 2 0x177ddfd 10 0x1370131012f06012702]⟩,⟨2,0x1b1a40a3c0f15b6,0x101001010021,[.raw 2 0x377ddfd 10 0x131020137012f012706]⟩,⟨2,0x30c695d9d449e4,0x101001020011,[.raw 2 0x377dff5 15 0x131021937192f012b19270126190b]⟩,⟨2,0x3868bb6ffd7c0,0x200100111100,[.raw 2 0x3fdf55f 10 0x1320201370130012f06]⟩,⟨2,0x6ac79d073c46ec,0x1200100111100,[.raw 2 0x1fdf55f 10 0x1370132012f06013002]⟩,⟨2,0x7b41181192ea6,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013302]⟩,⟨2,0x38a5e50b2822b4,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040133022404]⟩,⟨2,0x3eea9764a89344,0x1101201010001,[.raw 2 0x177ddfd 10 0x137012f012d06012702]⟩,⟨2,0x212adb28f74244,0x1211011000011,[.raw 2 0x1d75ff5 10 0x1370130012f06013202]⟩,⟨2,0x5134a16492a816,0x210010000111,[.raw 2 0x3df7fd5 29 0x13502193819371936643101962f192d0128042628141412640301e117]⟩,⟨2,0xfdd3d25351282,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13801370130012f01270a013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3657.length) := [(0x3c82eb15e3cd50c,3,20),(0x673e007810956f4,3,21),(0x57c29fd99185a78,3,25),(0xe7fbcfbe78a060,3,29),(0x218c851db8cc778,3,30),(0x3434361418086b8,3,31),(0x5e08fdbbf01f5ac,3,33),(0x35f34631a5f398,3,38),(0x6a07c482a265e86,3,39),(0x1ae9d12573497a,3,40),(0x1a2415ddd8ffd7a,3,43),(0xc51f059139aab7c,6,14),(0x1993e4366ec2278,6,32),(0xeba155b7031746,6,38),(0x906123bf098290,6,40),(0x1a2c13a98df6d8ae,6,45),(0x13c5d26f9d5773b8,6,48),(0x18e541f571785572,6,54),(0x5a77bdc4ebf522,14,43),(0xe6b5e342b60234,14,49),(0x2e65609e21de158,16,36),(0x185529d67e30c,17,32),(0x2c690ea19b694c,18,36),(0xaeaf3a8c14cb3c,20,52),(0x9b40245d9acc2c,20,55),(0x2366706363f6e3a,20,56),(0x324e960b12e3498,22,36),(0x10215401c169454,23,55),(0x376e824800fb0c,24,29),(0x6485ff4bd46c2,24,43),(0x24bc0949e3df04,24,46),(0x173b6321818216,24,47),(0x7ec363c4f16ba6,24,49),(0x33614253026fdc,24,52),(0xcd02770adac630,24,56),(0xfebd0dac4e953c,25,49),(0x10b26bc61b1af58,25,56),(0x5ff55711d5139a,26,56),(0x3cf438ee0a5048,29,29),(0x5529f28fec5d1f4,31,39),(0x2fd6fd252e53140,31,47),(0x4150d3989bf55c,31,49),(0x19316b7c652152e,31,51),(0x92be6aab8372c,32,32),(0xbd6c3a13b29fe0,32,47),(0xa377b74cf878f6,32,49),(0x1bbbce27f8ee78,32,50),(0x2a41ca474d3b04,32,52),(0xb86fc7099b877a,32,53),(0xfec4c36e2b66f0,33,49),(0x2de4f617092a6ec,33,56),(0xda8e65bef212e,36,42),(0x776a873c6c01452,36,48),(0x5d0d1b27d45eb6a,36,54),(0x5a5635573ce6d,38,43),(0xac655ad8de2cffa,39,45),(0xdddf88db2a62420,39,53),(0x1369d84353efbe5b,39,56),(0x2d5bd9dae612b,40,55),(0x13e686127143a90,43,45),(0x12cb782d2a25bc7,43,47),(0x2889e919b51f9e,43,48),(0x6058e7c9067641,43,49),(0x25bf87a4093c8b,43,52),(0x85141e2765d5d1,43,53),(0x6f07d9bdc3dce7,43,55),(0xda95f722759d1c,43,56),(0x1fdfc7ebee2674f,45,51),(0x288c6d18a912690,45,55),(0x64fcfd5a742ae8a,47,47),(0x1f1717dc86c9c83,47,50),(0xfcb94af8385078f,47,53),(0x955d3039c7c0a61,47,56),(0x331e4273641aa34,49,49),(0x3d7690d2a989970,49,52),(0xe20a85e4a9b067,49,55),(0x46d0e0702f201a6,51,53),(0xc5f2dbd02c1694a,51,56),(0x1801303cb9cd7d2,52,52),(0xa9d0da015975bb6,53,53),(0x45e76054ade4905,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3657 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3657

namespace W113Vega13.C08.N3661
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3661
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3661.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 21 → CachedRows.Data := ![⟨2,0x3c00c7462da4000d7527f8,0x120101011001,[.raw 2 0x37ddd7d 6 0x13902013302]⟩,⟨2,0x65b524b859898ae6fdc6b2,0x210010000111,[.raw 2 0x3df7fd5 15 0x1350201380133022f012d012c020b]⟩,⟨2,0xbd81266aac1c10476cfc6,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0x13c60b10553835b15d2654,0x210010001111,[.raw 2 0x3df7f55 14 0x13801370135060133012f012d06]⟩,⟨2,0x31e486f9f22627598f482a,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x21aecc05c9ebf6ae377b3c,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04013002]⟩,⟨2,0xc404a3dc0d3af78d144ae,0x101001010021,[.raw 2 0x377ddfd 15 0x1310201380133012f01270224020b]⟩,⟨2,0x25d08bae0cd2b609a52c82,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x1b57320f1ae3facbe73f38,0x102101010001,[.raw 2 0x37dddfd 10 0x12d0201380137013306]⟩,⟨2,0x397893a79db872907ee50,0x100101010021,[.raw 2 0x37dddfd 12 0x13102240401380137013306]⟩,⟨2,0x3179cd4c2aa9c2019c7dc0,0x100101211001,[.raw 2 0x37ddd7d 21 0x2ac37092b042a281f0a1e2816321202c50f013302]⟩,⟨2,0x1fb4d44139b72abf37de52,0x110001020011,[.raw 2 0x35fdff5 26 0x13a020604012a0229032614210a1f1e1a66180a140a12029813]⟩,⟨2,0x1e8ad900c4d2f39bbcd28,0x1010110101120,[.raw 2 0x1dd775f 15 0x1380133012f01270224020b013102]⟩,⟨2,0x1449f4dc1b8c2facb1938,0x10110101120,[.raw 2 0x3dd775f 8 0x127020131020c04]⟩,⟨2,0xe7617905be3fa62c75e70,0x10210101110,[.raw 2 0x3df7757 8 0x12702012d020c04]⟩,⟨2,0x207a3b3f7174e79dba2a4,0x10110201110,[.raw 2 0x3dd7f57 10 0x12702012d0223020c06]⟩,⟨2,0x10d079ef55037efbe1a682,0x110000020011,[.raw 2 0x35ffff5 26 0x13a0203261421141f1e192e180a170a150a141411500601a515]⟩,⟨2,0xf614cce17f5a1c7a4d7e,0x1012010001111,[.raw 2 0x1df7f55 10 0x1380201370133012d06]⟩,⟨2,0x1092fef3ae6a1a4ac5bdfa,0x1011010002111,[.raw 2 0x1d77fd5 6 0x13802013702]⟩,⟨2,0x16e5f4b46ee81284086b94,0x1011010200111,[.raw 2 0x1d77fd5 24 0x3c233122b172a052905263221321a01e616088111013702]⟩,⟨2,0x100ed9dbcae900072f7da,0x1011010121100,[.raw 2 0x1d7775f 17 0x193819371933012b0126190b0131022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3661.length) := [(0x4d50035792bfdf5822cc2,3,40),(0x27a94311cb57ad27fad8dc,6,29),(0x956c1687321115485812a,6,38),(0x28609e0b240f4cc65131be,6,41),(0x20275c26adc5a64853de74,6,42),(0x22ffd3fe2b076f434d538,13,14),(0x4958aead618e80b76a63c0,13,31),(0xa92efec23657bfd922d948,13,56),(0x19b7d524d47e0ed3db470,14,25),(0xd8ebbeed3c2c3cea0476c,14,29),(0x2d8ae9d942f10bf448210,14,43),(0x104bde912bbbf7a86eb8e4,14,49),(0x49e6e71ef4bcbc3d0a870,16,36),(0x82e5723f1bcf0c4f60c6,16,43),(0x77ddd68f7a24092fb6e76,16,47),(0x8b0f52f5778f24280a69c4,16,58),(0x13fb94420e6a3ca789226c,17,45),(0x123c9d0ed7e5f2e97df0318,17,47),(0x619ed4a3a8703bb08f41a2,18,58),(0x3a87c8ec69d58dfbfe1560,19,47),(0xffeac6ee351db124942a,19,49),(0xba99e052ed1ea0ffbf69c,20,21),(0x2f3c592fd5e8e962103e08,20,22),(0x1c7bcb8beacaad2a89202,20,40),(0x9a716474bb53d03db5ac,22,24),(0x12aa6b0dc580c97712a40,22,40),(0x15ea86a9175596088936b4,23,24),(0x4d9e6b2cf689280a4a59f8,23,49),(0x404b94dc133b2511a4318,23,54),(0x6c781442657eac6a79adc,24,24),(0x485adac890dd97190c81bc,24,31),(0x49e8931783fe3b5ee4c2,24,42),(0x59121198fdfa9a7a53ec6,24,43),(0x1db6228b74103f2ed39a0,25,42),(0x9539974c38f4308cecc60,25,43),(0x870a99a7b65b71d6f026ac,25,53),(0x2e05c7b8b8b1dec0a11f90,26,47),(0x4c370dd6431ffbc31bd184,28,55),(0x2c5b4459a717dbf9a11b70,29,29),(0x6af1189c3660ca1870efc4,29,49),(0x6d7dc64f81cdbf649e056,29,57),(0x38b1d281b02f60b594f730,30,31),(0x3c235c61e7bec16c38f2d8,30,39),(0xec573aab8c2032752e5e4,31,31),(0x4e981e56c57b829d85f54,31,38),(0x73592b4631cdfb390b4894,31,52),(0x8fa80fe91ebb856d5be4e4,31,53),(0x607f3bcb37b268ad1ef1e0,31,58),(0x19b7d524d47e0ed3db470,32,32),(0x7a95164d4c6b9adc5c75c2,33,47),(0x59ac97163a243efd992340,33,49),(0x311cb28ed4675a6a0ea436,33,58),(0x104ec7b07ad3142cf6900e,35,43),(0x161b50a1fd7a0c37a79b6,36,38),(0xdfe7d2d9754550c9d0f4a,36,41),(0xb6e40901a85543dcd2398,36,42),(0x1d12b7be5e8dc94e64a9,38,43),(0x738c98952d83ecfe7c996,38,45),(0xe3efbd0eb7101fc1a4568,38,55),(0xf6e5df606088fa0f090c,40,43),(0x2f768db495d1b74e92ba3,40,55),(0xa0286058639fe369d818b,40,58),(0x7dac7ea07935d9ae8a2ca,41,56),(0xc840079b5e1bc4a27cdd,41,58),(0xd27e88319d2a292d3d67,42,52),(0xc9a249d462454fb10d042,42,55),(0x135eb2ba419611a570ac7,42,58),(0x2708d3ee239b10211c7154,43,47),(0x1e7c0f653176cc78d44341,43,48),(0x8fd3cfae5993a94c3ddd2,43,52),(0x11b74b54ca34c1205f1d8f,43,58)]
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
theorem conclusion : AffineWireTree.Solves t3661 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3661

namespace W113Vega13.C08.N3663
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3663
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3663.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1b22b,0x120101011001,[.raw 2 0x37ddd7d 6 0x13902013302]⟩,⟨2,0x30749,0x100101211001,[.raw 2 0x37ddd7d 21 0x2ac37092b042a281f0a1e2816321202c50f013302]⟩,⟨2,8342,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x41ad2,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x203d9,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,46021,0x101001020011,[.raw 2 0x377dff5 13 0x13102012b19270126320c1909]⟩,⟨2,0x2a86f,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,16944,0x1211011000011,[.raw 2 0x1d75ff5 8 0x130020c04013202]⟩,⟨2,1221,0x1011210000111,[.raw 2 0x1d77fd5 12 0x1380133012d022408013702]⟩,⟨2,42594,0x1021010100110,[.raw 2 0x1f777d7 6 0x13302013902]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3663.length) := [(800,0,0),(1839,0,1),(1621,0,2),(1766,0,3),(1802,0,4),(1878,0,5),(1726,0,6),(1792,0,7),(1795,0,8),(1858,0,9),(1679,0,10),(1500,0,11),(1716,0,12),(825,1,1),(1832,1,2),(1583,1,3),(1577,1,4),(1501,1,5),(1754,1,6),(2161,1,7),(1558,1,8),(1305,1,9),(1470,1,10),(2229,1,11),(1821,1,12),(909,2,2),(1855,2,3),(1809,2,4),(2193,2,5),(1768,2,6),(883,2,7),(1826,2,8),(2393,2,9),(2370,2,10),(1139,2,11),(1459,2,12),(929,3,3),(1640,3,4),(1482,3,5),(1731,3,6),(2044,3,7),(1583,3,8),(1464,3,9),(1635,3,10),(2190,3,11),(1832,3,12),(37762,3,38),(0x26dc66,3,47),(0x45a77,3,50),(0x1a6294,3,53),(970,4,4),(1828,4,5),(1661,4,6),(1682,4,7),(1525,4,8),(1594,4,9),(1503,4,10),(1814,4,11),(1858,4,12),(1096,5,5),(1727,5,6),(920,5,7),(1268,5,8),(1797,5,9),(2097,5,10),(1748,5,11),(1540,5,12),(877,6,6),(1779,6,7),(1765,6,8),(1753,6,9),(1772,6,10),(1802,6,11),(1780,6,12),(0x6b8a1,6,14),(0x63e8d,6,18),(0xd8188,6,31),(0x190c36,6,37),(30852,6,40),(82362,6,42),(0x55c17c,6,45),(0xa93b9,6,52),(0xa1108,6,53),(0x88e5f,6,57),(1536,7,7),(2522,7,8),(1567,7,9),(1267,7,10),(1588,7,11),(1618,7,12),(19422,7,43),(806,8,8),(1047,8,9),(1165,8,10),(2568,8,11),(2152,8,12),(586,9,9),(1618,9,10),(2581,9,11),(1991,9,12),(1013,10,10),(2151,10,11),(1685,10,12),(395,11,11),(1588,11,12),(1096,12,12),(80733,13,49),(6530,13,56),(41215,14,43),(0x1b522,14,55),(0x5f1dc,14,59),(0x5040e,15,55),(0x7f385,17,55),(7413,18,43),(28886,18,55),(0x196a4,18,59),(40788,21,32),(38314,21,59),(61176,22,32),(48897,22,55),(78887,22,59),(800,23,43),(0x1b89c,23,49),(0xe6209,24,36),(0x22940,24,47),(0x3d77a,24,49),(0x58452,24,56),(0x3385a,24,57),(37384,25,32),(823,25,43),(0x62b20,25,49),(0x3eb87,25,56),(0x1b544,26,55),(0x5086c,27,55),(2028,28,43),(0x2c140,28,55),(16109,31,43),(59198,31,59),(0x45697,32,36),(96054,32,57),(0x26d3c,33,47),(0x6e88d,33,49),(0x187d57,35,36),(0x1afea,35,43),(0x361086,36,47),(0x301217,36,53),(0x7379b,36,56),(3282,40,43),(46453,43,44),(74256,43,45),(23363,43,49),(42684,43,52),(0x9abeb,45,51),(0xc6006,45,59),(0x99b44,47,49),(0x16901e,48,59),(0x22492,49,56),(0xb495c,49,57),(0x85d57,51,56),(0x489d9,51,57),(0x1a4181,51,58),(0x26a73,53,53),(15011,53,55),(0x6acf2,56,59),(0x1104f7,57,59),(0x2d71b,58,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(25420,![1,2,4,0,-2,3,0,-1,-3,-4,-3,2,1]),(770,![5,-1,7,27,-5,-5,0,10,-19,-2,21,3,-40]),(41241,![1,1,1,0,-1,1,0,-1,-3,-4,1,4,1]),(26,![3,5,-17,5,-2,-26,0,40,13,-15,-21,11,8]),(582,![4,-14,17,-10,-9,-9,0,19,-22,-32,-18,40,12]),(922,![1,-10,4,15,10,-10,0,-27,-1,13,3,11,40])]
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
theorem conclusion : AffineWireTree.Solves t3663 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3663

namespace W113Vega13.C08.N3664
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3664.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2391697d2d16cb230,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0xe09ed40429e60038,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x91a2d4c9129a1750,0x101001020011,[.raw 2 0x377dff5 13 0x13102012b19270126320c1909]⟩,⟨2,0x8bd3bb88991c4a70,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0xc96fbb5c91e0c170,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040133022404]⟩,⟨2,0x30aa313a277350d8,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x155ebda1e4ed9970,0x1211011000011,[.raw 2 0x1d75ff5 8 0x130020c04013202]⟩,⟨2,0x683bcdbd2589b4e0,0x210010000111,[.raw 2 0x3df7fd5 27 0x13502193b32381936643101af2f192d032802262814141101e115]⟩,⟨2,0x48c39f4637196d0,0x1210010001111,[.raw 2 0x1df7f55 14 0x1380135012f0601370133012d06]⟩,⟨2,0x304da2789c111400,0x11011200011,[.raw 2 0x3d75ff5 14 0x13b01300127020c080132020c04]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3664.length) := [(0x49746fa91d336dffc,3,21),(0x1023ce46a2e44381c,3,43),(0x156d2c428fc98c8580,6,14),(0xa4f391a466d26358,6,17),(0x75d88bbaab111e90,6,18),(0x2d271e38513c8ef48,6,28),(0x824c9cbf5e3f5cf8,6,29),(0x10a8575c2126ed040,6,40),(0x25a8d360fa8b3a22e8,6,45),(0x98fba7e0604f48a40,6,50),(0x7fbbaacddcda909b4,6,54),(0x93a919c551e48550,13,52),(0x155c6da478c15ace,13,56),(0x481d8aa0f1f41b284,14,39),(0x55511f86f8f46ec0,14,43),(0x443db0057d093c218,14,51),(0x59c536356bddf45a0,16,36),(0x45c0e41cdbc422b8,16,47),(0x92ec8ea68cd1700e,16,56),(0x6c471213736de24,17,43),(0x1b5406839e5c0ac0,18,36),(0x21211dc43ec2d8548,20,36),(0xe921a169012dceb0,20,52),(0x26ad29b775ed22ba6,20,56),(0x23eac5f2bd1970560,20,57),(0x4cc6956a8b08f5450,20,59),(0x2c943f449ff375a8,21,47),(0x13cc5d1f3f5f2d8ca,21,55),(0x401ab86e74c1d1fa8,22,36),(0x303b188ba4cc014c,22,56),(0x2361f3eb125a0160,24,24),(0x3d470ae94f759d20,24,29),(0x151514a6442fc50,24,43),(0x1272dc936b8945350,24,59),(0x36445d844b0268570,25,49),(0x1328b21a73bb905b0,26,56),(0x9fc0ac3f629ee28e,27,56),(0xa629357f51f65880,29,49),(0x40bcb97b98c50560,29,57),(0x21740816e431fd8d0,30,47),(0x2ccedce665e4914fc,30,55),(0xc92a8b970b3d22e2,30,56),(0x263da72171cb819fc,31,39),(0xf37a82de1587dec8,31,51),(0xf2370bc70b020bcc,31,55),(0xaa570fe88d53523c,31,56),(0xb06a5c371abae960,32,47),(0x63df3341920f50b0,32,52),(0x3649374d9eeec4e0,32,53),(0xc7a2ae1b136df9b0,32,55),(0x25a7d2333eca46b00,33,49),(0xc3591e159ca01030,33,56),(0x1962019183729ba10,33,59),(0xba2039061086174fc,35,47),(0xfd66195d148ea3c0,35,53),(0xbc3b1c744598eb8,36,40),(0x682c77ff3ed3dfc0,36,41),(0x599674184ef7d2718,36,54),(0x68a1aea3d314d78,38,43),(0x544eeebdb4f3f7d8,39,52),(0x5267bb2862e9ce4ca,39,53),(0x1967f5636697b2098,39,58),(0xe8ad6e3198fb8fdf2,39,59),(0x4e1713f2f149fda,40,43),(0x30f93d142f8c3cf5,41,56),(0x150ec86ce8c740e8,42,55),(0x10011fa849190d292,43,45),(0x1252fefe3ddf9f752,43,47),(0x542d242280e018fa,43,49),(0xc9cccce5b35ea31a,43,53),(0x5404abd294da65f9,43,56),(0x103742abc0d2bca48,43,59),(0x292f8a447629e3bb8,45,51),(0x56fc2c5804153250,46,52),(0x1f281fc30ef280978,47,50),(0xa783d0e4a975bf676,47,53),(0x2eb90bb1c8b056e50,49,57),(0x38a4f9f03929a9798,49,59),(0x150aa2c7bf13b7c08,51,58),(0xd4b39c31b439213f6,51,59),(0x93a7821e4e04fa68,52,52),(0xb21850455882443fa,53,53)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3664 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3664

namespace W113Vega13.C08.N3665
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3665
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3665.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x7869b7071c4032b8cc,0x112101010001,[.raw 2 0x35dddfd 12 0x12d020a0401390138013706]⟩,⟨2,0x49b32f81fedea5e89f0,0x1001010100210,[.raw 2 0x1f777f7 30 0x139020196387d2d062b012832240a216e20321f0a110a0e01c80c02ac17]⟩,⟨2,0x8417c67f0affb4df70,0x110101210001,[.raw 2 0x35dddfd 17 0x1937012b012a320a190901390138013706]⟩,⟨2,0x11fd653822fea1d07b8,0x102101010001,[.raw 2 0x37dddfd 10 0x12d0201380137013306]⟩,⟨2,0x5996830744e328e615c,0x110101011201,[.raw 2 0x35ddd7d 30 0x196387d2d062b012832240a216e20321f0a110a0e01c80c02ac17013902]⟩,⟨2,0x43842911cdbb650d408,0x1011010200110,[.raw 2 0x1d77fd7 21 0x1330202ac37092b042a281f0a1e2816321202c50f]⟩,⟨2,0x808c83cf200c1882114,0x110101010021,[.raw 2 0x35dddfd 12 0x12e02240401390138013706]⟩,⟨2,0x6b317dbc895d87c21c4,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x7d2690db78101493056,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x44141a23f4993e102fe,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04013002]⟩,⟨2,0xae73a98461e1dbf6116,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x248727d05d6bd629e80,0x210010001111,[.raw 2 0x3df7f55 14 0x13801370135060133012f012d06]⟩,⟨2,0x2f24f1cf3f54d88b76e,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0x127715e7d6bfb1fea28,0x1210010001111,[.raw 2 0x1df7f55 14 0x1380135012f0601370133012d06]⟩,⟨2,0x62f93775bc452de1054,0x100101210001,[.raw 2 0x37dddfd 15 0x1937012b012a190701380137013306]⟩,⟨2,0x485cf3339004631e9d8,0x1001010121100,[.raw 2 0x1f7775f 17 0x193919381937012b0126190b012e022404]⟩,⟨2,0x30652a0ba24269a618,0x1011010001211,[.raw 2 0x1d77f75 35 0x1380204f13901fa373234323102932d0c2b022a058a2401fa200a1f1e115a0e058a19]⟩,⟨2,0x89cc57f88de1d6c034,0x110121011001,[.raw 2 0x35ddd7d 25 0x193819373234192f012b0128141f0a1d0a180a144b15013902]⟩,⟨2,0x3bbcf7931618b8202f0,0x1000120111100,[.raw 2 0x1fdf55f 27 0x283923380a3714341e2f012b052746240820021f12184117013002]⟩,⟨2,0xb4d53f8d97c8a454cc,0x100101110200,[.raw 2 0x37dd5ff 35 0x4f13901fa373234323102932d0c2b022a058a2401fa200a1f1e115a0e058a19013802]⟩,⟨2,0x25fed86c95770d1e680,0x1001010120100,[.raw 2 0x1f777df 17 0x1939012b0126190701380137012e022408]⟩,⟨2,0xb7ffaf848284252b8,0x1011010120100,[.raw 2 0x1d777df 17 0x1933012b01261907013801370131022408]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3665.length) := [(0x6732a5c4b4c34cefc4,3,40),(0x12169d317e63d4f53540,6,29),(0x18e85b3c4e7ff986c30,6,40),(0xef4c9100e99d75ce5c,6,42),(0x26f3827d14cc6272760,10,40),(0x2a65b39897530a19138,13,45),(0x1183d0a117039bc091aa,13,47),(0x2f507dab615927e7d6c,13,49),(0x204dfb5691cf6c26b578,13,56),(0x479b679b5774c9b0fba,14,47),(0xb7f63bf9740b9429d04,14,52),(0x8a95f3d846a58e5e9b8,14,57),(0x8d10d438a3fd3559340,16,57),(0x113f81f1731d7e7f643a,17,47),(0x1b4934e73277d6f2ed0,18,32),(0x29945b9816cd53b29d8,18,55),(0x115a1e0224bb3a212186,19,47),(0x34d83057deb6abbe548,20,20),(0x26f4f7f36d82331a548,21,32),(0x383e7a422fe53858fe0,22,22),(0x196e686f191b4518140,22,32),(0xee45ecb44d0b4c1908,23,32),(0x369ccbf1de626cc8a1c,23,46),(0xafcbb4ba51286ec83e8,23,51),(0xa1590af354f6403ed8,23,52),(0x19e0f1da07e0b9eb6c8,24,25),(0x1e410d295d53a424488,24,57),(0x92a8a6106701ddfe0,25,43),(0x1168ee9579ea88dd9e98,25,45),(0x4e1cb5007e60904b3cc,25,56),(0x114120c3fa093cc4b5f0,26,36),(0xc2395c1118ad357f918,26,52),(0xba948b074e2899ec418,27,52),(0x15edf6ca7eb56298480,28,32),(0x17e1a5c796cfae2a98e4,28,55),(0xe51b896801b8f91fdf0,29,29),(0x18e6d5490f920cf0f34,29,45),(0x14eaeffff0db2d466c,29,47),(0x331a2606b8e0776a470,31,31),(0x1ed5f85bce693aa94d8,31,33),(0x1cb2e498175a3f9f039c,31,52),(0x442c668873f96882458,31,53),(0x3a3ff892eb2e3301a98,31,57),(0xb8e4b6aecb35c65080,32,42),(0x2b2345eeb61564f87868,33,36),(0x29b5ad59b193fa20cda0,33,47),(0x1fa6b917855d2fec448,35,43),(0x7b9fc6ca7e2c2917cc0,36,38),(0x42655bf76768356417c,36,41),(0x84de0d8dad2cc594a0,36,43),(0x2f47de6dfd5a91dc323,38,55),(0x20bfac453873d3cabc,40,43),(0x2b6efa14bdf6ffccc6,40,52),(0x76deeef4f90bfcb28,40,55),(0x52e24ff2fdec00af6,41,43),(0x1030b494ec084c3256c,41,56),(0x204a405934f71fed8,42,43),(0xe0f9e908bf94e163f8,42,52),(0x135a0c2cc5ea5e8b0e7,42,55),(0x9578b24a190f335224,42,57),(0x2c4e81d50c2fece5f6,43,43),(0x94b3268675f6ff7ece6,43,47),(0x3875dcd457576d820c0,43,48),(0x10b71868e89e6f256fe,43,52),(0x73dbb01af45b851370,43,53),(0x3301ed6cdc58202222,43,55),(0x12689dcbfed85ca3a1c,43,57),(0x1456a43506e166075dea,45,46),(0x9139169f1ca90b3bdc0,47,54)]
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
theorem conclusion : AffineWireTree.Solves t3665 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3665

namespace W113Vega13.C08.N3667
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3667
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3667.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x3de6951e226a2731be2,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0x10c70a6ba8a88415a13fa,0x100101211001,[.raw 2 0x37ddd7d 21 0x2ac37092b042a281f0a1e2816321202c50f013302]⟩,⟨2,0x84522e9922ea50e09ae2,0x100101210001,[.raw 2 0x37dddfd 13 0x1937012b012a19070133020304]⟩,⟨2,0x90a44bb4a914ead939a,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x1fe8665956cd6fcbe9850,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0xd9abe65482fe73d16734,0x210010001111,[.raw 2 0x3df7f55 12 0x1350203040133012f012d06]⟩,⟨2,0x8cab4e19b6f7349d012,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040133022404]⟩,⟨2,0x134089a41854929a8672,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x2a5efdcd1e0ac1dbdb64,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12c020c04013502]⟩,⟨2,0x123527ded8d61bba9641a,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x8a35baa76a4449633dae,0x101001011021,[.raw 2 0x377dd7d 10 0x1310203040133022404]⟩,⟨2,0x459c487231cbe60828b8,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x13e74ab1368328d09193e,0x100101010021,[.raw 2 0x37dddfd 10 0x1310224040133020304]⟩,⟨2,0x892b5f25dc2d3803ad88,0x100101011021,[.raw 2 0x37ddd7d 10 0x1310224020306013302]⟩,⟨2,0xb613a9e5bf4365544fcc,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0xbccedc3db424ffcf9a80,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04013002]⟩,⟨2,0x85fef97bfc0c42e05cbe,0x1011010200111,[.raw 2 0x1d77fd5 24 0x3c233122b172a052905263221321a01e616088111013702]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3667.length) := [(0x287f28b98fdb68bf13c28,3,31),(0x48733fc69016fc8f3b66,3,38),(0x3569f828fa9fec8a2cc0,3,40),(0x6d6ec5e38fd60e315e9e0,6,17),(0x89f04cb3bf08a205bfbdc,6,24),(0x28d7109bd10389149f844,6,27),(0x8604f240081d67a29f898,6,29),(0x847a27361254e8f9a596,6,38),(0x23d56fd063e2ed633d92,6,40),(0x17f4ad3f6f46576f4e78,6,41),(0x1f4d327364f42f516c250,6,42),(0xf4eb86660bd42fe52f72,13,49),(0x6098de3b2ffb8529e8c,14,36),(0x85c5479fe1d0daab44,14,43),(0x293b1a979f742cb2b0b4a,14,49),(0x212ac8e3fa0c374fa6c5e,14,57),(0x5935a5da254583340678,15,57),(0x29957e6baf5ed9e1d3028,16,36),(0xaba0d08d0e2a7a57193c,17,36),(0x4b26e0c30f6b8a5546c06,17,55),(0x43ccc3a61e52c3cd28d6c,17,57),(0x455d3a8357b17e84fb84e,18,55),(0x200f7e6b898d3a1c87998,18,57),(0x1a67afc65ee128fa02192,23,49),(0x298b4423c4a15abdbb40,24,29),(0x1df5b9663f9ec78c4fd5c,24,31),(0x61f7cf5c04bb465bac94,24,32),(0x969d7585c9b3d0db9a84,24,33),(0x58a76c25f9db4312ae8,24,43),(0x486029c9a60eea659e0a2,24,45),(0x44d269e6b4d2f88cf874,25,31),(0x484c8cf4a3c395a1ae7e,25,43),(0x39dad23c6debb01b04d6,25,53),(0x1f5ad39db759d31901a2,25,57),(0x340b47da3f3dd773c958,26,36),(0x5422bf3127e83c37cc48,27,36),(0x12eab441176012ccbcfcc,29,29),(0xf5f9c223ff43ace06ed6,29,45),(0xce943d548b80f7f0bd8,29,52),(0x12fe08559636545eb4508,30,36),(0xebbd6b968120724eb0c8,31,31),(0x491c1c81990b68b49fc6c,31,36),(0x4b52a49448f774e399132,31,49),(0x979f20aa8b63bc4bad91e,31,52),(0x3ec7454051a54c3430504,31,57),(0xfd1802b6a1bcdde349b8,32,55),(0x12e757a8768fc9d5a810c,33,45),(0x31bd3a6a940af3af642dc,33,47),(0x29b6682cbf9e6bf855104,33,49),(0x211d55b8429034c62674a,33,55),(0x20b2f925f77429d3c980,35,43),(0x3d32d31de6cefc0bd958,36,42),(0x731122cbdd98522e374ba,36,54),(0x4a92276d6c7a6c41371,38,43),(0x407c9b6bfbf3ad0fe8457,39,48),(0xd7a448515c3deae6040c,39,52),(0x4fd0af3e28b3b4ebe7f42,39,53),(0x73fea8d71f3c983203f,40,43),(0x29e84bdf701a1004d49f,40,57),(0x30f77d963fcdac763a7c,42,56),(0x1f726f5a13aeb494b642,42,57),(0x2f28d1321e3c2deedd78,43,47),(0x6d65e1e36258f6a8ee64,43,48),(0x6bec878045afc3f79789,43,49),(0x29c94df6db2b41405275,43,52),(0x6e38b172dcf4e648c4f6,43,56),(0xa10fdc5a3443066ca268,43,57),(0x1ad1bea5574341943d7f0,45,55),(0xded041239e9fb1db1880,47,49),(0x1be346bb7eac0eea93f42,47,57),(0xc2477d53997a8df71bc0,54,56),(0xaa9f087c21f2041b5f08,56,56)]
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
theorem conclusion : AffineWireTree.Solves t3667 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3667

namespace W113Vega13.C08.N3671
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3671
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3671.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 25 → CachedRows.Data := ![⟨2,0x9d0f2729d04bf92e0fc8,0x100101210001,[.raw 2 0x37dddfd 13 0x1937012b012a19070133020304]⟩,⟨2,0xd61c3ed485263ba4f96a,0x100101211001,[.raw 2 0x37ddd7d 21 0x2ac37092b042a281f0a1e2816321202c50f013302]⟩,⟨2,0x2700f2824c45d1fc36ae0,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x9f3e6a164076ee2ffc5c,0x210010001111,[.raw 2 0x3df7f55 12 0x1350203040133012f012d06]⟩,⟨2,0x21720be5542156713a5e,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0x3c94205cb519c8a22d6e,0x1210010001111,[.raw 2 0x1df7f55 17 0x135020c02030601380133012d012c0209]⟩,⟨2,0x153ccb15cbc9c730c67d6,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x5f23a17be56e68b7666c,0x1201100111000,[.raw 2 0x1f5f57f 10 0x13b0209040135020604]⟩,⟨2,0x3d315c4a98ad407a7bbe,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x1871ca4b61cf6f032da8,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040133022404]⟩,⟨2,0x367302c3dd760fb10864,0x1100100211001,[.raw 2 0x17dfd7d 25 0x2ac3b092b042a281f281632120a1002c50f013c0139013306]⟩,⟨2,0x8b3856872b6ee98cf972,0x100101010021,[.raw 2 0x37dddfd 10 0x1310224040133020304]⟩,⟨2,0x5a7174c872d5f75700b4,0x100101011021,[.raw 2 0x37ddd7d 10 0x1310224020306013302]⟩,⟨2,0x13a4bdf7666dde088c58c,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x19d9a58ec61a2a95dcaa6,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0xbb7d466360f0450fb544,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13b020204013002]⟩,⟨2,0x6855921990e8e829eac0,0x210011001111,[.raw 2 0x3df5f55 14 0x1350206020306013b0133012d06]⟩,⟨2,0xfd1b9056480253fbb6a,0x1010110121100,[.raw 2 0x1dd775f 13 0x12b19270126320c1909013102]⟩,⟨2,0x5631ced56b010ad9cfe0,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013102]⟩,⟨2,0xb6150cd8d14983930e,0x100101020011,[.raw 2 0x37ddff5 15 0x1310224041933012b012632031909]⟩,⟨2,0xf0b72341a576fd70a72,0x1010110100120,[.raw 2 0x1dd77df 10 0x1330224040131020304]⟩,⟨2,0x21f5a8bb811d27542e1e,0x11010200111,[.raw 2 0x3d77fd5 29 0xf390a3805360f3514330530012b0527041d021c0a1602152819012f02]⟩,⟨2,0xcc7752f82a8ed2e1ed42,0x1011010200111,[.raw 2 0x1d77fd5 24 0x3c233122b172a052905263221321a01e616088111013702]⟩,⟨2,0x423627bf7cf51586464c,0x110001020011,[.raw 2 0x35fdff5 26 0x13c02012a02290128022614210a1f1e1a66180a140a11029815]⟩,⟨2,0x1affaacf8b660c8e33218,0x210001010011,[.raw 2 0x3dfddf5 35 0x13c0204a63b01fa397d3664354b30642d02280326321f6e185a160a1401960e048d1b]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3671.length) := [(0x12b1c65b91f48c4d4ead4,3,40),(0x10a05a0de30c60bfa0b2c,3,41),(0x1faef4332250d6be049a4,13,14),(0xa1520848ac8ce0db42ec,13,31),(0x13efec52a52879fbe07c4,14,25),(0x5edd2c354850db00f61a,14,43),(0x14f41e3c4dc8b0adcf940,15,36),(0x3e173d6c077bb3c8224e,15,59),(0x15555f0bf93925d3a9028,16,59),(0x19f7a6ee95ffeb47d847c,17,45),(0x724cb4a3e5ada1bf1ebc0,17,47),(0x89a642de0bad48ac510a,17,56),(0x117bbf63ff417b114c40a,18,47),(0xe2210153d368414c358,18,60),(0x203b49350b1e1affd62a,19,45),(0x30ec9182f606ab096b3cc,20,21),(0x65a61f5fe3afec4d2a,20,40),(0xacb8334f2883148ff582,20,52),(0x6dc3dfaa8dfd2eaa24c,23,48),(0x1b12f4a1a365bc03c0472,23,49),(0x59834455db76fcbb2aa4,23,54),(0x87bd2a89361dc51c444c,24,31),(0xa0f03c46e30d71c6da7e,24,53),(0x87fc437f8291fa360e92,25,43),(0x2c7a1fb45947f076dc8c0,26,36),(0x3029f152c003045403b6,27,57),(0x2a0935bffdd1c32b963c,28,55),(0x646afcef2ee9cbe5e350,28,60),(0x3b31e7c79fb695906188,29,29),(0x5c2585f997a0e2019cfe6,29,45),(0x86defda4541354bbc100,30,31),(0x840bfc1641ec32e80b4,30,43),(0x2c3f9a893f2dc129fe8c6,30,57),(0xe9108e55042daedbdeb4,31,31),(0xbb9746039dfad1233334,31,49),(0x54524771afd5e30efca90,31,52),(0x2c11df8b6c7d3a44fac06,31,53),(0x3568b2ebd617933f4a932,31,58),(0x210f9c247aa2dd869cf0,32,32),(0x18c77b1392a259716dee8,32,55),(0x8f97b7621b64284bb49e,33,45),(0x26d1ba05c24d7af9ae308,33,47),(0x2b0009b26770110983fc6,33,49),(0x115aea5f80c8882cb02b2,33,55),(0x1241e5c9f2acd34546300,33,59),(0x219fd859bacd7787d8ca,35,43),(0x426eb9dc9cc9c85af700,36,38),(0xf55bf7596874cd3ac53a,36,41),(0x46c8c57744da9e1ccba,38,43),(0x3fe6dfac5e3f9d9511c0,38,57),(0xbe89154914f5a85625c,40,43),(0x31b17d2dceba8f02a4d5,40,60),(0x2d9845be87b2b83606fc,41,57),(0x102cc38bd0e8ca0184f1,42,49),(0x52d02768aae6b0a6d49e,42,55),(0x7f7d20581dee4ddd137c,42,56),(0x8053c2ca42dbc04fa95d,42,60),(0x39fdf46778e51b46870c,43,48),(0x5c3baac505e9144c864,43,52),(0x84b6f19625bbc18edaa8,43,53),(0xe3e5a5d39e5f535b8bac,43,55),(0x6672fff5d5ef3d75036,43,56),(0xafe97ad24003dc71f154,43,59),(0x45ea9adb0f331f3282237,47,54),(0x1f683428e63c5b22859b,52,53),(0x682b26060eb5ee8deaab,54,57)]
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
theorem conclusion : AffineWireTree.Solves t3671 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3671

namespace W113Vega13.C08.N3672
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3672.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2b93a,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,30166,0x1200100111100,[.raw 2 0x1fdf55f 8 0x13b020204013002]⟩,⟨2,0x28d34,0x100101210001,[.raw 2 0x37dddfd 13 0x1937012b012a19070133020304]⟩,⟨2,58508,0x100101211001,[.raw 2 0x37ddd7d 21 0x2ac37092b042a281f0a1e2816321202c50f013302]⟩,⟨2,0x21b74,0x1001210101100,[.raw 2 0x1f7775f 8 0x13c02012e022404]⟩,⟨2,92253,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,59912,0x101001011021,[.raw 2 0x377dd7d 10 0x1310203040133022404]⟩,⟨2,0x20f9d,0x210010000111,[.raw 2 0x3df7fd5 10 0x13502013c012f012e06]⟩,⟨2,52021,0x210010001111,[.raw 2 0x3df7f55 12 0x1350203040133012f012d06]⟩,⟨2,13625,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,7835,0x1210010001111,[.raw 2 0x1df7f55 17 0x135020c02030601380133012d012c0209]⟩,⟨2,4605,0x1011010200111,[.raw 2 0x1d77fd5 24 0x3c233122b172a052905263221321a01e616088111013702]⟩,⟨2,62195,0x110201010011,[.raw 2 0x35fddf5 8 0x12e022404013c02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3672.length) := [(1255,0,0),(3095,0,1),(3031,0,2),(2937,0,3),(2301,0,4),(2559,0,5),(2865,0,6),(2822,0,7),(2979,0,8),(2623,0,9),(3053,0,10),(3239,0,11),(2680,0,12),(1981,1,1),(2372,1,2),(2783,1,3),(2816,1,4),(2734,1,5),(2718,1,6),(1755,1,7),(3290,1,8),(3148,1,9),(3316,1,10),(2624,1,11),(2083,1,12),(1417,2,2),(2737,2,3),(3176,2,4),(2733,2,5),(2844,2,6),(2821,2,7),(2563,2,8),(2768,2,9),(2462,2,10),(2898,2,11),(3178,2,12),(1387,3,3),(2925,3,4),(2821,3,5),(2804,3,6),(2746,3,7),(2790,3,8),(2832,3,9),(2760,3,10),(2775,3,11),(2807,3,12),(19837,3,21),(0x52a84,3,22),(0x84154,3,26),(0x2e52b,3,28),(41908,3,38),(1275,4,4),(3155,4,5),(2935,4,6),(2865,4,7),(2945,4,8),(2818,4,9),(2846,4,10),(2538,4,11),(3188,4,12),(1809,5,5),(2875,5,6),(2489,5,7),(2992,5,8),(3420,5,9),(2831,5,10),(1611,5,11),(3146,5,12),(1450,6,6),(2630,6,7),(2769,6,8),(2812,6,9),(2660,6,10),(2856,6,11),(3170,6,12),(0x8b4d2,6,14),(0x137c5b,6,31),(0x539cd,6,33),(68678,6,42),(0x2703c8,6,45),(0x5d0e2,6,53),(0x2a11b,6,54),(0x1a83a5,6,59),(1790,7,7),(2421,7,8),(2797,7,9),(2763,7,10),(3073,7,11),(2708,7,12),(1522,8,8),(2806,8,9),(2979,8,10),(2485,8,11),(2608,8,12),(1681,9,9),(2764,9,10),(1892,9,11),(2366,9,12),(1508,10,10),(2486,10,11),(2019,10,12),(76619,10,49),(2403,11,11),(3094,11,12),(2382,12,12),(43461,12,17),(0x5619d,12,49),(0x499b7,12,56),(0xa830a,12,57),(2250,13,43),(8085,14,43),(39476,17,36),(18095,18,43),(0x6b24c,18,56),(403,19,43),(24047,19,55),(80928,21,55),(49370,21,58),(13761,22,43),(0x6e5b5,22,55),(0x8e58b,22,58),(0x49f7a,24,36),(44774,24,59),(4073,29,49),(16751,29,55),(40510,29,56),(24000,31,58),(34407,32,35),(0x73ace,32,36),(55735,32,48),(6638,32,53),(37691,32,55),(0x3e0a8,32,59),(9376,33,43),(0x2a1a2,33,47),(0x53863,33,48),(10668,33,52),(0x5f55b,33,55),(0x626a3,33,56),(41916,35,43),(0x10a0e8,36,49),(24790,36,52),(0x307a7d,36,53),(0xa8ec2,36,55),(0x2b9a7,36,58),(7948,42,55),(2386,43,43),(12332,43,46),(0x1b66f,43,47),(0x1bee3,43,48),(1250,43,49),(42598,43,53),(0x8d11e,47,47),(0x27f59,48,49),(0x2cc9d,48,58),(0x1a420,49,52),(0x73362,51,57),(0xaeb29,52,57),(0xa8d56,54,56),(0x255de,57,58),(0x95cd5,57,59)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(1760,![12,13,-6,0,-7,-23,0,-16,13,-33,16,40,13]),(551,![1,-29,8,0,-6,-22,0,40,-21,-21,-18,37,6]),(470,![8,20,7,0,1,-18,9,-40,-1,-1,-6,39,24]),(648,![6,21,-13,0,-12,-21,-8,5,3,3,12,15,-40]),(372,![8,7,16,0,-13,-7,0,23,-26,-40,-2,34,-23]),(541,![3,9,1,0,3,-1,0,-40,10,10,20,3,10]),(2086,![3,2,-16,0,-2,-36,0,6,0,0,3,40,4]),(1315,![4,11,8,0,-8,-1,0,-3,-6,-6,16,5,-40])]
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
theorem conclusion : AffineWireTree.Solves t3672 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3672

namespace W113Vega13.C08.N3675
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3675
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3675.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x894b3eb22cb5d96c67d7a,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x7695887be82e0c0fd56,0x210010001111,[.raw 2 0x3df7f55 12 0x1350203040133012f012d06]⟩,⟨2,0x12532248f5cbf9a5be6aa,0x1210010001111,[.raw 2 0x1df7f55 17 0x135020c02030601380133012d012c0209]⟩,⟨2,0x26097c37b9908d53678be,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x2dfa8480056282234c9d4,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x2c0ad1199aad408d14b2c,0x100101010021,[.raw 2 0x37dddfd 10 0x1310224040133020304]⟩,⟨2,0x176a70dd385e2a503ce98,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0xcc6e86428bab24ee83e2,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x3e296d60f58d00e8855c4,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x2413132294944b5fbf532,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04013002]⟩,⟨2,0x8f74755698127b2271bc,0x100101210001,[.raw 2 0x37dddfd 13 0x1937012b012a19070133020304]⟩,⟨2,0x42c025b77d17103668ba4,0x100101211001,[.raw 2 0x37ddd7d 21 0x2ac37092b042a281f0a1e2816321202c50f013302]⟩,⟨2,0x3722a99e78933ac220d0,0x1100100111200,[.raw 2 0x17df57f 8 0x132020c04013b02]⟩,⟨2,0x840bc1d11ab12b23208e,0x1011010200111,[.raw 2 0x1d77fd5 24 0x3c233122b172a052905263221321a01e616088111013702]⟩,⟨2,0x8c1f8843eb5758533b04,0x1001110120100,[.raw 2 0x1f577df 26 0x323a19381936032b012a02260a1d0a193c181415019615013d02]⟩,⟨2,0x167c2f65539caaf6a4a2,0x1010110100120,[.raw 2 0x1dd77df 10 0x1330224040131020304]⟩,⟨2,0x1945bc7dec8de802bbfa,0x1010210101110,[.raw 2 0x1df7757 8 0x127020c04012d02]⟩,⟨2,0x1ce37395238f93c87ded4,0x11010200111,[.raw 2 0x3d77fd5 33 0x643b7d3964387d367d3502ac337d30112b022a7d27321c6e160a1504d81b012f02]⟩,⟨2,0x2a9526d17a41221941c54,0x110001021011,[.raw 2 0x35fdf75 26 0x13d02323a19381936032b012a02260a1d0a193c181415019615]⟩,⟨2,0x33fdad1409df0f7a3510,0x1010110120100,[.raw 2 0x1dd77df 15 0x1933012b0126322419090131020304]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3675.length) := [(0xb7e37d542ec5ee6d35ee,3,40),(0x133815ab2a44c37e71388,3,41),(0x347609dd1da973f2d15c4,13,14),(0x132429fb05cbf26f0c14,13,43),(0x34740702f78c33d2bd74,14,14),(0x3047c33110af248dce580,14,25),(0x40261121d9c506a93b96,14,43),(0x3b7cb9b6af19d1b111e4e,14,58),(0x62a6593436715393623c,16,31),(0x357101b3e5bf9b718116,16,43),(0x1a51a2f27466b2d497b4,16,53),(0x29e3049d30fceb2a39336,16,61),(0xe33b76b03573c12d14270,17,47),(0xe107643df6d4e71456c00,17,56),(0x6b86d9ae91c56377ec3e0,17,60),(0x4fa9c7c944756a90a98dc,20,21),(0x362f772ba4b3044563e8,20,32),(0x2b6d4bfe2bf4e237badc,20,40),(0x3bed33569e84c631a1cfc,23,45),(0x804bfcb0dc65d6bbc4498,23,49),(0x7f5f9c5cba229a46132,24,42),(0x102f44d09ef20529cef4,24,43),(0xc7056450e2d6110d7de2,24,52),(0x2a33e4e0aab318eddeeb8,24,56),(0xf010dab4ee871f1f2e50,25,43),(0x4601b757542446d761836,25,53),(0x81fa30b218ada6b184a8,25,54),(0x4412582efa8a12d379b92,25,59),(0x383d935cd0a11db163550,26,36),(0x75a7c1ec2a757929c8376,27,57),(0x8ba494c2e7eab1cd1c8c,27,59),(0x835017bbf52b8a8d02064,28,61),(0x1bda214c195560aa0b324,29,29),(0x56c9bf49662e5020f9208,29,45),(0x57facf967c66829ef7c08,29,49),(0xbd3f9adeeb1f995a3bc2,29,59),(0x19cd0e890ee6b99b14f0,29,60),(0x296971941fa20386b456c,30,39),(0x74610ae888da77c6c45b2,30,55),(0xee7ab9df171212f0ddde0,31,52),(0x77b615c3873b9b942fcd4,31,53),(0xcf613010511777c7834aa,31,58),(0x24d3d8c46ee329a902958,32,57),(0x4e96b6207230275232686,33,47),(0xdb9390492b15855d7ff28,33,49),(0x528f5189f26614afc7f4a,33,61),(0x12699c09ec6cf535e6136,36,38),(0x2aaea05bf18a4f09a38dc,36,41),(0x1140c3f3a60d74a8c7040,36,42),(0x5fb22e01b18f42afb4f,38,43),(0x246aff3c5d5e9e1adc20,38,45),(0x473023dd47655e76830,38,57),(0x93b46a6add58d9b03ace,38,59),(0x1fbf94f3990d082a04ce,40,43),(0xcff6b450277c3de8d44,40,52),(0x2ce4bb9d6e7817751fd,40,53),(0x617e61b87da1fa2278b,40,58),(0x906973186edfce8f055f,40,61),(0x60ea2ea70ae0251e7176,41,59),(0x6bb4fc6460fe5344e2ef,41,61),(0x2528dee0c6ca05c36277,42,55),(0x1e04af3d697af33fcd476,42,56),(0xc24aab0227eaa67b368a,42,57),(0x1619682a856bcbc176c6a,42,61),(0x1da450eee838105c0770e,43,47),(0xffb3211b2de39ca90716,43,48),(0x485cd0b7d8bb2b2f5a75,43,49),(0x19bda186955808eaae3d2,43,53),(0x1dd95fda9e3d24de80b41,43,56),(0x72140b69cfa18ff02a15b,47,54),(0x16989f299e6223f3745b,54,56),(0x1508c40ad1ac9824487fc,57,57)]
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
theorem conclusion : AffineWireTree.Solves t3675 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3675

namespace W113Vega13.C08.N3676
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3676
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3676.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 17 → CachedRows.Data := ![⟨2,0x264155abbe652b1ce0,0x1110201011001,[.raw 2 0x15fdd7d 10 0x13c02013d0131012706]⟩,⟨2,0x226819139d1d03c1d8,0x100101210001,[.raw 2 0x37dddfd 13 0x1937012b012a19070133020304]⟩,⟨2,0x802fbc8324fffa988,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x21982fa6214159d70,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xc5cc7ff28bf688810,0x102001010011,[.raw 2 0x37fddf5 10 0x13102013d020a020306]⟩,⟨2,0x39070cd6891991fa8,0x102001011011,[.raw 2 0x37fdd75 10 0x131020304013d020a04]⟩,⟨2,0x3a7555c3ec65296678,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x3b8d97e0e9b14498f0,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x117fac19ecddbe2bb8,0x1001210100100,[.raw 2 0x1f777df 10 0x13d02013c0131012706]⟩,⟨2,0xf3ca006fd2779308,0x1002110100100,[.raw 2 0x1fd77df 8 0x13d02012e020304]⟩,⟨2,0x333b99363dda141d0,0x1010110120100,[.raw 2 0x1dd77df 15 0x1933012b0126322419090131020304]⟩,⟨2,0xfecfe604cd5d2370,0x1210110100100,[.raw 2 0x1dd77df 16 0x13d013c0137013501330a0131020304]⟩,⟨2,0x3da677e3428ae352e0,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x1cb0c1aa2d31e0e88,0x1210100110,[.raw 2 0x3f777d7 10 0x13d0131012706013c02]⟩,⟨2,0x9edb1ac93921c2bb0,0x1011010201110,[.raw 2 0x1d77f57 13 0x1330203041937012b012a1907]⟩,⟨2,0x7de6030a6a93ea280,0x1012010100110,[.raw 2 0x1df77d7 8 0x13302012d020304]⟩,⟨2,0x6abf41ef1f46b408,0x112001011011,[.raw 2 0x35fdd75 8 0x12e020304013d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3676.length) := [(0xcb6b6c734e8bb5400,3,38),(0x154f25f903fe78e260,3,42),(0x9641cfa79a5235408,14,43),(0xaaeb18e2d65eb271d8,14,47),(0x4cce2ece6b68362810,14,58),(0x1af49d33b0bec59d70,15,36),(0x62819b50c0be979d8,17,47),(0x150e0d817c681d4ca0,17,55),(0x5850078abdd59e6010,17,56),(0x59d19a32a07dda8f2,18,43),(0x180f64ea77f98679b8,18,47),(0x943dde8f58c586e8,19,43),(0x9f58b84a9f419cbe0,20,20),(0x30722694245574e7e0,22,32),(0x1c18a2ba92ff892a00,22,33),(0x7835a8db37b4351a60,22,36),(0x122db8dae19288bef8,22,39),(0x28275234541f558720,22,59),(0x1da61edde7e8fd2510,23,49),(0x243e492b741ef42b80,24,25),(0x451ced1565dcf8f60,25,43),(0x336fbffffecd26a6b8,25,49),(0x3c04f81fc75a14d8c0,25,53),(0x550e92767945fc190,25,58),(0x8c7657e64bb762158,26,59),(0x17432d07c667e5fc38,27,55),(0x36cd0c36c5b2fd6858,27,56),(0x79597d66e71a703a88,27,59),(0x3efcb6a071c378a60,28,36),(0x4bf84fc09a663b7f68,29,49),(0x249b10ac6ed256aaf0,29,56),(0x125ebb0ce0a732be80,29,60),(0x5d869b526ffada52,30,43),(0x91e3a6c2acd10e81b8,30,55),(0x16ac1e84924698380,31,32),(0x12e9e43d34e91f428,31,43),(0x2765578f7de1c52fb0,31,49),(0x1f8c973bcd0302dd30,31,52),(0x9db107610070deb9d0,31,55),(0x74ff01e2d8f43827c0,31,58),(0x138de9e6fe67c1ac50,32,36),(0x512d3d5ceedacc4138,32,55),(0x4953c8c988a6629a68,32,56),(0x32c99f09bdc5cb2500,32,61),(0x4d18b1d6d0995f3450,33,49),(0x10f23f52a4385a75f0,36,38),(0x14221a28bb33097a88,36,42),(0x6ae70990e9f87df04,38,49),(0x974320b5f99ec4830,38,59),(0x9c20ea31dbee2b98,40,43),(0x1e813b34d97694d4,40,59),(0x36d8d5f43b3ba6e7,42,43),(0x14c941a87d67e92134,42,55),(0xfdfc676c26f98d808,42,59),(0x27330c6a61b070d4b4,43,47),(0x85941632a5a8f2b4c,43,52),(0x9f85ba09dec4c34b0,43,53),(0x863907f97540c2c06,43,55),(0xea3b964114c39fd5,43,56),(0x1257a26fd3d99af6e0,45,56),(0xb104ffe810bdb324c0,47,54),(0x8b47d89c6b9fc48ef4,48,59),(0x3cae346e7b3c6e20b8,49,56),(0x866491a9e45e97d844,50,55),(0x83a1ea65a57d26b1d0,51,57),(0xe3b01431f1e2258bdc,51,61),(0x6c9d2a06f291258cbc,52,53),(0x81b165d45308eff6dc,52,57),(0xf927dab5b94b013554,53,53),(0x55d12783c3f6ddb38c,53,59),(0x2c549c77a5330027fc,54,55),(0x4feabd216f3b061710,58,61),(0x64e245f1c434bb92e4,60,60)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3676 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3676

namespace W113Vega13.C08.N3677
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3677
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3677.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1b1cadada74a12e9f94e,0x110101210001,[.raw 2 0x35dddfd 31 0x32381934192f022b022a32240a200a1d0a1c1416320a6417013c020c020306]⟩,⟨2,0xf54220a937147a440bc,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0xdeae4cca1f8e7d50940,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04013002]⟩,⟨2,0x36a8057035bffebfe08,0x1010101120,[.raw 2 0x3f7775f 12 0x13c020304012e0224020c06]⟩,⟨2,0xaa615aea656bbe0fd26,0x1001010101120,[.raw 2 0x1f7775f 12 0x13c020c020306012e022404]⟩,⟨2,0xf61f451aab6df7a457a,0x110101010021,[.raw 2 0x35dddfd 12 0x12e022404013c020c020306]⟩,⟨2,0xbc802732dc46326f2f2,0x110101011021,[.raw 2 0x35ddd7d 12 0x12e0224020306013c020c04]⟩,⟨2,0x15e9c08f82358ca60034,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x68ee8bc101b07a9f274,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x1926ea5e7a1bf5cb9f3a,0x11010200110,[.raw 2 0x3d77fd7 25 0x13c020a0402932f082b032a281f1e160a1532120a1002ac11]⟩,⟨2,0x1835034c41f0e0abbbc,0x11010201110,[.raw 2 0x3d77f57 15 0x13c020a020306192f012b012a1907]⟩,⟨2,0xb3b4ca5fec30de1cb18,0x100101210001,[.raw 2 0x37dddfd 13 0x1937012b012a19070133020304]⟩,⟨2,0x28f0252dd23e97ca51e8,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012c020c04]⟩,⟨2,0x6db064ec03639d8efbc,0x210010001111,[.raw 2 0x3df7f55 12 0x1350203040133012f012d06]⟩,⟨2,0x9a78e6560cd54c98b38,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0x9933c15b1e4bfb44c42,0x1001010121100,[.raw 2 0x1f7775f 17 0x193c012b0126320c3203190b012e022404]⟩,⟨2,0x9b7a5be7a2e6932b4b4,0x1001010120100,[.raw 2 0x1f777df 17 0x193c012b0126320c1909012e0224020306]⟩,⟨2,0x3845b9878882958ee86,0x110121010001,[.raw 2 0x35dddfd 34 0x1963a01963902ac340b2b05290628052602ac24321f3c1d04bf15013c020c020306]⟩,⟨2,0x2eaf8071237b75bc2e4,0x1200101111000,[.raw 2 0x1fdd57f 8 0x12f020135020904]⟩,⟨2,0x1192e8281e1ef4555c40,0x120111100,[.raw 2 0x3fdf55f 27 0x283c1434052f012b052746240820021f1218460341150130020c04]⟩,⟨2,0x1a4457c4dc44640ac8,0x1000120111100,[.raw 2 0x1fdf55f 28 0x283c1434052f012b052746240820021f121801820c46034117013002]⟩,⟨2,0xb8e1a9fe8d8131ce3be,0x1001020110001,[.raw 2 0x1f7f5fd 19 0x193c012b0128320c1909013b013a0137020308]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3677.length) := [(0x1a955c7b1944be000034,3,40),(0x23a45928ccb71fe7238,3,41),(0x785a69657830634a7d8,6,29),(0x60de7e48829b7771c50,6,42),(0x9daba7f63b823d3c608,10,40),(0xc416ab90156448d09e8,12,42),(0x1d42c2ac627dab96618,13,43),(0x7956e3e4b70d5c9ecc8,13,45),(0x5b5abeacd1f8f2d81b0,14,25),(0xd853069d2372b9103a,14,43),(0x40e99d262ec78c5c7e8c,14,52),(0x2f375653d161100841b8,15,36),(0x34b1c8da5a82404455d8,16,36),(0x1700e6ce7fc49a4f79ae,16,60),(0x9898e89cbc983477d2b6,17,47),(0x1aff117435b5876c737c,17,56),(0xa3dcb53eaee524820e6,18,47),(0x2cd887fabd7692f6aace,18,52),(0xc494a001a0e4a5b18c,20,20),(0x989d64b61360e5e6e10,20,36),(0x2e32801adcba71f0d8,22,32),(0x78a5ab5ae2c0b711fd8,22,52),(0xb2c09d0aa6d6be5d1e0,23,29),(0x1a31dbb105b4e02dcee,23,49),(0x12fabde5d1521a413284,24,25),(0x1682ecc4b952afed804,24,43),(0x3386d21adc7fbf2b85b4,24,60),(0x11bdfd67af1197a8246,25,43),(0x637c9e35fc787bec46,25,45),(0x15d9404d1ba98d263e7c,25,60),(0xafe2a96d52b03eb0e6,26,43),(0x17154e947b9ecd7e2d9e,27,52),(0x23b6cb4dbccbfdeefe2a,27,55),(0x7b105ba4fd3bafcf28c,28,32),(0x12d89473600366462816,28,55),(0x2a109e72f74713cc71b0,28,56),(0x2f10e600dd738aba145c,29,29),(0x23fa9167d0d277561378,29,45),(0x1a4ac513258d5fb32e1a,29,47),(0x16a5a3c5e45b5c77d9b0,30,60),(0x1507d00aeaf6aa37cb9c,31,33),(0x624bed2b1dbd61585fa4,31,52),(0x10120b09aa8014a97890,31,58),(0x2583662fa2b80a129578,31,60),(0x4a84b6391ded314c57c,32,32),(0xcce26f5fc0fe9b2a9c,32,40),(0x1cfa7e69de24e4869de,32,42),(0xe9a4868515f23a0e27c,32,57),(0x5a2d3a0a8faf837eba4c,33,36),(0x2e7fa68c28f20b7bfc30,33,47),(0x1b282de17da9fb478ff4,36,38),(0x56f0e16c9d931bb9208,36,41),(0xabe75f7e8b74b39b2ba,39,57),(0x8181304fe16f276c0f,40,43),(0xd6233d8aeac7beb927,40,52),(0x2df4f5be57300a40386,41,59),(0x65103f4aae169ac1c47,42,52),(0x2725de806a3807051c7,42,56),(0x4e4035b9562dc0d199,42,59),(0x53902201672f016c7a,43,43),(0x22c7e4aea0f07a821cc8,43,47),(0x4bd35cdb13faad4961b,43,49),(0x7e300655a4142d1c1f7,43,52),(0x45d276fee6f8e3ef7cb,43,53),(0x6c98d307994cc6c6520,43,60),(0x439ed0d85899c047308b,47,54),(0x234d0af49ccd36f221e0,52,53),(0x8ad983db7dc44886a67,54,56),(0xcfc4ad35350a9452a9e,60,60)]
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
theorem conclusion : AffineWireTree.Solves t3677 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3677

namespace W113Vega13.C08.N3678
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3678
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3678.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x5f1f7633f29e410,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x2da205a7f0ccbd8,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x68da6068a50b48,0x1101001020011,[.raw 2 0x177dff5 13 0x131020c04012b192701261907]⟩,⟨2,0x746f5f38686070,0x100101211001,[.raw 2 0x37ddd7d 21 0x2ac37092b042a281f0a1e2816321202c50f013302]⟩,⟨2,0x98308d2534e308,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040133022404]⟩,⟨2,0x7d7b4f0681e68,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0xc971c75e010a20,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x4e13fa02613998,0x1210010000111,[.raw 2 0x1df7fd5 8 0x135020c04012c02]⟩,⟨2,0x4445c187f241a8,0x1210010001111,[.raw 2 0x1df7f55 35 0x135020c0203064b3a01c8384b3619336431322d012804263225141d1418141402de19]⟩,⟨2,0x50d71102df71f0,0x1211011000011,[.raw 2 0x1d75ff5 8 0x130020c04013202]⟩,⟨2,0x19fdd5bc82d8f0,0x1101111002,[.raw 2 0x3f5d57f 38 0x7e83a03f4391938152b012a1927078424142101c81d141701d21401d2120c8e190135020c04]⟩,⟨2,0x428ea9e07200,0x1011011200011,[.raw 2 0x1d75ff5 14 0x13a013301300224020c0a013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3678.length) := [(0xa018ac3808b3e98,1,58),(0x64faa33f01edd30,2,56),(0x218fd54a17d8d910,3,14),(0x72ff3aa5d2158e0,3,18),(0x7a506117738320,3,40),(0xae971628ec2b0e,3,43),(0xb958fbbf1db56b8,3,58),(0x1c0f4b45202ac548,6,14),(0xb6f250ee3ee88d8,6,16),(0x13edf9d1f727e290,6,18),(0x158043d7b47f070,6,29),(0x18d00094a0e53f8,6,38),(0x4ecbb8c254ddd8,6,40),(0x7cce6c349cd7f4c8,6,45),(0x1c54eae1eda9454,6,47),(0x1edf793cb4017b48,6,49),(0x19c7069e9d7cbe74,6,53),(0x106eca93302be924,6,55),(0x81cd05ba79e280,12,22),(0x770dcae11059600,12,25),(0x52677696c2e4960,12,26),(0x71f403bff03e3d6,12,43),(0x59bea1ca9c27a30,12,58),(0x6401b19e73dd80,14,33),(0x11353e4df0893b28,14,39),(0x5711c8607e6c1e,14,43),(0x14e28baf55a56e0,14,49),(0xf22387bf814a928,14,51),(0x302ebd8eb9b630,14,52),(0x1dd452dd0c515350,16,36),(0x3efea4a521eb20,20,29),(0x126205a0b1c436d4,20,36),(0xac8264b3b9b94f0,22,36),(0x5e813b91bd9280,24,29),(0xbfabf20aa129e0,24,46),(0xd245f2683bd788,24,49),(0xd840697a9753e0,24,52),(0x2336327e687d970,24,58),(0x766fa34f98ed00,25,36),(0xc761a4ffdf7488,25,49),(0x7756fe22ce7360,29,29),(0x238b42886ee4d94,30,36),(0x373cb75ff9f3f0,32,32),(0x33252e902e13818,32,47),(0x56985866c12c28,32,53),(0x2269df69ae9e998,33,49),(0x510733cd842db8,33,52),(0x1800843ce003430,33,53),(0x14cda88d7c15e20,33,56),(0x8823ecff9ea28,33,57),(0x35818f9306fcb68,33,58),(0x334f03c85e49500,35,47),(0x77e9b9c1706e616,36,39),(0x3d2561543f0490,36,42),(0x3c8ce9527455860,36,48),(0x3926a1635ed8960,36,54),(0x140b3e841a0e7a,38,43),(0xdc6b70651388564,39,45),(0x14b3ec98d82ac580,39,53),(0x122592f4e61c124,39,56),(0x41ec59a6357f0270,39,58),(0x3358610e99954cc,43,45),(0xb258f3c62dde06,43,47),(0x8d5c6d95090f5f,43,48),(0x162236004246397,43,49),(0x20798115d496122,43,53),(0x2be67e327706bf,43,54),(0x24bb8fc728617ab,43,58),(0x9829aa1ddbe003c,45,51),(0x79302cbc86bc2a0,47,49),(0x32e76cb8600cb29c,47,53),(0x14a39bae786369cc,47,55),(0x10b8d15d2f5bba40,47,58),(0x527ded0e47acc20,49,49),(0x6b8bb8e6dcde4f4,49,52),(0x34022561b636b50,51,56),(0x1d0334c6ab4cce14,51,58),(0x363d6dc0dd94de8,52,52),(0x1b31b199371e1b48,53,53),(0x5692e7ba22993ec,53,56)]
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
theorem conclusion : AffineWireTree.Solves t3678 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3678

namespace W113Vega13.C08.N3679
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3679
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3679.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x3e014cb144fec39db442c,0x210010000111,[.raw 2 0x3df7fd5 8 0x13502012f020904]⟩,⟨2,0x15a6450b36612c5bbf5bc,0x210010001111,[.raw 2 0x3df7f55 12 0x1350203040133012f012d06]⟩,⟨2,0x241436fa6652375781120,0x100101211001,[.raw 2 0x37ddd7d 12 0x12d02240223020308013302]⟩,⟨2,0xacc84551924534db437c,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12f020904013502]⟩,⟨2,0x2adbede9898b86ade99ec,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x833751b3649fe7085310,0x100100121100,[.raw 2 0x37df75f 27 0x1320219360f330a310a240221081d061904180414040e020d2817]⟩,⟨2,0xc6c184decaf7ba642bd4,0x100101011021,[.raw 2 0x37ddd7d 10 0x1310224020306013302]⟩,⟨2,0x159cbcf33be8937f47450,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x3edc6e9d48782b514e0,0x101001020011,[.raw 2 0x377dff5 31 0x131027d364b33072b022601fa24142132201419321814155a145a0f03db19]⟩,⟨2,0x35c69599b5d9f8ee9710,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x302f93c81a3c0403e1050,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x1a9db154d12352e056810,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x175fd8a6a137f74f7d010,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04013002]⟩,⟨2,0x1021c1ee7c20d3f15dc2c,0x100101010021,[.raw 2 0x37dddfd 10 0x1310224040133020304]⟩,⟨2,0x6a72479b73ccb1bf97f8,0x100101210001,[.raw 2 0x37dddfd 12 0x12d02240223060133020304]⟩,⟨2,0x1ad3291df001664b80644,0x1211011000011,[.raw 2 0x1d75ff5 8 0x130020c04013202]⟩,⟨2,0x1a63824e95adf5f33d864,0x100101020011,[.raw 2 0x37ddff5 15 0x1310224041933012b012632031909]⟩,⟨2,0x8768b713f40dbb358560,0x1010010121110,[.raw 2 0x1df7757 12 0x13601330132020108012d02]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3679.length) := [(0x6f9b36d510df8b9a533b8,13,49),(0x130ea215e783a7cbdcb38,13,54),(0xeb6d457265a726a079e8,14,24),(0xe936b6d9cd350be214c,14,43),(0x4603030a2d01e2029e6ec,14,54),(0x2bf0d51a787709b3389c4,15,54),(0x74e15c98ff65052bfb1b8,16,36),(0x3a7f605dd53c780fd2e04,16,47),(0x2bf0d51a787709b3389c4,16,53),(0x179ead30afc7f260decac,17,47),(0x1b8d40104c48d2987b420,18,32),(0x794d39d8b9209199126dc,18,47),(0x90e46027cf2826acd4e0,18,49),(0x8cfa2e3ea8d3ced99cd0,20,21),(0x17237b33a99124c81c000,20,32),(0x49567c9ac54a42f776830,20,54),(0x10c251eb9f6215c7aed68,21,24),(0xdff189bc92df53ff8eac,21,39),(0x43caaa5e31aecd6e07ebc,21,44),(0x7be34e2da442da631c2b4,21,51),(0x83017243802695b98500,22,24),(0xfb561fb1a02deee98600,22,25),(0x7c1da5dcfdc86aec96c28,22,35),(0x43c660ac4ee40d7484,22,39),(0x97d63b765df9aabe6b8ec,22,54),(0x1bcef6e46a7e23ff1750,23,32),(0x16b37345253ac8cc2bd28,23,45),(0x4ad223fb30fd6d91402f4,23,49),(0x2bd27bdcb2659709e29e0,24,29),(0x108ce3b7d5620a979f2d0,24,31),(0x25736e265e6fadb846a4,24,43),(0x1b21290fe56fe945db3c8,24,54),(0x3a4981ffa703c77033e90,25,45),(0x22ac850d322fa3c0a1d70,27,39),(0x5d5310509cd2ca3a5660,27,45),(0x35bb5f90ab78f1e23d958,27,54),(0x50abd85a5df0d8a25458,28,39),(0x97ca180160716fa83890,29,29),(0xd6b0e8d20c1be9bb8818,29,31),(0x3da9a0510f6163e47b390,29,45),(0x40ae9f4943416a1934b04,29,54),(0x2ac04fab3d5bbf8eb0920,30,31),(0x1a1e635b1ef5e22ef444,31,39),(0xfa4d899bee8a61cedfcc,31,48),(0xb17d43dbdcb6d6a03f9f4,31,52),(0x6be673ab0aa0c371ced78,31,53),(0x2412c9cae306624f508a0,32,32),(0x580883e9e92dcaa085c0,32,42),(0x52e8e91cd3c310bc48b98,32,44),(0x50abd85a5df0d8a25458,33,44),(0x1df435a0b10a5055d4eb0,33,45),(0xaa2a5a54a02ca6fc36e90,33,47),(0x1206534974d4b245150b08,33,49),(0x1e2b2585aa7475fa20bf6,35,43),(0x10bc2297feff61594bba8,36,38),(0x11a03b4735fe36ad8a80,36,40),(0xe98175eb0df26a8ed9c8,36,41),(0x18bd84bfa6c79e7c57a38,36,42),(0x155679fae50ce2314b8,38,43),(0x76a8c4a27652fdf8123e,38,45),(0x633ae4b1ed09c092359c,38,54),(0x8f3a4aa8ad923fb3d6f,40,43),(0x724935451c1a81502d5e,40,49),(0xd87fd8d46b8ff566b42,40,54),(0x5d28efb54797c8e8552a,41,49),(0x62d7baa66e224d061728,41,54),(0x1cd0caf5ff3c61f3bba96,42,49),(0x22fe8632954a3b97b6819,43,47),(0x3d20de866b3ca54eac4a,43,48),(0xccf976c7f9f090898020,43,49),(0xa519d71429d5ec030426,43,52),(0x11681d0802f297fe2ecaf,43,53),(0x7b1ba3a7318c8b20f375,43,54),(0x400998940f0312df7b302,47,50)]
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
theorem conclusion : AffineWireTree.Solves t3679 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3679

namespace W113Vega13.C08.N3682
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3682
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3682.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x18fdc966f42a5b2c230e,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x2db6e1c9f3f915856c8,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040133022404]⟩,⟨2,0x306ea1401e2b7ae6bc4,0x102101011001,[.raw 2 0x37ddd7d 8 0x12d020304013302]⟩,⟨2,0x1241610de1025709e85c,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x4123f892e72ef8de23e,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x7cb552a803b3c8375b2,0x1101210000,[.raw 2 0x3f5ddff 32 0x1370219340f321931282f042b64230420141f041a2e160e1240101e0e01af1b]⟩,⟨2,0x75aaf98347039c85474,0x1101211000,[.raw 2 0x3f5dd7f 35 0x137020304492b252a01280dd62314200a1e141a0a160a1305da1002f20e0a0d0ea119]⟩,⟨2,0x30a5d57553f2c00c79c,0x1001101210000,[.raw 2 0x1f5ddff 33 0x137020c0401fa32193101e1300b2b012803c2235a1f141e6e1664100a0e03f417]⟩,⟨2,0xb08afa830af117219a4,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x7c1e9d70c4581bb8c46,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04013002]⟩,⟨2,0x1830c2abbec69785786,0x101001020011,[.raw 2 0x377dff5 13 0x13102012b19270126320c1909]⟩,⟨2,0x15855a28bcf90f0fca2,0x1101001020011,[.raw 2 0x177dff5 13 0x131020c04012b192701261907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3682.length) := [(0x8cba1150831e8ccece4,3,13),(0x21c73845172226a2b96,3,38),(0x33f1a4bd7bb8863236a,3,40),(0x40664c2111a5c440f4e,3,41),(0x13438477209f96e0bebc,6,17),(0x1f30cd9a4b6c72ff1cd4,6,18),(0x3d141ef804494c19a300,6,24),(0x7480ccf3c6093a5f11fc,6,29),(0x782daa0217e25493378,6,38),(0x34a347d69b8fcc874572,6,45),(0xbfe5a7d3c7768f745ec,12,17),(0x14178de57ec8251126e,12,42),(0x1434ac51c358fbef270,13,43),(0x60727f3be5c07219842,13,49),(0x1e924a462307d48cc27a,13,52),(0x4a24a826fb99fcd90f6,13,53),(0x1cb3d410251162657f0,14,43),(0x125086e55f8fbc175e60,16,35),(0x4f2413e02e16e7ef953c,16,36),(0x6a1c6ce8f920c248471c,16,47),(0x220abd9dc886228c68d0,17,35),(0x7e6a5920da993b74a4,17,43),(0x5d3a4b36ec16774a504,18,32),(0x13f8201aa8983afbf24,18,33),(0x4960c7c3fd778b1eec0,18,35),(0x2d63804aff85aaf7e3a,18,43),(0x143d07133ac9eb594376,18,54),(0xb4c476bd51a78c3452,19,43),(0x586f3d2fe348d01adc,19,47),(0x4d2dc8cb1204c29c81e,19,49),(0x287f3f80db3867b9336c,20,35),(0x4b414f9b5568565b0be,21,49),(0x9779928d330741d762,21,50),(0x960dd867ac02500dea2,21,54),(0x2422c925fd074a50544,22,32),(0x2715ee2864212e55b5c,22,33),(0xe44de199f042d5e9be0,22,51),(0x13d7758e6bbbca9b6032,23,49),(0x11461057085fb416e614,24,35),(0xf45777a1010f696cfd2,24,52),(0x147d065341efd742957a,25,49),(0x18af878a861a9a9f410,25,55),(0x3a0ed36c6b1d0a36d6a,27,47),(0x25178e19148da6b9bf0,29,35),(0x46a49bd657c914a9c08,29,52),(0x3362f1d8b281ca2c4d7c,30,36),(0xd52677523bfd80abe8,30,47),(0x3b770f41e22faadcc84,31,31),(0x2785f4b35d626c5f7e28,31,50),(0xc949857b2a8abd23736,31,54),(0x4e8562992b89b78306,32,40),(0x9800ece0a4ebf86cfa,32,42),(0x905443363ed167f9922,32,55),(0x68526edd4b1653472,33,40),(0x77a4bbabb8b6cd5a512,33,47),(0x164442d7f4020ebed7c2,33,48),(0x25c75593321d025fac9a,33,49),(0x6a5df830f1ecf8643d4,33,53),(0x1a1fe253624fdcc34e4,35,42),(0x956fcf6cfefaa7b7e99e,35,50),(0x2a2dfd51bd2c76e3e7a,36,38),(0x2a322125ce05f6da4ae,36,42),(0x284eb658955265eca5d1,39,52),(0x4cdfcf530595787d18,40,43),(0x1de99a6402a11d426d7,40,49),(0x4419126af850e01fc3,41,49),(0x529618a21d47a2f05f,42,47),(0x1cdfb651d99f501ffb3,42,54),(0x3d45b61454b190940,43,43),(0x82a142e582ecb2db6a,43,46),(0x1122a67bc90715239f2,43,49),(0xa3f3fbf9629d9071ef8,43,50),(0x175e3271deaab907984,43,51),(0x27ae99ffdd671c9da41,47,50),(0x3149c757ad20962164b8,48,54),(0x228b075d95d89707d3d,51,53),(0x4fbc45f1a3e88804f86e,53,53),(0x51261bc4f9f9243a6465,53,54),(0x28a7817f673e4df74cde,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3682 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3682

namespace W113Vega13.C08.N3684
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3684
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3684.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2521a8c534d6b8c0f990,0x101201010001,[.raw 2 0x377ddfd 15 0x12d0201370135013301270224020b]⟩,⟨2,0x6e8f00d74fbab921a54,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x56242fa2ddac3f10084,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xd7f86da9e01101841e0,0x100101211001,[.raw 2 0x37ddd7d 12 0x12d02240223020308013302]⟩,⟨2,0x2e77930894c025b8c3e0,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0xe748b93b4fcea122580,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04013002]⟩,⟨2,0x18d4caaaf94ba0055d28,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x21002788d992a5027460,0x101001010021,[.raw 2 0x377ddfd 15 0x1310201370135013301270224020b]⟩,⟨2,0x2cc6479900e48841690,0x101001020011,[.raw 2 0x377dff5 19 0x13102193719351933022b192702263224320f]⟩,⟨2,0x269c71b9e24aaf3ea100,0x1001101121000,[.raw 2 0x1f5d77f 30 0x1350246382d3605346e3323324b31022b0182241021021d18100e0e7819]⟩,⟨2,0xad011aca0e4b8906b0,0x1012010101110,[.raw 2 0x1df7757 8 0x133020304012d02]⟩,⟨2,0xb87d9b11e46e634bde0,0x110010020111,[.raw 2 0x35f7fd5 30 0x46382d3605346e3323324b31022b0182241021021d18100e0e7819013502]⟩,⟨2,0x5260398678e7f883b0,0x1011010100120,[.raw 2 0x1d777df 10 0x1330201310224020306]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3684.length) := [(0xa0bd56ba46fdbea0290,3,42),(0x29b2263513524dea0580,6,24),(0xe76ba4814f57b35741c0,6,27),(0x767a86330ed9f224c40,6,29),(0x582f21c86def9f77b0,6,42),(0x7e995cdeefe89c112880,6,45),(0x5e959144e524ed73c0,13,43),(0x2ce6063dd3520840fe0,13,49),(0x860e824ad0015a176f0,13,52),(0x287d4b3273c988e4d250,13,56),(0x28cb2e7e3ea6dcfaa52,14,43),(0x29d42593dc4686d3b110,14,55),(0x102e25916aa1c9b3d100,15,36),(0x6df91e285f1512986a00,16,36),(0x33ac52e5c8c66a33e0c0,16,47),(0x45c4aa3b0af6a448360,16,52),(0x15f5e9d1f512d0e7cb70,16,56),(0x379f4280935a09d74ac0,17,35),(0x4a42cc333c2cc658e74,17,43),(0x13fc27f775552885c560,18,32),(0xa42b11a34f07313bb30,18,43),(0x783a54db2a3c968fdb0,18,47),(0xa5634df431c86c157a0,19,49),(0x3f14f57eab1eb0ed6a60,20,35),(0x16a9b4c168eee8bec0f0,20,52),(0x189e9b44f0ebaee264a0,21,49),(0x214b824f50f3ac4cec10,21,51),(0x319620e80545579718b0,23,49),(0x6f29b216f0e6f76e5920,24,35),(0x189b869d0a35417187e,24,43),(0x234fbff594ed5c518d60,24,53),(0x2bdf56fd3ca7d116660,25,29),(0xc0c8216b10aabe9b3e,25,43),(0x7ca0fc579c029c63d60,25,49),(0x34efb43371d53b341c80,25,56),(0x32d82521a1771dc643a0,26,36),(0x3de31ca5a2f34d8a4,26,43),(0x40d48d268401e5f63a40,27,36),(0x2bdf56fd3ca7d116660,28,32),(0x19f5960f0d4de270c230,28,39),(0xa9bb1647b926560a570,29,52),(0xb8a94bc92ca871b0eb00,30,36),(0x715f68f024de03d8a7e0,31,50),(0x6520b746a4257ec2e40,31,54),(0x2c06bf983de817b4f60,32,42),(0x113814beb50d7b4c8790,32,45),(0x1fd2ef9a90624fded500,33,35),(0x2dbae56db2522f1c5c90,33,48),(0x77ec95e9ee4f4b68e080,33,49),(0x2108a711bf80280199c0,33,52),(0x40fcdb6214923f31e7d0,33,56),(0x1dd52cc721a274d0cd6,34,43),(0x2d1591bae6fe87595bb80,35,50),(0x7150addef13f638a740,36,40),(0x4d7a06a826dd1379350,36,42),(0x19576299863082e1d8f40,36,50),(0x7aef36d7b882c0915b8,38,53),(0x2a7dcbb6562cdec6512a,39,39),(0x12355a2aa3237936ab8,39,40),(0x17265d7fb7fd02e0ac0,39,42),(0x4c3a83e40082343b95,40,43),(0x145633ff2559d7a362,41,43),(0x8c348150549502291e8,41,49),(0x2c32f9165d96c660878,42,49),(0x385fc437602c98a0ee8,42,54),(0xdb64c8d4f89cb91978,42,55),(0x2127d28520164b235d,43,43),(0x15ef733b7bd9f7c79d8,43,49),(0x71552a8468699dfc9d8,43,51),(0x7bbda041ba282723e748,45,54),(0x1ba5f754c8cb63874f10,47,47),(0x67b8efd0061ab001a3b8,47,49),(0x44b52cd5666d66125a8,47,50),(0x3c553c7840aff0427288,47,55),(0x33f48ff3a9e0c236d960,47,56),(0xfd8efcae6854613701a8,48,54),(0x511b88d4b1c790e3e8c8,49,53),(0x68de40d9616e5775acf0,52,56),(0x4d7079f3b7e609becaa8,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3684 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3684

namespace W113Vega13.C08.N3686
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3686
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3686.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 12 → CachedRows.Data := ![⟨2,0x621b18bc7c836131e58,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0xdab418e6f95b8b56e4,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x22abaaa155c45e78450,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x861cbaab8fd1761eec,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1fc9bc5d4003734f5b0,0x101001011021,[.raw 2 0x377dd7d 10 0x1310203040133022404]⟩,⟨2,0x10763b5ca6f61374e54,0x100101211001,[.raw 2 0x37ddd7d 12 0x139012d0127022308013302]⟩,⟨2,0x21ba720d9a54a5b6ce8,0x100101210001,[.raw 2 0x37dddfd 12 0x12d02240223060133020304]⟩,⟨2,0x3cda3fb587b85434ecc,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x3d92883baf4f407b124,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04013002]⟩,⟨2,0x41e0556bf52bb17e760,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x31fc1444bdaa616c98,0x101001021011,[.raw 2 0x377df75 15 0x1310203041933012b012632241909]⟩,⟨2,0x2101bf3e3830431d30,0x1011010100120,[.raw 2 0x1d777df 10 0x1330201390131012706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3686.length) := [(0x1dee868c7c7f63ea398,3,38),(0x1ed98ab20578261472,3,42),(0x4df271b6d7d23b5ab6,6,42),(0xba0e10dc6338b878582,12,43),(0xef4e72d68098669c5c,13,52),(0x7b19f0e115e92c2041c,14,57),(0xfc5a7c3952ae6e27c6e,16,52),(0x3c4de57ebcb9e6db1a,17,43),(0x8274d57fb622553e290,17,57),(0x9f223dfbabf7dab620,18,52),(0x8a3117877ecdce21b7c,18,57),(0x10a7fc5f7265ada62388,20,53),(0x1b5c3238dad1dbf1e54,21,32),(0x464239ba6f19316ed3a,21,54),(0x70a3d74c0a190800b0,22,32),(0xed73178a3ed53bc056,22,43),(0xf2426996788b49c60c,22,53),(0x10dd2cb05f48f3d7e7c,22,54),(0x27e8178a8c97c4e1d94,22,56),(0x3a959bc3802af1fba60,23,49),(0x88c4ba7b733fc7b3698,24,35),(0x18e58e0c335f6ad46e4,24,53),(0x8bf73501eb7d19ba4,24,56),(0xa508bc3718f14f91f0,25,35),(0x5b6629877d09e0ff3b4,25,49),(0x9cfb1f0f52a9cfa2a70,26,53),(0xd2fd5a6f9ec406ef98,28,54),(0x1492a0cdfe12969a968,28,56),(0x7876b54b573e62c348c,29,49),(0xa8cd9eeba9d2d6e5ffc,29,53),(0x7e03585091b737b32f4,30,49),(0xb76862a540da661f550,30,57),(0x57b61088de4a1e9d38,31,32),(0x142c466167364f4ab08,31,49),(0xb8643832fb64db529a4,31,50),(0x361e0dd4df11ed827c0,31,52),(0xbce58dc79c7d6838ac,31,54),(0x12dbd5dd89d4cc75a4,32,32),(0x145fca89d3ad7de4368c,32,35),(0xf7990923ba8e4afae6e,32,45),(0x2334394eaf5962c860,32,56),(0x3422c28cfd3cc37898,32,57),(0xed8c8e27751e7551b38,33,48),(0x2456c9279c04c969886,35,43),(0x1101d3dd41636f653d6c,35,47),(0x61df08681870ebe09b80,35,50),(0x18a7feb070db2c43071e,35,54),(0x125094bb3a53ffbba54,36,40),(0x68393144bbaf9c285fa4,36,50),(0x108b626d9a1c6ee5ee,38,43),(0x1b23b34fb289b41af54,38,53),(0x8d360ab2f3d7d75b08,38,57),(0x9e3acc63ab540ad1a2,39,40),(0x2bc9a8ccec64c58a58,39,42),(0x1379a0e8f7d6535dc446,39,45),(0xd4064dfbc3e96c1fb,40,43),(0x5280e2d3d5a092e406,40,49),(0x164d0475c39042b1ed1,40,52),(0xa4e71ca625e46ac260,40,56),(0x1b3428831509b10620,41,52),(0x10bc954d235102c000,41,53),(0x39b93c96373b9228f8,42,54),(0x14d94678716fdb554d3,42,56),(0x37994f748619f70876,42,57),(0x20b4a42aee179b4c7bc,43,45),(0x16e507cc6c49575afa,43,46),(0x2e26a9c5d63c6df51a1,43,49),(0x3425683524c6d723d2,43,50),(0x684fd27147b3610e71,43,53),(0x19e6f481c6db3da5153,43,57),(0x154767c09f8be786e5a6,44,49),(0x14a51f125b42be63d2e1,45,52),(0x22c25a34e337118dbd29,45,54),(0x20b92d35acf562e5ee30,48,54),(0x136d48ce1c7c4fd59916,49,52),(0x240df88dcedf295fc6ea,49,57),(0xc93f46e8fcb67ccc8cc,50,56),(0x6eadcd23e301f6399fc,50,57),(0x1bc9f2328c0b6e4fcb7,52,57),(0x1999b696e6f781377bb,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3686 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3686

namespace W113Vega13.C08.N3687
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3687
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3687.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x257bc2b3100a4361248850,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xadbb1685b4cfb7e4ae12a,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040133022404]⟩,⟨2,0x453643465b04a557f4ce8,0x1101201011001,[.raw 2 0x177dd7d 12 0x1370135012d060139022404]⟩,⟨2,0x58e18bd1ea6343284d264,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x23ece5cfbdb63402b096c,0x100101211001,[.raw 2 0x37ddd7d 12 0x12d02240223020308013302]⟩,⟨2,0x21686c82e1cf71f13c2f48,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x31999f142ba600e564aba0,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x5ac18abec42e4208253d0,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x74658dbacbcab196b010c,0x1101001211001,[.raw 2 0x177dd7d 14 0x1370135012d0223080139022404]⟩,⟨2,0x222d59e5d423ccdc2c9a22,0x1002101111000,[.raw 2 0x1fdd57f 10 0x1350201390137012d06]⟩,⟨2,0x1e7b7d4099d81673e2444e,0x1001101211000,[.raw 2 0x1f5dd7f 21 0x135021939193719321930012b012a322432233211]⟩,⟨2,0x468fbec88437a1bd8a9210,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0xa21e9709ead3564e176aa,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04013002]⟩,⟨2,0x9815d688d9262b26bcbb6,0x112010000111,[.raw 2 0x35f7fd5 10 0x1390137012d06013502]⟩,⟨2,0xcaf6c1ec5a2ba773a12e6,0x1210010001111,[.raw 2 0x1df7f55 10 0x137020139012f012d06]⟩,⟨2,0x838722d16e4d07365126e,0x1110010001121,[.raw 2 0x15f7f5d 12 0x13702013901350131022408]⟩,⟨2,0xc7c810b7a5698506a123c,0x101001020011,[.raw 2 0x377dff5 13 0x13102012b19270126320c1909]⟩,⟨2,0x1020ca0932674e902e26fc,0x110210000111,[.raw 2 0x35f7fd5 12 0x1390137012d022408013502]⟩,⟨2,0x533e81fdfd5ea46aef084,0x1012010101110,[.raw 2 0x1df7757 8 0x133020304012d02]⟩,⟨2,0x4831d1c9f5ead2c942c60,0x1011010101120,[.raw 2 0x1d7775f 10 0x1330203040131022404]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3687.length) := [(0x1885ea7b5d85a85d369b82,3,38),(0x139b200d65f9188afc70d2,3,40),(0x1db1050475a93a0b6ce67a,3,41),(0xa8637529ea5da2d228fc90,6,24),(0x4c578376ff27dfba241904,6,29),(0xc674492dc68e072bbf66,6,38),(0x32e1776c2f4ef8eb4f9f84,13,52),(0xdb402b86a5fd42bc956b2,13,55),(0x8127dd1cdfef40f7dc05a,14,43),(0x1d8c31cd8ff152ff8dcbac,14,52),(0xa2210d854b67c275d2e510,15,35),(0x10614524ed7e55be65f970c,16,36),(0x46064c9d952f72d57bce4,16,43),(0x6cb61f4aadc986fceb050,18,43),(0x337a2a6be2037b57fa090,18,49),(0x3a913227866e3a61b38b9c,19,49),(0x18bde71db351ffc6530114,20,57),(0x94b22be7ea334a867c2ec,21,49),(0x16c045ffda1bb5dc8244a8,21,54),(0x1800b39cbb47c6a9318e0,21,57),(0x1bb96cb7edb229b7fce6ce,22,56),(0x3475c0930097bb39aadf04,22,57),(0x813bf1a674ed5cd814400,24,43),(0x5d956e7b3c20869bdc36d2,24,52),(0x4e6f445221b66fb49ed81a,24,53),(0x4ca205e795110f96ac6dcc,24,56),(0x125e5b126ffb7c7e8c5368,25,29),(0x205fc1f3b760913f8377a,25,49),(0x5807b6168a8db89d2df038,27,36),(0x83161d9537c40041bcca6c,27,52),(0x4beee247b713b7af79110c,27,56),(0x125e5b126ffb7c7e8c5368,28,32),(0x2ba68826079c3da638b78,28,36),(0x3e9d48db8e72d327783178,28,39),(0x2c148cbb7628011ff8386e,28,56),(0x8a41e3e925d6f21a60d4f0,29,52),(0x4a12f1b9e503f499448fca,29,53),(0xe8d9c9f22b562b5ab450ec,30,36),(0x4bfc4c27fe57030146275e,31,50),(0x12c0a72bf27738d59dc060,31,54),(0x93eb79159f910cf2048b0,32,34),(0x736197882563efa6157ee4,32,45),(0x8042d201db795f3fb8f76,32,50),(0x1b7b5e94385f5daf925a8,33,35),(0x3ae5a48c4d068edf4b2efa,33,48),(0x7d2bce675c0a3a458fdb7a,33,49),(0x16431947aeabec7912a3b6,34,43),(0x72a0289bee1cd89ce901e,35,38),(0x3fd16350f5f3fde91edb1dc,35,50),(0x12157872bd3bd0825c15bc,36,40),(0x3c134478777073835cb9e,36,42),(0x302c2a812ae9517c40635ae,36,50),(0xc5cb55b421e83c2650d4,39,40),(0x39ad2fdfc17503e2f56b4,39,45),(0x15f97bc77a379f18d2c33,40,43),(0x252244e3ba274a762406a,40,53),(0x72f09aa0b7b9d6c6696,41,43),(0x799de04439b15fadbaab6,41,49),(0x20c0082e83fa03220906,42,43),(0x6529b964cf2e2f8fc6edf,42,49),(0x903deda87491740863d7b,42,57),(0x51f55c63e626a87bfc9d,43,43),(0x45cf86c5695e886adb49,43,45),(0x19098e90e59e23531d6410,43,49),(0x239f29ee25e41799b51e,43,50),(0x8c5cdbb2923916b047380d,45,56),(0x6c27833cf1cfd78105c517,47,55),(0x140447f0f8bd41f31551f80,48,54),(0x233d27c2de0c6bf25d077b,52,55),(0x24ac6d8f07312cbd87b4b5,53,53),(0x9f607acc864bfcce9610a6,53,54),(0xf6eb15e73df07a2b6c5733,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3687 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3687

namespace W113Vega13.C08.N3690
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3690.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 14 → CachedRows.Data := ![⟨2,0x635453959cd0a4f0fab6,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x1abc6d8f64f86f8242d88,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x39fe0ab06c9bf87e8da64,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0xdaff5a80cbfdd4d15462,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04013002]⟩,⟨2,0x698f9b2506c5481c9ee50,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0xfce2bf5d2e28e4f743b4,0x100101211001,[.raw 2 0x37ddd7d 12 0x12d02240223020308013302]⟩,⟨2,0x3c444550f250f3b2447fa,0x1001101210000,[.raw 2 0x1f5ddff 31 0x1370201fa32193101e1300b2b012803c2235a1f141e6e1664100a0e03f417]⟩,⟨2,0x21c48723a8823c5a73ee,0x100100211100,[.raw 2 0x37dfd5f 21 0x132020a37053605340530021f0219041602150f11]⟩,⟨2,0x460bc0e095565775f5e46,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x2fb82042415902c5b61e6,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x98a5e49475b2ef0d3106,0x101001011021,[.raw 2 0x377dd7d 10 0x1310203040133022404]⟩,⟨2,0xe1aa238823b73b6b9556,0x101001021011,[.raw 2 0x377df75 15 0x1310203041933012b012632241909]⟩,⟨2,0x32a969ced4ed6f20a529c,0x110010020111,[.raw 2 0x35f7fd5 21 0x28380f361434052e012b08200c10080e2d11013502]⟩,⟨2,0x84713000a6d501c61cd8,0x1011011200011,[.raw 2 0x1d75ff5 21 0xa37053605340530021f0219041602150f11013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3690.length) := [(0x18a672d54952b80a606f84,3,13),(0x40c12a7dca404c0f027b4,3,14),(0x3dbb18d9dbb6e009d58c4,3,20),(0x61a4a3a0f1a3d53ebb7a8,3,22),(0xb4527448954d0afca6ce,3,38),(0x322570aa3a1d430acc5f8,6,22),(0x8c6193cc25cdb8f8f5e90,6,28),(0x6c8f621a1ed41750097e,6,40),(0xb199161a5ef4970b8ae726,6,45),(0x160fdaeaaf669c20bf3a70,12,14),(0xc1915b65cf6c09314760,13,43),(0x4455bce89203bf59a7e0c,13,49),(0xa55b1d92a5da100d2acda,13,52),(0x27223d1409abef5e0ed88,14,14),(0xa539901a470a4bd15670,14,31),(0xe4f342b7c6a6873b80d6,14,43),(0x5be6b314bc61f8e6123ce,14,54),(0x677ef40f36141aa71784,14,56),(0x3b26eda8ec37d31ca574c,16,31),(0x9bf1b107c9e2aa48f49e4,16,54),(0x65e71d3f096bdee95f780,17,35),(0x1c6283c8f83fde51b4608,17,49),(0x10c86be902eb25cc25478,18,43),(0x3afe9a21e96b1f9b3a066,21,39),(0x4b8f4fdfa6c7c35e13fb6,21,56),(0x8f6feb200b7530cc6ae4,22,33),(0x4afc273d18102e3d8266,22,43),(0x932779d39d564836378,22,51),(0x330aa4be7c1f6838f738c,22,53),(0x4023c9abee2ccc9bf3eec,24,35),(0xde448ab6a2a43eefbfb6,24,43),(0x8560a26796c3b4f2f5a4,24,54),(0xcca57322e0f4e3f8d592,25,49),(0x1ff656be9361c23d64120,25,56),(0xb6f418d62222bee5c700,28,39),(0x1dc1d5f00ef1a7eb8a78,29,43),(0x2a2960a072fe4fb6e760,31,31),(0x713219fad93ae5994024,31,33),(0x3f7e58474eb1b6dcb0b4e,31,49),(0xb6ba4ed64e8c7efeb9bba,31,50),(0x5ffab2c84b013fa9d6258,31,52),(0x281950cc33bb837fe2b94,31,56),(0xbf42a042e0f8f97ffc9e4,32,35),(0x3463f16bb5959bbeb730,32,42),(0x4111eaa55d9e9b0110d26,32,45),(0x9381c08629a795cda24a,32,50),(0x26ff5e515bbf6fccbb08,33,35),(0xe5543cd43b95c7ba0652e,33,48),(0x334c8364c688a947f3dde,33,49),(0x1ca34b27454a2842ce78,33,54),(0x4ede7d82258fdf932ff8,35,42),(0x26efac19557fe300830862,35,50),(0x606737ecd2d99332a858,36,40),(0x4b49c2aeb23caca2683a,36,42),(0x712d83a1be3bfef773514,36,48),(0x24f0f354357a3db814bbe6,36,50),(0xad51b00f73faf319ceb1e,36,52),(0x61f141b2c1d0dd75125,38,43),(0x190d04503230c8dfa287,39,40),(0x7101986a67819c441560,39,42),(0x9281ca1300b7c600420,40,43),(0x765c8f5dc2178e87b52,42,43),(0x5f951b04387661445376,42,56),(0xcf1723899b707c8f927,43,43),(0x196214a817c721dd0f44a,43,49),(0x1e16444080975fdee29af,43,50),(0x251d4ac3f36126e4be55e,43,54),(0x13302b1761dae4abffce5c,47,49),(0x17bb6ff7ef10ca1d9ca113,47,50),(0x8f8651f2de5f39ae0d306,47,54),(0x80dd84459563b32f6db24,48,53),(0xc8464e87ff2de417fbf41,48,55),(0x16a6c87e288d5dea23d7b2,48,56),(0x249f7a4d8e19aff2c9e43,49,49),(0x6d16c97415a04e871c366,50,50),(0x1bcbbe9aea32cd40e73b3,52,52),(0x1803c5580a499168049940,53,53),(0x3f8a433a63b9679df40e2,54,56)]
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
theorem conclusion : AffineWireTree.Solves t3690 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3690

namespace W113Vega13.C08.N3692
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3692
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3692.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 13 → CachedRows.Data := ![⟨2,0x2236eb28e3c0ef5f8401680c,0x102101010001,[.raw 2 0x37dddfd 8 0x12d020133020304]⟩,⟨2,0x5ff91c682ac451f4f960934,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x2c3bc6ba62c59ec3090bed44,0x100101210001,[.raw 2 0x37dddfd 12 0x12d02240223060133020304]⟩,⟨2,0x1298fb3efc0301e1b5d06c68,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04013002]⟩,⟨2,0x453cffe133de11155fbafcc,0x1101001210001,[.raw 2 0x177ddfd 34 0x193903a9383237193203c231132b092a04a623322201aa182812780e04bf19012702]⟩,⟨2,0xe6b3ec67176b1d33e163d50,0x101001020011,[.raw 2 0x377dff5 30 0x1310241391438062b0a211a20081f22180a1712152c141a10020f019b19]⟩,⟨2,0x201439d31b8c351d1f10fc84,0x1001101210000,[.raw 2 0x1f5ddff 31 0x1370201fa32193101e1300b2b012803c2235a1f141e6e1664100a0e03f417]⟩,⟨2,0x39a2b334b2a2295c85177cfc,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x294c98a770fe81d939bfcf5c,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x13b723a98d358cc21b9cbb24,0x100101010021,[.raw 2 0x37dddfd 10 0x1310224040133020304]⟩,⟨2,0x463664a0827f7c23c4d1adc,0x110010021111,[.raw 2 0x35f7f55 27 0x323932322d310a2e022b161f021a02181416121402103717013702]⟩,⟨2,0x74a3ebd0b7bd630a805ebe0,0x1011011200011,[.raw 2 0x1d75ff5 37 0x193905ee3805a330192b022903281927141f281d02d4193c1602ca15028e140d8b1b013202]⟩,⟨2,0x1e71fe2d787c9ab603dd85ec,0x110010020111,[.raw 2 0x35f7fd5 29 0x283941333c3228311430052e052b1a1f02180e140a10080e5519013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3692.length) := [(0x9bd6d3c0cb61cb1a0fb67c8,6,40),(0x160b59a78fb31cf352dcedb8,14,14),(0x8bf8b4c5a9893b4387a5a0e,14,43),(0x35269b68675271f2c1a0a5c0,14,49),(0x1b494c577b1faf30a236994c,14,57),(0x53fe5473c70e08ba944d02a,15,43),(0xd8f1a2185fc0e9f61f90088,16,31),(0xcd640b15967f98706b49aa2,16,43),(0x4c95eec063a37e938f98baf4,16,50),(0x4c6e6391b56709de92dcafe0,16,54),(0x6b0c9dfcb6955d3f827bffc0,16,57),(0x42723387cc47537b329cbec,17,47),(0xb256fe2bba6508e12a2a2a8,17,49),(0x588e1911128f036af9a0860,17,50),(0x362a431a01b71ec929e47794,17,56),(0xab311c69afa2cb70c510840,18,43),(0x4ffdca4960ea2ed701d63248,18,50),(0x765f59a3eef3826a335d61c,18,57),(0x11db0ee8173c969619f57300,19,49),(0x28cd8eebd643a30a6c2e6720,20,57),(0x38f5a52a3fd61bf27ffa838,21,21),(0x4564a6ae1e5c399a0e8cdd8,21,27),(0x4c0f4310b765aafdc77ef70c,21,39),(0x53bf5b5cadf647af6b4b81c,21,51),(0x443300076e6a65e23ca12440,22,22),(0x23f3a3d3474a9d4b0babfd10,22,39),(0x2e3f73e0b648702233941520,22,57),(0xa4bacee326ce808864f7db8,23,32),(0x7ad09af982447e0106ab54b0,23,49),(0xc557537105b90ea27de80c0,23,53),(0x79e232a1df558d8dc923f4c,23,55),(0x62fb42772bc42b4054de360,24,25),(0xec74b48dee7612990c69ee0,24,53),(0x9c07c5bf249e9e3ed91cb4,24,56),(0x4c349ef804eaa5b766a77e,25,43),(0x67969deae839a91fbdc96b64,25,45),(0x1248f2653647049fc87daea,26,43),(0x21526849e27e035340e14b9c,26,57),(0x33b25e1119888ee9d3e670d8,27,31),(0x3cb3b2aa16f639f218fcc6fc,27,57),(0x1dca66a968f723c36f49ca9c,29,57),(0x9c2fcee815f7a7a77576ae8,30,31),(0x83e1f8f85b6d06c43f1f15ec,30,50),(0x1c1526203d39b3f9f73fb838,31,31),(0xf1ea05f00208208148e0f8,31,38),(0x5816c214c4a40cdacd42fdc,31,40),(0x4e774b99d9629811d9fd948,31,41),(0x263018955e461d272fc6b670,31,49),(0x442d53fc383743a695200520,31,50),(0x2ba80a15af1d3b15664ab228,32,35),(0x2128a87bbe446d50937c30,32,40),(0x7c4b20fb06398530526df8,32,42),(0x78e56fe75a2201819574468c,32,45),(0x6129a82cfac6facb09e038,32,50),(0x95a0c21ceb5972b2520ce8c,32,52),(0xbcae18df2b75ed4132c9aa44,33,49),(0x38ce7af03e6e08f7fa2de758,33,52),(0xae1f5b69e5e3bf1815d1e90,33,56),(0xcb686afa049a0b8dbd70a6a,35,43),(0x2ab1061d31bb9566032ac0c,36,40),(0xc2d85593f0118a0148bc14c,36,42),(0x32b31f7ca0df5d205b1f9e8,39,40),(0x5618df92f0e6f572b330668,39,42),(0xc61b8c6e742fa0312a2907,40,43),(0x16ccefed3a2d2c4a5b3c13c,40,49),(0x47b99c44a574f3f48ad5e7a,40,53),(0xb190171f9ae123880df9378,40,55),(0x8ec10767043af91fb7c10d4,40,57),(0xb23812bbefc21c2cdc8e158,41,49),(0x7216a825389540daabd0918,42,49),(0x1119501c0dc5668246e94894,42,50),(0x3d384babd6018483660e7e2,42,55),(0x39326c1e038c6982d8ea700,42,57),(0x5a22d978996e7deb01c320,43,43),(0x11445fb59dd14c88e9d3a3c7,43,49),(0x807039c2de292ab00ca7a45,43,50),(0xc0acc40c60c3a2ea3d67f25,43,57),(0x5781c8de22615f46b1a1513e,47,50),(0x257123c534904cdc9d611254,53,53)]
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
theorem conclusion : AffineWireTree.Solves t3692 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3692

namespace W113Vega13.C08.N3694
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3694
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3694.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 18 → CachedRows.Data := ![⟨2,0x67b8b50b9eb16633101600,0x1002100111000,[.raw 2 0x1fdf57f 21 0x13a020539053405310530052702200218060e0f11]⟩,⟨2,0x5bf5be8b03649415a3ab40,0x1001200111000,[.raw 2 0x1f7f57f 27 0x13a020b2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815]⟩,⟨2,0x3d18afa5e0d6031e40ca80,0x1002100111100,[.raw 2 0x1fdf55f 8 0x13a020204013002]⟩,⟨2,0xc38d9a60568b786b215b80,0x200100111100,[.raw 2 0x3fdf55f 19 0x132020a3a053605340530021f0219060e0f0f]⟩,⟨2,0x85a17ff87fad610a18cd00,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x434aa1190d9d0bccf62000,0x100100211100,[.raw 2 0x37dfd5f 37 0x13202048d3803db30122b0129022819270a1f141d01e6191e1601e61501be140a0d08fe1b]⟩,⟨2,0x215dbb18c533b4b375d9c0,0x1101001210001,[.raw 2 0x177ddfd 31 0x2ac3a193102ac2f02932d0d2b072a01260784230a1201b40e04f115012702]⟩,⟨2,0x3b0b17e9f0842327dc5800,0x101001020011,[.raw 2 0x377dff5 13 0x13102012b19270126320c1909]⟩,⟨2,0x29c8d29ce71a6e25fe2bc0,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040133022404]⟩,⟨2,0x3cd15bc2c2a4224df15d80,0x110011020111,[.raw 2 0x35f5fd5 10 0x1340202020106013a02]⟩,⟨2,0x6e8c9fd82deb3515ce8700,0x110211000111,[.raw 2 0x35f5fd5 27 0xb2b012a04a6240a210a1f6e1e781b0a190a0f6e0e04d815013a02]⟩,⟨2,0xf351805901a9b8a78a00,0x112011000111,[.raw 2 0x35f5fd5 21 0x539053405310530052702200218060e0f11013a02]⟩,⟨2,0x8a9edb7d7e97b65818f40,0x100101010021,[.raw 2 0x37dddfd 10 0x1310224040133020304]⟩,⟨2,0x1a72aebb7c4c8122c8880,0x1011011200011,[.raw 2 0x1d75ff5 37 0x48d3803db30122b0129022819270a1f141d01e6191e1601e61501be140a0d08fe1b013202]⟩,⟨2,0x1395de045f8090d224580,0x110011021101,[.raw 2 0x35f5f5d 16 0x1340203020206013a01330131022408]⟩,⟨2,0x3187c328ece261b2b7ec0,0x110010201111,[.raw 2 0x35f7f55 31 0x1fa32193101e1300b2b012803c2235a1f141e6e1664100a0e03f417013702]⟩,⟨2,0x2961167799f9a167da2c80,0x11010200111,[.raw 2 0x3d77fd5 10 0x1390134013306012f02]⟩,⟨2,0x1ab417a520c06d0804ec00,0x1110011020101,[.raw 2 0x15f5fdd 14 0x134020c020206013a0131012706]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3694.length) := [(0x1d3df0c8a589fab2cbf8680,3,13),(0x11f502bda6f0aaac9ecb580,3,16),(0x9385fbe58f320c52cb4600,3,22),(0x8965800b5ff66a330e380,3,26),(0x1179fecf5d9e378fdf7a200,3,33),(0xc4721c333c83045a9e080,3,41),(0x2bbf5acdd70469e05eef00,3,54),(0x9052efebaa34b5a1e93000,6,28),(0x4d298f7e46600b08715f00,6,40),(0x2d9c82340f277b0354d780,6,41),(0x1f275de5f33139fa3974d80,12,22),(0x124555cb0178856fc6e800,13,13),(0xf392622cb4bfd0aca6700,13,33),(0x115e139965a7c777e73c280,13,52),(0x6935a99511a5be2790040,14,14),(0x18935b34c54f8faa411ce,14,43),(0x7edc9489832563610cea40,14,51),(0x46c01a5b759b1551ba6f00,16,16),(0x2c2e0b992d2ced973e6b00,16,31),(0x1428dbfaef85b64cb65400,16,43),(0x8204972891a4ae5e3790e,17,43),(0xe11cf1f2f2366347141340,17,56),(0x24d6ffbc26e69c7c5944c0,19,49),(0x6124c4f2c8532aa20328e,20,43),(0xb6aafffc0d0e00d55f72c0,21,39),(0x5b2b208ba73e1b3a632000,22,25),(0x42d6610cb726d2bc778c80,22,33),(0x66f988f1748f623bed11c0,22,51),(0xa7f08f073b7a88a92ee700,23,39),(0x36ee38d789955f26559d6,24,43),(0x11986eed91ce95e7dd7dc0,24,56),(0x2db9176493c465d7cf380,25,32),(0x50e8e840d29b2d051abc80,25,33),(0x5ba918bd2c836383ac3c0,25,39),(0x18c976b6b9a3be07dbe7dc0,25,49),(0xab8b1e7b7640288e3a6ea,26,43),(0x33538d703a864a808072c0,26,54),(0x4811da1e022b594d922ea,27,43),(0x2a0f756cab31635887c7c0,27,51),(0x15f2af65e67defc3ec9980,28,55),(0x200bdb2bdd807171a4c540,29,49),(0x64e67be6dc7b49f47aed80,29,52),(0x4ee6b423d48449238fbec0,30,30),(0xb6aeff91eab9bacbb65040,30,39),(0xed1e2df75864ca63b1b0e,30,43),(0x318a62c941cadbc409c380,31,33),(0xa3a1851a545e454a93f900,31,39),(0x3e4c4f33ab37c1dfdd900,32,42),(0x54c0796792dc584df24940,32,47),(0x23f260decd05d68619e440,32,49),(0x5af0e53290276106f95240,32,50),(0x105727c98d53227873b56c0,32,57),(0x1eed6d2b316bc8aeb4a9ac0,33,49),(0x1324f9b2f1c68d192953040,33,52),(0x116572ca791ef80ded92880,33,54),(0x131bc92afcc3fd7b6ef800,36,38),(0x18364630f46fa513504b,38,43),(0x2718a38e17858f1140aac0,38,51),(0x1e989cea07a2b7eb00c0e0,38,56),(0x186700e812682c590a36c0,39,40),(0x4424bb2850ac864a7d40a0,39,42),(0x50759891a003a662db466,40,43),(0xf19a95dc03461bf5b1e6,41,43),(0xa091228cfe2b7e9113e0,41,49),(0xc585e8464659690321ba,42,43),(0x2c5a4b4e91071ec59e60a0,42,49),(0xa2447e63bfaefd876a597,43,48),(0x42a1d8a23baf122823c100,45,55),(0x2139afa2826651e5e775c60,47,50),(0x213f399fbafe0b3a38bd680,48,55),(0x7f26494036bd929b7ea800,49,55),(0x1ca4fe1f7fd4e6f7a03b4e0,50,50),(0x69a2797d098cbaddde21ce0,53,58),(0xe2fc200aff9bb4cf8453d0,58,58)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3694 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3694

namespace W113Vega13.C08.N3695
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3695
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3695.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x2ab1375a8f5d23c1a01b0,0x1001102111000,[.raw 2 0x1f5f57f 6 0x13502013a02]⟩,⟨2,0xbf5583a5414a6f55cd58,0x1200100111100,[.raw 2 0x1fdf55f 8 0x132020c04013002]⟩,⟨2,0x12cdbb181b41f60ab762c,0x1001102110000,[.raw 2 0x1f5f5ff 8 0x13702013a020304]⟩,⟨2,0x34b273ee45c4a0d1a58b4,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x448ca1dca6503e9034714,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x152f2c6d74af83a05b2cc,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x1627081dc482a4f08cac0,0x110012000111,[.raw 2 0x35f7fd5 6 0x13a02013502]⟩,⟨2,0x2b616b59cee9ef796b968,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0xbfc54b2078493ec5e108,0x101201011001,[.raw 2 0x377dd7d 10 0x12d0203040133022404]⟩,⟨2,0x4d50d06b59e253a8bbf0,0x100100211100,[.raw 2 0x37dfd5f 37 0x13202048d3803db30122b0129022819270a1f141d01e6191e1601e61501be140a0d08fe1b]⟩,⟨2,0x10729d33d002fd311c598,0x110012001111,[.raw 2 0x35f7f55 8 0x13a020304013702]⟩,⟨2,0xf73b7946c427017ee340,0x100101211001,[.raw 2 0x37ddd7d 29 0x5391938193205310530052d052c012b0a23081f061904172819013302]⟩,⟨2,0xa40b09f451c87e5f6464,0x100101010021,[.raw 2 0x37dddfd 10 0x1310224040133020304]⟩,⟨2,0xf8bcf3c682143c5d7a6c,0x101001021011,[.raw 2 0x377df75 15 0x1310203041933012b012632241909]⟩,⟨2,0x215526ebb72e932d64eb8,0x110010200111,[.raw 2 0x35f7fd5 8 0x13a022204013502]⟩,⟨2,0x1b6191a91281c93305904,0x1011011200011,[.raw 2 0x1d75ff5 37 0x48d3803db30122b0129022819270a1f141d01e6191e1601e61501be140a0d08fe1b013202]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3695.length) := [(0x89e5ba72185b92d390558,3,13),(0x81b09705c6a2e6807e28,3,38),(0x194d41fcefe20dd10cfc0,3,40),(0x42dc5e84a9b11f1e7f900,6,29),(0x89891dfea7a644c44bd8,13,13),(0x10f29ad1288ce52a3dd18,13,14),(0x1d7be0c1a037729d1d6a,13,43),(0x7457b5075c275bb8a62a,14,43),(0x27a89f8f6ba039fe5d6f4,14,49),(0x1fbaa147e5bef299d838,14,52),(0x18ba375962ea8498f828c,14,54),(0x157d6cafca31fabeabd9c,15,56),(0xa9c0228329a8e4b07a8c4,15,58),(0xd9e16a1f01e3342a1fda,16,43),(0x97a0b4fe1de4ebce25064,16,47),(0x18f9554e331dc692da624,16,50),(0x63108d43446c11c60e430,16,54),(0x25f031e8dbeb0839dcd8c,16,56),(0x12d8a98b6b2a57ec30e2c,16,58),(0x7321e810b89dd3c5a640,17,47),(0x240ca6dd83de4d37d5fe8,17,56),(0x48f7a5182e49df6b0634,18,43),(0x21265c3ee79f59647d27c,19,49),(0xfabb765cd37d49f73590,20,25),(0x218c64219435c12d06464,20,52),(0x3a873c0812ba88d60e3f8,21,49),(0x4a732733d89bea9a42d80,22,51),(0x134bdca90206d8fa62fb4,23,39),(0x391fa6a014fd557e8a6bc,23,49),(0x165ba5edf2a0d59c8d620,24,25),(0x3cddeda220110a5c73e0,24,32),(0x14c45f7791335b776c8f8,25,29),(0x2cb0be6730f672ba67320,25,49),(0x1d5ff5509506b8df6afa8,25,53),(0x2031ab3b3f7a42316196c,25,55),(0x17b0b009340fbadb0d24,26,43),(0x3645f8fcbb4262f02f0f4,27,39),(0x25b814f8bc0c15b680a8c,27,52),(0xdcacb96ec6288c1bd4880,27,58),(0x2360fbef5bd4076d0d98,28,53),(0xa659abe93a8998d17ebd0,28,55),(0x49a0784ad51151ec97708,29,52),(0x25dc1e1ef02091a0daf30,29,58),(0x2412b32babd73a9f4f98,30,43),(0xb7e176e2b2e0d6c0b2c0,31,31),(0x318338bce1693cc01ad8c,31,39),(0x26bcc0899c17031b1a910,31,52),(0x2a68418995fdbb0c1d4bc,31,54),(0x1d3535e8a62311caa74c,32,43),(0x1fef45fbdfd29331734d4,32,50),(0x15997b27da21740059f1c,32,57),(0x1294f0e19371c22475c,33,40),(0x970c3c7dbde3d486981e8,33,48),(0xab9cdd66b10ac497ca694,33,49),(0x5887cf96170f841a00cc,33,54),(0x48506675fa7e07d72c7a,35,43),(0x3a256b07f56d9018b314,36,42),(0x40eb5bd20bd717327f9a,38,53),(0x617fa01c8ac43ee93179e,39,39),(0x9a7ac610621a71c4a656,39,40),(0x7c51853658db30fb4c42,39,42),(0x4922cd6132ac29d4fe69c,39,57),(0x24c72331a32344bdf8b5,40,43),(0x3289a5e7c6cd5b362fac,40,51),(0xa69ee839f8b5c4030e8c,40,53),(0x9f326705b3c2bd4b6334,40,58),(0x2cba73c6ae4ede0eb6f,41,43),(0x7904930d4697a1ad49c0,42,49),(0x51acee4e62828a29f5fe,42,55),(0x6baaeae7735472ff70e,43,43),(0x1fb9186b8649004663b5b,43,49),(0x9b06990eb5db1963c3f3,43,50),(0xa30e15f212950d41b5c66,47,50),(0x42417d4bfe5490138b1ee,47,54),(0xc2988178a2d9d45d344dc,50,50),(0xa0b5dcd5d6606f2b8c886,55,55)]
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
theorem conclusion : AffineWireTree.Solves t3695 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3695

namespace W113Vega13.C08.N3696
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3696
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3696.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 20 → CachedRows.Data := ![⟨2,0x1f71aa1aac6ed672a6b8,0x200100111100,[.raw 2 0x3fdf55f 8 0x132020130020c04]⟩,⟨2,0x572b307ede69e20d28,0x102101010001,[.raw 2 0x37dddfd 10 0x12d0201370135013306]⟩,⟨2,0x134830fe94c20979c8c8,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x60048b7443692b1b7b0,0x210010001111,[.raw 2 0x3df7f55 10 0x137020133012f012d06]⟩,⟨2,0x12f96c1d5a7fcb17fd0,0x1002101111000,[.raw 2 0x1fdd57f 10 0x1350201370133012d06]⟩,⟨2,0x55696353f26ba441460,0x1001101110002,[.raw 2 0x1f5d5ff 11 0x1935012b012a1907013702]⟩,⟨2,0x39d6256b860cbde1780,0x1001101112000,[.raw 2 0x1f5d5ff 6 0x13502013702]⟩,⟨2,0x827957b586e2f9b35d0,0x1001101211000,[.raw 2 0x1f5dd7f 21 0x135021937193319321930012b012a322432233211]⟩,⟨2,0x93fe6448766caaec348,0x1001201111000,[.raw 2 0x1f7d57f 12 0x1350201370133012d022408]⟩,⟨2,0x4c11cff16b0ed81d120,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x5dbc99686fedb491630,0x102101011001,[.raw 2 0x37ddd7d 10 0x1370135012d06013302]⟩,⟨2,0x89d72f4fac648ba2f40,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0x1034d7599de32799cfa0,0x110010002111,[.raw 2 0x35f7fd5 6 0x13702013502]⟩,⟨2,0x3738ebe05f026c27ab0,0x112010000111,[.raw 2 0x35f7fd5 10 0x1370133012d06013502]⟩,⟨2,0x154104af61ff4b788de8,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x92bf42e890771739ed0,0x101001020011,[.raw 2 0x377dff5 13 0x13102012b19270126320c1909]⟩,⟨2,0x13a0b8cf2cbd97ea70,0x1211011000011,[.raw 2 0x1d75ff5 8 0x130020c04013202]⟩,⟨2,0x2a7f9e0d026b77f7898,0x100101010021,[.raw 2 0x37dddfd 12 0x13102240401370135013306]⟩,⟨2,0x3c44ec850a4f76db070,0x110010020111,[.raw 2 0x35f7fd5 17 0x193719331931012b01263224190d013502]⟩,⟨2,0x28e83e0472557222910,0x110010001112,[.raw 2 0x35f7f57 11 0x137021935012b012a1907]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3696.length) := [(0xfc44998bee933fd641b0,6,24),(0x223a94b74f3ed387f7d0,6,27),(0x7a13f107de62cc3f13f0,6,29),(0x3799343459368fd8858,6,38),(0xc6d98fcbca330a6f320,6,40),(0x245101a8c481e84e9730,13,52),(0x13988852d693d3b1c050,14,14),(0x26977df4c231b4d8d6e,14,43),(0x97ad0e9ceb6e2769958,14,52),(0x12d8922da1bb7dfe8410,14,54),(0x29e6f37cae93bdcabe,15,43),(0x2a2ffcc9acf9f3b738,15,54),(0x26255392c80c3f4c4330,16,36),(0x35825fea93325bbf8c4,16,43),(0x33b5f2cc6db4198ea920,16,54),(0x36c5379017cd79f68b10,16,55),(0x2412f09eab0f0f6cc480,17,54),(0x227ae5d19dee343ad760,20,52),(0x557ebee10bd5600a6d0,21,24),(0x12b94146d982bb6b5290,21,49),(0x2ef0b06a4d663b77d48,21,55),(0x55ef4f7f0e96dd40c90,22,32),(0x4182c8aa40f756da6e,22,43),(0x303aa11d5176a399df38,22,51),(0x1981313474f1971cb08,22,52),(0x6cb08d996fe10c9d778,23,39),(0x253a2f21d981f5f9b360,24,35),(0x128fc5e61de8d086720,24,39),(0x2f00516d454d0e29570,24,43),(0x295d9349ceb82ea9a38,24,54),(0x1ff6aa786f64bc1c358,25,45),(0x2ddbc4e8ad2537421a10,25,49),(0x1b9bae82389c7e968620,25,50),(0x3aa5748eed7a1ec7100,26,36),(0xaf82fb240290e4c8888,27,39),(0x3cba2e7bdf25e7bd78,27,49),(0x97f31f0e2a18dc02a8,29,43),(0x1c69efc2e620f61c800,29,49),(0x11a6a4bc4ff71cf4e5d0,29,51),(0x257c82a8378aa08c788,29,52),(0x45ebbfff0e7f50f6cd58,29,53),(0x1f53ee0737e0736d9720,30,36),(0x2ac9fd3ddd7c42b70e0,30,39),(0x230e866455ed0ad01c40,31,36),(0x1710c18779f53d271150,31,52),(0x124336b577a603a6ed90,32,35),(0x37fe0a2522dc88ccff0,32,42),(0x40a809561be1fb7fd410,32,50),(0x779256f467d07d1d21c0,33,49),(0x48fb38e09be7b14050f0,33,52),(0x295d9349ceb82ea9a38,33,54),(0x31b505c409ac0226ffa8,33,55),(0xcf030419e8952c44ba2,34,43),(0x28bd127eb985f3c658a0,35,50),(0xb4214ae2066c2f901b0,36,42),(0x407856aa3e5a16846a80,36,50),(0x89b0314366da48dab50,38,53),(0x3c029ec2a959f1cd22e4,39,39),(0x5275255b007ef584a00,39,42),(0x29677a5955c18bdc28a8,39,45),(0xebc7f46a4446f15c72,40,43),(0x6d6203723ae7a202bc,40,51),(0x2a3fe7f8de58687ddb,42,43),(0xa432baa92de61b528b8,42,49),(0x2330bf6495ce67fb660,42,51),(0x407d195c66aef38f8,43,43),(0xec1df4bc9c565924141,43,49),(0x2e0ff2e5b95cfbe2932,43,50),(0x4ab12e98d74d9c7d4e0,43,54),(0x2c8c4a2ae5774f0c95fc,47,50),(0x3a9f0615155471553b40,47,54),(0x3edec4f304fe0caec59c,47,55)]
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
theorem conclusion : AffineWireTree.Solves t3696 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3696

namespace W113Vega13.C08.N3700
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3700
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3700.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 7 → CachedRows.Data := ![⟨2,0x38b66f35cdb9c40f7938,0x1101001010021,[.raw 2 0x177ddfd 10 0x1330131012f06012702]⟩,⟨2,0x278173f00c82f5b6e9fa,0x101001020011,[.raw 2 0x377dff5 27 0x131023232052f022b0527022112201418021502141010060f3c17]⟩,⟨2,0x61d757a8c663fabb4f32,0x101001010021,[.raw 2 0x377ddfd 10 0x131020133012f012706]⟩,⟨2,0x45522bc4d05211adf1d6,0x1101201010001,[.raw 2 0x177ddfd 10 0x133012f012d06012702]⟩,⟨2,0x5793f3e0289f731a550e,0x2011010000111,[.raw 2 0x3d77fd5 6 0x13302012f02]⟩,⟨2,0x2ab5b769a8b88c80ee6,0x102101111000,[.raw 2 0x37dd57f 6 0x12c02013302]⟩,⟨2,0xdee13a16714b8f85da6,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3700.length) := [(0xd72099d4275b61a25f4,2,16),(0x279675a6026ca701f9b0,3,18),(0x3d45231c1dd93f5cd3f0,3,31),(0x498bd24a9a565b70b6e,3,42),(0x597d92740c87d0caa5c,3,43),(0x161d155e0d0e8fa190ff4,6,27),(0xb941f0606e672f7b662c,6,28),(0x2de9872eaa7c9f4237f2,6,38),(0x9b61d416cdc5694eeadc,6,45),(0x30ee6a0febc1fd83aa38,11,43),(0x5e65cf8ea856c0e12364,14,35),(0xa29d4857af836a5235a,14,43),(0x10ee5a9b60ef0a124aeaa,14,47),(0x52b8b466675b3fa3e5e4,14,52),(0x5627b47671a92274d8cc,16,31),(0x108c82f60280b1ac3fe84,16,35),(0x1d733334b205933a963d4,16,36),(0x5e02f5313903c89d931a,16,47),(0x47b5df5d4faa4993637c,17,24),(0x14117fdf45aefba5c70a,17,43),(0x6a99bc15f54adc873cda,17,47),(0x4a52381f4bd94b096a8c,18,36),(0x64581bf9a9b93278d130,18,49),(0x2d024c0535d1cf157384,20,50),(0xcabfcb1c79b123697df8,20,53),(0xf72536d3dddc7201294,22,36),(0x51426b06dc2dc25d95c2,22,47),(0x1baf0274eef7baad7502c,22,50),(0x209a790e7bbed82d7a8,23,24),(0xc088d37c1275ed5ba6bc,23,49),(0x14e9178f160d65dfcc1c,24,31),(0x51f29657d4fa4a0e2a8,24,32),(0x1c24c75284bdf82775a,24,38),(0x2b165fbaec9b8a5ad3e,24,40),(0x1151cfd01e1ebb9458e,24,42),(0x1e2aceca53673dc65f96,24,45),(0x90580c1a130646800bd8,24,50),(0x2a9d4f55aca5bb464ea,25,45),(0x11e6b24b1f53df2ce8e08,25,49),(0xadfee974530856eb836,26,47),(0x19b0be59771c857acfd8,26,53),(0x34fbeb0fe0679e99480c,28,36),(0xad35f383b78e38f7ea8,29,49),(0x1f97b855fd4ef8ec804c,30,31),(0x8d00ede12b585eb068fc,30,35),(0x4e49d756875f1877742c,30,52),(0xa15f5ad033a30a31490,31,32),(0xf4dbfad7d63463661a4,31,35),(0xbaf9d01c26cb0f3da46c,31,49),(0x3257a74fbe1b5e5a493a,31,52),(0xc1994fa5ac2cdc05daec,32,39),(0x7f3e2baae140943bb1c8,32,49),(0x4084fb679519ca548f66,32,50),(0x30335b18c834f6bc290e,32,51),(0x19ab4e763c54bbb06b36,32,52),(0x11faf9c6012b3bafb458,32,53),(0x9635069185f4cac4cb80,33,49),(0x8197070e46357f2917a,33,51),(0x92fc3ae38d19d6ed212,35,43),(0x7da3c59c0e3177cced1a,35,52),(0x14f0dacf487cbbb56f00,36,40),(0x100d29db19c4554e3b8,36,42),(0x1f59b2f7430e7d1408,38,43),(0x26aebb023fca6767a21,38,53),(0x6b5ba984ef1126cc3d2,39,42),(0x200525186ae45dd8b3cf3,39,45),(0x1ce6a01f9baf5b4990562,39,53),(0x266187e0a98db4994d1,40,43),(0x1f888b4fe5516d7d1fa,40,49),(0x793e4d64bb4377f1e7a,40,53),(0x896f5dd897ecd3f82,41,49),(0x305824bfc45ef0fddd3,42,47),(0x11d4d81108dc96fdecf,43,43),(0x1bf3801e0edd49a8894,43,47),(0x2d5bb89857a3efe9ed9,43,49),(0xe8007a5da5d85119236,43,51),(0x31adadf68f64c78e0a0,43,53),(0x36ebee12caf0908b73f,44,53),(0x2537d3ebac698f5a724a9,45,47),(0x45676c5ecfc317b4795dc,45,50),(0xbd5fae96ec8cb31daa76,47,49),(0x2593eea6988414b67fe19,47,53),(0x25e0ece57c314945661c9,50,51),(0x50fad02c29e6f8d9bb78,52,52)]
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
theorem conclusion : AffineWireTree.Solves t3700 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3700

namespace W113Vega13.C08.N3702
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3702
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3702.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 16 → CachedRows.Data := ![⟨2,0x14008d3df18d1c794030,0x1011021000011,[.raw 2 0x1d7dff5 23 0x132025f3605312d2f2d2c022b161e28180212020f6413]⟩,⟨2,0x1771fd15d30e3968fc66,0x210010000111,[.raw 2 0x3df7fd5 8 0x13602012f020904]⟩,⟨2,0x19d5aa3d02c28fdaa1e4,0x110020000111,[.raw 2 0x35fffd5 25 0x13602053419320f2f0f2c05270221021e02190c1802172315]⟩,⟨2,0x2d73b05ab7977db90802,0x101201010001,[.raw 2 0x377ddfd 10 0x12d020133012f012706]⟩,⟨2,0x299c951e97b084e2ab8,0x1101201010001,[.raw 2 0x177ddfd 10 0x133012f012d06012702]⟩,⟨2,0x962094916137468ea38,0x100120111100,[.raw 2 0x37df55f 23 0x5f3605312d2f2d2c022b161e28180212020f6413013202]⟩,⟨2,0x13df5e53f7c10f6d818a,0x1101001010021,[.raw 2 0x177ddfd 10 0x1330131012f06012702]⟩,⟨2,0x37d9c0d86479085130c,0x100101111002,[.raw 2 0x37dd57f 12 0x12d02240223020308013302]⟩,⟨2,0xd028383952318e84392,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x1e4afeb251e4d69e9c2,0x100101110002,[.raw 2 0x37dd5ff 12 0x12d02240223060133020304]⟩,⟨2,0x1da566f6ef58455f1ce0,0x101001010021,[.raw 2 0x377ddfd 10 0x131020133012f012706]⟩,⟨2,0xacdce2426f7f8e3d85c,0x101001020011,[.raw 2 0x377dff5 27 0x131023232052f022b0527022112201418021502141010060f3c17]⟩,⟨2,0x5e7894baa5d2bac7e3a,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013302]⟩,⟨2,0x5f536db099a3480946,0x1001121111000,[.raw 2 0x1f5d57f 25 0x53419320f2f0f2c05270221021e02190c1802172315013602]⟩,⟨2,0x53c2fc285ebefa43f50,0x1001011120001,[.raw 2 0x1f757fd 41 0x7d36193403903201962f01fa2d072b022a01c82406a0230a1901aa180a1702ac0603db1b0135020304]⟩,⟨2,0xd2d11a793d0f66be95c,0x1001011121001,[.raw 2 0x1f7577d 31 0x53428320531142f0f2d012b6423061f12180a17040e0a064603461b013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3702.length) := [(0x28fad545fd6a6b17d858,2,13),(0x5c102b5abb1cf5e357a,2,38),(0x93171319403d44bf429c,3,26),(0x417b5680181b18e48ac0,3,31),(0x16dbea193a9b664a5ce,3,40),(0xa2e892e2efe2d24c95e,3,41),(0x228cf4881e4cd8cbc838,6,28),(0x473dfafcd1b54b2db230,6,29),(0x17dcdc0a1a0aa63b2ae,6,38),(0x1376a6c84b6d79357fc,6,40),(0x8829a56097fe4be3d2,13,43),(0x1ad19105527098246f2,14,43),(0xca6d1e769fa161a7fd04,16,36),(0x2326dbe470a3094cdb6,16,43),(0x7e0be28a4624c3c92988,16,47),(0x9dc252385a7633f0fe26,16,54),(0x19e58f536901110f2de8,17,47),(0x7c4319d8e27de1663a52,17,53),(0x1677220b7752cd509ae,18,43),(0x16f13e6d5b8c38c10e0c,18,47),(0xee7beafb2a7956b5da6,18,49),(0xc034f70ea83f8d13e3c,20,36),(0xea133d1a5757ac46e00,20,39),(0x2bcd33b7f938808c30e8,21,24),(0x34a03ef4831238b67e4,21,29),(0x19dcbc61b554179d7076,21,39),(0x74f6aae7d85e9a2bdc,21,44),(0x421605571ca3d7ef8c96,21,50),(0x1269420eafaaf0f1caea,21,52),(0x10431bb859dfd584810a,21,53),(0xc724d66b2f700522934,22,25),(0x4637a2d3e7ffdb70bb9e,22,47),(0x29d685fd8d188d723ee8,22,50),(0x15b8a3de65c62fab61d8,22,52),(0x61652782f69573fddfca,23,45),(0x10022caa58265de81038,24,24),(0x1acba4fbc122a6260aa,24,43),(0x13880506ddaab5383c60,24,50),(0xf22c171b70ea6834ca,24,51),(0x637d97d4ace9ad196f4,25,45),(0x47b7ad3aeed7dc7cf080,25,49),(0x7f1e831a7c0b96ad882,26,49),(0xc4ad79421ad18231f28,27,35),(0x501cd98bb1a4f4237ea0,27,50),(0x1db3886ba6d06b5feedc,28,39),(0xde684c60e26bfbc7fb8,29,32),(0x602fba0c5cc61dbcd7c,29,35),(0xf6e2e9630f554ee7f66,30,39),(0xd2950b5b4777d62542c,31,32),(0x22435f53ac4fc802634,31,38),(0x1d800200c1fde9f18c6,31,49),(0x1d59627cdffa9a54f766,31,52),(0x11e410c001394264215a,31,53),(0x6e9d163cd2cae7bc168,32,32),(0x152cf5d3360e1d02f8c,32,42),(0x6821b9673b6ec6cda26,32,48),(0x167dd8067050f5520c28,32,50),(0x6f6c9677af404b6a908,33,47),(0x94faf84ebbd8dda9cf56,33,49),(0x829204f90355e247be6,34,43),(0xba59892b313bcc784a4,35,38),(0x586e3a61e802b44a540,35,41),(0xa770519f5d82dd4c79a,36,40),(0x4b92ff569bc44c01c94,36,41),(0x7b64345823558fca94,38,43),(0x316941728e29f908089,39,42),(0xfb597e5bf1ae591e03,40,43),(0x44ae904eede715dcb79,40,49),(0xdf1f724176810682fc7,42,49),(0x4a0f6d019b8731f65e2,43,47),(0x15d1998083457df8e859,43,49),(0x5d144e8aa8cf9a1ba69,43,51),(0x8500b9d13ba9cbf677c,43,53),(0x837596dd61238696fb9,43,54),(0x546a63d4b94b63962b4d,47,54),(0xaff1a6d3d8460a565564,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3702 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3702

namespace W113Vega13.C08.N3703
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3703
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3703.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 9 → CachedRows.Data := ![⟨2,0x26dfe4adf312d7ce6,0x1101201010001,[.raw 2 0x177ddfd 10 0x133012f012d06012702]⟩,⟨2,0x8569a2b0194728878,0x1101001210001,[.raw 2 0x177ddfd 12 0x133012f012d022308012702]⟩,⟨2,0xbd3a196b1dd00c34a,0x1101001010021,[.raw 2 0x177ddfd 10 0x1330131012f06012702]⟩,⟨2,0x33cc764c20139687a,0x101001010021,[.raw 2 0x377ddfd 10 0x131020133012f012706]⟩,⟨2,0x5b78dc885cb97ed2,0x101001020011,[.raw 2 0x377dff5 27 0x131023232052f022b0527022112201418021502141010060f3c17]⟩,⟨2,0x3a4169dca32dec21a,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x72c5c8891f301d7f2,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013302]⟩,⟨2,0x5eac1539e242c75d2,0x110010020111,[.raw 2 0x35f7fd5 29 0x193514340f330f310530012b2823081f021a08180810020e2d19013602]⟩,⟨2,0x4646da271f68d00,0x1001011121001,[.raw 2 0x1f7577d 31 0x53428320531142f0f2d012b6423061f12180a17040e0a064603461b013502]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3703.length) := [(0xb5dfe37dbe6a70484,2,14),(0x20bf86302451624894,2,24),(0x17333a1496ca6d2b4,2,52),(0x1e400a26e770c10af2,2,53),(0x1aae0111cfd45f1958,3,17),(0x19cd1b9aff4af476f8,3,18),(0xd565df6aabb290e78,3,20),(0x7da705845ee07c02c,3,22),(0x2f06b2fedb6cf8dfc,3,24),(0x1f87e522c98fe804b0,3,34),(0x25f628fdcd26851b6,3,42),(0x640c730fadd1e4904,3,43),(0x1d43a02223d97f0fba,3,51),(0x1443848f6a30f3f68c,6,24),(0xb0dce6f139681c903c,6,45),(0x217dcad86f194f357e,6,48),(0x78fd8dfd26620a7bb8,6,51),(0x4f781d24abbab99ab4,6,52),(0xc62b6c62e6fde4368,11,36),(0x7e4bb99f80b5259d2,11,43),(0x1f3ffc50d671d97ee,11,47),(0x195f5c665f2b2f498,14,24),(0x25f81aa4fed5ace34,14,35),(0x381ed1304d47d4ade,14,47),(0x5718523876b5967fa,14,49),(0x8df71b30120dbbcf2,14,52),(0x1378f840ea480cfca4,14,53),(0x98c153b8af30a25f8,16,31),(0x5cbf71117919086c,16,32),(0x41501d2c5eaddf584,16,36),(0x842a5153a855e62f2,16,47),(0xadd147374108bec0c,17,49),(0x3d358495c2e69971a,17,52),(0xfa2f8cc035115ef3e,18,49),(0x2257c12ebb53a78afa,22,50),(0x9eece51e91f3c188,24,24),(0xb766aa24c28571b8,24,32),(0x11e5d89e3e872bc9d6,24,50),(0x670ca5fea13b05d1c,25,35),(0xefcf406437699bd16,25,49),(0x9a85ca70fe323fed0,27,35),(0x1ea9f94387fe81f98,30,32),(0x146db7acca298134c,31,31),(0x2d3a9617bc3d6a838,31,32),(0x240e6f91477f9845c8,31,49),(0x18af7343f054436714,31,52),(0x736142b2e7bc9cd9c,32,35),(0x720ca8cf90c3fc940,32,36),(0x137537e76bab7836c4,32,49),(0x642c48a841b2c15fa,32,52),(0x1ec276b3325577758,33,35),(0x7c20dced65a1966310,34,36),(0x67faeef0b66aea7aa,34,43),(0x24a1df103bb0c07456,34,50),(0x24a3c0409f6cc494e,35,38),(0x1e9bb077cb8f4312e,35,42),(0x14540ace5f2a33246,35,43),(0x12983cd6b7f31f9726,35,45),(0xcbf529f1c189becbc,35,50),(0x15411e428de55a102a,35,53),(0x95e04cd252d9182cd6,36,45),(0x2e2469fb19127c67c0,36,48),(0x2d944b342d569411,38,43),(0x133a1cc29b3fc8cb,40,43),(0x1d782e1ea1b7a9fc,42,49),(0xee18d948d14ce9c,43,43),(0xa3e1dd23ad166762,43,45),(0x7d19e9192cbbc8849,43,47),(0x47697d6f4cb6178e5,43,49),(0xbbc370f43c02879bf,43,51),(0xbcca5f8b776e5200,45,49),(0x16f7c0e7389c714144,45,50),(0x184b1420e4022790fb,45,52),(0x651ba0800e272b1d3b,45,54),(0x214442e2677a84c0e9,47,47),(0x26406f283950d5cd20,49,49),(0x307b2dca718fe3aa04,49,52),(0x2508e7001a79f1450c,50,51),(0x10c8f9b4fdc519b95f,50,54),(0x1b77f15da78dce624e,51,53),(0xa37e3bf7b065a8767,52,52),(0xcfe069d540186fac,53,53),(0xb815694ad32e1120,54,54)]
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
theorem conclusion : AffineWireTree.Solves t3703 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3703

namespace W113Vega13.C08.N3704
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3704.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 8 → CachedRows.Data := ![⟨2,0xd285218cf008fb8c,0x112011000011,[.raw 2 0x35f5ff5 11 0x130021934012b01261907]⟩,⟨2,0xb465e0ec330cdc74,0x1101001210001,[.raw 2 0x177ddfd 10 0x12d0223020c06012702]⟩,⟨2,0x77f2858034b4bcf8,0x1002100111100,[.raw 2 0x1fdf55f 11 0x1934012b01261907013002]⟩,⟨2,0x81e6a038fe45b330,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x17aec40a482c3114c,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,0xa50e5b80a91de14,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x3d23bf00ca39b850,0x1012010000111,[.raw 2 0x1df7fd5 6 0x13302012c02]⟩,⟨2,0x2f679f3eea93e554,0x2100101111000,[.raw 2 0x37dd57f 6 0x12f02013302]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3704.length) := [(0x1f6e8f366d46e93c0,3,17),(0x656f4e375dd281a8,3,21),(0x9c32a91a8e009198,3,23),(0x1636d1a69c79b9e30,3,25),(0x3f7fe28e43aedd00,3,26),(0xda39858b1838b868,3,31),(0x114a56835cb532e0,3,43),(0x280c0af44aff069a0,6,22),(0xee9519db93f27530,6,28),(0xaf69c6ff3a89e0e4,6,38),(0x159e639ed65bf9f0,6,40),(0x1bfc5f22d9819103d0,6,45),(0x4469dc6033bc6c3c4,6,51),(0xfc856fca8c5450918,6,52),(0x80316b867d47358,13,35),(0x210a818e76a4052c,13,43),(0x585a429df7129780,14,14),(0xc5c2d9b1140578,14,32),(0x47c0e6a350fff02c,14,43),(0x141eb7097507bb4bc,14,49),(0x16fd1c1a4c3854820,14,52),(0x1e60864cc9f56754,15,43),(0x1c0a2c8cc516d4070,15,47),(0xd96bdba35f712158,16,31),(0x8be5eca239aa43c8,16,36),(0x3648f0ef72fae070,17,32),(0x11bee2f8eb51b360,17,43),(0x778b50438a1c158,17,47),(0x4b17c78e7617b7e0,18,43),(0x5134528f51fd61d8,21,32),(0xf47fc84bcbb98788,22,35),(0x17d930f7e73335d20,22,47),(0x33653b8e6dd1b3b54,22,50),(0xbfb894c07d98dc30,24,24),(0x73b1b81e60d90df8,24,32),(0x325bf5b64e10736c,24,43),(0x2ae7a860aad31cda6,24,50),(0x457c95c6d85963628,24,52),(0x38d996273847842c,25,45),(0x16eb53cde8a2ffa10,25,49),(0x4c06dca21cbfce38,26,32),(0x3d0e45f8c3321ac0,26,35),(0x245fe9a1d4d575fee,26,50),(0xbed62d596ca0040,28,35),(0x396f6707715b16d8,28,47),(0xec92d4c1227e0c88,29,36),(0x815ee6846fd55844,29,47),(0x35079dc23bba97396,29,50),(0x28a6f763a189b2250,30,35),(0x76d5193944e21e94,30,45),(0x103cd4071fc8b6660,31,32),(0x23be55853ebf74d0,31,48),(0x1b5ecb4f22e8c59b4,31,49),(0x57720c1802dd143c,31,52),(0x2d8a68af234e6f39c,32,49),(0x16efde27de7e32460,33,35),(0xb61777f25927c68,33,43),(0x507972e359019298,33,52),(0x188ec23c23d09a08,35,38),(0x28fb95dac020b868,35,41),(0x13947de73ec82260,35,42),(0x2f339ddbcff295bc,36,40),(0x20181e07520794e10,36,48),(0x398296cbcc89c34,38,47),(0x419cfffd466a7b25,38,50),(0x3042f797dc174d332,39,45),(0x217e8208cc3b84e4,40,49),(0x449913ae763640a,41,49),(0x5bee19d0b0c3a20,42,49),(0x13b5e4fba87b77c,43,43),(0xab1c662f219659a,43,45),(0x3ac6928d1e7b32e0,43,49),(0x2abe5a290e6970d8,43,51),(0x549ee9bfca09cfb0,43,52),(0x227091a5611d669de,44,45),(0xf43cc5b863d09af9,46,50),(0x6b07a931794e620d8,47,49),(0x1916cd4ac1491c5aa,47,52),(0x3747757019dbd0da0,49,49),(0x8f05e2ace2ad31f6,49,50),(0x1027281509b7b5420,50,51),(0x176097e4f0cdbd47c,50,52),(0x534e98200b28b2560,52,52)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t3704 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3704

namespace W113Vega13.C08.N3705
open QuadraticCertificate FlatCases CachedLeaf
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
abbrev f := form t3705
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
local instance : NeZero t3705.length := ⟨by decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def p : Fin 11 → CachedRows.Data := ![⟨2,55969,0x101201010001,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x283bf,0x1101201010001,[.raw 2 0x177ddfd 8 0x12d020c04012702]⟩,⟨2,0x24ae0,0x100102111100,[.raw 2 0x37df55f 8 0x133020204013202]⟩,⟨2,0x19389,0x1011012000011,[.raw 2 0x1d77ff5 8 0x132020133020204]⟩,⟨2,80770,0x101001010021,[.raw 2 0x377ddfd 8 0x131020127020c04]⟩,⟨2,0x26b72,0x1101001010021,[.raw 2 0x177ddfd 8 0x131020c04012702]⟩,⟨2,45499,0x101001020011,[.raw 2 0x377dff5 27 0x131023232052f022b0527022112201418021502141010060f3c17]⟩,⟨2,46691,0x1011012000111,[.raw 2 0x1d77fd5 8 0x132020204013302]⟩,⟨2,93518,0x1011010200111,[.raw 2 0x1d77fd5 27 0x192e0c2b022a04a6220a1a0a16781578140a0f6e0e04f115013302]⟩,⟨2,11485,0x100102111000,[.raw 2 0x37df57f 8 0x133020132020204]⟩,⟨2,89146,0x100101211000,[.raw 2 0x37ddd7f 27 0x13302192e0c2b022a04a6220a1a0a16781578140a0f6e0e04f115]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def pts : List (ProductTerm t3705.length) := [(21983,0,0),(44849,0,1),(44673,0,2),(44543,0,3),(44407,0,4),(43987,0,5),(44294,0,6),(44965,0,7),(44199,0,8),(44224,0,9),(44548,0,10),(44719,0,11),(44205,0,12),(36147,0,43),(22196,1,1),(44073,1,2),(44883,1,3),(44783,1,4),(44175,1,5),(44232,1,6),(44408,1,7),(44357,1,8),(44378,1,9),(44296,1,10),(44285,1,11),(44203,1,12),(0x308d3,1,35),(22207,2,2),(0x9b719,2,3),(44807,2,4),(44419,2,5),(44488,2,6),(44448,2,7),(44270,2,8),(44351,2,9),(44355,2,10),(44287,2,11),(44157,2,12),(0x22f6f0,2,34),(0x14602c,2,45),(23057,3,3),(44178,3,4),(44087,3,5),(44288,3,6),(44735,3,7),(44525,3,8),(44718,3,9),(44502,3,10),(44159,3,11),(43822,3,12),(0x3159d,3,14),(0x60efb,3,17),(0x6e12c,3,21),(0x891e5,3,24),(9347,3,32),(0x285c1b,3,35),(0x389e44,3,45),(21937,4,4),(44599,4,5),(44417,4,6),(43862,4,7),(44581,4,8),(44584,4,9),(44424,4,10),(44157,4,11),(44412,4,12),(22194,5,5),(44494,5,6),(44914,5,7),(44255,5,8),(44199,5,9),(44470,5,10),(44814,5,11),(44671,5,12),(22279,6,6),(44536,6,7),(44408,6,8),(44447,6,9),(44473,6,10),(44395,6,11),(44286,6,12),(0xb9bdd,6,20),(0x315c51,6,45),(21697,7,7),(44863,7,8),(44923,7,9),(44314,7,10),(43611,7,11),(44108,7,12),(22135,8,8),(44270,8,9),(44456,8,10),(44729,8,11),(44549,8,12),(22188,9,9),(44526,9,10),(44535,9,11),(44194,9,12),(0x467f5d,9,36),(22200,10,10),(44256,10,11),(44268,10,12),(22100,11,11),(44825,11,12),(0x15f1d9,12,12),(0x32b9b,12,24),(0x313c5,12,25),(10449,13,24),(40811,13,43),(72100,13,49),(79982,13,50),(62102,14,16),(0x1c564,14,24),(0x1c79b,14,31),(29098,14,43),(0x4ce43,14,49),(0x79b69,14,50),(49786,16,24),(0x76205,16,31),(10536,16,43),(0x9afca,16,50),(0x68a81,17,49),(0x3b8c4,18,24),(28775,18,43),(3159,19,43),(24191,19,49),(0x1bb3c,20,24),(60893,20,25),(0x89939,20,35),(0x969f8,20,50),(7117,22,43),(19233,22,50),(18915,22,51),(0x4357b,23,49),(31879,24,29),(4484,24,40),(86686,24,45),(0x2e9ff,24,50),(0x196fd,26,49),(4664,27,43),(0x23189,27,49),(7203,28,43),(0x2eb55,28,49),(0x19895,30,49),(0x405d8,31,32),(8125,31,43),(0x1a5f5,31,49),(30613,31,50),(0x55b3e,32,35),(0x8136c,32,51),(0x1d2ef,33,35),(51462,33,49),(0x12e19c,34,36),(0x7549f,34,51),(0x746ce,35,39),(0x80f86,35,47),(0x11bf04,36,44),(0xe7de9,36,45),(25491,39,51),(1013,40,43),(40651,43,50),(0x1ff808,45,50),(0x19bdab,48,50),(0x212ff4,48,51),(0x68475,49,49),(0xd38f0,50,50)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def sqs : List (SquareTerm 13) := [(570,![18,2,3,0,-21,19,2,-40,16,15,-4,-24,0]),(1564,![6,16,-28,23,-1,-8,-21,-12,7,-7,-10,18,40]),(1456,![7,12,-3,40,-2,-11,-2,9,0,8,3,-11,-25])]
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
theorem conclusion : AffineWireTree.Solves t3705 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W113Vega13.C08.N3705

namespace W113Vega13.C08
open QuadraticCertificate FlatCases
theorem solve3705 : AffineWireTree.Solves t3705 goal := N3705.conclusion
theorem solve3704 : AffineWireTree.Solves t3704 goal := N3704.conclusion
theorem solve3703 : AffineWireTree.Solves t3703 goal := N3703.conclusion
theorem solve3702 : AffineWireTree.Solves t3702 goal := N3702.conclusion
theorem solve3701 : AffineWireTree.Solves t3701 goal := AffineWireTree.combine t3701 l3701 goal solve3702 solve3703
theorem solve3700 : AffineWireTree.Solves t3700 goal := N3700.conclusion
theorem solve3699 : AffineWireTree.Solves t3699 goal := AffineWireTree.combine t3699 l3699 goal solve3700 solve3701
theorem solve3698 : AffineWireTree.Solves t3698 goal := AffineWireTree.combine t3698 l3698 goal solve3699 solve3704
theorem solve3697 : AffineWireTree.Solves t3697 goal := AffineWireTree.combine t3697 l3697 goal solve3698 solve3705
theorem solve3696 : AffineWireTree.Solves t3696 goal := N3696.conclusion
theorem solve3695 : AffineWireTree.Solves t3695 goal := N3695.conclusion
theorem solve3694 : AffineWireTree.Solves t3694 goal := N3694.conclusion
theorem solve3693 : AffineWireTree.Solves t3693 goal := AffineWireTree.combine t3693 l3693 goal solve3694 solve3695
theorem solve3692 : AffineWireTree.Solves t3692 goal := N3692.conclusion
theorem solve3691 : AffineWireTree.Solves t3691 goal := AffineWireTree.combine t3691 l3691 goal solve3692 solve3693
theorem solve3690 : AffineWireTree.Solves t3690 goal := N3690.conclusion
theorem solve3689 : AffineWireTree.Solves t3689 goal := AffineWireTree.combine t3689 l3689 goal solve3690 solve3691
theorem solve3688 : AffineWireTree.Solves t3688 goal := AffineWireTree.combine t3688 l3688 goal solve3689 solve3696
theorem solve3687 : AffineWireTree.Solves t3687 goal := N3687.conclusion
theorem solve3686 : AffineWireTree.Solves t3686 goal := N3686.conclusion
theorem solve3685 : AffineWireTree.Solves t3685 goal := AffineWireTree.combine t3685 l3685 goal solve3686 solve3687
theorem solve3684 : AffineWireTree.Solves t3684 goal := N3684.conclusion
theorem solve3683 : AffineWireTree.Solves t3683 goal := AffineWireTree.combine t3683 l3683 goal solve3684 solve3685
theorem solve3682 : AffineWireTree.Solves t3682 goal := N3682.conclusion
theorem solve3681 : AffineWireTree.Solves t3681 goal := AffineWireTree.combine t3681 l3681 goal solve3682 solve3683
theorem solve3680 : AffineWireTree.Solves t3680 goal := AffineWireTree.combine t3680 l3680 goal solve3681 solve3688
theorem solve3679 : AffineWireTree.Solves t3679 goal := N3679.conclusion
theorem solve3678 : AffineWireTree.Solves t3678 goal := N3678.conclusion
theorem solve3677 : AffineWireTree.Solves t3677 goal := N3677.conclusion
theorem solve3676 : AffineWireTree.Solves t3676 goal := N3676.conclusion
theorem solve3675 : AffineWireTree.Solves t3675 goal := N3675.conclusion
theorem solve3674 : AffineWireTree.Solves t3674 goal := AffineWireTree.combine t3674 l3674 goal solve3675 solve3676
theorem solve3673 : AffineWireTree.Solves t3673 goal := AffineWireTree.combine t3673 l3673 goal solve3674 solve3677
theorem solve3672 : AffineWireTree.Solves t3672 goal := N3672.conclusion
theorem solve3671 : AffineWireTree.Solves t3671 goal := N3671.conclusion
theorem solve3670 : AffineWireTree.Solves t3670 goal := AffineWireTree.combine t3670 l3670 goal solve3671 solve3672
theorem solve3669 : AffineWireTree.Solves t3669 goal := AffineWireTree.combine t3669 l3669 goal solve3670 solve3673
theorem solve3668 : AffineWireTree.Solves t3668 goal := AffineWireTree.combine t3668 l3668 goal solve3669 solve3678
theorem solve3667 : AffineWireTree.Solves t3667 goal := N3667.conclusion
theorem solve3666 : AffineWireTree.Solves t3666 goal := AffineWireTree.combine t3666 l3666 goal solve3667 solve3668
theorem solve3665 : AffineWireTree.Solves t3665 goal := N3665.conclusion
theorem solve3664 : AffineWireTree.Solves t3664 goal := N3664.conclusion
theorem solve3663 : AffineWireTree.Solves t3663 goal := N3663.conclusion
theorem solve3662 : AffineWireTree.Solves t3662 goal := AffineWireTree.combine t3662 l3662 goal solve3663 solve3664
theorem solve3661 : AffineWireTree.Solves t3661 goal := N3661.conclusion
theorem solve3660 : AffineWireTree.Solves t3660 goal := AffineWireTree.combine t3660 l3660 goal solve3661 solve3662
theorem solve3659 : AffineWireTree.Solves t3659 goal := AffineWireTree.combine t3659 l3659 goal solve3660 solve3665
theorem solve3658 : AffineWireTree.Solves t3658 goal := AffineWireTree.combine t3658 l3658 goal solve3659 solve3666
theorem solve3657 : AffineWireTree.Solves t3657 goal := N3657.conclusion
theorem solve3656 : AffineWireTree.Solves t3656 goal := N3656.conclusion
theorem solve3655 : AffineWireTree.Solves t3655 goal := N3655.conclusion
theorem solve3654 : AffineWireTree.Solves t3654 goal := AffineWireTree.combine t3654 l3654 goal solve3655 solve3656
theorem solve3653 : AffineWireTree.Solves t3653 goal := N3653.conclusion
theorem solve3652 : AffineWireTree.Solves t3652 goal := AffineWireTree.combine t3652 l3652 goal solve3653 solve3654
theorem solve3651 : AffineWireTree.Solves t3651 goal := N3651.conclusion
theorem solve3650 : AffineWireTree.Solves t3650 goal := N3650.conclusion
theorem solve3649 : AffineWireTree.Solves t3649 goal := AffineWireTree.combine t3649 l3649 goal solve3650 solve3651
theorem solve3648 : AffineWireTree.Solves t3648 goal := N3648.conclusion
theorem solve3647 : AffineWireTree.Solves t3647 goal := AffineWireTree.combine t3647 l3647 goal solve3648 solve3649
theorem solve3646 : AffineWireTree.Solves t3646 goal := N3646.conclusion
theorem solve3645 : AffineWireTree.Solves t3645 goal := AffineWireTree.combine t3645 l3645 goal solve3646 solve3647
theorem solve3644 : AffineWireTree.Solves t3644 goal := N3644.conclusion
theorem solve3643 : AffineWireTree.Solves t3643 goal := AffineWireTree.combine t3643 l3643 goal solve3644 solve3645
theorem solve3642 : AffineWireTree.Solves t3642 goal := N3642.conclusion
theorem solve3641 : AffineWireTree.Solves t3641 goal := AffineWireTree.combine t3641 l3641 goal solve3642 solve3643
theorem solve3640 : AffineWireTree.Solves t3640 goal := AffineWireTree.combine t3640 l3640 goal solve3641 solve3652
theorem solve3639 : AffineWireTree.Solves t3639 goal := AffineWireTree.combine t3639 l3639 goal solve3640 solve3657
theorem solve3638 : AffineWireTree.Solves t3638 goal := AffineWireTree.combine t3638 l3638 goal solve3639 solve3658
theorem solve3637 : AffineWireTree.Solves t3637 goal := AffineWireTree.combine t3637 l3637 goal solve3638 solve3679
theorem solve3636 : AffineWireTree.Solves t3636 goal := AffineWireTree.combine t3636 l3636 goal solve3637 solve3680
theorem solve3635 : AffineWireTree.Solves t3635 goal := N3635.conclusion
theorem solve3634 : AffineWireTree.Solves t3634 goal := N3634.conclusion
theorem solve3633 : AffineWireTree.Solves t3633 goal := N3633.conclusion
theorem solve3632 : AffineWireTree.Solves t3632 goal := N3632.conclusion
theorem solve3631 : AffineWireTree.Solves t3631 goal := AffineWireTree.combine t3631 l3631 goal solve3632 solve3633
theorem solve3630 : AffineWireTree.Solves t3630 goal := N3630.conclusion
theorem solve3629 : AffineWireTree.Solves t3629 goal := AffineWireTree.combine t3629 l3629 goal solve3630 solve3631
theorem solve3628 : AffineWireTree.Solves t3628 goal := N3628.conclusion
theorem solve3627 : AffineWireTree.Solves t3627 goal := AffineWireTree.combine t3627 l3627 goal solve3628 solve3629
theorem solve3626 : AffineWireTree.Solves t3626 goal := N3626.conclusion
theorem solve3625 : AffineWireTree.Solves t3625 goal := N3625.conclusion
theorem solve3624 : AffineWireTree.Solves t3624 goal := N3624.conclusion
theorem solve3623 : AffineWireTree.Solves t3623 goal := N3623.conclusion
theorem solve3622 : AffineWireTree.Solves t3622 goal := AffineWireTree.combine t3622 l3622 goal solve3623 solve3624
theorem solve3621 : AffineWireTree.Solves t3621 goal := AffineWireTree.combine t3621 l3621 goal solve3622 solve3625
theorem solve3620 : AffineWireTree.Solves t3620 goal := N3620.conclusion
theorem solve3619 : AffineWireTree.Solves t3619 goal := N3619.conclusion
theorem solve3618 : AffineWireTree.Solves t3618 goal := N3618.conclusion
theorem solve3617 : AffineWireTree.Solves t3617 goal := AffineWireTree.combine t3617 l3617 goal solve3618 solve3619
theorem solve3616 : AffineWireTree.Solves t3616 goal := N3616.conclusion
theorem solve3615 : AffineWireTree.Solves t3615 goal := AffineWireTree.combine t3615 l3615 goal solve3616 solve3617
theorem solve3614 : AffineWireTree.Solves t3614 goal := N3614.conclusion
theorem solve3613 : AffineWireTree.Solves t3613 goal := AffineWireTree.combine t3613 l3613 goal solve3614 solve3615
theorem solve3612 : AffineWireTree.Solves t3612 goal := N3612.conclusion
theorem solve3611 : AffineWireTree.Solves t3611 goal := AffineWireTree.combine t3611 l3611 goal solve3612 solve3613
theorem solve3610 : AffineWireTree.Solves t3610 goal := AffineWireTree.combine t3610 l3610 goal solve3611 solve3620
theorem solve3609 : AffineWireTree.Solves t3609 goal := N3609.conclusion
theorem solve3608 : AffineWireTree.Solves t3608 goal := AffineWireTree.combine t3608 l3608 goal solve3609 solve3610
theorem solve3607 : AffineWireTree.Solves t3607 goal := AffineWireTree.combine t3607 l3607 goal solve3608 solve3621
theorem solve3606 : AffineWireTree.Solves t3606 goal := AffineWireTree.combine t3606 l3606 goal solve3607 solve3626
theorem solve3605 : AffineWireTree.Solves t3605 goal := AffineWireTree.combine t3605 l3605 goal solve3606 solve3627
theorem solve3604 : AffineWireTree.Solves t3604 goal := AffineWireTree.combine t3604 l3604 goal solve3605 solve3634
theorem solve3603 : AffineWireTree.Solves t3603 goal := AffineWireTree.combine t3603 l3603 goal solve3604 solve3635
theorem solve3602 : AffineWireTree.Solves t3602 goal := AffineWireTree.combine t3602 l3602 goal solve3603 solve3636
theorem solve3601 : AffineWireTree.Solves t3601 goal := N3601.conclusion
theorem solve3600 : AffineWireTree.Solves t3600 goal := N3600.conclusion
theorem solve3599 : AffineWireTree.Solves t3599 goal := AffineWireTree.combine t3599 l3599 goal solve3600 solve3601
theorem solve3598 : AffineWireTree.Solves t3598 goal := AffineWireTree.combine t3598 l3598 goal solve3599 solve3602
theorem solve3597 : AffineWireTree.Solves t3597 goal := AffineWireTree.combine t3597 l3597 goal solve3598 solve3697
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

theorem solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
    have v3596 : Valid t3596 x := by
      refine push_valid 38 t3356 ⟨negLinear l3356, true⟩ x v3356 ?_
      change 0 < evalLinear (negLinear l3356) x
      rw [evalLinear_neg, e3356]
      exact neg_pos.mpr (hneg 4412 (by decide))
    have e3596 : evalLinear l3596 x = signedMass w 2643 := eval_mask w 2643 l3596 (by decide +kernel)
    have v3597 : Valid t3597 x := by
      refine push_valid 38 t3596 ⟨l3596, false⟩ x v3596 ?_
      change 0 ≤ evalLinear l3596 x
      rw [e3596]
      exact hpos 2643 (by decide)
    exact solve3597 x (fun j => hw.nonneg _) (weights_mass w hw) v3597
  obtain ⟨s, h0, hm, he⟩ := hs
  refine ⟨s, h0, hm, ?_⟩
  rw [quadratic_eq_classical] at he
  exact he
end W113Vega13.PhysicalCase

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H3 := W113Vega13.PhysicalCase.solution
